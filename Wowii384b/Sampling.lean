module

public import Wowii384b.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

-- Each coordinate has three labels for selection and five for nonselection.
abbrev Draw (α : Type*) := α → Fin 8

def picks (r : Draw α) (v : α) : Prop := (r v).val < 3

instance (r : Draw α) (v : α) : Decidable (picks r v) :=
  inferInstanceAs (Decidable ((r v).val < 3))

def event (A B : Finset α) : Finset (Draw α) :=
  Fintype.piFinset fun v => if v ∈ A then univ.filter (fun i : Fin 8 => i.val < 3)
    else if v ∈ B then univ.filter (fun i : Fin 8 => ¬ i.val < 3) else univ

private theorem mem_event {A B : Finset α} {r : Draw α} (h : Disjoint A B) :
    r ∈ event A B ↔ (∀ v ∈ A, picks r v) ∧ (∀ v ∈ B, ¬ picks r v) := by
  simp only [event, Fintype.mem_piFinset]
  constructor
  · intro hr
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simpa [hv, picks] using hr v
    · have hn : v ∉ A := fun ha => disjoint_left.mp h ha hv
      simpa [hn, hv, picks] using hr v
  · rintro ⟨ha, hb⟩ v
    by_cases hv : v ∈ A
    · simpa [hv, picks] using ha v hv
    · by_cases hw : v ∈ B
      · simpa [hv, hw, picks] using hb v hw
      · simp [hv, hw]

def mass (E : Finset (Draw α)) : ℚ :=
  E.card / (8 : ℚ) ^ Fintype.card α

private theorem mass_event {A B : Finset α} (h : Disjoint A B) :
    mass (event A B) = (3/8 : ℚ)^A.card * (5/8 : ℚ)^B.card := by
  have h3 : (univ.filter (fun i : Fin 8 => i.val < 3)).card = 3 := by
    rfl
  have h5 : (univ.filter (fun i : Fin 8 => 3 ≤ i.val)).card = 5 := by
    rfl
  rw [← prod_const (s := A), ← prod_const (s := B), ← prod_ite_mem_eq A (fun _ => (3/8 : ℚ)),
    ← prod_ite_mem_eq B (fun _ => (5/8 : ℚ))]
  unfold mass event
  rw [Fintype.card_piFinset, Nat.cast_prod, ← card_univ (α := α), ← prod_const,
    ← prod_div_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  by_cases ha : v ∈ A
  · have hb : v ∉ B := fun hb => disjoint_left.mp h ha hb
    norm_num [ha, hb, h3]
  · by_cases hb : v ∈ B <;> norm_num [ha, hb, h5]

def sampled (r : Draw α) : Finset α :=
  (core G).filter fun v => ¬ picks r v ∧
    2 ≤ ((G.neighborFinset v).filter (picks r)).card

omit [DecidableEq α] in
private theorem sampled_feasible (r : Draw α) : Feasible G (sampled G r) := by
  intro v hv
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (mem_filter.mp hv).2.2
  obtain ⟨ha, hap⟩ := mem_filter.mp ha
  obtain ⟨hb, hbp⟩ := mem_filter.mp hb
  exact ⟨a, b, (G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hb, hab,
    fun h => (mem_filter.mp h).2.1 hap, fun h => (mem_filter.mp h).2.1 hbp⟩

/-- A lower bound from testing only a specified set of neighbors. -/
def contribution (d : ℕ) : ℚ :=
  5/8 - (5/8)^ (d + 1) - d * (3/8) * (5/8)^d

private theorem contribution_le_mass {v : α} (hv : v ∈ core G) (d : ℕ)
    (hd : d ≤ G.degree v) :
    contribution d ≤ mass (univ.filter fun r => v ∈ sampled G r) := by
  classical
  obtain ⟨N, hN, hcard⟩ := exists_subset_card_eq (s := G.neighborFinset v) hd
  have hvN : v ∉ N := fun hm => G.notMem_neighborFinset_self v (hN hm)
  let Z := event ∅ (insert v N)
  let E (w : α) := event {w} (insert v (N.erase w))
  let V := event ∅ {v}
  let Good := univ.filter fun r => v ∈ sampled G r
  have hcover (r : Draw α) : (if r ∈ V then (1 : ℕ) else 0) ≤
      (if r ∈ Good then 1 else 0) + (if r ∈ Z then 1 else 0) +
        ∑ w ∈ N, if r ∈ E w then 1 else 0 := by
    by_cases hr : r ∈ V
    · have hrv : ¬ picks r v :=
        (mem_event (by simp)).mp hr |>.2 v (mem_singleton_self _)
      by_cases hg : r ∈ Good
      · simp only [hr, hg, ite_true]
        omega
      by_cases hz : r ∈ Z
      · simp [hr, hg, hz]
      have hex : ∃ w ∈ N, picks r w := by
        by_contra! hno
        apply hz
        exact (mem_event (by simp)).mpr ⟨by simp, fun w hw => by
          rcases mem_insert.mp hw with rfl | hw
          · exact hrv
          · exact hno w hw⟩
      obtain ⟨w, hw, hpw⟩ := hex
      have hwv : w ≠ v := fun h => hvN (h ▸ hw)
      have hrE : r ∈ E w := by
        apply (mem_event (by simp [hwv])).mpr
        refine ⟨by simpa using hpw, fun u hu hpu => ?_⟩
        rcases mem_insert.mp hu with rfl | hu
        · exact hrv hpu
        · apply hg
          refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hv, hrv, ?_⟩⟩
          refine one_lt_card.mpr ⟨w, mem_filter.mpr ⟨hN hw, hpw⟩,
            u, mem_filter.mpr ⟨hN (mem_of_mem_erase hu), hpu⟩, (ne_of_mem_erase hu).symm⟩
      simpa only [hr, hg, hz, hrE, ite_true, ite_false, zero_add] using (single_le_sum (f := fun w => if r ∈ E w then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hw : _ ≤ ∑ w ∈ N, _)
    · simp [hr]
  have hsum := sum_le_sum (s := (univ : Finset (Draw α))) (fun r _ => hcover r)
  simp only [sum_add_distrib] at hsum
  rw [sum_comm (s := (univ : Finset (Draw α))) (t := N)] at hsum
  simp only [← card_eq_sum_ite (subset_univ _)] at hsum
  have hmass : mass V ≤ mass Good + mass Z + ∑ w ∈ N, mass (E w) := by
    have hcast : (V.card : ℚ) ≤ Good.card + Z.card + ∑ w ∈ N, ((E w).card : ℚ) := by
      exact_mod_cast hsum
    simpa [mass, div_eq_mul_inv, add_mul, sum_mul] using
      (div_le_div_of_nonneg_right hcast (by positivity : 0 ≤ (8 : ℚ)^Fintype.card α))
  have hZ : mass Z = (5/8 : ℚ)^(d+1) := by
    rw [show Z = event ∅ (insert v N) by rfl, mass_event (by simp)]
    simp [card_insert_of_notMem hvN, hcard]
  have hV : mass V = 5/8 := by
    rw [show V = event ∅ {v} by rfl, mass_event (by simp)]
    simp
  have hE : (∑ w ∈ N, mass (E w)) = d * (3/8) * (5/8)^d := by
    calc
      _ = ∑ _ ∈ N, (3/8 : ℚ) * (5/8)^d := by
        apply sum_congr rfl
        intro w hw
        have hwv : w ≠ v := fun h => hvN (h ▸ hw)
        rw [show E w = event {w} (insert v (N.erase w)) by rfl, mass_event (by simp [hwv])]
        rw [card_singleton, pow_one, card_insert_of_notMem (fun h => hvN (mem_of_mem_erase h)),
          card_erase_add_one hw, hcard]
      _ = _ := by simp [hcard, mul_assoc]
  rw [hV, hZ, hE] at hmass
  unfold contribution
  linarith

theorem exists_sample_ge {f : α → ℕ} {k : ℕ} (hf : ∀ v ∈ core G, f v ≤ G.degree v)
    (hk : (k : ℚ) < ∑ v ∈ core G, contribution (f v)) :
    ∃ S, Feasible G S ∧ k < S.card := by
  classical
  by_contra! hn
  have hbound (r : Draw α) : (sampled G r).card ≤ k := hn _ (sampled_feasible G r)
  have hsum :
      (∑ v ∈ core G, mass (univ.filter fun r => v ∈ sampled G r)) =
      (∑ r : Draw α, ((sampled G r).card : ℚ)) / (8 : ℚ)^Fintype.card α := by
    unfold mass
    simp only [div_eq_mul_inv, ← sum_mul]
    simp_rw [card_eq_sum_ite (subset_univ _), Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    apply congrArg (fun x : ℚ => x * ((8 : ℚ)^Fintype.card α)⁻¹)
    apply sum_congr rfl
    intro r _
    simp only [mem_filter, mem_univ, true_and]
    norm_cast
    rw [← card_eq_sum_ite (s := sampled G r) (t := core G) (filter_subset _ _),
      ← card_eq_sum_ite (s := sampled G r) (t := univ) (subset_univ _)]
  have havg : (∑ r : Draw α, ((sampled G r).card : ℚ)) / (8 : ℚ)^Fintype.card α ≤ k := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ∑ _ : Draw α, (k : ℚ) := sum_le_sum fun r _ => by exact_mod_cast hbound r
      _ = _ := by simp [Fintype.card_pi, mul_comm]
  have hlower := sum_le_sum fun v hv => contribution_le_mass G hv (f v) (hf v hv)
  rw [hsum] at hlower
  exact (hk.trans_le (hlower.trans havg)).false

end WrittenOnTheWallII.GraphConjecture384b
