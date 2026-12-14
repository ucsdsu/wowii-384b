module

public import Wowii384b.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

noncomputable abbrev counts : Finset ℕ := univ.image (numTrianglesAtVertex G)

def core : Finset α := univ.filter (fun v => 3 ≤ G.degree v)

omit [DecidableEq α] in
theorem mem_core {v : α} : v ∈ core G ↔ 3 ≤ G.degree v := by simp [core]

def Feasible (S : Finset α) : Prop :=
  ∀ v ∈ S, ∃ a b : α, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ∉ S ∧ b ∉ S

theorem feasible_iff (S : Finset α) : Feasible G S ↔ G.IsKDominating 2 Sᶜ := by
  simp only [Feasible, IsKDominating, mem_compl, not_not, show 2 = 1 + 1 by rfl,
    Nat.add_one_le_iff, one_lt_card, mem_filter]
  constructor
  · intro h v hv
    obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ := h v hv
    exact ⟨a, ⟨haS, ha⟩, b, ⟨hbS, hb⟩, hab⟩
  · intro h v hv
    obtain ⟨a, ⟨haS, ha⟩, b, ⟨hbS, hb⟩, hab⟩ := h v hv
    exact ⟨a, b, ha, hb, hab, haS, hbS⟩

theorem bound_of_feasible {S : Finset α} (hS : Feasible G S)
    (hs : (counts G).card ≤ 2 * S.card) :
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋ := by
  have hd : G.kDominationNumber 2 ≤ Sᶜ.card :=
    Nat.sInf_le (show Sᶜ.card ∈ {n | ∃ D : Finset α, G.IsKDominating 2 D ∧ D.card = n} from
      ⟨Sᶜ, (feasible_iff G S).mp hS, rfl⟩)
  have hc : Sᶜ.card + S.card = Fintype.card α := by
    rw [card_compl, Nat.sub_add_cancel (card_le_univ S)]
  rw [Int.le_floor, Int.cast_natCast]
  have hd' : (G.kDominationNumber 2 : ℝ) ≤ (Sᶜ.card : ℝ) := by exact_mod_cast hd
  have hc' : (Sᶜ.card : ℝ) + S.card = Fintype.card α := by exact_mod_cast hc
  have hs' : ((counts G).card : ℝ) ≤ 2 * S.card := by exact_mod_cast hs
  linarith

def trianglesThrough (v : α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun s => v ∈ s)

theorem mem_trianglesThrough {v : α} {s : Finset α} :
    s ∈ trianglesThrough G v ↔ G.IsNClique 3 s ∧ v ∈ s := by
  simp [trianglesThrough, mem_cliqueFinset_iff]

theorem triangle_family_le_choose {v : α} {N : Finset α} {A : Finset (Finset α)}
    (hA : A ⊆ trianglesThrough G v) (hN : ∀ s ∈ A, s.erase v ⊆ N) :
    A.card ≤ N.card.choose 2 := by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun s : Finset α => s.erase v)
  · intro s hs
    obtain ⟨hc, hv⟩ := (mem_trianglesThrough G).mp (hA hs)
    exact mem_powersetCard.mpr ⟨hN s hs, by simp [card_erase_of_mem hv, hc.card_eq]⟩
  · intro s hs t ht he
    have hs' := ((mem_trianglesThrough G).mp (hA hs)).2
    have ht' := ((mem_trianglesThrough G).mp (hA ht)).2
    change s.erase v = t.erase v at he
    rw [← insert_erase hs', ← insert_erase ht', he]

theorem triangles_le_choose {v : α} {N : Finset α}
    (hN : ∀ s ∈ trianglesThrough G v, s.erase v ⊆ N) :
    G.numTrianglesAtVertex v ≤ N.card.choose 2 :=
  triangle_family_le_choose G (Subset.rfl) hN

theorem triangles_le_degree (v : α) :
    G.numTrianglesAtVertex v ≤ (G.degree v).choose 2 := by
  apply triangles_le_choose G (N := G.neighborFinset v)
  intro s hs w hw
  obtain ⟨hc, hv⟩ := (mem_trianglesThrough G).mp hs
  exact (G.mem_neighborFinset v w).mpr
    (hc.isClique hv (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)

theorem mem_core_of_triangles {v : α} (hv : 2 ≤ G.numTrianglesAtVertex v) :
    v ∈ core G := by
  rw [mem_core]
  have hb := triangles_le_degree G v
  by_contra! h
  interval_cases G.degree v <;> norm_num at hb <;> omega

theorem high_counts_subset :
    (counts G).filter (fun t => 2 ≤ t) ⊆ (core G).image (numTrianglesAtVertex G) := by
  intro t ht
  obtain ⟨ht, hlo⟩ := mem_filter.mp ht
  obtain ⟨v, _, rfl⟩ := mem_image.mp ht
  exact mem_image_of_mem _ (mem_core_of_triangles G hlo)

theorem count_le_core_add_two : (counts G).card ≤ (core G).card + 2 := by
  have hhi := (card_le_card (high_counts_subset G)).trans
    (card_image_le (s := core G) (f := numTrianglesAtVertex G))
  have hlo : ((counts G).filter (fun t => ¬ 2 ≤ t)).card ≤ 2 := by
    calc
      _ ≤ (range 2).card := card_le_card (by simp [subset_iff])
      _ = 2 := card_range _
  have hadd := card_filter_add_card_filter_not (s := counts G) (p := fun t => 2 ≤ t)
  omega

end WrittenOnTheWallII.GraphConjecture384b
