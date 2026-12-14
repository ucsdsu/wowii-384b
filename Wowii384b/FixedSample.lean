module

public import Wowii384b.EvenCycle
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b
open Finset SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

-- Fast exact binomials for the kernel calculation.
def bin (n r : ℕ) := if r ≤ n then n.factorial / (r.factorial * (n-r).factorial) else 0

private theorem bin_eq (n r : ℕ) : bin n r = n.choose r := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

-- Sample r vertices of U for the dominating set. A vertex v outside the
-- sample fails only if it sees zero or one sample vertices (after padding).
def hits (m r d : ℕ) :=
  bin (m-1) r - (bin (m-1-d) r + d * bin (m-1-d) (r-1))

def good (U D : Finset α) (v : α) : Prop :=
  v ∉ D ∧ 2 ≤ (G.neighborFinset v \ (U \ D)).card

instance (U D : Finset α) (v : α) : Decidable (good G U D v) := by
  unfold good
  infer_instance

private theorem hits_le {U : Finset α} {v : α} (hv : v ∈ U) {d : ℕ}
    (hd : d ≤ G.degree v) (hm : d < U.card) (r : ℕ) :
    hits U.card r d ≤ ((U.powersetCard r).filter fun D => good G U D v).card := by
  obtain ⟨N,hN,hc⟩ := exists_subset_card_eq (s := G.neighborFinset v) hd
  let W := U.erase v
  have hw : W.card = U.card - 1 := card_erase_of_mem hv
  have hsub : N ∩ U ⊆ W := by
    intro x hx
    obtain ⟨hn,hu⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp (hN hn)).ne.symm,hu⟩
  obtain ⟨P,hp,hW,hpc⟩ := exists_subsuperset_card_eq hsub
    (show (N ∩ U).card ≤ d from (card_le_card inter_subset_left).trans_eq hc) (by omega)
  let B := W \ P
  let F := fun x : α => (B.powersetCard (r-1)).image (insert x)
  let A := (U.powersetCard r).filter fun D => good G U D v
  have cover : W.powersetCard r ⊆ A ∪ (B.powersetCard r ∪ P.biUnion F) := by
    intro D hD
    obtain ⟨hs,hr⟩ := mem_powersetCard.mp hD
    have hdu : D ⊆ U := hs.trans (erase_subset ..)
    by_cases h : 2 ≤ (P ∩ D).card
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hdu,hr⟩,
        fun he => notMem_erase v U (hs he),?_⟩
      have hi : N ∩ (U \ D) ⊆ P \ D := by
        intro x hx
        obtain ⟨hn,hu⟩ := mem_inter.mp hx
        obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
        exact mem_sdiff.mpr ⟨hp (mem_inter.mpr ⟨hn,hu⟩),ho⟩
      have hle := card_le_card hi
      have h₁ := card_sdiff_add_card_inter N (U \ D)
      have h₂ := card_sdiff_add_card_inter P D
      exact le_trans (show 2 ≤ (N \ (U \ D)).card by omega)
        (card_le_card (sdiff_subset_sdiff hN Subset.rfl))
    apply mem_union_right
    by_cases he : (P ∩ D).Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨hxP,hxD⟩ := mem_inter.mp hx
      apply mem_union_right
      refine mem_biUnion.mpr ⟨x,hxP,mem_image.mpr ⟨D.erase x,mem_powersetCard.mpr
        ⟨?_,by rw [card_erase_of_mem hxD,hr]⟩,insert_erase hxD⟩⟩
      intro y hy
      obtain ⟨hne,hyD⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨hs hyD, fun hyP => h (one_lt_card.mpr
        ⟨y,mem_inter.mpr ⟨hyP,hyD⟩,x,hx,hne⟩)⟩
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨fun x hx =>
        mem_sdiff.mpr ⟨hs hx,fun hp' => he ⟨x,mem_inter.mpr ⟨hp',hx⟩⟩⟩,hr⟩)
  have hb : B.card = U.card - 1 - d := by
    unfold B
    rw [card_sdiff_of_subset hW,hw,hpc]
  have hf : (P.biUnion F).card ≤ d * B.card.choose (r-1) := by
    calc
      _ ≤ ∑ x ∈ P, (F x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ P, B.card.choose (r-1) := sum_le_sum fun _ _ =>
        card_image_le.trans_eq (card_powersetCard ..)
      _ = _ := by simp [hpc]
  have hle := (card_le_card cover).trans (card_union_le ..)
  have hle' := card_union_le (B.powersetCard r) (P.biUnion F)
  rw [card_powersetCard,hw] at hle
  rw [card_powersetCard,hb] at hle'
  rw [hb] at hf
  unfold hits
  simp only [bin_eq]
  change _ ≤ A.card
  omega

-- Rank i (starting at zero) represents a count of at least i+1.
def required (i : ℕ) :=
  if i < 1 then 2 else if i < 3 then 3 else if i < 6 then 4 else
  if i < 10 then 5 else if i < 15 then 6 else if i < 21 then 7 else
  if i < 28 then 8 else if i < 36 then 9 else if i < 45 then 10 else 11

private theorem required_le (i : ℕ) : required i ≤ 11 := by
  unfold required; split_ifs <;> decide

private theorem rank_bound {i d : ℕ} (h : i < d.choose 2) : required i ≤ d := by
  by_contra! hd
  have : d ≤ 10 := by have := required_le i; omega
  interval_cases d <;> norm_num [Nat.choose] at h <;> unfold required at hd <;>
    split_ifs at hd <;> omega

def total (m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total m r i + hits m r (required i)

private theorem total_eq (m r n : ℕ) :
    total m r n = ∑ i ∈ range n, hits m r (required i) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

set_option maxHeartbeats 1000000 in
private theorem margins {m : ℕ} (hl : 44 ≤ m) (hu : m ≤ 52) (he : Even m) :
    ∃ r, bin m r * (m / 2) < total m r m := by
  obtain ⟨k,hk⟩ := he
  have h₁ : 22 ≤ k := by omega
  have h₂ : k ≤ 26 := by omega
  subst m
  interval_cases k
  · exact ⟨16,by decide +kernel⟩
  · exact ⟨17,by decide +kernel⟩
  · exact ⟨17,by decide +kernel⟩
  · exact ⟨18,by decide +kernel⟩
  · exact ⟨18,by decide +kernel⟩

private theorem representatives {m a : ℕ} (hm : (counts G).card = m+a) (ha₀ : 0 < a)
    (req : ℕ → ℕ) (hb : ∀ i v, i+a ≤ G.numTrianglesAtVertex v → req i ≤ G.degree v) :
    ∃ f : ℕ → α, Set.InjOn f ↑(range m) ∧ ∀ i ∈ range m, req i ≤ G.degree (f i) := by
  let e := (counts G).orderEmbOfFin hm
  have hge (i : ℕ) (hi : i < m+a) : i ≤ e ⟨i,hi⟩ := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i < m+a := by omega
      exact (ih hi').trans_lt (e.strictMono (show (⟨i,hi'⟩ : Fin (m+a)) < ⟨i+1,hi⟩ from Nat.lt_succ_self _))
  have hex (i : Fin (m+a)) : ∃ x, G.numTrianglesAtVertex x = e i := by
    obtain ⟨x,_,hx⟩ := mem_image.mp ((counts G).orderEmbOfFin_mem hm i)
    exact ⟨x,hx⟩
  choose g hg using hex
  let j (i : ℕ) : Fin (m+a) := ⟨min (i+a) (m+a-1),by omega⟩
  refine ⟨fun i => g (j i),?_,?_⟩
  · intro x ha b hb hab
    have heq : e (j x) = e (j b) := by rw [← hg,← hg,show g (j x) = g (j b) from hab]
    have := congrArg Fin.val (e.injective heq)
    simp only [j] at this
    change x ∈ range m at ha
    change b ∈ range m at hb
    rw [mem_range] at ha hb
    omega
  · intro i hi
    apply hb
    rw [hg]
    have h := hge (j i).val (j i).isLt
    exact le_trans (by rw [mem_range] at hi; simp only [j]; omega) h

private theorem draw_feasible (U D : Finset α) : Feasible G (U.filter (good G U D)) := by
  let S := fun D => U.filter (good G U D)
  intro v hv
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (mem_filter.mp hv).2.2
  have out {x : α} (hx : x ∈ G.neighborFinset v \ (U \ D)) : G.Adj v x ∧ x ∉ S D :=
    ⟨(G.mem_neighborFinset v x).mp (mem_sdiff.mp hx).1,fun h =>
      (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)⟩
  exact ⟨a,b,(out ha).1,(out hb).1,hab,(out ha).2,(out hb).2⟩

private theorem draw_credit {m r : ℕ} (req : ℕ → ℕ) (hreq : ∀ i, req i < m)
    (f : ℕ → α) (hf : Set.InjOn f ↑(range m)) (hd : ∀ i ∈ range m, req i ≤ G.degree (f i))
    : let U := (range m).image f
      (∑ i ∈ range m, hits m r (req i)) ≤ ∑ D ∈ U.powersetCard r, (U.filter (good G U D)).card := by
  let U := (range m).image f
  have hc : U.card = m := (card_image_of_injOn hf).trans (card_range _)
  let A := U.powersetCard r
  let S := fun D => U.filter (good G U D)
  calc
    _ ≤ ∑ i ∈ range m, (A.filter fun D => good G U D (f i)).card := by
      apply sum_le_sum
      intro i hi
      have hb : req i < U.card := by rw [hc]; exact hreq i
      have h := hits_le G (show f i ∈ U from mem_image_of_mem _ hi) (hd i hi) hb r
      rw [hc] at h
      exact h
    _ = ∑ v ∈ U, (A.filter fun D => good G U D v).card := (sum_image (f := fun v => (A.filter fun D => good G U D v).card) hf).symm
    _ = ∑ D ∈ A, (S D).card := by simp only [S,card_filter]; rw [sum_comm]

/-- Credit a degree-two vertex when the draw includes both its neighbors.
Neighbors outside U can be replaced by arbitrary members of U. -/
private theorem earn_low {U : Finset α} (hc : U.card = 33) {y : α}
    (hy : y ∉ U) (hd : G.degree y = 2)
    (fail : ∀ S, Feasible G S → S.card ≤ 17)
    (S : Finset α → Finset α) (hf : ∀ D, Feasible G (S D)) (hs : ∀ D, S D ⊆ U \ D) :
    (∑ D ∈ U.powersetCard 12, (S D).card) + Nat.choose 31 10 ≤ U.card.choose 12 * 17 := by
  let N := G.neighborFinset y
  have hn : N.card = 2 := by simpa [N] using hd
  obtain ⟨P,hp,hU,hpc⟩ := exists_subsuperset_card_eq (inter_subset_right (s₁ := N) (s₂ := U))
    (show (N ∩ U).card ≤ 2 from (card_le_card inter_subset_left).trans_eq hn) (by omega)
  let A := U.powersetCard 12
  let E := A.filter (fun D => P ⊆ D)
  have he : Nat.choose 31 10 ≤ E.card := by
    have hw : (U \ P).card = 31 := by rw [card_sdiff_of_subset hU]; omega
    rw [← hw,← card_powersetCard]
    apply card_le_card_of_injOn (fun D => P ∪ D)
    · intro D hD
      obtain ⟨hs',hc'⟩ := mem_powersetCard.mp hD
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hU
        (hs'.trans sdiff_subset),?_⟩,subset_union_left⟩
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr
        fun x hx h => (mem_sdiff.mp (hs' h)).2 hx),hpc,hc']
    intro D hD F hF heq
    have hd' := (mem_powersetCard.mp hD).1
    have hf' := (mem_powersetCard.mp hF).1
    ext x
    have h := Finset.ext_iff.mp heq x
    simp only [mem_union] at h
    exact ⟨fun hx => h.mp (Or.inr hx) |>.resolve_left (mem_sdiff.mp (hd' hx)).2,
      fun hx => h.mpr (Or.inr hx) |>.resolve_left (mem_sdiff.mp (hf' hx)).2⟩
  have bound (D : Finset α) : (S D).card + (if P ⊆ D then 1 else 0) ≤ 17 := by
    split
    next hin =>
      have hout (w : α) (hw : w ∈ N) : w ∉ S D := by
        intro h
        obtain ⟨hu,hnd⟩ := mem_sdiff.mp (hs D h)
        exact hnd (hin (hp (mem_inter.mpr ⟨hw,hu⟩)))
      obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp hn
      have ha : a ∈ N := by simp [hab']
      have hb : b ∈ N := by simp [hab']
      have hnew := feasible_insert_degree_two G (hf D) (hout a ha) (hout b hb)
        ((G.mem_neighborFinset ..).mp ha) ((G.mem_neighborFinset ..).mp hb) hab
        (fun w hw => by have hm : w ∈ N := (G.mem_neighborFinset ..).mpr hw; simpa [hab'] using hm)
      have hh := fail _ hnew
      rwa [card_insert_of_notMem (fun h => hy (mem_sdiff.mp (hs D h)).1)] at hh
    next => simpa using fail _ (hf D)
  apply le_trans (Nat.add_le_add_left he _)
  unfold E
  rw [card_filter,← sum_add_distrib]
  exact (sum_le_sum (s := A) (fun D _ => bound D)).trans_eq (by simp [A,card_powersetCard])

private theorem draw_bound {m r k : ℕ} (req : ℕ → ℕ) (hreq : ∀ i, req i < m)
    (f : ℕ → α) (hf : Set.InjOn f ↑(range m)) (hd : ∀ i ∈ range m, req i ≤ G.degree (f i))
    (hr : m.choose r * k < ∑ i ∈ range m, hits m r (req i)) :
    ∃ S, Feasible G S ∧ k < S.card := by
  let U := (range m).image f
  have hc : U.card = m := (card_image_of_injOn hf).trans (card_range _)
  let A := U.powersetCard r
  let S := fun D => U.filter (good G U D)
  by_contra! fail
  have small (D : Finset α) : (S D).card ≤ k := by
    exact fail _ (draw_feasible G U D)
  apply hr.not_ge
  calc
    _ ≤ ∑ D ∈ A, (S D).card := draw_credit G req hreq f hf hd
    _ ≤ ∑ _ ∈ A, k := sum_le_sum fun D _ => small D
    _ = _ := by simp [A,card_powersetCard,hc]

theorem conjecture384b_fixed_sample {m : ℕ} (hm : (counts G).card = m+1)
    (hl : 44 ≤ m) (hu : m ≤ 52) (he : Even m) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  obtain ⟨f,hf,hd⟩ := representatives G hm (by decide) required
    (fun _ v h => rank_bound (lt_of_lt_of_le h (triangles_le_degree G v)))
  obtain ⟨r,hr⟩ := margins hl hu he
  rw [total_eq,bin_eq] at hr
  obtain ⟨S,hs,hcard⟩ := draw_bound G required
    (fun i => by have := required_le i; omega) f hf hd hr
  exact bound_of_feasible G hs (by omega)

def reducedFloor (i : ℕ) :=
  if i < 2 then 3 else if i < 4 then 4 else if i < 7 then 5 else if i < 11 then 6 else
  if i < 16 then 7 else if i < 22 then 8 else if i < 29 then 9 else if i < 37 then 10 else 11

private theorem floor_le (i : ℕ) : reducedFloor i ≤ 11 := by
  unfold reducedFloor; split_ifs <;> decide

private theorem floor_bound {i d : ℕ} (hd : 3 ≤ d)
    (ht : i+2 ≤ (d-1).choose 2 + 2) : reducedFloor i ≤ d := by
  by_contra! hh
  have : d ≤ 10 := by have := floor_le i; omega
  interval_cases d <;> norm_num [Nat.choose] at ht <;> unfold reducedFloor at hh <;>
    split_ifs at hh <;> omega

def reducedTotal (m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => reducedTotal m r i + hits m r (reducedFloor i)

private theorem reducedTotal_eq (m r n : ℕ) :
    reducedTotal m r n = ∑ i ∈ range n, hits m r (reducedFloor i) := by
  induction n with
  | zero => simp [reducedTotal]
  | succ n ih => rw [reducedTotal,ih,sum_range_succ]

set_option maxHeartbeats 1000000 in
theorem reduced_fixed_sample {m : ℕ} (hm : (counts G).card = m+2)
    (hl : 35 ≤ m) (hu : m ≤ 41) (ho : m%2 = 1)
    (hcap : ∀ v ∈ core G, G.numTrianglesAtVertex v ≤ (G.degree v-1).choose 2 + 2) :
    ∃ S, Feasible G S ∧ (counts G).card ≤ 2*S.card := by
  obtain ⟨f,hf,hd⟩ := representatives G hm (by decide) reducedFloor (by
    intro i v hi
    have hv := mem_core_of_triangles G (show 2 ≤ G.numTrianglesAtVertex v by omega)
    exact floor_bound ((mem_core G).mp hv) (hi.trans (hcap v hv)))
  have hmarg : ∃ r, bin m r * ((m+2)/2) < reducedTotal m r m := by
    have : m = 35 ∨ m = 37 ∨ m = 39 ∨ m = 41 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact ⟨13,by decide +kernel⟩
    · exact ⟨13,by decide +kernel⟩
    · exact ⟨14,by decide +kernel⟩
    · exact ⟨14,by decide +kernel⟩
  obtain ⟨r,hr⟩ := hmarg
  rw [reducedTotal_eq,bin_eq] at hr
  obtain ⟨S,hs,hcard⟩ := draw_bound G reducedFloor
    (fun i => by have := floor_le i; omega) f hf hd hr
  exact ⟨S,hs,by omega⟩


set_option maxHeartbeats 1000000 in
theorem reduced_35 (hm : (counts G).card = 35)
    (hcap : ∀ v ∈ core G, G.numTrianglesAtVertex v ≤ (G.degree v-1).choose 2 + 2)
    (shape : (∀ v, 1 ≤ G.numTrianglesAtVertex v → v ∈ core G) ∨ ∃ y, G.degree y = 2) :
    ∃ S, Feasible G S ∧ (counts G).card ≤ 2*S.card := by
  rcases shape with h|⟨y,hy⟩
  · let req := fun i => reducedFloor (i-1)
    obtain ⟨f,hf,hd⟩ := representatives G (m := 34) (a := 1) hm (by decide) req (by
      intro i v hi
      have hv := h v (by omega)
      by_cases hz : i = 0
      · subst i; exact (mem_core G).mp hv
      exact floor_bound ((mem_core G).mp hv) (by have := hcap v hv; omega))
    have he : bin 34 13 * 17 < hits 34 13 3 + reducedTotal 34 13 33 := by decide +kernel
    rw [bin_eq,reducedTotal_eq] at he
    have hr : Nat.choose 34 13 * 17 < ∑ i ∈ range 34, hits 34 13 (req i) := by
      rw [sum_range_succ']
      simpa [req,add_comm,reducedFloor] using he
    obtain ⟨S,hs,hc⟩ := draw_bound G req (fun i => by have := floor_le (i-1); unfold req; omega)
      f hf hd hr
    exact ⟨S,hs,by omega⟩
  obtain ⟨f,hf,hd⟩ := representatives G (m := 33) (a := 2) hm (by decide) reducedFloor (by
    intro i v hi
    have hv := mem_core_of_triangles G (show 2 ≤ G.numTrianglesAtVertex v by omega)
    exact floor_bound ((mem_core G).mp hv) (hi.trans (hcap v hv)))
  have he : bin 33 12 * 17 < reducedTotal 33 12 33 + bin 31 10 := by decide +kernel
  rw [bin_eq,bin_eq,reducedTotal_eq] at he
  by_contra! fail
  let U := (range 33).image f
  have hc : U.card = 33 := (card_image_of_injOn hf).trans (card_range _)
  have ho : y ∉ U := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hh := hd i hi
    have : 3 ≤ reducedFloor i := by unfold reducedFloor; split_ifs <;> decide
    omega
  have hfail (S) (hs : Feasible G S) : S.card ≤ 17 := by have := fail S hs; omega
  have hb := earn_low G hc ho hy hfail (fun D => U.filter (good G U D))
    (draw_feasible G U) (fun _ _ hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩)
  rw [hc] at hb
  have hh := draw_credit G (r := 12) reducedFloor (fun i => by have := floor_le i; omega) f hf hd
  change _ ≤ ∑ D ∈ U.powersetCard 12, (U.filter (good G U D)).card at hh
  omega


def sharpFloor (t : ℕ) :=
  if t ≤ 2 then 3 else if t ≤ 5 then 4 else if t ≤ 7 then 5 else if t ≤ 11 then 6 else
  if t ≤ 16 then 7 else if t ≤ 22 then 8 else if t ≤ 29 then 9 else 10

private theorem sharp_le (t : ℕ) : 3 ≤ sharpFloor t ∧ sharpFloor t ≤ 10 := by
  unfold sharpFloor; split_ifs <;> decide

private theorem sharp_bound {v : α} {t : ℕ} (hv : 3 ≤ G.degree v)
    (ht : t ≤ G.numTrianglesAtVertex v)
    (h3 : G.degree v = 3 → G.numTrianglesAtVertex v ≠ 3)
    (hcap : G.numTrianglesAtVertex v ≤ max (2*G.degree v-3) ((G.degree v-1).choose 2 + 1)) :
    sharpFloor t ≤ G.degree v := by
  by_contra! h
  have : G.degree v ≤ 9 := by have := sharp_le t; omega
  have hh := triangles_le_degree G v
  generalize G.degree v = d at *
  interval_cases d <;> norm_num [Nat.choose] at hh hcap h3 <;>
    unfold sharpFloor at h <;> split_ifs at h <;> omega

def sharpTotal (n : ℕ) (offset : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sharpTotal n offset i + hits n 11 (sharpFloor (offset i))

private theorem sharpTotal_eq (n : ℕ) (offset : ℕ → ℕ) (k : ℕ) :
    sharpTotal n offset k = ∑ i ∈ range k, hits n 11 (sharpFloor (offset i)) := by
  induction k with
  | zero => simp [sharpTotal]
  | succ k ih => rw [sharpTotal,ih,sum_range_succ]

set_option maxHeartbeats 2000000 in
private theorem supported_hits {U : Finset α} {n : ℕ} (hc : U.card = n)
    (hn : 28 ≤ n) (hn' : n ≤ 32) {v p : α}
    (hv : v ∈ U) (hp : p ∉ U) (hadj : G.Adj v p)
    {d : ℕ} (hd : d ≤ G.degree v+1) (hl : 3 ≤ d) (hu : d ≤ 10) :
    hits n 11 d + 100000 ≤ ((U.powersetCard 11).filter fun D => good G U D v).card := by
  let W := U.erase v
  let N := G.neighborFinset v \ U
  have hw : W.card = n-1 := by unfold W; rw [card_erase_of_mem hv,hc]
  have hpN : p ∈ N := mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hadj,hp⟩
  let A := (U.powersetCard 11).filter fun D => good G U D v
  have incl (D : Finset α) : N ⊆ G.neighborFinset v \ (U \ D) :=
    sdiff_subset_sdiff Subset.rfl sdiff_subset
  have hb : hits n 11 d + 100000 + bin (n+1-d) 11 ≤ bin (n-1) 11 := by
    interval_cases n <;> interval_cases d <;> decide +kernel
  rw [bin_eq,bin_eq] at hb
  by_cases hN : 2 ≤ N.card
  · have sub : W.powersetCard 11 ⊆ A := by
      intro D hD
      obtain ⟨hs,hr⟩ := mem_powersetCard.mp hD
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans (erase_subset ..),hr⟩,
        fun h => notMem_erase v U (hs h),hN.trans (card_le_card (incl D))⟩
    have := card_le_card sub
    rw [card_powersetCard,hw] at this
    exact le_trans (by omega) this
  let X := W \ G.neighborFinset v
  have cover : W.powersetCard 11 ⊆ A ∪ X.powersetCard 11 := by
    intro D hD
    obtain ⟨hs,hr⟩ := mem_powersetCard.mp hD
    by_cases h : D ⊆ X
    · exact mem_union_right _ (mem_powersetCard.mpr ⟨h,hr⟩)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    have hxN : x ∈ G.neighborFinset v := by
      by_contra hh
      exact hx' (mem_sdiff.mpr ⟨hs hx,hh⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨hs.trans (erase_subset ..),hr⟩,fun h => notMem_erase v U (hs h),?_⟩)
    exact one_lt_card.mpr ⟨p,incl D hpN,x,mem_sdiff.mpr ⟨hxN,fun hh => (mem_sdiff.mp hh).2 hx⟩,
      fun e => hp (e.symm ▸ mem_of_mem_erase (hs hx))⟩
  have he : G.neighborFinset v ∩ U = W ∩ G.neighborFinset v := by
    ext x; simp only [W,mem_inter,mem_erase,G.mem_neighborFinset]
    exact ⟨fun h => ⟨⟨h.1.ne.symm,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have hc' := card_sdiff_add_card_inter (G.neighborFinset v) U
  rw [he,G.card_neighborFinset_eq_degree] at hc'
  have hs := card_sdiff_add_card_inter W (G.neighborFinset v)
  have hX : X.card ≤ n+1-d := by unfold X; unfold N at hN; omega
  have hle := (card_le_card cover).trans (card_union_le ..)
  rw [card_powersetCard,hw,card_powersetCard] at hle
  have : X.card.choose 11 ≤ (n+1-d).choose 11 := Nat.choose_le_choose _ hX
  change _ ≤ A.card
  omega


/-- Independent vertices whose neighborhoods are cliques can be decided
after the draw. A selected neighbor can use the same two witnesses. -/
private theorem extra_credit (U E : Finset α)
    (hd : Disjoint E U) (hi : ∀ x ∈ E, ∀ y ∈ E, ¬ G.Adj x y)
    (cl : ∀ p ∈ E, ∀ a b, G.Adj p a → G.Adj p b → a ≠ b → G.Adj a b)
    (hdeg : ∀ p ∈ E, G.degree p ≤ U.card)
    (k : ℕ) (bad : ∀ S, Feasible G S → S.card ≤ k) :
    (∑ p ∈ E, hits (U.card+1) 11 (G.degree p)) +
      (∑ v ∈ U, ((U.powersetCard 11).filter fun D => good G U D v).card) ≤
      U.card.choose 11 * k := by
  let B := U.powersetCard 11
  let S := fun D => U.filter (good G U D)
  let F := fun D => E.filter fun p => good G (insert p U) D p
  have credit (p) (hp : p ∈ E) : hits (U.card+1) 11 (G.degree p) ≤
      (B.filter fun D => good G (insert p U) D p).card := by
    have hpu := Finset.disjoint_left.mp hd hp
    have hc := card_insert_of_notMem hpu
    have hh := hits_le G (mem_insert_self p U) (le_refl (G.degree p))
      (by have := hdeg p hp; omega) 11
    rw [hc] at hh
    refine hh.trans (card_le_card ?_)
    intro D hD
    obtain ⟨hm,ho⟩ := mem_filter.mp hD
    obtain ⟨hs,hr⟩ := mem_powersetCard.mp hm
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx => (mem_insert.mp (hs hx)).resolve_left
      (fun e => ho.1 (e ▸ hx)),hr⟩,ho⟩
  have bound (D : Finset α) : (F D).card + (S D).card ≤ k := by
    have witnesses (p) (hp : p ∈ F D) : OutsideSupport G p (F D ∪ S D) := by
      obtain ⟨hep,hg⟩ := mem_filter.mp hp
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hg.2
      have out {x} (hx : x ∈ G.neighborFinset p \ (insert p U \ D)) :
          G.Adj p x ∧ x ∉ F D ∪ S D := by
        have ha := (G.mem_neighborFinset ..).mp (mem_sdiff.mp hx).1
        refine ⟨ha,fun h => ?_⟩
        rcases mem_union.mp h with hm|hm
        · exact hi p hep x (mem_filter.mp hm).1 ha
        exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_filter.mp hm).1,
          (mem_filter.mp hm).2.1⟩)
      exact ⟨a,b,(out ha).1,(out hb).1,hab,(out ha).2,(out hb).2⟩
    rw [← card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
    apply bad
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact witnesses x hx
    by_cases h : ∃ p ∈ F D, G.Adj p x
    · obtain ⟨p,hp,hpx⟩ := h
      obtain ⟨a,b,hpa,hpb,hab,ha,hb⟩ := witnesses p hp
      have hh : x ∈ F D ∪ S D := mem_union_right _ hx
      exact ⟨a,b,cl p (mem_filter.mp hp).1 x a hpx hpa (fun e => ha (e ▸ hh)),
        cl p (mem_filter.mp hp).1 x b hpx hpb (fun e => hb (e ▸ hh)),hab,ha,hb⟩
    obtain ⟨a,b,ha,hb,hab,hao,hbo⟩ := draw_feasible G U D x hx
    exact ⟨a,b,ha,hb,hab,fun hh => (mem_union.mp hh).elim (fun h' => h ⟨a,h',ha.symm⟩) hao,
      fun hh => (mem_union.mp hh).elim (fun h' => h ⟨b,h',hb.symm⟩) hbo⟩
  calc
    _ ≤ (∑ p ∈ E, (B.filter fun D => good G (insert p U) D p).card) +
        (∑ v ∈ U, (B.filter fun D => good G U D v).card) := add_le_add_left (sum_le_sum credit) _
    _ = ∑ D ∈ B, ((F D).card + (S D).card) := by
      simp only [F,S,card_filter,sum_add_distrib]
      congr 1 <;> rw [sum_comm]
    _ ≤ ∑ _ ∈ B, k := sum_le_sum fun D _ => bound D
    _ = _ := by simp [B,card_powersetCard]

def ranked (a b i : ℕ) := i+a + if b = 1 ∧ 3 ≤ i+a then 1 else 0

private theorem ranked_vertices {U : Finset α} (a b : ℕ)
    (hi : Set.InjOn G.numTrianglesAtVertex U)
    (hl : ∀ v ∈ U, a ≤ G.numTrianglesAtVertex v)
    (hskip : b = 1 → ∀ v ∈ U, G.numTrianglesAtVertex v ≠ 3)
    (hn : a ≤ 2) (hu : U.Nonempty) :
    ∃ f : ℕ → α, Set.InjOn f ↑(range U.card) ∧ (range U.card).image f = U ∧
      ∀ i ∈ range U.card, ranked a b i ≤ G.numTrianglesAtVertex (f i) := by
  let T := U.image G.numTrianglesAtVertex
  have ht : T.card = U.card := card_image_of_injOn hi
  let e := T.orderEmbOfFin ht
  have hex (i : Fin U.card) : ∃ x ∈ U, G.numTrianglesAtVertex x = e i :=
    mem_image.mp (T.orderEmbOfFin_mem ht i)
  choose g hg hg' using hex
  have hpos := card_pos.mpr hu
  let j (i : ℕ) : Fin U.card := ⟨min i (U.card-1),by omega⟩
  let f := fun i => g (j i)
  have hf : Set.InjOn f ↑(range U.card) := by
    intro x hx y hy he
    have heq : e (j x) = e (j y) := by rw [← hg',← hg',show g (j x) = g (j y) from he]
    have := congrArg Fin.val (e.injective heq)
    change x ∈ range U.card at hx
    change y ∈ range U.card at hy
    rw [mem_range] at hx hy
    simp only [j] at this
    omega
  refine ⟨f,hf,eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hg (j i))
    (by rw [card_image_of_injOn hf,card_range]),?_⟩
  intro i hi'
  rw [mem_range] at hi'
  have lower (k : ℕ) (h : k < U.card) : ranked a b k ≤ e ⟨k,h⟩ := by
    induction k with
    | zero =>
      have hh := hl _ (hg ⟨0,h⟩)
      rw [hg'] at hh
      unfold ranked; split <;> omega
    | succ k ih =>
      have hk : k < U.card := by omega
      have := (ih hk).trans_lt (e.strictMono
        (show (⟨k,hk⟩ : Fin U.card) < ⟨k+1,h⟩ from Nat.lt_succ_self _))
      have he (hb : b = 1) : e ⟨k+1,h⟩ ≠ 3 := by
        rw [← hg']; exact hskip hb _ (hg _)
      unfold ranked at *
      split_ifs at * <;> omega
  unfold f
  rw [hg',show j i = ⟨i,hi'⟩ from Fin.ext (min_eq_left (by omega))]
  exact lower i hi'


set_option maxHeartbeats 2000000 in
private theorem small_margin (a b n : ℕ) (ha : a = 1 ∨ a = 2) (hb : b ≤ 1)
    (hn : n+b+a = 31 ∨ n+b+a = 33) :
    bin n 11 * ((n+b+a)/2) < b * hits (n+1) 11 3 + (a-1)*hits (n+1) 11 2 +
      (sharpTotal n (ranked a b) n + (a-1)*100000) := by
  have hb' : b=0 ∨ b=1 := by omega
  have hn' : n = 31-(b+a) ∨ n = 33-(b+a) := by omega
  rcases hn' with rfl|rfl <;> rcases ha with rfl|rfl <;> rcases hb' with rfl|rfl <;>
    decide +kernel

set_option maxHeartbeats 1500000 in
theorem sample_31_33 (hm : (counts G).card = 31 ∨ (counts G).card = 33)
    (a : ℕ) (ha : a = 1 ∨ a = 2) (he : (counts G).card = (core G).card+a)
    (lo : ∀ v ∈ core G, a ≤ G.numTrianglesAtVertex v)
    (cap : ∀ v ∈ core G, G.numTrianglesAtVertex v ≤ (G.degree v-1).choose 2 + 2)
    (sharp : ∀ v ∈ core G, (∀ p, G.Adj v p → G.degree p = 3 → G.numTrianglesAtVertex p ≠ 3) →
      G.numTrianglesAtVertex v ≤ max (2*G.degree v-3) ((G.degree v-1).choose 2 + 1))
    (unique : Set.InjOn G.numTrianglesAtVertex (core G))
    (clique : ∀ p, G.degree p = 3 → G.numTrianglesAtVertex p = 3 →
      ∀ x y, G.Adj p x → G.Adj p y → x ≠ y → G.Adj x y)
    (L : Finset α) (hl : L.card = a-1) (hdL : ∀ x ∈ L, G.degree x = 2)
    (clL : ∀ p ∈ L, ∀ x y, G.Adj p x → G.Adj p y → x ≠ y → G.Adj x y)
    (hr : ∀ x ∈ L, ∃ y ∈ core G, G.Adj x y)
    (outside : ∀ p, G.degree p = 3 → G.numTrianglesAtVertex p = 3 → ∀ x ∈ L, ¬ G.Adj p x) :
    ∃ S, Feasible G S ∧ (counts G).card ≤ 2*S.card := by
  classical
  let P := (core G).filter (fun v => G.degree v = 3 ∧ G.numTrianglesAtVertex v = 3)
  let U := core G \ P
  let n := U.card
  let b := P.card
  have hb : b ≤ 1 := card_le_one.mpr fun x hx y hy =>
    unique (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  have hn : n+b+a = (counts G).card := by
    have hh : U.card + P.card = (core G).card := card_sdiff_add_card_eq_card (filter_subset _ _)
    rw [he,← hh]
  have hn₁ : 28 ≤ n := by omega
  have hn₂ : n ≤ 32 := by omega
  have hd : Disjoint L (core G) := Finset.disjoint_left.mpr fun x hx h =>
    (by have := (mem_core G).mp h; have := hdL x hx; omega)
  have hdP : Disjoint P L := hd.symm.mono_left (filter_subset _ _)
  have hi : ∀ x ∈ P ∪ L, ∀ y ∈ P ∪ L, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hxy.ne (card_le_one.mp hb x hx y hy)
    · exact outside x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2 y hy hxy
    · exact outside y (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2 x hx hxy.symm
    · exact hxy.ne (card_le_one.mp (by omega : L.card ≤ 1) x hx y hy)
  have hskip (h : b=1) (v) (hv : v ∈ U) : G.numTrianglesAtVertex v ≠ 3 := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by change 0 < b; omega)
    intro h3
    have eq : v = p := unique (mem_sdiff.mp hv).1 (mem_filter.mp hp).1
      (h3.trans (mem_filter.mp hp).2.2.symm)
    exact (mem_sdiff.mp hv).2 (eq.symm ▸ hp)
  obtain ⟨f,hf,hU,hf'⟩ := ranked_vertices G a b (U := U)
    (unique.mono (show U ⊆ core G from sdiff_subset)) (fun v hv => lo v (mem_sdiff.mp hv).1)
    hskip (by omega) (card_pos.mp (by change 0 < n; omega))
  let premium := fun v => if ∃ x ∈ L, G.Adj v x then 100000 else 0
  have prem : (a-1)*100000 ≤ ∑ v ∈ U, premium v := by
    by_cases h : a=1
    · simp [h]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨y,hy,hxy⟩ := hr x hx
    have hyU : y ∈ U := mem_sdiff.mpr ⟨hy,fun hpy =>
      hi x (mem_union_right _ hx) y (mem_union_left _ hpy) hxy⟩
    apply le_trans _ (single_le_sum (f := premium) (fun _ _ => Nat.zero_le _) hyU)
    rw [show premium y = 100000 from ite_eq_left ⟨x,hx,hxy.symm⟩]
    omega
  have credit (i) (hi' : i ∈ range n) :
      hits n 11 (sharpFloor (ranked a b i)) + premium (f i) ≤
        ((U.powersetCard 11).filter fun D => good G U D (f i)).card := by
    have hv : f i ∈ U := hU ▸ mem_image_of_mem f hi'
    obtain ⟨hv',hnot⟩ := mem_sdiff.mp hv
    have hdeg := (mem_core G).mp hv'
    have ht := hf' i hi'
    obtain ⟨hl',hu'⟩ := sharp_le (ranked a b i)
    by_cases had : ∃ x ∉ U, G.Adj (f i) x
    · obtain ⟨x,hx,hadj⟩ := had
      refine le_trans (Nat.add_le_add_left (show premium (f i) ≤ 100000 by
        unfold premium; split <;> omega) _) (supported_hits G rfl hn₁ hn₂ hv hx hadj ?_ hl' hu')
      by_contra! hh
      have : G.degree (f i) ≤ 8 := by omega
      have hc := cap _ hv'
      generalize G.degree (f i) = d at *
      interval_cases d <;> norm_num [Nat.choose] at hc <;> unfold sharpFloor at hh <;>
        split_ifs at hh <;> omega
    have hsafe (p) (hp : G.Adj (f i) p) (hdp : G.degree p = 3) : G.numTrianglesAtVertex p ≠ 3 :=
      fun htp => had ⟨p,fun h => (mem_sdiff.mp h).2 (mem_filter.mpr
        ⟨(mem_core G).mpr hdp.ge,hdp,htp⟩),hp⟩
    have hzero : premium (f i) = 0 := ite_eq_right fun ⟨x,hx,ha'⟩ =>
      had ⟨x,fun h => Finset.disjoint_left.mp hd hx (mem_sdiff.mp h).1,ha'⟩
    rw [hzero,add_zero]
    have hb' := sharp_bound G hdeg ht (fun h₁ h₂ => hnot (mem_filter.mpr ⟨hv',h₁,h₂⟩))
      (sharp _ hv' hsafe)
    exact hits_le G hv hb' (by change _ < n; omega) 11
  by_contra! fail
  have hdis : Disjoint (P ∪ L) U := Finset.disjoint_left.mpr fun _ hx hy =>
    (mem_union.mp hx).elim (mem_sdiff.mp hy).2
      (fun h => Finset.disjoint_left.mp hd h (mem_sdiff.mp hy).1)
  have htotal := extra_credit G U (P ∪ L) hdis hi (by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact clique p (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
    exact clL p h) (by
      intro p hp
      change _ ≤ n
      rcases mem_union.mp hp with h|h
      · have := (mem_filter.mp h).2.1; omega
      have := hdL p h; omega)
    ((counts G).card/2) (fun S hs => by have := fail S hs; omega)
  have heq : (∑ p ∈ P ∪ L, hits (n+1) 11 (G.degree p)) =
      b*hits (n+1) 11 3 + (a-1)*hits (n+1) 11 2 := by
    rw [sum_union hdP,sum_congr (s₂ := P) rfl (fun p hp =>
      congrArg (hits (n+1) 11) (mem_filter.mp hp).2.1),
      sum_congr (s₂ := L) rfl (fun p hp => congrArg (hits (n+1) 11) (hdL p hp)),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,hl]
  have hmargin := small_margin a b n ha hb (by omega)
  rw [bin_eq,sharpTotal_eq,← heq,hn] at hmargin
  apply hmargin.not_ge
  refine le_trans (add_le_add_right ?_ _) htotal
  have hsum := sum_le_sum credit
  rw [sum_add_distrib,← sum_image hf,hU,← sum_image (f := fun v =>
    ((U.powersetCard 11).filter fun D => good G U D v).card) hf,hU] at hsum
  exact le_trans (Nat.add_le_add_left prem _) hsum

end WrittenOnTheWallII.GraphConjecture384b
