module

public import Wowii384b.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

def side (W : Finset α) (c : α → Bool) (b : Bool) : Finset α :=
  W.filter (fun v => c v = b)

def cost (c : α → Bool) (v w : α) : ℕ :=
  if G.Adj v w ∧ c v = c w then 1 else 0

omit [Fintype α] [DecidableEq α] in
private theorem cost_comm (c : α → Bool) (v w : α) : cost G c v w = cost G c w v := by
  simp [cost, G.adj_comm, eq_comm]

def score (W : Finset α) (c : α → Bool) : ℕ :=
  ∑ v ∈ W, ∑ w ∈ W, cost G c v w

def MinimalCut (W P : Finset α) (c : α → Bool) : Prop :=
  ∀ d : α → Bool, (∀ v ∈ P, d v = c v) → score G W c ≤ score G W d

theorem exists_minimalCut (W P : Finset α) (pin : α → Bool) :
    ∃ c : α → Bool, (∀ v ∈ P, c v = pin v) ∧ MinimalCut G W P c := by
  classical
  let options := (univ : Finset (α → Bool)).filter (fun c => ∀ v ∈ P, c v = pin v)
  obtain ⟨c, hc, hm⟩ := exists_min_image options (score G W) ⟨pin, by simp [options]⟩
  have hpin : ∀ v ∈ P, c v = pin v := (mem_filter.mp hc).2
  exact ⟨c, hpin, fun d hd => hm d (mem_filter.mpr ⟨mem_univ _, fun v hv =>
    (hd v hv).trans (hpin v hv)⟩)⟩

def flip (B : Finset α) (c : α → Bool) (v : α) : Bool :=
  if v ∈ B then !c v else c v

omit [Fintype α] in
private theorem score_split (W B : Finset α) (hB : B ⊆ W) (c : α → Bool) :
    score G W c = score G B c + score G (W \ B) c +
      2 * (∑ v ∈ B, ∑ w ∈ W \ B, cost G c v w) := by
  have split (f : α → ℕ) : ∑ v ∈ W, f v = (∑ v ∈ B, f v) + ∑ v ∈ W \ B, f v := by
    rw [add_comm, sum_sdiff hB]
  have hswap : (∑ v ∈ W \ B, ∑ w ∈ B, cost G c v w) =
      ∑ v ∈ B, ∑ w ∈ W \ B, cost G c v w := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => cost_comm G c w v
  unfold score
  rw [split (fun v => ∑ w ∈ W, cost G c v w)]
  simp_rw [split (cost G c _)]
  rw [sum_add_distrib, sum_add_distrib, hswap]
  omega

omit [Fintype α] in
theorem MinimalCut.boundary {W P B : Finset α} {c : α → Bool} (hc : MinimalCut G W P c)
    (hB : B ⊆ W) (hdis : Disjoint B P) :
    (∑ v ∈ B, ∑ w ∈ W \ B, cost G c v w) ≤
      ∑ v ∈ B, ∑ w ∈ W \ B, cost G (flip B c) v w := by
  have hm := hc (flip B c) (fun v hv => ite_eq_right (fun hb => disjoint_left.mp hdis hb hv))
  rw [score_split G W B hB, score_split G W B hB] at hm
  have hs : score G B (flip B c) = score G B c := by
    exact sum_congr rfl fun v hv => sum_congr rfl fun w hw => by
      simp [cost, flip, hv, hw]
  have ht : score G (W \ B) (flip B c) = score G (W \ B) c := by
    exact sum_congr rfl fun v hv => sum_congr rfl fun w hw => by
      simp [cost, flip, (mem_sdiff.mp hv).2, (mem_sdiff.mp hw).2]
  omega

omit [Fintype α] in
theorem MinimalCut.branch_support {W P B : Finset α} {c : α → Bool} (hc : MinimalCut G W P c)
    {p u : α} (hB : B ⊆ W) (hp : p ∈ W \ B) (hu : u ∈ B) (hpu : G.Adj p u)
    (hdis : Disjoint B P)
    (hattach : ∀ v ∈ B, ∀ w ∈ W \ B, G.Adj v w → w = p) :
    ∃ v ∈ B, G.Adj p v ∧ c v ≠ c p := by
  by_contra! hn
  have he := hc.boundary G hB hdis
  have hzero : (∑ v ∈ B, ∑ w ∈ W \ B, cost G (flip B c) v w) = 0 := by
    apply sum_eq_zero
    intro v hv
    apply sum_eq_zero
    intro w hw
    by_cases ha : G.Adj v w
    · obtain rfl := hattach v hv w hw ha
      simp [cost, flip, hv, (mem_sdiff.mp hp).2, ha, hn v hv ha.symm]
    · simp [cost, ha]
  have hpos : 1 ≤ (∑ v ∈ B, ∑ w ∈ W \ B, cost G c v w) := by
    have hs := single_le_sum (f := fun v => ∑ w ∈ W \ B, cost G c v w)
      (fun _ _ => Nat.zero_le _) hu
    have ht := single_le_sum (f := fun w => cost G c u w) (fun _ _ => Nat.zero_le _) hp
    have hf : cost G c u p = 1 := by simp [cost, hpu.symm, hn u hu hpu]
    omega
  omega

theorem MinimalCut.local_bound {W P : Finset α} {c : α → Bool}
    (hc : MinimalCut G W P c) {v : α} (hv : v ∈ W) (hp : v ∉ P) :
    2 * ((side W c (c v)).filter (G.Adj v)).card ≤ G.degree v := by
  have h := hc.boundary G (B := {v}) (singleton_subset_iff.mpr hv) (by simpa using hp)
  simp only [sum_singleton] at h
  have hl : (∑ w ∈ W \ {v}, cost G c v w) =
      ((side W c (c v)).filter (G.Adj v)).card := by
    rw [show (∑ w ∈ W \ {v}, cost G c v w) =
        ((W \ {v}).filter (fun w => G.Adj v w ∧ c v = c w)).card by simp [cost]]
    simp only [side, filter_filter]
    apply congrArg Finset.card
    ext w
    by_cases e : w = v
    · subst w
      simp
    · simp [e, eq_comm, and_left_comm, and_comm]
  have hr : (∑ w ∈ W \ {v}, cost G (flip {v} c) v w) ≤
      ((G.neighborFinset v).filter (fun w => c w ≠ c v)).card := by
    rw [show (∑ w ∈ W \ {v}, cost G (flip {v} c) v w) =
        ((W \ {v}).filter (fun w => G.Adj v w ∧ flip {v} c v = flip {v} c w)).card by
      simp [cost]]
    apply card_le_card
    intro w hw
    obtain ⟨hw, ha, he⟩ := mem_filter.mp hw
    have hn : w ≠ v := by simpa using (mem_sdiff.mp hw).2
    refine mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr ha, fun hcv => ?_⟩
    simp [flip, hn, hcv] at he
  have hh := card_filter_add_card_filter_not (s := G.neighborFinset v) (p := fun w => c w = c v)
  have hsub : (side W c (c v)).filter (G.Adj v) ⊆
      (G.neighborFinset v).filter (fun w => c w = c v) := by
    simp only [side, filter_filter, subset_iff, mem_filter, G.mem_neighborFinset]
    tauto
  have hs := card_le_card hsub
  rw [card_neighborFinset_eq_degree] at hh
  change _ ≤ ((G.neighborFinset v).filter (fun w => ¬ c w = c v)).card at hr
  omega

theorem cut_free_support {W P D : Finset α} {c : α → Bool} {v : α} {b : Bool}
    (hc : MinimalCut G W P c) (hv : v ∈ W) (hp : v ∉ P)
    (hWD : Disjoint W D) (hb : c v = b)
    (hdeg : 3 ≤ (W.filter (G.Adj v)).card +
      2 * (G.neighborFinset v \ (W ∪ D)).card) :
    ∃ a z, G.Adj v a ∧ G.Adj v z ∧ a ≠ z ∧
      a ∉ side W c b ∪ D ∧ z ∉ side W c b ∪ D := by
  have h := hc.boundary G (B := {v}) (singleton_subset_iff.mpr hv) (by simpa using hp)
  simp only [sum_singleton] at h
  let N := W.filter (G.Adj v)
  let C := N.filter (fun w => c w ≠ c v)
  let F := G.neighborFinset v \ (W ∪ D)
  have hl : (∑ w ∈ W \ {v}, cost G c v w) =
      (N.filter (fun w => c w = c v)).card := by
    simp only [cost, N, filter_filter]
    rw [show (∑ w ∈ W \ {v}, if G.Adj v w ∧ c v = c w then 1 else 0) =
      ((W \ {v}).filter (fun w => G.Adj v w ∧ c v = c w)).card by simp]
    congr 1
    ext w
    by_cases e : w = v
    · subst w
      simp
    · simp [e, eq_comm, and_left_comm, and_comm]
  have hr : (∑ w ∈ W \ {v}, cost G (flip {v} c) v w) = C.card := by
    rw [show (∑ w ∈ W \ {v}, cost G (flip {v} c) v w) =
        ((W \ {v}).filter (fun w => G.Adj v w ∧ flip {v} c v = flip {v} c w)).card by
      simp [cost]]
    congr 1
    ext w
    by_cases e : w = v
    · subst w
      simp [C, N]
    · simp only [C, N, mem_filter, mem_sdiff, mem_singleton, e, not_false_eq_true,
        and_true, flip, ite_true, ite_false]
      cases c v <;> cases c w <;> simp
  rw [hl, hr] at h
  have hs := card_filter_add_card_filter_not (s := N) (p := fun w => c w = c v)
  change _ + C.card = N.card at hs
  have hd : Disjoint C F := disjoint_left.mpr fun w hw hf =>
    (mem_sdiff.mp hf).2 (mem_union_left _ (mem_filter.mp (mem_filter.mp hw).1).1)
  obtain ⟨a, ha, z, hz, haz⟩ := one_lt_card.mp (show 1 < (C ∪ F).card by
    rw [card_union_of_disjoint hd]
    change 3 ≤ N.card + 2 * F.card at hdeg
    omega)
  have witness (w : α) (hw : w ∈ C ∪ F) : G.Adj v w ∧ w ∉ side W c b ∪ D := by
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨hn, hne⟩ := mem_filter.mp hw
      obtain ⟨hw, hadj⟩ := mem_filter.mp hn
      exact ⟨hadj, fun hm => (mem_union.mp hm).elim
        (fun hm => hne ((mem_filter.mp hm).2.trans hb.symm))
        (fun hm => disjoint_left.mp hWD hw hm)⟩
    · obtain ⟨hw, hout⟩ := mem_sdiff.mp hw
      exact ⟨(G.mem_neighborFinset v w).mp hw, fun hm => hout ((mem_union.mp hm).elim
        (fun hm => mem_union_left _ (mem_filter.mp hm).1) (mem_union_right _))⟩
  exact ⟨a, z, (witness a ha).1, (witness z hz).1, haz, (witness a ha).2, (witness z hz).2⟩

theorem feasible_of_local_bound {W : Finset α} {c : α → Bool} {v : α}
    (hd : 3 ≤ G.degree v)
    (hb : 2 * ((side W c (c v)).filter (G.Adj v)).card ≤ G.degree v) :
    ∃ a b : α, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      a ∉ side W c (c v) ∧ b ∉ side W c (c v) := by
  let N := G.neighborFinset v
  have hsame : N.filter (fun w => w ∈ side W c (c v)) =
      (side W c (c v)).filter (G.Adj v) := by
    ext w
    simp [N, and_comm]
  have hs := card_filter_add_card_filter_not (s := N) (p := fun w => w ∈ side W c (c v))
  rw [hsame] at hs
  change _ + _ = G.degree v at hs
  obtain ⟨a, ha, b, hb', hab⟩ := one_lt_card.mp (show 1 < (N.filter
      (fun w => w ∉ side W c (c v))).card by omega)
  obtain ⟨ha, hav⟩ := mem_filter.mp ha
  obtain ⟨hb', hbv⟩ := mem_filter.mp hb'
  exact ⟨a, b, (G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hb', hab, hav, hbv⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem large_side {W : Finset α} {c : α → Bool}
    (h : ∀ b, Feasible G (side W c b)) :
    ∃ S, Feasible G S ∧ W.card ≤ 2 * S.card := by
  have he : side W c true = W.filter (fun v => ¬ c v = false) := by
    ext v
    simp [side]
  have hm := card_filter_add_card_filter_not (s := W) (p := fun v => c v = false)
  change (side W c false).card + _ = W.card at hm
  rw [← he] at hm
  by_cases hh : W.card ≤ 2 * (side W c false).card
  · exact ⟨_, h false, hh⟩
  · exact ⟨_, h true, by omega⟩

theorem core_cut : ∃ S, Feasible G S ∧ (core G).card ≤ 2 * S.card := by
  obtain ⟨c, _, hc⟩ := exists_minimalCut G (core G) ∅ (fun _ => false)
  apply large_side G (W := core G) (c := c)
  intro b v hv
  have ⟨hvW, he⟩ := mem_filter.mp hv
  have hl := hc.local_bound G hvW (notMem_empty v)
  simpa [he] using feasible_of_local_bound G ((mem_core G).mp hvW) hl

end WrittenOnTheWallII.GraphConjecture384b
