module

public import Wowii384b.JointEarData

@[expose] public section

/-! S4.1 and S4.3: per-vertex options and flow totals. -/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset UniformCert OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]


/-! ## Generic list helpers -/

private theorem dotZ_append (c b1 b2 : List ℤ) :
    dotZ c (b1 ++ b2) = dotZ c b1 + dotZ (c.drop b1.length) b2 := by
  induction b1 generalizing c with
  | nil => simp [dotZ]
  | cons x xs ih =>
    cases c with
    | nil => simp [dotZ]
    | cons c0 cs => simp only [List.cons_append, dotZ, ih, List.length_cons, List.drop_succ_cons]; ring

private theorem sum_dotZ_map {ι β : Type*} (U : Finset ι) (c : List ℤ) (l : List β) (h : ι → β → ℤ) :
    ∑ v ∈ U, dotZ c (l.map (h v)) = dotZ c (l.map fun z => ∑ v ∈ U, h v z) := by
  induction l generalizing c with
  | nil => simp [dotZ]
  | cons z zs ih =>
    cases c with
    | nil => simp [dotZ]
    | cons c0 cs => simp only [List.map_cons, dotZ]; rw [sum_add_distrib, ← mul_sum, ih]

private theorem tot_eq_sum (xs : List ℕ) (bs : List Bool) (n : ℕ) (hn : xs.length ≤ n) :
    tot xs bs = ∑ k ∈ range n, if bs.getD k false = true then xs.getD k 0 else 0 := by
  induction xs generalizing bs n with
  | nil => cases bs <;> simp [tot]
  | cons x xs ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    cases bs with
    | nil => simp [tot]
    | cons b bs =>
      rw [sum_range_succ', tot, ih bs n (by simp at hn; omega)]
      simp [add_comm]

private theorem listSum_range (n : ℕ) (F : ℕ → ℕ) : ((List.range n).map F).sum = ∑ i ∈ range n, F i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

private theorem listFilter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ((range n).filter fun i => p i = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter, List.toFinset_range]

private theorem getD_eq_get {β : Type*} (l : List β) (d : β) {n : ℕ} (hn : n < l.length) : l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, hn]

private theorem foldl_max_le (l : List ℕ) (m acc : ℕ) (hacc : acc ≤ m) (hl : ∀ z ∈ l, z ≤ m) :
    l.foldl max acc ≤ m := by
  induction l generalizing acc with
  | nil => simpa
  | cons z zs ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hacc (hl z (by simp))) (fun w hw => hl w (by simp [hw]))

/-! ## Structural facts about `JointData` -/

namespace JointData
variable {s : JSpec} (D : JointData G s)

include D in
private theorem sizes_len : s.sizes.length = s.types.length := by
  rw [← D.groups_card, List.length_map, D.groups_len]

include D in
private theorem piv_len : D.piv.length = s.pivots.length := by
  rw [← D.piv_counts, List.length_map]

private theorem mem_U {v : α} : v ∈ D.U ↔ v ∈ core G ∧ v ∉ D.piv := by
  simp [U, List.mem_toFinset]

theorem gidx_spec {v : α} (hv : v ∈ D.U) :
    D.gidx v < D.groups.length ∧ v ∈ D.groups.getD (D.gidx v) ∅ := by
  have h : ∃ a < D.groups.length, v ∈ D.groups.getD a ∅ := (D.groups_cover v).mp (D.mem_U.mp hv)
  unfold gidx
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private theorem mem_group_U {a : ℕ} {v : α} (ha : a < D.groups.length) (hv : v ∈ D.groups.getD a ∅) :
    v ∈ D.U :=
  D.mem_U.mpr ((D.groups_cover v).mpr ⟨a, ha, hv⟩)

private theorem gidx_eq {a : ℕ} {v : α} (ha : a < D.groups.length) (hv : v ∈ D.groups.getD a ∅) :
    D.gidx v = a := by
  obtain ⟨h1, h2⟩ := D.gidx_spec (D.mem_group_U ha hv)
  by_contra hne
  exact Finset.disjoint_left.mp (D.groups_disj _ h1 _ ha hne) h2 hv

private theorem filter_gidx {a : ℕ} (ha : a < D.groups.length) :
    D.U.filter (fun v => D.gidx v = a) = D.groups.getD a ∅ := by
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨hv, rfl⟩
    exact (D.gidx_spec hv).2
  · intro hv
    exact ⟨D.mem_group_U ha hv, D.gidx_eq ha hv⟩

private theorem Zof_length (v : α) : (D.Zof v).length = D.groups.length := by simp [Zof]

private theorem Zof_getD (v : α) {i : ℕ} (hi : i < D.groups.length) :
    (D.Zof v).getD i 0 = (G.neighborFinset v ∩ D.groups.getD i ∅).card := by
  rw [getD_eq_get _ _ (by rw [Zof_length]; exact hi)]
  simp [Zof]

private theorem sizes_getD {i : ℕ} (hi : i < D.groups.length) :
    s.sizes.getD i 0 = (D.groups.getD i ∅).card := by
  rw [← D.groups_card, getD_eq_get _ _ (by simpa using hi), List.getElem_map,
    getD_eq_get _ _ hi]

private theorem sum_groups (v : α) (f : ℕ → Prop) [DecidablePred f] :
    ∑ a ∈ range D.groups.length, (if f a then (G.neighborFinset v ∩ D.groups.getD a ∅).card else 0) =
      (G.neighborFinset v ∩ D.U.filter (fun w => f (D.gidx w))).card := by
  rw [← sum_filter]
  have : G.neighborFinset v ∩ D.U.filter (fun w => f (D.gidx w)) =
      ((range D.groups.length).filter f).biUnion (fun a => G.neighborFinset v ∩ D.groups.getD a ∅) := by
    ext w
    simp only [mem_inter, mem_filter, mem_biUnion, mem_range]
    constructor
    · rintro ⟨hw, hwU, hf⟩
      exact ⟨D.gidx w, ⟨(D.gidx_spec hwU).1, hf⟩, hw, (D.gidx_spec hwU).2⟩
    · rintro ⟨a, ⟨ha, hf⟩, hw, hwa⟩
      exact ⟨hw, D.mem_group_U ha hwa, by rw [D.gidx_eq ha hwa]; exact hf⟩
  rw [this, card_biUnion]
  intro a ha b hb hab
  exact (D.groups_disj a (mem_range.mp (mem_filter.mp ha).1) b (mem_range.mp (mem_filter.mp hb).1)
    hab).mono inter_subset_right inter_subset_right

private theorem tot_Zof (v : α) (f : ℕ → Bool) :
    tot (D.Zof v) (s.types.map f) =
      (G.neighborFinset v ∩ D.U.filter (fun w => f (s.tyOf (D.gidx w)) = true)).card := by
  rw [tot_eq_sum _ _ D.groups.length (le_of_eq (D.Zof_length v)),
    ← D.sum_groups v (fun a => f (s.tyOf a) = true)]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_range.mp ha
  have hat : a < s.types.length := D.groups_len ▸ ha'
  rw [D.Zof_getD v ha', getD_eq_get _ _ (by simpa using hat), List.getElem_map]
  simp [JSpec.tyOf, hat]

private theorem Zof_sum (v : α) : (D.Zof v).sum = (G.neighborFinset v ∩ D.U).card := by
  have h := D.sum_groups v (fun _ => True)
  simp only [ite_true] at h
  rw [show D.U.filter (fun _ => True) = D.U from filter_true_of_mem (fun _ _ => trivial)] at h
  rw [← h, Zof, listSum_range]

private theorem x_not_piv : D.x ∉ D.piv := by
  intro h
  have hu := D.piv_set.unsup D.x (List.mem_toFinset.mpr h)
  have he : D.e₁ ∈ G.neighborFinset D.x := (G.mem_neighborFinset _ _).mpr D.he₁x.symm
  rw [hu] at he
  have hlow : D.e₁ ∈ lowTri G := by rw [D.ear_one]; exact mem_singleton_self _
  exact ((mem_lowTri G).mp hlow).1 (mem_filter.mp he).1

private theorem y_not_piv : D.y ∉ D.piv := by
  intro h
  have hu := D.piv_set.unsup D.y (List.mem_toFinset.mpr h)
  have he : D.e₁ ∈ G.neighborFinset D.y := (G.mem_neighborFinset _ _).mpr D.he₁y.symm
  rw [hu] at he
  have hlow : D.e₁ ∈ lowTri G := by rw [D.ear_one]; exact mem_singleton_self _
  exact ((mem_lowTri G).mp hlow).1 (mem_filter.mp he).1

private theorem x_U : D.x ∈ D.U := D.mem_U.mpr ⟨D.hx, D.x_not_piv⟩
private theorem y_U : D.y ∈ D.U := D.mem_U.mpr ⟨D.hy, D.y_not_piv⟩

private theorem piv_nbr_U {i : ℕ} (hi : i < D.piv.length) {w : α} (hw : G.Adj D.piv[i] w) : w ∈ D.U := by
  have hp : D.piv[i] ∈ D.piv.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
  have hwN : w ∈ G.neighborFinset D.piv[i] := (G.mem_neighborFinset _ _).mpr hw
  rw [D.piv_set.unsup _ hp] at hwN
  refine D.mem_U.mpr ⟨(mem_filter.mp hwN).1, fun hwp => ?_⟩
  exact D.piv_set.indep _ hp w (List.mem_toFinset.mpr hwp) hw

private theorem filter_bit_piv {i : ℕ} (hi : i < D.piv.length) :
    D.U.filter (fun w => bit (s.tyOf (D.gidx w)) i = true) = G.neighborFinset D.piv[i] := by
  ext w
  simp only [mem_filter, mem_neighborFinset]
  constructor
  · rintro ⟨hw, hb⟩
    obtain ⟨h1, h2⟩ := D.gidx_spec hw
    exact ((D.mask_piv _ h1 w h2 i hi).mpr hb).symm
  · intro hw
    have hwU := D.piv_nbr_U hi hw
    obtain ⟨h1, h2⟩ := D.gidx_spec hwU
    exact ⟨hwU, (D.mask_piv _ h1 w h2 i hi).mp hw.symm⟩

private theorem filter_bit3 :
    D.U.filter (fun w => bit (s.tyOf (D.gidx w)) 3 = true) = {D.x, D.y} := by
  ext w
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hw, hb⟩
    obtain ⟨h1, h2⟩ := D.gidx_spec hw
    exact (D.mask_end _ h1 w h2).mpr hb
  · intro hw
    have hwU : w ∈ D.U := by rcases hw with rfl | rfl; exacts [D.x_U, D.y_U]
    obtain ⟨h1, h2⟩ := D.gidx_spec hwU
    exact ⟨hwU, (D.mask_end _ h1 w h2).mp hw⟩

private theorem filter_bit2 : D.U.filter (fun w => bit (s.tyOf (D.gidx w)) 2 = true) = ∅ := by
  ext w
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hw hb
  rw [D.mask_A _ (D.gidx_spec hw).1] at hb
  exact Bool.false_ne_true hb

private theorem tot_inT (v : α) {i : ℕ} (hi : i < D.piv.length) :
    tot (D.Zof v) (s.inT i) = (G.neighborFinset v ∩ G.neighborFinset D.piv[i]).card := by
  unfold JSpec.inT
  rw [D.tot_Zof, D.filter_bit_piv hi]

private theorem tot_inB (v : α) : tot (D.Zof v) s.inB = (G.neighborFinset v ∩ {D.x, D.y}).card := by
  unfold JSpec.inB
  rw [D.tot_Zof, D.filter_bit3]

private theorem tot_inA (v : α) : tot (D.Zof v) s.inA = 0 := by
  unfold JSpec.inA
  rw [D.tot_Zof, D.filter_bit2, inter_empty, card_empty]

private theorem card_inter_pair (v : α) :
    (G.neighborFinset v ∩ {D.x, D.y}).card =
      (if G.Adj v D.x then 1 else 0) + (if G.Adj v D.y then 1 else 0) := by
  have hne : D.x ≠ D.y := D.hxy.ne
  rw [inter_comm, ← filter_mem_eq_inter, filter_insert, filter_singleton]
  simp only [mem_neighborFinset]
  split_ifs <;> simp [hne]

private theorem piv_getD {i : ℕ} (hi : i < D.piv.length) : D.piv.getD i D.x = D.piv[i] := getD_eq_get _ _ hi

private theorem sum_piv (g : α → ℕ) :
    ∑ p ∈ D.piv.toFinset, g p = ∑ i ∈ range D.piv.length, g (D.piv.getD i D.x) := by
  rw [List.sum_toFinset _ D.piv_nodup]
  have hl : (List.range D.piv.length).map (fun i => D.piv.getD i D.x) = D.piv :=
    List.ext_getElem (by simp) (fun i h1 h2 => by simp [List.getElem?_eq_getElem h2])
  conv_lhs => rw [← hl]
  rw [List.map_map, listSum_range]
  rfl

private theorem card_piv_filter (Q : α → Prop) [DecidablePred Q] :
    (D.piv.toFinset.filter Q).card = ((range D.piv.length).filter fun i => Q (D.piv.getD i D.x)).card := by
  rw [card_filter, card_filter, D.sum_piv]

private theorem pivots_getD {i : ℕ} (hi : i < D.piv.length) :
    s.pivots.getD i 0 = G.numTrianglesAtVertex D.piv[i] := by
  rw [← D.piv_counts, getD_eq_get _ _ (by simpa using hi), List.getElem_map]

private theorem jOf_eq {v : α} (hv : v ∈ D.U) :
    s.jOf (D.gidx v) = (D.piv.toFinset.filter (G.Adj v)).card := by
  obtain ⟨h1, h2⟩ := D.gidx_spec hv
  rw [D.card_piv_filter, JSpec.jOf, List.countP_eq_length_filter, listFilter_range, card_filter, card_filter,
    show 2 = D.piv.length + (2 - D.piv.length) by have := D.piv_le2; omega, sum_range_add]
  have hIco : ∑ i ∈ range (2 - D.piv.length),
      (if bit (s.tyOf (D.gidx v)) (D.piv.length + i) = true then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [D.mask_unused _ h1 (D.piv.length + i) (by omega) (by omega)]
    simp
  rw [hIco, add_zero]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [D.piv_getD hi']
  simp only [D.mask_piv _ h1 v h2 i hi']

private theorem links_eq {v : α} (hv : v ∈ D.U) :
    (s.linksOf (D.gidx v) (D.Zof v)).sum =
      ∑ p ∈ D.piv.toFinset.filter (G.Adj v), (G.neighborFinset v ∩ G.neighborFinset p).card := by
  obtain ⟨h1, h2⟩ := D.gidx_spec hv
  rw [sum_filter, D.sum_piv, JSpec.linksOf, listSum_range, ← D.piv_len]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [D.piv_getD hi', D.tot_inT v hi']
  simp only [D.mask_piv _ h1 v h2 i hi']

private theorem cp_pred_imp {i : ℕ} (hi : i < D.piv.length)
    (h : ((List.range s.types.length).all fun g =>
      !(bit (s.types.getD g 0) 3) || bit (s.types.getD g 0) i) = true) :
    G.Adj D.piv[i] D.x ∧ G.Adj D.piv[i] D.y := by
  rw [List.all_eq_true] at h
  have key : ∀ w, (w = D.x ∨ w = D.y) → G.Adj D.piv[i] w := by
    intro w hw
    have hwU : w ∈ D.U := by rcases hw with rfl | rfl; exacts [D.x_U, D.y_U]
    obtain ⟨h1, h2⟩ := D.gidx_spec hwU
    have hb3 := (D.mask_end _ h1 w h2).mp hw
    have hg := h (D.gidx w) (List.mem_range.mpr (D.groups_len ▸ h1))
    have hbi : bit (s.tyOf (D.gidx w)) i = true := by
      unfold JSpec.tyOf at hb3 ⊢
      rw [hb3] at hg
      simpa using hg
    exact ((D.mask_piv _ h1 w h2 i hi).mpr hbi).symm
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

private theorem cp_pred_of {i : ℕ} (hi : i < D.piv.length)
    (hne : ∀ g < D.groups.length, (D.groups.getD g ∅).Nonempty)
    (hxy : G.Adj D.piv[i] D.x ∧ G.Adj D.piv[i] D.y) :
    ((List.range s.types.length).all fun g =>
      !(bit (s.types.getD g 0) 3) || bit (s.types.getD g 0) i) = true := by
  rw [List.all_eq_true]
  intro g hg
  have hg' : g < D.groups.length := by rw [D.groups_len]; exact List.mem_range.mp hg
  obtain ⟨w, hw⟩ := hne g hg'
  have himp : bit (s.types.getD g 0) 3 = true → bit (s.types.getD g 0) i = true := by
    intro hb
    have hwxy := (D.mask_end g hg' w hw).mpr hb
    have hadj : G.Adj w D.piv[i] := by
      rcases hwxy with rfl | rfl
      exacts [hxy.1.symm, hxy.2.symm]
    exact (D.mask_piv g hg' w hw i hi).mp hadj
  cases hb : bit (s.types.getD g 0) 3 <;> simp_all

private theorem commonPivots_le :
    s.commonPivots ≤ (D.piv.toFinset.filter fun p => G.Adj p D.x ∧ G.Adj p D.y).card := by
  rw [JSpec.commonPivots, listFilter_range, D.card_piv_filter, ← D.piv_len]
  apply card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  have hi' := mem_range.mp hi.1
  refine ⟨hi.1, ?_⟩
  rw [D.piv_getD hi']
  exact D.cp_pred_imp hi' hi.2

theorem commonPivots_eq (hne : ∀ g < D.groups.length, (D.groups.getD g ∅).Nonempty) :
    s.commonPivots = (D.piv.toFinset.filter fun p => G.Adj p D.x ∧ G.Adj p D.y).card := by
  refine le_antisymm D.commonPivots_le ?_
  rw [JSpec.commonPivots, listFilter_range, D.card_piv_filter, ← D.piv_len]
  apply card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  have hi' := mem_range.mp hi.1
  refine ⟨hi.1, D.cp_pred_of hi' hne ?_⟩
  rw [← D.piv_getD hi']
  exact hi.2

theorem common_count :
    ((D.U.filter fun v => G.Adj v D.x ∧ G.Adj v D.y).card) +
        (D.piv.toFinset.filter fun p => G.Adj p D.x ∧ G.Adj p D.y).card =
      (coreNeighbors G D.x ∩ coreNeighbors G D.y).card :=
  common_ordinary G D.piv_set (fun h => D.x_not_piv (List.mem_toFinset.mp h))
    (fun h => D.y_not_piv (List.mem_toFinset.mp h))

theorem inB_two (v : α) :
    tot (D.Zof v) s.inB = 2 ↔ (G.Adj v D.x ∧ G.Adj v D.y) := by
  rw [D.tot_inB, D.card_inter_pair]
  split_ifs <;> simp_all

end JointData

/-- `vertex_option` under the two extra hypotheses it needs (see the report). -/
theorem JointData.vertex_option_aux (hE : EarCore G) {s : JSpec} (D : JointData G s)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (hdeg : s.pivots = [] → s.degree = 4) {v : α} (hv : v ∈ D.U) :
    D.Zof v ∈ vecs (s.Mof (D.gidx v)) ∧ optSkip s (remainingOf s) (D.gidx v) (D.Zof v) = false ∧
      D.bOf v ∈ bRange s (D.gidx v) (D.Zof v) ∧ skipB s (D.gidx v) (D.Zof v) (D.bOf v) = false ∧
      G.numTrianglesAtVertex v ≤ optCap s (D.gidx v) (D.Zof v) (D.bOf v) ∧
      (decide (4 ≤ s.tyOf (D.gidx v)) = true ↔ (v = D.x ∨ v = D.y)) ∧
      D.gidx v < s.types.length := by
  obtain ⟨haL, hva⟩ := D.gidx_spec hv
  have hvC : v ∈ core G := (D.mem_U.mp hv).1
  have hvP : v ∉ D.piv.toFinset := fun h => (D.mem_U.mp hv).2 (List.mem_toFinset.mp h)
  have hkind := D.kind_one
  have hbit3 : bit (s.tyOf (D.gidx v)) 3 = true ↔ (v = D.x ∨ v = D.y) := (D.mask_end _ haL v hva).symm
  have hbit2 := D.mask_A _ haL
  have hge : 4 ≤ s.tyOf (D.gidx v) ↔ (v = D.x ∨ v = D.y) := (D.mask_ge _ haL).trans hbit3
  have hxy := D.hxy
  have hneq : D.x ≠ D.y := hxy.ne
  set P := D.piv.toFinset with hPdef
  have hPC : P ⊆ core G := D.piv_set.core
  -- core degree
  have hcNP : coreNeighbors G v \ P = G.neighborFinset v ∩ D.U := by
    ext w
    simp only [coreNeighbors, mem_sdiff, mem_filter, mem_inter, mem_neighborFinset, JointData.U, hPdef]
    tauto
  have hcN : coreNeighbors G v = (G.neighborFinset v ∩ D.U) ∪ P.filter (G.Adj v) := by
    rw [← hcNP]
    ext w
    simp only [mem_union, mem_sdiff, mem_filter, coreNeighbors]
    constructor
    · intro h
      by_cases hw : w ∈ P
      · exact Or.inr ⟨hw, h.2⟩
      · exact Or.inl ⟨h, hw⟩
    · rintro (h | h)
      · exact h.1
      · exact ⟨hPC h.1, h.2⟩
  have hdisj : Disjoint (G.neighborFinset v ∩ D.U) (P.filter (G.Adj v)) := by
    rw [← hcNP]
    exact disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h1).2 (mem_filter.mp h2).1
  have hd : (D.Zof v).sum + s.jOf (D.gidx v) = (coreNeighbors G v).card := by
    rw [D.Zof_sum, D.jOf_eq hv, hcN, card_union_of_disjoint hdisj]
  have hZs : (D.Zof v).sum = (coreNeighbors G v \ P).card := by rw [D.Zof_sum, hcNP]
  -- triangle count
  have hbOf : D.bOf v = if v = D.x ∨ v = D.y then 1 else 0 := rfl
  have he₁ : D.e₁ ∈ lowTri G := by rw [D.ear_one]; exact mem_singleton_self _
  have hadje : G.Adj v D.e₁ ↔ (v = D.x ∨ v = D.y) := by
    rw [G.adj_comm, ← G.mem_neighborFinset, D.hNe₁]
    simp
  have hear : ((lowTri G).filter (G.Adj v)).card = D.bOf v := by
    rw [D.ear_one, filter_singleton, hbOf]
    by_cases h : v = D.x ∨ v = D.y
    · rw [ite_eq_left (hadje.mpr h), ite_eq_left h, card_singleton]
    · rw [ite_eq_right (fun h' => h (hadje.mp h')), ite_eq_right h, card_empty]
  have ht : G.numTrianglesAtVertex v = (coreTri G v).card + D.bOf v := by
    rw [(earCore_counts_and_ears G hE hvC).1, hear]
  have ht2 := hE.ge_two v hvC
  have hb1 : D.bOf v ≤ 1 := by rw [hbOf]; split_ifs <;> omega
  have hch : (coreTri G v).card ≤ (coreNeighbors G v).card.choose 2 := by
    have h0 := coreTri_le_joint G (P := ∅) ⟨empty_subset _, by simp, by simp⟩ hvC (notMem_empty v)
    simpa using h0
  -- endpoint counts
  have hyc : tot (D.Zof v) s.inB = (if G.Adj v D.x then 1 else 0) + (if G.Adj v D.y then 1 else 0) := by
    rw [D.tot_inB, D.card_inter_pair]
  set Q := (coreNeighbors G D.x ∩ coreNeighbors G D.y).card with hQdef
  have hq := D.hq
  rw [← hQdef] at hq
  -- non-endpoints see no ear, so their whole neighborhood is in the core
  have hnonend : ¬ (v = D.x ∨ v = D.y) → G.neighborFinset v = coreNeighbors G v := by
    intro h
    have hext := hE.ext_eq_ears v hvC
    have hemp : (lowTri G).filter (G.Adj v) = ∅ := by
      rw [D.ear_one, filter_singleton, ite_eq_right (fun h' => h (hadje.mp h'))]
    rw [hemp] at hext
    ext w
    simp only [coreNeighbors, mem_filter, mem_neighborFinset]
    constructor
    · intro hw
      refine ⟨?_, hw⟩
      by_contra hwc
      have : w ∈ G.neighborFinset v \ core G := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hw, hwc⟩
      rw [hext] at this
      exact notMem_empty w this
    · exact fun hw => hw.2
  have hd3 : 3 ≤ (coreNeighbors G v).card + D.bOf v := by
    by_contra hlt
    have hc2 : ∀ d : ℕ, d ≤ 2 → d.choose 2 ≤ d - 1 := by
      intro d hd
      interval_cases d <;> decide
    have := hc2 _ (by omega : (coreNeighbors G v).card ≤ 2)
    omega
  have hd4 : D.bOf v = 0 → 4 ≤ (coreNeighbors G v).card := by
    intro hb0
    have hne : ¬ (v = D.x ∨ v = D.y) := fun h => by rw [hbOf, ite_eq_left h] at hb0; exact one_ne_zero hb0
    by_contra hlt
    have h3 : (coreNeighbors G v).card = 3 := by omega
    have hpiv : v ∈ pivots G := by
      rw [mem_pivots]
      refine ⟨hvC, ?_, (hnonend hne).symm⟩
      rw [← G.card_neighborFinset_eq_degree, hnonend hne, h3]
    rcases D.regime with ⟨_, hreg⟩ | ⟨_, hreg, _⟩
    · rw [← hreg] at hpiv
      exact hvP hpiv
    · rw [hreg] at hpiv
      exact notMem_empty v hpiv
  have hd5 : D.bOf v = 0 → s.pivots = [] → 5 ≤ (coreNeighbors G v).card := by
    intro hb0 hp0
    have hne : ¬ (v = D.x ∨ v = D.y) := fun h => by rw [hbOf, ite_eq_left h] at hb0; exact one_ne_zero hb0
    rcases D.regime with ⟨hd3', _⟩ | ⟨_, _, hreg⟩
    · have := hdeg hp0
      omega
    · push Not at hne
      exact hreg hp0 v hvC hne.1 hne.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the neighbor vector is admissible
    have hlenM : (s.Mof (D.gidx v)).length = D.groups.length := by
      simp [JSpec.Mof, D.sizes_len, D.groups_len]
    rw [mem_vecs]
    refine ⟨by rw [D.Zof_length, hlenM], fun i hi => ?_⟩
    have hiG : i < D.groups.length := by rwa [D.Zof_length] at hi
    have hiS : i < s.sizes.length := by rw [D.sizes_len, ← D.groups_len]; exact hiG
    have hM : (s.Mof (D.gidx v)).getD i 0 = s.sizes.getD i 0 - (if i = D.gidx v then 1 else 0) := by
      rw [getD_eq_get _ _ (by rw [hlenM]; exact hiG)]
      simp [JSpec.Mof]
    rw [hM, D.Zof_getD v hiG, D.sizes_getD hiG]
    split_ifs with hia
    · subst hia
      rw [← card_erase_of_mem hva]
      apply card_le_card
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨fun h => G.irrefl ((G.mem_neighborFinset _ _).mp (h ▸ hw1)), hw2⟩
    · simpa using card_le_card (inter_subset_right (s₁ := G.neighborFinset v))
  · -- no skip fires
    have hrem : remainingOf s = (Int.ofNat s.q - Int.ofNat s.commonPivots).toNat := by
      simp [remainingOf, hkind]
    have hyx : D.y ∈ coreNeighbors G D.x := mem_filter.mpr ⟨D.hy, hxy⟩
    have hxy' : D.x ∈ coreNeighbors G D.y := mem_filter.mpr ⟨D.hx, hxy.symm⟩
    have hP1 : bit (s.tyOf (D.gidx v)) 3 = true → tot (D.Zof v) s.inB = 1 := by
      intro hb
      rw [hyc]
      rcases hbit3.mp hb with rfl | rfl
      · simp [hxy]
      · simp [hxy.symm]
    have hP2 : bit (s.tyOf (D.gidx v)) 3 = true → s.q + 1 ≤ (D.Zof v).sum + s.jOf (D.gidx v) := by
      intro hb
      rw [hd]
      have hQ1 : Q + 1 ≤ (coreNeighbors G v).card := by
        rcases hbit3.mp hb with rfl | rfl
        · have hnot : D.y ∉ coreNeighbors G D.x ∩ coreNeighbors G D.y := fun h =>
            G.irrefl (mem_filter.mp (mem_inter.mp h).2).2
          rw [hQdef, ← card_insert_of_notMem hnot]
          exact card_le_card (insert_subset hyx inter_subset_left)
        · have hnot : D.x ∉ coreNeighbors G D.x ∩ coreNeighbors G D.y := fun h =>
            G.irrefl (mem_filter.mp (mem_inter.mp h).1).2
          rw [hQdef, ← card_insert_of_notMem hnot]
          exact card_le_card (insert_subset hxy' inter_subset_right)
      omega
    have hP3 : tot (D.Zof v) s.inB = 2 → s.q < 3 → remainingOf s ≠ 0 := by
      intro h2 hq3
      have hO : 0 < (D.U.filter fun w => G.Adj w D.x ∧ G.Adj w D.y).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, (D.inB_two v).mp h2⟩⟩
      have hcount := D.common_count
      have hcp := D.commonPivots_le
      rw [← hQdef] at hcount
      rw [hrem]
      simp only [Int.ofNat_eq_natCast]
      omega
    have hP4 : ∀ i < s.pivots.length, bit (s.tyOf (D.gidx v)) i = true →
        s.pivots.getD i 0 - chooseF (s.degree - 1) 2 ≤ (s.linksOf (D.gidx v) (D.Zof v)).getD i 0 ∧
        (s.linksOf (D.gidx v) (D.Zof v)).getD i 0 ≤ min (s.degree - 1) (s.pivots.getD i 0) := by
      intro i hi hb
      have hi' : i < D.piv.length := by rw [D.piv_len]; exact hi
      have hadj : G.Adj v D.piv[i] := (D.mask_piv _ haL v hva i hi').mpr hb
      have hp : D.piv[i] ∈ P := List.mem_toFinset.mpr (List.getElem_mem hi')
      have hlk : (s.linksOf (D.gidx v) (D.Zof v)).getD i 0 =
          (G.neighborFinset v ∩ G.neighborFinset D.piv[i]).card := by
        rw [getD_eq_get _ _ (by simp [JSpec.linksOf]; exact hi)]
        simp [JSpec.linksOf, hb, D.tot_inT v hi']
      have hr := overlap_range G D.piv_set hp hadj
      rw [D.piv_deg _ (List.getElem_mem hi')] at hr
      rw [hlk, D.pivots_getD hi', chooseF_eq]
      exact hr
    unfold optSkip
    rw [Bool.eq_false_iff]
    intro h
    simp [hkind, hbit2] at h
    rcases h with ((⟨hb, hne1⟩ | ⟨hb, hle⟩ | ⟨⟨h2, h0⟩, hq3⟩) | ⟨i, hi, hb, hbad⟩)
    · exact hne1 (hP1 hb)
    · have := hP2 hb
      omega
    · exact hP3 h2 hq3 h0
    · have := hP4 i hi hb
      simp only [List.getD_eq_getElem?_getD] at this
      omega
  · simp only [bRange, hkind, hbOf]
    simp [hge]
  · unfold skipB
    dsimp only
    rw [hd]
    have hpe : s.pivots.isEmpty = true ↔ s.pivots = [] := List.isEmpty_iff
    rcases Nat.eq_zero_or_pos (D.bOf v) with hb0 | hbpos
    · have h4 := hd4 hb0
      rw [hb0]
      by_cases hp0 : s.pivots = []
      · have h5 := hd5 hb0 hp0
        simp [hkind, hp0]
        omega
      · have : s.pivots.isEmpty = false := by simpa [hpe] using hp0
        simp [hkind, this]
        omega
    · have : (D.bOf v == 0) = false := by simp; omega
      simp [this]
      omega
  · rw [ht]
    have hcap0 : (coreTri G v).card ≤ chooseF (D.Zof v).sum 2 + (s.linksOf (D.gidx v) (D.Zof v)).sum -
        List.foldl max 0 ((List.range s.pivots.length).map fun i =>
          if tot (D.Zof v) (s.inT i) = s.degree then chooseF s.degree 2 - s.pivots.getD i 0 else 0) := by
      have h0 := coreTri_le_joint G D.piv_set hvC hvP
      dsimp only at h0
      refine h0.trans ?_
      rw [chooseF_eq, hZs, D.links_eq hv]
      apply Nat.sub_le_sub_left
      apply foldl_max_le _ _ _ (Nat.zero_le _)
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      have hi' : i < D.piv.length := by rw [D.piv_len]; exact List.mem_range.mp hi
      split_ifs with heq
      · have hp : D.piv[i] ∈ P := List.mem_toFinset.mpr (List.getElem_mem hi')
        have hdegp := D.piv_deg _ (List.getElem_mem hi')
        rw [D.tot_inT v hi'] at heq
        have hsub : G.neighborFinset D.piv[i] ⊆ G.neighborFinset v := by
          have : G.neighborFinset v ∩ G.neighborFinset D.piv[i] = G.neighborFinset D.piv[i] :=
            eq_of_subset_of_card_le inter_subset_right (by rw [heq, hdegp])
          rw [← this]
          exact inter_subset_left
        rw [chooseF_eq, D.pivots_getD hi', ← hdegp]
        exact le_sup (f := fun p => (G.neighborFinset p).card.choose 2 - G.numTrianglesAtVertex p)
          (mem_filter.mpr ⟨hp, hsub⟩)
      · exact Nat.zero_le _
    have hend : 0 < D.bOf v → s.q < 3 →
        (coreTri G v).card ≤ chooseF ((D.Zof v).sum + s.jOf (D.gidx v) - 1) 2 + s.q := by
      intro hb hq3
      have hvxy : v = D.x ∨ v = D.y := by
        by_contra h
        rw [hbOf, ite_eq_right h] at hb
        omega
      have hqQ : s.q = Q := by omega
      rw [hd, chooseF_eq, hqQ]
      rcases hvxy with rfl | rfl
      · exact ear_endpoint_cap G (mem_filter.mpr ⟨D.hy, hxy⟩)
      · have := ear_endpoint_cap G (mem_filter.mpr ⟨D.hx, hxy.symm⟩)
        rwa [inter_comm] at this
    have hpin : D.bOf v = 0 → (s.degree = 4 ∨ s.jOf (D.gidx v) = 0) →
        (coreTri G v).card ≤ pinCap ((D.Zof v).sum + s.jOf (D.gidx v)) (tot (D.Zof v) s.inB) s.q s.low := by
      intro hb0 hdj
      have hne : ¬ (v = D.x ∨ v = D.y) := fun h => by rw [hbOf, ite_eq_left h] at hb0; exact one_ne_zero hb0
      push Not at hne
      have hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G := by
        intro w hw hwp
        rcases D.regime with ⟨hd3', hreg⟩ | ⟨_, hreg, _⟩
        · have hj0 : s.jOf (D.gidx v) = 0 := by
            rcases hdj with h | h
            · omega
            · exact h
          rw [D.jOf_eq hv, card_eq_zero] at hj0
          rw [← hreg] at hwp
          have : w ∈ P.filter (G.Adj v) := mem_filter.mpr ⟨hwp, (mem_filter.mp hw).2⟩
          rw [hj0] at this
          exact notMem_empty w this
        · rw [hreg] at hwp
          exact notMem_empty w hwp
      have h := ear_pin_cap G hE he₁ D.hx D.hy hvC hne.1 hne.2 D.he₁x D.he₁y hxy D.hNe₁ hnopiv hno
      dsimp only at h
      have hu : ((coreNeighbors G v).filter fun w => w = D.x ∨ w = D.y).card = tot (D.Zof v) s.inB := by
        rw [D.tot_inB]
        congr 1
        ext w
        simp only [coreNeighbors, mem_filter, mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨?_, h1⟩, h2⟩
          rcases h2 with rfl | rfl
          exacts [D.hx, D.hy]
      rw [hd, ← hu, hq, D.hlow]
      exact h
    have hb2 : D.bOf v ≠ 2 := by omega
    unfold optCap
    simp only [hkind, hb2, ite_false, ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_true, Bool.true_and]
    by_cases hA : D.bOf v = 0 ∧ (s.degree = 4 ∨ s.jOf (D.gidx v) = 0)
    · have hB : ¬ (0 < D.bOf v ∧ s.q < 3) := by omega
      rw [ite_eq_left hA, ite_eq_right hB]
      exact le_min (by omega) (by have := hpin hA.1 hA.2; omega)
    · rw [ite_eq_right hA]
      by_cases hB : 0 < D.bOf v ∧ s.q < 3
      · rw [ite_eq_left hB]
        exact le_min (by omega) (by have := hend hB.1 hB.2; omega)
      · rw [ite_eq_right hB]
        omega
  · simp only [decide_eq_true_eq]
    exact hge
  · rw [← D.groups_len]
    exact haL

/-- S4.1: every ordinary vertex realizes an unskipped option whose cap bounds its count. -/
theorem JointData.vertex_option (hE : EarCore G) {s : JSpec} (D : JointData G s)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2)
    (hdeg : s.pivots = [] → s.degree = 4) {v : α} (hv : v ∈ D.U) :
    D.Zof v ∈ vecs (s.Mof (D.gidx v)) ∧ optSkip s (remainingOf s) (D.gidx v) (D.Zof v) = false ∧
      D.bOf v ∈ bRange s (D.gidx v) (D.Zof v) ∧ skipB s (D.gidx v) (D.Zof v) (D.bOf v) = false ∧
      G.numTrianglesAtVertex v ≤ optCap s (D.gidx v) (D.Zof v) (D.bOf v) ∧
      (decide (4 ≤ s.tyOf (D.gidx v)) = true ↔ (v = D.x ∨ v = D.y)) ∧
      D.gidx v < s.types.length :=
  D.vertex_option_aux hE hno hdeg hv

/-- S4.3: price-weighted flows total at most the priced goal. -/
theorem JointData.flow_le_restricted {allow : ℕ → List ℕ → Bool} (hE : EarCore G) {s : JSpec} {c : JCert} (D : JointData G s)
    (hc : checkRestricted allow s c = true)
    (hcp : s.commonPivots = (D.piv.toFinset.filter fun p => G.Adj p D.x ∧ G.Adj p D.y).card) :
    ∑ v ∈ D.U, dotZ c.prices (optFlow s (D.gidx v) (D.Zof v)) ≤ dotZ c.prices (s.goal (remainingOf s)) := by
  have _ := hE
  have hc' := hc
  unfold checkRestricted at hc'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hplen⟩, hlast⟩, _⟩, _⟩, _⟩ := hc'
  have hkind := D.kind_one
  have hL : s.sizes.length = s.types.length := D.sizes_len
  have hrem : remainingOf s = (Int.ofNat s.q - Int.ofNat s.commonPivots).toNat := by
    simp [remainingOf, hkind]
  simp only [hkind, ite_true] at hplen hlast
  rw [← hrem] at hplen
  simp only [optFlow, JSpec.goal, hkind, ite_true, dotZ_append, List.length_append, List.length_map,
    List.length_range, JSpec.linksOf, List.map_map, hL, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) (le_of_eq ?_)) ?_
  · simp only [sum_dotZ_map]
    congr 1
    apply List.ext_getElem (by simp [hL])
    intro i h1 h2
    have hi : i < D.groups.length := by rw [D.groups_len]; simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    have h2' : i < s.sizes.length := by simpa using h2
    rw [sum_boole, ← getD_eq_get _ 0 h2', D.sizes_getD hi,
      show (D.U.filter fun x => i = D.gidx x) = D.U.filter (fun x => D.gidx x = i) from
        filter_congr (fun _ _ => eq_comm), D.filter_gidx hi]
    simp
  · simp only [sum_dotZ_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, l⟩ hp
    simp only [JSpec.pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Prod.mk.injEq] at hp
    obtain ⟨i', hi', l', ⟨hl', hil'⟩, rfl, rfl⟩ := hp
    have hiG : i' < D.groups.length := by rw [D.groups_len]; exact hi'
    have hlG : l' < D.groups.length := by rw [D.groups_len]; exact hl'
    have hne : i' ≠ l' := by omega
    have hsplit : ∀ v ∈ D.U, (if D.gidx v = i' then Int.ofNat ((D.Zof v).getD l' 0)
        else if D.gidx v = l' then -Int.ofNat ((D.Zof v).getD i' 0) else 0) =
        (if D.gidx v = i' then ((G.neighborFinset v ∩ D.groups.getD l' ∅).card : ℤ) else 0) -
          (if D.gidx v = l' then ((G.neighborFinset v ∩ D.groups.getD i' ∅).card : ℤ) else 0) := by
      intro v _
      rw [D.Zof_getD v hlG, D.Zof_getD v hiG]
      by_cases h1 : D.gidx v = i'
      · simp [h1, hne]
      · by_cases h2 : D.gidx v = l'
        · simp [h2, Ne.symm hne]
        · simp [h1, h2]
    rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter, D.filter_gidx hiG,
      D.filter_gidx hlG, ← Nat.cast_sum, ← Nat.cast_sum, edge_balance G, sub_self]
  · simp only [sum_dotZ_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < D.piv.length := by rw [D.piv_len]; simpa using h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_def]
    rw [← getD_eq_get s.pivots 0 (by simpa using h2), D.pivots_getD hi]
    have hp : D.piv[i] ∈ D.piv.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    have hfil : D.U.filter (fun x => G.Adj D.piv[i] x) = G.neighborFinset D.piv[i] := by
      ext w
      simp only [mem_filter, mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨D.piv_nbr_U hi h, h⟩⟩
    have hterm : ∀ x ∈ D.U, (if bit (s.tyOf (D.gidx x)) i = true then tot (D.Zof x) (s.inT i) else 0) =
        if G.Adj D.piv[i] x then (G.neighborFinset x ∩ G.neighborFinset D.piv[i]).card else 0 := by
      intro x hx
      obtain ⟨g1, g2⟩ := D.gidx_spec hx
      rw [D.tot_inT x hi]
      by_cases hb : bit (s.tyOf (D.gidx x)) i = true
      · simp [hb, ((D.mask_piv _ g1 x g2 i hi).mpr hb).symm]
      · have : ¬ G.Adj D.piv[i] x := fun h => hb ((D.mask_piv _ g1 x g2 i hi).mp h.symm)
        simp [hb, this]
    simp only [Int.ofNat_eq_natCast]
    rw [← Nat.cast_sum, sum_congr rfl hterm, ← sum_filter, hfil, overlap_sum G D.piv_set hp]
  · have hglen : (s.goal (remainingOf s)).length =
        s.types.length + s.pairs.length + s.pivots.length + 1 := by
      simp [JSpec.goal, hkind, hL, add_assoc]
    have hcne : c.prices ≠ [] := by
      intro h
      rw [h, hglen] at hplen
      simp at hplen
    have hdrop : c.prices.drop (s.types.length + s.pairs.length + s.pivots.length) =
        [c.prices.getLast?.getD 0] := by
      rw [show s.types.length + s.pairs.length + s.pivots.length = c.prices.length - 1 by omega,
        List.drop_length_sub_one hcne, List.getLast?_eq_some_getLast hcne]
      rfl
    rw [hdrop]
    simp only [dotZ, add_zero]
    rw [← mul_sum, sum_boole,
      show (D.U.filter fun x => tot (D.Zof x) s.inB = 2) = D.U.filter (fun v => G.Adj v D.x ∧ G.Adj v D.y) from
        filter_congr (fun v _ => D.inB_two v)]
    have hcount := D.common_count
    have hq := D.hq
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq] at hlast
    set O := (D.U.filter fun v => G.Adj v D.x ∧ G.Adj v D.y).card
    set CP := (D.piv.toFinset.filter fun p => G.Adj p D.x ∧ G.Adj p D.y).card
    set Q := (coreNeighbors G D.x ∩ coreNeighbors G D.y).card
    rw [hrem, hcp]
    simp only [Int.ofNat_eq_natCast]
    by_cases hq3 : s.q = 3
    · have hl : c.prices.getLast?.getD 0 ≤ 0 := by
        rcases hlast with (h | h) | h
        · exact absurd trivial h
        · exact absurd hq3 h
        · exact h
      apply mul_le_mul_of_nonpos_left _ hl
      have : 3 ≤ Q := by omega
      rw [hq3]
      omega
    · have hQ : s.q = Q := by omega
      rw [hQ]
      apply le_of_eq
      congr 1
      omega

theorem JointData.flow_le (hE : EarCore G) {s : JSpec} {c : JCert} (D : JointData G s)
    (hc : checkJointEar s c = true) :
    ∑ v ∈ D.U, dotZ c.prices (optFlow s (D.gidx v) (D.Zof v)) ≤ dotZ c.prices (s.goal (remainingOf s)) := by
  apply D.flow_le_restricted hE (restrict_all hc)
  apply D.commonPivots_eq
  intro g hg
  have hgs : g < s.sizes.length := by rw [D.sizes_len, ← D.groups_len]; exact hg
  rw [← card_pos, ← D.sizes_getD hg, getD_eq_get _ _ hgs]
  unfold checkJointEar at hc
  simp only [Bool.and_eq_true] at hc
  simpa using List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.1.2 _ (List.getElem_mem hgs)

end WrittenOnTheWallII.GraphConjecture384b.JointEar
