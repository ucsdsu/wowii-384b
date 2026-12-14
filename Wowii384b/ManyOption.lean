module

public import Wowii384b.ManyMode
public import Wowii384b.JointEarMain

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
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

/-! ## Structural facts about `PairData` -/

namespace PairData
variable {s : JSpec} (D : PairData G s)

include D in
private theorem sizes_len : s.sizes.length = s.types.length := by
  rw [← D.groups_card, List.length_map, D.groups_len]

include D in
private theorem piv_len : D.piv.length = s.pivots.length := by
  rw [← D.piv_counts, List.length_map]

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

private theorem tot_inT (v : α) {i : ℕ} (hi : i < D.piv.length) :
    tot (D.Zof v) (s.inT i) = (G.neighborFinset v ∩ G.neighborFinset D.piv[i]).card := by
  unfold JSpec.inT
  rw [D.tot_Zof, D.filter_bit_piv hi]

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


def Conditions : Prop :=
  D.A ⊆ D.U ∧ D.B ⊆ D.U ∧
  ∀ v ∈ D.U,
    let x := (G.neighborFinset v ∩ D.A).card
    let y := (G.neighborFinset v ∩ D.B).card
    (if s.kind = 1 then ((v ∈ D.A → y = 2) ∧ (v ∈ D.B → x = 1))
      else ((v ∈ D.A → x = 1) ∧ (v ∈ D.B → y = 1))) ∧
    (v ∈ D.A ∨ v ∈ D.B → 1 ≤ D.bOf v) ∧
    (s.kind = 1 → v ∈ D.A → D.bOf v = 2) ∧
    (s.kind ≠ 1 → D.bOf v ≤ 1) ∧
    (D.bOf v = 0 → (∀ w ∈ coreNeighbors G v, w ∉ pivots G) →
      let d := (coreNeighbors G v).card
      (coreTri G v).card ≤ if (s.kind = 1 ∧ x = 0 ∧ y < 2) ∨ (s.kind ≠ 1 ∧ min x y = 0) then
        3 * (d - 1) / 2 else max ((d - 1).choose 2 + 1) (2 * d - 3))

set_option maxHeartbeats 4000000 in
theorem vertex_option (hE : EarCore G) (hD : D.Conditions)
    {v : α} (hv : v ∈ D.U) :
    D.Zof v ∈ vecs (s.Mof (D.gidx v)) ∧ optSkip s (remainingOf s) (D.gidx v) (D.Zof v) = false ∧
      D.bOf v ∈ bRange s (D.gidx v) (D.Zof v) ∧ skipB s (D.gidx v) (D.Zof v) (D.bOf v) = false ∧
      G.numTrianglesAtVertex v ≤ optCap s (D.gidx v) (D.Zof v) (D.bOf v) ∧
      D.gidx v < s.types.length := by
  obtain ⟨haL, hva⟩ := D.gidx_spec hv
  have hvC : v ∈ core G := (D.mem_U.mp hv).1
  have hvP : v ∉ D.piv.toFinset := fun h => (D.mem_U.mp hv).2 (List.mem_toFinset.mp h)

  have hkind := D.kind
  have hA := (D.mask_A _ haL v hva).symm
  have hB := (D.mask_B _ haL v hva).symm
  have hge := (D.mask_ge _ haL).trans (or_congr hA hB)
  have hx : tot (D.Zof v) s.inA = (G.neighborFinset v ∩ D.A).card := by
    unfold JSpec.inA
    rw [D.tot_Zof]
    congr 2
    ext w
    rw [mem_filter]
    exact ⟨fun ⟨hw,ha⟩ => (D.mask_A _ (D.gidx_spec hw).1 w (D.gidx_spec hw).2).mpr ha,
      fun hw => ⟨hD.1 hw, (D.mask_A _ (D.gidx_spec (hD.1 hw)).1 w (D.gidx_spec (hD.1 hw)).2).mp hw⟩⟩
  have hy : tot (D.Zof v) s.inB = (G.neighborFinset v ∩ D.B).card := by
    unfold JSpec.inB
    rw [D.tot_Zof]
    congr 2
    ext w
    rw [mem_filter]
    exact ⟨fun ⟨hw,ha⟩ => (D.mask_B _ (D.gidx_spec hw).1 w (D.gidx_spec hw).2).mpr ha,
      fun hw => ⟨hD.2.1 hw, (D.mask_B _ (D.gidx_spec (hD.2.1 hw)).1 w (D.gidx_spec (hD.2.1 hw)).2).mp hw⟩⟩
  obtain ⟨hm,hs,hs2,hs1,hpin⟩ := hD.2.2 v hv
  dsimp only at hm hpin
  set P := D.piv.toFinset with hPdef
  have hPC : P ⊆ core G := D.piv_set.core
  -- core degree
  have hcNP : coreNeighbors G v \ P = G.neighborFinset v ∩ D.U := by
    ext w
    simp only [coreNeighbors, mem_sdiff, mem_filter, mem_inter, mem_neighborFinset, PairData.U, hPdef]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩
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

  have hb : D.bOf v = min 2 ((lowTri G).filter (G.Adj v)).card := rfl
  obtain ⟨ht,he⟩ := earCore_counts_and_ears G hE hvC
  have ht2 := hE.ge_two v hvC
  have hch : (coreTri G v).card ≤ (coreNeighbors G v).card.choose 2 := by
    have h0 := coreTri_le_joint G (P := ∅) ⟨empty_subset _, by simp, by simp⟩ hvC (notMem_empty v)
    simpa using h0
  have hd3 : 3 ≤ (coreNeighbors G v).card + D.bOf v := by
    by_contra hlt
    have hc2 : ∀ d : ℕ, d ≤ 2 → d.choose 2 ≤ d - 1 := by
      intro d hd
      interval_cases d <;> decide
    have := hc2 _ (by omega : (coreNeighbors G v).card ≤ 2)
    omega
  have hd4 : D.bOf v = 0 → 4 ≤ (coreNeighbors G v).card := by
    intro hb0

    by_contra hlt
    have h3 : (coreNeighbors G v).card = 3 := by omega
    have hN : G.neighborFinset v = coreNeighbors G v := by
      have hex := hE.ext_eq_ears v hvC
      have hem : ((lowTri G).filter (G.Adj v)).card = 0 := by omega
      rw [card_eq_zero.mp hem] at hex
      ext w
      rw [coreNeighbors, mem_filter, mem_neighborFinset]
      exact ⟨fun hw => ⟨sdiff_eq_empty_iff_subset.mp hex ((G.mem_neighborFinset ..).mpr hw),hw⟩, And.right⟩
    apply hvP
    rw [hPdef, D.regime.2, mem_pivots]
    exact ⟨hvC, by rw [← card_neighborFinset_eq_degree, hN,h3], hN.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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

    have herr : ((List.range s.pivots.length).any fun i =>
        bit (s.tyOf (D.gidx v)) i &&
          !(decide (s.pivots.getD i 0 - chooseF (s.degree - 1) 2 ≤ (s.linksOf (D.gidx v) (D.Zof v)).getD i 0) &&
            decide ((s.linksOf (D.gidx v) (D.Zof v)).getD i 0 ≤ min (s.degree - 1) (s.pivots.getD i 0)))) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨i,hi,hb',hbad⟩ := h
      obtain ⟨hl, hu⟩ := hP4 i hi hb'
      exact Bool.and_eq_false_iff.mp hbad |>.elim
        (fun h => (of_decide_eq_false h) hl) (fun h => (of_decide_eq_false h) hu)
    unfold optSkip
    dsimp only
    rw [herr]
    by_cases hk : s.kind = 1 <;> simp [hk,hkind,hA,hB,hx,hy] at hm ⊢ <;> tauto
  · unfold bRange
    dsimp only
    rw [hd]
    let start := if s.kind = 1 ∧ v ∈ D.A then 2 else if v ∈ D.A ∨ v ∈ D.B then 1 else 0
    have hst : start ≤ D.bOf v := by unfold start; split_ifs <;> grind
    simp only [Bool.and_eq_true, decide_eq_true_eq, hA, hge, hkind, ite_false]
    refine List.mem_map.mpr ⟨D.bOf v - start, List.mem_range.mpr ?_, Nat.sub_add_cancel hst⟩
    change D.bOf v - start < min _ _ + 1 - start
    split_ifs <;> grind
  · unfold skipB
    dsimp only
    rw [hd]
    simp [hkind,hd3.not_gt]
    omega
  ·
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

    have hd3' := D.regime.1
    have hcap : G.numTrianglesAtVertex v ≤
        (D.Zof v).sum.choose 2 + (s.linksOf (D.gidx v) (D.Zof v)).sum -
          List.foldl max 0 ((List.range s.pivots.length).map fun i =>
            if tot (D.Zof v) (s.inT i) = s.degree then s.degree.choose 2 - s.pivots.getD i 0 else 0) +
          (if D.bOf v = 2 then (coreNeighbors G v).card else D.bOf v) := by
      simp only [chooseF_eq] at hcap0
      split_ifs <;> omega
    unfold optCap
    simp [hkind, hd3', hx, hy, hd, chooseF_eq]
    rw [hd3'] at hcap
    by_cases hcond : D.bOf v = 0 ∧ s.jOf (D.gidx v) = 0
    · rw [ite_eq_left hcond]
      obtain ⟨hb0,hj⟩ := hcond
      have hn : ∀ w ∈ coreNeighbors G v, w ∉ pivots G := by
        intro w hw hp
        rw [D.jOf_eq hv, D.regime.2, card_eq_zero] at hj
        exact notMem_empty w (hj ▸ (mem_filter.mpr ⟨hp,(mem_filter.mp hw).2⟩ :
          w ∈ (pivots G).filter (G.Adj v)))
      have hp := hpin hb0 hn
      have hte : G.numTrianglesAtVertex v = (coreTri G v).card := by omega
      rw [hte] at hcap ⊢
      simp [hb0] at hcap ⊢
      simp at hp
      simp only [and_assoc]
      split_ifs with hCase <;> exact le_min hcap (by simpa [hCase] using hp)
    · rw [ite_eq_right hcond]
      exact hcap
  · rw [← D.groups_len]
    exact haL

end PairData

/-- S4.3: price-weighted flows total at most the priced goal. -/
theorem PairData.flow_le (hE : EarCore G) {s : JSpec} {c : JCert} (D : PairData G s)
    :
    ∑ v ∈ D.U, dotZ c.prices (optFlow s (D.gidx v) (D.Zof v)) ≤ dotZ c.prices (s.goal (remainingOf s)) := by
  have _ := hE
  have hkind := D.kind
  have hL : s.sizes.length = s.types.length := D.sizes_len
  simp only [optFlow, JSpec.goal, hkind, ite_false, dotZ_append, List.length_append, List.length_map,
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
  · simp [dotZ]

theorem many_sound (hE : EarCore G) {s : JSpec} {c : JCert} (D : PairData G s)
    (hcard : (counts G).card = s.h) (hodd : s.h % 2 = 1) (hc : checkJointEar s c = true)
    (hD : D.Conditions) :
    ∃ S, Feasible G S ∧ (s.h + 1) / 2 ≤ S.card := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ S, Feasible G S → S.card ≤ s.h / 2 := fun S hS => by have := hcon S hS; omega
  have _hpair : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
    rintro ⟨A, B, hA, hB, hAB⟩
    have := hno A hA; have := hno B hB; have := hE.card_eq; omega
  have hfl : ∀ v ∈ D.U, floorsOk s c.floors (optCap s (D.gidx v) (D.Zof v) (D.bOf v))
      (decide (4 ≤ s.tyOf (D.gidx v))) (optVal s c (D.gidx v) (D.Zof v) (D.bOf v)) = true := by
    intro v hv
    obtain ⟨hZ, hsk, hb, hsb, -, ha⟩ := D.vertex_option hE hD hv
    have hg := checkGroups hc _ ha
    unfold checkGroup at hg
    rw [List.all_eq_true] at hg
    have hg' := hg _ hZ
    rw [hsk, Bool.false_or, List.all_eq_true] at hg'
    have := hg' _ hb
    rwa [hsb, Bool.false_or] at this
  have h1 := D.floors_le hE hcard (floors_len hc)
    (fun v hv => (D.vertex_option hE hD hv).2.2.2.2.1) hfl
  have h2 := D.flow_le (c := c) hE
  have h4 := score_pos hc
  -- expand the values: sum over vertices of the per-mode weighted successes plus the flows
  have hval : ∑ v ∈ D.U, optVal s c (D.gidx v) (D.Zof v) (D.bOf v) =
      (c.modes.map fun (R, w) => (w : ℤ) *
        ∑ v ∈ D.U, (success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) : ℤ)).sum +
      ∑ v ∈ D.U, dotZ c.prices (optFlow s (D.gidx v) (D.Zof v)) := by
    unfold optVal
    rw [Finset.sum_add_distrib, finset_sum_list_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro ⟨R, w⟩ _
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Finset.mul_sum]
  have h3 : (c.modes.map fun (R, w) => (w : ℤ) *
        ∑ v ∈ D.U, (success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) : ℤ)).sum ≤
      (c.modes.map fun (R, w) => (w : ℤ) * ((prodChoose s.sizes R : ℤ) *
        ((s.h / 2 : ℕ) - ((s.modeBonus R).getD 0 : ℕ)))).sum := by
    apply List.sum_le_sum
    intro ⟨R, w⟩ hR
    exact mul_le_mul_of_nonneg_left (D.mode_le hE hc hno hR) (by positivity)
  have hcancel : (c.modes.map fun (R, w) =>
        Int.ofNat w * Int.ofNat (prodChoose s.sizes R) * (Int.ofNat ((s.modeBonus R).getD 0) - Int.ofNat (s.h / 2))).sum +
      (c.modes.map fun (R, w) => (w : ℤ) * ((prodChoose s.sizes R : ℤ) *
        ((s.h / 2 : ℕ) - ((s.modeBonus R).getD 0 : ℕ)))).sum = 0 := by
    rw [← List.sum_map_add]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨⟨R, w⟩, _, rfl⟩ := List.mem_map.mp hz
    simp only [Int.ofNat_eq_natCast]
    ring
  linarith


end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
