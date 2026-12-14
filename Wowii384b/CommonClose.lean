module

public import Wowii384b.CommonSplit

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

set_option maxHeartbeats 2400000 in
theorem common_close {h t q d n : ℕ} {l : Bool}
    (hE : EarCore G) (hcard : (counts G).card = h) (hodd : h % 2 = 1)
    (D : JointData G (commonBase h t q l d n)) (hn : 0 < n) (hd : 0 < d)
    (cert : ∀ a b, a ≤ n → b ≤ d → q = min 3 (a+b) →
      ∃ c, checkRestricted (commonAllow n d a b) (commonSpec (commonBase h t q l d n) a b) c = true) :
    ∃ S, Feasible G S ∧ (h+1)/2 ≤ S.card := by
  have len : D.groups.length = 3 := D.groups_len
  let A := D.groups.getD 0 ∅
  let B := D.groups.getD 1 ∅
  let E := D.groups.getD 2 ∅
  have sizes := D.groups_card
  have triple : D.groups = [A,B,E] := by
    unfold A B E
    generalize D.groups = L at len ⊢
    match L with
    | [_,_,_] => rfl
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  rw [triple] at sizes
  change [A.card,B.card,E.card] = [n,d,2] at sizes
  simp only [List.cons.injEq, and_true] at sizes
  obtain ⟨hA,hB,hE2⟩ := sizes
  have cp := D.commonPivots_eq (by
    rw [triple]
    intro i hi
    change i < 3 at hi
    interval_cases i
    · exact card_pos.mp (hA.symm ▸ hn : 0 < A.card)
    · exact card_pos.mp (hB.symm ▸ hd : 0 < B.card)
    · exact card_pos.mp (by omega : 0 < E.card))
  have baseCP : (commonBase h t q l d n).commonPivots = 0 := by
    simp [commonBase, JSpec.commonPivots, bit, List.getD, List.range_succ]
  rw [baseCP] at cp
  let P := fun v => G.Adj v D.x ∧ G.Adj v D.y
  let a := (A.filter P).card
  let b := (B.filter P).card
  have ha : a ≤ n := hA ▸ card_filter_le A P
  have hb : b ≤ d := hB ▸ card_filter_le B P
  have dis : Disjoint A B := D.groups_disj 0 (by omega) 1 (by omega) (by decide)
  have ends : ∀ v ∈ E, v = D.x ∨ v = D.y :=
    fun v hv => (D.mask_end 2 (by omega) v hv).mpr (by
      simp [commonBase, JSpec.tyOf, bit, List.getD])
  have notP : ∀ v ∈ E, ¬ P v := by
    intro v hv
    rcases ends v hv with rfl | rfl <;> simp [P]
  have union : D.U.filter P = A.filter P ∪ B.filter P := by
    ext v
    have cov := D.groups_cover v
    rw [triple] at cov
    simp only [mem_filter, mem_union, JointData.U, mem_sdiff, List.mem_toFinset, cov]
    constructor
    · rintro ⟨⟨i,hi,hv⟩,hp⟩
      change i < 3 at hi
      interval_cases i
      · exact Or.inl ⟨hv,hp⟩
      · exact Or.inr ⟨hv,hp⟩
      · exact (notP v hv hp).elim
    · rintro (⟨hv,hp⟩|⟨hv,hp⟩)
      · exact ⟨⟨0,by simp,hv⟩,hp⟩
      · exact ⟨⟨1,by simp,hv⟩,hp⟩
  have hq : q = min 3 (a+b) := by
    have cnt := D.common_count
    rw [← cp, add_zero] at cnt
    change (D.U.filter P).card = _ at cnt
    rw [union, card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))] at cnt
    exact D.hq.trans (congrArg (min 3) cnt.symm)
  obtain ⟨c,hc⟩ := cert a b ha hb hq
  let L := [A.filter (fun v => ¬ P v), A.filter P, B.filter (fun v => ¬ P v), B.filter P, E]
  let r := commonSpec (commonBase h t q l d n) a b
  have sz : L.map Finset.card = r.sizes := by
    have af := card_filter_add_card_filter_not (s := A) P
    have bf := card_filter_add_card_filter_not (s := B) P
    have hAf : (A.filter (fun v => ¬ P v)).card = n - a := by dsimp [a]; omega
    have hBf : (B.filter (fun v => ¬ P v)).card = d - b := by dsimp [b]; omega
    change [_,a,_,b,E.card] = [n-a,a,d-b,b,2]
    rw [hAf, hBf, hE2]
  have sub : ∀ i < L.length, i/2 < D.groups.length ∧
      r.tyOf i = (commonBase h t q l d n).tyOf (i/2) ∧ L.getD i ∅ ⊆ D.groups.getD (i/2) ∅ := by
    intro i hi
    change i < 5 at hi
    refine ⟨by omega, ?_, ?_⟩
    · interval_cases i <;> rfl
    · interval_cases i <;> first | exact filter_subset _ _ | exact Subset.rfl
  have split : ∀ i < L.length, ∀ v ∈ L.getD i ∅, P v ↔ i = 1 ∨ i = 3 := by
    intro i hi v hv
    change i < 5 at hi
    interval_cases i
    · exact iff_of_false (mem_filter.mp (show v ∈ A.filter (fun w => ¬ P w) from hv)).2 (by decide)
    · exact iff_of_true (mem_filter.mp (show v ∈ A.filter P from hv)).2 (by decide)
    · exact iff_of_false (mem_filter.mp (show v ∈ B.filter (fun w => ¬ P w) from hv)).2 (by decide)
    · exact iff_of_true (mem_filter.mp (show v ∈ B.filter P from hv)).2 (by decide)
    · exact iff_of_false (notP v hv) (by decide)
  have sep : ∀ i < L.length, ∀ j < L.length, i ≠ j → Disjoint (L.getD i ∅) (L.getD j ∅) := by
    intro i hi j hj hij
    by_cases he : i/2 = j/2
    · apply Finset.disjoint_left.mpr
      intro v vi vj
      have := (split i hi v vi).symm.trans (split j hj v vj)
      change i < 5 at hi
      change j < 5 at hj
      omega
    exact (D.groups_disj _ (sub i hi).1 _ (sub j hj).1 he).mono (sub i hi).2.2 (sub j hj).2.2
  have cov : ∀ v, (v ∈ core G ∧ v ∉ D.piv) ↔ ∃ i < L.length, v ∈ L.getD i ∅ := by
    intro v
    rw [D.groups_cover]
    constructor
    · rintro ⟨i,hi,hv⟩
      rw [len] at hi
      interval_cases i
      · by_cases hp : P v
        · exact ⟨1,by simp [L],show v ∈ A.filter P from mem_filter.mpr ⟨hv,hp⟩⟩
        · exact ⟨0,by simp [L],show v ∈ A.filter (fun w => ¬ P w) from mem_filter.mpr ⟨hv,hp⟩⟩
      · by_cases hp : P v
        · exact ⟨3,by simp [L],show v ∈ B.filter P from mem_filter.mpr ⟨hv,hp⟩⟩
        · exact ⟨2,by simp [L],show v ∈ B.filter (fun w => ¬ P w) from mem_filter.mpr ⟨hv,hp⟩⟩
      · exact ⟨4,by simp [L],hv⟩
    · rintro ⟨i,hi,hv⟩
      exact ⟨_, (sub i hi).1, (sub i hi).2.2 hv⟩
  let F := D.refine r L (· / 2) rfl sz sep cov sub rfl rfl rfl rfl rfl
  have refinedCP : r.commonPivots = 0 := by
    simp [r, commonSpec, commonBase, JSpec.commonPivots, bit, List.getD, List.range_succ]
  refine joint_ear_sound_restricted hE F hcard hodd hc (refinedCP.trans cp) ?_
    (by simp [r, commonSpec, commonBase])
  intro v hv
  obtain ⟨hi,vi⟩ := F.gidx_spec hv
  let i := F.gidx v
  have pos : 0 < [n-a,a,d-b,b,2].getD i 0 := by
    change 0 < r.sizes.getD i 0
    rw [← sz]
    have hiL : i < L.length := hi
    have positive : 0 < (L.getD i ∅).card := card_pos.mpr ⟨v,vi⟩
    simpa only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hiL,
      Option.map_some, Option.getD_some] using positive
  have z4 : (F.Zof v).getD 4 0 = 2 ↔ P v := by
    have hz := F.inB_two v
    have hl : (F.Zof v).length = 5 := by simp [JointData.Zof, F, JointData.refine, L]
    change tot (F.Zof v) [false,false,false,false,true] = 2 ↔ P v at hz
    generalize F.Zof v = Z at hl hz ⊢
    match Z with
    | [_,_,_,_,_] => simpa [tot, List.getD] using hz
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at hl
  have eq := z4.trans (split i hi v vi)
  unfold commonAllow
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨⟨pos, ?_⟩, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq, Bool.or_eq_true] using eq
  by_cases e : i = 4
  · right
    change v ∈ L.getD i ∅ at vi
    rw [e] at vi
    have subset : ∀ T : Finset α, T.filter P ⊆ G.neighborFinset v := by
      intro T w hw
      have hw' := (mem_filter.mp hw).2
      rw [mem_neighborFinset]
      rcases ends v vi with rfl | rfl
      · exact hw'.1.symm
      · exact hw'.2.symm
    change (G.neighborFinset v ∩ A.filter P).card = a ∧ (G.neighborFinset v ∩ B.filter P).card = b
    rw [inter_eq_right.mpr (subset A), inter_eq_right.mpr (subset B)]
    exact ⟨rfl, rfl⟩
  · exact Or.inl e

end WrittenOnTheWallII.GraphConjecture384b.JointEar
