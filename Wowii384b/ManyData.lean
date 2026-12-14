module

public import Wowii384b.ManyCover
public import Wowii384b.ManyMode

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset UniformCert OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

def typed (mask : α → ℕ) (A B : Finset α) (v : α) : ℕ :=
  mask v + if v ∈ A then 4 else if v ∈ B then 8 else 0

omit [Fintype α] in
private theorem typed_bits (mask : α → ℕ) {A B : Finset α} (hdis : Disjoint A B)
    {v : α} (hm : mask v < 4) :
    typed mask A B v < 12 ∧
      (∀ j < 2, bit (typed mask A B v) j = bit (mask v) j) ∧
      (v ∈ A ↔ bit (typed mask A B v) 2 = true) ∧
      (v ∈ B ↔ bit (typed mask A B v) 3 = true) ∧
      (4 ≤ typed mask A B v ↔ bit (typed mask A B v) 2 = true ∨ bit (typed mask A B v) 3 = true) := by
  by_cases ha : v ∈ A
  · have hb : v ∉ B := fun hb => Finset.disjoint_left.mp hdis ha hb
    simp only [typed, ha, hb, ite_true]
    interval_cases (mask v) <;> decide
  · by_cases hb : v ∈ B
    · simp only [typed, ha, hb, ite_false, ite_true]
      interval_cases (mask v) <;> decide
    · simp only [typed, ha, hb, ite_false, add_zero]
      interval_cases (mask v) <;> decide

omit [Fintype α] in
private theorem card_filter_toFinset_map (L : List α) (hnd : L.Nodup) (mask : α → ℕ) (t : ℕ) :
    (L.toFinset.filter (fun v => mask v = t)).card = (L.map mask).count t := by
  induction L with
  | nil => simp
  | cons v L ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, filter_insert, List.map_cons]
    by_cases h : mask v = t
    · rw [ite_eq_left h, card_insert_of_notMem, ih hn]
      · simp [h]
      · exact fun hmem => hv (List.mem_toFinset.mp (mem_filter.mp hmem).1)
    · rw [ite_eq_right h, ih hn]
      simp [h]

omit [Fintype α] in
private theorem counts_partition (U : Finset α) (mask : α → ℕ) (hm : ∀ v, mask v < 4)
    (a b : List α) (ha : a.Nodup) (hb : b.Nodup) (haU : a.toFinset ⊆ U) (hbU : b.toFinset ⊆ U)
    (hab : Disjoint a.toFinset b.toFinset) (reg : List ℕ) (hrl : reg.length ≤ 3)
    (hr : ∀ t, 1 ≤ t → t < 4 → (U.filter (fun v => mask v = t)).card = reg.getD (t - 1) 0) :
    ∀ t < 12, ((U.filter (fun v => typed mask a.toFinset b.toFinset v = t)).card : ℤ) =
      pop U.card reg (a.map mask) (b.map mask) t := by
  intro t ht
  let A := a.toFinset
  let B := b.toFinset
  let X := fun s => U.filter (fun v => mask v = s)
  let XA := fun s => A.filter (fun v => mask v = s)
  let XB := fun s => B.filter (fun v => mask v = s)
  have hdis (s : ℕ) : Disjoint (XA s) (XB s) :=
    hab.mono (filter_subset _ _) (filter_subset _ _)
  have hsub (s : ℕ) : XA s ∪ XB s ⊆ X s := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact mem_filter.mpr ⟨haU (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    · exact mem_filter.mpr ⟨hbU (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  have hzero : ((X 0).card : ℤ) = U.card - reg.sum := by
    have hpart : (X 0).card + (X 1).card + (X 2).card + (X 3).card = U.card := by
      dsimp only [X]
      rw [card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib, card_eq_sum_ones]
      refine sum_congr rfl fun v _ => ?_
      have := hm v
      interval_cases (mask v) <;> simp
    have h1 : (X 1).card = reg.getD 0 0 := hr 1 le_rfl (by decide)
    have h2 : (X 2).card = reg.getD 1 0 := hr 2 (by decide) (by decide)
    have h3 : (X 3).card = reg.getD 2 0 := hr 3 (by decide) (by decide)
    have hsum := reg_sum3 reg hrl
    omega
  have hA (s : ℕ) : (XA s).card = (a.map mask).count s := card_filter_toFinset_map a ha mask s
  have hB (s : ℕ) : (XB s).card = (b.map mask).count s := card_filter_toFinset_map b hb mask s
  by_cases ht4 : t < 4
  · have heq : U.filter (fun v => typed mask A B v = t) = X t \ (XA t ∪ XB t) := by
      ext v
      simp only [X, XA, XB, mem_sdiff, mem_union, mem_filter]
      unfold typed
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> simp [hvA, hvB] <;> omega
    rw [heq, card_sdiff_of_subset (hsub t), card_union_of_disjoint (hdis t)]
    have hle := card_le_card (hsub t)
    rw [card_union_of_disjoint (hdis t)] at hle
    rw [Nat.cast_sub hle, Nat.cast_add, hA, hB, pop, ite_eq_left ht4]
    by_cases ht0 : t = 0
    · subst t
      rw [ite_eq_left rfl, hzero]
      ring
    · rw [ite_eq_right ht0, show (X t).card = reg.getD (t - 1) 0 from hr t (by omega) ht4]
      ring
  · by_cases ht8 : t < 8
    · have heq : U.filter (fun v => typed mask A B v = t) = XA (t - 4) := by
        ext v
        have hv := hm v
        simp only [XA, mem_filter]
        by_cases hvA : v ∈ A
        · simp [typed, hvA, haU hvA, show mask v + 4 = t ↔ mask v = t - 4 by omega]
        · by_cases hvB : v ∈ B <;>
            simp [typed, hvA, hvB, show mask v ≠ t by omega, show mask v + 8 ≠ t by omega]
      rw [heq, hA, pop, ite_eq_right ht4, ite_eq_left ht8]
    · have heq : U.filter (fun v => typed mask A B v = t) = XB (t - 8) := by
        ext v
        have hv := hm v
        simp only [XB, mem_filter]
        by_cases hvA : v ∈ A
        · have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hab hvA h
          simp [typed, hvA, hvB, show mask v + 4 ≠ t by omega]
        · by_cases hvB : v ∈ B
          · simp [typed, hvA, hvB, hbU hvB, show mask v + 8 = t ↔ mask v = t - 8 by omega]
          · simp [typed, hvA, hvB, show mask v ≠ t by omega]
      rw [heq, hB, pop, ite_eq_right ht4, ite_eq_right ht8]

private theorem tot_partition (ts : List ℕ) (f : ℕ → ℕ) (b : ℕ → Bool) :
    tot (ts.map f) (ts.map b) = ((ts.filter b).map f).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases hb : b t <;> simp [tot, hb, ih]

omit [Fintype α] [DecidableEq α] in
private theorem tot_regions (U : Finset α) (ts : List ℕ) (ht : ts.Nodup) (ty : α → ℕ)
    (hc : ∀ v ∈ U, ty v ∈ ts) (b : ℕ → Bool) :
    tot (ts.map fun t => (U.filter fun v => ty v = t).card) (ts.map b) =
      (U.filter fun v => b (ty v) = true).card := by
  rw [tot_partition, ← List.sum_toFinset _ (ht.filter _), sum_card_fiberwise_eq_card_filter]
  congr 1
  ext v
  simp only [mem_filter, List.mem_toFinset, List.mem_filter]
  exact ⟨fun ⟨hv, _, hb⟩ => ⟨hv,hb⟩, fun ⟨hv,hb⟩ => ⟨hv,hc v hv,hb⟩⟩

/-- Build the certificate partition for either two intersecting or two disjoint ears. -/
theorem build_pair {h k : ℕ} (hE : EarCore G) (hcard : (counts G).card = h)
    (piv a b : List α) (reg : List ℕ) (hpnd : piv.Nodup) (hpG : piv.toFinset = pivots G)
    (hp : piv.map G.numTrianglesAtVertex ∈ patterns) (hr : reg ∈ regions 3 (piv.map G.numTrianglesAtVertex))
    (hreg : ∀ t, 1 ≤ t → t < 4 → ((core G \ piv.toFinset).filter
      (fun v => maskL G piv v = t)).card = reg.getD (t - 1) 0)
    (ha : a.Nodup) (hb : b.Nodup) (hab : Disjoint a.toFinset b.toFinset)
    (haC : a.toFinset ⊆ core G \ piv.toFinset) (hbC : b.toFinset ⊆ core G \ piv.toFinset)
    (hk : k = 1 ∨ k = 2) (hal : a.length = k) (hbl : b.length = 2)
    {e₁ e₂ : α} (he₁ : e₁ ∈ lowTri G) (he₂ : e₂ ∈ lowTri G) (he : e₁ ≠ e₂)
    (hN₁ : G.neighborFinset e₁ ⊆ a.toFinset ∪ b.toFinset)
    (hN₂ : G.neighborFinset e₂ ⊆ a.toFinset ∪ b.toFinset)
    (hm₁ : k = 2 → G.neighborFinset e₁ ⊆ a.toFinset)
    (hm₂ : k = 2 → G.neighborFinset e₂ ⊆ b.toFinset) :
    let p := piv.map G.numTrianglesAtVertex
    let a' := a.map (maskL G piv)
    let b' := b.map (maskL G piv)
    a' ∈ layouts p.length k ∧ b' ∈ layouts p.length 2 ∧
      (∀ t < 4, 0 ≤ pop (h - 2 - p.length) reg a' b' t) ∧
      ∃ D : PairData G (mk h k p reg a' b'), D.A = a.toFinset ∧ D.B = b.toFinset := by
  dsimp only
  let U := core G \ piv.toFinset
  let p := piv.map G.numTrianglesAtVertex
  let A := a.toFinset
  let B := b.toFinset
  let m := maskL G piv
  let ty := typed m A B
  let s := mk h k p reg (a.map m) (b.map m)
  have hplen : piv.length ≤ 2 := by
    have hp' : p.length ≤ 2 := by
      have hmem : p ∈ patterns := hp
      simp [patterns] at hmem
      rcases hmem with heq | heq | heq | heq <;> rw [heq] <;> decide
    simpa [p] using hp'
  have hreglen : reg.length ≤ 3 := by
    have hp' : p ∈ patterns := hp
    change reg ∈ regions 3 p at hr
    simp [patterns] at hp'
    rcases hp' with hp'|hp'|hp'|hp'
    · simp [hp', regions] at hr; simp [hr]
    · simp [hp', regions] at hr; simp [hr]
    · simp [hp', regions] at hr; simp [hr]
    · rw [hp'] at hr
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hr
      simp [← hi]
  have hm4 (v : α) : m v < 4 := (maskL_lt piv v).trans_le
    (Nat.pow_le_pow_right (by decide) hplen)
  have hP : PivotSet G piv.toFinset := by
    rw [hpG]
    have hind := (pivots_independent_of_ge_two G hE.inj_counts hE.ge_two).2
    exact ⟨fun v hv => ((mem_pivots G).mp hv).1, fun v hv => ((mem_pivots G).mp hv).2.2.symm, hind⟩
  have hUcard : U.card = h - 2 - p.length := by
    have hcore : (core G).card = h - 2 := by have := hE.card_eq; omega
    rw [show U = core G \ piv.toFinset from rfl, card_sdiff_of_subset hP.core,
      hcore, List.toFinset_card_of_nodup hpnd, show p.length = piv.length by simp [p]]
  have hpop (t : ℕ) (ht : t < 12) :
      ((U.filter fun v => ty v = t).card : ℤ) = pop (h - 2 - p.length) reg (a.map m) (b.map m) t := by
    rw [← hUcard]
    exact counts_partition U m hm4 a b ha hb haC hbC hab reg hreglen hreg t ht
  have hlay (L : List α) : L.map m ∈ layouts p.length L.length := by
    unfold layouts
    rw [mem_vecs]
    refine ⟨by simp, fun i hi => ?_⟩
    have hi' : i < L.length := by simpa using hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some, List.getElem?_replicate, hi', ite_true]
    have hh : m L[i] < 2 ^ p.length := by simpa [p,m] using maskL_lt piv L[i]
    omega
  refine ⟨hal ▸ hlay a, hbl ▸ hlay b, fun t ht => ?_, ?_⟩
  · rw [← hpop t (by omega)]
    positivity
  let ts := s.types
  let gs := ts.map fun t => U.filter fun v => ty v = t
  have hts (t : ℕ) : t ∈ ts ↔ t < 12 ∧ 0 < (U.filter fun v => ty v = t).card := by
    change t ∈ (List.range 12).filter (fun i => decide (0 <
      pop (h - 2 - p.length) reg (a.map m) (b.map m) i)) ↔ _
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨ht, hh⟩
      rw [← hpop t ht] at hh
      exact ⟨ht, by exact_mod_cast hh⟩
    · rintro ⟨ht, hh⟩
      rw [← hpop t ht]
      exact ⟨ht, by exact_mod_cast hh⟩
  have hnd : ts.Nodup := List.nodup_range.filter _
  have hcover (v : α) (hv : v ∈ U) : ty v ∈ ts :=
    (hts _).mpr ⟨(typed_bits m hab (hm4 v)).1, card_pos.mpr ⟨v, mem_filter.mpr ⟨hv,rfl⟩⟩⟩
  have hsizes : gs.map Finset.card = s.sizes := by
    change _ = ts.map _
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply]
    rw [← hpop t ((hts t).mp ht).1, Int.toNat_natCast]
  have hga (i : ℕ) (hi : i < ts.length) :
      gs.getD i ∅ = U.filter (fun v => ty v = ts[i]) := by
    simp [gs, List.getD_eq_getElem?_getD, hi]
  have hty (i : ℕ) (hi : i < ts.length) : s.tyOf i = ts[i] := by
    simp [JSpec.tyOf, ← show ts = s.types from rfl, List.getD_eq_getElem?_getD, hi]
  have hnonempty (i : ℕ) (hi : i < ts.length) : (gs.getD i ∅).Nonempty := by
    rw [hga i hi]
    exact card_pos.mp ((hts _).mp (List.getElem_mem hi)).2
  have htotA : tot s.sizes s.inA = k := by
    rw [← hsizes, show s.inA = ts.map (bit · 2) from rfl, show gs = _ from rfl, List.map_map]
    change tot (ts.map fun t => (U.filter fun v => ty v = t).card) (ts.map (bit · 2)) = k
    rw [tot_regions U ts hnd ty hcover]
    have heq : (U.filter fun v => bit (ty v) 2 = true) = A := by
      ext v
      rw [mem_filter, ← (typed_bits m hab (hm4 v)).2.2.1]
      exact ⟨And.right, fun h => ⟨haC h,h⟩⟩
    rw [heq, show A.card = a.length from List.toFinset_card_of_nodup ha, hal]
  have htotB : tot s.sizes s.inB = 2 := by
    rw [← hsizes, show s.inB = ts.map (bit · 3) from rfl, show gs = _ from rfl, List.map_map]
    change tot (ts.map fun t => (U.filter fun v => ty v = t).card) (ts.map (bit · 3)) = 2
    rw [tot_regions U ts hnd ty hcover]
    have heq : (U.filter fun v => bit (ty v) 3 = true) = B := by
      ext v
      rw [mem_filter, ← (typed_bits m hab (hm4 v)).2.2.2.1]
      exact ⟨And.right, fun h => ⟨hbC h,h⟩⟩
    rw [heq, show B.card = b.length from List.toFinset_card_of_nodup hb, hbl]
  let earn (R : List ℕ) : Finset α :=
    if k = 1 then
      if tot R s.inA = 1 ∧ tot R s.inB = 2 then {e₁,e₂} else ∅
    else
      (if tot R s.inA = 2 then {e₁} else ∅) ∪ (if tot R s.inB = 2 then {e₂} else ∅)
  refine ⟨{
    piv := piv, groups := gs, x := e₁, outside := ((mem_lowTri G).mp he₁).1
    piv_nodup := hpnd, piv_set := hP, piv_counts := rfl, piv_le2 := hplen
    piv_deg := ?_, groups_len := List.length_map .., groups_card := hsizes
    groups_disj := ?_, groups_cover := ?_, mask_piv := ?_, mask_unused := ?_
    A := A, B := B, mask_A := ?_, mask_B := ?_, mask_ge := ?_
    kind := ?_, hlow := rfl, regime := ⟨rfl, hpG⟩
    earns := earn, earn_sub := ?_, earn_card := ?_, earn_hit := ?_ }, rfl, rfl⟩
  · intro v hv
    change (G.neighborFinset v).card = 3
    rw [card_neighborFinset_eq_degree]
    exact ((mem_pivots G).mp (hpG ▸ List.mem_toFinset.mpr hv)).2.1
  · intro i hi j hj hij
    have hi' : i < ts.length := by simpa [gs] using hi
    have hj' : j < ts.length := by simpa [gs] using hj
    rw [hga i hi', hga j hj']
    exact disjoint_filter.mpr fun v _ h1 h2 => hij ((hnd.getElem_inj_iff).mp (h1.symm.trans h2))
  · intro v
    constructor
    · rintro ⟨hC, hp⟩
      have hv : v ∈ U := mem_sdiff.mpr ⟨hC, by simpa using hp⟩
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hcover v hv)
      exact ⟨i, by simpa [gs] using hi, by rw [hga i hi]; exact mem_filter.mpr ⟨hv,heq.symm⟩⟩
    · rintro ⟨i, hi, hv⟩
      have hi' : i < ts.length := by simpa [gs] using hi
      rw [hga i hi'] at hv
      obtain ⟨hc,hp⟩ := mem_sdiff.mp (mem_filter.mp hv).1
      exact ⟨hc, by simpa using hp⟩
  · intro i hi v hv j hj
    have hi' : i < ts.length := by simpa [gs] using hi
    rw [hga i hi'] at hv
    rw [hty i hi', ← (mem_filter.mp hv).2, (typed_bits m hab (hm4 v)).2.1 j (by omega)]
    simp only [m, bit_maskL piv v j hj, decide_eq_true_eq]
  · intro i hi j hj hj2
    have hi' : i < ts.length := by simpa [gs] using hi
    obtain ⟨v,hv⟩ := hnonempty i hi'
    rw [hga i hi'] at hv
    rw [hty i hi', ← (mem_filter.mp hv).2, (typed_bits m hab (hm4 v)).2.1 j hj2]
    exact bit_of_lt ((maskL_lt piv v).trans_le (Nat.pow_le_pow_right (by decide) hj))
  · intro i hi v hv
    have hi' : i < ts.length := by simpa [gs] using hi
    rw [hga i hi'] at hv
    rw [hty i hi', ← (mem_filter.mp hv).2]
    exact (typed_bits m hab (hm4 v)).2.2.1
  · intro i hi v hv
    have hi' : i < ts.length := by simpa [gs] using hi
    rw [hga i hi'] at hv
    rw [hty i hi', ← (mem_filter.mp hv).2]
    exact (typed_bits m hab (hm4 v)).2.2.2.1
  · intro i hi
    have hi' : i < ts.length := by simpa [gs] using hi
    obtain ⟨v,hv⟩ := hnonempty i hi'
    rw [hga i hi'] at hv
    rw [hty i hi', ← (mem_filter.mp hv).2]
    exact (typed_bits m hab (hm4 v)).2.2.2.2
  · change k ≠ 0
    omega
  · intro R e hmem
    unfold earn at hmem
    split_ifs at hmem <;> simp at hmem <;> aesop
  · intro R hR hle hsome
    have hA := tot_le R s.sizes s.inA hR hle
    have hB := tot_le R s.sizes s.inB hR hle
    rw [htotA] at hA
    rw [htotB] at hB
    change (s.modeBonus R).isSome = true at hsome
    unfold JSpec.modeBonus at hsome ⊢
    dsimp only at hsome ⊢
    have hkind : s.kind = k := rfl
    rw [hkind] at hsome ⊢
    unfold earn
    generalize tot R s.inA = x at hA hsome ⊢
    generalize tot R s.inB = y at hB hsome ⊢
    rcases hk with hk | hk
    · rw [hk] at hA hsome ⊢
      interval_cases x <;> interval_cases y <;> simp [he, Nat.add_comm] at hsome ⊢
    · rw [hk] at hA hsome ⊢
      interval_cases x <;> interval_cases y <;> simp [he, Nat.add_comm] at hsome ⊢
  · intro R e hmem v hv
    have hAny : v ∈ A ∪ B → v ∈ core G := by
      intro h
      have hU : v ∈ U := (mem_union.mp h).elim (fun hv => haC hv) (fun hv => hbC hv)
      exact (mem_sdiff.mp hU).1
    unfold earn at hmem
    by_cases hk1 : k = 1
    · rw [ite_eq_left hk1] at hmem
      split_ifs at hmem with hsel
      · simp only [mem_insert, mem_singleton] at hmem
        have hvAB : v ∈ A ∪ B := hmem.elim (fun h => hN₁ (h ▸ hv)) (fun h => hN₂ (h ▸ hv))
        refine ⟨hAny hvAB, ?_⟩
        exact (mem_union.mp hvAB).imp
          (fun h => ⟨h, hsel.1.trans (htotA.trans hk1).symm⟩)
          (fun h => ⟨h, hsel.2.trans htotB.symm⟩)
      · exact (notMem_empty _ hmem).elim
    · rw [ite_eq_right hk1] at hmem
      have hk2 : k = 2 := hk.resolve_left hk1
      rcases mem_union.mp hmem with he | he
      · split_ifs at he with hsel
        · have hva : v ∈ A := hm₁ hk2 ((mem_singleton.mp he) ▸ hv)
          exact ⟨hAny (mem_union_left _ hva), Or.inl ⟨hva, hsel.trans (htotA.trans hk2).symm⟩⟩
        · exact (notMem_empty _ he).elim
      · split_ifs at he with hsel
        · have hvb : v ∈ B := hm₂ hk2 ((mem_singleton.mp he) ▸ hv)
          exact ⟨hAny (mem_union_right _ hvb), Or.inr ⟨hvb, hsel.trans htotB.symm⟩⟩
        · exact (notMem_empty _ he).elim

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
