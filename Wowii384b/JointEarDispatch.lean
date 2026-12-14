module

public import Wowii384b.JointEarData
public import Wowii384b.JointEarCover

@[expose] public section

/-!
# JointEar dispatch: a one-ear core realizes an enumerated pattern
-/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

variable (G) in
/-- Pivot mask of `v`: bit `i` records adjacency to `ps[i]`. -/
def maskL : List α → α → ℕ
  | [], _ => 0
  | p :: ps, v => (if G.Adj v p then 1 else 0) + 2 * maskL ps v

omit [Fintype α] [DecidableEq α] in
theorem maskL_lt (ps : List α) (v : α) : maskL G ps v < 2 ^ ps.length := by
  induction ps with
  | nil => simp [maskL]
  | cons p ps ih => simp only [maskL, List.length_cons, pow_succ]; split_ifs <;> omega

omit [Fintype α] [DecidableEq α] in
theorem bit_maskL (ps : List α) (v : α) (i : ℕ) (hi : i < ps.length) :
    bit (maskL G ps v) i = decide (G.Adj v ps[i]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp only [maskL, bit, pow_zero, Nat.div_one]; split_ifs with h <;> simp [h]
    | succ i =>
      rw [List.getElem_cons_succ, ← ih i (by simpa using hi)]
      have h2 : ((if G.Adj v p then 1 else 0) + 2 * maskL G ps v) / 2 = maskL G ps v := by
        split_ifs <;> omega
      simp only [maskL, bit]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, h2]

theorem bit_of_lt {m i : ℕ} (h : m < 2 ^ i) : bit m i = false := by
  simp [bit, Nat.div_eq_of_lt h]

theorem bit_typ {m : ℕ} (hm : m < 4) (c : Prop) [Decidable c] :
    (∀ j < 2, bit (m + if c then 8 else 0) j = bit m j) ∧ bit (m + if c then 8 else 0) 2 = false ∧
      bit (m + if c then 8 else 0) 3 = decide c ∧ (4 ≤ m + (if c then 8 else 0) ↔ c) ∧
      (m + if c then 8 else 0) ∈ allTypes := by
  by_cases hc : c <;> simp only [hc, ite_true, ite_false, decide_true, decide_false] <;>
    interval_cases m <;> refine ⟨fun j hj => ?_, by decide, by decide, by simp, by decide⟩ <;>
    interval_cases j <;> decide

theorem reg_sum3 (reg : List ℕ) (h : reg.length ≤ 3) :
    reg.sum = reg.getD 0 0 + reg.getD 1 0 + reg.getD 2 0 := by
  rcases reg with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at h ⊢ <;> omega

omit [Fintype α] in
/-- Group sizes of the typed partition of `U` match `typeCount`. -/
theorem count_types (U : Finset α) (mask : α → ℕ) (hm : ∀ v, mask v < 4) {x y : α}
    (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) (reg : List ℕ) (hreglen : reg.length ≤ 3)
    (hreg : ∀ t, 1 ≤ t → t < 4 → (U.filter (fun v => mask v = t)).card = reg.getD (t - 1) 0) :
    ∀ t ∈ allTypes, ((U.filter (fun v => mask v + (if v = x ∨ v = y then 8 else 0) = t)).card : ℤ) =
      typeCount U.card reg (mask x) (mask y) t := by
  intro t ht
  have hyUx : y ∈ U.erase x := mem_erase.mpr ⟨hxy.symm, hyU⟩
  have hsplit : ∀ f : α → ℕ, ∑ v ∈ U, f v = f x + f y + ∑ v ∈ (U.erase x).erase y, f v := by
    intro f
    rw [← add_sum_erase U f hxU, ← add_sum_erase _ f hyUx, add_assoc]
  have hW : ∀ v ∈ (U.erase x).erase y, ¬ (v = x ∨ v = y) := by
    intro v hv
    have h1 := ne_of_mem_erase hv
    have h2 := ne_of_mem_erase (mem_of_mem_erase hv)
    tauto
  have hM : ∀ s, (U.filter (fun v => mask v = s)).card = (if mask x = s then 1 else 0) +
      (if mask y = s then 1 else 0) + ∑ v ∈ (U.erase x).erase y, if mask v = s then 1 else 0 := by
    intro s; rw [card_filter, hsplit]
  have hC : ∀ s, (U.filter (fun v => mask v + (if v = x ∨ v = y then 8 else 0) = s)).card =
      (if mask x + 8 = s then 1 else 0) + (if mask y + 8 = s then 1 else 0) +
        ∑ v ∈ (U.erase x).erase y, if mask v = s then 1 else 0 := by
    intro s
    rw [card_filter, hsplit]
    simp only [true_or, or_true, ite_true]
    congr 1
    exact sum_congr rfl fun v hv => by rw [ite_eq_right (hW v hv), add_zero]
  have hpart : (U.filter (fun v => mask v = 0)).card + (U.filter (fun v => mask v = 1)).card +
      (U.filter (fun v => mask v = 2)).card + (U.filter (fun v => mask v = 3)).card = U.card := by
    rw [card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun v _ => ?_
    have := hm v
    interval_cases (mask v) <;> simp
  have hbig : ∀ s, 4 ≤ s → (∑ v ∈ (U.erase x).erase y, if mask v = s then 1 else 0) = 0 := by
    intro s hs
    exact sum_eq_zero fun v _ => by have := hm v; rw [ite_eq_right (by omega)]
  have h1 : (U.filter (fun v => mask v = 1)).card = reg.getD 0 0 := hreg 1 le_rfl (by decide)
  have h2 : (U.filter (fun v => mask v = 2)).card = reg.getD 1 0 := hreg 2 (by decide) (by decide)
  have h3 : (U.filter (fun v => mask v = 3)).card = reg.getD 2 0 := hreg 3 (by decide) (by decide)
  have hsum := reg_sum3 reg hreglen
  have hx4 := hm x
  have hy4 := hm y
  have et := hM t
  have bt := hbig t
  rw [hC t]
  simp only [allTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  clear hM hC hsplit hW hbig hreg
  generalize (∑ v ∈ (U.erase x).erase y, if mask v = t then 1 else 0) = w at et bt ⊢
  generalize mask x = a at *
  generalize mask y = b at *
  unfold typeCount
  generalize reg.sum = S at *
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    split_ifs at et ⊢ <;> first | contradiction | (push_cast; omega)

/-- Assemble the spec and the joint data from a designated pivot list. -/
theorem build {e x y : α} (hone : lowTri G = {e})
    (hx : x ∈ core G) (hy : y ∈ core G) (hxy : G.Adj x y) (hex : G.Adj e x) (hey : G.Adj e y)
    (hNe : G.neighborFinset e = {x, y}) {h : ℕ} (hcore : (core G).card = h - 2)
    {piv : List α} (hnd : piv.Nodup) (hset : PivotSet G piv.toFinset) (hlen : piv.length ≤ 2)
    {degree : ℕ} (hdeg : ∀ p ∈ piv, (G.neighborFinset p).card = degree)
    {reg : List ℕ} (hreglen : reg.length ≤ 3)
    (hreg : ∀ t, 1 ≤ t → t < 4 →
      ((core G \ piv.toFinset).filter (fun v => maskL G piv v = t)).card = reg.getD (t - 1) 0)
    (hregime : (degree = 3 ∧ piv.toFinset = pivots G) ∨ (degree = 4 ∧ pivots G = ∅ ∧
      (piv.map G.numTrianglesAtVertex = [] →
        ∀ v ∈ core G, v ≠ x → v ≠ y → 5 ≤ (coreNeighbors G v).card))) :
    ∃ s, mkSpec h degree (piv.map G.numTrianglesAtVertex) reg (maskL G piv x) (maskL G piv y)
        (min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
        (decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
          (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) = some s ∧
      0 ≤ remainingZ s ∧ Nonempty (JointData G s) := by
  have he : e ∉ core G := ((mem_lowTri G).mp (hone ▸ mem_singleton_self e)).1
  have hnotP : ∀ {a}, G.Adj e a → a ∉ piv.toFinset := by
    intro a hea haP
    have : e ∈ G.neighborFinset a := (G.mem_neighborFinset a e).mpr hea.symm
    rw [hset.unsup a haP] at this
    exact he (mem_filter.mp this).1
  have hxU : x ∈ core G \ piv.toFinset := mem_sdiff.mpr ⟨hx, hnotP hex⟩
  have hyU : y ∈ core G \ piv.toFinset := mem_sdiff.mpr ⟨hy, hnotP hey⟩
  have hm4 : ∀ v, maskL G piv v < 4 := fun v => (maskL_lt piv v).trans_le (by
    calc 2 ^ piv.length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hlen
      _ = 4 := by norm_num)
  have hUcard : (core G \ piv.toFinset).card = h - 2 - (piv.map G.numTrianglesAtVertex).length := by
    rw [card_sdiff_of_subset hset.core, hcore, List.toFinset_card_of_nodup hnd, List.length_map]
  have hcount := count_types (core G \ piv.toFinset) (maskL G piv) hm4 hxU hyU hxy.ne reg hreglen hreg
  rw [hUcard] at hcount
  have htyp_bits : ∀ v, _ := fun v => bit_typ (hm4 v) (v = x ∨ v = y)
  have hall : allTypes.all (fun t => decide (0 ≤ typeCount (h - 2 - (piv.map G.numTrianglesAtVertex).length)
      reg (maskL G piv x) (maskL G piv y) t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [← hcount t ht]
    simp
  obtain ⟨types, htypes⟩ : ∃ types, types = allTypes.filter fun t => decide (0 < typeCount
      (h - 2 - (piv.map G.numTrianglesAtVertex).length) reg (maskL G piv x) (maskL G piv y) t) := ⟨_, rfl⟩
  have hmk : mkSpec h degree (piv.map G.numTrianglesAtVertex) reg (maskL G piv x) (maskL G piv y)
      (min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
      (decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
        (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) =
      some ⟨h, 0, degree, piv.map G.numTrianglesAtVertex, types, types.map fun t => (typeCount
        (h - 2 - (piv.map G.numTrianglesAtVertex).length) reg (maskL G piv x) (maskL G piv y) t).toNat,
        min 3 (coreNeighbors G x ∩ coreNeighbors G y).card,
        decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
        (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))⟩ := by
    unfold mkSpec
    dsimp only
    rw [ite_eq_left hall, htypes]
  have hmemT : ∀ t, t ∈ types ↔ t ∈ allTypes ∧ 0 < typeCount
      (h - 2 - (piv.map G.numTrianglesAtVertex).length) reg (maskL G piv x) (maskL G piv y) t := by
    intro t; subst htypes; simp [List.mem_filter]
  have htnd : types.Nodup := htypes ▸ List.Nodup.filter _ (by decide)
  have hvT : ∀ v ∈ core G \ piv.toFinset,
      (maskL G piv v + if v = x ∨ v = y then 8 else 0) ∈ types := by
    intro v hv
    have hA := (htyp_bits v).2.2.2.2
    refine (hmemT _).mpr ⟨hA, ?_⟩
    rw [← hcount _ hA]
    have : 0 < ((core G \ piv.toFinset).filter fun w => (maskL G piv w + if w = x ∨ w = y then 8 else 0) =
        (maskL G piv v + if v = x ∨ v = y then 8 else 0)).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
    exact_mod_cast this
  have hgrp : ∀ a (ha : a < types.length), ∃ v ∈ core G \ piv.toFinset,
      (maskL G piv v + if v = x ∨ v = y then 8 else 0) = types[a] := by
    intro a ha
    have hmem := (hmemT _).mp (List.getElem_mem ha)
    rw [← hcount _ hmem.1] at hmem
    obtain ⟨v, hv⟩ := card_pos.mp (by exact_mod_cast hmem.2)
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  have hgetD : ∀ a (ha : a < types.length),
      (types.map fun t => (core G \ piv.toFinset).filter
        fun v => (maskL G piv v + if v = x ∨ v = y then 8 else 0) = t).getD a ∅ =
      (core G \ piv.toFinset).filter fun v => (maskL G piv v + if v = x ∨ v = y then 8 else 0) = types[a] := by
    intro a ha
    simp [List.getD_eq_getElem?_getD, ha]
  have htyD : ∀ a (ha : a < types.length), types.getD a 0 = types[a] := by
    intro a ha
    simp [List.getD_eq_getElem?_getD, ha]
  refine ⟨_, hmk, ?_, ⟨?_⟩⟩
  · -- remaining common neighbors
    obtain ⟨gx, hgx, hgxe⟩ := List.getElem_of_mem (hvT x hxU)
    obtain ⟨gy, hgy, hgye⟩ := List.getElem_of_mem (hvT y hyU)
    let L := (List.range (piv.map G.numTrianglesAtVertex).length).filter fun i =>
      (List.range types.length).all fun g => !(bit (types.getD g 0) 3) || bit (types.getD g 0) i
    have hL : ∀ i ∈ L, ∃ hi : i < piv.length, G.Adj x piv[i] ∧ G.Adj y piv[i] := by
      intro i hi
      simp only [L, List.mem_filter, List.mem_range, List.length_map, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hi
      obtain ⟨hi, hall⟩ := hi
      refine ⟨hi, ?_, ?_⟩
      · have := hall gx hgx
        rw [htyD gx hgx, hgxe, (htyp_bits x).2.2.1, (htyp_bits x).1 i (by omega),
          bit_maskL piv x i hi] at this
        simpa using this
      · have := hall gy hgy
        rw [htyD gy hgy, hgye, (htyp_bits y).2.2.1, (htyp_bits y).1 i (by omega),
          bit_maskL piv y i hi] at this
        simpa using this
    have hLnd : L.Nodup := List.nodup_range.filter _
    have hLlen : L.length ≤ piv.length :=
      (List.length_filter_le _ _).trans (by simp)
    have hLcard : L.length ≤ (piv.toFinset.filter fun p => G.Adj p x ∧ G.Adj p y).card := by
      rw [← List.toFinset_card_of_nodup hLnd]
      refine card_le_card_of_injOn (fun i => piv.getD i x) ?_ ?_
      · intro i hi
        obtain ⟨hi', h1, h2⟩ := hL i (List.mem_toFinset.mp hi)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi'), h1.symm, h2.symm⟩
      · intro i hi j hj hij
        obtain ⟨hi', -⟩ := hL i (List.mem_toFinset.mp hi)
        obtain ⟨hj', -⟩ := hL j (List.mem_toFinset.mp hj)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
          List.getElem?_eq_getElem hj', Option.getD_some] at hij
        exact (hnd.getElem_inj_iff).mp hij
    have hco := common_ordinary G hset (hnotP hex) (hnotP hey)
    show (0 : ℤ) ≤ Int.ofNat (min 3 (coreNeighbors G x ∩ coreNeighbors G y).card) - Int.ofNat L.length
    simp only [Int.ofNat_eq_natCast]
    omega
  · refine
      { piv := piv
        groups := types.map fun t => (core G \ piv.toFinset).filter
          fun v => (maskL G piv v + if v = x ∨ v = y then 8 else 0) = t
        e₁ := e, x := x, y := y
        piv_nodup := hnd, piv_set := hset, piv_counts := rfl, piv_deg := hdeg, piv_le2 := hlen
        groups_len := by simp
        groups_card := ?_, groups_disj := ?_, groups_cover := ?_, mask_piv := ?_, mask_unused := ?_
        mask_end := ?_, mask_A := ?_, mask_ge := ?_
        kind_one := rfl, ear_one := hone, hx := hx, hy := hy, hxy := hxy, he₁x := hex, he₁y := hey
        hNe₁ := hNe, hq := rfl, hlow := rfl, regime := hregime }
    · rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have := hcount t ((hmemT t).mp ht).1
      simp only [Function.comp_apply]
      rw [← this, Int.toNat_natCast]
    · intro i hi j hj hij
      rw [List.length_map] at hi hj
      rw [hgetD i hi, hgetD j hj]
      exact disjoint_filter.mpr fun v _ h1 h2 => hij ((htnd.getElem_inj_iff).mp (h1.symm.trans h2))
    · intro v
      constructor
      · rintro ⟨hvc, hvp⟩
        have hvU : v ∈ core G \ piv.toFinset := mem_sdiff.mpr ⟨hvc, by simpa using hvp⟩
        obtain ⟨a, ha, hav⟩ := List.getElem_of_mem (hvT v hvU)
        refine ⟨a, by simpa using ha, ?_⟩
        rw [hgetD a ha]
        exact mem_filter.mpr ⟨hvU, hav.symm⟩
      · rintro ⟨a, ha, hv⟩
        rw [List.length_map] at ha
        rw [hgetD a ha] at hv
        obtain ⟨h1, h2⟩ := mem_sdiff.mp (mem_filter.mp hv).1
        exact ⟨h1, by simpa using h2⟩
    · intro a ha v hv i hi
      rw [List.length_map] at ha
      rw [hgetD a ha] at hv
      obtain ⟨-, hvt⟩ := mem_filter.mp hv
      show _ ↔ bit (types.getD a 0) i = true
      rw [htyD a ha, ← hvt, (htyp_bits v).1 i (by omega), bit_maskL piv v i hi]
      simp
    · intro a ha i hi1 hi2
      rw [List.length_map] at ha
      obtain ⟨v, -, hvt⟩ := hgrp a ha
      show bit (types.getD a 0) i = false
      rw [htyD a ha, ← hvt, (htyp_bits v).1 i hi2]
      exact bit_of_lt ((maskL_lt piv v).trans_le (Nat.pow_le_pow_right (by decide) hi1))
    · intro a ha v hv
      rw [List.length_map] at ha
      rw [hgetD a ha] at hv
      obtain ⟨-, hvt⟩ := mem_filter.mp hv
      show _ ↔ bit (types.getD a 0) 3 = true
      rw [htyD a ha, ← hvt, (htyp_bits v).2.2.1]
      simp
    · intro a ha
      rw [List.length_map] at ha
      obtain ⟨v, -, hvt⟩ := hgrp a ha
      show bit (types.getD a 0) 2 = false
      rw [htyD a ha, ← hvt]
      exact (htyp_bits v).2.1
    · intro a ha
      rw [List.length_map] at ha
      obtain ⟨v, -, hvt⟩ := hgrp a ha
      show 4 ≤ types.getD a 0 ↔ bit (types.getD a 0) 3 = true
      rw [htyD a ha, ← hvt, (htyp_bits v).2.2.1, (htyp_bits v).2.2.2.1]
      simp

theorem mem_endMasks {a b p : ℕ} (hab : a ≤ b) (hb : b < 2 ^ p) : (a, b) ∈ endMasks p := by
  simp only [endMasks, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨a, by omega, b, ⟨hb, hab⟩, rfl, rfl⟩

theorem mem_qlows {degree : ℕ} {pivots : List ℕ} {ex ey q : ℕ} {low : Bool} (hq : q ≤ 3)
    (h1 : low = true → q < 2 ∧ 2 ∉ pivots) (h2 : degree = 4 → ex + ey = 2 → q ≠ 0)
    (h3 : degree = 4 → pivots ≠ [] → pivots.getD 0 0 ≤ pinCap 4 (ex + ey) q low) :
    (q, low) ∈ qlows degree pivots ex ey := by
  simp only [qlows, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  refine ⟨⟨q, by omega, by cases low <;> simp⟩, ?_⟩
  have A : (low && (decide (2 ≤ q) || pivots.contains 2)) = false := by
    cases low
    · rfl
    · obtain ⟨hq2, hp2⟩ := h1 rfl
      simp only [Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
      exact ⟨hq2, by simpa using hp2⟩
  have B : (degree == 4 && ex + ey == 2 && q == 0) = false := by
    by_cases hd : degree = 4
    · by_cases he : ex + ey = 2
      · simp [h2 hd he]
      · simp [he]
    · simp [hd]
  have C : (degree == 4 && !pivots.isEmpty && decide (pinCap 4 (ex + ey) q low < pivots.getD 0 0)) =
      false := by
    by_cases hd : degree = 4
    · by_cases hp : pivots = []
      · simp [hp]
      · have := h3 hd hp
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
        exact Or.inr this
    · simp [hd]
  rw [A, B, C]
  rfl

theorem common_le_of_two (hE : EarCore G) {e a b : α} (hone : lowTri G = {e}) (ha : a ∈ core G)
    (hb : b ∈ core G) (hea : G.Adj e a) (hab : G.Adj a b) (ht : G.numTrianglesAtVertex a = 2) :
    (coreNeighbors G a ∩ coreNeighbors G b).card ≤ 1 := by
  obtain ⟨hcnt, -⟩ := earCore_counts_and_ears G hE ha
  have hear : 1 ≤ ((lowTri G).filter (G.Adj a)).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨hone ▸ mem_singleton_self e, hea.symm⟩⟩
  have hle : (coreNeighbors G a ∩ coreNeighbors G b).card ≤ (coreTri G a).card := by
    refine card_le_card_of_injOn (fun w => ({a, b, w} : Finset α)) ?_ ?_
    · intro w hw
      simp only [coe_inter, Set.mem_inter_iff, mem_coe, coreNeighbors, mem_filter] at hw
      obtain ⟨⟨hwc, haw⟩, -, hbw⟩ := hw
      simp only [coreTri, mem_coe, mem_filter, mem_trianglesThrough]
      refine ⟨⟨is3Clique_triple_iff.mpr ⟨hab, haw, hbw⟩, mem_insert_self _ _⟩, ?_⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · intro w₁ hw₁ w₂ _ heq
      simp only [coe_inter, Set.mem_inter_iff, mem_coe, coreNeighbors, mem_filter] at hw₁
      have : w₁ ∈ ({a, b, w₂} : Finset α) := by
        change ({a, b, w₁} : Finset α) = {a, b, w₂} at heq
        rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact absurd h hw₁.1.2.ne.symm
      · exact absurd h hw₁.2.2.ne.symm
      · exact h
  omega

/-- Order the endpoints by mask, check the enumerated ranges, and build the pattern. -/
theorem finish (hE : EarCore G) {e x y : α} (hone : lowTri G = {e})
    (hx : x ∈ core G) (hy : y ∈ core G) (hxy : G.Adj x y) (hex : G.Adj e x) (hey : G.Adj e y)
    (hNe : G.neighborFinset e = {x, y}) {h : ℕ} (hcore : (core G).card = h - 2)
    {piv : List α} (hnd : piv.Nodup) (hset : PivotSet G piv.toFinset) (hlen : piv.length ≤ 2)
    {degree : ℕ} (hdeg : ∀ p ∈ piv, (G.neighborFinset p).card = degree)
    {reg : List ℕ} (hreglen : reg.length ≤ 3)
    (hreg : ∀ t, 1 ≤ t → t < 4 →
      ((core G \ piv.toFinset).filter (fun v => maskL G piv v = t)).card = reg.getD (t - 1) 0)
    (hregime : (degree = 3 ∧ piv.toFinset = pivots G) ∨ (degree = 4 ∧ pivots G = ∅ ∧
      (piv.map G.numTrianglesAtVertex = [] →
        ∀ v ∈ core G, v ≠ x → v ≠ y → 5 ≤ (coreNeighbors G v).card)))
    (hcase : (degree, piv.map G.numTrianglesAtVertex) ∈ oneCases)
    (hregm : reg ∈ regions degree (piv.map G.numTrianglesAtVertex))
    (hdeg4 : degree = 4 → piv.length ≤ 1)
    (hpin : ∀ p, piv = [p] → degree = 4 → G.numTrianglesAtVertex p ≤
      pinCap 4 (maskL G piv x + maskL G piv y) (min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
        (decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
          (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1)))) :
    ∃ degree pivots reg ex ey q low s,
      (degree, pivots) ∈ oneCases ∧ reg ∈ regions degree pivots ∧
      (ex, ey) ∈ endMasks pivots.length ∧ (q, low) ∈ qlows degree pivots ex ey ∧
      mkSpec h degree pivots reg ex ey q low = some s ∧ 0 ≤ remainingZ s ∧
      Nonempty (JointData G s) := by
  have he : e ∉ core G := ((mem_lowTri G).mp (hone ▸ mem_singleton_self e)).1
  have hnotP : ∀ {a}, G.Adj e a → a ∉ piv.toFinset := by
    intro a hea haP
    have : e ∈ G.neighborFinset a := (G.mem_neighborFinset a e).mpr hea.symm
    rw [hset.unsup a haP] at this
    exact he (mem_filter.mp this).1
  have hql : (min 3 (coreNeighbors G x ∩ coreNeighbors G y).card,
      decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
        (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))) ∈
      qlows degree (piv.map G.numTrianglesAtVertex) (maskL G piv x) (maskL G piv y) := by
    refine mem_qlows (min_le_left _ _) ?_ ?_ ?_
    · intro hlow
      simp only [decide_eq_true_eq] at hlow
      refine ⟨?_, ?_⟩
      · rcases hlow with ⟨h2, -⟩ | ⟨h2, -⟩
        · have := common_le_of_two hE hone hx hy hex hxy h2
          omega
        · have := common_le_of_two hE hone hy hx hey hxy.symm h2
          rw [inter_comm] at this
          omega
      · intro hmem
        obtain ⟨p, hp, hp2⟩ := List.mem_map.mp hmem
        have hpc : p ∈ core G := hset.core (List.mem_toFinset.mpr hp)
        rcases hlow with ⟨h2, -⟩ | ⟨h2, -⟩
        · have := hE.inj_counts hpc hx (hp2.trans h2.symm)
          exact hnotP hex (this ▸ List.mem_toFinset.mpr hp)
        · have := hE.inj_counts hpc hy (hp2.trans h2.symm)
          exact hnotP hey (this ▸ List.mem_toFinset.mpr hp)
    · intro hd hsum
      have hl := hdeg4 hd
      rcases piv with _ | ⟨p, _ | ⟨p', ps⟩⟩
      · simp [maskL] at hsum
      · simp only [maskL, mul_zero, add_zero] at hsum
        split_ifs at hsum with h1 h2 <;> try omega
        have hpc : p ∈ core G := hset.core (by simp)
        have : p ∈ coreNeighbors G x ∩ coreNeighbors G y := by
          simp only [coreNeighbors, mem_inter, mem_filter]
          exact ⟨⟨hpc, h1⟩, hpc, h2⟩
        have := card_pos.mpr ⟨p, this⟩
        omega
      · simp at hl
    · intro hd hne
      have hl := hdeg4 hd
      rcases piv with _ | ⟨p, _ | ⟨p', ps⟩⟩
      · simp at hne
      · exact hpin p rfl hd
      · simp at hl
  have hmx := maskL_lt (G := G) piv x
  have hmy := maskL_lt (G := G) piv y
  rcases le_total (maskL G piv x) (maskL G piv y) with hle | hle
  · obtain ⟨s, h1, h2, h3⟩ := build hone hx hy hxy hex hey hNe hcore hnd hset hlen hdeg hreglen hreg hregime
    exact ⟨degree, _, reg, _, _, _, _, s, hcase, hregm, mem_endMasks hle (by simpa using hmy), hql,
      h1, h2, h3⟩
  · obtain ⟨s, h1, h2, h3⟩ := build hone hy hx hxy.symm hey hex (by rw [hNe, pair_comm]) hcore hnd
      hset hlen hdeg hreglen hreg (by
        rcases hregime with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, fun hp v hv hvy hvx => h3 hp v hv hvx hvy⟩)
    refine ⟨degree, _, reg, _, _, _, _, s, hcase, hregm, mem_endMasks hle (by simpa using hmx), ?_,
      h1, h2, h3⟩
    have hlow : decide ((G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1) ∨
        (G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1)) =
        decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
        (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1)) :=
      decide_eq_decide.mpr or_comm
    rw [hlow, inter_comm]
    unfold qlows at hql ⊢
    rw [Nat.add_comm] at hql
    exact hql

omit [Fintype α] in
theorem card_filter_pair (S : Finset α) {x y : α} (hxy : x ≠ y) :
    (S.filter fun w => w = x ∨ w = y).card = (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  have : (S.filter fun w => w = x ∨ w = y) = ({x, y} : Finset α).filter (· ∈ S) := by
    ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  rw [this, filter_insert, filter_singleton]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, hxy]

/-- A single designated pivot `p` with core neighborhood: its mask-1 region is `N(p)`. -/
theorem single_regions {p : α} (hN : G.neighborFinset p = coreNeighbors G p) :
    ∀ t, 1 ≤ t → t < 4 → ((core G \ [p].toFinset).filter (fun v => maskL G [p] v = t)).card =
      [(G.neighborFinset p).card].getD (t - 1) 0 := by
  intro t h1 h4
  interval_cases t
  · congr 1
    ext v
    simp only [mem_filter, mem_sdiff, List.toFinset_cons, List.toFinset_nil, insert_empty,
      mem_singleton, maskL, mul_zero, add_zero]
    constructor
    · rintro ⟨-, h⟩
      split_ifs at h with hvp
      · exact (G.mem_neighborFinset p v).mpr hvp.symm
    · intro hv
      have hvp := (G.mem_neighborFinset p v).mp hv
      rw [hN] at hv
      exact ⟨⟨(mem_filter.mp hv).1, hvp.ne.symm⟩, ite_eq_left hvp.symm⟩
  all_goals
    simp only [List.getD_cons_succ, List.getD_nil, Nat.add_one_sub_one,
      card_eq_zero, filter_eq_empty_iff, maskL, mul_zero, add_zero]
    intro v _
    split_ifs <;> simp

/-- Every one-ear core with no feasible set of size `≥ (h+1)/2` realizes an enumerated
one-ear pattern whose spec is defined and not vacuous. -/
theorem one_ear_pattern (hE : EarCore G) {e : α} (hone : lowTri G = {e}) {h : ℕ}
    (hcard : (counts G).card = h) (hodd : h % 2 = 1)
    (hno : ∀ S, Feasible G S → S.card ≤ h / 2) :
    ∃ degree pivots reg ex ey q low s,
      (degree, pivots) ∈ oneCases ∧ reg ∈ regions degree pivots ∧
      (ex, ey) ∈ endMasks pivots.length ∧ (q, low) ∈ qlows degree pivots ex ey ∧
      mkSpec h degree pivots reg ex ey q low = some s ∧ 0 ≤ remainingZ s ∧
      Nonempty (JointData G s) := by
  obtain ⟨x, y, hx, hy, hex, hey, hxy, hNe⟩ := hE.ear_shape e (hone ▸ mem_singleton_self e)
  have hcore : (core G).card = h - 2 := by have := hE.card_eq; omega
  have hnoAB : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
    rintro ⟨A, B, hA, hB, hAB⟩
    have := hno A hA
    have := hno B hB
    have := hE.card_eq
    omega
  have hPsub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
  obtain ⟨hPle, hPind⟩ := pivots_independent_of_ge_two G hE.inj_counts hE.ge_two
  have hPset : PivotSet G (pivots G) :=
    ⟨hPsub, fun p hp => ((mem_pivots G).mp hp).2.2.symm, hPind⟩
  have hPdeg : ∀ p ∈ pivots G, (G.neighborFinset p).card = 3 := fun p hp => by
    rw [card_neighborFinset_eq_degree, ((mem_pivots G).mp hp).2.1]
  have hP23 : ∀ p ∈ pivots G, G.numTrianglesAtVertex p = 2 ∨ G.numTrianglesAtVertex p = 3 := by
    intro p hp
    have h2 := hE.ge_two p (hPsub hp)
    have h3 := pivot_triangles_le_three G hp
    omega
  by_cases hPne : (pivots G).Nonempty
  · -- one or two degree-3 pivots
    have hcard12 : (pivots G).card = 1 ∨ (pivots G).card = 2 := by
      have := hPne.card_pos
      omega
    rcases hcard12 with h1 | h2
    · obtain ⟨p, hp⟩ := card_eq_one.mp h1
      have hpP : p ∈ pivots G := hp ▸ mem_singleton_self p
      have hpN := ((mem_pivots G).mp hpP).2.2.symm
      have hreg := single_regions (G := G) hpN
      rw [hPdeg p hpP] at hreg
      refine finish hE hone hx hy hxy hex hey hNe hcore (piv := [p]) (List.nodup_singleton p)
        (by simpa [hp] using hPset) (by simp) (degree := 3) (by simpa using hPdeg p hpP)
        (reg := [3]) (by simp) hreg (Or.inl ⟨rfl, by simp [hp]⟩) ?_ (by simp [regions])
        (by omega) (fun _ _ h => absurd h (by decide))
      rcases hP23 p hpP with h | h <;> simp [oneCases, h]
    · obtain ⟨p₁, p₂, hne, hp⟩ := card_eq_two.mp h2
      have hp₁ : p₁ ∈ pivots G := by rw [hp]; simp
      have hp₂ : p₂ ∈ pivots G := by rw [hp]; simp
      have key : ∀ a b, a ∈ pivots G → b ∈ pivots G → a ≠ b → pivots G = {a, b} →
          G.numTrianglesAtVertex a = 2 → G.numTrianglesAtVertex b = 3 → ?_ := ?_
      · rcases hP23 p₁ hp₁ with h1 | h1 <;> rcases hP23 p₂ hp₂ with h2 | h2
        · exact absurd (hE.inj_counts (hPsub hp₁) (hPsub hp₂) (h1.trans h2.symm)) hne
        · exact key p₁ p₂ hp₁ hp₂ hne hp h1 h2
        · exact key p₂ p₁ hp₂ hp₁ hne.symm (by rw [hp, pair_comm]) h2 h1
        · exact absurd (hE.inj_counts (hPsub hp₁) (hPsub hp₂) (h1.trans h2.symm)) hne
      intro a b ha hb hab hP ha2 hb3
      have hNa := ((mem_pivots G).mp ha).2.2.symm
      have hNb := ((mem_pivots G).mp hb).2.2.symm
      have hda := hPdeg a ha
      have hdb := hPdeg b hb
      have hnab : ¬ G.Adj a b := hPind a ha b hb
      have hUa : ∀ v, G.Adj v a → v ∈ core G ∧ v ≠ a ∧ v ≠ b := by
        intro v hv
        have : v ∈ G.neighborFinset a := (G.mem_neighborFinset a v).mpr hv.symm
        rw [hNa] at this
        refine ⟨(mem_filter.mp this).1, hv.ne, ?_⟩
        rintro rfl
        exact hnab hv.symm
      have hUb : ∀ v, G.Adj v b → v ∈ core G ∧ v ≠ a ∧ v ≠ b := by
        intro v hv
        have : v ∈ G.neighborFinset b := (G.mem_neighborFinset b v).mpr hv.symm
        rw [hNb] at this
        refine ⟨(mem_filter.mp this).1, ?_, hv.ne⟩
        rintro rfl
        exact hnab hv
      have hc2 : (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2 := by
        by_contra hc
        have hcle : (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 3 :=
          hda ▸ card_le_card inter_subset_left
        have h1 : G.neighborFinset a ∩ G.neighborFinset b = G.neighborFinset a :=
          eq_of_subset_of_card_le inter_subset_left (by omega)
        have h2 : G.neighborFinset a = G.neighborFinset b :=
          eq_of_subset_of_card_le (by rw [← h1]; exact inter_subset_right) (by omega)
        have s1 := overlap_sum G hPset ha
        have s2 := overlap_sum G hPset hb
        rw [h2] at s1
        omega
      have htoF : [a, b].toFinset = pivots G := by rw [hP]; simp
      have hreg : ∀ t, 1 ≤ t → t < 4 →
          ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = t)).card =
            [3 - (G.neighborFinset a ∩ G.neighborFinset b).card,
              3 - (G.neighborFinset a ∩ G.neighborFinset b).card,
              (G.neighborFinset a ∩ G.neighborFinset b).card].getD (t - 1) 0 := by
        intro t h1 h4
        have hsa := card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
        have hsb := card_sdiff_add_card_inter (G.neighborFinset b) (G.neighborFinset a)
        rw [inter_comm] at hsb
        interval_cases t
        · have : ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = 1)) =
              G.neighborFinset a \ G.neighborFinset b := by
            ext v
            by_cases hva : G.Adj v a <;> by_cases hvb : G.Adj v b <;>
              simp [maskL, hva, hvb, G.adj_comm a v, G.adj_comm b v, hUa v, hUb v]
          rw [this]
          simp
          omega
        · have : ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = 2)) =
              G.neighborFinset b \ G.neighborFinset a := by
            ext v
            by_cases hva : G.Adj v a <;> by_cases hvb : G.Adj v b <;>
              simp [maskL, hva, hvb, G.adj_comm a v, G.adj_comm b v, hUa v, hUb v]
          rw [this]
          simp
          omega
        · have : ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = 3)) =
              G.neighborFinset a ∩ G.neighborFinset b := by
            ext v
            by_cases hva : G.Adj v a <;> by_cases hvb : G.Adj v b <;>
              simp [maskL, hva, hvb, G.adj_comm a v, G.adj_comm b v, hUa v, hUb v]
          rw [this]
          simp
      refine finish hE hone hx hy hxy hex hey hNe hcore (piv := [a, b]) (by simp [hab])
        (by rw [htoF]; exact hPset) (by simp) (degree := 3)
        (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption) (by simp) hreg
        (Or.inl ⟨rfl, htoF⟩) (by simp [oneCases, ha2, hb3]) ?_ (by omega)
        (fun _ _ h => absurd h (by decide))
      simp only [regions, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
      simp only [show (3 : ℕ) ≠ 4 by decide, ite_false, List.mem_map, List.mem_range]
      exact ⟨_, by omega, rfl⟩
  · have hP0 : pivots G = ∅ := not_nonempty_iff_eq_empty.mp hPne
    have hears : ∀ v, v ≠ x → v ≠ y → (lowTri G).filter (G.Adj v) = ∅ := by
      intro v hvx hvy
      rw [hone]
      ext w
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨rfl, hve⟩
        have : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hve.symm
        rw [hNe] at this
        simp only [mem_insert, mem_singleton] at this
        tauto
      · simp
    have hNv : ∀ v ∈ core G, v ≠ x → v ≠ y → G.neighborFinset v = coreNeighbors G v := by
      intro v hv hvx hvy
      have hext := hE.ext_eq_ears v hv
      rw [hears v hvx hvy, sdiff_eq_empty_iff_subset] at hext
      ext w
      simp only [coreNeighbors, mem_filter, mem_neighborFinset]
      exact ⟨fun h => ⟨hext ((G.mem_neighborFinset v w).mpr h), h⟩, fun h => h.2⟩
    by_cases hb4 : ∃ v ∈ core G, v ≠ x ∧ v ≠ y ∧ (coreNeighbors G v).card = 4
    · obtain ⟨v, hv, hvx, hvy, hv4⟩ := hb4
      have hN := hNv v hv hvx hvy
      have hcnt := (earCore_counts_and_ears G hE hv).1
      rw [hears v hvx hvy, card_empty, add_zero] at hcnt
      have hpc := ear_pin_cap G hE (hone ▸ mem_singleton_self e) hx hy hv hvx hvy hex hey hxy hNe
        (by intro w _; rw [hP0]; simp) hnoAB
      simp only at hpc
      rw [hv4, card_filter_pair _ hxy.ne] at hpc
      have hux : (if x ∈ coreNeighbors G v then 1 else 0) = maskL G [v] x := by
        simp [maskL, coreNeighbors, hx, G.adj_comm]
      have huy : (if y ∈ coreNeighbors G v then 1 else 0) = maskL G [v] y := by
        simp [maskL, coreNeighbors, hy, G.adj_comm]
      rw [hux, huy] at hpc
      have hcap : ∀ u ≤ 2, ∀ q ≤ 3, ∀ low : Bool, pinCap 4 u q low ≤ 5 := by decide
      have hux1 : maskL G [v] x ≤ 1 := by simp only [maskL]; split_ifs <;> omega
      have huy1 : maskL G [v] y ≤ 1 := by simp only [maskL]; split_ifs <;> omega
      have h5 := hcap (maskL G [v] x + maskL G [v] y) (by omega)
        (min 3 (coreNeighbors G x ∩ coreNeighbors G y).card) (min_le_left _ _)
        (decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
          (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1)))
      have ht2 := hE.ge_two v hv
      have hreg := single_regions (G := G) hN
      rw [hN, hv4] at hreg
      refine finish hE hone hx hy hxy hex hey hNe hcore (piv := [v]) (List.nodup_singleton v)
        ⟨by simp [hv], by simp [hN], by simp⟩ (by simp) (degree := 4)
        (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          rw [hN, hv4])
        (reg := [4]) (by simp) hreg (Or.inr ⟨rfl, hP0, by simp⟩) ?_ (by simp [regions])
        (by simp) ?_
      · have : G.numTrianglesAtVertex v ≤ 5 := by rw [hcnt]; exact hpc.trans h5
        simp only [List.map_cons, List.map_nil]
        generalize G.numTrianglesAtVertex v = t at this ht2 ⊢
        interval_cases t <;> simp [oneCases]
      · intro p hp _
        simp only [List.cons.injEq, and_true] at hp
        subst hp
        rw [hcnt]
        exact hpc
    · push Not at hb4
      refine finish hE hone hx hy hxy hex hey hNe hcore (piv := []) List.nodup_nil
        ⟨by simp, by simp, by simp⟩ (by simp) (degree := 4) (by simp) (reg := []) (by simp) ?_
        (Or.inr ⟨rfl, hP0, fun _ v hv hvx hvy => ?_⟩) (by simp [oneCases]) (by simp [regions])
        (by simp) (by simp)
      · intro t h1 _
        rw [filter_false_of_mem (fun v _ => by simp only [maskL]; omega)]
        simp
      · have hN := hNv v hv hvx hvy
        have hdeg3 : 3 ≤ (coreNeighbors G v).card := by
          rw [← hN, card_neighborFinset_eq_degree]
          exact (mem_core G).mp hv
        have hne3 : (coreNeighbors G v).card ≠ 3 := by
          intro h3
          have : v ∈ pivots G := (mem_pivots G).mpr
            ⟨hv, by rw [← card_neighborFinset_eq_degree, hN, h3], hN.symm⟩
          rw [hP0] at this
          simp at this
        have := hb4 v hv hvx hvy
        omega

end WrittenOnTheWallII.GraphConjecture384b.JointEar
