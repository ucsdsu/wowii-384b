module

public import Wowii384b.JointEarMode
public import Wowii384b.JointEarDispatch

@[expose] public section

/-! Two-ear samples with independent pivots. -/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset UniformCert OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

structure PairData (s : JSpec) where
  piv : List α
  groups : List (Finset α)
  x : α
  outside : x ∉ core G
  piv_nodup : piv.Nodup
  piv_set : PivotSet G piv.toFinset
  piv_counts : piv.map G.numTrianglesAtVertex = s.pivots
  piv_deg : ∀ p ∈ piv, (G.neighborFinset p).card = s.degree
  piv_le2 : piv.length ≤ 2
  groups_len : groups.length = s.types.length
  groups_card : groups.map Finset.card = s.sizes
  groups_disj : ∀ i < groups.length, ∀ j < groups.length, i ≠ j →
    Disjoint (groups.getD i ∅) (groups.getD j ∅)
  groups_cover : ∀ v, (v ∈ core G ∧ v ∉ piv) ↔ ∃ a < groups.length, v ∈ groups.getD a ∅
  mask_piv : ∀ a < groups.length, ∀ v ∈ groups.getD a ∅, ∀ i (hi : i < piv.length),
    (G.Adj v piv[i] ↔ bit (s.tyOf a) i = true)
  mask_unused : ∀ a < groups.length, ∀ i, piv.length ≤ i → i < 2 → bit (s.tyOf a) i = false
  A : Finset α
  B : Finset α
  mask_A : ∀ a < groups.length, ∀ v ∈ groups.getD a ∅, (v ∈ A ↔ bit (s.tyOf a) 2 = true)
  mask_B : ∀ a < groups.length, ∀ v ∈ groups.getD a ∅, (v ∈ B ↔ bit (s.tyOf a) 3 = true)
  mask_ge : ∀ a < groups.length, (4 ≤ s.tyOf a ↔ bit (s.tyOf a) 2 = true ∨ bit (s.tyOf a) 3 = true)
  kind : s.kind ≠ 0
  hlow : s.low = false
  regime : s.degree = 3 ∧ piv.toFinset = pivots G
  earns : List ℕ → Finset α
  earn_sub : ∀ R, earns R ⊆ lowTri G
  earn_card : ∀ R, R.length = s.sizes.length → (∀ x ∈ R.zip s.sizes, x.1 ≤ x.2) →
    (s.modeBonus R).isSome = true →
    ((List.range s.pivots.length).filter fun i => 2 ≤ tot R (s.inT i)).length + (earns R).card =
      (s.modeBonus R).getD 0
  earn_hit : ∀ R, ∀ e ∈ earns R, ∀ v ∈ G.neighborFinset e, v ∈ core G ∧
    ((v ∈ A ∧ tot R s.inA = tot s.sizes s.inA) ∨ (v ∈ B ∧ tot R s.inB = tot s.sizes s.inB))
namespace PairData
variable {G} {s : JSpec} (D : PairData G s)

noncomputable def U : Finset α := core G \ D.piv.toFinset

open Classical in
noncomputable def gidx (v : α) : ℕ :=
  if h : ∃ a < D.groups.length, v ∈ D.groups.getD a ∅ then Classical.choose h else 0

def Zof (v : α) : List ℕ :=
  (List.range D.groups.length).map fun i => (G.neighborFinset v ∩ D.groups.getD i ∅).card

noncomputable def bOf (_D : PairData G s) (v : α) : ℕ := min 2 ((lowTri G).filter (G.Adj v)).card

def plan (R : List ℕ) : Plan α := D.groups.zip R

def bonusSet (R : List ℕ) : Finset α :=
  ((List.range D.piv.length).filter (fun i => 2 ≤ tot R (s.inT i))).toFinset.image (fun i => D.piv.getD i D.x) ∪
    D.earns R

end PairData

variable {G}
omit [Fintype α] [DecidableEq α] in
private theorem getD_eq' {β : Type*} (l : List β) {i : ℕ} (d : β) (h : i < l.length) :
    l.getD i d = l[i] := (List.getElem_eq_getD d).symm

/-- Pointwise floors dominated along a matching give a dominated sum. -/
private theorem sum_le_forall₂ {β : Type*} {P : ℕ → β → Prop} (val : β → ℤ) :
    ∀ {rs : List ℕ} {vs : List β} {fs : List ℤ}, List.Forall₂ P rs vs → fs.length = rs.length →
      (∀ r f v, (r, f) ∈ rs.zip fs → v ∈ vs → P r v → f ≤ val v) → fs.sum ≤ (vs.map val).sum := by
  intro rs vs fs h
  induction h generalizing fs with
  | nil => intro hl _; simp at hl; simp [hl]
  | @cons r v rs vs hP _ ih =>
    intro hl hpt
    match fs, hl with
    | [], hl => simp at hl
    | f :: fs, hl =>
      simp only [List.sum_cons, List.map_cons]
      have h1 := hpt r f v (by simp) (by simp) hP
      have h2 := ih (fs := fs) (by simpa using hl)
        (fun r' f' v' hm hv hp => hpt r' f' v' (by simp [hm]) (by simp [hv]) hp)
      linarith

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

namespace PairData
variable {s : JSpec} (D : PairData G s)

theorem mem_U {v : α} : v ∈ D.U ↔ v ∈ core G ∧ v ∉ D.piv := by
  simp [PairData.U]

theorem piv_length : D.piv.length = s.pivots.length := by
  rw [← D.piv_counts, List.length_map]

end PairData

/-- S4.2: rank floors are dominated by the values of the vertices matched to them. -/
theorem PairData.floors_le (hE : EarCore G) {s : JSpec} {c : JCert} (D : PairData G s)
    (hcard : (counts G).card = s.h) (hlen : c.floors.length = s.ranks.length)
    (hcap : ∀ v ∈ D.U, G.numTrianglesAtVertex v ≤ optCap s (D.gidx v) (D.Zof v) (D.bOf v))
    (hfl : ∀ v ∈ D.U, floorsOk s c.floors (optCap s (D.gidx v) (D.Zof v) (D.bOf v))
      (decide (4 ≤ s.tyOf (D.gidx v))) (optVal s c (D.gidx v) (D.Zof v) (D.bOf v)) = true) :
    c.floors.sum ≤ ∑ v ∈ D.U, optVal s c (D.gidx v) (D.Zof v) (D.bOf v) := by
  have hUcore : D.U ⊆ core G := fun v hv => (D.mem_U.mp hv).1
  have hUcard : D.U.card = s.n := by
    unfold PairData.U JSpec.n
    rw [card_sdiff_of_subset D.piv_set.core, List.toFinset_card_of_nodup D.piv_nodup, D.piv_length]
    have := hE.card_eq
    omega
  have hexcl : ∀ v ∈ D.U, G.numTrianglesAtVertex v ∉ s.pivots := by
    intro v hv hm
    rw [← D.piv_counts] at hm
    obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hm
    have hvU := D.mem_U.mp hv
    have := hE.inj_counts (D.piv_set.core (List.mem_toFinset.mpr hp)) hvU.1 hpv
    exact hvU.2 (this ▸ hp)
  obtain ⟨vs, hnd, hvs, hF⟩ := expectedRanks_matching (hE.inj_counts.mono (coe_subset.mpr hUcore))
    hUcard (fun v hv => hE.ge_two v (hUcore hv)) hexcl
  rw [← hvs, List.sum_toFinset _ hnd]
  refine sum_le_forall₂ _ hF hlen ?_
  rintro r f v hm hv ⟨hrle, hlo⟩
  have hvU : v ∈ D.U := hvs ▸ List.mem_toFinset.mpr hv
  have hok := hfl v hvU
  unfold floorsOk at hok
  rw [List.all_eq_true] at hok
  have h := hok (r, f) hm
  have hcap' := hrle.trans (hcap v hvU)
  simpa [D.hlow,hcap'] using h

/-! ## List and plan helpers for the mode bound -/

omit [Fintype α] [DecidableEq α] in
private theorem mem_zip_idx {β γ : Type*} {l : List β} {l' : List γ} {a : β} {b : γ}
    (h : (a, b) ∈ l.zip l') :
    ∃ j, ∃ (h1 : j < l.length) (h2 : j < l'.length), l[j] = a ∧ l'[j] = b := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  have hj' := hj
  rw [List.length_zip] at hj'
  refine ⟨j, by omega, by omega, ?_⟩
  rw [List.getElem_zip] at he
  simpa using he

theorem tot_le : ∀ (R M : List ℕ) (sel : List Bool), R.length = M.length →
    (∀ x ∈ R.zip M, x.1 ≤ x.2) → tot R sel ≤ tot M sel
  | [], [], _, _, _ => le_rfl
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _ => le_rfl
  | r :: R, m :: M, b :: sel, hl, hle => by
    have h1 := hle (r, m) (by simp)
    have := tot_le R M sel (by simpa using hl) (fun x hx => hle x (by simp [hx]))
    simp only [tot]
    split <;> omega

private theorem tot_eq_getD : ∀ (R M : List ℕ) (sel : List Bool), R.length = M.length →
    (∀ x ∈ R.zip M, x.1 ≤ x.2) → tot R sel = tot M sel →
    ∀ i, sel.getD i false = true → R.getD i 0 = M.getD i 0
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hi => by simp at hi
  | r :: R, m :: M, b :: sel, hl, hle, he, i, hi => by
    have h1 := hle (r, m) (by simp)
    have hle' := tot_le R M sel (by simpa using hl) (fun x hx => hle x (by simp [hx]))
    simp only [tot] at he
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hi ⊢
      subst hi
      simp only [ite_true] at he
      omega
    | succ i =>
      simp only [List.getD_cons_succ] at hi ⊢
      have : tot R sel = tot M sel := by split at he <;> omega
      exact tot_eq_getD R M sel (by simpa using hl) (fun x hx => hle x (by simp [hx])) this i hi

private theorem prodChoose_eq_zero : ∀ (M R : List ℕ) (i : ℕ), i < M.length → i < R.length →
    M.getD i 0 < R.getD i 0 → prodChoose M R = 0
  | [], _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, h2, _ => by simp at h2
  | m :: M, r :: R, 0, _, _, h => by
    simp only [List.getD_cons_zero] at h
    simp [prodChoose, chooseF_eq, Nat.choose_eq_zero_of_lt h]
  | m :: M, r :: R, i + 1, h1, h2, h => by
    simp only [prodChoose]
    rw [prodChoose_eq_zero M R i (by simpa using h1) (by simpa using h2) (by simpa using h), mul_zero]

private theorem success_le_prod (M Z R : List ℕ) (need : ℕ) : success M Z R need ≤ prodChoose M R := by
  dsimp only [success]
  exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

omit [Fintype α] in
private theorem mem_pool {p : Plan α} {v : α} : v ∈ pool p ↔ ∃ a ∈ p, v ∈ a.1 := by
  induction p with
  | nil => simp [pool]
  | cons a p ih => obtain ⟨U, r⟩ := a; simp [pool, ih]

omit [Fintype α] in
private theorem separated_of_pairwise : ∀ p : Plan α, (p.map Prod.fst).Pairwise Disjoint → Separated p
  | [] => fun _ => trivial
  | (U, r) :: p => fun h => by
    rw [List.map_cons, List.pairwise_cons] at h
    show Disjoint U (pool p) ∧ Separated p
    refine ⟨Finset.disjoint_left.mpr fun x hxU hxp => ?_, separated_of_pairwise p h.2⟩
    obtain ⟨a, ha, hxa⟩ := mem_pool.mp hxp
    exact Finset.disjoint_left.mp (h.1 a.1 (List.mem_map_of_mem ha)) hxU hxa

omit [Fintype α] in
private theorem histogram_zip (v : α) (N : Finset α) : ∀ (gs : List (Finset α)) (R : List ℕ),
    histogram v N (gs.zip R) =
      histList (gs.map fun U => (U.erase v).card) (gs.map fun U => (N ∩ U.erase v).card) R
  | [], _ => by simp [histogram, histList]
  | _ :: _, [] => by simp [histogram, histList]
  | g :: gs, r :: R => by simp [histogram, histList, histogram_zip v N gs R]

omit [Fintype α] in
/-- A draw meets a union of whole groups in exactly the drawn amounts of those groups. -/
private theorem card_inter_draws (T : Finset α) : ∀ (gs : List (Finset α)) (R : List ℕ) (sel : List Bool)
    (Dr : Finset α), Separated (gs.zip R) → Dr ∈ draws (gs.zip R) → R.length = gs.length →
    sel.length = gs.length →
    (∀ g b, (g, b) ∈ gs.zip sel → (b = true → g ⊆ T) ∧ (b = false → Disjoint g T)) →
    (T ∩ Dr).card = tot R sel
  | [], R, sel, Dr, _, hd, hR, _, _ => by
    rw [List.length_eq_zero_iff.mp hR]
    simp [draws] at hd
    simp [hd, tot]
  | _ :: _, [], _, _, _, _, hR, _, _ => by simp at hR
  | _ :: _, _ :: _, [], _, _, _, _, hs, _ => by simp at hs
  | g :: gs, r :: R, b :: sel, Dr, hsep, hd, hR, hs, hT => by
    rw [List.zip_cons_cons] at hsep hd
    obtain ⟨hdis, hsep⟩ := hsep
    obtain ⟨⟨d1, d2⟩, hm, rfl⟩ := mem_image.mp hd
    obtain ⟨h1, h2⟩ := mem_product.mp hm
    obtain ⟨h1s, h1c⟩ := mem_powersetCard.mp h1
    have h2s := drawn_subset h2
    have ih := card_inter_draws T gs R sel d2 hsep h2 (by simpa using hR) (by simpa using hs)
      (fun g' b' hm' => hT g' b' (by simp [hm']))
    rw [inter_union_distrib_left, card_union_of_disjoint
      (hdis.mono (inter_subset_right.trans h1s) (inter_subset_right.trans h2s)), ih]
    simp only [tot]
    congr 1
    have hgb := hT g b (by simp)
    cases b
    · have : T ∩ d1 = ∅ := disjoint_iff_inter_eq_empty.mp ((hgb.2 rfl).symm.mono_right h1s)
      simp [this]
    · have : T ∩ d1 = d1 := inter_eq_right.mpr (h1s.trans (hgb.1 rfl))
      simp [this, h1c]

namespace PairData
variable {s : JSpec} (D : PairData G s)

theorem mem_groups_U {a : ℕ} (ha : a < D.groups.length) {v : α} (hv : v ∈ D.groups.getD a ∅) :
    v ∈ D.U :=
  D.mem_U.mpr ((D.groups_cover v).mpr ⟨a, ha, hv⟩)

theorem gidx_spec {v : α} (hv : v ∈ D.U) :
    D.gidx v < D.groups.length ∧ v ∈ D.groups.getD (D.gidx v) ∅ := by
  have h : ∃ a < D.groups.length, v ∈ D.groups.getD a ∅ := (D.groups_cover v).mp (D.mem_U.mp hv)
  unfold PairData.gidx
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem gidx_unique {v : α} (hv : v ∈ D.U) {a : ℕ} (ha : a < D.groups.length)
    (hva : v ∈ D.groups.getD a ∅) : a = D.gidx v := by
  obtain ⟨hg, hvg⟩ := D.gidx_spec hv
  by_contra hne
  exact Finset.disjoint_left.mp (D.groups_disj a ha _ hg hne) hva hvg

theorem pool_plan {R : List ℕ} (hR : R.length = D.groups.length) : pool (D.plan R) = D.U := by
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha, hva⟩ := mem_pool.mp hv
    have : a.1 ∈ D.groups := by
      rw [← List.map_fst_zip (l₂ := R) hR.ge]
      exact List.mem_map_of_mem ha
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp this
    exact D.mem_groups_U hi (by rw [getD_eq' _ _ hi, he]; exact hva)
  · intro hv
    obtain ⟨hg, hvg⟩ := D.gidx_spec hv
    apply mem_pool.mpr
    have hm : D.groups.getD (D.gidx v) ∅ ∈ (D.plan R).map Prod.fst := by
      rw [PairData.plan, List.map_fst_zip hR.ge, getD_eq' _ _ hg]
      exact List.getElem_mem hg
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    exact ⟨a, ha, he ▸ hvg⟩

theorem separated_plan {R : List ℕ} (hR : R.length = D.groups.length) : Separated (D.plan R) := by
  apply separated_of_pairwise
  rw [PairData.plan, List.map_fst_zip hR.ge, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := D.groups_disj i hi j hj hij.ne
  rwa [getD_eq' _ _ hi, getD_eq' _ _ hj] at this

theorem card_draws {R : List ℕ} (hR : R.length = D.groups.length) :
    (draws (D.plan R)).card = prodChoose s.sizes R := by
  have h := congrArg Profile.total (histogram_eq (D.plan R) (D.separated_plan hR) D.x ∅)
  have hf : (draws (D.plan R)).filter (fun Dr => D.x ∉ Dr) = draws (D.plan R) := by
    apply filter_true_of_mem
    intro Dr hd he
    have := drawn_subset hd he
    rw [D.pool_plan hR] at this
    exact D.outside (D.mem_U.mp this).1
  rw [hf] at h
  simp only [profile] at h
  rw [h, PairData.plan, histogram_zip, histList_total _ _ _ (by simp) (by simp [hR]),
    ← D.groups_card]
  congr 1
  apply List.map_congr_left
  intro g hg
  rw [erase_eq_of_notMem]
  intro he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  exact D.outside (D.mem_U.mp (D.mem_groups_U hi (by rw [getD_eq' _ _ hi]; exact he))).1

theorem Mof_eq {v : α} (hv : v ∈ D.U) :
    D.groups.map (fun U => (U.erase v).card) = s.Mof (D.gidx v) := by
  obtain ⟨hg, hvg⟩ := D.gidx_spec hv
  apply List.ext_getElem
  · simp [JSpec.Mof, ← D.groups_card]
  · intro i h1 h2
    have hi : i < D.groups.length := by simpa using h1
    simp only [List.getElem_map, JSpec.Mof, List.getElem_range, ← D.groups_card]
    rw [getD_eq' _ _ (by simpa using hi), List.getElem_map]
    split_ifs with h
    · subst h
      rw [getD_eq' _ _ hg] at hvg
      rw [card_erase_of_mem hvg]
    · rw [erase_eq_of_notMem]
      · simp
      · intro hv'
        exact h (D.gidx_unique hv hi (by rw [getD_eq' _ _ hi]; exact hv'))

theorem Zof_eq (v : α) :
    D.groups.map (fun U => (G.neighborFinset v ∩ U.erase v).card) = D.Zof v := by
  apply List.ext_getElem
  · simp [PairData.Zof]
  · intro i h1 h2
    simp only [PairData.Zof, List.getElem_map, List.getElem_range]
    rw [getD_eq' _ _ (by simpa using h1), inter_erase, erase_eq_of_notMem]
    simp

theorem hist_eq {v : α} (hv : v ∈ D.U) (R : List ℕ) :
    histogram v (G.neighborFinset v) (D.plan R) = histList (s.Mof (D.gidx v)) (D.Zof v) R := by
  rw [PairData.plan, histogram_zip, D.Mof_eq hv, D.Zof_eq]

theorem mem_bonusSet {R : List ℕ} {w : α} : w ∈ D.bonusSet R ↔
    (∃ i, ∃ hi : i < D.piv.length, 2 ≤ tot R (s.inT i) ∧ D.piv[i] = w) ∨
      w ∈ D.earns R := by
  simp only [PairData.bonusSet, mem_union, mem_image, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨i, ⟨hi, h2⟩, rfl⟩
    exact ⟨i, hi, h2, (getD_eq' _ _ hi).symm⟩
  · rintro ⟨i, hi, h2, rfl⟩
    exact ⟨i, ⟨hi, h2⟩, getD_eq' _ _ hi⟩

theorem ear_out {R : List ℕ} {e : α} (he : e ∈ D.earns R) : e ∉ core G :=
  ((mem_lowTri G).mp (D.earn_sub R he)).1

theorem bonus_disj (R : List ℕ) : Disjoint (D.bonusSet R) D.U := by
  refine Finset.disjoint_left.mpr fun w hwB hwU => ?_
  rcases D.mem_bonusSet.mp hwB with ⟨i, hi, _, rfl⟩ | he
  · exact (D.mem_U.mp hwU).2 (List.getElem_mem hi)
  · exact D.ear_out he (D.mem_U.mp hwU).1

theorem sel_image_core (P : ℕ → Bool) :
    ((List.range D.piv.length).filter P).toFinset.image (fun i => D.piv.getD i D.x) ⊆ core G := by
  intro w hw
  simp only [mem_image, List.mem_toFinset, List.mem_filter, List.mem_range] at hw
  obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hw
  rw [getD_eq' _ _ hi]
  exact D.piv_set.core (List.mem_toFinset.mpr (List.getElem_mem hi))

theorem card_sel_image (P : ℕ → Bool) :
    (((List.range D.piv.length).filter P).toFinset.image (fun i => D.piv.getD i D.x)).card =
      ((List.range D.piv.length).filter P).length := by
  rw [card_image_of_injOn, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  intro i hi j hj hij
  simp only [mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hi hj
  simp only [getD_eq' _ _ hi.1, getD_eq' _ _ hj.1] at hij
  exact (D.piv_nodup.getElem_inj_iff).mp hij

theorem card_bonusSet {R : List ℕ} (hR : R.length = s.sizes.length)
    (hle : ∀ x ∈ R.zip s.sizes, x.1 ≤ x.2)
    (hsome : (s.modeBonus R).isSome = true) :
    (D.bonusSet R).card = (s.modeBonus R).getD 0 := by
  have hdis : Disjoint (((List.range D.piv.length).filter fun i => 2 ≤ tot R (s.inT i)).toFinset.image
      (fun i => D.piv.getD i D.x)) (D.earns R) :=
    disjoint_left.mpr fun _ hp he => D.ear_out he (D.sel_image_core _ hp)
  unfold PairData.bonusSet
  rw [card_union_of_disjoint hdis, D.card_sel_image, D.piv_length]
  exact D.earn_card R hR hle hsome

theorem full_group {R : List ℕ} (hR : R.length = s.sizes.length)
    (hle : ∀ x ∈ R.zip s.sizes, x.1 ≤ x.2)
    {v e : α} (hv : v ∈ D.U) (he : e ∈ D.earns R) (ha : v ∈ G.neighborFinset e) :
    R.getD (D.gidx v) 0 = s.sizes.getD (D.gidx v) 0 := by
  obtain ⟨hg, hvg⟩ := D.gidx_spec hv
  have hgt : D.gidx v < s.types.length := D.groups_len ▸ hg
  rcases (D.earn_hit R e he v ha).2 with ⟨hm,ht⟩ | ⟨hm,ht⟩
  · apply tot_eq_getD R s.sizes s.inA hR hle ht
    rw [getD_eq' _ _ (by simpa [JSpec.inA] using hgt)]
    simp only [JSpec.inA, List.getElem_map]
    have := (D.mask_A _ hg v hvg).mp hm
    rwa [JSpec.tyOf, getD_eq' _ _ hgt] at this
  · apply tot_eq_getD R s.sizes s.inB hR hle ht
    rw [getD_eq' _ _ (by simpa [JSpec.inB] using hgt)]
    simp only [JSpec.inB, List.getElem_map]
    have := (D.mask_B _ hg v hvg).mp hm
    rwa [JSpec.tyOf, getD_eq' _ _ hgt] at this

theorem bonus_kept (hE : EarCore G)
     {R : List ℕ} (hR : R.length = D.groups.length) (hle : ∀ x ∈ R.zip s.sizes, x.1 ≤ x.2) {Dr : Finset α}
    (hd : Dr ∈ draws (D.plan R)) :
    D.bonusSet R ⊆ kept G (proposal (D.plan R) (D.bonusSet R) Dr) := by
  have hsep := D.separated_plan hR
  have hDU : Dr ⊆ D.U := D.pool_plan hR ▸ drawn_subset hd
  have hdis := D.bonus_disj R
  intro w hw
  refine mem_filter.mpr ⟨mem_union_left _ hw, ?_⟩
  have hsub : G.neighborFinset w ∩ Dr ⊆
      G.neighborFinset w \ proposal (D.plan R) (D.bonusSet R) Dr := by
    intro u hu
    obtain ⟨hN, hu⟩ := mem_inter.mp hu
    refine mem_sdiff.mpr ⟨hN, ?_⟩
    simp only [proposal, mem_union, mem_sdiff, not_or, not_and, not_not]
    exact ⟨fun hB => Finset.disjoint_left.mp hdis hB (hDU hu), fun _ => hu⟩
  refine le_trans ?_ (card_le_card hsub)
  have hlenT : ∀ i, (s.inT i).length = D.groups.length := fun i => by
    simp [JSpec.inT, D.groups_len]
  rcases D.mem_bonusSet.mp hw with ⟨i, hi, h2, rfl⟩ | he
  · rw [card_inter_draws _ D.groups R (s.inT i) Dr hsep hd hR (hlenT i)]
    · exact h2
    · intro g b hgb
      obtain ⟨j, hj1, hj2, rfl, rfl⟩ := mem_zip_idx hgb
      have hjt : j < s.types.length := by rw [← D.groups_len]; exact hj1
      have hb : (s.inT i)[j] = bit (s.tyOf j) i := by
        simp only [JSpec.inT, JSpec.tyOf, List.getElem_map, getD_eq' _ _ hjt]
      have hm := fun v (hv : v ∈ D.groups[j]) =>
        D.mask_piv j hj1 v (by rw [getD_eq' _ _ hj1]; exact hv) i hi
      constructor
      · intro hb1 v hv
        exact (G.mem_neighborFinset ..).mpr ((hm v hv).mpr (hb ▸ hb1)).symm
      · intro hb0
        refine Finset.disjoint_left.mpr fun v hv hvN => ?_
        have := (hm v hv).mp ((G.mem_neighborFinset ..).mp hvN).symm
        rw [← hb, hb0] at this
        exact Bool.false_ne_true this

  · have hsubN : G.neighborFinset w ⊆ Dr := by
      intro v hv
      have hu := (D.earn_hit R w he v hv).1
      have hvU : v ∈ D.U := by
        refine D.mem_U.mpr ⟨hu, fun hp => ?_⟩
        have hwv := (G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset ..).mp hv).symm
        rw [D.piv_set.unsup _ (List.mem_toFinset.mpr hp)] at hwv
        exact D.ear_out he (mem_filter.mp hwv).1
      have hlen : R.length = s.sizes.length := by rw [hR, ← D.groups_card, List.length_map]
      have hfull := D.full_group hlen hle hvU he hv
      obtain ⟨ha, hvG⟩ := D.gidx_spec hvU
      let a := D.gidx v
      let T := D.groups.getD a ∅
      have hsel := card_inter_draws T D.groups R ((List.range D.groups.length).map (fun i => decide (i = a)))
        Dr hsep hd hR (by simp)
      have hcard : (T ∩ Dr).card = T.card := by
        have ht : tot R ((List.range D.groups.length).map (fun i => decide (i = a))) = T.card := by
          rw [tot_eq_sum _ _ D.groups.length hR.le, sum_eq_single_of_mem a (mem_range.mpr ha)]
          · rw [getD_eq' _ _ (by simpa using ha), List.getElem_map, List.getElem_range,
              decide_eq_true rfl, ite_eq_left rfl, hfull, ← D.groups_card, getD_eq' _ _ (by simpa using ha),
              List.getElem_map]
            simp [T, a, ha]
          · intro i hi hne
            simp [mem_range.mp hi, hne]
        rw [← ht]
        apply hsel
        intro g b hgb
        obtain ⟨j, hj, hj', rfl, rfl⟩ := mem_zip_idx hgb
        simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not]
        constructor
        · intro hja
          subst j
          simp [T, a, ha]
        · intro hja
          have hdj := D.groups_disj _ hj _ ha hja
          rwa [getD_eq' _ _ hj] at hdj
      have heq := eq_of_subset_of_card_le inter_subset_left hcard.ge
      have hvT : v ∈ T := hvG
      rw [← heq] at hvT
      exact (mem_inter.mp hvT).2
    rw [inter_eq_left.mpr hsubN]
    obtain ⟨x,y,_,_,_,_,hxy,hN⟩ := hE.ear_shape w (D.earn_sub R he)
    rw [hN, card_pair hxy.ne]

theorem vertex_le {R : List ℕ} (hR : R.length = s.sizes.length)
    (hle : ∀ x ∈ R.zip s.sizes, x.1 ≤ x.2) {v : α} (hv : v ∈ D.U) :
    success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) ≤
      (histogram v (G.neighborFinset v) (D.plan R)).success (need G D.U (D.bonusSet R) v) := by
  obtain ⟨hg, hvg⟩ := D.gidx_spec hv
  have hgl : D.groups.length = s.sizes.length := by rw [← D.groups_card, List.length_map]
  have hMlen : (s.Mof (D.gidx v)).length = s.sizes.length := by simp [JSpec.Mof]
  have hZlen : (D.Zof v).length = (s.Mof (D.gidx v)).length := by
    rw [hMlen, ← hgl]; simp [PairData.Zof]
  by_cases hcase : ∃ e ∈ D.earns R, G.Adj v e
  · obtain ⟨e,he,ha⟩ := hcase
    have hRa := D.full_group hR hle hv he ((G.mem_neighborFinset ..).mpr ha.symm)
    have hpos : 0 < s.sizes.getD (D.gidx v) 0 := by
      rw [← D.groups_card, getD_eq' _ _ (by simpa using hg), List.getElem_map]
      rw [getD_eq' _ _ hg] at hvg
      exact card_pos.mpr ⟨v, hvg⟩
    have hz : prodChoose (s.Mof (D.gidx v)) R = 0 := by
      apply prodChoose_eq_zero _ _ (D.gidx v) (by rw [hMlen, ← hgl]; exact hg)
        (by rw [hR, ← hgl]; exact hg)
      rw [hRa]
      simp only [JSpec.Mof]
      rw [getD_eq' _ _ (by simpa [← hgl] using hg), List.getElem_map, List.getElem_range, ite_eq_left rfl]
      omega
    exact (success_le_prod _ _ _ _).trans (hz ▸ Nat.zero_le _)
  · rw [D.hist_eq hv R, success_eq_histList _ _ _ hZlen (hR.trans hMlen.symm)
      (2 - D.bOf v - unsel s (D.gidx v) R) (by omega)]
    apply profile_success_antitone
    unfold need
    suffices D.bOf v + unsel s (D.gidx v) R ≤ (G.neighborFinset v \ (D.U ∪ D.bonusSet R)).card by
      omega
    set P := ((List.range D.piv.length).filter fun i =>
      bit (s.tyOf (D.gidx v)) i && decide (tot R (s.inT i) < 2)).toFinset.image
        (fun i => D.piv.getD i D.x) with hP
    have hPc : P.card = unsel s (D.gidx v) R := by
      rw [hP, D.card_sel_image, D.piv_length]
      rfl
    have hPsub : P ⊆ G.neighborFinset v \ (D.U ∪ D.bonusSet R) := by
      intro w hw
      rw [hP] at hw
      simp only [mem_image, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      obtain ⟨i, ⟨hi, hbit, hlt⟩, rfl⟩ := hw
      rw [getD_eq' _ _ hi]
      refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((D.mask_piv _ hg v hvg i hi).mpr hbit), ?_⟩
      rw [mem_union, not_or]
      refine ⟨fun h => (D.mem_U.mp h).2 (List.getElem_mem hi), fun h => ?_⟩
      rcases D.mem_bonusSet.mp h with ⟨j, hj, h2, he⟩ | he
      · have := (D.piv_nodup.getElem_inj_iff).mp he
        subst this
        omega
      · exact D.ear_out he (D.piv_set.core (List.mem_toFinset.mpr (List.getElem_mem hi)))
    let E := (lowTri G).filter (G.Adj v)
    have hdis : Disjoint E P := disjoint_left.mpr fun _ he hp =>
      ((mem_lowTri G).mp (mem_filter.mp he).1).1 (D.sel_image_core _ hp)
    have hs : E ∪ P ⊆ G.neighborFinset v \ (D.U ∪ D.bonusSet R) := by
      refine union_subset ?_ hPsub
      intro e he
      obtain ⟨heL, heA⟩ := mem_filter.mp he
      have ho := ((mem_lowTri G).mp heL).1
      refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr heA, ?_⟩
      rw [mem_union, not_or]
      refine ⟨fun hu => ho (D.mem_U.mp hu).1, fun hb => ?_⟩
      rcases D.mem_bonusSet.mp hb with ⟨i, hi, _, rfl⟩ | hea
      · exact ho (D.piv_set.core (List.mem_toFinset.mpr (List.getElem_mem hi)))
      · exact hcase ⟨e,hea,heA⟩
    have h := card_le_card hs
    rw [card_union_of_disjoint hdis, hPc] at h
    exact le_trans (add_le_add_left (min_le_right 2 E.card) _) h

end PairData

/-- S4.4: under "no feasible set above K", each mode's charged successes are at most its deficit. -/
theorem PairData.mode_le (hE : EarCore G) {s : JSpec} {c : JCert} (D : PairData G s)
    (hc : checkJointEar s c = true)
    (hno : ∀ S, Feasible G S → S.card ≤ s.h / 2) {R : List ℕ} {w : ℕ} (hR : (R, w) ∈ c.modes) :
    (∑ v ∈ D.U, (success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) : ℤ)) ≤
      (prodChoose s.sizes R : ℤ) * ((s.h / 2 : ℕ) - ((s.modeBonus R).getD 0 : ℕ)) := by
  have _ := hE
  have hm := hc
  unfold checkJointEar at hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨hRlen, hle⟩, hsome⟩ := hm.1.1.2 (R, w) hR
  dsimp only at hRlen hle hsome
  clear hm
  have hRg : R.length = D.groups.length := by rw [hRlen, ← D.groups_card, List.length_map]
  have hcr := stratified_credit G (D.plan R) (D.separated_plan hRg) (D.bonusSet R)
    (by rw [D.pool_plan hRg]; exact D.bonus_disj R) (fun Dr hd => D.bonus_kept hE hRg hle hd)
  rw [D.pool_plan hRg, D.card_draws hRg, D.card_bonusSet hRlen hle hsome] at hcr
  have hkept : ∑ Dr ∈ draws (D.plan R), (kept G (proposal (D.plan R) (D.bonusSet R) Dr)).card ≤
      prodChoose s.sizes R * (s.h / 2) := by
    rw [← D.card_draws hRg, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun Dr _ => hno _ (kept_feasible G _)
  have hv : ∑ v ∈ D.U, success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) ≤
      ∑ v ∈ D.U, (histogram v (G.neighborFinset v) (D.plan R)).success (need G D.U (D.bonusSet R) v) :=
    sum_le_sum fun v hv => D.vertex_le hRlen hle hv
  have hnat : prodChoose s.sizes R * (s.modeBonus R).getD 0 +
      ∑ v ∈ D.U, success (s.Mof (D.gidx v)) (D.Zof v) R (2 - D.bOf v - unsel s (D.gidx v) R) ≤
      prodChoose s.sizes R * (s.h / 2) := by
    omega
  generalize s.h / 2 = K at hnat ⊢
  have hz := (Nat.cast_le (α := ℤ)).mpr hnat
  push_cast at hz
  rw [mul_sub]
  linarith

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
