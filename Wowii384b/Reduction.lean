module

public import Wowii384b.OddCycle
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- A core vertex is a pivot (`B_3`) if it has degree 3 and all its neighbors lie in `core G`. -/
def IsPivot (v : α) : Prop :=
  v ∈ core G ∧ G.degree v = 3 ∧ coreNeighbors G v = G.neighborFinset v

instance (v : α) : Decidable (IsPivot G v) := by
  unfold IsPivot; infer_instance

def pivots : Finset α := (core G).filter (IsPivot G)

theorem mem_pivots {v : α} : v ∈ pivots G ↔ IsPivot G v := by
  simp only [pivots, mem_filter, IsPivot, and_self_left]

/-- Low-degree vertices that lie in at least one triangle. -/
noncomputable def lowTri : Finset α :=
  univ.filter (fun y => y ∉ core G ∧ 0 < G.numTrianglesAtVertex y)

theorem mem_lowTri {y : α} : y ∈ lowTri G ↔ y ∉ core G ∧ 0 < G.numTrianglesAtVertex y := by
  simp [lowTri]

/-- Every vertex in `lowTri` has degree 2 and lies in a unique triangle `{y, a, b}`
with `neighborFinset y = {a, b}`. -/
theorem lowTri_shape {y : α} (hy : y ∈ lowTri G) :
    ∃ a b, G.Adj y a ∧ G.Adj y b ∧ G.Adj a b ∧
      G.neighborFinset y = {a, b} ∧ trianglesThrough G y = {{y, a, b}} := by
  obtain ⟨hyc, hpos⟩ := (mem_lowTri G).mp hy
  have hl : G.degree y ≤ 2 := by
    have := mt (mem_core G).mpr hyc; omega
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (trianglesThrough G y).card from hpos)
  obtain ⟨a, b, hya, hyb, hab, rfl⟩ := triangle_shape G hs
  refine ⟨a, b, hya, hyb, hab, neighbors_of_degree_le_two G hl hya hyb hab.ne, ?_⟩
  ext t
  simp only [mem_singleton]
  exact ⟨fun ht => low_triangle_unique G hl ht hs, fun e => e ▸ hs⟩

theorem lowTri_count_eq_one {y : α} (hy : y ∈ lowTri G) : G.numTrianglesAtVertex y = 1 := by
  obtain ⟨a, b, _, _, _, _, ht⟩ := lowTri_shape G hy
  change (trianglesThrough G y).card = 1
  rw [ht, card_singleton]

/-- A low-degree triangle vertex cannot have both its neighbors outside `core G` when `G` is
connected and `core G` is nonempty. -/
theorem lowTri_meets_core (h : G.Connected) (hne : (core G).Nonempty)
    {y a b : α} (hy : y ∉ core G) (hya : G.Adj y a) (hyb : G.Adj y b) (hab : G.Adj a b) :
    a ∈ core G ∨ b ∈ core G := by
  by_contra hnone
  push Not at hnone
  obtain ⟨ha, hb⟩ := hnone
  have hlo (x : α) (hx : x ∉ core G) : G.degree x ≤ 2 := by
    have := mt (mem_core G).mpr hx; omega
  have hclosed : (↑({y, a, b} : Finset α) : Set α) = Set.univ := by
    apply closed_eq_univ G h ⟨y, by simp⟩
    intro v w hv hw
    have hv' : v ∈ ({y, a, b} : Finset α) := hv
    have hmem := (G.mem_neighborFinset v w).mpr hw
    simp only [mem_insert, mem_singleton] at hv'
    change w ∈ ({y, a, b} : Finset α)
    rcases hv' with rfl | rfl | rfl
    · rw [neighbors_of_degree_le_two G (hlo _ hy) hya hyb hab.ne] at hmem
      exact mem_insert_of_mem hmem
    · rw [neighbors_of_degree_le_two G (hlo _ ha) hya.symm hab hyb.ne] at hmem
      simp only [mem_insert, mem_singleton] at hmem ⊢; tauto
    · rw [neighbors_of_degree_le_two G (hlo _ hb) hyb.symm hab.symm hya.ne] at hmem
      simp only [mem_insert, mem_singleton] at hmem ⊢; tauto
  obtain ⟨v, hv⟩ := hne
  have hm : v ∈ ({y, a, b} : Finset α) := by
    change v ∈ (↑({y, a, b} : Finset α) : Set α); rw [hclosed]; exact Set.mem_univ _
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl <;> contradiction

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- Truncate a simple path at the first vertex satisfying a decidable predicate `P`. -/
theorem first_hit {P : α → Prop} [DecidablePred P] :
    ∀ {s t : α} (W : G.Walk s t), W.IsPath → P t →
      ∃ (z : α) (W₁ : G.Walk s z), W₁.IsPath ∧ P z ∧
        (∀ x ∈ W₁.support, x ∈ W.support) ∧
        (∀ x ∈ W₁.support, P x → x = z)
  | s, _, .nil, _, ht => ⟨s, .nil, .nil, ht, fun _ h => h, fun _ h _ => by simpa using h⟩
  | s, _, .cons hadj W', hp, ht => by
    by_cases hPs : P s
    · exact ⟨s, .nil, .nil, hPs, fun x hx => by simp at hx; subst hx; exact Walk.start_mem_support _,
        fun x hx _ => by simpa using hx⟩
    · obtain ⟨hp', hsW'⟩ := Walk.cons_isPath_iff hadj W' |>.mp hp
      obtain ⟨z, W₁, hW₁p, hPz, hsub, hfirst⟩ := first_hit W' hp' ht
      refine ⟨z, .cons hadj W₁, (Walk.cons_isPath_iff hadj W₁).mpr ⟨hW₁p, fun h => hsW' (hsub _ h)⟩,
        hPz, fun x hx => ?_, fun x hx hPx => ?_⟩
      · simp only [Walk.support_cons, List.mem_cons] at hx ⊢
        exact hx.imp_right (hsub x)
      · simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (hPs hPx).elim
        · exact hfirst x hx hPx

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem isPath_append_of_inter_eq_mid {s m t : α}
    (W₁ : G.Walk s m) (W₂ : G.Walk m t) (h₁ : W₁.IsPath) (h₂ : W₂.IsPath)
    (hinter : ∀ x, x ∈ W₁.support → x ∈ W₂.support → x = m) :
    (W₁.append W₂).IsPath := by
  induction W₁ with
  | nil => exact h₂
  | @cons x y z hxy W₁' ih =>
    obtain ⟨h₁', hxW₁'⟩ := (Walk.cons_isPath_iff hxy W₁').mp h₁
    rw [Walk.cons_append, Walk.cons_isPath_iff]
    refine ⟨ih W₂ h₁' h₂ (fun w hw₁ hw₂ => hinter w (List.mem_cons_of_mem _ hw₁) hw₂), ?_⟩
    intro hx
    rw [Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · exact hxW₁' hx
    · have hxm := hinter x (List.mem_cons_self ..) hx
      subst hxm
      exact hxW₁' W₁'.end_mem_support

omit [Fintype α] [DecidableRel G.Adj] in
private theorem start_notMem_support_dropUntil {s t z : α} (W : G.Walk s t) (hW : W.IsPath)
    (hz : z ∈ W.support) (hsz : s ≠ z) : s ∉ (W.dropUntil z hz).support := by
  cases W with
  | nil => simp at hz; exact (hsz hz.symm).elim
  | cons hadj W' =>
    obtain ⟨_, hsW'⟩ := (Walk.cons_isPath_iff hadj W').mp hW
    have hz' : z ∈ W'.support := by
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.resolve_left hsz.symm
    intro hs
    have hdrop : (Walk.cons hadj W').dropUntil z hz = W'.dropUntil z hz' := by
      simp [Walk.dropUntil, hsz]
    rw [hdrop] at hs
    exact hsW' (W'.support_dropUntil_subset_support hz' hs)

/-- Walking from `q` to `a` avoiding `p` while a triangle `{a, u, w}` sits in `core G`
disjoint from `{p, q}`: the component of `u` in `core G \ {a}` misses both `p` and `q`,
assuming `core G` has no simple even `p`-to-`q` path. -/
private theorem walk_triangle_avoids_endpoints
    {p q a u w : α} (hp : p ∈ core G) (_hq : q ∈ core G) (ha : a ∈ core G)
    (hu : u ∈ core G) (hw : w ∈ core G)
    (hpa : G.Adj p a) (hau : G.Adj a u) (haw : G.Adj a w) (huw : G.Adj u w)
    (hpu : p ≠ u) (hpw : p ≠ w) (hqu : q ≠ u) (hqw : q ≠ w)
    (hQ : ∃ Q : G.Walk q a, Q.IsPath ∧ ∀ x ∈ Q.support, x ∈ core G ∧ x ≠ p)
    (hno : ¬ ∃ R : G.Walk p q, R.IsPath ∧ Even R.length ∧ ∀ x ∈ R.support, x ∈ core G) :
    ∀ x : α, (∃ R : G.Walk u x, ∀ z ∈ R.support, z ∈ core G ∧ z ≠ a) → x ≠ p ∧ x ≠ q := by
  have parity_kill {W₁ W₂ : G.Walk p q} (h₁ : W₁.IsPath) (h₂ : W₂.IsPath)
      (hc₁ : ∀ z ∈ W₁.support, z ∈ core G) (hc₂ : ∀ z ∈ W₂.support, z ∈ core G)
      (hlen : W₂.length = W₁.length + 1) : False := by
    by_cases he : Even W₁.length
    · exact hno ⟨W₁, h₁, he, hc₁⟩
    · refine hno ⟨W₂, h₂, ?_, hc₂⟩
      rw [hlen, Nat.even_iff]
      rw [Nat.even_iff] at he
      omega
  have kill_from_q : ∀ {u' w' : α}, u' ∈ core G → w' ∈ core G →
      G.Adj a u' → G.Adj a w' → G.Adj u' w' → p ≠ u' → p ≠ w' →
      ∀ (R : G.Walk q u'), R.IsPath →
        (∀ z ∈ R.support, z ∈ core G ∧ z ≠ a ∧ z ≠ p) → w' ∉ R.support → False := by
    intro u' w' hu' hw' hau' haw' huw' hpu' hpw' R hRp hR hw'R
    let W₁ : G.Walk p q := .cons hpa (.cons hau' R.reverse)
    let W₂ : G.Walk p q := .cons hpa (.cons haw' (.cons huw'.symm R.reverse))
    have h₁ : W₁.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨hRp.reverse, fun h => (hR a (by simpa [Walk.support_reverse] using h)).2.1 rfl⟩,
        fun h => ?_⟩
      simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h
      rcases h with rfl | h
      · exact hpa.ne rfl
      · exact (hR p h).2.2 rfl
    have h₂ : W₂.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨⟨hRp.reverse, fun h => hw'R (by simpa [Walk.support_reverse] using h)⟩, fun h => ?_⟩,
        fun h => ?_⟩
      · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h
        rcases h with rfl | h
        · exact haw'.ne rfl
        · exact (hR a h).2.1 rfl
      · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h
        rcases h with rfl | rfl | h
        · exact hpa.ne rfl
        · exact hpw' rfl
        · exact (hR p h).2.2 rfl
    exact parity_kill h₁ h₂
      (fun z hz => by
        simp only [W₁, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hz
        rcases hz with rfl | rfl | hz <;> [exact hp; exact ha; exact (hR z hz).1])
      (fun z hz => by
        simp only [W₂, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hz
        rcases hz with rfl | rfl | rfl | hz <;> [exact hp; exact ha; exact hw'; exact (hR z hz).1])
      (by simp [W₁, W₂])
  have kill_from_p : ∀ {u' w' : α}, u' ∈ core G → w' ∈ core G →
      G.Adj a u' → G.Adj a w' → G.Adj u' w' → p ≠ u' → p ≠ w' → q ≠ u' → q ≠ w' →
      ∀ (R : G.Walk p u'), R.IsPath →
        (∀ z ∈ R.support, z ∈ core G ∧ z ≠ a ∧ z ≠ q) → w' ∉ R.support → False := by
    intro u' w' hu' hw' hau' haw' huw' hpu' hpw' hqu' hqw' R hRp hR hw'R
    obtain ⟨Q, hQp, hQsup⟩ := hQ
    let P (z : α) : Prop := z ∈ R.support ∨ z = a ∨ z = w'
    obtain ⟨z, Q₁, hQ₁p, hPz, hQ₁sub, hQ₁first⟩ :=
      first_hit G (P := P) Q hQp (Or.inr (Or.inl rfl))
    have hQ₁core (x : α) (hx : x ∈ Q₁.support) : x ∈ core G ∧ x ≠ p := hQsup x (hQ₁sub x hx)
    rcases hPz with hzR | hza | hzw
    · -- `z ∈ R.support`, and `z ≠ p` since `p ∉ Q₁`.
      have hzp : z ≠ p := (hQ₁core z Q₁.end_mem_support).2
      let R₂ := R.dropUntil z hzR
      have hR₂p : R₂.IsPath := hRp.dropUntil hzR
      have hR₂sub : ∀ x ∈ R₂.support, x ∈ R.support := fun x hx =>
        R.support_dropUntil_subset_support hzR hx
      have hpR₂ : p ∉ R₂.support := start_notMem_support_dropUntil G R hRp hzR hzp.symm
      have hcat : (Q₁.append R₂).IsPath :=
        isPath_append_of_inter_eq_mid G Q₁ R₂ hQ₁p hR₂p
          (fun x hx₁ hx₂ => hQ₁first x hx₁ (Or.inl (hR₂sub x hx₂)))
      refine kill_from_q hu' hw' hau' haw' huw' hpu' hpw' (Q₁.append R₂) hcat ?_ ?_
      · intro x hx
        rw [Walk.mem_support_append_iff] at hx
        rcases hx with hx | hx
        · refine ⟨(hQ₁core x hx).1, ?_, (hQ₁core x hx).2⟩
          intro hxa
          have hxz := hQ₁first x hx (Or.inr (Or.inl hxa))
          exact (hR z hzR).2.1 (hxz.symm.trans hxa)
        · exact ⟨(hR x (hR₂sub x hx)).1, (hR x (hR₂sub x hx)).2.1, fun e => hpR₂ (e ▸ hx)⟩
      · intro hw'm
        rw [Walk.mem_support_append_iff] at hw'm
        rcases hw'm with hw'm | hw'm
        · have hzw := hQ₁first w' hw'm (Or.inr (Or.inr rfl))
          exact hw'R (hzw ▸ hzR)
        · exact hw'R (hR₂sub w' hw'm)
    · -- `z = a`: `Q₁` meets `R ∪ {a, w'}` only at `a`.
      subst z
      let W₁ : G.Walk p q := R.append (.cons hau'.symm Q₁.reverse)
      let W₂ : G.Walk p q := R.append (.cons huw' (.cons haw'.symm Q₁.reverse))
      have h₁ : W₁.IsPath := by
        apply isPath_append_of_inter_eq_mid G R (.cons hau'.symm Q₁.reverse) hRp
        · rw [Walk.cons_isPath_iff]
          refine ⟨hQ₁p.reverse, fun hu'q => ?_⟩
          have hu'q' : u' ∈ Q₁.support := by simpa [Walk.support_reverse] using hu'q
          exact hau'.ne.symm (hQ₁first u' hu'q' (Or.inl R.end_mem_support))
        · intro x hxR hxQ
          simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hxQ
          rcases hxQ with rfl | hxQ
          · rfl
          · have hxa := hQ₁first x hxQ (Or.inl hxR)
            exact ((hR x hxR).2.1 hxa).elim
      have h₂ : W₂.IsPath := by
        apply isPath_append_of_inter_eq_mid G R (.cons huw' (.cons haw'.symm Q₁.reverse)) hRp
        · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          refine ⟨⟨hQ₁p.reverse, fun hw'q => ?_⟩, fun hu'm => ?_⟩
          · have hw'q' : w' ∈ Q₁.support := by simpa [Walk.support_reverse] using hw'q
            exact haw'.ne.symm (hQ₁first w' hw'q' (Or.inr (Or.inr rfl)))
          · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hu'm
            rcases hu'm with h | hu'q
            · exact huw'.ne h
            · exact hau'.ne.symm (hQ₁first u' hu'q (Or.inl R.end_mem_support))
        · intro x hxR hxQ
          simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hxQ
          rcases hxQ with rfl | rfl | hxQ
          · rfl
          · exact (hw'R hxR).elim
          · exact ((hR x hxR).2.1 (hQ₁first x hxQ (Or.inl hxR))).elim
      exact parity_kill h₁ h₂
        (fun x hx => by
          rw [Walk.mem_support_append_iff] at hx
          rcases hx with hx | hx
          · exact (hR x hx).1
          · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx
            rcases hx with rfl | hx <;> [exact hu'; exact (hQ₁core x hx).1])
        (fun x hx => by
          rw [Walk.mem_support_append_iff] at hx
          rcases hx with hx | hx
          · exact (hR x hx).1
          · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx
            rcases hx with rfl | rfl | hx <;> [exact hu'; exact hw'; exact (hQ₁core x hx).1])
        (by simp [W₁, W₂]; omega)
    · -- `z = w'`: `Q₁` meets `R ∪ {a, w'}` only at `w'`.
      subst z
      let W₁ : G.Walk p q := R.append (.cons huw' Q₁.reverse)
      let W₂ : G.Walk p q := R.append (.cons hau'.symm (.cons haw' Q₁.reverse))
      have h₁ : W₁.IsPath := by
        apply isPath_append_of_inter_eq_mid G R (.cons huw' Q₁.reverse) hRp
        · rw [Walk.cons_isPath_iff]
          refine ⟨hQ₁p.reverse, fun hu'q => ?_⟩
          have hu'q' : u' ∈ Q₁.support := by simpa [Walk.support_reverse] using hu'q
          exact huw'.ne (hQ₁first u' hu'q' (Or.inl R.end_mem_support))
        · intro x hxR hxQ
          simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hxQ
          rcases hxQ with rfl | hxQ
          · rfl
          · exact (hw'R (hQ₁first x hxQ (Or.inl hxR) ▸ hxR)).elim
      have h₂ : W₂.IsPath := by
        apply isPath_append_of_inter_eq_mid G R (.cons hau'.symm (.cons haw' Q₁.reverse)) hRp
        · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          refine ⟨⟨hQ₁p.reverse, fun haq => ?_⟩, fun hu'm => ?_⟩
          · have haq' : a ∈ Q₁.support := by simpa [Walk.support_reverse] using haq
            exact haw'.ne (hQ₁first a haq' (Or.inr (Or.inl rfl)))
          · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hu'm
            rcases hu'm with h | hu'q
            · exact hau'.ne.symm h
            · exact huw'.ne (hQ₁first u' hu'q (Or.inl R.end_mem_support))
        · intro x hxR hxQ
          simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hxQ
          rcases hxQ with rfl | hxa | hxQ
          · rfl
          · exact ((hR x hxR).2.1 hxa).elim
          · exact (hw'R (hQ₁first x hxQ (Or.inl hxR) ▸ hxR)).elim
      exact parity_kill h₁ h₂
        (fun x hx => by
          rw [Walk.mem_support_append_iff] at hx
          rcases hx with hx | hx
          · exact (hR x hx).1
          · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx
            rcases hx with rfl | hx <;> [exact hu'; exact (hQ₁core x hx).1])
        (fun x hx => by
          rw [Walk.mem_support_append_iff] at hx
          rcases hx with hx | hx
          · exact (hR x hx).1
          · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx
            rcases hx with hxu | hxa | hx
            · exact hxu ▸ hu'
            · exact hxa ▸ ha
            · exact (hQ₁core x hx).1)
        (by simp [W₁, W₂]; omega)
  -- Now prove the main claim from `kill_from_q` and `kill_from_p`.
  intro x ⟨R₀, hR₀⟩
  let hpath := R₀.reverse.toPath
  have hsub : ∀ z ∈ hpath.1.support, z ∈ core G ∧ z ≠ a := fun z hz =>
    hR₀ z (by simpa [Walk.support_reverse] using Walk.support_toPath_subset_support R₀.reverse hz)
  constructor
  · intro hxp
    subst x
    let P (z : α) : Prop := z = u ∨ z = w ∨ z = q
    obtain ⟨z, R₁, hR₁p, hPz, hR₁sub, hR₁first⟩ :=
      first_hit G (P := P) hpath.1 hpath.2 (Or.inl rfl)
    rcases hPz with hzu | hzw | hzq
    · subst z
      exact kill_from_p hu hw hau haw huw hpu hpw hqu hqw R₁ hR₁p
        (fun t ht => ⟨(hsub t (hR₁sub t ht)).1, (hsub t (hR₁sub t ht)).2,
          fun e => hqu (e.symm.trans (hR₁first t ht (Or.inr (Or.inr e))))⟩)
        (fun hw' => huw.ne.symm (hR₁first w hw' (Or.inr (Or.inl rfl))))
    · subst z
      exact kill_from_p hw hu haw hau huw.symm hpw hpu hqw hqu R₁ hR₁p
        (fun t ht => ⟨(hsub t (hR₁sub t ht)).1, (hsub t (hR₁sub t ht)).2,
          fun e => hqw (e.symm.trans (hR₁first t ht (Or.inr (Or.inr e))))⟩)
        (fun hu' => huw.ne (hR₁first u hu' (Or.inl rfl)))
    · subst z
      have hqm : q ∈ hpath.1.support := hR₁sub q R₁.end_mem_support
      let R₂ := hpath.1.dropUntil q hqm
      have hR₂p : R₂.IsPath := hpath.2.dropUntil hqm
      have hR₂sub : ∀ t ∈ R₂.support, t ∈ hpath.1.support := fun t ht =>
        Walk.support_dropUntil_subset_support hpath.1 hqm ht
      have hpq : p ≠ q := fun e => by
        obtain ⟨Q, _, hQsup⟩ := hQ; exact (hQsup q Q.start_mem_support).2 e.symm
      have hpR₂ : p ∉ R₂.support := start_notMem_support_dropUntil G hpath.1 hpath.2 hqm hpq
      obtain ⟨z', R₃, hR₃p, hPz', hR₃sub, hR₃first⟩ :=
        first_hit G (P := fun t => t = u ∨ t = w) R₂ hR₂p (Or.inl rfl)
      rcases hPz' with hzu' | hzw'
      · subst z'
        exact kill_from_q hu hw hau haw huw hpu hpw R₃ hR₃p
          (fun t ht => ⟨(hsub t (hR₂sub t (hR₃sub t ht))).1, (hsub t (hR₂sub t (hR₃sub t ht))).2,
            fun e => hpR₂ (e ▸ hR₃sub t ht)⟩)
          (fun hw' => huw.ne.symm (hR₃first w hw' (Or.inr rfl)))
      · subst z'
        exact kill_from_q hw hu haw hau huw.symm hpw hpu R₃ hR₃p
          (fun t ht => ⟨(hsub t (hR₂sub t (hR₃sub t ht))).1, (hsub t (hR₂sub t (hR₃sub t ht))).2,
            fun e => hpR₂ (e ▸ hR₃sub t ht)⟩)
          (fun hu' => huw.ne (hR₃first u hu' (Or.inl rfl)))
  · intro hxq
    subst x
    let P (z : α) : Prop := z = u ∨ z = w ∨ z = p
    obtain ⟨z, R₁, hR₁p, hPz, hR₁sub, hR₁first⟩ :=
      first_hit G (P := P) hpath.1 hpath.2 (Or.inl rfl)
    rcases hPz with hzu | hzw | hzp
    · subst z
      exact kill_from_q hu hw hau haw huw hpu hpw R₁ hR₁p
        (fun t ht => ⟨(hsub t (hR₁sub t ht)).1, (hsub t (hR₁sub t ht)).2,
          fun e => hpu (e.symm.trans (hR₁first t ht (Or.inr (Or.inr e))))⟩)
        (fun hw' => huw.ne.symm (hR₁first w hw' (Or.inr (Or.inl rfl))))
    · subst z
      exact kill_from_q hw hu haw hau huw.symm hpw hpu R₁ hR₁p
        (fun t ht => ⟨(hsub t (hR₁sub t ht)).1, (hsub t (hR₁sub t ht)).2,
          fun e => hpw (e.symm.trans (hR₁first t ht (Or.inr (Or.inr e))))⟩)
        (fun hu' => huw.ne (hR₁first u hu' (Or.inl rfl)))
    · subst z
      have hpm : p ∈ hpath.1.support := hR₁sub p R₁.end_mem_support
      let R₂ := hpath.1.dropUntil p hpm
      have hR₂p : R₂.IsPath := hpath.2.dropUntil hpm
      have hR₂sub : ∀ t ∈ R₂.support, t ∈ hpath.1.support := fun t ht =>
        Walk.support_dropUntil_subset_support hpath.1 hpm ht
      have hqp : q ≠ p := fun e => by
        obtain ⟨Q, _, hQsup⟩ := hQ; exact (hQsup q Q.start_mem_support).2 e
      have hqR₂ : q ∉ R₂.support := start_notMem_support_dropUntil G hpath.1 hpath.2 hpm hqp
      obtain ⟨z', R₃, hR₃p, hPz', hR₃sub, hR₃first⟩ :=
        first_hit G (P := fun t => t = u ∨ t = w) R₂ hR₂p (Or.inl rfl)
      rcases hPz' with hzu' | hzw'
      · subst z'
        exact kill_from_p hu hw hau haw huw hpu hpw hqu hqw R₃ hR₃p
          (fun t ht => ⟨(hsub t (hR₂sub t (hR₃sub t ht))).1, (hsub t (hR₂sub t (hR₃sub t ht))).2,
            fun e => hqR₂ (e ▸ hR₃sub t ht)⟩)
          (fun hw' => huw.ne.symm (hR₃first w hw' (Or.inr rfl)))
      · subst z'
        exact kill_from_p hw hu haw hau huw.symm hpw hpu hqw hqu R₃ hR₃p
          (fun t ht => ⟨(hsub t (hR₂sub t (hR₃sub t ht))).1, (hsub t (hR₂sub t (hR₃sub t ht))).2,
            fun e => hqR₂ (e ▸ hR₃sub t ht)⟩)
          (fun hu' => huw.ne (hR₃first u hu' (Or.inl rfl)))

private theorem ear_partition_of_cut {y p q : α} (hp : p ∈ core G) (hq : q ∈ core G)
    {P : Finset α} {c : α → Bool}
    (hc : MinimalCut G (insert y (core G)) P c) (hyP : y ∈ P)
    (hcy : c y = false) (hcp : c p = true) (hcq : c q = true)
    (hh : ∀ v ∈ P, ∃ a b : α, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      a ∉ side (insert y (core G)) c (c v) ∧ b ∉ side (insert y (core G)) c (c v)) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ Disjoint A B ∧
      A ∪ B = insert y (core G) ∧ y ∈ A ∧ p ∈ B ∧ q ∈ B := by
  let W := insert y (core G)
  refine ⟨side W c false, side W c true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hw, he⟩ := mem_filter.mp hv
    by_cases hvp : v ∈ P
    · simpa [W, he] using hh v hvp
    · have hu : v ∈ core G := (mem_insert.mp hw).resolve_left (fun e => hvp (e ▸ hyP))
      simpa [W, he] using feasible_of_local_bound G ((mem_core G).mp hu) (hc.local_bound G hw hvp)
  · intro v hv
    obtain ⟨hw, he⟩ := mem_filter.mp hv
    by_cases hvp : v ∈ P
    · simpa [W, he] using hh v hvp
    · have hu : v ∈ core G := (mem_insert.mp hw).resolve_left (fun e => hvp (e ▸ hyP))
      simpa [W, he] using feasible_of_local_bound G ((mem_core G).mp hu) (hc.local_bound G hw hvp)
  · rw [Finset.disjoint_left]
    intro v h1 h2
    exact Bool.noConfusion ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  · ext v
    simp only [W, side, mem_union, mem_filter]
    cases c v <;> simp
  · exact mem_filter.mpr ⟨mem_insert_self .., hcy⟩
  · exact mem_filter.mpr ⟨mem_insert_of_mem hp, hcp⟩
  · exact mem_filter.mpr ⟨mem_insert_of_mem hq, hcq⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem walk_adj_getElem : ∀ {u v : α} (W : G.Walk u v) (k : ℕ) (hk : k + 1 < W.support.length),
    G.Adj (W.support[k]'(by omega)) (W.support[k + 1]'hk)
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h W', 0, _ => by
      cases W' with
      | nil => exact h
      | cons _ _ => exact h
  | _, _, .cons _ W', k + 1, hk =>
      walk_adj_getElem W' k (by simpa [Walk.support_cons] using hk)

private theorem ear_partition_of_evenPath {y p q : α} (hy : y ∉ core G)
    (hp : p ∈ core G) (hq : q ∈ core G)
    (hyp : G.Adj y p) (hyq : G.Adj y q) (hpq : G.Adj p q)
    (R : G.Walk p q) (hRp : R.IsPath) (hReven : Even R.length)
    (hRcore : ∀ x ∈ R.support, x ∈ core G) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ Disjoint A B ∧
      A ∪ B = insert y (core G) ∧ y ∈ A ∧ p ∈ B ∧ q ∈ B := by
  classical
  let P : Finset α := insert y R.support.toFinset
  let pin (v : α) : Bool :=
    if v = y then false else decide (Even (R.support.idxOf v))
  obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) P pin
  have hlen : R.support.length = R.length + 1 := Walk.length_support R
  have hRpos : 0 < R.length := by
    cases R with
    | nil => exact (hpq.ne rfl).elim
    | cons _ _ => simp
  have hidx_p : R.support.idxOf p = 0 := by
    cases R with
    | nil => exact (hpq.ne rfl).elim
    | cons _ _ => simp [Walk.support_cons]
  have hget_eq : ∀ {a b : ℕ} (ha : a < R.support.length) (hb : b < R.support.length),
      a = b → R.support[a]'ha = R.support[b]'hb := by rintro a _ ha _ rfl; rfl
  have hlast : R.support[R.length]'(by omega) = q := by
    have := Walk.getLast_support R
    rw [List.getLast_eq_getElem] at this
    exact (hget_eq (by omega) (by omega) (by omega)).trans this
  have hidx_q : R.support.idxOf q = R.length := by
    have h := List.Nodup.idxOf_getElem hRp.support_nodup R.length (by omega)
    rwa [hlast] at h
  have hyR : y ∉ R.support := fun h => hy (hRcore y h)
  have hcy : c y = false := by simpa [pin] using hce y (mem_insert_self ..)
  have hcp : c p = true := by
    have := hce p (mem_insert_of_mem (List.mem_toFinset.mpr R.start_mem_support))
    simpa [pin, hyp.ne.symm, hidx_p] using this
  have hcq : c q = true := by
    have := hce q (mem_insert_of_mem (List.mem_toFinset.mpr R.end_mem_support))
    simpa [pin, hyq.ne.symm, hidx_q, hReven] using this
  apply ear_partition_of_cut G hp hq hc (mem_insert_self ..) hcy hcp hcq
  intro v hv
  have hnot (a b : α) (hn : c a ≠ c b) : a ∉ side (insert y (core G)) c (c b) :=
    fun hm => hn (mem_filter.mp hm).2
  rcases mem_insert.mp hv with hvy | hvR
  · subst v
    exact ⟨p, q, hyp, hyq, hpq.ne, hnot p y (by simp [hcy, hcp]), hnot q y (by simp [hcy, hcq])⟩
  · have hv' : v ∈ R.support := List.mem_toFinset.mp hvR
    have hidx_lt : R.support.idxOf v < R.support.length := List.idxOf_lt_length_of_mem hv'
    have hget : ∀ (k : ℕ) (hk : k < R.support.length), c (R.support[k]'hk) = decide (Even k) := by
      intro k hk
      have hm : R.support[k]'hk ∈ R.support := List.getElem_mem hk
      have hne_y : R.support[k]'hk ≠ y := fun e => hyR (e ▸ hm)
      rw [hce _ (mem_insert_of_mem (List.mem_toFinset.mpr hm))]
      simp only [pin, hne_y, ite_false]
      rw [List.Nodup.idxOf_getElem hRp.support_nodup k hk]
    let i := R.support.idxOf v
    have hvi : R.support[i]'hidx_lt = v := List.getElem_idxOf hidx_lt
    have hcv : c v = decide (Even i) := by rw [← hvi]; exact hget i hidx_lt
    by_cases hi0 : i = 0
    · have hvp : v = p := by
        rw [← hvi]
        have h0 : R.support[0]'(by omega) = p := by
          cases R with | nil => exact (hpq.ne rfl).elim | cons _ _ => rfl
        exact (hget_eq hidx_lt (by omega) hi0).trans h0
      let u := R.support[1]'(by omega)
      have hpu : G.Adj p u := by
        have := walk_adj_getElem G R 0 (by omega)
        have h0 : R.support[0]'(by omega) = p := by
          cases R with | nil => exact (hpq.ne rfl).elim | cons _ _ => rfl
        rwa [h0] at this
      have hcu : c u = false := (hget 1 (by omega)).trans (by decide)
      have huy : u ≠ y := fun e => hyR (e ▸ List.getElem_mem (by omega))
      rw [hvp]
      exact ⟨y, u, hyp.symm, hpu, huy.symm,
        hnot y p (by simp [hcy, hcp]), hnot u p (by simp [hcu, hcp])⟩
    · by_cases hiL : i = R.length
      · have hvq : v = q := by rw [← hvi]; exact (hget_eq hidx_lt (by omega) hiL).trans hlast
        let u := R.support[R.length - 1]'(by omega)
        have hqu : G.Adj q u := by
          have := (walk_adj_getElem G R (R.length - 1) (by omega)).symm
          have h1 : R.length - 1 + 1 = R.length := by omega
          have hq' : R.support[R.length - 1 + 1]'(by omega) = q :=
            (hget_eq (by omega) (by omega) h1).trans hlast
          rwa [hq'] at this
        have hcu : c u = false := by
          have hodd : ¬ Even (R.length - 1) := by rw [Nat.even_iff] at hReven ⊢; omega
          simpa [u, hodd] using hget (R.length - 1) (by omega)
        have huy : u ≠ y := fun e => hyR (e ▸ List.getElem_mem (by omega))
        rw [hvq]
        exact ⟨y, u, hyq.symm, hqu, huy.symm,
          hnot y q (by simp [hcy, hcq]), hnot u q (by simp [hcu, hcq])⟩
      · let u₁ := R.support[i - 1]'(by omega)
        let u₂ := R.support[i + 1]'(by omega)
        have h1 : G.Adj v u₁ := by
          have := (walk_adj_getElem G R (i - 1) (by omega)).symm
          have hi' : i - 1 + 1 = i := by omega
          have hv1 : R.support[i - 1 + 1]'(by omega) = v := by simpa [hi'] using hvi
          rwa [hv1] at this
        have h2 : G.Adj v u₂ := by
          have := walk_adj_getElem G R i (by omega)
          rwa [hvi] at this
        have hne : u₁ ≠ u₂ := fun e => by
          have := (List.Nodup.getElem_inj_iff hRp.support_nodup).mp e
          omega
        have hc1 : c u₁ ≠ c v := by
          rw [hcv, show c u₁ = decide (Even (i - 1)) from hget (i - 1) (by omega)]
          simp only [ne_eq, decide_eq_decide, Nat.even_iff]; omega
        have hc2 : c u₂ ≠ c v := by
          rw [hcv, show c u₂ = decide (Even (i + 1)) from hget (i + 1) (by omega)]
          simp only [ne_eq, decide_eq_decide, Nat.even_iff]; omega
        exact ⟨u₁, u₂, h1, h2, hne, hnot u₁ v hc1, hnot u₂ v hc2⟩

private theorem branch_of_disjoint {y p q r u : α} {P : Finset α} {c : α → Bool}
    (hy : y ∉ core G) (hyN : G.neighborFinset y = {p, q})
    (hc : MinimalCut G (insert y (core G)) P c) (hpP : p ∈ P) (hqP : q ∈ P)
    (hr : r ∈ core G) (hu : u ∈ core G) (hru : G.Adj r u)
    (hdisj : ∀ x : α, (∃ R : G.Walk u x, ∀ z ∈ R.support, z ∈ core G ∧ z ≠ r) → x ∉ P) :
    ∃ v, G.Adj r v ∧ v ∉ P ∧ v ≠ y ∧ v ∉ side (insert y (core G)) c (c r) := by
  classical
  let reaches (x : α) : Prop := ∃ R : G.Walk u x, ∀ z ∈ R.support, z ∈ core G ∧ z ≠ r
  let B := univ.filter reaches
  have huB : u ∈ B := mem_filter.mpr ⟨mem_univ _, ⟨.nil, by simp [hu, hru.ne.symm]⟩⟩
  have hBcore : B ⊆ core G := fun x hx => by
    obtain ⟨R, hR⟩ := (mem_filter.mp hx).2; exact (hR x R.end_mem_support).1
  have hrB : r ∉ B := fun hr' => by
    obtain ⟨R, hR⟩ := (mem_filter.mp hr').2; exact (hR r R.end_mem_support).2 rfl
  have hBP : Disjoint B P := by
    rw [Finset.disjoint_left]
    intro x hx; exact hdisj x (mem_filter.mp hx).2
  have hyB : y ∉ B := fun h => hy (hBcore h)
  have hattach (v : α) (hv : v ∈ B) (w : α) (hw : w ∈ insert y (core G) \ B)
      (hvw : G.Adj v w) : w = r := by
    by_contra hne
    obtain ⟨hw, hwB⟩ := mem_sdiff.mp hw
    rcases mem_insert.mp hw with hwy | hw
    · subst w
      have hmem : v ∈ ({p, q} : Finset α) := hyN ▸ (G.mem_neighborFinset y v).mpr hvw.symm
      simp only [mem_insert, mem_singleton] at hmem
      exact hdisj v (mem_filter.mp hv).2 (hmem.elim (fun e => e ▸ hpP) (fun e => e ▸ hqP))
    · obtain ⟨R, hR⟩ := (mem_filter.mp hv).2
      apply hwB
      refine mem_filter.mpr ⟨mem_univ _, R.concat hvw, fun z hz => ?_⟩
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hz.elim (hR z) (fun e => e ▸ ⟨hw, hne⟩)
  obtain ⟨v, hvB, hrv, hn⟩ := hc.branch_support G
    (fun x hx => mem_insert_of_mem (hBcore hx)) (mem_sdiff.mpr ⟨mem_insert_of_mem hr, hrB⟩)
    huB hru hBP hattach
  exact ⟨v, hrv, Finset.disjoint_left.mp hBP hvB, fun e => hyB (e ▸ hvB),
    fun hm => hn (mem_filter.mp hm).2⟩

private theorem endpoint_tri_support {y r o : α} {P : Finset α} {c : α → Bool}
    (hy : y ∉ core G) (hr : r ∈ core G) (ho : o ∈ core G)
    (hyr : G.Adj y r) (hyo : G.Adj y o) (hro : G.Adj r o)
    (hno_ro : ¬ ∃ R : G.Walk r o, R.IsPath ∧ Even R.length ∧ ∀ x ∈ R.support, x ∈ core G)
    (hc : MinimalCut G (insert y (core G)) P c) (hrP : r ∈ P) (hoP : o ∈ P)
    (htr : 2 ≤ G.numTrianglesAtVertex r)
    (hPshape : ∀ x ∈ P, x = r ∨ x = o ∨ x = y ∨ (x ∈ core G ∧ G.Adj x o)) :
    ∃ v, G.Adj r v ∧ v ≠ y ∧ v ∉ side (insert y (core G)) c (c r) := by
  classical
  have hl : G.degree y ≤ 2 := by have := mt (mem_core G).mpr hy; omega
  have hyN : G.neighborFinset y = {r, o} := neighbors_of_degree_le_two G hl hyr hyo hro.ne
  have htri_y : {r, y, o} ∈ trianglesThrough G r := triangle_mem G hyr.symm hro hyo
  obtain ⟨s, hs, hsne⟩ := exists_mem_ne (show 1 < (trianglesThrough G r).card from htr) {r, y, o}
  have hys : y ∉ s := fun h => hsne (low_triangle_unique G hl
    ((mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp hs).1, h⟩)
    ((mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp htri_y).1, by simp⟩))
  obtain ⟨u, w, hru, hrw, huw, rfl⟩ := triangle_shape G hs
  have huy : u ≠ y := fun e => hys (by simp [e])
  have hwy : w ≠ y := fun e => hys (by simp [e])
  by_cases hu : u ∈ core G
  · by_cases hw : w ∈ core G
    · have hno_o : ¬ ∃ R : G.Walk u o, ∀ z ∈ R.support, z ∈ core G ∧ z ≠ r := by
        rintro ⟨R₀, hR₀⟩
        let hpath := R₀.reverse.toPath
        have hsub : ∀ z ∈ hpath.1.support, z ∈ core G ∧ z ≠ r := fun z hz =>
          hR₀ z (by simpa [Walk.support_reverse] using Walk.support_toPath_subset_support R₀.reverse hz)
        obtain ⟨z, R₁, hR₁p, hPz, hR₁sub, hR₁first⟩ :=
          first_hit G (P := fun t => t = u ∨ t = w) hpath.1 hpath.2 (Or.inl rfl)
        have make_even : ∀ {u' w' : α}, u' ∈ core G → w' ∈ core G →
            G.Adj r u' → G.Adj r w' → G.Adj u' w' →
            ∀ (R : G.Walk o u'), R.IsPath →
              (∀ t ∈ R.support, t ∈ core G ∧ t ≠ r) → w' ∉ R.support → False := by
          intro u' w' hu' hw' hru' hrw' huw' R hRp hRc hw'R
          let W₁ : G.Walk r o := .cons hru' R.reverse
          let W₂ : G.Walk r o := .cons hrw' (.cons huw'.symm R.reverse)
          have h₁ : W₁.IsPath := (Walk.cons_isPath_iff hru' R.reverse).mpr
            ⟨hRp.reverse, fun h => (hRc r (by simpa [Walk.support_reverse] using h)).2 rfl⟩
          have h₂ : W₂.IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            refine ⟨⟨hRp.reverse, fun h => hw'R (by simpa [Walk.support_reverse] using h)⟩,
              fun h => ?_⟩
            simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h
            rcases h with h | h
            · exact hrw'.ne h
            · exact (hRc r h).2 rfl
          by_cases he1 : Even W₁.length
          · exact hno_ro ⟨W₁, h₁, he1, fun t ht => by
              simp only [W₁, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at ht
              exact ht.elim (fun e => e ▸ hr) (fun ht => (hRc t ht).1)⟩
          · refine hno_ro ⟨W₂, h₂, ?_, fun t ht => by
              simp only [W₂, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at ht
              rcases ht with htr' | htw' | ht
              · exact htr' ▸ hr
              · exact htw' ▸ hw'
              · exact (hRc t ht).1⟩
            have hl2 : W₂.length = W₁.length + 1 := by simp [W₁, W₂]
            rw [hl2, Nat.even_iff]; rw [Nat.even_iff] at he1; omega
        rcases hPz with hzu | hzw
        · subst z
          exact make_even hu hw hru hrw huw R₁ hR₁p (fun t ht => hsub t (hR₁sub t ht))
            (fun hw' => huw.ne.symm (hR₁first w hw' (Or.inr rfl)))
        · subst z
          exact make_even hw hu hrw hru huw.symm R₁ hR₁p (fun t ht => hsub t (hR₁sub t ht))
            (fun hu' => huw.ne (hR₁first u hu' (Or.inl rfl)))
      obtain ⟨v, hrv, _, hvy, hvS⟩ := branch_of_disjoint G hy hyN hc hrP hoP hr hu hru (by
        intro x ⟨R, hR⟩ hxP
        rcases hPshape x hxP with hxr | hxo | hxy | ⟨_, hxo⟩
        · exact (hR x R.end_mem_support).2 hxr
        · exact hno_o ⟨hxo ▸ R, fun t ht => by cases hxo; exact hR t ht⟩
        · exact hy (hxy ▸ (hR x R.end_mem_support).1)
        · exact hno_o ⟨R.concat hxo, fun t ht => by
            simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
            exact ht.elim (hR t) (fun e => e ▸ ⟨ho, hro.ne.symm⟩)⟩)
      exact ⟨v, hrv, hvy, hvS⟩
    · exact ⟨w, hrw, hwy, by simp [side, hw, hwy]⟩
  · exact ⟨u, hru, huy, by simp [side, hu, huy]⟩

private theorem ear_partition_one_low {y r o : α} (hy : y ∉ core G)
    (hr : r ∈ core G) (ho : o ∈ core G)
    (hyr : G.Adj y r) (hyo : G.Adj y o) (hro : G.Adj r o)
    (hno_ro : ¬ ∃ R : G.Walk r o, R.IsPath ∧ Even R.length ∧ ∀ x ∈ R.support, x ∈ core G)
    (hlow1 : ∀ u ∈ core G, ∀ v ∈ core G,
      G.numTrianglesAtVertex u < 2 → G.numTrianglesAtVertex v < 2 → u = v)
    (htr : G.numTrianglesAtVertex r < 2) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ Disjoint A B ∧
      A ∪ B = insert y (core G) ∧ y ∈ A ∧ r ∈ B ∧ o ∈ B := by
  classical
  have hl : G.degree y ≤ 2 := by have := mt (mem_core G).mpr hy; omega
  have hyN : G.neighborFinset y = {r, o} := neighbors_of_degree_le_two G hl hyr hyo hro.ne
  have hno_or : ¬ ∃ R : G.Walk o r, R.IsPath ∧ Even R.length ∧ ∀ x ∈ R.support, x ∈ core G := by
    rintro ⟨R, hRp, hRe, hRc⟩
    exact hno_ro ⟨R.reverse, hRp.reverse, by simpa using hRe,
      fun z hz => hRc z (by simpa [Walk.support_reverse] using hz)⟩
  have hto : 2 ≤ G.numTrianglesAtVertex o := by
    by_contra! hlt
    exact hro.ne (hlow1 r hr o ho htr hlt)
  have hdeg_r : 3 ≤ (G.neighborFinset r).card := by
    rw [card_neighborFinset_eq_degree]; exact (mem_core G).mp hr
  have hrem : (G.neighborFinset r \ {y, o}).Nonempty := by
    apply card_pos.mp
    have hle := card_sdiff_add_card_inter (G.neighborFinset r) {y, o}
    have h2 : (G.neighborFinset r ∩ {y, o}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    omega
  obtain ⟨a, ha_mem⟩ := hrem
  have hra : G.Adj r a := (G.mem_neighborFinset r a).mp (mem_sdiff.mp ha_mem).1
  have hay : a ≠ y := fun e => (mem_sdiff.mp ha_mem).2 (by simp [e])
  have hao : a ≠ o := fun e => (mem_sdiff.mp ha_mem).2 (by simp [e])
  have hnot_side : ∀ {c : α → Bool} (u v : α), c u ≠ c v → u ∉ side (insert y (core G)) c (c v) :=
    fun _ _ hn hm => hn (mem_filter.mp hm).2
  by_cases ha_core : a ∈ core G
  · by_cases hreach : ∃ Q : G.Walk o a, ∀ x ∈ Q.support, x ∈ core G ∧ x ≠ r
    · obtain ⟨Q₀, hQ₀⟩ := hreach
      have hQ : ∃ Q : G.Walk o a, Q.IsPath ∧ ∀ x ∈ Q.support, x ∈ core G ∧ x ≠ r :=
        ⟨Q₀.toPath.1, Q₀.toPath.2, fun x hx => hQ₀ x (Walk.support_toPath_subset_support Q₀ hx)⟩
      have hna_o : ¬ G.Adj a o := by
        intro hao_adj
        let W2 : G.Walk r o := .cons hra (.cons hao_adj .nil)
        have hW2p : W2.IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          exact ⟨⟨.nil, fun h => by simp at h; exact hao h⟩, fun h => by
            simp at h; rcases h with h | h; exact hra.ne h; exact hro.ne h⟩
        exact hno_ro ⟨W2, hW2p, ⟨1, rfl⟩, fun z hz => by
          simp only [W2, Walk.support_cons, Walk.support_nil, List.mem_cons] at hz
          rcases hz with h1 | h2 | h3 | h4
          · exact h1 ▸ hr
          · exact h2 ▸ ha_core
          · exact h3 ▸ ho
          · cases h4⟩
      have hta : 2 ≤ (trianglesThrough G a).card := by
        change 2 ≤ G.numTrianglesAtVertex a
        by_contra! hlt
        exact hra.ne.symm (hlow1 a ha_core r hr hlt htr)
      obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (trianglesThrough G a).card by omega)
      obtain ⟨u, w, hau, haw, huw, rfl⟩ := triangle_shape G hs
      have huy : u ≠ y := fun e => by
        have : a ∈ ({r, o} : Finset α) := hyN ▸ (G.mem_neighborFinset y a).mpr (e ▸ hau.symm)
        simp only [mem_insert, mem_singleton] at this
        exact this.elim hra.ne.symm hao
      have hwy : w ≠ y := fun e => by
        have : a ∈ ({r, o} : Finset α) := hyN ▸ (G.mem_neighborFinset y a).mpr (e ▸ haw.symm)
        simp only [mem_insert, mem_singleton] at this
        exact this.elim hra.ne.symm hao
      have hno_r_in_tri : r ∉ ({a, u, w} : Finset α) := fun hr_mem => by
        have hs_r : {a, u, w} ∈ trianglesThrough G r :=
          (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp hs).1, hr_mem⟩
        have hy_r : {r, y, o} ∈ trianglesThrough G r := triangle_mem G hyr.symm hro hyo
        have hne_t : ({a, u, w} : Finset α) ≠ {r, y, o} := fun heq => by
          have hya' : y ∈ ({a, u, w} : Finset α) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hya'
          rcases hya' with h | h | h
          · exact hay h.symm
          · exact huy h.symm
          · exact hwy h.symm
        have h2 : 2 ≤ G.numTrianglesAtVertex r := by
          change 2 ≤ (trianglesThrough G r).card
          have := one_lt_card.mpr ⟨_, hs_r, _, hy_r, hne_t⟩; omega
        omega
      have hru_ne : r ≠ u := fun e => hno_r_in_tri (by simp [e])
      have hrw_ne : r ≠ w := fun e => hno_r_in_tri (by simp [e])
      have hou_ne : o ≠ u := fun e => hna_o (e ▸ hau)
      have how_ne : o ≠ w := fun e => hna_o (e ▸ haw)
      let P : Finset α := {r, o, y, a}
      let pin (v : α) : Bool := decide (v = r ∨ v = o)
      obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) P pin
      have hcy : c y = false := by simpa [pin, hyr.ne, hyo.ne] using hce y (by simp [P])
      have hcr : c r = true := by simpa [pin] using hce r (by simp [P])
      have hco : c o = true := by simpa [pin] using hce o (by simp [P])
      have hca : c a = false := by simpa [pin, hra.ne.symm, hao] using hce a (by simp [P])
      apply ear_partition_of_cut G hr ho hc (by simp [P]) hcy hcr hco
      intro v hv
      simp only [P, mem_insert, mem_singleton] at hv
      rcases hv with hvr | hvo | hvy | hva
      · subst v
        exact ⟨y, a, hyr.symm, hra, hay.symm,
          hnot_side y r (by simp [hcy, hcr]), hnot_side a r (by simp [hca, hcr])⟩
      · subst v
        obtain ⟨b, hob, hby, hbS⟩ := endpoint_tri_support G hy ho hr hyo hyr hro.symm hno_or
          hc (by simp [P]) (by simp [P]) hto (fun x hx => by
            simp only [P, mem_insert, mem_singleton] at hx
            rcases hx with h1 | h2 | h3 | h4
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨h4 ▸ ha_core, h4 ▸ hra.symm⟩)))
        exact ⟨y, b, hyo.symm, hob, hby.symm, hnot_side y o (by simp [hcy, hco]), hbS⟩
      · subst v
        exact ⟨r, o, hyr, hyo, hro.ne,
          hnot_side r y (by simp [hcy, hcr]), hnot_side o y (by simp [hcy, hco])⟩
      · subst v
        have ha_second : ∃ b, G.Adj a b ∧ b ≠ r ∧ b ∉ side (insert y (core G)) c (c a) := by
          by_cases hu_c : u ∈ core G
          · by_cases hw_c : w ∈ core G
            · have hav := walk_triangle_avoids_endpoints G hr ho ha_core hu_c hw_c
                hra hau haw huw hru_ne hrw_ne hou_ne how_ne hQ hno_ro
              obtain ⟨b, hab, hbP, _, hbS⟩ := branch_of_disjoint G hy hyN hc (by simp [P])
                (by simp [P]) ha_core hu_c hau (fun x hRx hxP => by
                  have ⟨hxr, hxo⟩ := hav x hRx
                  simp only [P, mem_insert, mem_singleton] at hxP
                  rcases hxP with h1 | h2 | h3 | h4
                  · exact hxr h1
                  · exact hxo h2
                  · obtain ⟨R, hR⟩ := hRx; exact hy (h3 ▸ (hR x R.end_mem_support).1)
                  · obtain ⟨R, hR⟩ := hRx; exact (hR x R.end_mem_support).2 h4)
              exact ⟨b, hab, fun e => hbP (e ▸ by simp [P]), hbS⟩
            · exact ⟨w, haw, hrw_ne.symm, by simp [side, hw_c, hwy]⟩
          · exact ⟨u, hau, hru_ne.symm, by simp [side, hu_c, huy]⟩
        obtain ⟨b, hab, hbr, hbS⟩ := ha_second
        exact ⟨r, b, hra.symm, hab, hbr.symm, hnot_side r a (by simp [hca, hcr]), hbS⟩
    · -- `o` is NOT reachable from `a` in `core G \ {r}`: pin `P = {r, o, y}`.
      let P : Finset α := {r, o, y}
      let pin (v : α) : Bool := decide (v = r ∨ v = o)
      obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) P pin
      have hcy : c y = false := by simpa [pin, hyr.ne, hyo.ne] using hce y (by simp [P])
      have hcr : c r = true := by simpa [pin] using hce r (by simp [P])
      have hco : c o = true := by simpa [pin] using hce o (by simp [P])
      apply ear_partition_of_cut G hr ho hc (by simp [P]) hcy hcr hco
      intro v hv
      simp only [P, mem_insert, mem_singleton] at hv
      rcases hv with hvr | hvo | hvy
      · subst v
        obtain ⟨b, hrb, _, hby, hbS⟩ := branch_of_disjoint G hy hyN hc (by simp [P]) (by simp [P])
          hr ha_core hra (fun x ⟨R, hR⟩ hxP => by
            simp only [P, mem_insert, mem_singleton] at hxP
            rcases hxP with h1 | h2 | h3
            · exact (hR x R.end_mem_support).2 h1
            · exact hreach ⟨(h2 ▸ R).reverse, fun z hz => by
                cases h2; exact hR z (by simpa [Walk.support_reverse] using hz)⟩
            · exact hy (h3 ▸ (hR x R.end_mem_support).1))
        exact ⟨y, b, hyr.symm, hrb, hby.symm, hnot_side y r (by simp [hcy, hcr]), hbS⟩
      · subst v
        obtain ⟨b, hob, hby, hbS⟩ := endpoint_tri_support G hy ho hr hyo hyr hro.symm hno_or
          hc (by simp [P]) (by simp [P]) hto (fun x hx => by
            simp only [P, mem_insert, mem_singleton] at hx; tauto)
        exact ⟨y, b, hyo.symm, hob, hby.symm, hnot_side y o (by simp [hcy, hco]), hbS⟩
      · subst v
        exact ⟨r, o, hyr, hyo, hro.ne,
          hnot_side r y (by simp [hcy, hcr]), hnot_side o y (by simp [hcy, hco])⟩
  · -- `a ∉ core G`: `a` is outside `insert y (core G)`! Pin `P = {r, o, y}`.
    let P : Finset α := {r, o, y}
    let pin (v : α) : Bool := decide (v = r ∨ v = o)
    obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) P pin
    have hcy : c y = false := by simpa [pin, hyr.ne, hyo.ne] using hce y (by simp [P])
    have hcr : c r = true := by simpa [pin] using hce r (by simp [P])
    have hco : c o = true := by simpa [pin] using hce o (by simp [P])
    apply ear_partition_of_cut G hr ho hc (by simp [P]) hcy hcr hco
    intro v hv
    simp only [P, mem_insert, mem_singleton] at hv
    rcases hv with hvr | hvo | hvy
    · subst v
      exact ⟨y, a, hyr.symm, hra, hay.symm,
        hnot_side y r (by simp [hcy, hcr]), by simp [side, ha_core, hay]⟩
    · subst v
      obtain ⟨b, hob, hby, hbS⟩ := endpoint_tri_support G hy ho hr hyo hyr hro.symm hno_or
        hc (by simp [P]) (by simp [P]) hto (fun x hx => by
          simp only [P, mem_insert, mem_singleton] at hx; tauto)
      exact ⟨y, b, hyo.symm, hob, hby.symm, hnot_side y o (by simp [hcy, hco]), hbS⟩
    · subst v
      exact ⟨r, o, hyr, hyo, hro.ne,
        hnot_side r y (by simp [hcy, hcr]), hnot_side o y (by simp [hcy, hco])⟩

/-- Two-side partition of `insert y (core G)` for an ear `y` on `{p, q} ⊆ core G`
whenever at most one vertex of `core G` has `< 2` triangles (generalizing `Ear.extend_core_cut`).
Returns `A, B` with `A ∪ B = insert y (core G)`, `Disjoint A B`, both `Feasible G`,
and `p, q` in `B` while `y ∈ A`. -/
theorem ear_partition_sides {y p q : α} (hy : y ∉ core G) (hp : p ∈ core G) (hq : q ∈ core G)
    (hyp : G.Adj y p) (hyq : G.Adj y q) (hpq : G.Adj p q)
    (hlow1 : ∀ u ∈ core G, ∀ v ∈ core G,
      G.numTrianglesAtVertex u < 2 → G.numTrianglesAtVertex v < 2 → u = v) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ Disjoint A B ∧
      A ∪ B = insert y (core G) ∧ y ∈ A ∧ p ∈ B ∧ q ∈ B := by
  classical
  by_cases he : ∃ R : G.Walk p q, R.IsPath ∧ Even R.length ∧ ∀ x ∈ R.support, x ∈ core G
  · obtain ⟨R, hRp, hReven, hRcore⟩ := he
    exact ear_partition_of_evenPath G hy hp hq hyp hyq hpq R hRp hReven hRcore
  · by_cases htp : G.numTrianglesAtVertex p < 2
    · exact ear_partition_one_low G hy hp hq hyp hyq hpq he hlow1 htp
    · by_cases htq : G.numTrianglesAtVertex q < 2
      · have hno_qp : ¬ ∃ R : G.Walk q p, R.IsPath ∧ Even R.length ∧ ∀ x ∈ R.support, x ∈ core G := by
          rintro ⟨R, hRp, hRe, hRc⟩
          exact he ⟨R.reverse, hRp.reverse, by simpa using hRe,
            fun z hz => hRc z (by simpa [Walk.support_reverse] using hz)⟩
        obtain ⟨A, B, hA, hB, hd, hu, hyA, hqB, hpB⟩ :=
          ear_partition_one_low G hy hq hp hyq hyp hpq.symm hno_qp hlow1 htq
        exact ⟨A, B, hA, hB, hd, hu, hyA, hpB, hqB⟩
      · let P : Finset α := {p, q, y}
        let pin (v : α) : Bool := decide (v = p ∨ v = q)
        obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) P pin
        have hcy : c y = false := by simpa [pin, hyp.ne, hyq.ne] using hce y (by simp [P])
        have hcp : c p = true := by simpa [pin] using hce p (by simp [P])
        have hcq : c q = true := by simpa [pin] using hce q (by simp [P])
        have hnot_side : ∀ (u v : α), c u ≠ c v → u ∉ side (insert y (core G)) c (c v) :=
          fun _ _ hn hm => hn (mem_filter.mp hm).2
        have hno_qp : ¬ ∃ R : G.Walk q p, R.IsPath ∧ Even R.length ∧ ∀ x ∈ R.support, x ∈ core G := by
          rintro ⟨R, hRp, hRe, hRc⟩
          exact he ⟨R.reverse, hRp.reverse, by simpa using hRe,
            fun z hz => hRc z (by simpa [Walk.support_reverse] using hz)⟩
        apply ear_partition_of_cut G hp hq hc (by simp [P]) hcy hcp hcq
        intro v hv
        simp only [P, mem_insert, mem_singleton] at hv
        rcases hv with hvp | hvq | hvy
        · subst v
          obtain ⟨b, hpb, hby, hbS⟩ := endpoint_tri_support G hy hp hq hyp hyq hpq he
            hc (by simp [P]) (by simp [P]) (by omega) (fun x hx => by
              simp only [P, mem_insert, mem_singleton] at hx; tauto)
          exact ⟨y, b, hyp.symm, hpb, hby.symm, hnot_side y p (by simp [hcy, hcp]), hbS⟩
        · subst v
          obtain ⟨b, hqb, hby, hbS⟩ := endpoint_tri_support G hy hq hp hyq hyp hpq.symm hno_qp
            hc (by simp [P]) (by simp [P]) (by omega) (fun x hx => by
              simp only [P, mem_insert, mem_singleton] at hx; tauto)
          exact ⟨y, b, hyq.symm, hqb, hby.symm, hnot_side y q (by simp [hcy, hcq]), hbS⟩
        · subst v
          exact ⟨p, q, hyp, hyq, hpq.ne,
            hnot_side p y (by simp [hcy, hcp]), hnot_side q y (by simp [hcy, hcq])⟩

/-! ### Graph Pruning and Core Structural Lemmas -/

/-- Subgraph obtained by keeping only edges satisfying a symmetric irreflexive predicate `P`. -/
def subGraph (P : α → α → Prop) [DecidableRel P]
    (hsym : ∀ u v, P u v → P v u) : SimpleGraph α where
  Adj u v := G.Adj u v ∧ P u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, hsym _ _ h.2⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance (P : α → α → Prop) [DecidableRel P] (hsym : ∀ u v, P u v → P v u) :
    DecidableRel (subGraph G P hsym).Adj := by
  intro u v; unfold subGraph; infer_instance

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem feasible_of_subGraph {P : α → α → Prop} [DecidableRel P]
    {hsym : ∀ u v, P u v → P v u} {S : Finset α}
    (hS : Feasible (subGraph G P hsym) S) : Feasible G S := by
  intro v hv
  obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ := hS v hv
  exact ⟨a, b, ha.1, hb.1, hab, haS, hbS⟩

theorem trianglesThrough_subGraph_eq {P : α → α → Prop} [DecidableRel P]
    {hsym : ∀ u v, P u v → P v u}
    (hkeep : ∀ s ∈ G.cliqueFinset 3, ∀ u ∈ s, ∀ v ∈ s, u ≠ v → P u v) (v : α) :
    trianglesThrough (subGraph G P hsym) v = trianglesThrough G v := by
  ext s
  simp only [mem_trianglesThrough, isNClique_iff, isClique_iff, Set.Pairwise]
  constructor
  · rintro ⟨⟨hcl, hcard⟩, hv⟩
    exact ⟨⟨fun x hx y hy hxy => (hcl hx hy hxy).1, hcard⟩, hv⟩
  · rintro ⟨⟨hcl, hcard⟩, hv⟩
    have hmem : s ∈ G.cliqueFinset 3 := (mem_cliqueFinset_iff).mpr ⟨hcl, hcard⟩
    exact ⟨⟨fun x hx y hy hxy => ⟨hcl hx hy hxy, hkeep s hmem x hx y hy hxy⟩, hcard⟩, hv⟩

theorem numTriangles_subGraph_eq {P : α → α → Prop} [DecidableRel P]
    {hsym : ∀ u v, P u v → P v u}
    (hkeep : ∀ s ∈ G.cliqueFinset 3, ∀ u ∈ s, ∀ v ∈ s, u ≠ v → P u v) (v : α) :
    (subGraph G P hsym).numTrianglesAtVertex v = G.numTrianglesAtVertex v := by
  change (trianglesThrough (subGraph G P hsym) v).card = (trianglesThrough G v).card
  rw [trianglesThrough_subGraph_eq G hkeep v]

theorem counts_subGraph_eq {P : α → α → Prop} [DecidableRel P]
    {hsym : ∀ u v, P u v → P v u}
    (hkeep : ∀ s ∈ G.cliqueFinset 3, ∀ u ∈ s, ∀ v ∈ s, u ≠ v → P u v) :
    counts (subGraph G P hsym) = counts G := by
  ext t
  simp only [counts, mem_image, mem_univ, true_and, numTriangles_subGraph_eq G hkeep]

/-- Petal partition of `insert y (core G)` for a petal `{y, z, r}` with `r ∈ core G` and `y, z ∉ core G`. -/
theorem petal_partition_sides {y z r : α} (hy : y ∉ core G) (hz : z ∉ core G) (hr : r ∈ core G)
    (hyr : G.Adj y r) (hyz : G.Adj y z) (hrz : G.Adj r z) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ Disjoint A B ∧
      A ∪ B = insert y (core G) ∧ y ∈ A ∧ r ∈ B := by
  classical
  have hl : G.degree y ≤ 2 := by have := mt (mem_core G).mpr hy; omega
  have hN : ∀ w, G.Adj y w → w = r ∨ w = z := by
    intro w hw
    have hmem := (G.mem_neighborFinset y w).mpr hw
    rw [neighbors_of_degree_le_two G hl hyr hyz hrz.ne] at hmem
    simpa [mem_insert, mem_singleton] using hmem
  obtain ⟨c, _, hc⟩ := exists_minimalCut G (core G) ∅ (fun _ => false)
  have hside_feas (b : Bool) : Feasible G (side (core G) c b) := by
    intro v hv
    obtain ⟨hw, he⟩ := mem_filter.mp hv
    simpa [he] using feasible_of_local_bound G ((mem_core G).mp hw) (hc.local_bound G hw (notMem_empty _))
  let b := c r
  have hr_not : r ∉ side (core G) c (!b) := by
    intro hm; have := (mem_filter.mp hm).2; cases hb : c r <;> simp [b, hb] at this
  have hz_not : z ∉ side (core G) c (!b) := fun hm => hz (mem_filter.mp hm).1
  have hy_not : y ∉ side (core G) c (!b) := fun hm => hy (mem_filter.mp hm).1
  have hy_not2 : y ∉ side (core G) c b := fun hm => hy (mem_filter.mp hm).1
  refine ⟨insert y (side (core G) c (!b)), side (core G) c b,
    feasible_insert_degree_two G (hside_feas (!b)) hr_not hz_not hyr hyz hrz.ne hN,
    hside_feas b, ?_, ?_, mem_insert_self .., mem_filter.mpr ⟨hr, rfl⟩⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    rcases mem_insert.mp h1 with rfl | h1
    · exact hy_not2 h2
    · have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
      cases hb : c r <;> simp [b, hb] at this
  · ext v
    simp only [mem_union, mem_insert, side, mem_filter]
    by_cases hvy : v = y
    · subst v; simp
    · simp only [hvy, false_or]
      cases hb : c r <;> cases hv : c v <;> simp [b, hb]

/-- Core cut gives two disjoint feasible sets covering `core G`. -/
theorem core_cut_sides :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ Disjoint A B ∧ A ∪ B = core G := by
  classical
  obtain ⟨c, _, hc⟩ := exists_minimalCut G (core G) ∅ (fun _ => false)
  have hfeas (b : Bool) : Feasible G (side (core G) c b) := by
    intro v hv
    obtain ⟨hw, he⟩ := mem_filter.mp hv
    simpa [he] using feasible_of_local_bound G ((mem_core G).mp hw) (hc.local_bound G hw (notMem_empty _))
  refine ⟨side (core G) c false, side (core G) c true, hfeas false, hfeas true, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    exact Bool.noConfusion ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  · ext v; simp only [mem_union, side, mem_filter]; cases c v <;> simp

/-- Every triangle in `G` has all 3 vertices in `core G ∪ lowTri G`. -/
theorem triangle_subset_core_union_lowTri {s : Finset α} (hs : s ∈ G.cliqueFinset 3) :
    s ⊆ core G ∪ lowTri G := by
  intro v hv
  by_cases hvc : v ∈ core G
  · exact mem_union_left _ hvc
  · apply mem_union_right
    refine (mem_lowTri G).mpr ⟨hvc, ?_⟩
    change 0 < (trianglesThrough G v).card
    exact card_pos.mpr ⟨s, (mem_trianglesThrough G).mpr ⟨(mem_cliqueFinset_iff).mp hs, hv⟩⟩

/-! ### Pivot Properties -/

/-- Every pivot has triangle count at most 3, and all its triangles lie in `core G`. -/
theorem pivot_triangles_le_three {x : α} (hx : x ∈ pivots G) :
    G.numTrianglesAtVertex x ≤ 3 := by
  obtain ⟨_, hd, _⟩ := (mem_pivots G).mp hx
  have := triangles_le_degree G x
  rw [hd] at this
  exact this.trans (by decide)

/-- A count-3 pivot cannot be adjacent to any other pivot when core counts are distinct. -/
theorem pivot_count_three_not_adj_pivot {x y : α}
    (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hx : x ∈ pivots G) (hy : y ∈ pivots G) (htx : G.numTrianglesAtVertex x = 3) :
    ¬ G.Adj x y := by
  intro hxy
  obtain ⟨hxc, hdx, hNx⟩ := (mem_pivots G).mp hx
  obtain ⟨hyc, hdy, _⟩ := (mem_pivots G).mp hy
  -- `G.neighborFinset x` has size 3 and `trianglesThrough G x` has size 3 = C(3, 2),
  -- so every pair of distinct neighbors of `x` is adjacent!
  have hcardN : (G.neighborFinset x).card = 3 := by rw [card_neighborFinset_eq_degree, hdx]
  have hyN : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
  have hrem_card : ((G.neighborFinset x).erase y).card = 2 := by
    rw [card_erase_of_mem hyN, hcardN]
  obtain ⟨u, w, huw, hrem⟩ := card_eq_two.mp hrem_card
  have hu_er : u ∈ (G.neighborFinset x).erase y := by rw [hrem]; simp
  have hw_er : w ∈ (G.neighborFinset x).erase y := by rw [hrem]; simp
  have huN : u ∈ G.neighborFinset x := mem_of_mem_erase hu_er
  have hwN : w ∈ G.neighborFinset x := mem_of_mem_erase hw_er
  have huy : u ≠ y := ne_of_mem_erase hu_er
  have hwy : w ≠ y := ne_of_mem_erase hw_er
  have hN_eq : G.neighborFinset x = {y, u, w} := by
    rw [← insert_erase hyN, hrem]
  -- Every triangle through `x` is `{x, a, b}` with `{a, b} ⊆ {y, u, w}`.
  have hsub : trianglesThrough G x ⊆ {{x, y, u}, {x, y, w}, {x, u, w}} := by
    intro s hs
    obtain ⟨a, b, hxa, hxb, hab, rfl⟩ := triangle_shape G hs
    have ha : a ∈ ({y, u, w} : Finset α) := hN_eq ▸ (G.mem_neighborFinset x a).mpr hxa
    have hb : b ∈ ({y, u, w} : Finset α) := hN_eq ▸ (G.mem_neighborFinset x b).mpr hxb
    simp only [mem_insert, mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab.ne rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by ext t; simp; tauto)
    · exact (hab.ne rfl).elim
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by ext t; simp; tauto))
    · exact Or.inr (Or.inr (by ext t; simp; tauto))
    · exact (hab.ne rfl).elim
  have htri_eq : trianglesThrough G x = {{x, y, u}, {x, y, w}, {x, u, w}} := by
    apply eq_of_subset_of_card_le hsub
    have hle : ({{x, y, u}, {x, y, w}, {x, u, w}} : Finset (Finset α)).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    change (trianglesThrough G x).card = 3 at htx
    omega
  have h_xyu : G.IsNClique 3 {x, y, u} :=
    ((mem_trianglesThrough G).mp (by rw [htri_eq]; simp)).1
  have h_xyw : G.IsNClique 3 {x, y, w} :=
    ((mem_trianglesThrough G).mp (by rw [htri_eq]; simp)).1
  have h_xuw : G.IsNClique 3 {x, u, w} :=
    ((mem_trianglesThrough G).mp (by rw [htri_eq]; simp)).1
  have hyu : G.Adj y u := h_xyu.isClique (by simp) (by simp) huy.symm
  have hyw : G.Adj y w := h_xyw.isClique (by simp) (by simp) hwy.symm
  have huw_adj : G.Adj u w := h_xuw.isClique (by simp) (by simp) huw
  have hty3 : 3 ≤ G.numTrianglesAtVertex y := by
    change 3 ≤ (trianglesThrough G y).card
    have hsuby : ({{y, x, u}, {y, x, w}, {y, u, w}} : Finset (Finset α)) ⊆ trianglesThrough G y := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact triangle_mem G hxy.symm hyu ((G.mem_neighborFinset x u).mp huN)
      · exact triangle_mem G hxy.symm hyw ((G.mem_neighborFinset x w).mp hwN)
      · exact triangle_mem G hyu hyw huw_adj
    have hcard3 : ({{y, x, u}, {y, x, w}, {y, u, w}} : Finset (Finset α)).card = 3 := by
      have hne1 : ({y, x, u} : Finset α) ≠ {y, x, w} := fun e => by
        have : u ∈ ({y, x, w} : Finset α) := e ▸ by simp
        simp only [mem_insert, mem_singleton] at this
        exact this.elim huy (fun h => h.elim ((G.mem_neighborFinset x u).mp huN).ne.symm huw)
      have hne2 : ({y, x, u} : Finset α) ≠ {y, u, w} := fun e => by
        have : x ∈ ({y, u, w} : Finset α) := e ▸ by simp
        simp only [mem_insert, mem_singleton] at this
        exact this.elim hxy.ne (fun h => h.elim ((G.mem_neighborFinset x u).mp huN).ne
          ((G.mem_neighborFinset x w).mp hwN).ne)
      have hne3 : ({y, x, w} : Finset α) ≠ {y, u, w} := fun e => by
        have : x ∈ ({y, u, w} : Finset α) := e ▸ by simp
        simp only [mem_insert, mem_singleton] at this
        exact this.elim hxy.ne (fun h => h.elim ((G.mem_neighborFinset x u).mp huN).ne
          ((G.mem_neighborFinset x w).mp hwN).ne)
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
    exact hcard3 ▸ card_le_card hsuby
  have hty_le := pivot_triangles_le_three G hy
  have heq_t : G.numTrianglesAtVertex x = G.numTrianglesAtVertex y := by omega
  exact hxy.ne (hinj hxc hyc heq_t)

/-- In Case I (all core counts ≥ 2), pivots are pairwise non-adjacent and `|pivots G| ≤ 2`. -/
theorem pivots_independent_of_ge_two
    (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hge2 : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v) :
    (pivots G).card ≤ 2 ∧ ∀ x ∈ pivots G, ∀ y ∈ pivots G, ¬ G.Adj x y := by
  have hsub : (pivots G).image G.numTrianglesAtVertex ⊆ ({2, 3} : Finset ℕ) := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    have h1 := hge2 v ((mem_pivots G).mp hv).1
    have h2 := pivot_triangles_le_three G hv
    simp only [mem_insert, mem_singleton]; omega
  have hcard : (pivots G).card ≤ 2 := by
    have hle := card_le_card hsub
    rw [card_image_of_injOn (hinj.mono (fun _ h => ((mem_pivots G).mp h).1)), card_pair (by decide)] at hle
    exact hle
  refine ⟨hcard, ?_⟩
  intro x hx y hy hxy
  have htx_lo := hge2 x ((mem_pivots G).mp hx).1
  have htx_hi := pivot_triangles_le_three G hx
  have hty_lo := hge2 y ((mem_pivots G).mp hy).1
  have hty_hi := pivot_triangles_le_three G hy
  by_cases htx3 : G.numTrianglesAtVertex x = 3
  · exact pivot_count_three_not_adj_pivot G hinj hx hy htx3 hxy
  · by_cases hty3 : G.numTrianglesAtVertex y = 3
    · exact pivot_count_three_not_adj_pivot G hinj hy hx hty3 hxy.symm
    · exact hxy.ne (hinj ((mem_pivots G).mp hx).1 ((mem_pivots G).mp hy).1 (by omega))

/-! ### Complete Reduction of Odd Cases (`h ≥ 9`) -/

/-- Case II reduced core (`m = h - 1` even, all triangles in core, `B_3` nonempty). -/
structure CaseIICore (G : SimpleGraph α) [DecidableRel G.Adj] : Prop where
  card_eq : (counts G).card = (core G).card + 1
  inj_counts : Set.InjOn G.numTrianglesAtVertex (core G)
  pos_counts : ∀ v ∈ core G, 1 ≤ G.numTrianglesAtVertex v
  low_zero : ∀ x, G.degree x < 3 → G.numTrianglesAtVertex x = 0
  has_pivot : (pivots G).Nonempty
  shape : (∀ v ∈ core G, G.neighborFinset v = coreNeighbors G v) ∨
    (∃ s ∈ core G, ∃ w ∉ core G, G.Adj s w ∧
      (coreNeighbors G s).card = 2 ∧ G.numTrianglesAtVertex s = 1 ∧
      G.neighborFinset s \ core G = {w} ∧
      ∀ v ∈ core G, v ≠ s → G.neighborFinset v = coreNeighbors G v)

/-- Case I petal reduced core (`m = h - 2` odd, unique petal `{y, z, r}`, no other edges leaving the core). -/
structure PetalCore (G : SimpleGraph α) [DecidableRel G.Adj] : Prop where
  card_eq : (counts G).card = (core G).card + 2
  inj_counts : Set.InjOn G.numTrianglesAtVertex (core G)
  ge_two : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v
  petal : ∃ r ∈ core G, ∃ y z, y ∉ core G ∧ z ∉ core G ∧
    G.Adj r y ∧ G.Adj r z ∧ G.Adj y z ∧
    G.neighborFinset y = {r, z} ∧ G.neighborFinset z = {r, y} ∧
    G.neighborFinset r \ core G = {y, z} ∧
    (∀ v ∈ core G, v ≠ r → G.neighborFinset v = coreNeighbors G v) ∧
    lowTri G = {y, z}

/-- Case I ear reduced core (`m = h - 2` odd, ears on distinct core edges, no other edges leaving the core). -/
structure EarCore (G : SimpleGraph α) [DecidableRel G.Adj] : Prop where
  card_eq : (counts G).card = (core G).card + 2
  inj_counts : Set.InjOn G.numTrianglesAtVertex (core G)
  ge_two : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v
  ears_nonempty : (lowTri G).Nonempty
  ear_shape : ∀ e ∈ lowTri G, ∃ p q, p ∈ core G ∧ q ∈ core G ∧
    G.Adj e p ∧ G.Adj e q ∧ G.Adj p q ∧ G.neighborFinset e = {p, q}
  ear_distinct : ∀ e₁ ∈ lowTri G, ∀ e₂ ∈ lowTri G,
    G.neighborFinset e₁ = G.neighborFinset e₂ → e₁ = e₂
  ext_eq_ears : ∀ v ∈ core G, G.neighborFinset v \ core G = (lowTri G).filter (G.Adj v)

/-- Exact 3-way split of `EarCore` into `one`, `shared`, and `matching`. -/
inductive EarKind (G : SimpleGraph α) [DecidableRel G.Adj] : Prop
  | one (e p q : α) (hE : lowTri G = {e}) (hp : p ∈ core G) (hq : q ∈ core G)
      (hep : G.Adj e p) (heq : G.Adj e q) (hpq : G.Adj p q) (hNe : G.neighborFinset e = {p, q})
  | shared (e₁ e₂ c p₁ p₂ : α) (he₁ : e₁ ∈ lowTri G) (he₂ : e₂ ∈ lowTri G) (hne : e₁ ≠ e₂)
      (hc : c ∈ core G) (hp₁ : p₁ ∈ core G) (hp₂ : p₂ ∈ core G) (hpne : p₁ ≠ p₂)
      (hN₁ : G.neighborFinset e₁ = {c, p₁}) (hN₂ : G.neighborFinset e₂ = {c, p₂})
      (hc₁ : G.Adj c p₁) (hc₂ : G.Adj c p₂)
  | matching (hdeg1 : ∀ v ∈ core G, ((lowTri G).filter (G.Adj v)).card ≤ 1)
      (e₁ e₂ p₁ q₁ p₂ q₂ : α) (he₁ : e₁ ∈ lowTri G) (he₂ : e₂ ∈ lowTri G)
      (hp₁ : p₁ ∈ core G) (hq₁ : q₁ ∈ core G) (hp₂ : p₂ ∈ core G) (hq₂ : q₂ ∈ core G)
      (hN₁ : G.neighborFinset e₁ = {p₁, q₁}) (hN₂ : G.neighborFinset e₂ = {p₂, q₂})
      (h12 : G.Adj p₁ q₁) (h34 : G.Adj p₂ q₂)
      (hdisj : Disjoint ({p₁, q₁} : Finset α) {p₂, q₂})

theorem earCore_split (hE : EarCore G) : EarKind G := by
  classical
  by_cases h1 : (lowTri G).card = 1
  · obtain ⟨e, he⟩ := card_eq_one.mp h1
    obtain ⟨p, q, hp, hq, hep, heq, hpq, hNe⟩ := hE.ear_shape e (he ▸ by simp)
    exact .one e p q he hp hq hep heq hpq hNe
  · have h2 : 1 < (lowTri G).card := by
      have := card_pos.mpr hE.ears_nonempty; omega
    by_cases hsh : ∃ c ∈ core G, 1 < ((lowTri G).filter (G.Adj c)).card
    · obtain ⟨c, hc, hgt⟩ := hsh
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp hgt
      obtain ⟨he₁L, hce₁⟩ := mem_filter.mp he₁
      obtain ⟨he₂L, hce₂⟩ := mem_filter.mp he₂
      obtain ⟨a₁, b₁, ha₁, hb₁, he₁a, he₁b, hab₁, hN₁⟩ := hE.ear_shape e₁ he₁L
      obtain ⟨a₂, b₂, ha₂, hb₂, he₂a, he₂b, hab₂, hN₂⟩ := hE.ear_shape e₂ he₂L
      have hc1 : c ∈ ({a₁, b₁} : Finset α) := hN₁ ▸ (G.mem_neighborFinset e₁ c).mpr hce₁.symm
      have hc2 : c ∈ ({a₂, b₂} : Finset α) := hN₂ ▸ (G.mem_neighborFinset e₂ c).mpr hce₂.symm
      have mk_other : ∀ {e a b : α}, a ∈ core G → b ∈ core G → G.Adj a b →
          G.neighborFinset e = {a, b} → c ∈ ({a, b} : Finset α) →
          ∃ p, p ∈ core G ∧ G.Adj c p ∧ G.neighborFinset e = {c, p} := by
        intro e a b ha hb hab hN hcm
        simp only [mem_insert, mem_singleton] at hcm
        rcases hcm with rfl | rfl
        · exact ⟨b, hb, hab, hN⟩
        · exact ⟨a, ha, hab.symm, hN.trans (pair_comm _ _)⟩
      obtain ⟨p₁, hp₁, hcp₁, hN₁'⟩ := mk_other ha₁ hb₁ hab₁ hN₁ hc1
      obtain ⟨p₂, hp₂, hcp₂, hN₂'⟩ := mk_other ha₂ hb₂ hab₂ hN₂ hc2
      have hpne : p₁ ≠ p₂ := fun hp => hne (hE.ear_distinct e₁ he₁L e₂ he₂L (by rw [hN₁', hN₂', hp]))
      exact .shared e₁ e₂ c p₁ p₂ he₁L he₂L hne hc hp₁ hp₂ hpne hN₁' hN₂' hcp₁ hcp₂
    · push Not at hsh
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp h2
      obtain ⟨p₁, q₁, hp₁, hq₁, _, _, h12, hN₁⟩ := hE.ear_shape e₁ he₁
      obtain ⟨p₂, q₂, hp₂, hq₂, _, _, h34, hN₂⟩ := hE.ear_shape e₂ he₂
      have hdisj : Disjoint ({p₁, q₁} : Finset α) {p₂, q₂} := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hvc : v ∈ core G := by
          simp only [mem_insert, mem_singleton] at hv1
          rcases hv1 with rfl | rfl <;> assumption
        have hve1 : G.Adj v e₁ := ((G.mem_neighborFinset e₁ v).mp (hN₁.symm ▸ hv1)).symm
        have hve2 : G.Adj v e₂ := ((G.mem_neighborFinset e₂ v).mp (hN₂.symm ▸ hv2)).symm
        have hgt : 1 < ((lowTri G).filter (G.Adj v)).card :=
          one_lt_card.mpr ⟨e₁, mem_filter.mpr ⟨he₁, hve1⟩, e₂, mem_filter.mpr ⟨he₂, hve2⟩, hne⟩
        have := hsh v hvc; omega
      exact .matching hsh e₁ e₂ p₁ q₁ p₂ q₂ he₁ he₂ hp₁ hq₁ hp₂ hq₂ hN₁ hN₂ h12 h34 hdisj

/-- In `EarCore`, every core vertex `v` satisfies `t(v) = |coreTri v| + |earNeighbors v|`
and `|earNeighbors v| ≤ |coreNeighbors v|`. -/
theorem earCore_counts_and_ears (hE : EarCore G) {v : α} (hv : v ∈ core G) :
    G.numTrianglesAtVertex v = (coreTri G v).card + ((lowTri G).filter (G.Adj v)).card ∧
    ((lowTri G).filter (G.Adj v)).card ≤ (coreNeighbors G v).card := by
  classical
  let E := (lowTri G).filter (G.Adj v)
  let nonCoreTri := (trianglesThrough G v).filter (fun s => ¬ (s ⊆ core G))
  have hpart : (coreTri G v).card + nonCoreTri.card = G.numTrianglesAtVertex v := by
    change ((trianglesThrough G v).filter (fun s => s ⊆ core G)).card + _ = (trianglesThrough G v).card
    exact card_filter_add_card_filter_not ..
  -- Bijection between `E` and `nonCoreTri`: each `s ∈ nonCoreTri` maps to its unique ear `e ∈ E ∩ s`.
  have hex : ∀ s ∈ nonCoreTri, ∃ e ∈ E, e ∈ s := by
    intro s hs
    obtain ⟨hsT, hnot⟩ := mem_filter.mp hs
    rw [subset_iff] at hnot; push Not at hnot
    obtain ⟨e, hes, hec⟩ := hnot
    have hcl := ((mem_trianglesThrough G).mp hsT).1
    have hev : e ≠ v := fun h => hec (h ▸ hv)
    have hve : G.Adj v e := hcl.isClique ((mem_trianglesThrough G).mp hsT).2 hes hev.symm
    have heL : e ∈ lowTri G := (mem_lowTri G).mpr ⟨hec, card_pos.mpr
      ⟨s, (mem_trianglesThrough G).mpr ⟨hcl, hes⟩⟩⟩
    exact ⟨e, mem_filter.mpr ⟨heL, hve⟩, hes⟩
  have hbij : nonCoreTri.card = E.card := by
    apply Finset.card_bij (fun s hs => Classical.choose (hex s hs))
    · intro s hs
      exact (Classical.choose_spec (hex s hs)).1
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := Classical.choose_spec (hex s₁ hs₁)
      have h2 := Classical.choose_spec (hex s₂ hs₂)
      set e := Classical.choose (hex s₁ hs₁)
      have heL : e ∈ lowTri G := (mem_filter.mp h1.1).1
      have hdeg : G.degree e ≤ 2 := by
        have := mt (mem_core G).mpr ((mem_lowTri G).mp heL).1; omega
      have hs1' : s₁ ∈ trianglesThrough G e :=
        (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp (mem_filter.mp hs₁).1).1, h1.2⟩
      have hs2' : s₂ ∈ trianglesThrough G e :=
        (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp (mem_filter.mp hs₂).1).1, heq ▸ h2.2⟩
      exact low_triangle_unique G hdeg hs1' hs2'
    · intro e he
      obtain ⟨heL, hve⟩ := mem_filter.mp he
      obtain ⟨p, q, hp, hq, hep, heq, hpq, hNe⟩ := hE.ear_shape e heL
      have hvN : v ∈ ({p, q} : Finset α) := hNe ▸ (G.mem_neighborFinset e v).mpr hve.symm
      have htri_e : {e, p, q} ∈ trianglesThrough G e := triangle_mem G hep heq hpq
      have htri_v : {e, p, q} ∈ trianglesThrough G v :=
        (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp htri_e).1, by
          simp only [mem_insert, mem_singleton] at hvN ⊢; tauto⟩
      have hmem : {e, p, q} ∈ nonCoreTri := mem_filter.mpr ⟨htri_v, fun hsub =>
        ((mem_lowTri G).mp heL).1 (hsub (by simp))⟩
      refine ⟨{e, p, q}, hmem, ?_⟩
      have hspec := Classical.choose_spec (hex {e, p, q} hmem)
      set e' := Classical.choose (hex {e, p, q} hmem)
      have he'c : e' ∉ core G := ((mem_lowTri G).mp (mem_filter.mp hspec.1).1).1
      have hmem' := hspec.2
      simp only [mem_insert, mem_singleton] at hmem'
      rcases hmem' with h | h | h
      · exact h
      · exact (he'c (h ▸ hp)).elim
      · exact (he'c (h ▸ hq)).elim
  -- Injection from `E` into `coreNeighbors G v`: each `e ∈ E` maps to its other endpoint `w ≠ v`.
  have hinj_E : E.card ≤ (coreNeighbors G v).card := by
    have hother : ∀ e ∈ E, ∃ w ∈ coreNeighbors G v, G.neighborFinset e = {v, w} := by
      intro e he
      obtain ⟨heL, hve⟩ := mem_filter.mp he
      obtain ⟨p, q, hp, hq, _, _, hpq, hNe⟩ := hE.ear_shape e heL
      have hvN : v ∈ ({p, q} : Finset α) := hNe ▸ (G.mem_neighborFinset e v).mpr hve.symm
      simp only [mem_insert, mem_singleton] at hvN
      rcases hvN with rfl | rfl
      · exact ⟨q, mem_filter.mpr ⟨hq, hpq⟩, hNe⟩
      · exact ⟨p, mem_filter.mpr ⟨hp, hpq.symm⟩, hNe.trans (pair_comm _ _)⟩
    apply Finset.card_le_card_of_injOn (fun e => if h : e ∈ E then Classical.choose (hother e h) else v)
    · intro e he
      have he' : e ∈ E := he
      dsimp only
      rw [dite_eq_left he']
      exact (Classical.choose_spec (hother e he')).1
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : e₁ ∈ E := he₁
      have he₂' : e₂ ∈ E := he₂
      dsimp only at heq
      rw [dite_eq_left he₁', dite_eq_left he₂'] at heq
      have h1 := (Classical.choose_spec (hother e₁ he₁')).2
      have h2 := (Classical.choose_spec (hother e₂ he₂')).2
      exact hE.ear_distinct e₁ (mem_filter.mp he₁').1 e₂ (mem_filter.mp he₂').1 (by rw [h1, h2, heq])
  exact ⟨by change G.numTrianglesAtVertex v = (coreTri G v).card + E.card; omega, hinj_E⟩

private theorem case_two_reduction (hconn : G.Connected)
    (hne_core : (core G).Nonempty)
    (hII : (counts G).card = (core G).card + 1)
    (hwin : ∀ S, Feasible G S → 2 * S.card < (counts G).card) :
    ∃ (G' : SimpleGraph α) (_ : DecidableRel G'.Adj),
      (∀ S, Feasible G' S → Feasible G S) ∧
      counts G' = counts G ∧
      CaseIICore G' := by
  classical
  have hlow_zero : ∀ x, G.degree x < 3 → G.numTrianglesAtVertex x = 0 := by
    intro y hy_deg
    by_contra hpos
    have hyc : y ∉ core G := fun h => by have := (mem_core G).mp h; omega
    have hyL : y ∈ lowTri G := (mem_lowTri G).mpr ⟨hyc, Nat.pos_of_ne_zero hpos⟩
    obtain ⟨a, b, hya, hyb, hab, _, _⟩ := lowTri_shape G hyL
    have hlow1 : ∀ u ∈ core G, ∀ v ∈ core G,
        G.numTrianglesAtVertex u < 2 → G.numTrianglesAtVertex v < 2 → u = v := by
      let Hi := (counts G).filter (fun t => 2 ≤ t)
      let Lo := (counts G).filter (fun t => ¬ 2 ≤ t)
      have hLo_le : Lo.card ≤ 2 := (card_le_card (show Lo ⊆ range 2 by simp [Lo, subset_iff])).trans
        (by rw [card_range])
      have hsum : Hi.card + Lo.card = (counts G).card := card_filter_add_card_filter_not ..
      have hHi_ge : (core G).card - 1 ≤ Hi.card := by omega
      let Cge := (core G).filter (fun v => 2 ≤ G.numTrianglesAtVertex v)
      let Clt := (core G).filter (fun v => ¬ 2 ≤ G.numTrianglesAtVertex v)
      have hHi_sub : Hi ⊆ Cge.image G.numTrianglesAtVertex := by
        intro t ht
        obtain ⟨htc, ht2⟩ := mem_filter.mp ht
        obtain ⟨v, _, rfl⟩ := mem_image.mp htc
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_core_of_triangles G ht2, ht2⟩)
      have hCge_ge : (core G).card - 1 ≤ Cge.card :=
        hHi_ge.trans ((card_le_card hHi_sub).trans card_image_le)
      have hCsum : Cge.card + Clt.card = (core G).card := card_filter_add_card_filter_not ..
      have hClt_le : Clt.card ≤ 1 := by omega
      intro u hu v hv htu htv
      exact card_le_one.mp hClt_le u (mem_filter.mpr ⟨hu, by omega⟩) v (mem_filter.mpr ⟨hv, by omega⟩)
    have hpair_bad (A B : Finset α) (hA : Feasible G A) (hB : Feasible G B)
        (hdis : Disjoint A B) (hun : A ∪ B = insert y (core G)) : False := by
      have hsum : A.card + B.card = (core G).card + 1 := by
        rw [← card_union_of_disjoint hdis, hun, card_insert_of_notMem hyc]
      have h1 := hwin A hA
      have h2 := hwin B hB
      omega
    by_cases ha : a ∈ core G
    · by_cases hb : b ∈ core G
      · obtain ⟨A, B, hA, hB, hdis, hun, _, _, _⟩ :=
          ear_partition_sides G hyc ha hb hya hyb hab hlow1
        exact hpair_bad A B hA hB hdis hun
      · obtain ⟨A, B, hA, hB, hdis, hun, _, _⟩ :=
          petal_partition_sides G hyc hb ha hya hyb hab
        exact hpair_bad A B hA hB hdis hun
    · by_cases hb : b ∈ core G
      · obtain ⟨A, B, hA, hB, hdis, hun, _, _⟩ :=
          petal_partition_sides G hyc ha hb hyb hya hab.symm
        exact hpair_bad A B hA hB hdis hun
      · exact (lowTri_meets_core G hconn hne_core hyc hya hyb hab).elim ha hb
  obtain ⟨_, hinj, hpos⟩ := (low_triangle_count_reduction G hlow_zero).resolve_left (by omega)
  have hcoreTri_le (v : α) : (coreTri G v).card ≤ (coreNeighbors G v).card.choose 2 := by
    refine triangle_family_le_choose G (filter_subset ..) ?_
    intro s hs w hw
    obtain ⟨hsT, hsC⟩ := mem_filter.mp hs
    obtain ⟨hcl, hv⟩ := (mem_trianglesThrough G).mp hsT
    exact mem_filter.mpr ⟨hsC (mem_of_mem_erase hw),
      hcl.isClique hv (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm⟩
  have hcore_ge2 : ∀ v ∈ core G, 2 ≤ (coreNeighbors G v).card := by
    intro v hv
    have htri_all : coreTri G v = trianglesThrough G v :=
      filter_eq_self.mpr (fun _ hs => triangles_subset_core_of_low_zero G hlow_zero hs)
    have hle : G.numTrianglesAtVertex v ≤ (coreNeighbors G v).card.choose 2 := by
      change (trianglesThrough G v).card ≤ _
      rw [← htri_all]
      exact hcoreTri_le v
    have hp1 := hpos v hv
    by_contra! hlt
    interval_cases (coreNeighbors G v).card <;> norm_num at hle <;> omega
  have hdeg2_count1 : ∀ v ∈ core G, (coreNeighbors G v).card = 2 → G.numTrianglesAtVertex v = 1 := by
    intro v hv hd2
    have htri_all : coreTri G v = trianglesThrough G v :=
      filter_eq_self.mpr (fun _ hs => triangles_subset_core_of_low_zero G hlow_zero hs)
    have hle : G.numTrianglesAtVertex v ≤ (coreNeighbors G v).card.choose 2 := by
      change (trianglesThrough G v).card ≤ _; rw [← htri_all]; exact hcoreTri_le v
    rw [hd2] at hle; norm_num at hle
    have := hpos v hv; omega
  have htri_in_core : ∀ t ∈ G.cliqueFinset 3, t ⊆ core G := by
    intro t ht z hz
    by_contra hzc
    have hdz : G.degree z < 3 := by have := mt (mem_core G).mpr hzc; omega
    have h0 := hlow_zero z hdz
    have hp : 0 < (trianglesThrough G z).card :=
      card_pos.mpr ⟨t, (mem_trianglesThrough G).mpr ⟨(mem_cliqueFinset_iff).mp ht, hz⟩⟩
    change (trianglesThrough G z).card = 0 at h0; omega
  by_cases hstub : ∃ s ∈ core G, (coreNeighbors G s).card = 2
  · obtain ⟨s, hs, hds2⟩ := hstub
    have hts1 : G.numTrianglesAtVertex s = 1 := hdeg2_count1 s hs hds2
    have huniq : ∀ v ∈ core G, v ≠ s → 3 ≤ (coreNeighbors G v).card := by
      intro v hv hvs
      have h2 := hcore_ge2 v hv
      by_contra! hlt
      have hd2 : (coreNeighbors G v).card = 2 := by omega
      exact hvs (hinj hv hs ((hdeg2_count1 v hv hd2).trans hts1.symm))
    have hex_w : (G.neighborFinset s \ core G).Nonempty := by
      apply card_pos.mp
      have hsum := cut_neighbor_count G s (core G) ∅ (by simp)
      simp only [filter_empty, card_empty, Nat.add_zero, union_empty] at hsum
      change (coreNeighbors G s).card + _ = G.degree s at hsum
      have := (mem_core G).mp hs; omega
    obtain ⟨w, hw_mem⟩ := hex_w
    have hsw : G.Adj s w := (G.mem_neighborFinset s w).mp (mem_sdiff.mp hw_mem).1
    have hwc : w ∉ core G := (mem_sdiff.mp hw_mem).2
    let P : α → α → Prop := fun u v =>
      (u ∈ core G ∧ v ∈ core G) ∨ (u = s ∧ v = w) ∨ (u = w ∧ v = s)
    have hsym : ∀ u v, P u v → P v u := fun _ _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    let G' := subGraph G P hsym
    have hkeep : ∀ t ∈ G.cliqueFinset 3, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → P u v :=
      fun t ht u hu v hv _ => Or.inl ⟨htri_in_core t ht hu, htri_in_core t ht hv⟩
    have hcnt : counts G' = counts G := counts_subGraph_eq G hkeep
    have hnt (v : α) : G'.numTrianglesAtVertex v = G.numTrianglesAtVertex v :=
      numTriangles_subGraph_eq G hkeep v
    have hNs : G'.neighborFinset s = insert w (coreNeighbors G s) := by
      ext z
      rw [G'.mem_neighborFinset]
      change (G.Adj s z ∧ P s z) ↔ _
      simp only [mem_insert, coreNeighbors, mem_filter, P]
      constructor
      · rintro ⟨hsz, ⟨_, hzc⟩ | ⟨_, rfl⟩ | ⟨hsw', _⟩⟩
        · exact Or.inr ⟨hzc, hsz⟩
        · exact Or.inl rfl
        · exact (hwc (hsw' ▸ hs)).elim
      · rintro (rfl | ⟨hzc, hsz⟩)
        · exact ⟨hsw, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
        · exact ⟨hsz, Or.inl ⟨hs, hzc⟩⟩
    have hNw : G'.neighborFinset w = {s} := by
      ext z
      rw [G'.mem_neighborFinset]
      change (G.Adj w z ∧ P w z) ↔ _
      simp only [mem_singleton, P]
      constructor
      · rintro ⟨_, ⟨hw', _⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
        · exact (hwc hw').elim
        · exact (hwc hs).elim
        · rfl
      · rintro rfl; exact ⟨hsw.symm, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩
    have hNv (v : α) (hv : v ∈ core G) (hvs : v ≠ s) : G'.neighborFinset v = coreNeighbors G v := by
      ext z
      rw [G'.mem_neighborFinset]
      change (G.Adj v z ∧ P v z) ↔ _
      simp only [coreNeighbors, mem_filter, P]
      constructor
      · rintro ⟨hvz, ⟨_, hzc⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact ⟨hzc, hvz⟩
        · exact (hvs rfl).elim
        · exact (hwc hv).elim
      · rintro ⟨hzc, hvz⟩; exact ⟨hvz, Or.inl ⟨hv, hzc⟩⟩
    have hNout (v : α) (hv : v ∉ core G) (hvw : v ≠ w) : G'.neighborFinset v = ∅ := by
      ext z
      rw [G'.mem_neighborFinset]
      change (G.Adj v z ∧ P v z) ↔ _
      simp only [notMem_empty, iff_false, P]
      rintro ⟨_, ⟨hvc, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact hv hvc
      · exact hv hs
      · exact hvw rfl
    have hcore_eq : core G' = core G := by
      ext v
      rw [mem_core, ← card_neighborFinset_eq_degree]
      by_cases hvc : v ∈ core G
      · by_cases hvs : v = s
        · subst v
          have hws : w ∉ coreNeighbors G s := fun h => hwc (mem_filter.mp h).1
          rw [hNs, card_insert_of_notMem hws, hds2]
          exact ⟨fun _ => hs, fun _ => by omega⟩
        · rw [hNv v hvc hvs]
          exact ⟨fun _ => hvc, fun _ => huniq v hvc hvs⟩
      · by_cases hvw : v = w
        · subst v; rw [hNw, card_singleton]; exact ⟨fun h => by omega, fun h => (hwc h).elim⟩
        · rw [hNout v hvc hvw, card_empty]; exact ⟨fun h => by omega, fun h => (hvc h).elim⟩
    have hcn_eq (v : α) (hv : v ∈ core G) : coreNeighbors G' v = coreNeighbors G v := by
      ext z
      simp only [coreNeighbors, mem_filter]
      rw [hcore_eq]
      change (z ∈ core G ∧ G.Adj v z ∧ P v z) ↔ _
      exact ⟨fun ⟨hzc, hvz, _⟩ => ⟨hzc, hvz⟩, fun ⟨hzc, hvz⟩ => ⟨hzc, hvz, Or.inl ⟨hv, hzc⟩⟩⟩
    have hlow' : ∀ x, G'.degree x < 3 → G'.numTrianglesAtVertex x = 0 := by
      intro x hdx
      have hxc : x ∉ core G := by rw [← hcore_eq, mem_core]; omega
      rw [hnt]; exact hlow_zero x (by have := mt (mem_core G).mpr hxc; omega)
    have hwin' : ∀ S, Feasible G' S → 2 * S.card < (counts G').card := fun S hS =>
      hcnt ▸ hwin S (feasible_of_subGraph G hS)
    obtain ⟨xp, hxp, hdxp, hNxp⟩ := case_two_has_pivot G' (by rw [hcnt, hcore_eq]; exact hII)
      (by rw [hcore_eq]; exact hne_core) hlow' hwin'
    refine ⟨G', inferInstance, fun S => feasible_of_subGraph G, hcnt, ⟨?_, ?_, ?_, hlow', ?_, ?_⟩⟩
    · rw [hcnt, hcore_eq]; exact hII
    · rw [hcore_eq]; intro u hu v hv heq; exact hinj hu hv (by simpa [hnt] using heq)
    · rw [hcore_eq]; intro v hv; rw [hnt]; exact hpos v hv
    · exact ⟨xp, (mem_pivots G').mpr ⟨hxp, hdxp, hNxp⟩⟩
    · right
      refine ⟨s, by rw [hcore_eq]; exact hs, w, by rw [hcore_eq]; exact hwc,
        show G'.Adj s w from ⟨hsw, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
        by rw [hcn_eq s hs, hds2], by rw [hnt, hts1], ?_, ?_⟩
      · rw [hNs, hcore_eq]
        ext z
        simp only [mem_sdiff, mem_insert, coreNeighbors, mem_filter, mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨hzc, _⟩, hnz⟩; rfl; exact (hnz hzc).elim
        · rintro rfl; exact ⟨Or.inl rfl, hwc⟩
      · intro v hv hvs
        rw [hcore_eq] at hv
        rw [hNv v hv hvs, hcn_eq v hv]
  · push Not at hstub
    have hall3 : ∀ v ∈ core G, 3 ≤ (coreNeighbors G v).card := fun v hv => by
      have h2 := hcore_ge2 v hv; have hne2 := hstub v hv; omega
    let P : α → α → Prop := fun u v => u ∈ core G ∧ v ∈ core G
    have hsym : ∀ u v, P u v → P v u := fun _ _ h => ⟨h.2, h.1⟩
    let G' := subGraph G P hsym
    have hkeep : ∀ t ∈ G.cliqueFinset 3, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → P u v :=
      fun t ht u hu v hv _ => ⟨htri_in_core t ht hu, htri_in_core t ht hv⟩
    have hcnt : counts G' = counts G := counts_subGraph_eq G hkeep
    have hnt (v : α) : G'.numTrianglesAtVertex v = G.numTrianglesAtVertex v :=
      numTriangles_subGraph_eq G hkeep v
    have hNv (v : α) (hv : v ∈ core G) : G'.neighborFinset v = coreNeighbors G v := by
      ext z
      rw [G'.mem_neighborFinset]
      change (G.Adj v z ∧ P v z) ↔ _
      simp only [coreNeighbors, mem_filter, P]
      exact ⟨fun ⟨hvz, _, hzc⟩ => ⟨hzc, hvz⟩, fun ⟨hzc, hvz⟩ => ⟨hvz, hv, hzc⟩⟩
    have hNout (v : α) (hv : v ∉ core G) : G'.neighborFinset v = ∅ := by
      ext z
      rw [G'.mem_neighborFinset]
      change (G.Adj v z ∧ P v z) ↔ _
      simp only [notMem_empty, iff_false, P]
      rintro ⟨_, hvc, _⟩; exact hv hvc
    have hcore_eq : core G' = core G := by
      ext v
      rw [mem_core, ← card_neighborFinset_eq_degree]
      by_cases hvc : v ∈ core G
      · rw [hNv v hvc]; exact ⟨fun _ => hvc, fun _ => hall3 v hvc⟩
      · rw [hNout v hvc, card_empty]; exact ⟨fun h => by omega, fun h => (hvc h).elim⟩
    have hcn_eq (v : α) (hv : v ∈ core G) : coreNeighbors G' v = coreNeighbors G v := by
      ext z
      simp only [coreNeighbors, mem_filter]
      rw [hcore_eq]
      change (z ∈ core G ∧ G.Adj v z ∧ P v z) ↔ _
      exact ⟨fun ⟨hzc, hvz, _⟩ => ⟨hzc, hvz⟩, fun ⟨hzc, hvz⟩ => ⟨hzc, hvz, hv, hzc⟩⟩
    have hlow' : ∀ x, G'.degree x < 3 → G'.numTrianglesAtVertex x = 0 := by
      intro x hdx
      have hxc : x ∉ core G := by rw [← hcore_eq, mem_core]; omega
      rw [hnt]; exact hlow_zero x (by have := mt (mem_core G).mpr hxc; omega)
    have hwin' : ∀ S, Feasible G' S → 2 * S.card < (counts G').card := fun S hS =>
      hcnt ▸ hwin S (feasible_of_subGraph G hS)
    obtain ⟨xp, hxp, hdxp, hNxp⟩ := case_two_has_pivot G' (by rw [hcnt, hcore_eq]; exact hII)
      (by rw [hcore_eq]; exact hne_core) hlow' hwin'
    refine ⟨G', inferInstance, fun S => feasible_of_subGraph G, hcnt, ⟨?_, ?_, ?_, hlow', ?_, ?_⟩⟩
    · rw [hcnt, hcore_eq]; exact hII
    · rw [hcore_eq]; intro u hu v hv heq; exact hinj hu hv (by simpa [hnt] using heq)
    · rw [hcore_eq]; intro v hv; rw [hnt]; exact hpos v hv
    · exact ⟨xp, (mem_pivots G').mpr ⟨hxp, hdxp, hNxp⟩⟩
    · left; intro v hv; rw [hcore_eq] at hv; rw [hNv v hv, hcn_eq v hv]

private theorem case_one_reduction (hconn : G.Connected)
    (hne_core : (core G).Nonempty)
    (hI : (counts G).card = (core G).card + 2)
    (hwin : ∀ S, Feasible G S → 2 * S.card < (counts G).card) :
    ∃ (G' : SimpleGraph α) (_ : DecidableRel G'.Adj),
      (∀ S, Feasible G' S → Feasible G S) ∧
      counts G' = counts G ∧
      (PetalCore G' ∨ EarCore G') := by
  classical
  obtain ⟨hge2, y0, hy0c, hy0t⟩ := saturated_core G hI
  have hinj : Set.InjOn G.numTrianglesAtVertex (core G) := by
    let Hi := (counts G).filter (fun t => 2 ≤ t)
    let Lo := (counts G).filter (fun t => ¬ 2 ≤ t)
    have hLo : Lo.card ≤ 2 := (card_le_card (show Lo ⊆ range 2 by simp [Lo, subset_iff])).trans
      (by rw [card_range])
    have hadd : Hi.card + Lo.card = (counts G).card := card_filter_add_card_filter_not ..
    have hHi_le : Hi.card ≤ ((core G).image G.numTrianglesAtVertex).card :=
      card_le_card (high_counts_subset G)
    have him_le : ((core G).image G.numTrianglesAtVertex).card ≤ (core G).card := card_image_le
    have heq_im : ((core G).image G.numTrianglesAtVertex).card = (core G).card := by omega
    exact card_image_iff.mp heq_im
  have hlow1 : ∀ u ∈ core G, ∀ v ∈ core G,
      G.numTrianglesAtVertex u < 2 → G.numTrianglesAtVertex v < 2 → u = v :=
    fun u hu _ _ htu _ => (Nat.not_lt.mpr (hge2 u hu) htu).elim
  let R : Finset α := core G ∪ lowTri G
  let P : α → α → Prop := fun u v => u ∈ R ∧ v ∈ R
  have hsym : ∀ u v, P u v → P v u := fun _ _ h => ⟨h.2, h.1⟩
  let G' := subGraph G P hsym
  have hkeep : ∀ t ∈ G.cliqueFinset 3, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → P u v :=
    fun t ht u hu v hv _ => ⟨triangle_subset_core_union_lowTri G ht hu,
      triangle_subset_core_union_lowTri G ht hv⟩
  have hcnt : counts G' = counts G := counts_subGraph_eq G hkeep
  have hnt (v : α) : G'.numTrianglesAtVertex v = G.numTrianglesAtVertex v :=
    numTriangles_subGraph_eq G hkeep v
  have hpair_bad (A B : Finset α) (hA : Feasible G A) (hB : Feasible G B)
      (hcard : (core G).card + 2 ≤ A.card + B.card) : False := by
    have h1 := hwin A hA; have h2 := hwin B hB; omega
  have hN_in (v : α) (hv : v ∈ R) : G'.neighborFinset v = G.neighborFinset v ∩ R := by
    ext z
    rw [G'.mem_neighborFinset]
    change (G.Adj v z ∧ P v z) ↔ _
    simp only [mem_inter, G.mem_neighborFinset, P]
    exact ⟨fun ⟨hvz, _, hzR⟩ => ⟨hvz, hzR⟩, fun ⟨hvz, hzR⟩ => ⟨hvz, hv, hzR⟩⟩
  have hcore_eq : core G' = core G := by
    ext v
    rw [mem_core, ← card_neighborFinset_eq_degree]
    constructor
    · intro hd
      by_contra hvc
      have hsub : G'.neighborFinset v ⊆ G.neighborFinset v := fun z hz =>
        (G.mem_neighborFinset v z).mpr ((G'.mem_neighborFinset v z).mp hz).1
      have hle := card_le_card hsub
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
      have := mt (mem_core G).mpr hvc
      rw [card_neighborFinset_eq_degree] at hd
      omega
    · intro hvc
      have htri_le : G'.numTrianglesAtVertex v ≤ (G'.neighborFinset v).card.choose 2 := by
        rw [card_neighborFinset_eq_degree]; exact triangles_le_degree G' v
      rw [hnt] at htri_le
      have h2 := hge2 v hvc
      by_contra! hlt
      interval_cases (G'.neighborFinset v).card <;> norm_num at htri_le <;> omega
  have hlowTri_eq : lowTri G' = lowTri G := by
    ext v; simp only [mem_lowTri, hcore_eq, hnt]
  have hcn_eq (v : α) (hv : v ∈ core G) : coreNeighbors G' v = coreNeighbors G v := by
    ext z
    simp only [coreNeighbors, mem_filter]
    rw [hcore_eq]
    change (z ∈ core G ∧ G.Adj v z ∧ P v z) ↔ _
    exact ⟨fun ⟨hzc, hvz, _⟩ => ⟨hzc, hvz⟩,
      fun ⟨hzc, hvz⟩ => ⟨hzc, hvz, mem_union_left _ hv, mem_union_left _ hzc⟩⟩
  by_cases hpet : ∃ y ∈ lowTri G, ∃ z ∉ core G, ∃ r ∈ core G,
      G.Adj y r ∧ G.Adj y z ∧ G.Adj r z
  · obtain ⟨y, hyL, z, hzc, r, hr, hyr, hyz, hrz⟩ := hpet
    have hyc : y ∉ core G := ((mem_lowTri G).mp hyL).1
    have hly : G.degree y ≤ 2 := by have := mt (mem_core G).mpr hyc; omega
    have hlz : G.degree z ≤ 2 := by have := mt (mem_core G).mpr hzc; omega
    have hNy : G.neighborFinset y = {r, z} := neighbors_of_degree_le_two G hly hyr hyz hrz.ne
    have hNz : G.neighborFinset z = {r, y} := neighbors_of_degree_le_two G hlz hrz.symm hyz.symm hyr.ne.symm
    have hzL : z ∈ lowTri G := (mem_lowTri G).mpr ⟨hzc, card_pos.mpr
      ⟨{z, r, y}, triangle_mem G hrz.symm hyz.symm hyr.symm⟩⟩
    have hlow_pair : lowTri G = {y, z} := by
      ext w
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hwL
        by_contra hne_yz
        push Not at hne_yz
        obtain ⟨hwy, hwz⟩ := hne_yz
        have hwc : w ∉ core G := ((mem_lowTri G).mp hwL).1
        obtain ⟨a, b, hwa, hwb, hab, hNw, _⟩ := lowTri_shape G hwL
        have hy_N : ∀ u, G.Adj y u → u = r ∨ u = z := fun u hu => by
          have := (G.mem_neighborFinset y u).mpr hu; rw [hNy] at this; simpa using this
        have kill_second_petal : ∀ {a' b' : α}, a' ∈ core G → b' ∉ core G →
            G.Adj w a' → G.Adj w b' → G.Adj a' b' → G.neighborFinset w = {a', b'} → False := by
          intro a' b' ha' hb' hwa' hwb' hab' hNw'
          have hb'y : b' ≠ y := by
            intro h; subst b'
            have : w ∈ ({r, z} : Finset α) := hNy ▸ (G.mem_neighborFinset y w).mpr hwb'.symm
            simp only [mem_insert, mem_singleton] at this
            exact this.elim (fun h => hwc (h ▸ hr)) hwz
          have hw_N : ∀ u, G.Adj w u → u = a' ∨ u = b' := fun u hu => by
            have := (G.mem_neighborFinset w u).mpr hu; rw [hNw'] at this; simpa using this
          obtain ⟨A, B, hA, hB, hdis, hun, _, _⟩ :=
            petal_partition_sides G hyc hzc hr hyr hyz hrz
          have hAB_card : A.card + B.card = (core G).card + 1 := by
            rw [← card_union_of_disjoint hdis, hun, card_insert_of_notMem hyc]
          have hw_not (S : Finset α) (hS : S ⊆ insert y (core G)) : w ∉ S := fun hm =>
            (mem_insert.mp (hS hm)).elim hwy hwc
          have hb_not (S : Finset α) (hS : S ⊆ insert y (core G)) : b' ∉ S := fun hm =>
            (mem_insert.mp (hS hm)).elim hb'y hb'
          have haAB : a' ∈ A ∪ B := hun ▸ mem_insert_of_mem ha'
          rcases mem_union.mp haAB with haA | haB
          · have haB : a' ∉ B := Finset.disjoint_left.mp hdis haA
            have hB' := feasible_insert_degree_two G hB haB
              (hb_not B (hun ▸ subset_union_right)) hwa' hwb' hab'.ne hw_N
            exact hpair_bad A (insert w B) hA hB' (by
              rw [card_insert_of_notMem (hw_not B (hun ▸ subset_union_right))]; omega)
          · have haA : a' ∉ A := Finset.disjoint_right.mp hdis haB
            have hA' := feasible_insert_degree_two G hA haA
              (hb_not A (hun ▸ subset_union_left)) hwa' hwb' hab'.ne hw_N
            exact hpair_bad (insert w A) B hA' hB (by
              rw [card_insert_of_notMem (hw_not A (hun ▸ subset_union_left))]; omega)
        by_cases ha : a ∈ core G
        · by_cases hb : b ∈ core G
          · obtain ⟨A, B, hA, hB, hdis, hun, _, _, _⟩ :=
              ear_partition_sides G hwc ha hb hwa hwb hab hlow1
            have hy_not (S : Finset α) (hS : S ⊆ insert w (core G)) : y ∉ S := fun hm =>
              (mem_insert.mp (hS hm)).elim (fun h => hwy h.symm) hyc
            have hz_not (S : Finset α) (hS : S ⊆ insert w (core G)) : z ∉ S := fun hm =>
              (mem_insert.mp (hS hm)).elim (fun h => hwz h.symm) hzc
            have hAB_card : A.card + B.card = (core G).card + 1 := by
              rw [← card_union_of_disjoint hdis, hun, card_insert_of_notMem hwc]
            have hrAB : r ∈ A ∪ B := hun ▸ mem_insert_of_mem hr
            rcases mem_union.mp hrAB with hrA | hrB
            · have hrB : r ∉ B := Finset.disjoint_left.mp hdis hrA
              have hB' := feasible_insert_degree_two G hB hrB
                (hz_not B (hun ▸ subset_union_right)) hyr hyz hrz.ne hy_N
              exact hpair_bad A (insert y B) hA hB' (by
                rw [card_insert_of_notMem (hy_not B (hun ▸ subset_union_right))]; omega)
            · have hrA : r ∉ A := Finset.disjoint_right.mp hdis hrB
              have hA' := feasible_insert_degree_two G hA hrA
                (hz_not A (hun ▸ subset_union_left)) hyr hyz hrz.ne hy_N
              exact hpair_bad (insert y A) B hA' hB (by
                rw [card_insert_of_notMem (hy_not A (hun ▸ subset_union_left))]; omega)
          · exact kill_second_petal ha hb hwa hwb hab hNw
        · by_cases hb : b ∈ core G
          · exact kill_second_petal hb ha hwb hwa hab.symm (hNw.trans (pair_comm _ _))
          · exact (lowTri_meets_core G hconn hne_core hwc hwa hwb hab).elim ha hb
      · rintro (rfl | rfl)
        · exact hyL
        · exact hzL
    refine ⟨G', inferInstance, fun S => feasible_of_subGraph G, hcnt, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hcnt, hcore_eq]; exact hI
    · rw [hcore_eq]; intro u hu v hv heq; exact hinj hu hv (by simpa [hnt] using heq)
    · rw [hcore_eq]; intro v hv; rw [hnt]; exact hge2 v hv
    · refine ⟨r, hcore_eq ▸ hr, y, z, hcore_eq ▸ hyc, hcore_eq ▸ hzc,
        ⟨hyr.symm, mem_union_left _ hr, mem_union_right _ hyL⟩,
        ⟨hrz, mem_union_left _ hr, mem_union_right _ hzL⟩,
        ⟨hyz, mem_union_right _ hyL, mem_union_right _ hzL⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hN_in y (mem_union_right _ hyL), hNy]
        ext u; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨And.left, fun h => ⟨h, h.elim (fun e => e ▸ mem_union_left _ hr)
          (fun e => e ▸ mem_union_right _ hzL)⟩⟩
      · rw [hN_in z (mem_union_right _ hzL), hNz]
        ext u; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨And.left, fun h => ⟨h, h.elim (fun e => e ▸ mem_union_left _ hr)
          (fun e => e ▸ mem_union_right _ hyL)⟩⟩
      · rw [hN_in r (mem_union_left _ hr), hcore_eq]
        ext u
        simp only [mem_sdiff, mem_inter, R, mem_union, hlow_pair, mem_insert, mem_singleton,
          G.mem_neighborFinset]
        constructor
        · rintro ⟨⟨_, huc | rfl | rfl⟩, hnc⟩
          · exact (hnc huc).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨hyr.symm, Or.inr (Or.inl rfl)⟩, hyc⟩
          · exact ⟨⟨hrz, Or.inr (Or.inr rfl)⟩, hzc⟩
      · intro v hv hvr
        rw [hcore_eq] at hv
        rw [hN_in v (mem_union_left _ hv), hcn_eq v hv]
        ext u
        simp only [mem_inter, R, mem_union, hlow_pair, mem_insert, mem_singleton,
          coreNeighbors, mem_filter, G.mem_neighborFinset]
        constructor
        · rintro ⟨hvu, huc | huy | huz⟩
          · exact ⟨huc, hvu⟩
          · have : v ∈ ({r, z} : Finset α) := hNy ▸ (G.mem_neighborFinset y v).mpr (huy ▸ hvu).symm
            simp only [mem_insert, mem_singleton] at this
            exact (this.elim hvr (fun e => hzc (e ▸ hv))).elim
          · have : v ∈ ({r, y} : Finset α) := hNz ▸ (G.mem_neighborFinset z v).mpr (huz ▸ hvu).symm
            simp only [mem_insert, mem_singleton] at this
            exact (this.elim hvr (fun e => hyc (e ▸ hv))).elim
        · rintro ⟨huc, hvu⟩; exact ⟨hvu, Or.inl huc⟩
      · rw [hlowTri_eq, hlow_pair]
  · push Not at hpet
    have hear_G : ∀ e ∈ lowTri G, ∃ p q, p ∈ core G ∧ q ∈ core G ∧
        G.Adj e p ∧ G.Adj e q ∧ G.Adj p q ∧ G.neighborFinset e = {p, q} := by
      intro e heL
      have hec : e ∉ core G := ((mem_lowTri G).mp heL).1
      obtain ⟨p, q, hep, heq, hpq, hNe, _⟩ := lowTri_shape G heL
      have hpc : p ∈ core G := by
        by_contra hnp
        have hqc : q ∈ core G := (lowTri_meets_core G hconn hne_core hec hep heq hpq).resolve_left hnp
        exact hpet e heL p hnp q hqc heq hep hpq.symm
      have hqc : q ∈ core G := by
        by_contra hnq
        exact hpet e heL q hnq p hpc hep heq hpq
      exact ⟨p, q, hpc, hqc, hep, heq, hpq, hNe⟩
    have hdist_G : ∀ e₁ ∈ lowTri G, ∀ e₂ ∈ lowTri G,
        G.neighborFinset e₁ = G.neighborFinset e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hNeq
      by_contra hne
      have he₁c : e₁ ∉ core G := ((mem_lowTri G).mp he₁).1
      have he₂c : e₂ ∉ core G := ((mem_lowTri G).mp he₂).1
      obtain ⟨p, q, hp, hq, he₁p, he₁q, hpq, hNe₁⟩ := hear_G e₁ he₁
      have hNe₂ : G.neighborFinset e₂ = {p, q} := hNeq.symm.trans hNe₁
      have he₂p : G.Adj e₂ p := (G.mem_neighborFinset e₂ p).mp (hNe₂ ▸ by simp)
      have he₂q : G.Adj e₂ q := (G.mem_neighborFinset e₂ q).mp (hNe₂ ▸ by simp)
      have he₂_N : ∀ u, G.Adj e₂ u → u = p ∨ u = q := fun u hu => by
        have := (G.mem_neighborFinset e₂ u).mpr hu; rw [hNe₂] at this; simpa using this
      obtain ⟨A, B, hA, hB, hdis, hun, _, hpB, hqB⟩ :=
        ear_partition_sides G he₁c hp hq he₁p he₁q hpq hlow1
      have hpA : p ∉ A := Finset.disjoint_right.mp hdis hpB
      have hqA : q ∉ A := Finset.disjoint_right.mp hdis hqB
      have he₂A : e₂ ∉ A := fun hm =>
        (mem_insert.mp (hun ▸ mem_union_left B hm)).elim (fun h => hne h.symm) he₂c
      have hA' := feasible_insert_degree_two G hA hpA hqA he₂p he₂q hpq.ne he₂_N
      have hAB_card : A.card + B.card = (core G).card + 1 := by
        rw [← card_union_of_disjoint hdis, hun, card_insert_of_notMem he₁c]
      exact hpair_bad (insert e₂ A) B hA' hB (by rw [card_insert_of_notMem he₂A]; omega)
    refine ⟨G', inferInstance, fun S => feasible_of_subGraph G, hcnt,
      Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hcnt, hcore_eq]; exact hI
    · rw [hcore_eq]; intro u hu v hv heq; exact hinj hu hv (by simpa [hnt] using heq)
    · rw [hcore_eq]; intro v hv; rw [hnt]; exact hge2 v hv
    · rw [hlowTri_eq]; exact ⟨y0, (mem_lowTri G).mpr ⟨hy0c, by omega⟩⟩
    · intro e heL
      rw [hlowTri_eq] at heL
      obtain ⟨p, q, hp, hq, hep, heq, hpq, hNe⟩ := hear_G e heL
      refine ⟨p, q, hcore_eq ▸ hp, hcore_eq ▸ hq,
        ⟨hep, mem_union_right _ heL, mem_union_left _ hp⟩,
        ⟨heq, mem_union_right _ heL, mem_union_left _ hq⟩,
        ⟨hpq, mem_union_left _ hp, mem_union_left _ hq⟩, ?_⟩
      rw [hN_in e (mem_union_right _ heL), hNe]
      ext u; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨And.left, fun h => ⟨h, h.elim (fun e' => e' ▸ mem_union_left _ hp)
        (fun e' => e' ▸ mem_union_left _ hq)⟩⟩
    · intro e₁ he₁ e₂ he₂ hNeq
      rw [hlowTri_eq] at he₁ he₂
      apply hdist_G e₁ he₁ e₂ he₂
      obtain ⟨p₁, q₁, hp₁, hq₁, _, _, _, hNe₁⟩ := hear_G e₁ he₁
      obtain ⟨p₂, q₂, hp₂, hq₂, _, _, _, hNe₂⟩ := hear_G e₂ he₂
      have h1 : G'.neighborFinset e₁ = G.neighborFinset e₁ := by
        rw [hN_in e₁ (mem_union_right _ he₁), hNe₁]
        ext u; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨And.left, fun h => ⟨h, h.elim (fun e' => e' ▸ mem_union_left _ hp₁)
          (fun e' => e' ▸ mem_union_left _ hq₁)⟩⟩
      have h2 : G'.neighborFinset e₂ = G.neighborFinset e₂ := by
        rw [hN_in e₂ (mem_union_right _ he₂), hNe₂]
        ext u; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨And.left, fun h => ⟨h, h.elim (fun e' => e' ▸ mem_union_left _ hp₂)
          (fun e' => e' ▸ mem_union_left _ hq₂)⟩⟩
      rwa [← h1, ← h2]
    · intro v hv
      rw [hcore_eq] at hv
      rw [hN_in v (mem_union_left _ hv), hcore_eq, hlowTri_eq]
      ext u
      simp only [mem_sdiff, mem_inter, R, mem_union, mem_filter, G.mem_neighborFinset]
      change ((G.Adj v u ∧ (u ∈ core G ∨ u ∈ lowTri G)) ∧ u ∉ core G) ↔
        (u ∈ lowTri G ∧ G.Adj v u ∧ P v u)
      constructor
      · rintro ⟨⟨hvu, huc | huL⟩, hnc⟩
        · exact (hnc huc).elim
        · exact ⟨huL, hvu, mem_union_left _ hv, mem_union_right _ huL⟩
      · rintro ⟨huL, hvu, _, _⟩
        exact ⟨⟨hvu, Or.inr huL⟩, ((mem_lowTri G).mp huL).1⟩

/-- Master structural reduction for any odd `h = (counts G).card ≥ 9`:
either `G` already has a feasible set `S` with `h ≤ 2 * S.card`, OR there exists a pruned
subgraph `G'` (preserving `counts`, `Feasible` reflects to `G`) satisfying one of `CaseIICore`,
`PetalCore`, or `EarCore`. -/
theorem odd_case_reduction (hconn : G.Connected) (hge9 : 9 ≤ (counts G).card) :
    (∃ S, Feasible G S ∧ (counts G).card ≤ 2 * S.card) ∨
    (∃ (G' : SimpleGraph α) (_ : DecidableRel G'.Adj),
      (∀ S, Feasible G' S → Feasible G S) ∧
      counts G' = counts G ∧
      (CaseIICore G' ∨ PetalCore G' ∨ EarCore G')) := by
  classical
  by_cases hwin : ∃ S, Feasible G S ∧ (counts G).card ≤ 2 * S.card
  · exact Or.inl hwin
  push Not at hwin
  right
  obtain ⟨Scut, hScut, hScard⟩ := core_cut G
  have hlt_cut := hwin Scut hScut
  have hle2 := count_le_core_add_two G
  have hne_core : (core G).Nonempty := card_pos.mp (by omega)
  have hcases : (counts G).card = (core G).card + 1 ∨ (counts G).card = (core G).card + 2 := by
    omega
  rcases hcases with hII | hI
  · obtain ⟨G', hdec, hfeas, hcnt, hcore⟩ := case_two_reduction G hconn hne_core hII hwin
    exact ⟨G', hdec, hfeas, hcnt, Or.inl hcore⟩
  · obtain ⟨G', hdec, hfeas, hcnt, hcore⟩ := case_one_reduction G hconn hne_core hI hwin
    exact ⟨G', hdec, hfeas, hcnt, Or.inr hcore⟩

end WrittenOnTheWallII.GraphConjecture384b
