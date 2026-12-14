module

public import Wowii384b.Reduction

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-! ### 1. Combinatorial Ear Caps (Endpoint, `u=2 q=1`, `q=0` Exceptional) -/

/-- Endpoint cap for an ear `e` on `{x, y} ⊆ core G`: separating `y` from `coreNeighbors G x`
gives `|coreTri x| ≤ C(d(x) - 1, 2) + |N_H(x) ∩ N_H(y)|`. -/
theorem ear_endpoint_cap {x y : α} (hy : y ∈ coreNeighbors G x) :
    (coreTri G x).card ≤
      ((coreNeighbors G x).card - 1).choose 2 +
        (coreNeighbors G x ∩ coreNeighbors G y).card := by
  classical
  let T₀ := (coreTri G x).filter (fun s => y ∉ s)
  let T₁ := (coreTri G x).filter (fun s => y ∈ s)
  have hsum : T₁.card + T₀.card = (coreTri G x).card := card_filter_add_card_filter_not ..
  have hT0 : T₀.card ≤ ((coreNeighbors G x).erase y).card.choose 2 := by
    refine triangle_family_le_choose G (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).1) ?_
    intro s hs w hw
    obtain ⟨hct, hny⟩ := mem_filter.mp hs
    obtain ⟨ht, hsub⟩ := mem_filter.mp hct
    obtain ⟨hcl, hxs⟩ := (mem_trianglesThrough G).mp ht
    have hws : w ∈ s := mem_of_mem_erase hw
    have hwy : w ≠ y := fun h => hny (h ▸ hws)
    exact mem_erase.mpr ⟨hwy, mem_filter.mpr ⟨hsub hws, hcl.isClique hxs hws (ne_of_mem_erase hw).symm⟩⟩
  rw [card_erase_of_mem hy] at hT0
  have hT1 : T₁.card ≤ (coreNeighbors G x ∩ coreNeighbors G y).card := by
    have hxy : G.Adj x y := (mem_filter.mp hy).2
    have hex : ∀ s ∈ T₁, ∃ w ∈ coreNeighbors G x ∩ coreNeighbors G y, s = {x, y, w} := by
      intro s hs
      obtain ⟨hct, hys⟩ := mem_filter.mp hs
      obtain ⟨ht, hsub⟩ := mem_filter.mp hct
      obtain ⟨hcl, hxs⟩ := (mem_trianglesThrough G).mp ht
      have hy' : y ∈ s.erase x := mem_erase.mpr ⟨hxy.ne.symm, hys⟩
      have h1 : ((s.erase x).erase y).card = 1 := by
        rw [card_erase_of_mem hy', card_erase_of_mem hxs, hcl.card_eq]
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hwm : w ∈ (s.erase x).erase y := hw.symm ▸ mem_singleton_self _
      have hwy : w ≠ y := ne_of_mem_erase hwm
      have hwx : w ≠ x := ne_of_mem_erase (mem_of_mem_erase hwm)
      have hws : w ∈ s := mem_of_mem_erase (mem_of_mem_erase hwm)
      refine ⟨w, mem_inter.mpr ⟨mem_filter.mpr ⟨hsub hws, hcl.isClique hxs hws hwx.symm⟩,
        mem_filter.mpr ⟨hsub hws, hcl.isClique hys hws hwy.symm⟩⟩, ?_⟩
      rw [← insert_erase hxs, ← insert_erase hy', hw]
    let _ : Nonempty α := ⟨x⟩
    choose! f hf hfeq using hex
    apply card_le_card_of_injOn f (fun s hs => hf s hs)
    intro s₁ hs₁ s₂ hs₂ heq
    rw [hfeq s₁ hs₁, hfeq s₂ hs₂, heq]
  omega

/-- Helper: every triangle in `coreTri G v` maps injectively to a 2-subset of `coreNeighbors G v`
whose two elements are adjacent. -/
theorem coreTri_image_subset_adjPairs (v : α) :
    (coreTri G v).card = ((coreTri G v).image (fun s => s.erase v)).card ∧
    (coreTri G v).image (fun s => s.erase v) ⊆ (coreNeighbors G v).powersetCard 2 ∧
    ∀ p ∈ (coreTri G v).image (fun s => s.erase v),
      ∀ a ∈ p, ∀ b ∈ p, a ≠ b → G.Adj a b := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · symm
    apply card_image_of_injOn
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := ((mem_trianglesThrough G).mp (mem_filter.mp hs₁).1).2
    have h2 := ((mem_trianglesThrough G).mp (mem_filter.mp hs₂).1).2
    change s₁.erase v = s₂.erase v at heq
    rw [← insert_erase h1, ← insert_erase h2, heq]
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    obtain ⟨ht, hsub⟩ := mem_filter.mp hs
    obtain ⟨hcl, hvs⟩ := (mem_trianglesThrough G).mp ht
    refine mem_powersetCard.mpr ⟨fun w hw => mem_filter.mpr ⟨hsub (mem_of_mem_erase hw),
      hcl.isClique hvs (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm⟩, ?_⟩
    rw [card_erase_of_mem hvs, hcl.card_eq]
  · intro p hp a ha b hb hab
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    have hcl := ((mem_trianglesThrough G).mp (mem_filter.mp hs).1).1
    exact hcl.isClique (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab

/-- `u = 2, q = 1` cap: if `v` sees both `x, y` and `v` is their unique common core neighbor,
then `|coreTri v| ≤ C(d - 1, 2) + 1`. -/
theorem ear_u2_q1_cap {v x y : α} (hv : v ∈ core G)
    (hx : x ∈ coreNeighbors G v) (hy : y ∈ coreNeighbors G v) (hxy : x ≠ y)
    (hq1 : (coreNeighbors G x ∩ coreNeighbors G y).card = 1) :
    (coreTri G v).card ≤ ((coreNeighbors G v).card - 1).choose 2 + 1 := by
  classical
  let N := coreNeighbors G v
  have hv_mem : v ∈ coreNeighbors G x ∩ coreNeighbors G y :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨hv, (mem_filter.mp hx).2.symm⟩,
      mem_filter.mpr ⟨hv, (mem_filter.mp hy).2.symm⟩⟩
  have hq_eq : coreNeighbors G x ∩ coreNeighbors G y = {v} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv_mem) ?_).symm
    rw [hq1, card_singleton]
  have hxN : x ∈ N := hx
  have hyN : y ∈ N := hy
  let R := N \ {x, y}
  have hR_card : R.card = N.card - 2 := by
    have hsub : ({x, y} : Finset α) ⊆ N := by simp [insert_subset_iff, hxN, hyN]
    rw [card_sdiff_of_subset hsub, card_pair hxy]
  -- Map each `w ∈ R` to a non-adjacent pair `{x, w}` or `{y, w}` in `N.powersetCard 2`.
  let miss (w : α) : Finset α := if G.Adj x w then {y, w} else {x, w}
  have hmiss_sub : R.image miss ⊆ N.powersetCard 2 := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
    obtain ⟨hwN, hwn⟩ := mem_sdiff.mp hw
    have hwx : w ≠ x := fun e => hwn (by simp [e])
    have hwy : w ≠ y := fun e => hwn (by simp [e])
    dsimp only [miss]
    split_ifs
    · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hyN, hwN], card_pair hwy.symm⟩
    · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hxN, hwN], card_pair hwx.symm⟩
  have hmiss_inj : Set.InjOn miss R := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1n := (mem_sdiff.mp hw₁).2
    have h2n := (mem_sdiff.mp hw₂).2
    have h1_mem : w₁ ∈ miss w₂ := heq ▸ (by dsimp [miss]; split_ifs <;> simp)
    dsimp only [miss] at h1_mem
    split_ifs at h1_mem <;> simp only [mem_insert, mem_singleton] at h1_mem
    · exact h1_mem.resolve_left (fun e => h1n (by simp [e]))
    · exact h1_mem.resolve_left (fun e => h1n (by simp [e]))
  obtain ⟨hTcard, hTsub, hTadj⟩ := coreTri_image_subset_adjPairs G v
  have hdisj : Disjoint ((coreTri G v).image (fun s => s.erase v)) (R.image miss) := by
    rw [Finset.disjoint_left]
    intro p hpT hpM
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hpM
    obtain ⟨hwN, hwn⟩ := mem_sdiff.mp hw
    have hwc : w ∈ core G := (mem_filter.mp hwN).1
    have hwv : w ≠ v := ((mem_filter.mp hwN).2).ne.symm
    have hwx : w ≠ x := fun e => hwn (by simp [e])
    have hwy : w ≠ y := fun e => hwn (by simp [e])
    dsimp only [miss] at hpT
    split_ifs at hpT with hxw
    · have hyw : G.Adj y w := hTadj _ hpT y (by simp) w (by simp) hwy.symm
      have hw_in : w ∈ ({v} : Finset α) := hq_eq ▸ mem_inter.mpr
        ⟨mem_filter.mpr ⟨hwc, hxw⟩, mem_filter.mpr ⟨hwc, hyw⟩⟩
      exact hwv (mem_singleton.mp hw_in)
    · exact hxw (hTadj _ hpT x (by simp) w (by simp) hwx.symm)
  have hle : ((coreTri G v).image (fun s => s.erase v) ∪ R.image miss).card ≤
      (N.powersetCard 2).card := card_le_card (union_subset hTsub hmiss_sub)
  rw [card_union_of_disjoint hdisj, ← hTcard, card_image_of_injOn hmiss_inj, hR_card,
    card_powersetCard] at hle
  have hN2 : 2 ≤ N.card := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have hch : N.card.choose 2 = (N.card - 1).choose 2 + (N.card - 1) := by
    cases h : N.card with
    | zero => omega
    | succ k =>
      have hk : k + 1 - 1 = k := by omega
      rw [hk, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hNcard : N.card = (coreNeighbors G v).card := rfl
  rw [hNcard] at hch hle hN2
  omega

/-- `q = 0, u = 1` exceptional cap: if `v` sees `x` and belongs to EVERY core triangle at `x`,
then `|coreTri v| ≤ C(d - 1, 2) + 1`. -/
theorem ear_exceptional_q0_cap {v x : α} (hx : x ∈ coreNeighbors G v)
    (hexc : ∀ s ∈ coreTri G x, v ∈ s) :
    (coreTri G v).card ≤ ((coreNeighbors G v).card - 1).choose 2 + 1 := by
  classical
  let N := coreNeighbors G v
  let N' := N.erase x
  let W := N'.filter (G.Adj x)
  let T₁ := (coreTri G v).filter (fun s => x ∈ s)
  let T₀ := (coreTri G v).filter (fun s => x ∉ s)
  have hsum : T₁.card + T₀.card = (coreTri G v).card := card_filter_add_card_filter_not ..
  have hvx : G.Adj v x := (mem_filter.mp hx).2
  -- Triangles through `v` containing `x` inject into `W`.
  have hT1 : T₁.card ≤ W.card := by
    have hex : ∀ s ∈ T₁, ∃ w ∈ W, s = {v, x, w} := by
      intro s hs
      obtain ⟨hct, hxs⟩ := mem_filter.mp hs
      obtain ⟨ht, hsub⟩ := mem_filter.mp hct
      obtain ⟨hcl, hvs⟩ := (mem_trianglesThrough G).mp ht
      have hx' : x ∈ s.erase v := mem_erase.mpr ⟨hvx.ne.symm, hxs⟩
      have h1 : ((s.erase v).erase x).card = 1 := by
        rw [card_erase_of_mem hx', card_erase_of_mem hvs, hcl.card_eq]
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hwm : w ∈ (s.erase v).erase x := hw.symm ▸ mem_singleton_self _
      have hwx : w ≠ x := ne_of_mem_erase hwm
      have hwv : w ≠ v := ne_of_mem_erase (mem_of_mem_erase hwm)
      have hws : w ∈ s := mem_of_mem_erase (mem_of_mem_erase hwm)
      refine ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨hwx, mem_filter.mpr ⟨hsub hws,
        hcl.isClique hvs hws hwv.symm⟩⟩, hcl.isClique hxs hws hwx.symm⟩, ?_⟩
      rw [← insert_erase hvs, ← insert_erase hx', hw]
    let _ : Nonempty α := ⟨v⟩
    choose! f hf hfeq using hex
    apply card_le_card_of_injOn f (fun s hs => hf s hs)
    intro s₁ hs₁ s₂ hs₂ heq
    rw [hfeq s₁ hs₁, hfeq s₂ hs₂, heq]
  -- Triangles through `v` avoiding `x` give 2-subsets of `N'` disjoint from `W.powersetCard 2`.
  have hT0_inj : T₀.card = (T₀.image (fun s => s.erase v)).card := by
    symm
    apply card_image_of_injOn
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp hs₁).1).1).2
    have h2 := ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp hs₂).1).1).2
    change s₁.erase v = s₂.erase v at heq
    rw [← insert_erase h1, ← insert_erase h2, heq]
  have hT0_sub : T₀.image (fun s => s.erase v) ⊆ N'.powersetCard 2 := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    obtain ⟨hct, hnx⟩ := mem_filter.mp hs
    obtain ⟨ht, hsub⟩ := mem_filter.mp hct
    obtain ⟨hcl, hvs⟩ := (mem_trianglesThrough G).mp ht
    refine mem_powersetCard.mpr ⟨fun w hw => mem_erase.mpr ⟨fun e => hnx (e ▸ mem_of_mem_erase hw),
      mem_filter.mpr ⟨hsub (mem_of_mem_erase hw),
        hcl.isClique hvs (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm⟩⟩, ?_⟩
    rw [card_erase_of_mem hvs, hcl.card_eq]
  have hW_sub : W.powersetCard 2 ⊆ N'.powersetCard 2 := powersetCard_mono (filter_subset ..)
  have hdisj : Disjoint (T₀.image (fun s => s.erase v)) (W.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro p hpT hpW
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hpT
    obtain ⟨hct, _⟩ := mem_filter.mp hs
    obtain ⟨ht, _⟩ := mem_filter.mp hct
    obtain ⟨hcl, hvs⟩ := (mem_trianglesThrough G).mp ht
    obtain ⟨hsubW, hcard2⟩ := mem_powersetCard.mp hpW
    obtain ⟨a, b, hab, hpab⟩ := card_eq_two.mp hcard2
    have ha_er : a ∈ s.erase v := by rw [hpab]; simp
    have hb_er : b ∈ s.erase v := by rw [hpab]; simp
    have haW : a ∈ W := hsubW ha_er
    have hbW : b ∈ W := hsubW hb_er
    have ha_s : a ∈ s := mem_of_mem_erase ha_er
    have hb_s : b ∈ s := mem_of_mem_erase hb_er
    have hav : a ≠ v := ne_of_mem_erase ha_er
    have hbv : b ≠ v := ne_of_mem_erase hb_er
    have hxa : G.Adj x a := (mem_filter.mp haW).2
    have hxb : G.Adj x b := (mem_filter.mp hbW).2
    have hab_adj : G.Adj a b := hcl.isClique ha_s hb_s hab
    have hxc : x ∈ core G := (mem_filter.mp hx).1
    have hac : a ∈ core G := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp haW).1)).1
    have hbc : b ∈ core G := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hbW).1)).1
    have htri_x : {x, a, b} ∈ coreTri G x := mem_filter.mpr ⟨triangle_mem G hxa hxb hab_adj, by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption⟩
    have hv_in : v ∈ ({x, a, b} : Finset α) := hexc _ htri_x
    simp only [mem_insert, mem_singleton] at hv_in
    rcases hv_in with h | h | h
    · exact hvx.ne h
    · exact hav h.symm
    · exact hbv h.symm
  have hle : (T₀.image (fun s => s.erase v) ∪ W.powersetCard 2).card ≤ (N'.powersetCard 2).card :=
    card_le_card (union_subset hT0_sub hW_sub)
  rw [card_union_of_disjoint hdisj, ← hT0_inj, card_powersetCard, card_powersetCard,
    card_erase_of_mem hx] at hle
  -- And `z ≤ z.choose 2 + 1` for every natural number `z`.
  have hz_le : ∀ n : ℕ, n ≤ n.choose 2 + 1 := fun n => by
    rcases n with _ | _ | k
    · decide
    · decide
    · rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hmul : (k + 1) * 2 ≤ (k + 1 + 1) * (k + 1) := by nlinarith
      have hdiv : k + 1 ≤ (k + 1 + 1) * (k + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr hmul
      omega
  have := hz_le W.card
  omega

/-! ### 2. Universal Ear Doubling Cut -/

/-- Universal doubling cut for an `EarCore` with ear `e` on `{x, y}` and candidate `v ∈ core G`
with no `B_3` pivot neighbor. Any minimal cut of `W = (core G).erase v` pinned on `P ⊆ W` with
`c x = c y = false`, at least 2 neighbors of `v` on each side, and `OutsideSupport` for every
pinned vertex yields two feasible sets whose sizes sum to `(core G).card + 2`. -/
theorem ear_doubling_cut {e x y v : α}
    (he : e ∉ core G) (hv : v ∈ core G) (hvx : v ≠ x) (hvy : v ≠ y)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : x ≠ y)
    (heN : G.neighborFinset e = {x, y})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    {P : Finset α} {c : α → Bool}
    (hc : MinimalCut G ((core G).erase v) P c)
    (hcx : c x = false) (hcy : c y = false)
    (hv0 : 2 ≤ ((side ((core G).erase v) c false).filter (G.Adj v)).card)
    (hv1 : 2 ≤ ((side ((core G).erase v) c true).filter (G.Adj v)).card)
    (hpin : ∀ w ∈ P, OutsideSupport G w (insert v (side ((core G).erase v) c (c w)))) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
  let W := (core G).erase v
  have hWD : Disjoint W {v} := by simp [W]
  have hWu : W ∪ {v} = core G := by rw [union_singleton, insert_erase hv]
  have hfeas (b : Bool) : Feasible G (insert v (side W c b)) := by
    intro w hw
    rcases mem_insert.mp hw with hwv | hwS
    · subst w
      have hside : 2 ≤ ((side W c (!b)).filter (G.Adj v)).card := by
        cases b; exact hv1; exact hv0
      obtain ⟨a, ha, z, hz, haz⟩ := one_lt_card.mp (show 1 < ((side W c (!b)).filter (G.Adj v)).card by omega)
      have haS : a ∉ insert v (side W c b) := by
        intro hm
        rcases mem_insert.mp hm with hav | hm
        · exact ((mem_filter.mp ha).2).ne hav.symm
        · have e1 := (mem_filter.mp (mem_filter.mp ha).1).2
          have e2 := (mem_filter.mp hm).2
          cases b <;> simp [e2] at e1
      have hzS : z ∉ insert v (side W c b) := by
        intro hm
        rcases mem_insert.mp hm with hzv | hm
        · exact ((mem_filter.mp hz).2).ne hzv.symm
        · have e1 := (mem_filter.mp (mem_filter.mp hz).1).2
          have e2 := (mem_filter.mp hm).2
          cases b <;> simp [e2] at e1
      exact ⟨a, z, (mem_filter.mp ha).2, (mem_filter.mp hz).2, haz, haS, hzS⟩
    · obtain ⟨hwW, hwb⟩ := mem_filter.mp hwS
      by_cases hwP : w ∈ P
      · have h := hpin w hwP
        rw [hwb] at h
        exact h
      · have hwc : w ∈ core G := mem_of_mem_erase hwW
        have hdeg_w := (mem_core G).mp hwc
        have hcnt := cut_neighbor_count G w W {v} hWD
        rw [hWu] at hcnt
        have hdeg3 : 3 ≤ (W.filter (G.Adj w)).card +
            2 * (G.neighborFinset w \ (W ∪ {v})).card := by
          rw [hWu]
          by_cases hvw : G.Adj v w
          · have h1 : ({v} : Finset α).filter (G.Adj w) = {v} := by simp [hvw.symm]
            rw [h1, card_singleton] at hcnt
            by_cases hd3 : G.degree w = 3
            · have hext : 0 < (G.neighborFinset w \ core G).card := by
                by_contra! h0
                have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega :
                  (G.neighborFinset w \ core G).card = 0))
                have hcn : coreNeighbors G w = G.neighborFinset w := by
                  ext z; simp only [coreNeighbors, mem_filter, G.mem_neighborFinset]
                  exact ⟨And.right, fun hz => ⟨hsub ((G.mem_neighborFinset w z).mpr hz), hz⟩⟩
                exact hnopiv w (mem_filter.mpr ⟨hwc, hvw⟩)
                  ((mem_pivots G).mpr ⟨hwc, hd3, hcn⟩)
              omega
            · omega
          · have h0 : ({v} : Finset α).filter (G.Adj w) = ∅ := by simp [G.adj_comm, hvw]
            rw [h0, card_empty] at hcnt
            omega
        simpa only [union_singleton] using cut_free_support G hc hwW hwP hWD hwb hdeg3
  have hx_not : x ∉ insert v (side W c true) := by
    intro hm
    rcases mem_insert.mp hm with h | hm
    · exact hvx h.symm
    · exact Bool.noConfusion (hcx.symm.trans (mem_filter.mp hm).2)
  have hy_not : y ∉ insert v (side W c true) := by
    intro hm
    rcases mem_insert.mp hm with h | hm
    · exact hvy h.symm
    · exact Bool.noConfusion (hcy.symm.trans (mem_filter.mp hm).2)
  have he_not : e ∉ insert v (side W c true) := by
    intro hm
    rcases mem_insert.mp hm with rfl | hm
    · exact he hv
    · exact he (mem_of_mem_erase (mem_filter.mp hm).1)
  have he_N : ∀ u, G.Adj e u → u = x ∨ u = y := fun u hu => by
    have := (G.mem_neighborFinset e u).mpr hu; rw [heN] at this; simpa using this
  have hB : Feasible G (insert e (insert v (side W c true))) :=
    feasible_insert_degree_two G (hfeas true) hx_not hy_not hex hey hxy he_N
  refine ⟨insert v (side W c false), insert e (insert v (side W c true)), hfeas false, hB, ?_⟩
  have hv_not (b : Bool) : v ∉ side W c b := fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
  rw [card_insert_of_notMem he_not, card_insert_of_notMem (hv_not false),
    card_insert_of_notMem (hv_not true)]
  have hsumW : (side W c false).card + (side W c true).card = W.card := by
    have ht : side W c true = W.filter (fun z => ¬ c z = false) := by ext z; simp [side]
    rw [ht, side, card_filter_add_card_filter_not]
  have hWcard : W.card = (core G).card - 1 := card_erase_of_mem hv
  have hpos : 0 < (core G).card := card_pos.mpr ⟨v, hv⟩
  omega

/-- Convenient wrapper for `ear_doubling_cut` when pins are partitioned into disjoint `P₀` (`false`)
and `Q₀` (`true`) inside `(core G).erase v` with `x, y ∈ P₀`. -/
theorem ear_doubling_PQ {e x y v : α}
    (he : e ∉ core G) (hv : v ∈ core G) (hvx : v ≠ x) (hvy : v ≠ y)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : x ≠ y)
    (heN : G.neighborFinset e = {x, y})
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    {P₀ Q₀ : Finset α} (hP : P₀ ⊆ (core G).erase v) (hQ : Q₀ ⊆ (core G).erase v)
    (hPQ : Disjoint P₀ Q₀) (hxP : x ∈ P₀) (hyP : y ∈ P₀)
    (hvP : 2 ≤ (P₀.filter (G.Adj v)).card) (hvQ : 2 ≤ (Q₀.filter (G.Adj v)).card)
    (hsupP : ∀ w ∈ P₀, ∃ a b, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧
      (a ∈ Q₀ ∨ a ∉ core G) ∧ (b ∈ Q₀ ∨ b ∉ core G))
    (hsupQ : ∀ w ∈ Q₀, ∃ a b, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧
      (a ∈ P₀ ∨ a ∉ core G) ∧ (b ∈ P₀ ∨ b ∉ core G)) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
  classical
  let W := (core G).erase v
  obtain ⟨c, hce, hc⟩ := exists_minimalCut G W (P₀ ∪ Q₀) (fun w => decide (w ∈ Q₀))
  have hcP (w : α) (hw : w ∈ P₀) : c w = false := by
    have hnq : w ∉ Q₀ := Finset.disjoint_left.mp hPQ hw
    simpa [hnq] using hce w (mem_union_left Q₀ hw)
  have hcQ (w : α) (hw : w ∈ Q₀) : c w = true := by
    simpa [hw] using hce w (mem_union_right P₀ hw)
  have hP_sub_s : P₀ ⊆ side W c false := fun w hw => mem_filter.mpr ⟨hP hw, hcP w hw⟩
  have hQ_sub_s : Q₀ ⊆ side W c true := fun w hw => mem_filter.mpr ⟨hQ hw, hcQ w hw⟩
  have hnot_side (b : Bool) (a : α) (ha : (if b then a ∈ P₀ else a ∈ Q₀) ∨ a ∉ core G) :
      a ∉ insert v (side W c b) := by
    intro hm
    rcases mem_insert.mp hm with rfl | hm
    · rcases ha with h | h
      · cases b
        · exact (mem_erase.mp (hQ h)).1 rfl
        · exact (mem_erase.mp (hP h)).1 rfl
      · exact h hv
    · obtain ⟨hwW, hcb⟩ := mem_filter.mp hm
      rcases ha with h | h
      · cases b
        · exact Bool.noConfusion ((hcQ a h).symm.trans hcb)
        · exact Bool.noConfusion ((hcP a h).symm.trans hcb)
      · exact h (mem_of_mem_erase hwW)
  refine ear_doubling_cut G he hv hvx hvy hex hey hxy heN hnopiv hc
    (hcP x hxP) (hcP y hyP)
    (hvP.trans (card_le_card (filter_subset_filter _ hP_sub_s)))
    (hvQ.trans (card_le_card (filter_subset_filter _ hQ_sub_s))) ?_
  intro w hw
  rcases mem_union.mp hw with hwP | hwQ
  · rw [hcP w hwP]
    obtain ⟨a, b, ha, hb, hab, h1, h2⟩ := hsupP w hwP
    exact ⟨a, b, ha, hb, hab, hnot_side false a h1, hnot_side false b h2⟩
  · rw [hcQ w hwQ]
    obtain ⟨a, b, ha, hb, hab, h1, h2⟩ := hsupQ w hwQ
    exact ⟨a, b, ha, hb, hab, hnot_side true a h1, hnot_side true b h2⟩

/-! ### 3. `u = 2, q = 3` Cap (`L(d - 1) + 2`) -/

omit [Fintype α] [DecidableRel G.Adj] in
/-- Helper: given an even-length cycle `C` in a merged graph `H_M` on `insert x F` where `x`
merges a set `M ⊆ core G \ {v}` (e.g., `{x, y}`), if `C` avoids `x` then `C` is an even cycle
in `F`, and if `C` passes through `x` then `C` yields an odd-order simple path `R` in `F` of
length `2k ≥ 2` (`≥ 3` vertices) whose endpoints each have a neighbor in `M`. -/
private theorem lift_merged_even_cycle {M F : Finset α} {rep : α}
    (hrep : rep ∉ F)
    (HM : SimpleGraph α)
    (hHM_adj : ∀ a b, HM.Adj a b ↔
      (a ∈ F ∧ b ∈ F ∧ G.Adj a b) ∨
      (a = rep ∧ b ∈ F ∧ ∃ m ∈ M, G.Adj m b) ∨
      (b = rep ∧ a ∈ F ∧ ∃ m ∈ M, G.Adj m a))
    {s : α} (C : HM.Walk s s) (hC : C.IsCycle) (hCeven : Even C.length)
    (hCsub : ∀ w ∈ C.support, w ∈ insert rep F) :
    (∃ (P₁ Q₁ : Finset α), P₁ ⊆ F ∧ Q₁ ⊆ F ∧ Disjoint P₁ Q₁ ∧
      2 ≤ P₁.card ∧ 2 ≤ Q₁.card ∧
      (∀ w ∈ P₁, ∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj w a ∧ G.Adj w b) ∧
      (∀ w ∈ Q₁, ∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj w a ∧ G.Adj w b)) ∨
    (∃ (P₁ Q₁ : Finset α), P₁ ⊆ F ∧ Q₁ ⊆ F ∧ Disjoint P₁ Q₁ ∧
      2 ≤ Q₁.card ∧
      (∀ w ∈ P₁, ∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj w a ∧ G.Adj w b) ∧
      (∀ w ∈ Q₁, (∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj w a ∧ G.Adj w b) ∨
        (∃ a ∈ P₁, ∃ m ∈ M, G.Adj w a ∧ G.Adj w m))) := by
  classical
  have hlen4 : 4 ≤ C.length := by
    have h3 := hC.three_le_length
    rw [Nat.even_iff] at hCeven; omega
  have hinj {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
      (heq : C.getVert i = C.getVert j) : i = j :=
    hC.getVert_injOn' (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) heq
  by_cases hrep_in : rep ∈ C.support
  · -- Rotate `C` to start at `rep`: use `C.rotate hrep_in`!
    let C' := C.rotate rep hrep_in
    have hC' : C'.IsCycle := hC.rotate hrep_in
    have hC'len : C'.length = C.length := Walk.length_rotate C rep hrep_in
    have hC'even : Even C'.length := hC'len ▸ hCeven
    have hC'4 : 4 ≤ C'.length := hC'len ▸ hlen4
    have hinj' {i j : ℕ} (hi : i < C'.length) (hj : j < C'.length)
        (heq : C'.getVert i = C'.getVert j) : i = j :=
      hC'.getVert_injOn' (show i ≤ C'.length - 1 by omega) (show j ≤ C'.length - 1 by omega) heq
    have hnot_rep (i : ℕ) (hi0 : 0 < i) (hiL : i < C'.length) : C'.getVert i ≠ rep := fun h => by
      have := hinj' (i := i) (j := 0) hiL (by omega) (by simpa using h)
      omega
    have hmemF (i : ℕ) (hi0 : 0 < i) (hiL : i < C'.length) : C'.getVert i ∈ F := by
      have hm : C'.getVert i ∈ C.support :=
        (Walk.mem_support_rotate_iff C rep hrep_in).mp (C'.getVert_mem_support i)
      exact (mem_insert.mp (hCsub _ hm)).resolve_left (hnot_rep i hi0 hiL)
    -- Put odd indices `1, 3, ..., C'.length - 1` into `Q₁` and even indices `2, 4, ..., C'.length - 2` into `P₁`!
    let Q₁ := ((range C'.length).filter (fun i => i % 2 = 1)).image C'.getVert
    let P₁ := ((range C'.length).filter (fun i => 0 < i ∧ i % 2 = 0)).image C'.getVert
    have hQsub : Q₁ ⊆ F := by
      intro w hw; obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      obtain ⟨hir, hp⟩ := mem_filter.mp hi
      exact hmemF i (by omega) (mem_range.mp hir)
    have hPsub : P₁ ⊆ F := by
      intro w hw; obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      obtain ⟨hir, hp⟩ := mem_filter.mp hi
      exact hmemF i hp.1 (mem_range.mp hir)
    have hPQ : Disjoint P₁ Q₁ := by
      rw [Finset.disjoint_left]
      intro w hwP hwQ
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hwP
      obtain ⟨j, hj, heq⟩ := mem_image.mp hwQ
      have h1 := mem_filter.mp hi; have h2 := mem_filter.mp hj
      have := hinj' (mem_range.mp h2.1) (mem_range.mp h1.1) heq
      omega
    have hQ2 : 2 ≤ Q₁.card := one_lt_card.mpr ⟨C'.getVert 1,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      C'.getVert 3, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      fun e => by have := hinj' (i := 1) (j := 3) (by omega) (by omega) e; omega⟩
    have hadj_G (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < C'.length) :
        G.Adj (C'.getVert i) (C'.getVert (i + 1)) := by
      have ha := (hHM_adj _ _).mp (C'.adj_getVert_succ (i := i) (by omega))
      rcases ha with ⟨_, _, hG⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
      · exact hG
      · exact (hnot_rep i hi0 (by omega) h1).elim
      · exact (hnot_rep (i + 1) (by omega) hi1 h2).elim
    right
    refine ⟨P₁, Q₁, hPsub, hQsub, hPQ, hQ2, ?_, ?_⟩
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      obtain ⟨hir, hi0, hip⟩ := mem_filter.mp hi
      have hiL := mem_range.mp hir
      have hi_le : i + 1 < C'.length := by rw [Nat.even_iff] at hC'even; omega
      refine ⟨C'.getVert (i - 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩),
        C'.getVert (i + 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi_le, by omega⟩),
        fun e => by have := hinj' (by omega) hi_le e; omega, ?_, hadj_G i hi0 hi_le⟩
      have h1 := hadj_G (i - 1) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1
      exact h1.symm
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      obtain ⟨hir, hip⟩ := mem_filter.mp hi
      have hiL := mem_range.mp hir
      by_cases hi1 : i = 1
      · subst i
        have h01 := (hHM_adj _ _).mp (C'.adj_getVert_succ (i := 0) (by omega))
        have hm : ∃ m ∈ M, G.Adj (C'.getVert 1) m := by
          simp only [Walk.getVert_zero] at h01
          rcases h01 with ⟨hrepF, _, _⟩ | ⟨_, _, m, hmM, hG⟩ | ⟨h1, _, _⟩
          · exact (hrep hrepF).elim
          · exact ⟨m, hmM, hG.symm⟩
          · exact (hnot_rep 1 (by omega) (by omega) h1).elim
        obtain ⟨m, hmM, hGm⟩ := hm
        exact Or.inr ⟨C'.getVert 2,
          mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, rfl⟩),
          m, hmM, hadj_G 1 (by omega) (by omega), hGm⟩
      · by_cases hiend : i = C'.length - 1
        · subst i
          have hend := (hHM_adj _ _).mp (C'.adj_getVert_succ (i := C'.length - 1) (by omega))
          have hlast : C'.getVert (C'.length - 1 + 1) = rep := by
            rw [show C'.length - 1 + 1 = C'.length by omega, Walk.getVert_length]
          rw [hlast] at hend
          have hm : ∃ m ∈ M, G.Adj (C'.getVert (C'.length - 1)) m := by
            rcases hend with ⟨_, hrepF, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, m, hmM, hG⟩
            · exact (hrep hrepF).elim
            · exact (hnot_rep (C'.length - 1) (by omega) (by omega) h1).elim
            · exact ⟨m, hmM, hG.symm⟩
          obtain ⟨m, hmM, hGm⟩ := hm
          have hprev := hadj_G (C'.length - 2) (by omega) (by omega)
          rw [show C'.length - 2 + 1 = C'.length - 1 by omega] at hprev
          exact Or.inr ⟨C'.getVert (C'.length - 2),
            mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by
              rw [Nat.even_iff] at hC'even; omega⟩),
            m, hmM, hprev.symm, hGm⟩
        · have hprev := hadj_G (i - 1) (by omega) (by omega)
          rw [show i - 1 + 1 = i by omega] at hprev
          exact Or.inl ⟨C'.getVert (i - 1),
            mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩),
            C'.getVert (i + 1),
            mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩),
            fun e => by have := hinj' (by omega) (by omega) e; omega,
            hprev.symm, hadj_G i (by omega) (by omega)⟩
  · -- `rep ∉ C.support`: `C` is a genuine even cycle inside `F`!
    left
    let P₁ := ((range C.length).filter (fun i => i % 2 = 0)).image C.getVert
    let Q₁ := ((range C.length).filter (fun i => i % 2 = 1)).image C.getVert
    have hmemF (i : ℕ) : C.getVert i ∈ F := by
      have hm := C.getVert_mem_support i
      exact (mem_insert.mp (hCsub _ hm)).resolve_left (fun e => hrep_in (e ▸ hm))
    have hPsub : P₁ ⊆ F := fun w hw => by obtain ⟨i, _, rfl⟩ := mem_image.mp hw; exact hmemF i
    have hQsub : Q₁ ⊆ F := fun w hw => by obtain ⟨i, _, rfl⟩ := mem_image.mp hw; exact hmemF i
    have hPQ : Disjoint P₁ Q₁ := by
      rw [Finset.disjoint_left]
      intro w hwP hwQ
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hwP
      obtain ⟨j, hj, heq⟩ := mem_image.mp hwQ
      have := hinj (mem_range.mp (mem_filter.mp hj).1) (mem_range.mp (mem_filter.mp hi).1) heq
      have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega
    have hP2 : 2 ≤ P₁.card := one_lt_card.mpr ⟨C.getVert 0,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      C.getVert 2, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      fun e => by have := hinj (i := 0) (j := 2) (by omega) (by omega) e; omega⟩
    have hQ2 : 2 ≤ Q₁.card := one_lt_card.mpr ⟨C.getVert 1,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      C.getVert 3, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩),
      fun e => by have := hinj (i := 1) (j := 3) (by omega) (by omega) e; omega⟩
    have hG_step (i : ℕ) (hi : i < C.length) : G.Adj (C.getVert i) (C.getVert (i + 1)) := by
      have ha := (hHM_adj _ _).mp (C.adj_getVert_succ hi)
      rcases ha with ⟨_, _, hG⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
      · exact hG
      · exact (hrep (h1 ▸ hmemF i)).elim
      · exact (hrep (h2 ▸ hmemF (i + 1))).elim
    have hcross (b : ℕ) (hb : b ≤ 1) :
        ∀ w ∈ ((range C.length).filter (fun i => i % 2 = b)).image C.getVert,
          ∃ a ∈ ((range C.length).filter (fun i => i % 2 = 1 - b)).image C.getVert,
          ∃ z ∈ ((range C.length).filter (fun i => i % 2 = 1 - b)).image C.getVert,
            a ≠ z ∧ G.Adj w a ∧ G.Adj w z := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      obtain ⟨hir, hip⟩ := mem_filter.mp hi
      have hiL := mem_range.mp hir
      let j := if i = 0 then C.length - 1 else i - 1
      let k := if i + 1 = C.length then 0 else i + 1
      have hj : j < C.length := by dsimp [j]; split <;> omega
      have hk : k < C.length := by dsimp [k]; split <;> omega
      have hjp : j % 2 = 1 - b := by dsimp [j]; split <;> (rw [Nat.even_iff] at hCeven; omega)
      have hkp : k % 2 = 1 - b := by dsimp [k]; split <;> (rw [Nat.even_iff] at hCeven; omega)
      have hjk : j ≠ k := by dsimp [j, k]; split <;> split <;> omega
      have haj : G.Adj (C.getVert i) (C.getVert j) := by
        dsimp [j]; split
        · rename_i hi0; subst i
          have h := (hG_step (C.length - 1) (by omega)).symm
          rw [show C.length - 1 + 1 = C.length by omega, Walk.getVert_length] at h
          rw [C.getVert_zero]; exact h
        · have h := (hG_step (i - 1) (by omega)).symm
          rwa [show i - 1 + 1 = i by omega] at h
      have hak : G.Adj (C.getVert i) (C.getVert k) := by
        dsimp [k]; split
        · rename_i hi1
          have h := hG_step i hiL
          rw [hi1, Walk.getVert_length] at h
          rw [C.getVert_zero]; exact h
        · exact hG_step i hiL
      exact ⟨C.getVert j, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hj, hjp⟩),
        C.getVert k, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hk, hkp⟩),
        fun e => hjk (hinj hj hk e), haj, hak⟩
    exact ⟨P₁, Q₁, hPsub, hQsub, hPQ, hP2, hQ2, hcross 0 (by decide), hcross 1 (by decide)⟩

/-- Shared helper for `ear_u2_q3_cap` and the `w ∉ N` branch of `ear_u2_q2_cap`:
given `x, y ∈ N` and a common core neighbor `w ∉ N` of `x, y` with `w ≠ v`, and at most
1 vertex in `F = N \ {x, y}` adjacent to both `x` and `y`, we get `|coreTri v| ≤ 3 * (d - 2) / 2 + 2`. -/
private theorem ear_u2_outside_common_cap {e x y v w : α}
    (he : e ∉ core G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G) (hwc : w ∈ core G)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hvx_adj : G.Adj v x) (hvy_adj : G.Adj v y)
    (hwv : w ≠ v) (hxw : G.Adj x w) (hyw : G.Adj y w) (hwN : w ∉ coreNeighbors G v)
    (hBoth_le1 : ((coreNeighbors G v \ {x, y}).filter (fun z => G.Adj x z ∧ G.Adj y z)).card ≤ 1)
    (hnopiv : ∀ u ∈ coreNeighbors G v, u ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 2) / 2 + 2 := by
  classical
  let N := coreNeighbors G v
  let F := N \ {x, y}
  let Both := F.filter (fun z => G.Adj x z ∧ G.Adj y z)
  have hvx : v ≠ x := hvx_adj.ne
  have hvy : v ≠ y := hvy_adj.ne
  have hxN : x ∈ N := mem_filter.mpr ⟨hx, hvx_adj⟩
  have hyN : y ∈ N := mem_filter.mpr ⟨hy, hvy_adj⟩
  have hxF : x ∉ F := fun h => (mem_sdiff.mp h).2 (by simp)
  have hyF : y ∉ F := fun h => (mem_sdiff.mp h).2 (by simp)
  have hwF : w ∉ F := fun h => hwN (mem_sdiff.mp h).1
  have hwx : w ≠ x := hxw.ne.symm
  have hwy : w ≠ y := hyw.ne.symm
  have hF_sub : F ⊆ (core G).erase v := fun z hz => by
    have hzN := (mem_sdiff.mp hz).1
    exact mem_erase.mpr ⟨((mem_filter.mp hzN).2).ne.symm, (mem_filter.mp hzN).1⟩
  have hF_card : F.card = N.card - 2 := by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff, hxN, hyN]), card_pair hxy.ne]
  let P_HM : α → α → Prop := fun a b =>
    (a ∈ F ∧ b ∈ F ∧ G.Adj a b) ∨
    (a = x ∧ b ∈ F ∧ (G.Adj x b ∨ G.Adj y b)) ∨
    (b = x ∧ a ∈ F ∧ (G.Adj x a ∨ G.Adj y a))
  let HM : SimpleGraph α :=
    { Adj := P_HM
      symm := ⟨fun _ _ h => by
        rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
        · exact Or.inl ⟨h2, h1, h3.symm⟩
        · exact Or.inr (Or.inr ⟨rfl, h2, h3⟩)
        · exact Or.inr (Or.inl ⟨rfl, h2, h3⟩)⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨_, _, h3⟩ | ⟨rfl, h2, _⟩ | ⟨rfl, h2, _⟩
        · exact G.loopless.irrefl a h3
        · exact hxF h2
        · exact hxF h2⟩ }
  have hHM_adj : ∀ a b, HM.Adj a b ↔
      (a ∈ F ∧ b ∈ F ∧ G.Adj a b) ∨
      (a = x ∧ b ∈ F ∧ ∃ m ∈ ({x, y} : Finset α), G.Adj m b) ∨
      (b = x ∧ a ∈ F ∧ ∃ m ∈ ({x, y} : Finset α), G.Adj m a) := by
    intro a b; simp [HM, P_HM]
  have hnoEven : NoEvenOn HM (insert x F) := by
    intro s C hC hCsub hCeven
    have hlift := lift_merged_even_cycle G hxF HM hHM_adj C hC hCeven hCsub
    have hrun (P₁ Q₁ : Finset α) (hP₁ : P₁ ⊆ F) (hQ₁ : Q₁ ⊆ F) (hPQ₁ : Disjoint P₁ Q₁)
        (hQ2 : 2 ≤ Q₁.card)
        (hsupP₁ : ∀ z ∈ P₁, ∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b)
        (hsupQ₁ : ∀ z ∈ Q₁, (∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) ∨
          (∃ a ∈ P₁, ∃ m ∈ ({x, y} : Finset α), G.Adj z a ∧ G.Adj z m)) : False := by
      let P₀ := P₁ ∪ {x, y}
      let Q₀ := insert w Q₁
      have hP₀sub : P₀ ⊆ (core G).erase v := union_subset (hP₁.trans hF_sub)
        (by simp [insert_subset_iff, hx, hy, hvx.symm, hvy.symm])
      have hQ₀sub : Q₀ ⊆ (core G).erase v := insert_subset (mem_erase.mpr ⟨hwv, hwc⟩) (hQ₁.trans hF_sub)
      have hPQ₀ : Disjoint P₀ Q₀ := by
        rw [Finset.disjoint_left]; intro z hzP hzQ
        rcases mem_insert.mp hzQ with rfl | hzQ₁
        · rcases mem_union.mp hzP with h1 | h2
          · exact hwF (hP₁ h1)
          · simp only [mem_insert, mem_singleton] at h2; exact h2.elim hwx hwy
        · rcases mem_union.mp hzP with h1 | h2
          · exact Finset.disjoint_left.mp hPQ₁ h1 hzQ₁
          · exact (mem_sdiff.mp (hQ₁ hzQ₁)).2 h2
      have hvP₀ : 2 ≤ (P₀.filter (G.Adj v)).card := by
        have hsub : ({x, y} : Finset α) ⊆ P₀.filter (G.Adj v) := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨mem_union_right _ (by simp), hvx_adj⟩
          · exact mem_filter.mpr ⟨mem_union_right _ (by simp), hvy_adj⟩
        exact (card_pair hxy.ne).symm ▸ card_le_card hsub
      have hvQ₀ : 2 ≤ (Q₀.filter (G.Adj v)).card := by
        have hsub : Q₁ ⊆ Q₀.filter (G.Adj v) := fun z hz =>
          mem_filter.mpr ⟨mem_insert_of_mem hz, (mem_filter.mp (mem_sdiff.mp (hQ₁ hz)).1).2⟩
        exact hQ2.trans (card_le_card hsub)
      apply hno
      exact ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
        hP₀sub hQ₀sub hPQ₀ (mem_union_right _ (by simp)) (mem_union_right _ (by simp)) hvP₀ hvQ₀
        (fun z hz => by
          rcases mem_union.mp hz with hzP₁ | hzxy
          · obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := hsupP₁ z hzP₁
            exact ⟨a, b, hza, hzb, hab, Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_of_mem hb)⟩
          · simp only [mem_insert, mem_singleton] at hzxy
            rcases hzxy with rfl | rfl
            · exact ⟨e, w, hex.symm, hxw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩
            · exact ⟨e, w, hey.symm, hyw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩)
        (fun z hz => by
          rcases mem_insert.mp hz with rfl | hzQ₁
          · exact ⟨x, y, hxw.symm, hyw.symm, hxy.ne,
              Or.inl (mem_union_right _ (by simp)), Or.inl (mem_union_right _ (by simp))⟩
          · rcases hsupQ₁ z hzQ₁ with ⟨a, ha, b, hb, hab, hza, hzb⟩ | ⟨a, ha, m, hm, hza, hzm⟩
            · exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩
            · have ham : a ≠ m := fun h => (mem_sdiff.mp (hP₁ ha)).2 (h ▸ hm)
              exact ⟨a, m, hza, hzm, ham, Or.inl (mem_union_left _ ha), Or.inl (mem_union_right _ hm)⟩)
    rcases hlift with ⟨P₁, Q₁, hP₁, hQ₁, hPQ₁, _, hQ2, hsP, hsQ⟩ |
        ⟨P₁, Q₁, hP₁, hQ₁, hPQ₁, hQ2, hsP, hsQ⟩
    · exact hrun P₁ Q₁ hP₁ hQ₁ hPQ₁ hQ2 hsP (fun z hz => Or.inl (hsQ z hz))
    · exact hrun P₁ Q₁ hP₁ hQ₁ hPQ₁ hQ2 hsP hsQ
  have hbound_HM : arcs (insert x F) HM.Adj ≤ 3 * F.card := by
    have h := even_cycle_free_edge_bound HM hnoEven
    rwa [card_insert_of_notMem hxF, Nat.add_sub_cancel] at h
  have hN_eq : N = insert x (insert y F) := by
    ext z; simp only [F, mem_insert, mem_sdiff, mem_singleton]
    by_cases hzx : z = x; · subst z; simp [hxN]
    by_cases hzy : z = y; · subst z; simp [hyN]
    simp [hzx, hzy]
  have hx_not_yF : x ∉ insert y F := by simp [hxy.ne, hxF]
  have hHM_FF (a b : α) (ha : a ∈ F) (hb : b ∈ F) : HM.Adj a b ↔ G.Adj a b := by
    simp only [HM, P_HM, ha, hb, true_and]
    exact ⟨fun h => by rcases h with h | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact h; exact (hxF ha).elim; exact (hxF hb).elim, Or.inl⟩
  have hHM_xF (b : α) (hb : b ∈ F) : HM.Adj x b ↔ (G.Adj x b ∨ G.Adj y b) := by
    simp only [HM, P_HM, hxF, hb, false_and, true_and, false_or]
    exact ⟨fun h => by rcases h with h | ⟨h, _⟩; exact h; exact (hxF (h ▸ hb)).elim, Or.inl⟩
  have hHM_Fx (a : α) (ha : a ∈ F) : HM.Adj a x ↔ (G.Adj x a ∨ G.Adj y a) := by
    rw [HM.adj_comm]; exact hHM_xF a ha
  have harcs_HM : arcs (insert x F) HM.Adj =
      arcs F G.Adj + 2 * (F.filter (fun z => G.Adj x z ∨ G.Adj y z)).card := by
    unfold arcs; rw [sum_insert hxF]; simp_rw [sum_insert hxF]
    have hxx : ¬ HM.Adj x x := HM.loopless.irrefl x
    simp only [hxx, ↓reduceIte, zero_add]
    have h1 : (∑ b ∈ F, if HM.Adj x b then 1 else 0) = (F.filter (fun z => G.Adj x z ∨ G.Adj y z)).card := by
      rw [card_filter]; exact sum_congr rfl fun b hb => by simp [hHM_xF b hb]
    have h2 : (∑ a ∈ F, ((if HM.Adj a x then 1 else 0) + ∑ b ∈ F, if HM.Adj a b then 1 else 0)) =
        (F.filter (fun z => G.Adj x z ∨ G.Adj y z)).card + ∑ a ∈ F, ∑ b ∈ F, if G.Adj a b then 1 else 0 := by
      rw [sum_add_distrib, card_filter]; congr 1
      · exact sum_congr rfl fun a ha => by simp [hHM_Fx a ha]
      · exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => by simp [hHM_FF a b ha hb]
    rw [h1, h2]; omega
  have harcs_N : arcs N G.Adj =
      arcs F G.Adj + 2 * (F.filter (G.Adj x)).card + 2 * (F.filter (G.Adj y)).card + 2 := by
    unfold arcs; rw [hN_eq, sum_insert hx_not_yF, sum_insert hyF]
    simp_rw [sum_insert hx_not_yF, sum_insert hyF]
    simp only [G.loopless.irrefl, ↓reduceIte, hxy, hxy.symm, zero_add]
    have hx_sum : (∑ b ∈ F, if G.Adj x b then 1 else 0) = (F.filter (G.Adj x)).card := by rw [card_filter]
    have hy_sum : (∑ b ∈ F, if G.Adj y b then 1 else 0) = (F.filter (G.Adj y)).card := by rw [card_filter]
    have hF_sum : (∑ a ∈ F, ((if G.Adj a x then 1 else 0) + ((if G.Adj a y then 1 else 0) +
        ∑ b ∈ F, if G.Adj a b then 1 else 0))) =
        (F.filter (G.Adj x)).card + (F.filter (G.Adj y)).card + ∑ a ∈ F, ∑ b ∈ F, if G.Adj a b then 1 else 0 := by
      rw [sum_add_distrib, sum_add_distrib, card_filter, card_filter]
      have s1 : (∑ a ∈ F, if G.Adj a x then 1 else 0) = ∑ a ∈ F, if G.Adj x a then 1 else 0 :=
        sum_congr rfl fun a _ => by simp [G.adj_comm]
      have s2 : (∑ a ∈ F, if G.Adj a y then 1 else 0) = ∑ a ∈ F, if G.Adj y a then 1 else 0 :=
        sum_congr rfl fun a _ => by simp [G.adj_comm]
      rw [s1, s2]; omega
    rw [hx_sum, hy_sum, hF_sum]; omega
  have hinc_exc : (F.filter (G.Adj x)).card + (F.filter (G.Adj y)).card =
      (F.filter (fun z => G.Adj x z ∨ G.Adj y z)).card + Both.card := by
    have hun : F.filter (fun z => G.Adj x z ∨ G.Adj y z) = F.filter (G.Adj x) ∪ F.filter (G.Adj y) := by
      ext z; simp only [mem_filter, mem_union]; tauto
    have hin : Both = F.filter (G.Adj x) ∩ F.filter (G.Adj y) := by
      ext z; simp only [Both, mem_filter, mem_inter]; tauto
    rw [hun, hin, card_union_add_card_inter]
  have htri := coreTri_arcs G v
  change 2 * (coreTri G v).card ≤ arcs N G.Adj at htri
  have hNcard : N.card = (coreNeighbors G v).card := rfl
  have hBoth_card : Both.card ≤ 1 := hBoth_le1
  omega

/-- `u = 2, q = 3` cap (`L(d - 1) + 2`): if `v` sees both `x, y`, `x, y` have at least 3 common
core neighbors, `v` has no `B_3` pivot neighbor, and no doubling of size `m + 2` exists,
then `|coreTri v| ≤ 3 * (d - 2) / 2 + 2`. -/
theorem ear_u2_q3_cap {e x y v : α}
    (he : e ∉ core G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hvx_adj : G.Adj v x) (hvy_adj : G.Adj v y)
    (hq3 : 3 ≤ (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 2) / 2 + 2 := by
  classical
  let N := coreNeighbors G v
  let F := N \ {x, y}
  have hvx : v ≠ x := hvx_adj.ne
  have hvy : v ≠ y := hvy_adj.ne
  have hF_sub : F ⊆ (core G).erase v := fun z hz => by
    have hzN := (mem_sdiff.mp hz).1
    exact mem_erase.mpr ⟨((mem_filter.mp hzN).2).ne.symm, (mem_filter.mp hzN).1⟩
  let Both := F.filter (fun z => G.Adj x z ∧ G.Adj y z)
  have hBoth_le1 : Both.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := one_lt_card.mp hgt
    obtain ⟨hw₁F, hxw₁, hyw₁⟩ := mem_filter.mp hw₁
    obtain ⟨hw₂F, hxw₂, hyw₂⟩ := mem_filter.mp hw₂
    have hw₁N : w₁ ∈ N := (mem_sdiff.mp hw₁F).1
    have hw₂N : w₂ ∈ N := (mem_sdiff.mp hw₂F).1
    have hPsub : ({x, y} : Finset α) ⊆ (core G).erase v := by
      simp [insert_subset_iff, hx, hy, hvx.symm, hvy.symm]
    have hQsub : ({w₁, w₂} : Finset α) ⊆ (core G).erase v := by
      simp [insert_subset_iff, hF_sub hw₁F, hF_sub hw₂F]
    have hPQ : Disjoint ({x, y} : Finset α) {w₁, w₂} := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · exact (mem_sdiff.mp hw₁F).2 hz1
      · exact (mem_sdiff.mp hw₂F).2 hz1
    have hvP : 2 ≤ (({x, y} : Finset α).filter (G.Adj v)).card := by
      rw [filter_eq_self.mpr (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
        card_pair hxy.ne]
    have hvQ : 2 ≤ (({w₁, w₂} : Finset α).filter (G.Adj v)).card := by
      rw [filter_eq_self.mpr (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact (mem_filter.mp hw₁N).2; exact (mem_filter.mp hw₂N).2),
        card_pair hwne]
    apply hno
    exact ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
      hPsub hQsub hPQ (by simp) (by simp) hvP hvQ
      (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨w₁, w₂, hxw₁, hxw₂, hwne, Or.inl (by simp), Or.inl (by simp)⟩
        · exact ⟨w₁, w₂, hyw₁, hyw₂, hwne, Or.inl (by simp), Or.inl (by simp)⟩)
      (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨x, y, hxw₁.symm, hyw₁.symm, hxy.ne, Or.inl (by simp), Or.inl (by simp)⟩
        · exact ⟨x, y, hxw₂.symm, hyw₂.symm, hxy.ne, Or.inl (by simp), Or.inl (by simp)⟩)
  have hex_w : (((coreNeighbors G x ∩ coreNeighbors G y).erase v) \ Both).Nonempty := by
    apply card_pos.mp
    have hv_in : v ∈ coreNeighbors G x ∩ coreNeighbors G y :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨hv, hvx_adj.symm⟩, mem_filter.mpr ⟨hv, hvy_adj.symm⟩⟩
    have h1 : ((coreNeighbors G x ∩ coreNeighbors G y).erase v).card =
        (coreNeighbors G x ∩ coreNeighbors G y).card - 1 := card_erase_of_mem hv_in
    have h2 := card_sdiff_add_card_inter ((coreNeighbors G x ∩ coreNeighbors G y).erase v) Both
    have h3 : (((coreNeighbors G x ∩ coreNeighbors G y).erase v) ∩ Both).card ≤ Both.card :=
      card_le_card inter_subset_right
    omega
  obtain ⟨w, hw_mem⟩ := hex_w
  obtain ⟨hw_er, hw_nB⟩ := mem_sdiff.mp hw_mem
  have hwv : w ≠ v := ne_of_mem_erase hw_er
  have hw_xy := mem_inter.mp (mem_of_mem_erase hw_er)
  have hwc : w ∈ core G := (mem_filter.mp hw_xy.1).1
  have hxw : G.Adj x w := (mem_filter.mp hw_xy.1).2
  have hyw : G.Adj y w := (mem_filter.mp hw_xy.2).2
  have hwN : w ∉ coreNeighbors G v := fun hm =>
    hw_nB (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm, by simp [hxw.ne.symm, hyw.ne.symm]⟩, hxw, hyw⟩)
  exact ear_u2_outside_common_cap G he hx hy hv hwc hex hey hxy heN hvx_adj hvy_adj
    hwv hxw hyw hwN hBoth_le1 hnopiv hno

/-! ### 4. Dense Neighborhood 4-Cycle Lemma (`u = 1, q = 0, low = true`) -/

omit [Fintype α] in
/-- Pure graph lemma: in a set `N` of size `d ≥ 4` with distinct `x, a ∈ N`, if the number of
induced edges on `N` exceeds `max (2 * d - 3) ((d - 1).choose 2 + 1)`, then there exist
pairwise distinct `u₀, u₂, u₃ ∈ N \ {a}` forming a 4-cycle `a - u₀ - u₃ - u₂ - a` such that
either `x = u₀` or (`x ∉ {u₀, u₂, u₃}` and `G.Adj x a ∨ G.Adj x u₃`). -/
theorem four_cycle_from_dense_N {N : Finset α} {x a : α}
    (hx : x ∈ N) (ha : a ∈ N) (hxa : x ≠ a) (hd4 : 4 ≤ N.card)
    (hdense : 2 * max (2 * N.card - 3) ((N.card - 1).choose 2 + 1) < arcs N G.Adj) :
    ∃ u₀ u₂ u₃, u₀ ∈ N ∧ u₂ ∈ N ∧ u₃ ∈ N ∧
      u₀ ≠ a ∧ u₂ ≠ a ∧ u₃ ≠ a ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      G.Adj a u₀ ∧ G.Adj u₀ u₃ ∧ G.Adj u₃ u₂ ∧ G.Adj u₂ a ∧
      (x = u₀ ∨ (x ≠ u₀ ∧ x ≠ u₂ ∧ x ≠ u₃ ∧ (G.Adj x a ∨ G.Adj x u₃))) := by
  -- Count missing unordered pairs in `N`: `miss = {(p) ∈ N.powersetCard 2 | ¬ adj}`.
  let P2 := N.powersetCard 2
  let E2 := P2.filter (fun p => ∀ u ∈ p, ∀ w ∈ p, u ≠ w → G.Adj u w)
  let M2 := P2.filter (fun p => ¬ ∀ u ∈ p, ∀ w ∈ p, u ≠ w → G.Adj u w)
  have hP2_sum : E2.card + M2.card = P2.card := card_filter_add_card_filter_not ..
  have hP2_card : P2.card = N.card.choose 2 := card_powersetCard 2 N
  -- Relate `arcs N G.Adj` to `2 * E2.card`.
  have harcs_eq : arcs N G.Adj = 2 * E2.card := by
    unfold arcs
    have hrow (u : α) (hu : u ∈ N) :
        (∑ w ∈ N, if G.Adj u w then 1 else 0) = (E2.filter (fun p => u ∈ p)).card := by
      rw [← card_filter]
      symm
      apply Finset.card_bij (fun p _ => (p.erase u).toList.headD u)
      · intro p hp
        obtain ⟨hpE, hup⟩ := mem_filter.mp hp
        obtain ⟨hpP, hadj⟩ := mem_filter.mp hpE
        obtain ⟨hsub, hc2⟩ := mem_powersetCard.mp hpP
        have h1 : (p.erase u).card = 1 := by rw [card_erase_of_mem hup, hc2]
        obtain ⟨w, hw⟩ := card_eq_one.mp h1
        have hhead : (p.erase u).toList.headD u = w := by rw [hw, toList_singleton]; rfl
        rw [hhead]
        have hwm : w ∈ p.erase u := by rw [hw]; simp
        exact mem_filter.mpr ⟨hsub (mem_of_mem_erase hwm),
          hadj u hup w (mem_of_mem_erase hwm) (ne_of_mem_erase hwm).symm⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp₁E, hu₁⟩ := mem_filter.mp hp₁
        obtain ⟨hp₂E, hu₂⟩ := mem_filter.mp hp₂
        have hc₁ := (mem_powersetCard.mp (mem_filter.mp hp₁E).1).2
        have hc₂ := (mem_powersetCard.mp (mem_filter.mp hp₂E).1).2
        obtain ⟨w₁, hw₁⟩ := card_eq_one.mp (show (p₁.erase u).card = 1 by rw [card_erase_of_mem hu₁, hc₁])
        obtain ⟨w₂, hw₂⟩ := card_eq_one.mp (show (p₂.erase u).card = 1 by rw [card_erase_of_mem hu₂, hc₂])
        rw [hw₁, hw₂, toList_singleton, toList_singleton] at heq
        change w₁ = w₂ at heq
        rw [← insert_erase hu₁, ← insert_erase hu₂, hw₁, hw₂, heq]
      · intro w hw
        obtain ⟨hwN, huw⟩ := mem_filter.mp hw
        have hmem : ({u, w} : Finset α) ∈ E2.filter (fun p => u ∈ p) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨by simp [insert_subset_iff, hu, hwN], card_pair huw.ne⟩, ?_⟩, by simp⟩
          intro a' ha' b' hb' hab'
          simp only [mem_insert, mem_singleton] at ha' hb'
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact (hab' rfl).elim
          · exact huw
          · exact huw.symm
          · exact (hab' rfl).elim
        refine ⟨{u, w}, hmem, ?_⟩
        have her : ({u, w} : Finset α).erase u = {w} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]
          exact ⟨fun ⟨hzu, h⟩ => h.resolve_left hzu, fun e => ⟨e ▸ huw.ne.symm, Or.inr e⟩⟩
        rw [her, toList_singleton]; rfl
    calc
      (∑ u ∈ N, ∑ w ∈ N, if G.Adj u w then 1 else 0)
        = ∑ u ∈ N, (E2.filter (fun p => u ∈ p)).card := sum_congr rfl hrow
      _ = ∑ p ∈ E2, (N.filter (fun u => u ∈ p)).card := by simp only [card_filter]; rw [sum_comm]
      _ = ∑ _p ∈ E2, 2 := sum_congr rfl fun p hp => by
            obtain ⟨hsub, hc2⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
            rw [show N.filter (fun u => u ∈ p) = p from ext fun z => by
              simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hsub h), hc2]
      _ = 2 * E2.card := by simp [mul_comm]
  have hch : N.card.choose 2 = (N.card - 1).choose 2 + (N.card - 1) := by
    cases h : N.card with
    | zero => omega
    | succ k =>
      have hk : k + 1 - 1 = k := by omega
      rw [hk, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hM_le : M2.card ≤ (if N.card = 4 then 0 else N.card - 3) := by
    split_ifs with h4
    · rw [h4] at hdense hch hP2_card
      norm_num at hdense hch hP2_card
      omega
    · have hgt : (N.card - 1).choose 2 + 1 < E2.card := by omega
      omega
  have hpair_mem_M2 (u w : α) (hu : u ∈ N) (hw : w ∈ N) (hne : u ≠ w) (hna : ¬ G.Adj u w) :
      ({u, w} : Finset α) ∈ M2 := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hu, hw], card_pair hne⟩, ?_⟩
    intro hall; exact hna (hall u (by simp) w (by simp) hne)
  let R := N \ {x, a}
  have hR_card : R.card = N.card - 2 := by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff, hx, ha]), card_pair hxa]
  have hR_sub : R ⊆ N := sdiff_subset
  -- Case 0: `N.card = 4` (zero missing edges -> `G[N]` is `K_4`).
  by_cases h4 : N.card = 4
  · have hM0 : M2.card = 0 := by simpa [h4] using hM_le
    have hall_adj (u w : α) (hu : u ∈ N) (hw : w ∈ N) (hne : u ≠ w) : G.Adj u w := by
      by_contra hna
      have hm := hpair_mem_M2 u w hu hw hne hna
      have := card_pos.mpr ⟨_, hm⟩; omega
    obtain ⟨u₂, u₃, h23, hReq⟩ := card_eq_two.mp (show R.card = 2 by omega)
    have h2R : u₂ ∈ R := by rw [hReq]; simp
    have h3R : u₃ ∈ R := by rw [hReq]; simp
    have h2N := hR_sub h2R; have h3N := hR_sub h3R
    have h2x : u₂ ≠ x := fun e => (mem_sdiff.mp h2R).2 (by simp [e])
    have h2a : u₂ ≠ a := fun e => (mem_sdiff.mp h2R).2 (by simp [e])
    have h3x : u₃ ≠ x := fun e => (mem_sdiff.mp h3R).2 (by simp [e])
    have h3a : u₃ ≠ a := fun e => (mem_sdiff.mp h3R).2 (by simp [e])
    exact ⟨x, u₂, u₃, hx, h2N, h3N, hxa, h2a, h3a, h2x.symm, h3x.symm, h23,
      hall_adj a x ha hx hxa.symm, hall_adj x u₃ hx h3N h3x.symm,
      hall_adj u₃ u₂ h3N h2N h23.symm, hall_adj u₂ a h2N ha h2a, Or.inl rfl⟩
  -- Now `5 ≤ N.card`, `M2.card ≤ N.card - 3`, `R.card = N.card - 2 ≥ 3`.
  have hM_bound : M2.card ≤ N.card - 3 := by simpa [h4] using hM_le
  -- Partition `M2` into missing edges inside `R`, between `{x, a}` and `R`, and possibly `{x, a}`.
  let M_R := M2.filter (fun p => p ⊆ R)
  let M_a := R.filter (fun r => ¬ G.Adj a r)
  let M_x := R.filter (fun r => ¬ G.Adj x r)
  have hdisj_parts :
      M_R.card + M_a.card + M_x.card + (if G.Adj x a then 0 else 1) ≤ M2.card := by
    let Ia := M_a.image (fun r => ({a, r} : Finset α))
    let Ix := M_x.image (fun r => ({x, r} : Finset α))
    let Ixa : Finset (Finset α) := if G.Adj x a then ∅ else {{x, a}}
    have hIa_sub : Ia ⊆ M2 := by
      intro p hp; obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      obtain ⟨hrR, hna⟩ := mem_filter.mp hr
      exact hpair_mem_M2 a r ha (hR_sub hrR) (fun e => (mem_sdiff.mp hrR).2 (by simp [e])) hna
    have hIx_sub : Ix ⊆ M2 := by
      intro p hp; obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      obtain ⟨hrR, hnx⟩ := mem_filter.mp hr
      exact hpair_mem_M2 x r hx (hR_sub hrR) (fun e => (mem_sdiff.mp hrR).2 (by simp [e])) hnx
    have hIxa_sub : Ixa ⊆ M2 := by
      dsimp only [Ixa]; split_ifs with h
      · exact empty_subset _
      · exact singleton_subset_iff.mpr (hpair_mem_M2 x a hx ha hxa h)
    have hIa_card : Ia.card = M_a.card := by
      apply card_image_of_injOn
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 : r₁ ∈ ({a, r₂} : Finset α) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at h1
      exact h1.resolve_left (fun e => (mem_sdiff.mp (mem_filter.mp hr₁).1).2 (by simp [e]))
    have hIx_card : Ix.card = M_x.card := by
      apply card_image_of_injOn
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 : r₁ ∈ ({x, r₂} : Finset α) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at h1
      exact h1.resolve_left (fun e => (mem_sdiff.mp (mem_filter.mp hr₁).1).2 (by simp [e]))
    have hIxa_card : Ixa.card = if G.Adj x a then 0 else 1 := by
      dsimp only [Ixa]; split_ifs <;> simp
    have hd1 : Disjoint M_R Ia := by
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨r, _, rfl⟩ := mem_image.mp h2
      have haR : a ∈ R := (mem_filter.mp h1).2 (by simp)
      exact (mem_sdiff.mp haR).2 (by simp)
    have hd2 : Disjoint (M_R ∪ Ia) Ix := by
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨r, hr, rfl⟩ := mem_image.mp h2
      rcases mem_union.mp h1 with h1 | h1
      · have hxR : x ∈ R := (mem_filter.mp h1).2 (by simp)
        exact (mem_sdiff.mp hxR).2 (by simp)
      · obtain ⟨r', hr', heq⟩ := mem_image.mp h1
        have hx_in : x ∈ ({a, r'} : Finset α) := by rw [heq]; simp
        simp only [mem_insert, mem_singleton] at hx_in
        exact hx_in.elim hxa (fun e => (mem_sdiff.mp (mem_filter.mp hr').1).2 (by simp [e]))
    have hd3 : Disjoint (M_R ∪ Ia ∪ Ix) Ixa := by
      rw [Finset.disjoint_left]; intro p h1 h2
      dsimp only [Ixa] at h2; split_ifs at h2 with h
      · exact notMem_empty _ h2
      · obtain rfl := mem_singleton.mp h2
        rcases mem_union.mp h1 with h1 | h1
        · rcases mem_union.mp h1 with h1 | h1
          · have hxR : x ∈ R := (mem_filter.mp h1).2 (by simp)
            exact (mem_sdiff.mp hxR).2 (by simp)
          · obtain ⟨r', hr', heq⟩ := mem_image.mp h1
            have : r' ∈ ({x, a} : Finset α) := by rw [← heq]; simp
            exact (mem_sdiff.mp (mem_filter.mp hr').1).2 this
        · obtain ⟨r', hr', heq⟩ := mem_image.mp h1
          have : r' ∈ ({x, a} : Finset α) := by rw [← heq]; simp
          exact (mem_sdiff.mp (mem_filter.mp hr').1).2 this
    have hle := card_le_card (union_subset (union_subset (union_subset (filter_subset (fun p => p ⊆ R) M2) hIa_sub) hIx_sub) hIxa_sub)
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      hIa_card, hIx_card, hIxa_card] at hle
    exact hle
  -- Helper: if `r₁, r₂ ∈ R`, `r₁ ≠ r₂`, `¬ G.Adj r₁ r₂`, then `{r₁, r₂} ∈ M_R`.
  have hMR_mem (r₁ r₂ : α) (h1 : r₁ ∈ R) (h2 : r₂ ∈ R) (hne : r₁ ≠ r₂) (hna : ¬ G.Adj r₁ r₂) :
      ({r₁, r₂} : Finset α) ∈ M_R :=
    mem_filter.mpr ⟨hpair_mem_M2 r₁ r₂ (hR_sub h1) (hR_sub h2) hne hna, by simp [insert_subset_iff, h1, h2]⟩
  -- Case 1: `G.Adj x a`! We look for `u₂, u₃ ∈ R` with `u₂ ≠ u₃`, `G.Adj a u₂`, `G.Adj u₂ u₃`, `G.Adj u₃ x`!
  by_cases hxa_adj : G.Adj x a
  · simp only [hxa_adj, ↓reduceIte, add_zero] at hdisj_parts
    suffices h : ∃ u₂ ∈ R, ∃ u₃ ∈ R, u₂ ≠ u₃ ∧ G.Adj a u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₃ x by
      obtain ⟨u₂, h2R, u₃, h3R, h23, ha2, h23a, h3x⟩ := h
      have h2x : u₂ ≠ x := fun e => (mem_sdiff.mp h2R).2 (by simp [e])
      have h2a : u₂ ≠ a := fun e => (mem_sdiff.mp h2R).2 (by simp [e])
      have h3x' : u₃ ≠ x := fun e => (mem_sdiff.mp h3R).2 (by simp [e])
      have h3a : u₃ ≠ a := fun e => (mem_sdiff.mp h3R).2 (by simp [e])
      exact ⟨x, u₂, u₃, hx, hR_sub h2R, hR_sub h3R, hxa, h2a, h3a, h2x.symm, h3x'.symm, h23,
        hxa_adj.symm, h3x.symm, h23a.symm, ha2.symm, Or.inl rfl⟩
    by_contra hnone
    push Not at hnone
    let Good := R.filter (fun r => G.Adj a r ∧ G.Adj x r)
    have hGood_sub : Good ⊆ R := filter_subset ..
    have hGood_indep : Good.powersetCard 2 ⊆ M_R := by
      intro p hp
      obtain ⟨hsub, hc2⟩ := mem_powersetCard.mp hp
      obtain ⟨r₁, r₂, h12, rfl⟩ := card_eq_two.mp hc2
      have hr1 := mem_filter.mp (hsub (by simp : r₁ ∈ ({r₁, r₂} : Finset α)))
      have hr2 := mem_filter.mp (hsub (by simp : r₂ ∈ ({r₁, r₂} : Finset α)))
      exact hMR_mem r₁ r₂ hr1.1 hr2.1 h12 (fun hadj => hnone r₁ hr1.1 r₂ hr2.1 h12 hr1.2.1 hadj hr2.2.2.symm)
    have hMR_ge : Good.card.choose 2 ≤ M_R.card :=
      (card_powersetCard 2 Good) ▸ card_le_card hGood_indep
    have hBad_sub : R \ Good ⊆ M_a ∪ M_x := by
      intro r hr
      obtain ⟨hrR, hnG⟩ := mem_sdiff.mp hr
      simp only [Good, mem_filter, hrR, true_and, not_and_or] at hnG
      exact hnG.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hrR, h⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨hrR, h⟩))
    have hGood_le : R.card - Good.card ≤ M_a.card + M_x.card := by
      have h1 := card_sdiff_of_subset hGood_sub
      have h2 := (card_le_card hBad_sub).trans (card_union_le M_a M_x)
      omega
    have hGood_le_R : Good.card ≤ R.card := card_le_card hGood_sub
    have hGood_le2 : Good.card ≤ 2 := by
      by_contra! hgt
      have hch3 : Good.card ≤ Good.card.choose 2 := by
        rcases h : Good.card with _ | _ | _ | k
        · omega
        · omega
        · omega
        · rw [Nat.choose_two_right, Nat.add_sub_cancel]
          have hmul : (k + 3) * 2 ≤ (k + 3) * (k + 2) := by nlinarith
          exact (Nat.le_div_iff_mul_le (by decide)).mpr hmul
      omega
    by_cases hG2 : Good.card = 2
    · obtain ⟨g₁, g₂, hg12, hGeq⟩ := card_eq_two.mp hG2
      have hg1 : g₁ ∈ Good := by rw [hGeq]; simp
      have hg2 : g₂ ∈ Good := by rw [hGeq]; simp
      have hMR1 : M_R.card = 1 := by
        rw [hG2, show Nat.choose 2 2 = 1 by decide] at hMR_ge
        rw [hG2] at hGood_le
        omega
      have hMReq : M_R = {{g₁, g₂}} := by
        apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hGood_indep (by
          rw [hGeq]; exact mem_powersetCard.mpr ⟨Subset.rfl, card_pair hg12⟩))) ?_).symm
        rw [hMR1, card_singleton]
      have hrem_ne : (R \ Good).Nonempty := card_pos.mp (by
        rw [card_sdiff_of_subset hGood_sub]; omega)
      obtain ⟨r, hr_mem⟩ := hrem_ne
      obtain ⟨hrR, hrnG⟩ := mem_sdiff.mp hr_mem
      have hrg1 : r ≠ g₁ := fun e => hrnG (e ▸ hg1)
      have hrg1_adj : G.Adj r g₁ := by
        by_contra hna
        have hmem := hMR_mem r g₁ hrR (mem_filter.mp hg1).1 hrg1 hna
        rw [hMReq, mem_singleton] at hmem
        have : r ∈ ({g₁, g₂} : Finset α) := by rw [← hmem]; simp
        simp only [mem_insert, mem_singleton] at this
        exact this.elim hrg1 (fun e => hrnG (e ▸ hg2))
      have hax : G.Adj a r ∨ G.Adj x r := by
        by_contra hboth
        push Not at hboth
        have hdis : (M_a ∩ M_x).Nonempty := ⟨r, mem_inter.mpr ⟨mem_filter.mpr ⟨hrR, hboth.1⟩,
          mem_filter.mpr ⟨hrR, hboth.2⟩⟩⟩
        have h1 := card_union_add_card_inter M_a M_x
        have h2 : (R \ Good).card ≤ (M_a ∪ M_x).card := card_le_card hBad_sub
        have h3 := card_sdiff_of_subset hGood_sub
        have h4 := card_pos.mpr hdis
        omega
      rcases hax with har | hxr
      · exact hnone r hrR g₁ (mem_filter.mp hg1).1 hrg1 har hrg1_adj (mem_filter.mp hg1).2.2.symm
      · exact hnone g₁ (mem_filter.mp hg1).1 r hrR hrg1.symm (mem_filter.mp hg1).2.1 hrg1_adj.symm hxr.symm
    · -- `Good.card ≤ 1` -> `M_R.card = 0` (`R` is a clique!) and `M_a.card + M_x.card ≤ N.card - 3 = R.card - 1`.
      have hMR0 : M_R.card = 0 := by omega
      have hR_adj (r₁ r₂ : α) (h1 : r₁ ∈ R) (h2 : r₂ ∈ R) (hne : r₁ ≠ r₂) : G.Adj r₁ r₂ := by
        by_contra hna
        have := card_pos.mpr ⟨_, hMR_mem r₁ r₂ h1 h2 hne hna⟩; omega
      let AR := R.filter (G.Adj a)
      let XR := R.filter (G.Adj x)
      have hAR_sum : AR.card + M_a.card = R.card := card_filter_add_card_filter_not ..
      have hXR_sum : XR.card + M_x.card = R.card := card_filter_add_card_filter_not ..
      -- Since `M_a.card + M_x.card ≤ R.card - 1`, `AR.card + XR.card ≥ R.card + 1 ≥ 4` and both are `≥ 1`!
      have hAR_pos : 0 < AR.card := by omega
      have hXR_pos : 0 < XR.card := by omega
      -- Pick `r₁ ∈ AR` and `r₂ ∈ XR` with `r₁ ≠ r₂`!
      by_cases h1 : AR.card = 1
      · obtain ⟨r₁, hr₁⟩ := card_pos.mp hAR_pos
        have hXR_ge2 : 2 ≤ XR.card := by omega
        obtain ⟨r₂, hr₂, hr21⟩ := exists_mem_ne (show 1 < XR.card by omega) r₁
        exact hnone r₁ (mem_filter.mp hr₁).1 r₂ (mem_filter.mp hr₂).1 hr21.symm
          (mem_filter.mp hr₁).2 (hR_adj _ _ (mem_filter.mp hr₁).1 (mem_filter.mp hr₂).1 hr21.symm)
          (mem_filter.mp hr₂).2.symm
      · obtain ⟨r₂, hr₂⟩ := card_pos.mp hXR_pos
        obtain ⟨r₁, hr₁, hr12⟩ := exists_mem_ne (show 1 < AR.card by omega) r₂
        exact hnone r₁ (mem_filter.mp hr₁).1 r₂ (mem_filter.mp hr₂).1 hr12
          (mem_filter.mp hr₁).2 (hR_adj _ _ (mem_filter.mp hr₁).1 (mem_filter.mp hr₂).1 hr12)
          (mem_filter.mp hr₂).2.symm
  -- Case 2: `¬ G.Adj x a`! Now `M_R.card + M_a.card + M_x.card ≤ N.card - 4 = R.card - 2`.
  · have hM_sum2 : M_R.card + M_a.card + M_x.card ≤ R.card - 2 := by
      simp only [hxa_adj, ↓reduceIte] at hdisj_parts; omega
    -- Look for pairwise distinct `u₀, u₂, u₃ ∈ R` with `G.Adj a u₀`, `G.Adj a u₂`, `G.Adj x u₃`,
    -- `G.Adj u₀ u₃`, `G.Adj u₂ u₃`!
    suffices h : ∃ u₀ ∈ R, ∃ u₂ ∈ R, ∃ u₃ ∈ R,
        u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        G.Adj a u₀ ∧ G.Adj a u₂ ∧ G.Adj x u₃ ∧ G.Adj u₀ u₃ ∧ G.Adj u₂ u₃ by
      obtain ⟨u₀, h0R, u₂, h2R, u₃, h3R, h02, h03, h23, ha0, ha2, hx3, h03a, h23a⟩ := h
      have h0x : u₀ ≠ x := fun e => (mem_sdiff.mp h0R).2 (by simp [e])
      have h0a : u₀ ≠ a := fun e => (mem_sdiff.mp h0R).2 (by simp [e])
      have h2x : u₂ ≠ x := fun e => (mem_sdiff.mp h2R).2 (by simp [e])
      have h2a : u₂ ≠ a := fun e => (mem_sdiff.mp h2R).2 (by simp [e])
      have h3x : u₃ ≠ x := fun e => (mem_sdiff.mp h3R).2 (by simp [e])
      have h3a : u₃ ≠ a := fun e => (mem_sdiff.mp h3R).2 (by simp [e])
      exact ⟨u₀, u₂, u₃, hR_sub h0R, hR_sub h2R, hR_sub h3R, h0a, h2a, h3a, h02, h03, h23,
        ha0, h03a, h23a.symm, ha2.symm, Or.inr ⟨h0x.symm, h2x.symm, h3x.symm, Or.inr hx3⟩⟩
    by_contra hnone
    push Not at hnone
    let AR := R.filter (G.Adj a)
    let XR := R.filter (G.Adj x)
    have hAR_sum : AR.card + M_a.card = R.card := card_filter_add_card_filter_not ..
    have hXR_sum : XR.card + M_x.card = R.card := card_filter_add_card_filter_not ..
    have hAR_ge2 : 2 ≤ AR.card := by omega
    have hXR_ge2 : 2 ≤ XR.card := by omega
    -- For every `u₃ ∈ XR`, `u₃` sees at most 1 vertex in `AR.erase u₃`.
    have hbad_deg (u₃ : α) (hu₃ : u₃ ∈ XR) :
        (AR.erase u₃).card - 1 ≤ ((AR.erase u₃).filter (fun w => ¬ G.Adj w u₃)).card := by
      have hsum := card_filter_add_card_filter_not (s := AR.erase u₃) (p := fun w => G.Adj w u₃)
      have hle1 : ((AR.erase u₃).filter (fun w => G.Adj w u₃)).card ≤ 1 := by
        by_contra! hgt
        obtain ⟨u₀, h0, u₂, h2, h02⟩ := one_lt_card.mp hgt
        obtain ⟨h0er, h03a⟩ := mem_filter.mp h0
        obtain ⟨h2er, h23a⟩ := mem_filter.mp h2
        have h0A := mem_of_mem_erase h0er; have h2A := mem_of_mem_erase h2er
        exact hnone u₀ (mem_filter.mp h0A).1 u₂ (mem_filter.mp h2A).1 u₃ (mem_filter.mp hu₃).1
          h02 (ne_of_mem_erase h0er) (ne_of_mem_erase h2er)
          (mem_filter.mp h0A).2 (mem_filter.mp h2A).2 (mem_filter.mp hu₃).2 h03a h23a
      omega
    have hAR_sub : AR ⊆ R := filter_subset ..
    have hXR_sub : XR ⊆ R := filter_subset ..
    by_cases hAR2 : AR.card = 2
    · have hMR0 : M_R.card = 0 := by omega
      have hMx0 : M_x.card = 0 := by omega
      have hXR_eq : XR = R := eq_of_subset_of_card_le hXR_sub (by omega)
      obtain ⟨u₃, hu₃⟩ := card_pos.mp (show 0 < (R \ AR).card by
        rw [card_sdiff_of_subset hAR_sub]; omega)
      obtain ⟨hu₃R, hu₃nA⟩ := mem_sdiff.mp hu₃
      have hbad := hbad_deg u₃ (hXR_eq ▸ hu₃R)
      rw [erase_eq_of_notMem hu₃nA, hAR2] at hbad
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (AR.filter (fun w => ¬ G.Adj w u₃)).card by omega)
      obtain ⟨hwA, hna⟩ := mem_filter.mp hw
      have hwR := (mem_filter.mp hwA).1
      have hne : w ≠ u₃ := fun e => hu₃nA (e ▸ hwA)
      have := card_pos.mpr ⟨_, hMR_mem w u₃ hwR hu₃R hne hna⟩
      omega
    · -- Now `3 ≤ AR.card`. Pick TWO distinct `u₃, u₃' ∈ XR`!
      obtain ⟨u₃, hu₃, u₃', hu₃', h33⟩ := one_lt_card.mp (show 1 < XR.card by omega)
      let S₁ := ((AR.erase u₃).filter (fun w => ¬ G.Adj w u₃)).image (fun w => ({w, u₃} : Finset α))
      let S₂ := ((AR.erase u₃').filter (fun w => ¬ G.Adj w u₃')).image (fun w => ({w, u₃'} : Finset α))
      have hS1_sub : S₁ ⊆ M_R := by
        intro p hp; obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
        obtain ⟨hwer, hna⟩ := mem_filter.mp hw
        exact hMR_mem w u₃ (mem_filter.mp (mem_of_mem_erase hwer)).1 (mem_filter.mp hu₃).1
          (ne_of_mem_erase hwer) hna
      have hS2_sub : S₂ ⊆ M_R := by
        intro p hp; obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
        obtain ⟨hwer, hna⟩ := mem_filter.mp hw
        exact hMR_mem w u₃' (mem_filter.mp (mem_of_mem_erase hwer)).1 (mem_filter.mp hu₃').1
          (ne_of_mem_erase hwer) hna
      have hS1_card : S₁.card = ((AR.erase u₃).filter (fun w => ¬ G.Adj w u₃)).card := by
        apply card_image_of_injOn; intro w₁ hw₁ w₂ hw₂ heq
        dsimp only at heq
        have h1 : w₁ ∈ ({w₂, u₃} : Finset α) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1
        exact h1.resolve_right (ne_of_mem_erase (mem_filter.mp hw₁).1)
      have hS2_card : S₂.card = ((AR.erase u₃').filter (fun w => ¬ G.Adj w u₃')).card := by
        apply card_image_of_injOn; intro w₁ hw₁ w₂ hw₂ heq
        dsimp only at heq
        have h1 : w₁ ∈ ({w₂, u₃'} : Finset α) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1
        exact h1.resolve_right (ne_of_mem_erase (mem_filter.mp hw₁).1)
      have hinter_le : (S₁ ∩ S₂).card ≤ 1 := by
        have hsub : S₁ ∩ S₂ ⊆ {{u₃, u₃'}} := by
          intro p hp
          obtain ⟨h1, h2⟩ := mem_inter.mp hp
          obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp h1
          obtain ⟨w₂, hw₂, heq⟩ := mem_image.mp h2
          have hu3'_in : u₃' ∈ ({w₁, u₃} : Finset α) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hu3'_in
          have hw1_eq : w₁ = u₃' := (hu3'_in.resolve_right h33.symm).symm
          rw [mem_singleton, hw1_eq, pair_comm]
        exact (card_le_card hsub).trans (by rw [card_singleton])
      have hMR_ge2 : S₁.card + S₂.card - 1 ≤ M_R.card := by
        have h1 := card_union_add_card_inter S₁ S₂
        have h2 := card_le_card (union_subset hS1_sub hS2_sub)
        omega
      have hb1 := hbad_deg u₃ hu₃
      have hb2 := hbad_deg u₃' hu₃'
      have he1 : AR.card - 1 ≤ (AR.erase u₃).card := by
        by_cases h : u₃ ∈ AR; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      have he2 : AR.card - 1 ≤ (AR.erase u₃').card := by
        by_cases h : u₃' ∈ AR; rw [card_erase_of_mem h]; rw [erase_eq_of_notMem h]; omega
      -- For `AR.card ≥ 4`: `M_R.card ≥ 2 * AR.card - 5`, so `M_R + M_a ≥ R.card + AR.card - 5 > R.card - 2`!
      by_cases hAR4 : 4 ≤ AR.card
      · omega
      · -- Only remaining case: `AR.card = 3`, so `M_a.card = R.card - 3`, `M_R.card + M_x.card ≤ 1`!
        have hAR3 : AR.card = 3 := by omega
        have hsum1 : M_R.card + M_x.card ≤ 1 := by omega
        -- If `R = AR` (so `R.card = 3`, `N.card = 5`): then `M_a = 0`, `M_R + M_x ≤ 1`!
        -- Wait: if `R.card = 3`, `AR = R` (`M_a = 0`), then ANY `u₃ ∈ XR` has `|(AR.erase u₃).filter ¬Adj| ≥ 1`,
        -- so `M_R ≥ 1`! That forces `M_x = 0` (`XR = R`), so ALL 3 vertices of `R` are in `XR`,
        -- and `S₁, S₂` give `M_R ≥ 1 + 1 - 1 = 1` ONLY if `S₁ = S₂ = {{u₃, u₃'}}`!
        -- Then pick the 3rd vertex `u₃'' ∈ R \ {u₃, u₃'}`: it sees BOTH `u₃` and `u₃'` (since `M_R = {{u₃, u₃'}}`!)!
        by_cases hR3 : R.card = 3
        · have hAR_eq : AR = R := eq_of_subset_of_card_le (filter_subset ..) (by omega)
          have hMR_pos : 1 ≤ M_R.card := by omega
          have hMx0 : M_x.card = 0 := by omega
          have hXR_eq : XR = R := eq_of_subset_of_card_le (filter_subset ..) (by omega)
          have hMR1 : M_R.card = 1 := by omega
          -- Since `M_R = 1`, pick the unique missing edge `{p₁, p₂}` in `R`, and let `u₃''` be the 3rd vertex!
          obtain ⟨eM, heM⟩ := card_eq_one.mp hMR1
          have heM_in : eM ∈ M_R := by rw [heM]; simp
          obtain ⟨hsubR, hc2⟩ := mem_powersetCard.mp (mem_filter.mp (mem_filter.mp heM_in).1).1
          obtain ⟨p₁, p₂, hp12, rfl⟩ := card_eq_two.mp hc2
          have h3_ne : (R \ {p₁, p₂}).Nonempty := card_pos.mp (by
            rw [card_sdiff_of_subset (mem_filter.mp heM_in).2, card_pair hp12]; omega)
          obtain ⟨w, hw⟩ := h3_ne
          obtain ⟨hwR, hwn⟩ := mem_sdiff.mp hw
          have hwp1 : w ≠ p₁ := fun e => hwn (by simp [e])
          have hwp2 : w ≠ p₂ := fun e => hwn (by simp [e])
          have hp1R : p₁ ∈ R := (mem_filter.mp heM_in).2 (by simp)
          have hp2R : p₂ ∈ R := (mem_filter.mp heM_in).2 (by simp)
          have hadj1 : G.Adj p₁ w := by
            by_contra hna
            have hm := hMR_mem p₁ w hp1R hwR hwp1.symm hna
            rw [heM, mem_singleton] at hm
            have : w ∈ ({p₁, p₂} : Finset α) := hm ▸ by simp
            exact hwn this
          have hadj2 : G.Adj p₂ w := by
            by_contra hna
            have hm := hMR_mem p₂ w hp2R hwR hwp2.symm hna
            rw [heM, mem_singleton] at hm
            have : w ∈ ({p₁, p₂} : Finset α) := hm ▸ by simp
            exact hwn this
          exact hnone p₁ hp1R p₂ hp2R w hwR hp12 hwp1.symm hwp2.symm
            (mem_filter.mp (hAR_eq ▸ hp1R)).2 (mem_filter.mp (hAR_eq ▸ hp2R)).2
            (mem_filter.mp (hXR_eq ▸ hwR)).2 hadj1 hadj2
        · -- `R.card ≥ 4` and `AR.card = 3`, so `R \ AR` is nonempty and `M_R + M_x ≤ 1`!
          obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (R \ AR).card by
            rw [card_sdiff_of_subset hAR_sub]; omega)
          obtain ⟨hzR, hznA⟩ := mem_sdiff.mp hz
          by_cases hzx : G.Adj x z
          · -- `z ∈ XR \ AR`, so `|(AR.erase z)| = 3`, giving `M_R ≥ 2`, contradicting `M_R + M_x ≤ 1`!
            have hbz := hbad_deg z (mem_filter.mpr ⟨hzR, hzx⟩)
            rw [erase_eq_of_notMem hznA, hAR3] at hbz
            let Sz := (AR.filter (fun w => ¬ G.Adj w z)).image (fun w => ({w, z} : Finset α))
            have hSz_sub : Sz ⊆ M_R := by
              intro p hp; obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
              obtain ⟨hwA, hna⟩ := mem_filter.mp hw
              exact hMR_mem w z (mem_filter.mp hwA).1 hzR (fun e => hznA (e ▸ hwA)) hna
            have hSz_card : Sz.card = (AR.filter (fun w => ¬ G.Adj w z)).card := by
              apply card_image_of_injOn; intro w₁ hw₁ w₂ hw₂ heq
              dsimp only at heq
              have h1 : w₁ ∈ ({w₂, z} : Finset α) := by rw [← heq]; simp
              simp only [mem_insert, mem_singleton] at h1
              exact h1.resolve_right (fun e => hznA (e ▸ (mem_filter.mp hw₁).1))
            have hle := card_le_card hSz_sub
            rw [hSz_card] at hle
            omega
          · -- `z ∈ M_x`, so `M_x ≥ 1` and `M_R = 0` (`R` is a clique!), and `AR ⊆ XR` since `M_x = {z}`!
            have hMx1 : 1 ≤ M_x.card := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzR, hzx⟩⟩
            have hMR0 : M_R.card = 0 := by omega
            have hMx_eq : M_x = {z} := by
              apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hzR, hzx⟩)) ?_).symm
              rw [card_singleton]; omega
            obtain ⟨r₁, hr₁⟩ := card_pos.mp (show 0 < AR.card by omega)
            have hr1_x : G.Adj x r₁ := by
              by_contra hna
              have hm : r₁ ∈ ({z} : Finset α) := hMx_eq ▸ mem_filter.mpr ⟨(mem_filter.mp hr₁).1, hna⟩
              exact hznA (mem_singleton.mp hm ▸ hr₁)
            have hb := hbad_deg r₁ (mem_filter.mpr ⟨(mem_filter.mp hr₁).1, hr1_x⟩)
            rw [card_erase_of_mem hr₁, hAR3] at hb
            obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((AR.erase r₁).filter (fun w => ¬ G.Adj w r₁)).card by omega)
            obtain ⟨hwer, hna⟩ := mem_filter.mp hw
            have := card_pos.mpr ⟨_, hMR_mem w r₁ (mem_filter.mp (mem_of_mem_erase hwer)).1
              (mem_filter.mp hr₁).1 (ne_of_mem_erase hwer) hna⟩
            omega

/-! ### 5. Two-Terminal Component Bound (`u = 2 q = 2` and `u = 1 q ≥ 1 low = true`) -/

/-- Pure graph lemma: in a finite vertex set `F` with two terminal predicates `AdjP, AdjQ`,
if `F` has no even cycle, no even-length `≥ 2` simple path between two `AdjP` vertices,
no even-length `≥ 2` simple path between two `AdjQ` vertices, and no odd-length simple path
between an `AdjP` vertex and an `AdjQ` vertex, then
`arcs F G.Adj + 2 * |F_P| + 2 * |F_Q| ≤ 4 * |F|`. -/
theorem component_bound_two_terminals (F : Finset α) (AdjP AdjQ : α → Prop)
    [DecidablePred AdjP] [DecidablePred AdjQ]
    (hnoC : NoEvenOn G F)
    (hnoPP : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Even R.length → 2 ≤ R.length →
      (∀ z ∈ R.support, z ∈ F) → AdjP s → AdjP t → False)
    (hnoQQ : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Even R.length → 2 ≤ R.length →
      (∀ z ∈ R.support, z ∈ F) → AdjQ s → AdjQ t → False)
    (hnoPQ : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Odd R.length →
      (∀ z ∈ R.support, z ∈ F) → AdjP s → AdjQ t → False) :
    arcs F G.Adj + 2 * (F.filter AdjP).card + 2 * (F.filter AdjQ).card ≤ 4 * F.card := by
  classical
  -- Helper: in any connected `C ⊆ F`, at most 2 vertices satisfy `AdjP` (and similarly `AdjQ`).
  have hterm_le2 : ∀ (C : Finset α) (Pred : α → Prop) [DecidablePred Pred],
      C ⊆ F →
      (∀ a ∈ C, ∀ b ∈ C, ∃ R : G.Walk a b, ∀ z ∈ R.support, z ∈ C) →
      (∀ {s t : α} (R : G.Walk s t), R.IsPath → Even R.length → 2 ≤ R.length →
        (∀ z ∈ R.support, z ∈ F) → Pred s → Pred t → False) →
      (C.filter Pred).card ≤ 2 := by
    intro C Pred _ hCF hconn hno
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (C.filter Pred).card by omega)
    have hrem : ((C.filter Pred) \ {a, b}).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff, ha, hb]), card_pair hab]; omega)
    obtain ⟨c, hc_mem⟩ := hrem
    obtain ⟨hc, hcn⟩ := mem_sdiff.mp hc_mem
    have hca : c ≠ a := fun e => hcn (by simp [e])
    have hcb : c ≠ b := fun e => hcn (by simp [e])
    obtain ⟨haC, haP⟩ := mem_filter.mp ha
    obtain ⟨hbC, hbP⟩ := mem_filter.mp hb
    obtain ⟨hcC, hcP⟩ := mem_filter.mp hc
    obtain ⟨Rab₀, hRab₀⟩ := hconn a haC b hbC
    let Rab := Rab₀.toPath
    have hRab_sub : ∀ z ∈ Rab.1.support, z ∈ C := fun z hz =>
      hRab₀ z (Walk.support_toPath_subset_support Rab₀ hz)
    obtain ⟨Rca₀, hRca₀⟩ := hconn c hcC a haC
    let Rca := Rca₀.toPath
    have hRca_sub : ∀ z ∈ Rca.1.support, z ∈ C := fun z hz =>
      hRca₀ z (Walk.support_toPath_subset_support Rca₀ hz)
    obtain ⟨m, P_c, hPc_p, hm_on, hPc_sub, hPc_first⟩ :=
      first_hit G (P := fun z => z ∈ Rab.1.support) Rca.1 Rca.2 Rab.1.start_mem_support
    let P_a := (Rab.1.takeUntil m hm_on).reverse
    let P_b := Rab.1.dropUntil m hm_on
    have hPa_p : P_a.IsPath := (Rab.2.takeUntil hm_on).reverse
    have hPb_p : P_b.IsPath := Rab.2.dropUntil hm_on
    have hPa_sub : ∀ z ∈ P_a.support, z ∈ F := fun z hz => hCF (hRab_sub z
      (Walk.support_takeUntil_subset_support Rab.1 hm_on (by simpa [P_a, Walk.support_reverse] using hz)))
    have hPb_sub : ∀ z ∈ P_b.support, z ∈ F := fun z hz => hCF (hRab_sub z
      (Walk.support_dropUntil_subset_support Rab.1 hm_on hz))
    have hPc_F : ∀ z ∈ P_c.support, z ∈ F := fun z hz => hCF (hRca_sub z (hPc_sub z hz))
    -- The three paths `P_a.reverse.append P_b`, `P_c.append P_a`, `P_c.append P_b` are simple paths!
    have hWab : (P_a.reverse.append P_b).IsPath := by
      have : P_a.reverse.append P_b = Rab.1 := by
        simp only [P_a, P_b, Walk.reverse_reverse, Walk.take_spec]
      rw [this]; exact Rab.2
    have hpath_append : ∀ {s' m' t' : α} (W₁ : G.Walk s' m') (W₂ : G.Walk m' t'),
        W₁.IsPath → W₂.IsPath → (∀ z, z ∈ W₁.support → z ∈ W₂.support → z = m') →
        (W₁.append W₂).IsPath := by
      intro s' m' t' W₁ W₂ h₁ h₂ hinter
      induction W₁ with
      | nil => exact h₂
      | @cons u v' w huv W' ih =>
        obtain ⟨h₁', huW'⟩ := (Walk.cons_isPath_iff huv W').mp h₁
        rw [Walk.cons_append, Walk.cons_isPath_iff]
        refine ⟨ih W₂ h₁' h₂ (fun z hz1 hz2 => hinter z (List.mem_cons_of_mem _ hz1) hz2), ?_⟩
        intro hu_in
        rw [Walk.mem_support_append_iff] at hu_in
        rcases hu_in with hu_in | hu_in
        · exact huW' hu_in
        · have hum := hinter u (List.mem_cons_self ..) hu_in
          subst u
          exact huW' W'.end_mem_support
    have hWca : (P_c.append P_a).IsPath :=
      hpath_append P_c P_a hPc_p hPa_p fun z hz1 hz2 =>
        hPc_first z hz1 (Walk.support_takeUntil_subset_support Rab.1 hm_on
          (by simpa [P_a, Walk.support_reverse] using hz2))
    have hWcb : (P_c.append P_b).IsPath :=
      hpath_append P_c P_b hPc_p hPb_p fun z hz1 hz2 =>
        hPc_first z hz1 (Walk.support_dropUntil_subset_support Rab.1 hm_on hz2)
    -- Check parities of `P_a.length`, `P_b.length`, `P_c.length`!
    have hlen_ab : (P_a.reverse.append P_b).length = P_a.length + P_b.length := by simp
    have hlen_ca : (P_c.append P_a).length = P_c.length + P_a.length := Walk.length_append ..
    have hlen_cb : (P_c.append P_b).length = P_c.length + P_b.length := Walk.length_append ..
    have hpos_ab : 0 < (P_a.reverse.append P_b).length :=
      Nat.pos_of_ne_zero (fun h => hab (Walk.eq_of_length_eq_zero h))
    have hpos_ca : 0 < (P_c.append P_a).length :=
      Nat.pos_of_ne_zero (fun h => hca (Walk.eq_of_length_eq_zero h))
    have hpos_cb : 0 < (P_c.append P_b).length :=
      Nat.pos_of_ne_zero (fun h => hcb (Walk.eq_of_length_eq_zero h))
    have hpar : Even (P_a.reverse.append P_b).length ∨
        Even (P_c.append P_a).length ∨ Even (P_c.append P_b).length := by
      simp only [Nat.even_iff, hlen_ab, hlen_ca, hlen_cb]; omega
    rcases hpar with he1 | he2 | he3
    · exact hno _ hWab he1 (by rw [Nat.even_iff] at he1; omega) (fun z hz => by
        rw [Walk.mem_support_append_iff] at hz
        exact hz.elim (fun h => hPa_sub z (by simpa [Walk.support_reverse] using h)) (hPb_sub z))
        haP hbP
    · exact hno _ hWca he2 (by rw [Nat.even_iff] at he2; omega) (fun z hz => by
        rw [Walk.mem_support_append_iff] at hz; exact hz.elim (hPc_F z) (hPa_sub z))
        hcP haP
    · exact hno _ hWcb he3 (by rw [Nat.even_iff] at he3; omega) (fun z hz => by
        rw [Walk.mem_support_append_iff] at hz; exact hz.elim (hPc_F z) (hPb_sub z))
        hcP hbP
  -- Helper: `arcs C G.Adj` is always even.
  have harcs_even : ∀ S : Finset α, Even (arcs S G.Adj) := by
    intro S
    -- Use `arcs S G.Adj = 2 * |E2|` via pairing `(u, w)` with `{u, w}`!
    let P2 := S.powersetCard 2
    let E2 := P2.filter (fun p => ∀ u ∈ p, ∀ w ∈ p, u ≠ w → G.Adj u w)
    refine ⟨E2.card, ?_⟩
    rw [← two_mul]
    unfold arcs
    have hrow (u : α) (hu : u ∈ S) :
        (∑ w ∈ S, if G.Adj u w then 1 else 0) = (E2.filter (fun p => u ∈ p)).card := by
      rw [← card_filter]; symm
      apply Finset.card_bij (fun p _ => (p.erase u).toList.headD u)
      · intro p hp
        obtain ⟨hpE, hup⟩ := mem_filter.mp hp
        obtain ⟨hpP, hadj⟩ := mem_filter.mp hpE
        obtain ⟨hsub, hc2⟩ := mem_powersetCard.mp hpP
        obtain ⟨w, hw⟩ := card_eq_one.mp (show (p.erase u).card = 1 by rw [card_erase_of_mem hup, hc2])
        have hhead : (p.erase u).toList.headD u = w := by rw [hw, toList_singleton]; rfl
        rw [hhead]
        have hwm : w ∈ p.erase u := by rw [hw]; simp
        exact mem_filter.mpr ⟨hsub (mem_of_mem_erase hwm),
          hadj u hup w (mem_of_mem_erase hwm) (ne_of_mem_erase hwm).symm⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp₁E, hu₁⟩ := mem_filter.mp hp₁
        obtain ⟨hp₂E, hu₂⟩ := mem_filter.mp hp₂
        have hc₁ := (mem_powersetCard.mp (mem_filter.mp hp₁E).1).2
        have hc₂ := (mem_powersetCard.mp (mem_filter.mp hp₂E).1).2
        obtain ⟨w₁, hw₁⟩ := card_eq_one.mp (show (p₁.erase u).card = 1 by rw [card_erase_of_mem hu₁, hc₁])
        obtain ⟨w₂, hw₂⟩ := card_eq_one.mp (show (p₂.erase u).card = 1 by rw [card_erase_of_mem hu₂, hc₂])
        rw [hw₁, hw₂, toList_singleton, toList_singleton] at heq
        change w₁ = w₂ at heq
        rw [← insert_erase hu₁, ← insert_erase hu₂, hw₁, hw₂, heq]
      · intro w hw
        obtain ⟨hwS, huw⟩ := mem_filter.mp hw
        have hmem : ({u, w} : Finset α) ∈ E2.filter (fun p => u ∈ p) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨by simp [insert_subset_iff, hu, hwS], card_pair huw.ne⟩, ?_⟩, by simp⟩
          intro a' ha' b' hb' hab'
          simp only [mem_insert, mem_singleton] at ha' hb'
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact (hab' rfl).elim
          · exact huw
          · exact huw.symm
          · exact (hab' rfl).elim
        refine ⟨{u, w}, hmem, ?_⟩
        have her : ({u, w} : Finset α).erase u = {w} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]
          exact ⟨fun ⟨hzu, h⟩ => h.resolve_left hzu, fun e => ⟨e ▸ huw.ne.symm, Or.inr e⟩⟩
        rw [her, toList_singleton]; rfl
    calc
      (∑ u ∈ S, ∑ w ∈ S, if G.Adj u w then 1 else 0)
        = ∑ u ∈ S, (E2.filter (fun p => u ∈ p)).card := sum_congr rfl hrow
      _ = ∑ p ∈ E2, (S.filter (fun u => u ∈ p)).card := by simp only [card_filter]; rw [sum_comm]
      _ = ∑ _p ∈ E2, 2 := sum_congr rfl fun p hp => by
            obtain ⟨hsub, hc2⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
            rw [show S.filter (fun u => u ∈ p) = p from ext fun z => by
              simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hsub h), hc2]
      _ = 2 * E2.card := by simp [mul_comm]
  -- Strong induction on `S.card` for all `S ⊆ F`.
  suffices hmain : ∀ n : ℕ, ∀ S : Finset α, S.card = n → S ⊆ F →
      arcs S G.Adj + 2 * (S.filter AdjP).card + 2 * (S.filter AdjQ).card ≤ 4 * S.card from
    hmain F.card F rfl Subset.rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSn hSF
    by_cases hS0 : S = ∅
    · subst S; simp [arcs]
    obtain ⟨u, huS⟩ := nonempty_iff_ne_empty.mpr hS0
    let C := S.filter (fun w => ∃ R : G.Walk u w, ∀ z ∈ R.support, z ∈ S)
    have hCS : C ⊆ S := filter_subset ..
    have hCF : C ⊆ F := hCS.trans hSF
    have huC : u ∈ C := mem_filter.mpr ⟨huS, .nil, by simp [huS]⟩
    have hC_pos : 0 < C.card := card_pos.mpr ⟨u, huC⟩
    have hno_cross : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨hxS, R, hR⟩ := mem_filter.mp hx
      obtain ⟨hyS, hynC⟩ := mem_sdiff.mp hy
      apply hynC
      refine mem_filter.mpr ⟨hyS, R.concat hxy, fun z hz => ?_⟩
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hz.elim (hR z) (fun e => e ▸ hyS)
    have hC_conn : ∀ a ∈ C, ∀ b ∈ C, ∃ R : G.Walk a b, ∀ z ∈ R.support, z ∈ C := by
      intro a ha b hb
      obtain ⟨_, Ra, hRa⟩ := mem_filter.mp ha
      obtain ⟨_, Rb, hRb⟩ := mem_filter.mp hb
      refine ⟨Ra.reverse.append Rb, fun z hz => ?_⟩
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · have hz' : z ∈ Ra.support := by simpa [Walk.support_reverse] using hz
        exact mem_filter.mpr ⟨hRa z hz', Ra.takeUntil z hz', fun t ht =>
          hRa t (Walk.support_takeUntil_subset_support Ra hz' ht)⟩
      · exact mem_filter.mpr ⟨hRb z hz, Rb.takeUntil z hz, fun t ht =>
          hRb t (Walk.support_takeUntil_subset_support Rb hz ht)⟩
    -- Prove the bound on the single connected component `C`!
    have hC_bound : arcs C G.Adj + 2 * (C.filter AdjP).card + 2 * (C.filter AdjQ).card ≤ 4 * C.card := by
      have hP2 : (C.filter AdjP).card ≤ 2 := hterm_le2 C AdjP hCF hC_conn hnoPP
      have hQ2 : (C.filter AdjQ).card ≤ 2 := hterm_le2 C AdjQ hCF hC_conn hnoQQ
      have hnoC_C : NoEvenOn G C := fun s p hp hsub heven =>
        hnoC s p hp (fun z hz => hCF (hsub z hz)) heven
      have h3bound : arcs C G.Adj ≤ 3 * (C.card - 1) := even_cycle_free_edge_bound G hnoC_C
      have hev := harcs_even C
      by_cases hC4 : 4 ≤ C.card
      · obtain ⟨k, hk⟩ := hev; omega
      · by_cases hC1 : C.card = 1
        · have hP1 : (C.filter AdjP).card ≤ 1 := (card_filter_le ..).trans (by omega)
          have hQ1 : (C.filter AdjQ).card ≤ 1 := (card_filter_le ..).trans (by omega)
          omega
        · by_cases hC2 : C.card = 2
          · obtain ⟨a, b, hab, hCeq⟩ := card_eq_two.mp hC2
            have haC : a ∈ C := by rw [hCeq]; simp
            have hbC : b ∈ C := by rw [hCeq]; simp
            obtain ⟨R, hR⟩ := hC_conn a haC b hbC
            let Rp := R.toPath
            have hRlen : Rp.1.length = 1 := by
              have hsub : Rp.1.support.toFinset ⊆ C := fun z hz =>
                hR z (Walk.support_toPath_subset_support R (List.mem_toFinset.mp hz))
              have hcard := card_le_card hsub
              rw [List.toFinset_card_of_nodup Rp.2.support_nodup, Walk.length_support] at hcard
              have hpos : 0 < Rp.1.length := Nat.pos_of_ne_zero (fun h => hab (Walk.eq_of_length_eq_zero h))
              omega
            have hab_adj : G.Adj a b := by
              have h01 := Rp.1.adj_getVert_succ (i := 0) (by omega)
              rw [Rp.1.getVert_zero] at h01
              have h1 : Rp.1.getVert 1 = b := by rw [← hRlen, Walk.getVert_length]
              rwa [h1] at h01
            have hnot_PQ (x y : α) (hx : x ∈ C) (hy : y ∈ C) (hxy : G.Adj x y)
                (hP : AdjP x) (hQ : AdjQ y) : False :=
              hnoPQ (.cons hxy .nil) (by rw [Walk.cons_isPath_iff]; exact ⟨.nil, by simp [hxy.ne]⟩)
                ⟨0, rfl⟩ (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact hCF hx; exact hCF hy)
                hP hQ
            have hPQ2 : (C.filter AdjP).card + (C.filter AdjQ).card ≤ 2 := by
              rw [hCeq]
              by_cases hPa : AdjP a <;> by_cases hPb : AdjP b <;>
                by_cases hQa : AdjQ a <;> by_cases hQb : AdjQ b
              all_goals
                first
                | exact (hnot_PQ a b haC hbC hab_adj hPa hQb).elim
                | exact (hnot_PQ b a hbC haC hab_adj.symm hPb hQa).elim
                | simp [filter_insert, filter_singleton, hab, hPa, hPb, hQa, hQb]
            omega
          · -- `C.card = 3`: if `arcs C ≤ 4` done immediately; if `arcs C = 6`, `C` is a triangle!
            have hC3 : C.card = 3 := by omega
            by_cases ha4 : arcs C G.Adj ≤ 4
            · omega
            · -- `arcs C = 6`, so every pair of distinct vertices in `C` is adjacent!
              obtain ⟨k, hk⟩ := hev
              have ha6 : arcs C G.Adj = 6 := by omega
              have hall_adj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y := by
                intro x hx y hy hxy
                by_contra hna
                -- Max possible arcs in a 3-vertex set missing `(x, y)` and `(y, x)` is `3*2 - 2 = 4`!
                have hle4 : arcs C G.Adj ≤ 4 := by
                  unfold arcs
                  have hrow (u : α) (hu : u ∈ C) :
                      (∑ w ∈ C, if G.Adj u w then 1 else 0) ≤
                        if u = x ∨ u = y then 1 else 2 := by
                    rw [← card_filter]
                    split_ifs with huxy
                    · rcases huxy with hux | huy
                      · subst u
                        have hsub : C.filter (G.Adj x) ⊆ (C.erase x).erase y := fun w hw => by
                          obtain ⟨hwC, hxw⟩ := mem_filter.mp hw
                          exact mem_erase.mpr ⟨fun e => hna (e ▸ hxw), mem_erase.mpr ⟨hxw.ne.symm, hwC⟩⟩
                        have := card_le_card hsub
                        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hC3] at this
                        exact this
                      · subst u
                        have hsub : C.filter (G.Adj y) ⊆ (C.erase y).erase x := fun w hw => by
                          obtain ⟨hwC, hyw⟩ := mem_filter.mp hw
                          exact mem_erase.mpr ⟨fun e => hna (e ▸ hyw).symm, mem_erase.mpr ⟨hyw.ne.symm, hwC⟩⟩
                        have := card_le_card hsub
                        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy, hx⟩), card_erase_of_mem hy, hC3] at this
                        exact this
                    · have hsub : C.filter (G.Adj u) ⊆ C.erase u := fun w hw =>
                        mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
                      have := card_le_card hsub
                      rw [card_erase_of_mem hu, hC3] at this; exact this
                  have h1 : (∑ u ∈ C, if u = x ∨ u = y then 1 else 2) = 4 := by
                    have hxy_sub : ({x, y} : Finset α) ⊆ C := by simp [insert_subset_iff, hx, hy]
                    rw [← sum_sdiff hxy_sub, sum_pair hxy]
                    have hrest : (∑ u ∈ C \ {x, y}, if u = x ∨ u = y then 1 else 2) = 2 * (C \ {x, y}).card := by
                      have hcongr : (∑ u ∈ C \ {x, y}, if u = x ∨ u = y then 1 else 2) =
                          ∑ _u ∈ C \ {x, y}, 2 := sum_congr rfl fun u hu => by
                        have hnot : ¬ (u = x ∨ u = y) := fun h =>
                          (mem_sdiff.mp hu).2 (by simp [h])
                        simp [hnot]
                      rw [hcongr, sum_const, smul_eq_mul, mul_comm]
                    rw [hrest, card_sdiff_of_subset hxy_sub, card_pair hxy, hC3]
                    simp
                  exact (sum_le_sum hrow).trans_eq h1
                omega
              -- In a triangle `C`, `|C_P| ≤ 1` and `|C_Q| ≤ 1` (any two distinct vertices have a length-2 path)!
              have hP1 : (C.filter AdjP).card ≤ 1 := by
                by_contra! hgt
                obtain ⟨p₁, hp₁, p₂, hp₂, h12⟩ := one_lt_card.mp hgt
                obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (C \ {p₁, p₂}).card by
                  rw [card_sdiff_of_subset (by simp [insert_subset_iff, (mem_filter.mp hp₁).1,
                    (mem_filter.mp hp₂).1]), card_pair h12]; omega)
                obtain ⟨hzC, hzn⟩ := mem_sdiff.mp hz
                have hz1 : z ≠ p₁ := fun e => hzn (by simp [e])
                have hz2 : z ≠ p₂ := fun e => hzn (by simp [e])
                have h1z := hall_adj p₁ (mem_filter.mp hp₁).1 z hzC hz1.symm
                have hz2a := hall_adj z hzC p₂ (mem_filter.mp hp₂).1 hz2
                exact hnoPP (.cons h1z (.cons hz2a .nil)) (by
                  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
                  exact ⟨⟨.nil, by simp [hz2]⟩, by simp [hz1.symm, h12]⟩)
                  ⟨1, rfl⟩ (by simp) (fun t ht => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at ht
                    rcases ht with rfl | rfl | rfl | h
                    · exact hCF (mem_filter.mp hp₁).1
                    · exact hCF hzC
                    · exact hCF (mem_filter.mp hp₂).1
                    · cases h)
                  (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2
              have hQ1 : (C.filter AdjQ).card ≤ 1 := by
                by_contra! hgt
                obtain ⟨q₁, hq₁, q₂, hq₂, h12⟩ := one_lt_card.mp hgt
                obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (C \ {q₁, q₂}).card by
                  rw [card_sdiff_of_subset (by simp [insert_subset_iff, (mem_filter.mp hq₁).1,
                    (mem_filter.mp hq₂).1]), card_pair h12]; omega)
                obtain ⟨hzC, hzn⟩ := mem_sdiff.mp hz
                have hz1 : z ≠ q₁ := fun e => hzn (by simp [e])
                have hz2 : z ≠ q₂ := fun e => hzn (by simp [e])
                have h1z := hall_adj q₁ (mem_filter.mp hq₁).1 z hzC hz1.symm
                have hz2a := hall_adj z hzC q₂ (mem_filter.mp hq₂).1 hz2
                exact hnoQQ (.cons h1z (.cons hz2a .nil)) (by
                  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
                  exact ⟨⟨.nil, by simp [hz2]⟩, by simp [hz1.symm, h12]⟩)
                  ⟨1, rfl⟩ (by simp) (fun t ht => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at ht
                    rcases ht with rfl | rfl | rfl | h
                    · exact hCF (mem_filter.mp hq₁).1
                    · exact hCF hzC
                    · exact hCF (mem_filter.mp hq₂).1
                    · cases h)
                  (mem_filter.mp hq₁).2 (mem_filter.mp hq₂).2
              omega
    -- Combine `C` with IH on `S \ C`!
    have hrem_card : (S \ C).card < n := by
      have := card_sdiff_add_card_eq_card hCS; omega
    have hrem_bound := ih (S \ C).card hrem_card (S \ C) rfl (sdiff_subset.trans hSF)
    have hS_split_arcs : arcs S G.Adj = arcs C G.Adj + arcs (S \ C) G.Adj := by
      unfold arcs
      rw [← sum_sdiff hCS]
      have h1 : (∑ x ∈ S \ C, ∑ y ∈ S, if G.Adj x y then 1 else 0) = arcs (S \ C) G.Adj := by
        unfold arcs
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_sdiff hCS]
        have hz : (∑ y ∈ C, if G.Adj x y then 1 else 0) = 0 :=
          sum_eq_zero fun y hy => ite_eq_right (fun h => hno_cross y hy x hx h.symm)
        omega
      have h2 : (∑ x ∈ C, ∑ y ∈ S, if G.Adj x y then 1 else 0) = arcs C G.Adj := by
        unfold arcs
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_sdiff hCS]
        have hz : (∑ y ∈ S \ C, if G.Adj x y then 1 else 0) = 0 :=
          sum_eq_zero fun y hy => ite_eq_right (hno_cross x hx y hy)
        omega
      rw [h1, h2, add_comm]; rfl
    have hP_split : (S.filter AdjP).card = (C.filter AdjP).card + ((S \ C).filter AdjP).card := by
      have hun : S.filter AdjP = C.filter AdjP ∪ (S \ C).filter AdjP := by
        ext z; simp only [mem_filter, mem_union, mem_sdiff]
        exact ⟨fun ⟨hzS, hP⟩ => by by_cases h : z ∈ C; exact Or.inl ⟨h, hP⟩; exact Or.inr ⟨⟨hzS, h⟩, hP⟩,
          fun h => h.elim (fun ⟨hzC, hP⟩ => ⟨hCS hzC, hP⟩) (fun ⟨⟨hzS, _⟩, hP⟩ => ⟨hzS, hP⟩)⟩
      rw [hun, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
        (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1)]
    have hQ_split : (S.filter AdjQ).card = (C.filter AdjQ).card + ((S \ C).filter AdjQ).card := by
      have hun : S.filter AdjQ = C.filter AdjQ ∪ (S \ C).filter AdjQ := by
        ext z; simp only [mem_filter, mem_union, mem_sdiff]
        exact ⟨fun ⟨hzS, hQ⟩ => by by_cases h : z ∈ C; exact Or.inl ⟨h, hQ⟩; exact Or.inr ⟨⟨hzS, h⟩, hQ⟩,
          fun h => h.elim (fun ⟨hzC, hQ⟩ => ⟨hCS hzC, hQ⟩) (fun ⟨⟨hzS, _⟩, hQ⟩ => ⟨hzS, hQ⟩)⟩
      rw [hun, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
        (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1)]
    have hcard_split : C.card + (S \ C).card = S.card := by
      rw [add_comm, card_sdiff_add_card_eq_card hCS]
    omega

/-- `u = 2, q = 2` cap (`2 * d - 3`): if `v` sees both `x, y`, `x, y` have `q = 2` common core
neighbors (so there is a unique second common core neighbor `w ≠ v`), `v` has no `B_3` pivot
neighbor, and no doubling of size `m + 2` exists, then `|coreTri v| ≤ 2 * d - 3`. -/
theorem ear_u2_q2_cap {e x y v : α}
    (he : e ∉ core G) (hx : x ∈ core G) (hy : y ∈ core G) (hv : v ∈ core G)
    (hex : G.Adj e x) (hey : G.Adj e y) (hxy : G.Adj x y)
    (heN : G.neighborFinset e = {x, y})
    (hvx_adj : G.Adj v x) (hvy_adj : G.Adj v y)
    (hq2 : (coreNeighbors G x ∩ coreNeighbors G y).card = 2)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ 2 * (coreNeighbors G v).card - 3 := by
  classical
  let N := coreNeighbors G v
  have hvx : v ≠ x := hvx_adj.ne
  have hvy : v ≠ y := hvy_adj.ne
  have hxN : x ∈ N := mem_filter.mpr ⟨hx, hvx_adj⟩
  have hyN : y ∈ N := mem_filter.mpr ⟨hy, hvy_adj⟩
  have hv_in : v ∈ coreNeighbors G x ∩ coreNeighbors G y :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨hv, hvx_adj.symm⟩, mem_filter.mpr ⟨hv, hvy_adj.symm⟩⟩
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp (show ((coreNeighbors G x ∩ coreNeighbors G y).erase v).card = 1 by
    rw [card_erase_of_mem hv_in, hq2])
  have hw_er : w ∈ (coreNeighbors G x ∩ coreNeighbors G y).erase v := by rw [hw_eq]; simp
  have hwv : w ≠ v := ne_of_mem_erase hw_er
  have hw_xy := mem_inter.mp (mem_of_mem_erase hw_er)
  have hwc : w ∈ core G := (mem_filter.mp hw_xy.1).1
  have hxw : G.Adj x w := (mem_filter.mp hw_xy.1).2
  have hyw : G.Adj y w := (mem_filter.mp hw_xy.2).2
  have hwx : w ≠ x := hxw.ne.symm
  have hwy : w ≠ y := hyw.ne.symm
  -- Helper: no vertex in `N \ {x, y, w}` can see BOTH `x` and `y`!
  have hno_both (z : α) (hz : z ∈ N \ {x, y, w}) : ¬ (G.Adj x z ∧ G.Adj y z) := by
    rintro ⟨hxz, hyz⟩
    obtain ⟨hzN, hzn⟩ := mem_sdiff.mp hz
    have hzc : z ∈ core G := (mem_filter.mp hzN).1
    have hzv : z ≠ v := ((mem_filter.mp hzN).2).ne.symm
    have hz_er : z ∈ (coreNeighbors G x ∩ coreNeighbors G y).erase v :=
      mem_erase.mpr ⟨hzv, mem_inter.mpr ⟨mem_filter.mpr ⟨hzc, hxz⟩, mem_filter.mpr ⟨hzc, hyz⟩⟩⟩
    rw [hw_eq, mem_singleton] at hz_er
    exact hzn (by simp [hz_er])
  -- Helper: any alternating path/cycle in `F := N \ {x, y, w}` giving `P₁, Q₁` disjoint in `F`
  -- contradicts `hno` via `ear_doubling_PQ`!
  by_cases hwN : w ∈ N
  · -- `w ∈ N`: apply `component_bound_two_terminals` on `F := N \ {x, y, w}` with `P₀ = {x, y}`, `Q₀ = {w}`!
    let F := N \ {x, y, w}
    have hF_card : F.card = N.card - 3 := by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff, hxN, hyN, hwN]),
        card_insert_of_notMem (by simp [hxy.ne, hwx.symm]), card_pair hwy.symm]
    have hF_sub : F ⊆ (core G).erase v := fun z hz => by
      have hzN := (mem_sdiff.mp hz).1
      exact mem_erase.mpr ⟨((mem_filter.mp hzN).2).ne.symm, (mem_filter.mp hzN).1⟩
    have hkill (P₁ Q₁ : Finset α) (hP₁ : P₁ ⊆ F) (hQ₁ : Q₁ ⊆ F) (hPQ₁ : Disjoint P₁ Q₁)
        (hQ1_pos : 1 ≤ Q₁.card)
        (hsupP₁ : ∀ z ∈ P₁, (∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) ∨
          (∃ a ∈ Q₁, G.Adj z a ∧ G.Adj z w))
        (hsupQ₁ : ∀ z ∈ Q₁, (∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) ∨
          (∃ a ∈ P₁, ∃ m ∈ ({x, y} : Finset α), G.Adj z a ∧ G.Adj z m)) : False := by
      let P₀ := P₁ ∪ {x, y}
      let Q₀ := insert w Q₁
      have hP₀sub : P₀ ⊆ (core G).erase v := union_subset (hP₁.trans hF_sub)
        (by simp [insert_subset_iff, hx, hy, hvx.symm, hvy.symm])
      have hQ₀sub : Q₀ ⊆ (core G).erase v := insert_subset (mem_erase.mpr ⟨hwv, hwc⟩) (hQ₁.trans hF_sub)
      have hPQ₀ : Disjoint P₀ Q₀ := by
        rw [Finset.disjoint_left]; intro z hzP hzQ
        rcases mem_insert.mp hzQ with rfl | hzQ₁
        · rcases mem_union.mp hzP with h1 | h2
          · exact (mem_sdiff.mp (hP₁ h1)).2 (by simp)
          · simp only [mem_insert, mem_singleton] at h2; exact h2.elim hwx hwy
        · rcases mem_union.mp hzP with h1 | h2
          · exact Finset.disjoint_left.mp hPQ₁ h1 hzQ₁
          · exact (mem_sdiff.mp (hQ₁ hzQ₁)).2 (by simp only [mem_insert, mem_singleton] at h2 ⊢; tauto)
      have hvP₀ : 2 ≤ (P₀.filter (G.Adj v)).card := by
        have hsub : ({x, y} : Finset α) ⊆ P₀.filter (G.Adj v) := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨mem_union_right _ (by simp), hvx_adj⟩
          · exact mem_filter.mpr ⟨mem_union_right _ (by simp), hvy_adj⟩
        exact (card_pair hxy.ne).symm ▸ card_le_card hsub
      have hvQ₀ : 2 ≤ (Q₀.filter (G.Adj v)).card := by
        have hsub : insert w Q₁ ⊆ Q₀.filter (G.Adj v) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hzQ₁
          · exact mem_filter.mpr ⟨mem_insert_self .., (mem_filter.mp hwN).2⟩
          · exact mem_filter.mpr ⟨mem_insert_of_mem hzQ₁, (mem_filter.mp (mem_sdiff.mp (hQ₁ hzQ₁)).1).2⟩
        have hw_nQ : w ∉ Q₁ := fun hm => (mem_sdiff.mp (hQ₁ hm)).2 (by simp)
        have h2 : 2 ≤ (insert w Q₁).card := by rw [card_insert_of_notMem hw_nQ]; omega
        exact h2.trans (card_le_card hsub)
      apply hno
      exact ear_doubling_PQ G he hv hvx hvy hex hey hxy.ne heN hnopiv
        hP₀sub hQ₀sub hPQ₀ (mem_union_right _ (by simp)) (mem_union_right _ (by simp)) hvP₀ hvQ₀
        (fun z hz => by
          rcases mem_union.mp hz with hzP₁ | hzxy
          · rcases hsupP₁ z hzP₁ with ⟨a, ha, b, hb, hab, hza, hzb⟩ | ⟨a, ha, hza, hzw⟩
            · exact ⟨a, b, hza, hzb, hab, Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_of_mem hb)⟩
            · exact ⟨a, w, hza, hzw, fun e => (mem_sdiff.mp (hQ₁ ha)).2 (by simp [e]),
                Or.inl (mem_insert_of_mem ha), Or.inl (mem_insert_self ..)⟩
          · simp only [mem_insert, mem_singleton] at hzxy
            rcases hzxy with rfl | rfl
            · exact ⟨e, w, hex.symm, hxw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩
            · exact ⟨e, w, hey.symm, hyw, fun h => he (h ▸ hwc), Or.inr he, Or.inl (mem_insert_self ..)⟩)
        (fun z hz => by
          rcases mem_insert.mp hz with rfl | hzQ₁
          · exact ⟨x, y, hxw.symm, hyw.symm, hxy.ne,
              Or.inl (mem_union_right _ (by simp)), Or.inl (mem_union_right _ (by simp))⟩
          · rcases hsupQ₁ z hzQ₁ with ⟨a, ha, b, hb, hab, hza, hzb⟩ | ⟨a, ha, m, hm, hza, hzm⟩
            · exact ⟨a, b, hza, hzb, hab, Or.inl (mem_union_left _ ha), Or.inl (mem_union_left _ hb)⟩
            · exact ⟨a, m, hza, hzm, fun e => (mem_sdiff.mp (hP₁ ha)).2 (by
                simp only [mem_insert, mem_singleton] at hm ⊢; subst e; tauto),
                Or.inl (mem_union_left _ ha), Or.inl (mem_union_right _ hm)⟩)
    -- Verify the 4 hypotheses of `component_bound_two_terminals` on `F` with `AdjP z := G.Adj x z ∨ G.Adj y z`, `AdjQ z := G.Adj w z`!
    let AdjP (z : α) : Prop := G.Adj x z ∨ G.Adj y z
    let AdjQ (z : α) : Prop := G.Adj w z
    have hpath_color : ∀ {s t : α} (R : G.Walk s t) (hRp : R.IsPath) (hRsub : ∀ z ∈ R.support, z ∈ F)
        (b0 : Bool),
        let P₁ := ((range (R.length + 1)).filter (fun i => decide (i % 2 = 0) = b0)).image R.getVert
        let Q₁ := ((range (R.length + 1)).filter (fun i => decide (i % 2 = 0) = !b0)).image R.getVert
        P₁ ⊆ F ∧ Q₁ ⊆ F ∧ Disjoint P₁ Q₁ ∧
        (∀ i ≤ R.length, (decide (i % 2 = 0) = b0 → R.getVert i ∈ P₁) ∧
          (decide (i % 2 = 0) = !b0 → R.getVert i ∈ Q₁)) ∧
        (∀ i, 0 < i → i < R.length →
          (decide (i % 2 = 0) = b0 → ∃ a ∈ Q₁, ∃ b ∈ Q₁, a ≠ b ∧ G.Adj (R.getVert i) a ∧ G.Adj (R.getVert i) b) ∧
          (decide (i % 2 = 0) = !b0 → ∃ a ∈ P₁, ∃ b ∈ P₁, a ≠ b ∧ G.Adj (R.getVert i) a ∧ G.Adj (R.getVert i) b)) := by
      intro s t R hRp hRsub b0
      dsimp only
      have hinj {i j : ℕ} (hi : i ≤ R.length) (hj : j ≤ R.length) (heq : R.getVert i = R.getVert j) : i = j :=
        hRp.getVert_injOn hi hj heq
      refine ⟨fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hRsub _ (R.getVert_mem_support i),
        fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hRsub _ (R.getVert_mem_support i), ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
        obtain ⟨j, hj, heq⟩ := mem_image.mp h2
        have h1' := mem_filter.mp hi; have h2' := mem_filter.mp hj
        have hij := hinj (by have := mem_range.mp h2'.1; omega) (by have := mem_range.mp h1'.1; omega) heq
        rw [hij] at h2'
        have := h1'.2.symm.trans h2'.2; cases b0 <;> simp at this
      · intro i hi
        exact ⟨fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩),
          fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)⟩
      · intro i hi0 hiL
        have hprev := (R.adj_getVert_succ (i := i - 1) (by omega)).symm
        rw [show i - 1 + 1 = i by omega] at hprev
        have hnext := R.adj_getVert_succ (i := i) hiL
        have hne : R.getVert (i - 1) ≠ R.getVert (i + 1) := fun e => by
          have := hinj (by omega) (by omega) e; omega
        have hflip1 : decide ((i - 1) % 2 = 0) = !decide (i % 2 = 0) := by
          by_cases h : i % 2 = 0
          · simp [h, show (i - 1) % 2 ≠ 0 by omega]
          · simp [h, show (i - 1) % 2 = 0 by omega]
        have hflip2 : decide ((i + 1) % 2 = 0) = !decide (i % 2 = 0) := by
          by_cases h : i % 2 = 0
          · simp [h, show (i + 1) % 2 ≠ 0 by omega]
          · simp [h, show (i + 1) % 2 = 0 by omega]
        exact ⟨fun hb => ⟨R.getVert (i - 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip1, hb]⟩),
            R.getVert (i + 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip2, hb]⟩),
            hne, hprev, hnext⟩,
          fun hb => ⟨R.getVert (i - 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip1, hb, Bool.not_not]⟩),
            R.getVert (i + 1), mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hflip2, hb, Bool.not_not]⟩),
            hne, hprev, hnext⟩⟩
    have hnoC : NoEvenOn G F := by
      intro s C hC hCsub hCeven
      have hlen4 : 4 ≤ C.length := by have := hC.three_le_length; rw [Nat.even_iff] at hCeven; omega
      have hinj {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (heq : C.getVert i = C.getVert j) : i = j :=
        hC.getVert_injOn' (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) heq
      let P₁ := ((range C.length).filter (fun i => i % 2 = 0)).image C.getVert
      let Q₁ := ((range C.length).filter (fun i => i % 2 = 1)).image C.getVert
      have hcross (b : ℕ) (hb : b ≤ 1) :
          ∀ z ∈ ((range C.length).filter (fun i => i % 2 = b)).image C.getVert,
            ∃ a ∈ ((range C.length).filter (fun i => i % 2 = 1 - b)).image C.getVert,
            ∃ u ∈ ((range C.length).filter (fun i => i % 2 = 1 - b)).image C.getVert,
              a ≠ u ∧ G.Adj z a ∧ G.Adj z u := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        let j := if i = 0 then C.length - 1 else i - 1
        let k := if i + 1 = C.length then 0 else i + 1
        have hj : j < C.length := by dsimp [j]; split <;> omega
        have hk : k < C.length := by dsimp [k]; split <;> omega
        have hjp : j % 2 = 1 - b := by dsimp [j]; split <;> (rw [Nat.even_iff] at hCeven; omega)
        have hkp : k % 2 = 1 - b := by dsimp [k]; split <;> (rw [Nat.even_iff] at hCeven; omega)
        have hjk : j ≠ k := by dsimp [j, k]; split <;> split <;> omega
        have haj : G.Adj (C.getVert i) (C.getVert j) := by
          dsimp [j]; split
          · rename_i hi0; subst i
            have h := (C.adj_getVert_succ (i := C.length - 1) (by omega)).symm
            rw [show C.length - 1 + 1 = C.length by omega, Walk.getVert_length] at h
            rw [C.getVert_zero]; exact h
          · have h := (C.adj_getVert_succ (i := i - 1) (by omega)).symm
            rwa [show i - 1 + 1 = i by omega] at h
        have hak : G.Adj (C.getVert i) (C.getVert k) := by
          dsimp [k]; split
          · rename_i hi1
            have h := C.adj_getVert_succ (i := i) hiL
            rw [hi1, Walk.getVert_length] at h
            rw [C.getVert_zero]; exact h
          · exact C.adj_getVert_succ (i := i) hiL
        exact ⟨C.getVert j, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hj, hjp⟩),
          C.getVert k, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hk, hkp⟩),
          fun e => hjk (hinj hj hk e), haj, hak⟩
      exact hkill P₁ Q₁
        (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hCsub _ (C.getVert_mem_support i))
        (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hCsub _ (C.getVert_mem_support i))
        (by rw [Finset.disjoint_left]; intro z h1 h2
            obtain ⟨i, hi, rfl⟩ := mem_image.mp h1; obtain ⟨j, hj, heq⟩ := mem_image.mp h2
            have := hinj (mem_range.mp (mem_filter.mp hj).1) (mem_range.mp (mem_filter.mp hi).1) heq
            have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega)
        (card_pos.mpr ⟨C.getVert 1, mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩)⟩)
        (fun z hz => Or.inl (hcross 0 (by decide) z hz))
        (fun z hz => Or.inl (hcross 1 (by decide) z hz))
    have hnoPP : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Even R.length → 2 ≤ R.length →
        (∀ z ∈ R.support, z ∈ F) → AdjP s → AdjP t → False := by
      intro s t R hRp hReven hR2 hRsub hsP htP
      -- Put even indices (`0, 2, ..., R.length`) in `Q₁` (`b0 = false`) and odd indices in `P₁`!
      obtain ⟨hPsub, hQsub, hPQ, hmem, hint⟩ := hpath_color R hRp hRsub false
      refine hkill _ _ hPsub hQsub hPQ
        (card_pos.mpr ⟨R.getVert 0, (hmem 0 (by omega)).2 (by decide)⟩) ?_ ?_
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have h0 : 0 < i := by
          by_contra! h; have hi0 : i = 0 := by omega
          rw [hi0] at hip; simp at hip
        have hL : i < R.length := by
          by_contra! h; have hiL' : i = R.length := by omega
          rw [hiL'] at hip; rw [Nat.even_iff] at hReven; simp [hReven] at hip
        exact Or.inl ((hint i h0 hL).1 hip)
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        by_cases h0 : i = 0
        · subst i
          have hm : ∃ m ∈ ({x, y} : Finset α), G.Adj (R.getVert 0) m := by
            rw [R.getVert_zero]
            exact hsP.elim (fun h => ⟨x, by simp, h.symm⟩) (fun h => ⟨y, by simp, h.symm⟩)
          obtain ⟨m, hmM, hGm⟩ := hm
          exact Or.inr ⟨R.getVert 1, (hmem 1 (by omega)).1 (by decide), m, hmM,
            R.adj_getVert_succ (i := 0) (by omega), hGm⟩
        · by_cases hL : i = R.length
          · subst i
            have hm : ∃ m ∈ ({x, y} : Finset α), G.Adj (R.getVert R.length) m := by
              rw [R.getVert_length]
              exact htP.elim (fun h => ⟨x, by simp, h.symm⟩) (fun h => ⟨y, by simp, h.symm⟩)
            obtain ⟨m, hmM, hGm⟩ := hm
            have hprev := (R.adj_getVert_succ (i := R.length - 1) (by omega)).symm
            rw [show R.length - 1 + 1 = R.length by omega] at hprev
            exact Or.inr ⟨R.getVert (R.length - 1),
              (hmem (R.length - 1) (by omega)).1 (by rw [Nat.even_iff] at hReven; simp [show (R.length - 1) % 2 ≠ 0 by omega]),
              m, hmM, hprev, hGm⟩
          · exact Or.inl ((hint i (by omega) (by omega)).2 hip)
    have hnoQQ : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Even R.length → 2 ≤ R.length →
        (∀ z ∈ R.support, z ∈ F) → AdjQ s → AdjQ t → False := by
      intro s t R hRp hReven hR2 hRsub hsQ htQ
      -- Put even indices (`0, 2, ..., R.length`) in `P₁` (`b0 = true`) and odd indices (`1, ...`) in `Q₁`!
      obtain ⟨hPsub, hQsub, hPQ, hmem, hint⟩ := hpath_color R hRp hRsub true
      refine hkill _ _ hPsub hQsub hPQ
        (card_pos.mpr ⟨R.getVert 1, (hmem 1 (by omega)).2 (by decide)⟩) ?_ ?_
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        by_cases h0 : i = 0
        · subst i
          exact Or.inr ⟨R.getVert 1, (hmem 1 (by omega)).2 (by decide),
            R.adj_getVert_succ (i := 0) (by omega), by rw [R.getVert_zero]; exact hsQ.symm⟩
        · by_cases hL : i = R.length
          · subst i
            have hprev := (R.adj_getVert_succ (i := R.length - 1) (by omega)).symm
            rw [show R.length - 1 + 1 = R.length by omega] at hprev
            exact Or.inr ⟨R.getVert (R.length - 1),
              (hmem (R.length - 1) (by omega)).2 (by rw [Nat.even_iff] at hReven; simp [show (R.length - 1) % 2 ≠ 0 by omega]),
              hprev, by rw [R.getVert_length]; exact htQ.symm⟩
          · exact Or.inl ((hint i (by omega) (by omega)).1 hip)
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have h0 : 0 < i := by
          by_contra! h; have hi0 : i = 0 := by omega
          rw [hi0] at hip; simp at hip
        have hL : i < R.length := by
          by_contra! h; have hiL' : i = R.length := by omega
          rw [hiL'] at hip; rw [Nat.even_iff] at hReven; simp [hReven] at hip
        exact Or.inl ((hint i h0 hL).2 hip)
    have hnoPQ : ∀ {s t : α} (R : G.Walk s t), R.IsPath → Odd R.length →
        (∀ z ∈ R.support, z ∈ F) → AdjP s → AdjQ t → False := by
      intro s t R hRp hRodd hRsub hsP htQ
      -- `s` at `0` gets `Q₁` (`b0 = false`), `t` at `R.length` (odd!) gets `P₁`!
      obtain ⟨k, hRk⟩ := hRodd
      obtain ⟨hPsub, hQsub, hPQ, hmem, hint⟩ := hpath_color R hRp hRsub false
      refine hkill _ _ hPsub hQsub hPQ
        (card_pos.mpr ⟨R.getVert 0, (hmem 0 (by omega)).2 (by decide)⟩) ?_ ?_
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have h0 : 0 < i := by
          by_contra! h; have hi0 : i = 0 := by omega
          rw [hi0] at hip; simp at hip
        by_cases hL : i = R.length
        · subst i
          have hprev := (R.adj_getVert_succ (i := R.length - 1) (by omega)).symm
          rw [show R.length - 1 + 1 = R.length by omega] at hprev
          exact Or.inr ⟨R.getVert (R.length - 1),
            (hmem (R.length - 1) (by omega)).2 (by simp [show (R.length - 1) % 2 = 0 by omega]),
            hprev, by rw [R.getVert_length]; exact htQ.symm⟩
        · exact Or.inl ((hint i h0 (by omega)).1 hip)
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        obtain ⟨hir, hip⟩ := mem_filter.mp hi
        have hiL := mem_range.mp hir
        have hL : i < R.length := by
          by_contra! h; have hiL' : i = R.length := by omega
          rw [hiL'] at hip; simp [show R.length % 2 ≠ 0 by omega] at hip
        by_cases h0 : i = 0
        · subst i
          have hm : ∃ m ∈ ({x, y} : Finset α), G.Adj (R.getVert 0) m := by
            rw [R.getVert_zero]
            exact hsP.elim (fun h => ⟨x, by simp, h.symm⟩) (fun h => ⟨y, by simp, h.symm⟩)
          obtain ⟨m, hmM, hGm⟩ := hm
          exact Or.inr ⟨R.getVert 1, (hmem 1 (by omega)).1 (by decide), m, hmM,
            R.adj_getVert_succ (i := 0) (by omega), hGm⟩
        · exact Or.inl ((hint i (by omega) hL).2 hip)
    have hcomp := component_bound_two_terminals G F AdjP AdjQ hnoC hnoPP hnoQQ hnoPQ
    -- Expand `arcs N G.Adj` on `N = insert x (insert y (insert w F))`.
    have hN_eq : N = insert x (insert y (insert w F)) := by
      ext z; simp only [F, mem_insert, mem_sdiff, mem_singleton]
      by_cases hzx : z = x; · subst z; simp [hxN]
      by_cases hzy : z = y; · subst z; simp [hyN]
      by_cases hzw : z = w; · subst z; simp [hwN]
      simp [hzx, hzy, hzw]
    have hwF : w ∉ F := fun h => (mem_sdiff.mp h).2 (by simp)
    have hyF : y ∉ F := fun h => (mem_sdiff.mp h).2 (by simp)
    have hxF : x ∉ F := fun h => (mem_sdiff.mp h).2 (by simp)
    have hywF : y ∉ insert w F := by simp [hwy.symm, hyF]
    have hxywF : x ∉ insert y (insert w F) := by simp [hxy.ne, hwx.symm, hxF]
    have harcs_N : arcs N G.Adj = arcs F G.Adj + 2 * (F.filter (G.Adj x)).card +
        2 * (F.filter (G.Adj y)).card + 2 * (F.filter (G.Adj w)).card + 6 := by
      unfold arcs
      rw [hN_eq, sum_insert hxywF, sum_insert hywF, sum_insert hwF]
      simp_rw [sum_insert hxywF, sum_insert hywF, sum_insert hwF]
      simp only [G.loopless.irrefl, ↓reduceIte, hxy, hxy.symm, hxw, hxw.symm, hyw, hyw.symm, zero_add]
      have sF : (∑ a ∈ F, ((if G.Adj a x then 1 else 0) + ((if G.Adj a y then 1 else 0) +
          ((if G.Adj a w then 1 else 0) + ∑ b ∈ F, if G.Adj a b then 1 else 0)))) =
          (F.filter (G.Adj x)).card + (F.filter (G.Adj y)).card + (F.filter (G.Adj w)).card +
          ∑ a ∈ F, ∑ b ∈ F, if G.Adj a b then 1 else 0 := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, card_filter, card_filter, card_filter]
        have s1 : (∑ a ∈ F, if G.Adj a x then 1 else 0) = ∑ a ∈ F, if G.Adj x a then 1 else 0 :=
          sum_congr rfl fun a _ => by simp [G.adj_comm]
        have s2 : (∑ a ∈ F, if G.Adj a y then 1 else 0) = ∑ a ∈ F, if G.Adj y a then 1 else 0 :=
          sum_congr rfl fun a _ => by simp [G.adj_comm]
        have s3 : (∑ a ∈ F, if G.Adj a w then 1 else 0) = ∑ a ∈ F, if G.Adj w a then 1 else 0 :=
          sum_congr rfl fun a _ => by simp [G.adj_comm]
        rw [s1, s2, s3]; omega
      rw [card_filter, card_filter, card_filter] at sF ⊢
      have s1 : (∑ b ∈ F, if G.Adj x b then 1 else 0) = (F.filter (G.Adj x)).card := by rw [card_filter]
      have s2 : (∑ b ∈ F, if G.Adj y b then 1 else 0) = (F.filter (G.Adj y)).card := by rw [card_filter]
      have s3 : (∑ b ∈ F, if G.Adj w b then 1 else 0) = (F.filter (G.Adj w)).card := by rw [card_filter]
      rw [sF, s1, s2, s3]; omega
    have hxy_disj : (F.filter (G.Adj x)).card + (F.filter (G.Adj y)).card = (F.filter AdjP).card := by
      have hun : F.filter AdjP = F.filter (G.Adj x) ∪ F.filter (G.Adj y) := by
        ext z; simp only [AdjP, mem_filter, mem_union]; tauto
      rw [hun, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
        hno_both z (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)]
    have htri := coreTri_arcs G v
    change 2 * (coreTri G v).card ≤ arcs N G.Adj at htri
    have hN3 : 3 ≤ N.card := by
      have hsub : ({x, y, w} : Finset α) ⊆ N := by simp [insert_subset_iff, hxN, hyN, hwN]
      have := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hxy.ne, hwx.symm]), card_pair hwy.symm] at this; exact this
    have hNcard : N.card = (coreNeighbors G v).card := rfl
    have hAdjQ_eq : F.filter AdjQ = F.filter (G.Adj w) := rfl
    rw [hAdjQ_eq] at hcomp
    omega
  · -- `w ∉ N`: reuse `ear_u2_outside_common_cap`!
    have hBoth0 : ((coreNeighbors G v \ {x, y}).filter (fun z => G.Adj x z ∧ G.Adj y z)).card ≤ 1 := by
      have hempty : (coreNeighbors G v \ {x, y}).filter (fun z => G.Adj x z ∧ G.Adj y z) = ∅ := by
        ext z; simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨⟨hzN, hzn⟩, hxz, hyz⟩
        have hzw : z ≠ w := fun e => hwN (e ▸ hzN)
        exact hno_both z (mem_sdiff.mpr ⟨hzN, by simp [hzn, hzw]⟩) ⟨hxz, hyz⟩
      rw [hempty, card_empty]; omega
    have hcap := ear_u2_outside_common_cap G he hx hy hv hwc hex hey hxy heN hvx_adj hvy_adj
      hwv hxw hyw hwN hBoth0 hnopiv hno
    have hN2 : 2 ≤ (coreNeighbors G v).card := one_lt_card.mpr ⟨x, hxN, y, hyN, hxy.ne⟩
    by_cases h2 : (coreNeighbors G v).card = 2
    · have hle : (coreTri G v).card ≤ (coreNeighbors G v).card.choose 2 := by
        obtain ⟨hTc, hTsub, _⟩ := coreTri_image_subset_adjPairs G v
        rw [hTc]; exact (card_le_card hTsub).trans (by rw [card_powersetCard])
      rw [h2] at hle ⊢; norm_num at hle; omega
    · omega

end WrittenOnTheWallII.GraphConjecture384b
