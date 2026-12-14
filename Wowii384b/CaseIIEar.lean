module

public import Wowii384b.Reduction

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Keeping exactly the edges of triangles makes the unique vertex of count one
an ear. Every vertex of larger count still has degree at least three. -/
theorem caseII_to_ear (hII : CaseIICore G) (h1 : 1 ∈ counts G) :
    ∃ (H : SimpleGraph α) (_ : DecidableRel H.Adj),
      (∀ S, Feasible H S → Feasible G S) ∧ counts H = counts G ∧ EarCore H ∧
      ∃ e, lowTri H = {e} := by
  classical
  let P := fun x y : α => ∃ s ∈ G.cliqueFinset 3, x ∈ s ∧ y ∈ s
  have hs : ∀ x y, P x y → P y x := by
    rintro x y ⟨s, ht, hx, hy⟩
    exact ⟨s, ht, hy, hx⟩
  have hk : ∀ s ∈ G.cliqueFinset 3, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → P x y :=
    fun s ht _ hx _ hy _ => ⟨s, ht, hx, hy⟩
  let H := subGraph G P hs
  have ht : ∀ x, H.numTrianglesAtVertex x = G.numTrianglesAtVertex x :=
    numTriangles_subGraph_eq G hk
  have hc : counts H = counts G := counts_subGraph_eq G hk
  obtain ⟨e, -, he⟩ := mem_image.mp h1
  have hpos {v : α} (hv : 0 < G.numTrianglesAtVertex v) : v ∈ core G :=
    (mem_core G).mpr (by by_contra! h; exact hv.ne' (hII.low_zero v h))
  have heG : e ∈ core G := hpos (by omega)
  have heH : e ∉ core H := by
    obtain ⟨t, hts⟩ := card_eq_one.mp (show (trianglesThrough G e).card = 1 from he)
    have htm : t ∈ trianglesThrough G e := by simp [hts]
    have hsub : H.neighborFinset e ⊆ t.erase e := by
      intro y hy
      obtain ⟨hey, u, hu, heu, hyu⟩ := (H.mem_neighborFinset ..).mp hy
      have hut : u = t := mem_singleton.mp (hts ▸
        (show u ∈ trianglesThrough G e from mem_filter.mpr ⟨hu, heu⟩))
      exact mem_erase.mpr ⟨hey.ne.symm, hut ▸ hyu⟩
    have hle := card_le_card hsub
    obtain ⟨hcl, hem⟩ := (mem_trianglesThrough G).mp htm
    rw [card_neighborFinset_eq_degree, card_erase_of_mem hem, hcl.card_eq] at hle
    rw [mem_core]; omega
  have hsub : core H ⊆ core G := by
    intro v hv
    have hd := card_le_card (show H.neighborFinset v ⊆ G.neighborFinset v from
      fun u hu => (G.mem_neighborFinset ..).mpr ((H.mem_neighborFinset ..).mp hu).1)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hd
    exact (mem_core G).mpr (((mem_core H).mp hv).trans hd)
  have hge {v : α} (hv : v ∈ core G) (hne : v ≠ e) : 2 ≤ H.numTrianglesAtVertex v := by
    rw [ht]
    have hne1 : G.numTrianglesAtVertex v ≠ 1 := fun ht1 =>
      hne (hII.inj_counts hv heG (ht1.trans he.symm))
    have := hII.pos_counts v hv
    omega
  have hcore : core H = (core G).erase e := by
    ext v
    exact ⟨fun hv => mem_erase.mpr ⟨fun h => heH (h ▸ hv), hsub hv⟩,
      fun hv => mem_core_of_triangles H (hge (mem_of_mem_erase hv) (ne_of_mem_erase hv))⟩
  have heL : e ∈ lowTri H := (mem_lowTri H).mpr ⟨heH, by rw [ht, he]; decide⟩
  have hL : lowTri H = {e} := by
    ext v
    rw [mem_singleton]
    refine ⟨fun hv => ?_, fun h => h ▸ heL⟩
    have ht1 := lowTri_count_eq_one H hv
    rw [ht] at ht1
    exact hII.inj_counts (hpos (by omega)) heG (ht1.trans he.symm)
  have hadj {v u : α} (h : H.Adj v u) : 0 < H.numTrianglesAtVertex u := by
    rw [ht]
    obtain ⟨s, hs', -, hu⟩ := h.2
    exact card_pos.mpr (show (trianglesThrough G u).Nonempty from ⟨s, mem_filter.mpr ⟨hs', hu⟩⟩)
  refine ⟨H, inferInstance, fun _ h => feasible_of_subGraph G h, hc, ?_, e, hL⟩
  refine ⟨?_, ?_, fun v hv => hge (hsub hv) (fun h => heH (h ▸ hv)), ⟨e, heL⟩, ?_, ?_, ?_⟩
  · rw [hc, hcore, card_erase_of_mem heG, hII.card_eq]
    have : 0 < (core G).card := card_pos.mpr ⟨e, heG⟩
    omega
  · intro u hu v hv huv
    exact hII.inj_counts (hsub hu) (hsub hv) ((ht u).symm.trans (huv.trans (ht v)))
  · intro x hx
    obtain ⟨p, q, hp, hq, hpq, hN, -⟩ := lowTri_shape H hx
    rw [hL, mem_singleton] at hx
    subst x
    have hh {u : α} (hu : H.Adj e u) : u ∈ core H := by
      by_contra hn
      exact hu.ne.symm (mem_singleton.mp (hL ▸
        (show u ∈ lowTri H from (mem_lowTri H).mpr ⟨hn, hadj hu⟩)))
    exact ⟨p, q, hh hp, hh hq, hp, hq, hpq, hN⟩
  · simp [hL]
  · intro v _
    ext u
    simp only [mem_sdiff, mem_neighborFinset, mem_filter, mem_lowTri]
    exact ⟨fun h => ⟨⟨h.2, hadj h.1⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩

end WrittenOnTheWallII.GraphConjecture384b
