module

public import Wowii384b.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem closed_eq_univ (h : G.Connected) {A : Set α} (ha : A.Nonempty)
    (hc : ∀ ⦃v w⦄, v ∈ A → G.Adj v w → w ∈ A) : A = Set.univ := by
  obtain ⟨a, ha⟩ := ha
  have walkClosed {v w : α} (p : G.Walk v w) (hv : v ∈ A) : w ∈ A := by
    induction p with
    | nil => exact hv
    | cons hadj _ ih => exact ih (hc hv hadj)
  exact Set.eq_univ_iff_forall.mpr fun w =>
    (h.preconnected a w).elim fun p => walkClosed p ha

theorem neighbors_of_degree_le_two {v a b : α} (hd : G.degree v ≤ 2)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    G.neighborFinset v = {a, b} := by
  apply (eq_of_subset_of_card_le (s := {a, b}) (t := G.neighborFinset v) ?_ ?_).symm
  · simp [insert_subset_iff, ha, hb]
  · simpa [hab] using hd

theorem triangle_shape {v : α} {s : Finset α} (hs : s ∈ trianglesThrough G v) :
    ∃ a b : α, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ s = {v, a, b} := by
  obtain ⟨hc, hv⟩ := (mem_trianglesThrough G).mp hs
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (s.erase v).card = 2 by
    simp [card_erase_of_mem hv, hc.card_eq])
  have ha' : a ∈ s.erase v := by rw [he]; simp
  have hb' : b ∈ s.erase v := by rw [he]; simp
  have ha := mem_of_mem_erase ha'
  have hb := mem_of_mem_erase hb'
  exact ⟨a, b, hc.isClique hv ha (ne_of_mem_erase ha').symm,
    hc.isClique hv hb (ne_of_mem_erase hb').symm, hc.isClique ha hb hab,
    by rw [← insert_erase hv, he]⟩

theorem triangle_mem {v a b : α} (ha : G.Adj v a) (hb : G.Adj v b) (hab : G.Adj a b) :
    {v, a, b} ∈ trianglesThrough G v := by
  apply (mem_trianglesThrough G).mpr
  refine ⟨⟨?_, by simp [ha.ne, hb.ne, hab.ne]⟩, by simp⟩
  intro x hx y hy hxy
  change x ∈ ({v, a, b} : Finset α) at hx
  change y ∈ ({v, a, b} : Finset α) at hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | assumption | apply Adj.symm; assumption

theorem low_triangle_unique {v : α} (hd : G.degree v ≤ 2) {s t : Finset α}
    (hs : s ∈ trianglesThrough G v) (ht : t ∈ trianglesThrough G v) : s = t := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := triangle_shape G hs
  obtain ⟨c, d, hc, hcd, hn, rfl⟩ := triangle_shape G ht
  rw [← neighbors_of_degree_le_two G hd ha hb hab.ne,
    ← neighbors_of_degree_le_two G hd hc hcd hn.ne]

theorem singleton_feasible (h : G.Connected) (hn : 2 < Fintype.card α) :
    ∃ S, Feasible G S ∧ S.card = 1 := by
  have hex : ∃ v, 2 ≤ G.degree v := by
    by_contra! hd
    obtain ⟨a, _, b, _, hab⟩ := one_lt_card.mp (show 1 < (univ : Finset α).card by
      simpa using (show 1 < Fintype.card α by omega))
    have hpos : 0 < G.degree a := by
      by_contra! hzero
      exact not_reachable_of_left_degree_zero hab (by omega) (h.preconnected a b)
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (G.neighborFinset a).card from hpos)
    have hac := (G.mem_neighborFinset a c).mp hc
    have hs : (↑({a, c} : Finset α) : Set α) = Set.univ := by
      apply closed_eq_univ G h ⟨a, by simp⟩
      intro v w hv hw
      have unique (x y z : α) (hy : G.Adj x y) (hz : G.Adj x z) : y = z :=
        card_le_one.mp (show (G.neighborFinset x).card ≤ 1 by
          change G.degree x ≤ 1
          have := hd x
          omega) _ ((G.mem_neighborFinset x y).mpr hy) _ ((G.mem_neighborFinset x z).mpr hz)
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
      rcases hv with rfl | rfl
      · exact Or.inr (unique _ _ _ hw hac)
      · exact Or.inl (unique _ _ _ hw hac.symm)
    have he : ({a, c} : Finset α) = univ := by exact coe_injective (hs.trans coe_univ.symm)
    have := congrArg Finset.card he
    simp [hac.ne] at this
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨{v}, ?_, card_singleton _⟩
  intro x hx
  have e := mem_singleton.mp hx
  subst x
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (G.neighborFinset v).card from hv)
  have ha' := (G.mem_neighborFinset v a).mp ha
  have hb' := (G.mem_neighborFinset v b).mp hb
  exact ⟨a, b, ha', hb', hab, by simpa using ha'.ne.symm, by simpa using hb'.ne.symm⟩

theorem core_pair_feasible {S : Finset α} (hS : S ⊆ core G) (hc : S.card = 2) :
    Feasible G S := by
  intro v hv
  have hd := (mem_core G).mp (hS hv)
  have hcard := card_sdiff_of_subset (singleton_subset_iff.mpr hv)
  have hsub : (G.neighborFinset v).filter (fun w => w ∈ S) ⊆ S \ {v} := by
    intro w hw
    obtain ⟨ha, hs⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨hs, by simpa using ((G.mem_neighborFinset v w).mp ha).ne.symm⟩
  have hb := card_le_card hsub
  have hs := card_filter_add_card_filter_not (s := G.neighborFinset v) (p := fun w => w ∈ S)
  rw [card_neighborFinset_eq_degree] at hs
  simp [hc] at hcard
  obtain ⟨a, ha, b, hb', hab⟩ := one_lt_card.mp (show 1 < ((G.neighborFinset v).filter
      (fun w => w ∉ S)).card by omega)
  exact ⟨a, b, (G.mem_neighborFinset v a).mp (mem_filter.mp ha).1,
    (G.mem_neighborFinset v b).mp (mem_filter.mp hb').1, hab, (mem_filter.mp ha).2,
    (mem_filter.mp hb').2⟩

theorem core_pair (hm : 2 ≤ (core G).card) : ∃ S, Feasible G S ∧ S.card = 2 := by
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hm
  exact ⟨S, core_pair_feasible G hS hc, hc⟩

theorem saturated_core (he : (counts G).card = (core G).card + 2) :
    (∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v) ∧
    ∃ y ∉ core G, G.numTrianglesAtVertex y = 1 := by
  classical
  let H := (counts G).filter (fun t => 2 ≤ t)
  let L := (counts G).filter (fun t => ¬ 2 ≤ t)
  have hh := (card_le_card (high_counts_subset G)).trans
    (card_image_le (s := core G) (f := numTrianglesAtVertex G))
  have hlo : L ⊆ range 2 := by simp [L, subset_iff]
  have hL := card_le_card hlo
  rw [card_range] at hL
  have hadd : H.card + L.card = (counts G).card := card_filter_add_card_filter_not ..
  have hH : H.card = (core G).card := by change H.card ≤ _ at hh; omega
  have hEq : H = (core G).image (numTrianglesAtVertex G) :=
    eq_of_subset_of_card_le (high_counts_subset G) (hH ▸ card_image_le)
  have hEqL : L = range 2 := eq_of_subset_of_card_le hlo (by rw [card_range]; omega)
  have hv : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v := by
    intro v hv
    have hm : G.numTrianglesAtVertex v ∈ H := by rw [hEq]; exact mem_image_of_mem _ hv
    exact (mem_filter.mp hm).2
  refine ⟨hv, ?_⟩
  have h1 : 1 ∈ L := hEqL ▸ (by simp : 1 ∈ range 2)
  obtain ⟨y, _, hy⟩ := mem_image.mp (mem_filter.mp h1).1
  exact ⟨y, fun h => by have := hv y h; omega, hy⟩

end WrittenOnTheWallII.GraphConjecture384b
