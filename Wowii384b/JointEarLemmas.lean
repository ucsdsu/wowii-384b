module

public import Wowii384b.EarBridge

@[expose] public section

/-!
# JointEar soundness, parts S2/S3: graph lemmas behind the joint-region options

`piv` is a finite set of *designated pivots*: independent core vertices whose whole
neighborhood lies in the core. For such `p`, `G.numTrianglesAtVertex p` is the number of
edges inside `N(p)`.
-/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Designated-pivot hypotheses. -/
structure PivotSet (P : Finset α) : Prop where
  core : P ⊆ core G
  unsup : ∀ p ∈ P, G.neighborFinset p = coreNeighbors G p
  indep : ∀ p ∈ P, ∀ p' ∈ P, ¬ G.Adj p p'

/-! ## Helpers: adjacent pairs inside a vertex set -/

/-- Adjacent 2-subsets of `N`. -/
def adjPairs (N : Finset α) : Finset (Finset α) :=
  (N.powersetCard 2).filter fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b

/-- Adjacent pairs in `N` through `x ∈ N` correspond to `N(x) ∩ N`. -/
private theorem adjPairs_filter_card (N : Finset α) {x : α} (hx : x ∈ N) :
    ((adjPairs G N).filter (x ∈ ·)).card = (G.neighborFinset x ∩ N).card := by
  have heq : (adjPairs G N).filter (x ∈ ·) =
      (G.neighborFinset x ∩ N).image (fun y => ({x, y} : Finset α)) := by
    ext e
    simp only [adjPairs, mem_filter, mem_powersetCard, mem_image, mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨⟨⟨hsub, hc⟩, hadj⟩, hxe⟩
      have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, hc]
      obtain ⟨y, hy⟩ := card_eq_one.mp h1
      have hye : y ∈ e.erase x := hy ▸ mem_singleton_self y
      have hy' := mem_of_mem_erase hye
      refine ⟨y, ⟨hadj x hxe y hy' (ne_of_mem_erase hye).symm, hsub hy'⟩, ?_⟩
      rw [← insert_erase hxe, hy]
    · rintro ⟨y, ⟨hxy, hyN⟩, rfl⟩
      refine ⟨⟨⟨?_, card_pair hxy.ne⟩, ?_⟩, mem_insert_self _ _⟩
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · intro a ha b hb hab
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hxy
        · exact hxy.symm
        · exact (hab rfl).elim
  rw [heq, card_image_of_injOn]
  intro y₁ hy₁ y₂ _ h
  change ({x, y₁} : Finset α) = {x, y₂} at h
  have hy₁x : G.Adj x y₁ := (G.mem_neighborFinset ..).mp (mem_inter.mp hy₁).1
  have : y₁ ∈ ({x, y₂} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at this
  rcases this with h' | h'
  · exact absurd h' hy₁x.ne.symm
  · exact h'

/-- `numTrianglesAtVertex p` counts the edges inside `N(p)`. -/
private theorem tri_eq_adjPairs (p : α) :
    G.numTrianglesAtVertex p = (adjPairs G (G.neighborFinset p)).card := by
  have hinj : Set.InjOn (fun s : Finset α => s.erase p) ↑(trianglesThrough G p) :=
    fun s₁ hs₁ s₂ hs₂ heq => by
      change s₁.erase p = s₂.erase p at heq
      rw [← insert_erase ((mem_trianglesThrough G).mp hs₁).2,
        ← insert_erase ((mem_trianglesThrough G).mp hs₂).2, heq]
  change (trianglesThrough G p).card = _
  rw [← card_image_of_injOn hinj]
  congr 1
  ext e
  simp only [mem_image, adjPairs, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hcl, hps⟩ := (mem_trianglesThrough G).mp hs
    exact ⟨⟨fun w hw => (G.mem_neighborFinset ..).mpr
        (hcl.isClique hps (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm),
      by rw [card_erase_of_mem hps, hcl.card_eq]⟩,
      fun a ha b hb hab => hcl.isClique (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab⟩
  · rintro ⟨⟨hsub, hc⟩, hadj⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    have ha : G.Adj p a := (G.mem_neighborFinset ..).mp (hsub (by simp))
    have hb : G.Adj p b := (G.mem_neighborFinset ..).mp (hsub (by simp))
    exact ⟨{p, a, b}, triangle_mem G ha hb (hadj a (by simp) b (by simp) hab),
      erase_insert (by simp [ha.ne, hb.ne])⟩

/-! ## S3: per-vertex bounds -/

/-- Overlap range at a designated pivot `p` of degree `D` adjacent to `v`. -/
theorem overlap_range {P : Finset α} (hP : PivotSet G P) {p v : α} (hp : p ∈ P)
    (hvp : G.Adj v p) :
    G.numTrianglesAtVertex p - ((G.neighborFinset p).card - 1).choose 2 ≤
        (G.neighborFinset v ∩ G.neighborFinset p).card ∧
      (G.neighborFinset v ∩ G.neighborFinset p).card ≤
        min ((G.neighborFinset p).card - 1) (G.numTrianglesAtVertex p) := by
  have _ := hP
  have _ := hp
  have hvN : v ∈ G.neighborFinset p := (G.mem_neighborFinset ..).mpr hvp.symm
  have hA := adjPairs_filter_card G (G.neighborFinset p) hvN
  rw [tri_eq_adjPairs G p]
  have hsplit := card_filter_add_card_filter_not
    (s := adjPairs G (G.neighborFinset p)) (fun e => v ∈ e)
  have hneg : ((adjPairs G (G.neighborFinset p)).filter (fun e => ¬ v ∈ e)).card ≤
      ((G.neighborFinset p).card - 1).choose 2 := by
    rw [← card_erase_of_mem hvN, ← card_powersetCard]
    apply card_le_card
    intro e he
    simp only [adjPairs, mem_filter, mem_powersetCard] at he ⊢
    refine ⟨fun w hw => mem_erase.mpr ⟨?_, he.1.1.1 hw⟩, he.1.1.2⟩
    rintro rfl
    exact he.2 hw
  have hle1 : (G.neighborFinset v ∩ G.neighborFinset p).card ≤ (G.neighborFinset p).card - 1 := by
    rw [← card_erase_of_mem hvN]
    apply card_le_card
    intro w hw
    obtain ⟨h1, h2⟩ := mem_inter.mp hw
    refine mem_erase.mpr ⟨?_, h2⟩
    rintro rfl
    exact G.irrefl ((G.mem_neighborFinset ..).mp h1)
  have hle2 := card_le_card (filter_subset (fun e => v ∈ e) (adjPairs G (G.neighborFinset p)))
  refine ⟨?_, le_min hle1 ?_⟩ <;> omega

/-- Core-triangle bound at an ordinary core vertex `v ∉ P`:
`k` ordinary core neighbors, overlaps with adjacent pivots, and the missing-edge deduction
when `v` sees an entire pivot neighborhood. -/
theorem coreTri_le_joint {P : Finset α} (hP : PivotSet G P) {v : α} (hv : v ∈ core G) (hvP : v ∉ P) :
    let k := (coreNeighbors G v \ P).card
    let links := ∑ p ∈ P.filter (G.Adj v), (G.neighborFinset v ∩ G.neighborFinset p).card
    let missing := (P.filter fun p => G.neighborFinset p ⊆ G.neighborFinset v).sup fun p =>
      (G.neighborFinset p).card.choose 2 - G.numTrianglesAtVertex p
    (coreTri G v).card ≤ k.choose 2 + links - missing := by
  have _ := hv
  have _ := hvP
  intro k links missing
  obtain ⟨hcard, hsubE, hadjE⟩ := coreTri_image_subset_adjPairs G v
  set E := (coreTri G v).image (fun s => s.erase v) with hE
  have hE1sub : E.filter (fun e => e ⊆ coreNeighbors G v \ P) ⊆
      (coreNeighbors G v \ P).powersetCard 2 := by
    intro e he
    rw [mem_filter] at he
    exact mem_powersetCard.mpr ⟨he.2, (mem_powersetCard.mp (hsubE he.1)).2⟩
  have hE1 : (E.filter (fun e => e ⊆ coreNeighbors G v \ P)).card + missing ≤ k.choose 2 := by
    have hle : (E.filter (fun e => e ⊆ coreNeighbors G v \ P)).card ≤ k.choose 2 := by
      have := card_le_card hE1sub
      rwa [card_powersetCard] at this
    have hm : missing ≤ k.choose 2 - (E.filter (fun e => e ⊆ coreNeighbors G v \ P)).card := by
      apply Finset.sup_le
      intro p hp
      obtain ⟨hpP, hNsub⟩ := mem_filter.mp hp
      have hNO : G.neighborFinset p ⊆ coreNeighbors G v \ P := by
        intro a ha
        have hpa : G.Adj p a := (G.mem_neighborFinset ..).mp ha
        have haC : a ∈ core G := by
          rw [hP.unsup p hpP] at ha
          exact (mem_filter.mp ha).1
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨haC, (G.mem_neighborFinset ..).mp (hNsub ha)⟩,
          fun haP => hP.indep p hpP a haP hpa⟩
      have hM : ((G.neighborFinset p).powersetCard 2 \ adjPairs G (G.neighborFinset p)).card =
          (G.neighborFinset p).card.choose 2 - G.numTrianglesAtVertex p := by
        rw [card_sdiff_of_subset (show adjPairs G _ ⊆ _ from filter_subset _ _), card_powersetCard, tri_eq_adjPairs G p]
      have hMsub : (G.neighborFinset p).powersetCard 2 \ adjPairs G (G.neighborFinset p) ⊆
          (coreNeighbors G v \ P).powersetCard 2 :=
        fun e he => powersetCard_mono hNO (mem_sdiff.mp he).1
      have hdisj : Disjoint (E.filter (fun e => e ⊆ coreNeighbors G v \ P))
          ((G.neighborFinset p).powersetCard 2 \ adjPairs G (G.neighborFinset p)) := by
        rw [Finset.disjoint_left]
        intro e he1 heM
        apply (mem_sdiff.mp heM).2
        exact mem_filter.mpr ⟨(mem_sdiff.mp heM).1, hadjE e (mem_filter.mp he1).1⟩
      have := card_le_card (union_subset hE1sub hMsub)
      rw [card_union_of_disjoint hdisj, card_powersetCard, hM] at this
      show _ ≤ (coreNeighbors G v \ P).card.choose 2 - _
      omega
    omega
  have hE2 : (E.filter (fun e => ¬ e ⊆ coreNeighbors G v \ P)).card ≤ links := by
    show _ ≤ ∑ p ∈ P.filter (G.Adj v), (G.neighborFinset v ∩ G.neighborFinset p).card
    calc _ ≤ ((P.filter (G.Adj v)).biUnion fun p => E.filter (p ∈ ·)).card := by
          apply card_le_card
          intro e he
          obtain ⟨heE, hns⟩ := mem_filter.mp he
          obtain ⟨a, hae, haO⟩ := not_subset.mp hns
          have haC : a ∈ coreNeighbors G v := (mem_powersetCard.mp (hsubE heE)).1 hae
          have haP : a ∈ P := by
            by_contra h
            exact haO (mem_sdiff.mpr ⟨haC, h⟩)
          exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨haP, (mem_filter.mp haC).2⟩,
            mem_filter.mpr ⟨heE, hae⟩⟩
      _ ≤ ∑ p ∈ P.filter (G.Adj v), (E.filter (p ∈ ·)).card := card_biUnion_le
      _ ≤ _ := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hpP, hvp⟩ := mem_filter.mp hp
          have hpC : p ∈ coreNeighbors G v := mem_filter.mpr ⟨hP.core hpP, hvp⟩
          calc (E.filter (p ∈ ·)).card
              ≤ ((adjPairs G (coreNeighbors G v)).filter (p ∈ ·)).card := by
                apply card_le_card
                intro e he
                obtain ⟨heE, hpe⟩ := mem_filter.mp he
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨hsubE heE, hadjE e heE⟩, hpe⟩
            _ = (G.neighborFinset p ∩ coreNeighbors G v).card := adjPairs_filter_card G _ hpC
            _ ≤ (G.neighborFinset v ∩ G.neighborFinset p).card := by
                apply card_le_card
                intro a ha
                obtain ⟨h1, h2⟩ := mem_inter.mp ha
                exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (mem_filter.mp h2).2, h1⟩
  have hsplit := card_filter_add_card_filter_not (s := E)
    (fun e => e ⊆ coreNeighbors G v \ P)
  omega

/-! ## S2: flow totals -/

/-- Directed edge balance between two disjoint vertex sets. -/
theorem edge_balance (A B : Finset α) :
    ∑ v ∈ A, (G.neighborFinset v ∩ B).card = ∑ w ∈ B, (G.neighborFinset w ∩ A).card := by
  have h (Y : Finset α) (v : α) :
      (G.neighborFinset v ∩ Y).card = ∑ w ∈ Y, if G.Adj v w then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext w
    simp [and_comm]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => if_congr (G.adj_comm u w) rfl rfl

/-- Overlaps along a designated pivot's neighborhood sum to twice its triangle count. -/
theorem overlap_sum {P : Finset α} (hP : PivotSet G P) {p : α} (hp : p ∈ P) :
    ∑ v ∈ G.neighborFinset p, (G.neighborFinset v ∩ G.neighborFinset p).card =
      2 * G.numTrianglesAtVertex p := by
  have _ := hP
  have _ := hp
  rw [tri_eq_adjPairs G p]
  calc ∑ v ∈ G.neighborFinset p, (G.neighborFinset v ∩ G.neighborFinset p).card
      = ∑ v ∈ G.neighborFinset p, ∑ e ∈ adjPairs G (G.neighborFinset p),
          if v ∈ e then 1 else 0 := by
        refine sum_congr rfl fun v hv => ?_
        rw [← adjPairs_filter_card G _ hv, card_filter]
    _ = ∑ e ∈ adjPairs G (G.neighborFinset p), ∑ v ∈ G.neighborFinset p,
          if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ adjPairs G (G.neighborFinset p), 2 := by
        refine sum_congr rfl fun e he => ?_
        simp only [adjPairs, mem_filter, mem_powersetCard] at he
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr he.1.1, he.1.2]
    _ = 2 * (adjPairs G (G.neighborFinset p)).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Ordinary common neighbors of `x, y` are the common neighbors minus designated pivots. -/
theorem common_ordinary {P : Finset α} (hP : PivotSet G P) {x y : α} (hxP : x ∉ P) (hyP : y ∉ P) :
    ((core G \ P).filter fun v => G.Adj v x ∧ G.Adj v y).card +
        (P.filter fun p => G.Adj p x ∧ G.Adj p y).card =
      (coreNeighbors G x ∩ coreNeighbors G y).card := by
  have _ := hxP
  have _ := hyP
  have hQ : coreNeighbors G x ∩ coreNeighbors G y =
      (core G).filter fun v => G.Adj v x ∧ G.Adj v y := by
    ext v
    simp only [coreNeighbors, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩
      exact ⟨h1, h2.symm, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2.symm⟩, h1, h3.symm⟩
  rw [hQ, ← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
    sdiff_union_of_subset hP.core]

end WrittenOnTheWallII.GraphConjecture384b.JointEar
