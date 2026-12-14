module

public import Wowii384b.PetalTree

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.PetalTree
open Finset SimpleGraph OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
set_option maxHeartbeats 3000000

def centers (G : SimpleGraph α) [DecidableRel G.Adj] (p : α) : Finset α :=
  (G.neighborFinset p).filter fun x => (G.neighborFinset x ∩ G.neighborFinset p).card = 2

theorem centers_card {p : α} (hp : p ∈ pivots G) (ht : 2 ≤ G.numTrianglesAtVertex p) :
    (centers G p).card = if G.numTrianglesAtVertex p = 2 then 1 else 3 := by
  have h := ind_pivot_overlap_slots G hp (subset_univ _) (by omega)
  simp only [inter_univ, ite_eq_right (show G.numTrianglesAtVertex p ≠ 1 by omega)] at h
  split at h <;> simp_all [centers]

theorem pivot_card {p : α} (hp : p ∈ pivots G) : (G.neighborFinset p).card = 3 := by
  rw [G.card_neighborFinset_eq_degree, ((mem_pivots G).mp hp).2.1]

theorem center_adj {p x y : α} (hp : p ∈ pivots G) (hx : x ∈ centers G p)
    (hy : y ∈ G.neighborFinset p) (hne : x ≠ y) : G.Adj x y := by
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  have he : G.neighborFinset x ∩ G.neighborFinset p = (G.neighborFinset p).erase x := by
    refine eq_of_subset_of_card_le (fun v hv => mem_erase.mpr
      ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hv).1).ne.symm,(mem_inter.mp hv).2⟩) ?_
    rw [card_erase_of_mem hx,pivot_card hp,hc]
  exact (G.mem_neighborFinset ..).mp (mem_inter.mp (he.symm ▸ mem_erase.mpr ⟨hne.symm,hy⟩)).1

theorem path {p : α} (hp : p ∈ pivots G) (ht : 2 ≤ G.numTrianglesAtVertex p) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset p = {a,b,c} ∧
      G.Adj a b ∧ G.Adj a c ∧ (G.numTrianglesAtVertex p = 2 → ¬ G.Adj b c) := by
  have hc := centers_card hp ht
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (centers G p).card by rw [hc]; split <;> decide)
  have ham := (mem_filter.mp ha).1
  obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp (show ((G.neighborFinset p).erase a).card = 2 by
    rw [card_erase_of_mem ham,pivot_card hp])
  have hb : b ∈ (G.neighborFinset p).erase a := by rw [he]; simp
  have hcc : c ∈ (G.neighborFinset p).erase a := by rw [he]; simp
  have hab := (ne_of_mem_erase hb).symm
  have hac := (ne_of_mem_erase hcc).symm
  have hN : G.neighborFinset p = {a,b,c} := by rw [← insert_erase ham,he]
  have h1 := center_adj hp ha (mem_of_mem_erase hb) hab
  have h2 := center_adj hp ha (mem_of_mem_erase hcc) hac
  refine ⟨a,b,c,hab,hac,hbc,hN,h1,h2,?_⟩
  intro ht2 h3
  have hb' : b ∈ centers G p := by
    refine mem_filter.mpr ⟨mem_of_mem_erase hb,?_⟩
    have : G.neighborFinset b ∩ G.neighborFinset p = {a,c} := by
      ext v
      simp only [mem_inter,G.mem_neighborFinset,hN,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hv,rfl|rfl|rfl⟩ <;> simp_all
      · rintro (rfl|rfl) <;> simp [h1.symm,h3]
    rw [this,card_pair hac]
  have := one_lt_card.mpr ⟨a,ha,b,hb',hab⟩
  simp [hc,ht2] at this


omit [Fintype α] in
theorem extendPrefix {C E : Finset α} {L : List α} (v : α)
    (hl : L.Nodup) (hsub : L.toFinset ⊆ C) (he : E ⊆ C)
    (hdis : ∀ x ∈ E, x ∉ L) :
    ∃ f : ℕ → α, Set.InjOn f ↑(range C.card) ∧ (range C.card).image f = C ∧
      (∀ i (hi : i < L.length), f i = L[i]) ∧
      L.length + E.card ≤ C.card ∧
      (∀ i, L.length ≤ i → i < L.length + E.card → f i ∈ E) := by
  let P := L ++ E.toList
  have hp : P.Nodup := by
    refine List.nodup_append.mpr ⟨hl,nodup_toList _,?_⟩
    rintro _ hx _ hy rfl; exact hdis _ (mem_toList.mp hy) hx
  have hpc : P.toFinset ⊆ C := by
    intro x hx
    simp only [P,List.mem_toFinset,List.mem_append,mem_toList] at hx
    exact hx.elim (fun h => hsub (List.mem_toFinset.mpr h)) (fun h => he h)
  let U := P ++ (C \ P.toFinset).toList
  have hu : U.Nodup := by
    refine List.nodup_append.mpr ⟨hp,nodup_toList _,?_⟩
    rintro _ hx _ hy rfl; exact (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)
  have len : U.length = C.card := by
    have := card_sdiff_add_card_eq_card hpc
    rw [List.toFinset_card_of_nodup hp] at this
    simp only [U,List.length_append,length_toList]; omega
  let f := fun i => U.getD i v
  have get (i : ℕ) (hi : i < U.length) : f i = U[i] := by
    simp [f,List.getD_eq_getElem?_getD,hi]
  have plen : P.length = L.length + E.card := by simp [P]
  have le : P.length ≤ U.length := by simp [U]
  have pre (i : ℕ) (hi : i < P.length) : f i = P[i] :=
    (get i (hi.trans_le le)).trans (List.getElem_append_left hi)
  refine ⟨f,?_,?_,?_,by omega,?_⟩
  · intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [get i (by omega),get j (by omega)] at hij
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hu) (a₁ := ⟨i,by omega⟩)
      (a₂ := ⟨j,by omega⟩) hij)
  · ext x
    have hx : x ∈ U ↔ x ∈ C := by
      simp only [U,List.mem_append,mem_toList,mem_sdiff,List.mem_toFinset]
      exact ⟨fun h => h.elim (fun hh => hpc (List.mem_toFinset.mpr hh)) And.left,
        fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩⟩
    rw [← hx,List.mem_iff_getElem,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := mem_range.mp hi
      exact ⟨i,by omega,(get i (by omega)).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,mem_range.mpr (by omega),get i hi⟩
  · intro i hi
    exact (pre i (by omega)).trans (List.getElem_append_left hi)
  · intro i hi hi'
    rw [pre i (by omega),List.getElem_append_right hi]
    exact mem_toList.mp (List.getElem_mem _)

theorem clique {q : α} (hq : q ∈ pivots G) (ht : G.numTrianglesAtVertex q = 3)
    {x y : α} (hx : G.Adj q x) (hy : G.Adj q y) (hne : x ≠ y) : G.Adj x y := by
  have he : centers G q = G.neighborFinset q := by
    refine eq_of_subset_of_card_le (filter_subset ..) ?_
    rw [centers_card hq (by omega),pivot_card hq,ite_eq_right (by omega)]
  exact center_adj hq (he.symm ▸ (G.mem_neighborFinset ..).mpr hx)
    ((G.mem_neighborFinset ..).mpr hy) hne


theorem neighbors_nodup (a b c : Bool) : (neighbors a b c).Nodup ∧ (neighbors a b c).length = 3 := by
  cases a <;> cases b <;> cases c <;> decide

theorem second {f : ℕ → α} {a b c q : α} {n : ℕ} (hf : Set.InjOn f ↑(range n))
    (h1 : f 1 = a) (h2 : f 2 = b) (h3 : f 3 = c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : q ∈ pivots G)
    (hlen : 5 + (G.neighborFinset q \ {a,b,c}).card ≤ n)
    (hex : ∀ i, 5 ≤ i → i < 5 + (G.neighborFinset q \ {a,b,c}).card →
      f i ∈ G.neighborFinset q \ {a,b,c}) :
    let N := neighbors (decide (G.Adj q a)) (decide (G.Adj q b)) (decide (G.Adj q c))
    (∀ i ∈ N, i < n) ∧ (∀ i < n, G.Adj q (f i) ↔ i ∈ N) := by
  let N := neighbors (decide (G.Adj q a)) (decide (G.Adj q b)) (decide (G.Adj q c))
  let T := (if G.Adj q a then [1] else []) ++ (if G.Adj q b then [2] else []) ++
    (if G.Adj q c then [3] else [])
  have count : T.length = (G.neighborFinset q ∩ {a,b,c}).card := by
    rw [inter_comm, ← filter_mem_eq_inter,filter_insert,filter_insert,filter_singleton]
    by_cases ha : G.Adj q a <;> by_cases hb : G.Adj q b <;> by_cases hc : G.Adj q c <;>
      simp [T,ha,hb,hc,hab,hac,hbc]
  have hN : N = T ++ List.range' 5 (G.neighborFinset q \ {a,b,c}).card := by
    have h := card_sdiff_add_card_inter (G.neighborFinset q) {a,b,c}
    rw [pivot_card hq, ← count] at h
    have he : (G.neighborFinset q \ {a,b,c}).card = 3 - T.length := by omega
    simp only [N,neighbors,decide_eq_true_eq,he,T]
  have inc : ∀ i ∈ N, i < n ∧ f i ∈ G.neighborFinset q := by
    intro i hi
    rw [hN,List.mem_append] at hi
    rcases hi with hi | hi
    · have ite_mem (P : Prop) [Decidable P] (j : ℕ) :
          i ∈ (if P then [j] else []) ↔ P ∧ i = j := by by_cases h : P <;> simp [h]
      simp only [T,List.mem_append,ite_mem] at hi
      rcases hi with (⟨ha,rfl⟩|⟨hb,rfl⟩)|⟨hc,rfl⟩
      · exact ⟨by omega,by simpa [h1] using ha⟩
      · exact ⟨by omega,by simpa [h2] using hb⟩
      · exact ⟨by omega,by simpa [h3] using hc⟩
    · obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hi
      exact ⟨by omega,(mem_sdiff.mp (hex i hl hu)).1⟩
  have hs : N.toFinset ⊆ range n := fun i hi => mem_range.mpr (inc i (List.mem_toFinset.mp hi)).1
  have he : N.toFinset.image f = G.neighborFinset q := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (inc i (List.mem_toFinset.mp hi)).2
    · rw [pivot_card hq,card_image_of_injOn (hf.mono hs),
        List.toFinset_card_of_nodup (neighbors_nodup ..).1,(neighbors_nodup ..).2]
  refine ⟨fun i hi => (inc i hi).1,fun i hi => ⟨?_,fun h => (G.mem_neighborFinset ..).mp (inc i h).2⟩⟩
  intro ha
  obtain ⟨j,hj,hji⟩ := mem_image.mp (he.symm ▸ (G.mem_neighborFinset ..).mpr ha)
  exact hf (hs hj) (mem_range.mpr hi) hji ▸ List.mem_toFinset.mp hj

end WrittenOnTheWallII.GraphConjecture384b.PetalTree
