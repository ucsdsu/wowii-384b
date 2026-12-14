module

public import Wowii384b.UniformCert
public import Wowii384b.FixedSample

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b
open Finset SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

private theorem linear_cap {d : ℕ} (hd : 3 ≤ d) :
    2*d - 3 ≤ (d-1).choose 2 + 2 := by
  rw [Nat.choose_two_right]
  have h : 4*d ≤ (d-1)*(d-1-1)+10 := by
    by_cases he : d=3
    · subst d; decide
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ d by omega)
    rw [show d-1-1=k+2 by omega,show d-1=k+3 by omega,hk]
    nlinarith
  omega

private theorem cap_low {v y : α} (hy : y ∉ core G) (ha : G.Adj v y) :
    G.numTrianglesAtVertex v ≤ (G.degree v-1).choose 2 + 1 := by
  let T := trianglesThrough G v
  have hp := card_filter_add_card_filter_not (s := T) (fun s => y ∈ s)
  have hl : (T.filter fun s => y ∈ s).card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    have hd := mt (mem_core G).mpr hy
    exact low_triangle_unique G (v := y) (by omega)
      ((mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp (mem_filter.mp hs).1).1,
        (mem_filter.mp hs).2⟩)
      ((mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp (mem_filter.mp ht).1).1,
        (mem_filter.mp ht).2⟩)
  have hu : (T.filter fun s => y ∉ s).card ≤ ((G.neighborFinset v).erase y).card.choose 2 := by
    refine triangle_family_le_choose G (filter_subset _ _) ?_
    intro s hs w hw
    obtain ⟨hc,hv⟩ := (mem_trianglesThrough G).mp (mem_filter.mp hs).1
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp hs).2 (e ▸ mem_of_mem_erase hw),
      (G.mem_neighborFinset ..).mpr (hc.isClique hv (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)⟩
  rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr ha),G.card_neighborFinset_eq_degree] at hu
  change T.card ≤ _
  omega


private theorem pivot_sharp {v p : α} (hp : p ∈ coreNeighbors G v)
    (hpiv : p ∈ pivots G) (ht : G.numTrianglesAtVertex p ≠ 3) :
    (coreTri G v).card ≤ ((coreNeighbors G v).card-1).choose 2 + 1 := by
  classical
  let N := coreNeighbors G v
  let C := N ∩ coreNeighbors G p
  let A := (coreTri G v).image (fun s => s.erase v)
  have h := ear_endpoint_cap G hp
  change _ ≤ _ + C.card at h
  by_cases hc : C.card ≤ 1
  · omega
  have hvp := (mem_filter.mp hp).2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < C.card by omega)
  have hva := (mem_filter.mp (mem_inter.mp ha).1).2
  have hvb := (mem_filter.mp (mem_inter.mp hb).1).2
  have hpa := (mem_filter.mp (mem_inter.mp ha).2).2
  have hpb := (mem_filter.mp (mem_inter.mp hb).2).2
  have hnot : ¬ G.Adj a b := by
    intro hadj
    have sub : ({{p,v,a},{p,v,b},{p,a,b}} : Finset (Finset α)) ⊆ trianglesThrough G p := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨triangle_mem G hvp.symm hpa hva,triangle_mem G hvp.symm hpb hvb,
        triangle_mem G hpa hpb hadj⟩
    have h₁ : ({p,v,a} : Finset α) ≠ {p,v,b} := fun e => by
      have ha' : a ∈ ({p,v,b} : Finset α) := e ▸ (by simp : a ∈ ({p,v,a} : Finset α))
      simp [hpa.ne.symm,hva.ne.symm,hab] at ha'
    have h₂ (x : α) : ({p,v,x} : Finset α) ≠ {p,a,b} := fun e => by
      have hv' : v ∈ ({p,a,b} : Finset α) := e ▸ (by simp : v ∈ ({p,v,x} : Finset α))
      simp [hvp.ne,hva.ne,hvb.ne] at hv'
    have le := card_le_card sub
    rw [card_insert_of_notMem (by simp [h₁,h₂]),card_pair (h₂ b)] at le
    change 1+1+1 ≤ G.numTrianglesAtVertex p at le
    have := pivot_triangles_le_three G hpiv
    omega
  obtain ⟨he,hsub,hcl⟩ := coreTri_image_subset_adjPairs G v
  let W := (N.erase p).powersetCard 2
  have hA : ({a,b} : Finset α) ∉ A := fun hh => hnot (hcl _ hh a (by simp) b (by simp) hab)
  have hW : ({a,b} : Finset α) ∈ W := by
    apply mem_powersetCard.mpr
    exact ⟨insert_subset (mem_erase.mpr ⟨hpa.ne.symm,(mem_inter.mp ha).1⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hpb.ne.symm,(mem_inter.mp hb).1⟩)),card_pair hab⟩
  let X := (G.neighborFinset p).erase v
  have hbound : insert ({a,b} : Finset α) A ⊆ W ∪ X.image (fun x => {p,x}) := by
    refine insert_subset (mem_union_left _ hW) ?_
    intro s hs
    obtain ⟨hsN,hs2⟩ := mem_powersetCard.mp (hsub hs)
    by_cases hps : p ∈ s
    · obtain ⟨x,hx⟩ := card_eq_one.mp (show (s.erase p).card = 1 by
        rw [card_erase_of_mem hps,hs2])
      have hxe : x ∈ s.erase p := hx.symm ▸ mem_singleton_self _
      have hxs := mem_of_mem_erase hxe
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨(mem_filter.mp (hsN hxs)).2.ne.symm,
        (G.mem_neighborFinset ..).mpr (hcl _ hs _ hps _ hxs (ne_of_mem_erase hxe).symm)⟩,
        by rw [← insert_erase hps,hx]⟩)
    exact mem_union_left _ (mem_powersetCard.mpr ⟨fun x hx =>
      mem_erase.mpr ⟨fun e => hps (e ▸ hx),hsN hx⟩,hs2⟩)
  have hh := (card_le_card hbound).trans (card_union_le ..)
  have hi : (X.image (fun x => ({p,x} : Finset α))).card ≤ X.card := card_image_le
  have hwc : W.card = (N.card-1).choose 2 := by
    unfold W; rw [card_powersetCard,card_erase_of_mem hp]
  have hxc : X.card = 2 := by
    unfold X
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvp.symm),
        G.card_neighborFinset_eq_degree,((mem_pivots G).mp hpiv).2.1]
  rw [card_insert_of_notMem hA] at hh
  change (coreTri G v).card = A.card at he
  change _ ≤ (N.card-1).choose 2 + 1
  omega

theorem reduced_triangle_cap (shape : CaseIICore G ∨ PetalCore G ∨ EarCore G)
    (bad : ∀ S, Feasible G S → 2*S.card < (counts G).card)
    (v : α) (hv : v ∈ core G) (z : ℕ) (hz : 1 ≤ z)
    (hp3 : z = 1 → ∀ p ∈ pivots G, G.Adj v p → G.numTrianglesAtVertex p ≠ 3) :
    G.numTrianglesAtVertex v ≤ max (2*G.degree v-3) ((G.degree v-1).choose 2 + z) := by
  classical
  by_cases hN : ∀ y, G.Adj v y → y ∈ core G
  swap
  · push Not at hN
    obtain ⟨y,ha,hy⟩ := hN
    have := cap_low G hy ha
    omega
  have he : coreNeighbors G v = G.neighborFinset v := by
    ext y
    simp only [coreNeighbors,mem_filter,G.mem_neighborFinset]
    exact and_iff_right_of_imp (hN y)
  have ht : coreTri G v = trianglesThrough G v := by
    apply filter_eq_self.mpr
    intro s hs w hw
    obtain ⟨hc,hvs⟩ := (mem_trianglesThrough G).mp hs
    by_cases h : v = w
    · exact h ▸ hv
    exact hN w (hc.isClique hvs hw h)
  change (trianglesThrough G v).card ≤ _
  rw [← ht,← G.card_neighborFinset_eq_degree v,← he]
  by_cases safe : ∀ w ∈ coreNeighbors G v, w ∉ pivots G
  swap
  · push Not at safe
    obtain ⟨w,hw,hp⟩ := safe
    by_cases hz1 : z = 1
    · have := pivot_sharp G hw hp (hp3 hz1 w hp (mem_filter.mp hw).2)
      omega
    have h := ear_endpoint_cap G hw
    have hs : coreNeighbors G v ∩ coreNeighbors G w ⊆ (G.neighborFinset w).erase v := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨(mem_filter.mp ha).2.ne.symm,
        (G.mem_neighborFinset ..).mpr (mem_filter.mp hb).2⟩
    have le := card_le_card hs
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr (mem_filter.mp hw).2.symm),
      G.card_neighborFinset_eq_degree,((mem_pivots G).mp hp).2.1] at le
    omega
  have hd : 3 ≤ (coreNeighbors G v).card := by
    rw [he,G.card_neighborFinset_eq_degree]
    exact (mem_core G).mp hv
  rcases shape with hII|hP|hE
  · suffices NoEvenOn G (coreNeighbors G v) by have := noEven_triangle_cap G v this; omega
    intro x p hc hs hp
    obtain ⟨c,hf,heq⟩ := even_cycle_neighborhood G hv p hc hp hs
      (fun w hw h hh => (safe w hw ((mem_pivots G).mpr ⟨(mem_filter.mp hw).1,h,hh⟩)).elim)
    have := bad _ (hf false)
    have := bad _ (hf true)
    have := hII.card_eq
    omega
  · obtain ⟨r,_,y,z,hy,hz,hry,hrz,hyz,hyN,_⟩ := hP.petal
    have hvr : v ≠ r := by rintro rfl; exact hy (hN y hry)
    suffices NoEvenOn G (coreNeighbors G v) by have := noEven_triangle_cap G v this; omega
    intro x p hc hs hp
    obtain ⟨c,hf,heq⟩ := even_cycle_neighborhood G hv p hc hp hs
      (fun w hw h hh => (safe w hw ((mem_pivots G).mpr ⟨(mem_filter.mp hw).1,h,hh⟩)).elim)
    obtain ⟨A,B,ha,hb,hab⟩ := petal_augments_double G hvr hy hz hry.symm hyz hrz.ne
      (fun w hw => by simpa [hyN] using (G.mem_neighborFinset ..).mpr hw) hf hv heq
    have := bad _ ha
    have := bad _ hb
    have := hP.card_eq
    omega
  obtain ⟨e,heL⟩ := hE.ears_nonempty
  obtain ⟨x,y,hx,hy,hex,hey,hxy,heN⟩ := hE.ear_shape e heL
  have heout : e ∉ core G := (mem_filter.mp heL).2.1
  have hvx : v ≠ x := by rintro rfl; exact heout (hN e hex.symm)
  have hvy : v ≠ y := by rintro rfl; exact heout (hN e hey.symm)
  have hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card+B.card=(core G).card+2 := by
    rintro ⟨A,B,ha,hb,hab⟩
    have := bad _ ha
    have := bad _ hb
    have := hE.card_eq
    omega
  have cap := ear_pin_cap G hE heL hx hy hv hvx hvy hex hey hxy heN safe hno
  dsimp only [pinCap] at cap
  split_ifs at cap <;> omega



private theorem full_triple (p : α) (hd : G.degree p = 3) (ht : G.numTrianglesAtVertex p = 3)
    (a b : α) (ha : G.Adj p a) (hb : G.Adj p b) (hab : a ≠ b) : G.Adj a b := by
  have all (x : α) (hx : G.Adj p x) : x ∈ core G := by
    by_contra hn
    have := cap_low G hn hx
    rw [ht,hd] at this
    exact (by decide : ¬ 3 ≤ (3-1 : ℕ).choose 2 + 1) this
  have he : coreNeighbors G p = G.neighborFinset p := by
    ext x
    simp only [coreNeighbors,mem_filter,G.mem_neighborFinset]
    exact and_iff_right_of_imp (all x)
  have hf : coreTri G p = trianglesThrough G p := by
    apply filter_eq_self.mpr
    intro s hs w hw
    obtain ⟨hc,hp⟩ := (mem_trianglesThrough G).mp hs
    by_cases h : p = w
    · exact h ▸ (mem_core G).mpr hd.ge
    exact all w (hc.isClique hp hw h)
  obtain ⟨heq,hs,hcl⟩ := coreTri_image_subset_adjPairs G p
  have eq := eq_of_subset_of_card_le hs (by
    rw [← heq,hf,card_powersetCard,he,G.card_neighborFinset_eq_degree,hd]
    change Nat.choose 3 2 ≤ G.numTrianglesAtVertex p
    rw [ht]; decide)
  apply hcl {a,b} _ a (by simp) b (by simp) hab
  rw [eq,he]
  exact mem_powersetCard.mpr ⟨insert_subset ((G.mem_neighborFinset ..).mpr ha)
    (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr hb)),card_pair hab⟩

theorem odd_31_43 (hc : G.Connected) (hl : 31 ≤ (counts G).card)
    (hu : (counts G).card ≤ 43) (ho : (counts G).card%2 = 1) :
    ∃ S, Feasible G S ∧ (counts G).card ≤ 2*S.card := by
  rcases odd_case_reduction G hc (by omega) with win | ⟨H,inst,hf,he,shape⟩
  · exact win
  by_contra! bad
  have hbad : ∀ S, Feasible H S → 2*S.card < (counts H).card :=
    fun S hs => he.symm ▸ bad S (hf S hs)
  have cap (v) (hv : v ∈ core H) : H.numTrianglesAtVertex v ≤ (H.degree v-1).choose 2 + 2 := by
    have h := reduced_triangle_cap H shape hbad v hv 2 (by decide) (by intro h; omega)
    have := linear_cap ((mem_core H).mp hv)
    omega
  by_cases hsmall : (counts G).card = 31 ∨ (counts G).card = 33
  · have hor : ∃ a : ℕ, ∃ L : Finset α, (a = 1 ∨ a = 2) ∧
        (counts H).card = (core H).card+a ∧
        (∀ v ∈ core H, a ≤ H.numTrianglesAtVertex v) ∧ L.card = a-1 ∧
        (∀ x ∈ L, H.degree x = 2) ∧
        (∀ p ∈ L, ∀ x y, H.Adj p x → H.Adj p y → x ≠ y → H.Adj x y) ∧
        (∀ x ∈ L, ∃ y ∈ core H, H.Adj x y) := by
      have low (x r z : α) (hr : r ∈ core H) (hxr : H.Adj x r)
          (hrz : H.Adj r z) (hN : H.neighborFinset x = {r,z}) :
          (∀ y ∈ ({x} : Finset α), H.degree y = 2) ∧
          (∀ p ∈ ({x} : Finset α), ∀ u v, H.Adj p u → H.Adj p v → u ≠ v → H.Adj u v) ∧
          (∀ y ∈ ({x} : Finset α), ∃ w ∈ core H, H.Adj y w) := by
        simp only [mem_singleton,forall_eq]
        refine ⟨by rw [← H.card_neighborFinset_eq_degree,hN,card_pair hrz.ne],?_,r,hr,hxr⟩
        intro u v hu hv huv
        rw [← H.mem_neighborFinset,hN,mem_insert,mem_singleton] at hu hv
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | contradiction | assumption | exact hrz.symm
      rcases shape with c|c|c
      · exact ⟨1,∅,Or.inl rfl,c.card_eq,c.pos_counts,rfl,by simp⟩
      · obtain ⟨r,hr,y,z,_,_,hry,hrz,_,hy,_⟩ := c.petal
        exact ⟨2,{y},Or.inr rfl,c.card_eq,c.ge_two,card_singleton _,low y r z hr hry.symm hrz hy⟩
      obtain ⟨e,he⟩ := c.ears_nonempty
      obtain ⟨x,y,hx,_,hex,_,hxy,hN⟩ := c.ear_shape e he
      exact ⟨2,{e},Or.inr rfl,c.card_eq,c.ge_two,card_singleton _,low e x y hx hex hxy hN⟩
    obtain ⟨a,L,ha,hea,lo,hl,hdl,cl,hr⟩ := hor
    have huq : Set.InjOn H.numTrianglesAtVertex (core H) := by
      rcases shape with c | c | c <;> exact c.inj_counts
    obtain ⟨S,hs,hcard⟩ := sample_31_33 H (by rw [he]; exact hsmall) a ha hea lo cap (by
      intro v hv h
      exact reduced_triangle_cap H shape hbad v hv 1 (by decide) fun _ p hp ha =>
        h p ha ((mem_pivots H).mp hp).2.1) huq (full_triple H) L hl hdl cl hr (by
        intro p hdp htp x hx hadj
        have hnx : x ∉ core H := by simp [mem_core,hdl x hx]
        have hh := cap_low H hnx hadj
        rw [htp,hdp] at hh
        exact (by decide : ¬ 3 ≤ (3-1 : ℕ).choose 2 + 1) hh)
    exact (hbad S hs).not_ge hcard
  by_cases h35 : (counts G).card = 35
  · have hor : (∀ v, 1 ≤ H.numTrianglesAtVertex v → v ∈ core H) ∨ ∃ y, H.degree y = 2 := by
      rcases shape with hII | hP | hE
      · left
        intro v hv
        rw [mem_core]
        by_contra! hl
        have := hII.low_zero v hl
        omega
      · obtain ⟨r,_,y,z,_,_,_,hrz,_,hy,_⟩ := hP.petal
        exact Or.inr ⟨y,by rw [← H.card_neighborFinset_eq_degree,hy,card_pair hrz.ne]⟩
      obtain ⟨e,he⟩ := hE.ears_nonempty
      obtain ⟨x,y,_,_,_,_,hxy,hN⟩ := hE.ear_shape e he
      exact Or.inr ⟨e,by rw [← H.card_neighborFinset_eq_degree,hN,card_pair hxy.ne]⟩
    obtain ⟨S,hs,hcard⟩ := reduced_35 H (by rw [he,h35]) cap hor
    exact (hbad S hs).not_ge hcard
  obtain ⟨S,hs,hcard⟩ := reduced_fixed_sample H (m := (counts G).card-2)
    (by rw [he]; omega) (by omega) (by omega) (by omega) cap
  have := hbad S hs
  omega

end WrittenOnTheWallII.GraphConjecture384b
