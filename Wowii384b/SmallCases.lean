module

public import Wowii384b.EvenCycle

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

noncomputable def offCoreTriangles (v : α) : Finset (Finset α) := by
  classical
  exact (trianglesThrough G v).filter (fun s => ¬ s ⊆ core G)

private theorem mem_offCoreTriangles {v : α} {s : Finset α} :
    s ∈ offCoreTriangles G v ↔ s ∈ trianglesThrough G v ∧ ¬ s ⊆ core G := by
  classical
  simp [offCoreTriangles]

private theorem core_triangle_bound {v : α} (hv : v ∈ core G) :
    G.numTrianglesAtVertex v ≤ (offCoreTriangles G v).card + ((core G).card - 1).choose 2 := by
  classical
  let I := (trianglesThrough G v).filter (fun s => s ⊆ core G)
  have hi : I.card ≤ ((core G).card - 1).choose 2 := by
    rw [← card_erase_of_mem hv]
    apply triangle_family_le_choose G (filter_subset _ _)
    intro s hs x hx
    exact mem_erase.mpr ⟨ne_of_mem_erase hx, (mem_filter.mp hs).2 (mem_of_mem_erase hx)⟩
  have hadd : I.card + (offCoreTriangles G v).card = G.numTrianglesAtVertex v := by
    exact card_filter_add_card_filter_not ..
  omega

-- Representatives from different triangles through a core vertex are nonadjacent.
private theorem attachments_feasible {v : α} (hv : v ∈ core G) :
    ∃ S, Feasible G S ∧ S.card = (offCoreTriangles G v).card := by
  classical
  let A := offCoreTriangles G v
  have chooseLow (s : A) : ∃ x ∈ (s : Finset α), x ∉ core G := by
    have h := (mem_offCoreTriangles G).mp s.property |>.2
    simpa [subset_iff] using h
  let f (s : A) : α := (chooseLow s).choose
  have hf (s : A) : f s ∈ (s : Finset α) ∧ f s ∉ core G := (chooseLow s).choose_spec
  have htri (s : A) : (s : Finset α) ∈ trianglesThrough G (f s) :=
    (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp
      ((mem_offCoreTriangles G).mp s.property).1).1, (hf s).1⟩
  have hlo (s : A) : G.degree (f s) ≤ 2 := by
    have hh := mt (mem_core G).mpr (hf s).2
    omega
  have hinj : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    apply low_triangle_unique G (hlo s) (htri s)
    rw [he]
    exact htri t
  let S := A.attach.map ⟨f, hinj⟩
  have hAdj (s : A) : G.Adj (f s) v := by
    obtain ⟨hc, hv'⟩ := (mem_trianglesThrough G).mp ((mem_offCoreTriangles G).mp s.property).1
    exact hc.isClique (hf s).1 hv' (fun e => (hf s).2 (e.symm ▸ hv))
  have hInd (s t : A) : ¬ G.Adj (f s) (f t) := by
    intro ha
    have hst := triangle_mem G (hAdj s).symm (hAdj t).symm ha
    obtain ⟨hc, _⟩ := (mem_trianglesThrough G).mp hst
    have hs : {v, f s, f t} ∈ trianglesThrough G (f s) :=
      (mem_trianglesThrough G).mpr ⟨hc, by simp⟩
    have ht : {v, f s, f t} ∈ trianglesThrough G (f t) :=
      (mem_trianglesThrough G).mpr ⟨hc, by simp⟩
    have e : s = t := Subtype.ext ((low_triangle_unique G (hlo s) (htri s) hs).trans
      (low_triangle_unique G (hlo t) ht (htri t)))
    exact ha.ne (congrArg f e)
  refine ⟨S, ?_, by simp [S, A]⟩
  intro x hx
  obtain ⟨s, _, rfl⟩ := mem_map.mp hx
  obtain ⟨a, b, ha, hb, hab, _⟩ := triangle_shape G (htri s)
  have hout (w : α) (h : G.Adj (f s) w) : w ∉ S := by
    intro hw
    obtain ⟨t, _, rfl⟩ := mem_map.mp hw
    exact hInd s t h
  exact ⟨a, b, ha, hb, hab.ne, hout a ha, hout b hb⟩

private theorem exists_large_triangle_count {k : ℕ}
    (h : k + 1 < (counts G).card) : ∃ v, k < G.numTrianglesAtVertex v := by
  by_contra! he
  have hsub : counts G ⊆ range (k + 1) := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (by have := he v; omega)
  exact h.not_ge ((card_le_card hsub).trans_eq (card_range _))

private theorem four_core {y : α} (hm : (core G).card = 4) (hy : y ∉ core G)
    (ht : 0 < G.numTrianglesAtVertex y) : ∃ S, Feasible G S ∧ S.card = 3 := by
  have hl : G.degree y ≤ 2 := by
    have hh := mt (mem_core G).mpr hy
    omega
  let W := (core G).filter (fun w => ¬ G.Adj y w)
  have hb : ((core G).filter (G.Adj y)).card ≤ G.degree y :=
    card_le_card (by intro w hw; exact (G.mem_neighborFinset y w).mpr (mem_filter.mp hw).2)
  have hadd := card_filter_add_card_filter_not (s := core G) (p := G.Adj y)
  change _ + W.card = _ at hadd
  obtain ⟨R, hR, hr⟩ := exists_subset_card_eq (s := W) (show 2 ≤ W.card by omega)
  have hRcore : R ⊆ core G := hR.trans (filter_subset _ _)
  have hyR : y ∉ R := fun h => hy (hRcore h)
  have hn {v : α} (hv : v ∈ R) : ¬ G.Adj y v := (mem_filter.mp (hR hv)).2
  refine ⟨insert y R, ?_, by simp [card_insert_of_notMem hyR, hr]⟩
  intro v hv
  rcases mem_insert.mp hv with hv | hv
  · subst v
    obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (trianglesThrough G y).card from ht)
    obtain ⟨a, b, ha, hb, hab, _⟩ := triangle_shape G hs
    exact ⟨a, b, ha, hb, hab.ne,
      fun h => (mem_insert.mp h).elim ha.ne.symm (fun h => hn h ha),
      fun h => (mem_insert.mp h).elim hb.ne.symm (fun h => hn h hb)⟩
  · obtain ⟨a, b, ha, hb, hab, haR, hbR⟩ := core_pair_feasible G hRcore hr v hv
    have hne : ∀ w, G.Adj v w → w ≠ y := fun w hw e => hn hv (e ▸ hw.symm)
    exact ⟨a, b, ha, hb, hab,
      fun h => (mem_insert.mp h).elim (hne a ha) haR,
      fun h => (mem_insert.mp h).elim (hne b hb) hbR⟩

private theorem all_triangles_core {v : α} (hm : (core G).card = 4)
    (h0 : ∀ y ∉ core G, G.numTrianglesAtVertex y = 0) :
    G.numTrianglesAtVertex v ≤ 3 := by
  by_cases hv : v ∈ core G
  · have hN : ∀ s ∈ trianglesThrough G v, s.erase v ⊆ (core G).erase v := by
      intro s hs w hw
      refine mem_erase.mpr ⟨ne_of_mem_erase hw, ?_⟩
      by_contra hn
      have hw' : s ∈ trianglesThrough G w := (mem_trianglesThrough G).mpr
        ⟨((mem_trianglesThrough G).mp hs).1, mem_of_mem_erase hw⟩
      have hp : 0 < G.numTrianglesAtVertex w := card_pos.mpr ⟨s, hw'⟩
      rw [h0 w hn] at hp
      exact (Nat.lt_irrefl 0) hp
    have hb := triangles_le_choose G hN
    rw [card_erase_of_mem hv, hm] at hb
    exact hb
  · simp [h0 _ hv]

theorem conjecture384b_of_card_le_six (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α)
    (hT : (Finset.univ.image (numTrianglesAtVertex G)).card ≤ 6) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  change (counts G).card ≤ 6 at hT
  have hbound := count_le_core_add_two G
  by_cases he : Even (counts G).card
  · exact conjecture384b_of_even G h hn he
  have hodd : (counts G).card = 1 ∨ (counts G).card = 3 ∨ (counts G).card = 5 := by
    rw [Nat.even_iff] at he
    omega
  rcases hodd with h1 | h3 | h5
  · obtain ⟨S, hf, hs⟩ := singleton_feasible G h hn
    exact bound_of_feasible G hf (by omega)
  · by_cases hm : 2 ≤ (core G).card
    · obtain ⟨S, hf, hs⟩ := core_pair G hm
      exact bound_of_feasible G hf (by omega)
    · have hmc : (core G).card = 1 := by omega
      obtain ⟨hv, _⟩ := saturated_core G (by omega)
      obtain ⟨v, hvC⟩ := card_pos.mp (show 0 < (core G).card by omega)
      obtain ⟨S, hf, hs⟩ := attachments_feasible G hvC
      have hb := core_triangle_bound G hvC
      have ht := hv v hvC
      norm_num [hmc] at hb
      exact bound_of_feasible G hf (by omega)
  · by_cases hm : 5 ≤ (core G).card
    · obtain ⟨S, hf, hs⟩ := core_cut G
      exact bound_of_feasible G hf (by omega)
    · have hmc : (core G).card = 3 ∨ (core G).card = 4 := by omega
      rcases hmc with hm3 | hm4
      · obtain ⟨v, hv⟩ := exists_large_triangle_count G (k := 3) (by omega)
        have hvC := mem_core_of_triangles G (show 2 ≤ G.numTrianglesAtVertex v by omega)
        obtain ⟨S, hf, hs⟩ := attachments_feasible G hvC
        have hb := core_triangle_bound G hvC
        norm_num [hm3] at hb
        exact bound_of_feasible G hf (by omega)
      · obtain ⟨v, hv⟩ := exists_large_triangle_count G (k := 3) (by omega)
        have hex : ∃ y ∉ core G, 0 < G.numTrianglesAtVertex y := by
          by_contra! hh
          exact hv.not_ge (all_triangles_core G hm4 (fun y hy => by have := hh y hy; omega))
        obtain ⟨y, hy, ht⟩ := hex
        obtain ⟨S, hf, hs⟩ := four_core G hm4 hy ht
        exact bound_of_feasible G hf (by omega)


theorem core_five_petal {r y z : α} (hm : (core G).card = 5)
    (hT : (counts G).card = 7)
    (hrC : r ∈ core G) (hy : y ∉ core G) (hz : z ∉ core G)
    (hyr : G.Adj y r) (hyz : G.Adj y z) (hrz : r ≠ z)
    (hN : ∀ w, G.Adj y w → w = r ∨ w = z)
    (htri : ∀ x ∈ (core G).erase r, ∀ s ∈ trianglesThrough G x, s ⊆ core G) :
    ∃ S, Feasible G S ∧ 4 ≤ S.card := by
  classical
  let C := core G
  have hmC : C.card = 5 := hm
  let f := numTrianglesAtVertex G
  have hs := (saturated_core G (by omega)).1
  let I := (counts G).filter (fun t => 2 ≤ t)
  have hI : C.card ≤ I.card := by
    have hlow : ((counts G).filter (fun t => ¬ 2 ≤ t)).card ≤ 2 := by
      calc
        _ ≤ (range 2).card := card_le_card (by simp [subset_iff])
        _ = 2 := card_range _
    have htotal := card_filter_add_card_filter_not (s := counts G) (p := fun t => 2 ≤ t)
    change I.card + _ = _ at htotal
    change (core G).card ≤ I.card
    omega
  have hinj : Set.InjOn f ↑C := injOn_of_card_image_eq (le_antisymm card_image_le
    (hI.trans (card_le_card (high_counts_subset G))))
  by_contra! hn
  have cap (v : α) (hv : v ∈ C.erase r) : f v ≤ 4 := by
    let N := coreNeighbors G v
    have hsub : N ⊆ C.erase v := by
      intro w hw
      obtain ⟨hw,ha⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨ha.ne.symm, hw⟩
    have hm' := card_erase_of_mem (mem_of_mem_erase hv)
    have hnc := card_le_card hsub
    rw [hm'] at hnc
    have hl : f v ≤ N.card.choose 2 := by
      apply triangles_le_choose G
      intro s hst a ha
      obtain ⟨hc,hvs⟩ := (mem_trianglesThrough G).mp hst
      exact mem_filter.mpr ⟨htri v hv s hst (mem_of_mem_erase ha),
        hc.isClique hvs (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm⟩
    by_contra! hf
    have h4 : N.card = 4 := by
      have hn4 : N.card ≤ 4 := by omega
      interval_cases N.card <;> norm_num [Nat.choose] at hl <;> omega
    have ht : 5 ≤ ((trianglesThrough G v).filter (fun s => s ⊆ core G)).card := by
      have he : (trianglesThrough G v).filter (fun s => s ⊆ core G) = trianglesThrough G v :=
        filter_true_of_mem (htri v hv)
      rw [he]
      exact hf
    obtain ⟨c,hc,hcards⟩ := degree_four_doubling G (mem_of_mem_erase hv) h4 ht
    obtain ⟨A,B,hA,hB,hAB⟩ := petal_augments_double G (ne_of_mem_erase hv) hy hz
      hyr hyz hrz hN hc (mem_of_mem_erase hv) hcards
    have := hn A hA
    have := hn B hB
    omega
  have hsubset : (C.erase r).image f ⊆ Finset.Icc 2 4 := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨hs v (mem_of_mem_erase hv),cap v hv⟩
  have hb := card_le_card hsubset
  rw [card_image_of_injOn (fun _ hx _ hy he => hinj (mem_of_mem_erase hx) (mem_of_mem_erase hy) he),
    card_erase_of_mem hrC, hm, Nat.card_Icc] at hb
  omega

theorem core_five_shared_ears {p q r y z : α}
    (hm : (core G).card = 5) (hy : y ∉ core G) (hz : z ∉ core G) (hyz : y ≠ z)
    (hyp : G.Adj y p) (hyq : G.Adj y q) (hzp : G.Adj z p) (hzr : G.Adj z r)
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hyN : ∀ w, G.Adj y w → w = p ∨ w = q)
    (hzN : ∀ w, G.Adj z w → w = p ∨ w = r)
    (hp : p ∈ core G) (hq : q ∈ core G) (hr : r ∈ core G) :
    ∃ S, Feasible G S ∧ S.card = 4 := by
  let E : Finset α := {p,q,r}
  have hE : E.card ≤ 3 := by
    dsimp [E]
    have h₁ := card_insert_le p ({q,r} : Finset α)
    have h₂ := card_insert_le q ({r} : Finset α)
    rw [card_singleton] at h₂
    omega
  have hsub : E ⊆ core G := by simp [E, insert_subset_iff, hp, hq, hr]
  have hcard := card_sdiff_add_card_eq_card hsub
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (s := core G \ E) (show 2 ≤ _ by omega)
  have hS' : S ⊆ core G := hS.trans sdiff_subset
  have hnot (w : α) (hw : w ∈ E) : w ∉ S := fun h => (mem_sdiff.mp (hS h)).2 hw
  have hout (w : α) (hw : w ∈ E) : w ∉ insert y S ∧ w ∉ insert z S := by
    exact ⟨by simp [hnot w hw, show w ≠ y from fun e => hy (e ▸ hsub hw)],
      by simp [hnot w hw, show w ≠ z from fun e => hz (e ▸ hsub hw)]⟩
  have hzout : z ∉ S := fun h => hz (hS' h)
  have hyout : y ∉ insert z S := by simp [hyz, show y ∉ S from fun h => hy (hS' h)]
  have hbase := core_pair_feasible G hS' hs
  have hzS : Feasible G (insert z S) :=
    feasible_insert_degree_two G hbase (hnot p (by simp [E])) (hnot r (by simp [E])) hzp hzr hpr hzN
  have hyS : Feasible G (insert y (insert z S)) :=
    feasible_insert_degree_two G hzS (hout p (by simp [E])).2 (hout q (by simp [E])).2 hyp hyq hpq hyN
  exact ⟨_, hyS, by rw [card_insert_of_notMem hyout, card_insert_of_notMem hzout, hs]⟩


private theorem core_alphabet_max {C : Finset α} (hC : C.Nonempty)
    (hpos : ∀ v ∈ C, 0 < G.numTrianglesAtVertex v)
    (hinj : Set.InjOn (numTrianglesAtVertex G) ↑C) :
    ∃ v ∈ C, C.card ≤ G.numTrianglesAtVertex v := by
  obtain ⟨v,hv,hmax⟩ := exists_max_image C (numTrianglesAtVertex G) hC
  have hsub : C.image (numTrianglesAtVertex G) ⊆ Finset.Icc 1 (G.numTrianglesAtVertex v) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨hpos x hx,hmax x hx⟩
  have hb := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hb
  exact ⟨v,hv,by omega⟩


theorem core_six_universal (hm : (core G).card = 6)
    (hpos : ∀ x ∈ core G, 0 < G.numTrianglesAtVertex x)
    (hinj : Set.InjOn (numTrianglesAtVertex G) ↑(core G))
    (htri : ∀ x ∈ core G, ∀ s ∈ trianglesThrough G x, s ⊆ core G) :
    ∃ v ∈ core G, (coreNeighbors G v).card = 5 := by
  let C := core G
  have hmC : C.card = 6 := hm
  have hn : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,ht⟩ := core_alphabet_max G hn hpos hinj
  have hsub (x : α) : coreNeighbors G x ⊆ C.erase x := by
    intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨ha.ne.symm,hy⟩
  by_contra! hu
  have hcap (x : α) (hx : x ∈ C) : (coreNeighbors G x).card ≤ 4 := by
    have hd := card_le_card (hsub x)
    rw [card_erase_of_mem hx,hmC] at hd
    have := hu x hx
    omega
  let N := coreNeighbors G v
  let T := trianglesThrough G v
  have that (s : Finset α) (hs : s ∈ T) : s.erase v ⊆ N := by
    intro x hx
    obtain ⟨hc,hvs⟩ := (mem_trianglesThrough G).mp hs
    exact mem_filter.mpr ⟨htri v hv s hs (mem_of_mem_erase hx),
      hc.isClique hvs (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm⟩
  have hchoose := triangle_family_le_choose G (show T ⊆ trianglesThrough G v from Subset.rfl) that
  change C.card ≤ T.card at ht
  change T.card ≤ N.card.choose 2 at hchoose
  have hn4 : N.card = 4 := by
    have hd : N.card ≤ 4 := hcap v hv
    have hb (k : ℕ) (hk : k ≤ 3) : k.choose 2 ≤ 3 := by
      interval_cases k <;> decide
    by_contra he
    have hc := hb N.card (by omega)
    omega
  have htmap : T.image (fun s => s.erase v) ⊆ N.powersetCard 2 := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨hc,hvt⟩ := (mem_trianglesThrough G).mp ht
    exact mem_powersetCard.mpr ⟨that t ht, by simp [card_erase_of_mem hvt,hc.card_eq]⟩
  have hinj' : Set.InjOn (fun s : Finset α => s.erase v) ↑T := by
    intro s hs t ht he
    change s.erase v = t.erase v at he
    have hv₁ := ((mem_trianglesThrough G).mp hs).2
    have hv₂ := ((mem_trianglesThrough G).mp ht).2
    rw [← insert_erase hv₁, ← insert_erase hv₂, he]
  have hteq : T.image (fun s => s.erase v) = N.powersetCard 2 := by
    apply eq_of_subset_of_card_le htmap
    rw [card_image_of_injOn hinj',card_powersetCard,hn4]
    rw [hmC] at ht
    exact ht
  let K := insert v N
  have hKv : v ∉ N := by simp [N,coreNeighbors]
  have hK : K.card = 5 := by rw [card_insert_of_notMem hKv,hn4]
  have hKC : K ⊆ C := by
    exact insert_subset_iff.mpr ⟨hv,fun _ hw => (mem_filter.mp hw).1⟩
  have hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_filter.mp ((mem_insert.mp hy).resolve_left (Ne.symm hxy))).2
    rcases mem_insert.mp hy with rfl | hy
    · exact ((mem_filter.mp hx).2).symm
    have hab : ({x,y} : Finset α) ∈ N.powersetCard 2 :=
      mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hx,hy],card_pair hxy⟩
    rw [← hteq] at hab
    obtain ⟨s,hs,he⟩ := mem_image.mp hab
    change s.erase v = {x,y} at he
    have hx' : x ∈ s.erase v := by rw [he]; simp
    have hy' : y ∈ s.erase v := by rw [he]; simp
    exact ((mem_trianglesThrough G).mp hs).1.isClique
      (mem_of_mem_erase hx') (mem_of_mem_erase hy') hxy
  have hfull (x : α) (hx : x ∈ K) : coreNeighbors G x = K.erase x := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_filter.mpr ⟨hKC (mem_of_mem_erase hy),
        hclique x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm⟩
    · rw [card_erase_of_mem hx,hK]
      exact hcap x (hKC hx)
  have hrem := card_sdiff_add_card_eq_card hKC
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (C \ K).card by omega)
  obtain ⟨hwC,hwK⟩ := mem_sdiff.mp hw
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (trianglesThrough G w).card from hpos w hwC)
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := triangle_shape G hs
  have haC : a ∈ C := htri w hwC _ hs (by simp)
  have hbC : b ∈ C := htri w hwC _ hs (by simp)
  have hout (x : α) (hx : x ∈ C) (hax : G.Adj w x) : x ∈ C \ K := by
    refine mem_sdiff.mpr ⟨hx,fun hxK => hwK ?_⟩
    have h : w ∈ coreNeighbors G x := mem_filter.mpr ⟨hwC,hax.symm⟩
    rw [hfull x hxK] at h
    exact mem_of_mem_erase h
  have hbnd := one_lt_card.mpr ⟨a,hout a haC ha,b,hout b hbC hb,hab.ne⟩
  omega


theorem core_order_of_seven_count_obstruction (h : G.Connected)
    (hn : 2 < Fintype.card α) (hT : (counts G).card ≤ 7)
    (hfail : ¬ (G.kDominationNumber 2 : ℤ) ≤
      ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋) :
    (counts G).card = 7 ∧ ((core G).card = 5 ∨ (core G).card = 6) := by
  have ht : ¬ (counts G).card ≤ 6 :=
    fun hc => hfail (conjecture384b_of_card_le_six G h hn hc)
  obtain ⟨S,hs,hm⟩ := core_cut G
  have hcard := count_le_core_add_two G
  have hlt : (core G).card < 7 := by
    by_contra! he
    exact hfail (bound_of_feasible G hs (by omega))
  omega

end WrittenOnTheWallII.GraphConjecture384b
