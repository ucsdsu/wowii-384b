module

public import Wowii384b.Cut
public import Wowii384b.LowDegree

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

def EvenPath (U : Finset α) (p q : α) : Prop :=
  ∃ w : G.Walk p q, w.IsPath ∧ w.length % 2 = 0 ∧ ∀ v ∈ w.support, v ∈ U

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem evenPath_symm {U : Finset α} {p q : α} (hp : EvenPath G U p q) :
    EvenPath G U q p := by
  obtain ⟨w, hw, he, hs⟩ := hp
  exact ⟨w.reverse, w.isPath_reverse_iff.mpr hw, by simpa using he,
    fun v hv => hs v (by simpa [Walk.support_reverse] using hv)⟩

-- A first hit on a triangle gives two extensions of opposite parity.
omit [Fintype α] [DecidableRel G.Adj] in
private theorem evenPath_of_triangle {U : Finset α} {p q a b : α}
    (hp : p ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hab : G.Adj a b)
    (w : G.Walk q a) (hs : ∀ v ∈ w.support, v ∈ U ∧ v ≠ p) :
    EvenPath G U q p := by
  have extend {a b : α} (ha : a ∈ U) (hb : b ∈ U)
      (hpa : G.Adj p a) (hpb : G.Adj p b) (hab : G.Adj a b)
      (r : G.Walk q a) (hr : r.IsPath) (hs : ∀ v ∈ r.support, v ∈ U ∧ v ≠ p)
      (hbn : b ∉ r.support) : EvenPath G U q p := by
    have hpn : p ∉ r.support := fun h => (hs _ h).2 rfl
    by_cases he : r.length % 2 = 1
    · refine ⟨r.concat hpa.symm, hr.concat hpn _, by simp [Walk.length_concat]; omega, ?_⟩
      intro v hv
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      exact hv.elim (fun h => (hs v h).1) (fun h => h ▸ hp)
    · let r' := r.concat hab
      have hpn' : p ∉ r'.support := by simp [r', Walk.support_concat, hpn, hpb.ne]
      refine ⟨r'.concat hpb.symm, (hr.concat hbn _).concat hpn' _,
        by simp [r', Walk.length_concat]; omega, ?_⟩
      intro v hv
      simp only [r', Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      exact hv.elim (fun h => h.elim (fun h => (hs v h).1) (fun h => h ▸ hb)) (fun h => h ▸ hp)
  let r := w.bypass
  have hr : r.IsPath := w.bypass_isPath
  have hrs : ∀ v ∈ r.support, v ∈ U ∧ v ≠ p :=
    fun v hv => hs v (w.support_bypass_subset_support hv)
  by_cases h : b ∈ r.support
  · exact extend hb ha hpb hpa hab.symm (r.takeUntil b h) (hr.takeUntil h)
      (fun v hv => hrs v (r.support_takeUntil_subset_support h hv))
      (Walk.endpoint_notMem_support_takeUntil hr h hab.ne)
  · exact extend ha hb hpa hpb hab r hr hrs h

omit [Fintype α] [DecidableRel G.Adj] in
private theorem support_of_even_path {U : Finset α} {p q y : α}
    (hyp : G.Adj y p) (hyq : G.Adj y q) (hpq : p ≠ q) (hy : y ∉ U)
    (hp : EvenPath G U p q) :
    ∃ P : Finset α, ∃ c : α → Bool, P ⊆ insert y U ∧ y ∈ P ∧
      ∀ v ∈ P, ∃ a ∈ P, ∃ b ∈ P, G.Adj v a ∧ G.Adj v b ∧
        a ≠ b ∧ c a ≠ c v ∧ c b ≠ c v := by
  obtain ⟨w, hw, he, hU⟩ := hp
  let P := insert y w.support.toFinset
  let pin : α → Bool := fun v => if v = y then true else decide (w.support.idxOf v % 2 = 1)
  have hmem (i : ℕ) : w.getVert i ∈ P := by simp [P, w.getVert_mem_support]
  have hny (i : ℕ) : w.getVert i ≠ y := fun e => hy (e ▸ hU _ (w.getVert_mem_support i))
  have hcolor (i : ℕ) (hi : i ≤ w.length) :
      pin (w.getVert i) = decide (i % 2 = 1) := by
    have hi' : i < w.support.length := by rw [w.length_support]; omega
    rw [show pin (w.getVert i) = decide (w.support.idxOf (w.getVert i) % 2 = 1) by
      simp [pin, hny i], ← w.support_getElem_eq_getVert hi', hw.support_nodup.idxOf_getElem]
  have hdiff {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length)
      (h : i % 2 ≠ j % 2) : pin (w.getVert i) ≠ pin (w.getVert j) := by
    rw [hcolor i hi, hcolor j hj]
    intro hh
    have he : (i % 2 = 1) ↔ j % 2 = 1 := by
      rw [← decide_eq_true_eq (p := i % 2 = 1), ← decide_eq_true_eq (p := j % 2 = 1), hh]
    omega
  have hdistinct {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) (he : i ≠ j) :
      w.getVert i ≠ w.getVert j := fun e => he (hw.getVert_injOn hi hj e)
  have hlen : 0 < w.length := Nat.pos_of_ne_zero (fun h => hpq (Walk.eq_of_length_eq_zero h))
  have hpy : pin p = false := by simpa using hcolor 0 (Nat.zero_le _)
  have hqy : pin q = false := by simpa [he] using hcolor w.length le_rfl
  have hyy : pin y = true := by simp [pin]
  refine ⟨P, pin, ?_, by simp [P], ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hU v (List.mem_toFinset.mp hv))
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨p, by simpa using hmem 0, q, by simpa using hmem w.length, hyp, hyq,
        hpq, by simp [hpy, hyy], by simp [hqy, hyy]⟩
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
    by_cases hi0 : i = 0
    · subst i
      refine ⟨y, by simp [P], w.getVert 1, hmem 1, by simpa using hyp.symm,
        w.adj_getVert_succ hlen, (hny 1).symm, by simp [hyy, hpy], ?_⟩
      exact hdiff (by omega) (Nat.zero_le _) (by omega)
    by_cases hiend : i = w.length
    · subst i
      have hadj := (w.adj_getVert_succ (i := w.length - 1) (by omega)).symm
      rw [show w.length - 1 + 1 = w.length by omega] at hadj
      refine ⟨y, by simp [P], w.getVert (w.length-1), hmem _, by simpa using hyq.symm,
        hadj, (hny _).symm, by simp [hyy, hqy], hdiff (by omega) le_rfl (by omega)⟩
    · have hadj := (w.adj_getVert_succ (i := i - 1) (by omega)).symm
      rw [show i - 1 + 1 = i by omega] at hadj
      exact ⟨_, hmem (i - 1), _, hmem (i + 1), hadj, w.adj_getVert_succ (by omega),
        hdistinct (by omega) (by omega) (by omega),
        hdiff (by omega) hi (by omega), hdiff (by omega) hi (by omega)⟩


private theorem endpoint_support {p q y : α} {c : α → Bool}
    (hp : p ∈ core G) (hq : q ∈ core G) (hy : y ∉ core G)
    (hyp : G.Adj y p) (hyq : G.Adj y q) (hpq : G.Adj p q)
    (ht : 2 ≤ G.numTrianglesAtVertex p) (hno : ¬ EvenPath G (core G) q p)
    (hc : MinimalCut G (insert y (core G)) {p, q, y} c) :
    ∃ a : α, G.Adj p a ∧ a ≠ y ∧ a ∉ side (insert y (core G)) c (c p) := by
  classical
  have hl : G.degree y ≤ 2 := by
    have hh := mt (mem_core G).mpr hy
    omega
  have he : {p, y, q} ∈ trianglesThrough G p := triangle_mem G hyp.symm hpq hyq
  obtain ⟨s, hs, hse⟩ := exists_mem_ne (show 1 < (trianglesThrough G p).card from ht) {p, y, q}
  have hys : y ∉ s := by
    intro h
    apply hse
    apply low_triangle_unique G hl
    · exact (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp hs).1, h⟩
    · exact (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp he).1, by simp⟩
  obtain ⟨a, b, hpa, hpb, hab, rfl⟩ := triangle_shape G hs
  have hay : a ≠ y := fun h => hys (by simp [h])
  have hby : b ≠ y := fun h => hys (by simp [h])
  by_cases ha : a ∈ core G
  · by_cases hb : b ∈ core G
    · let reaches (v : α) : Prop :=
        ∃ w : G.Walk a v, ∀ x ∈ w.support, x ∈ core G ∧ x ≠ p
      let B := univ.filter reaches
      have haB : a ∈ B := mem_filter.mpr ⟨mem_univ _, ⟨Walk.nil, by simp [ha, hpa.ne.symm]⟩⟩
      have hcore : B ⊆ core G := fun v hv => by
        obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
        exact (hw v w.end_mem_support).1
      have hpB : p ∉ B := fun h => by
        obtain ⟨w, hw⟩ := (mem_filter.mp h).2
        exact (hw p w.end_mem_support).2 rfl
      have hqB : q ∉ B := fun h => by
        obtain ⟨w, hw⟩ := (mem_filter.mp h).2
        exact hno (evenPath_of_triangle G hp ha hb hpa hpb hab w.reverse
          (fun x hx => hw x (by simpa [Walk.support_reverse] using hx)))
      have hyB : y ∉ B := fun h => hy (hcore h)
      have hd : Disjoint B {p, q, y} := by
        rw [Finset.disjoint_left]
        intro v hv hpv
        simp only [mem_insert, mem_singleton] at hpv
        rcases hpv with rfl | rfl | rfl
        · exact hpB hv
        · exact hqB hv
        · exact hyB hv
      have hattach (v : α) (hv : v ∈ B) (w : α) (hw : w ∈ insert y (core G) \ B)
          (hvw : G.Adj v w) : w = p := by
        by_contra hn
        obtain ⟨hw, hwB⟩ := mem_sdiff.mp hw
        rcases mem_insert.mp hw with hw | hw
        · subst w
          have hneigh := (G.mem_neighborFinset y v).mpr hvw.symm
          rw [neighbors_of_degree_le_two G hl hyp hyq hpq.ne] at hneigh
          simp only [mem_insert, mem_singleton] at hneigh
          rcases hneigh with rfl | rfl
          · exact hpB hv
          · exact hqB hv
        · obtain ⟨r, hr⟩ := (mem_filter.mp hv).2
          apply hwB
          refine mem_filter.mpr ⟨mem_univ _, r.concat hvw, ?_⟩
          intro x hx
          simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          exact hx.elim (hr x) (fun e => e ▸ ⟨hw, hn⟩)
      obtain ⟨v, hv, hpv, hn⟩ := hc.branch_support G
        (fun v hv => mem_insert_of_mem (hcore hv)) (mem_sdiff.mpr ⟨mem_insert_of_mem hp, hpB⟩)
        haB hpa hd hattach
      exact ⟨v, hpv, fun e => hyB (e ▸ hv), fun hm => hn (mem_filter.mp hm).2⟩
    · exact ⟨b, hpb, hby, by simp [side, hb, hby]⟩
  · exact ⟨a, hpa, hay, by simp [side, ha, hay]⟩

private theorem pinned_partition {y : α} {P : Finset α} {c : α → Bool}
    (hc : MinimalCut G (insert y (core G)) P c) (hy : y ∈ P)
    (hh : ∀ v ∈ P, ∃ a b : α, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      a ∉ side (insert y (core G)) c (c v) ∧ b ∉ side (insert y (core G)) c (c v)) :
    ∃ S, Feasible G S ∧ (insert y (core G)).card ≤ 2 * S.card := by
  apply large_side G (W := insert y (core G)) (c := c)
  intro b v hv
  have ⟨hw, he⟩ := mem_filter.mp hv
  by_cases hp : v ∈ P
  · simpa [he] using hh v hp
  · have hu : v ∈ core G := (mem_insert.mp hw).resolve_left (fun e => hp (e ▸ hy))
    simpa [he] using feasible_of_local_bound G ((mem_core G).mp hu) (hc.local_bound G hw hp)

theorem extend_core_cut {y : α} (hy : y ∉ core G) (hty : 0 < G.numTrianglesAtVertex y)
    (ht : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v)
    (h : G.Connected) (hne : (core G).Nonempty) :
    ∃ S, Feasible G S ∧ (core G).card + 1 ≤ 2 * S.card := by
  classical
  have hl : G.degree y ≤ 2 := by
    have hh := mt (mem_core G).mpr hy
    omega
  obtain ⟨t, ht'⟩ := card_pos.mp (show 0 < (trianglesThrough G y).card from hty)
  obtain ⟨p, q, hyp, hyq, hpq, rfl⟩ := triangle_shape G ht'
  rw [← card_insert_of_notMem hy]
  by_cases BOTH : p ∈ core G ∧ q ∈ core G
  · obtain ⟨hp, hq⟩ := BOTH
    by_cases he : EvenPath G (core G) p q
    · obtain ⟨P, pin, _, hyP, hpin⟩ := support_of_even_path G hyp hyq hpq.ne hy he
      obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) P pin
      apply pinned_partition G hc hyP
      intro v hv
      obtain ⟨a, ha, b, hb, hva, hvb, hab, hca, hcb⟩ := hpin v hv
      exact ⟨a, b, hva, hvb, hab, fun hm => hca (by rw [← hce a ha, ← hce v hv]; exact (mem_filter.mp hm).2),
        fun hm => hcb (by rw [← hce b hb, ← hce v hv]; exact (mem_filter.mp hm).2)⟩
    · obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) {p, q, y} (fun v => decide (v = y))
      have hcy : c y = true := by simpa using hce y (by simp)
      have hcp : c p = false := by simpa [hyp.ne.symm] using hce p (by simp)
      have hcq : c q = false := by simpa [hyq.ne.symm] using hce q (by simp)
      have hnot (a b : α) (hn : c a ≠ c b) : a ∉ side (insert y (core G)) c (c b) :=
        fun hm => hn (mem_filter.mp hm).2
      apply pinned_partition G hc (by simp)
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv
      · subst v
        obtain ⟨a, ha, hay, haS⟩ := endpoint_support G hp hq hy hyp hyq hpq (ht _ hp)
          (fun hh => he (evenPath_symm G hh)) hc
        exact ⟨a, y, ha, hyp.symm, hay, haS, hnot y p (by simp [hcy, hcp])⟩
      · subst v
        have hc' : MinimalCut G (insert y (core G)) {q, p, y} c := by
          simpa [insert_comm] using hc
        obtain ⟨a, ha, hay, haS⟩ := endpoint_support G hq hp hy hyq hyp hpq.symm (ht _ hq) he hc'
        exact ⟨a, y, ha, hyq.symm, hay, haS, hnot y q (by simp [hcy, hcq])⟩
      · subst v
        exact ⟨p, q, hyp, hyq, hpq.ne, hnot p y (by simp [hcy, hcp]), hnot q y (by simp [hcy, hcq])⟩
  · have petal {p q : α} (hp : p ∈ core G) (hq : q ∉ core G)
        (hyp : G.Adj y p) (hyq : G.Adj y q) (hpq : G.Adj p q) :
        ∃ S, Feasible G S ∧ (insert y (core G)).card ≤ 2 * S.card := by
      obtain ⟨c, hce, hc⟩ := exists_minimalCut G (insert y (core G)) {y, p} (fun v => decide (v = y))
      have hcy : c y = true := by simpa using hce y (by simp)
      have hcp : c p = false := by simpa [hyp.ne.symm] using hce p (by simp)
      have hnot (a b : α) (hn : c a ≠ c b) : a ∉ side (insert y (core G)) c (c b) :=
        fun hm => hn (mem_filter.mp hm).2
      have hqout (b : Bool) : q ∉ side (insert y (core G)) c b := by simp [side, hq, hyq.ne.symm]
      apply pinned_partition G hc (by simp)
      intro v hv
      rcases mem_insert.mp hv with hv | hv
      · subst v
        exact ⟨p, q, hyp, hyq, hpq.ne, hnot p y (by simp [hcy, hcp]), hqout _⟩
      · have hvp := mem_singleton.mp hv
        subst v
        exact ⟨y, q, hyp.symm, hpq, hyq.ne, hnot y p (by simp [hcy, hcp]), hqout _⟩
    by_cases hp : p ∈ core G
    · exact petal hp (fun hq => BOTH ⟨hp, hq⟩) hyp hyq hpq
    by_cases hq : q ∈ core G
    · exact petal hq hp hyq hyp hpq.symm
    have hclosed : (↑({y, p, q} : Finset α) : Set α) = Set.univ := by
      apply closed_eq_univ G h ⟨y, by simp⟩
      intro v w hv hw
      have hv' : v ∈ ({y,p,q} : Finset α) := hv
      have hmem := (G.mem_neighborFinset v w).mpr hw
      have hlo (x : α) (hx : x ∉ core G) : G.degree x ≤ 2 := by
        have hh := mt (mem_core G).mpr hx
        omega
      simp only [mem_insert, mem_singleton] at hv'
      change w ∈ ({y,p,q} : Finset α)
      rcases hv' with rfl | rfl | rfl
      · rw [neighbors_of_degree_le_two G hl hyp hyq hpq.ne] at hmem
        exact mem_insert_of_mem hmem
      · rw [neighbors_of_degree_le_two G (hlo _ hp) hyp.symm hpq hyq.ne] at hmem
        rcases mem_insert.mp hmem with rfl | hh
        · simp
        · simp [mem_singleton.mp hh]
      · rw [neighbors_of_degree_le_two G (hlo _ hq) hyq.symm hpq.symm hyp.ne] at hmem
        rcases mem_insert.mp hmem with rfl | hh
        · simp
        · simp [mem_singleton.mp hh]
    obtain ⟨v, hv⟩ := hne
    have hm : v ∈ ({y, p, q} : Finset α) := by
      change v ∈ (↑({y,p,q} : Finset α) : Set α)
      rw [hclosed]
      exact Set.mem_univ _
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact (hy hv).elim
    · exact (hp hv).elim
    · exact (hq hv).elim

theorem conjecture384b_of_even (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α)
    (heven : Even (Finset.univ.image (numTrianglesAtVertex G)).card) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  change Even (counts G).card at heven
  have hm := count_le_core_add_two G
  obtain ⟨k, hk⟩ := heven
  by_cases hs : (counts G).card ≤ 2
  · obtain ⟨S, hf, hS⟩ := singleton_feasible G h hn
    exact bound_of_feasible G hf (by omega)
  by_cases he : (counts G).card = (core G).card + 2
  · obtain ⟨ht, y, hy, hty⟩ := saturated_core G he
    obtain ⟨S, hf, hS⟩ := extend_core_cut G hy (by omega) ht h (card_pos.mp (by omega))
    exact bound_of_feasible G hf (by omega)
  · obtain ⟨S, hf, hS⟩ := core_cut G
    exact bound_of_feasible G hf (by omega)

end WrittenOnTheWallII.GraphConjecture384b
