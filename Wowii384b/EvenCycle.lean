module

public import Wowii384b.Ear

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

def OutsideSupport (v : α) (S : Finset α) : Prop :=
  ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ∉ S ∧ b ∉ S

theorem pinned_doubling_cut {D O P Q : Finset α}
    (hD : D ⊆ core G) (hO : O ⊆ core G) (hDO : Disjoint D O)
    (hPQ : Disjoint P Q)
    (hpin : ∀ b : Bool, ∀ v ∈ (if b then Q else P) ∪ D,
      OutsideSupport G v (((core G \ (D ∪ O)) \ (if b then P else Q)) ∪ D))
    (hfree : ∀ v ∈ core G \ (D ∪ O), v ∉ P ∪ Q →
      3 ≤ ((core G \ (D ∪ O)).filter (G.Adj v)).card +
        2 * ((G.neighborFinset v) \ ((core G \ (D ∪ O)) ∪ D)).card)
    (_hP : P ⊆ core G \ (D ∪ O)) (_hQ : Q ⊆ core G \ (D ∪ O)) :
    ∃ c : α → Bool, (∀ v ∈ P, c v = false) ∧ (∀ v ∈ Q, c v = true) ∧
      (∀ b, Feasible G (side (core G \ (D ∪ O)) c b ∪ D)) ∧
      (side (core G \ (D ∪ O)) c false ∪ D).card +
        (side (core G \ (D ∪ O)) c true ∪ D).card =
          (core G).card + D.card - O.card := by
  let W := core G \ (D ∪ O)
  obtain ⟨c, hc, hm⟩ := exists_minimalCut G W (P ∪ Q) (fun v => decide (v ∈ Q))
  have hp (v : α) (hv : v ∈ P) : c v = false := by
    simpa [fun h => disjoint_left.mp hPQ hv h] using hc v (mem_union_left Q hv)
  have hq (v : α) (hv : v ∈ Q) : c v = true := by
    simpa [hv] using hc v (mem_union_right P hv)
  have hoff (b : Bool) : Disjoint (side W c b) D :=
    disjoint_left.mpr fun v hv hd => (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_union_left O hd)
  refine ⟨c, hp, hq, ?_, ?_⟩
  · intro b v hv
    have hsub : side W c b ∪ D ⊆ (W \ (if b then P else Q)) ∪ D := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨hw, he⟩ := mem_filter.mp hx
        apply mem_union_left
        refine mem_sdiff.mpr ⟨hw, ?_⟩
        cases b
        · exact fun h => Bool.noConfusion ((hq x h).symm.trans he)
        · exact fun h => Bool.noConfusion ((hp x h).symm.trans he)
      · exact mem_union_right _ hx
    by_cases hvp : v ∈ (if b then Q else P) ∪ D
    · obtain ⟨a, z, ha, hz, hne, hoa, hoz⟩ := hpin b v hvp
      exact ⟨a, z, ha, hz, hne, fun h => hoa (hsub h), fun h => hoz (hsub h)⟩
    · have hvD : v ∉ D := fun h => hvp (mem_union_right _ h)
      obtain ⟨hvW, hvb⟩ := mem_filter.mp ((mem_union.mp hv).resolve_right hvD)
      have hvF : v ∉ P ∪ Q := by
        intro hf
        rcases mem_union.mp hf with h | h
        · have e := (hp v h).symm.trans hvb
          exact hvp (by rw [← e]; exact mem_union_left _ h)
        · have e := (hq v h).symm.trans hvb
          exact hvp (by rw [← e]; exact mem_union_left _ h)
      exact cut_free_support G hm hvW hvF (show Disjoint W D from
        disjoint_left.mpr fun x hx hd => (mem_sdiff.mp hx).2 (mem_union_left O hd))
        hvb (hfree v hvW hvF)
  · rw [card_union_of_disjoint (hoff false), card_union_of_disjoint (hoff true)]
    have he : side W c true = W.filter (fun v => ¬ c v = false) := by
      ext v
      simp [side]
    have hs : (side W c false).card + (side W c true).card = W.card := by
      rw [he]
      exact card_filter_add_card_filter_not ..
    have hh := card_sdiff_add_card_eq_card (union_subset hD hO)
    rw [card_union_of_disjoint hDO] at hh
    change W.card + _ = _ at hh
    omega


def coreNeighbors (v : α) : Finset α := (core G).filter (G.Adj v)

theorem cut_neighbor_count (v : α) (W D : Finset α) (hWD : Disjoint W D) :
    (W.filter (G.Adj v)).card + (D.filter (G.Adj v)).card +
      (G.neighborFinset v \ (W ∪ D)).card = G.degree v := by
  have hU : (G.neighborFinset v) ∩ (W ∪ D) =
      W.filter (G.Adj v) ∪ D.filter (G.Adj v) := by
    ext w
    simp only [mem_inter, mem_union, mem_filter, G.mem_neighborFinset]
    tauto
  have hd : Disjoint (W.filter (G.Adj v)) (D.filter (G.Adj v)) :=
    disjoint_left.mpr fun _ hw hd => disjoint_left.mp hWD (mem_filter.mp hw).1 (mem_filter.mp hd).1
  have h := card_sdiff_add_card_inter (G.neighborFinset v) (W ∪ D)
  rw [hU, card_union_of_disjoint hd, card_neighborFinset_eq_degree] at h
  omega

theorem double_with_pins {v : α} {P Q : Finset α} (hv : v ∈ core G)
    (hP : P ⊆ coreNeighbors G v) (hQ : Q ⊆ coreNeighbors G v)
    (hPQ : Disjoint P Q) (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card)
    (hcrossP : ∀ x ∈ P, 2 ≤ (Q.filter (G.Adj x)).card)
    (hcrossQ : ∀ x ∈ Q, 2 ≤ (P.filter (G.Adj x)).card)
    (hblock : ∀ x ∈ coreNeighbors G v, G.degree x = 3 → coreNeighbors G x = G.neighborFinset x →
      x ∈ P ∪ Q) :
    ∃ c : α → Bool,
      (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) ∧
      (insert v (side ((core G).erase v) c false)).card +
        (insert v (side ((core G).erase v) c true)).card = (core G).card + 1 := by
  have hW : core G \ ({v} ∪ (∅ : Finset α)) = (core G).erase v := by ext x; simp [and_comm]
  have sub (R : Finset α) (hR : R ⊆ coreNeighbors G v) :
      R ⊆ core G \ ({v} ∪ (∅ : Finset α)) := by
    rw [hW]
    intro x hx
    obtain ⟨hx, ha⟩ := mem_filter.mp (hR hx)
    exact mem_erase.mpr ⟨ha.ne.symm, hx⟩
  have pin (R U : Finset α) (hR : R ⊆ coreNeighbors G v) (hc : 2 ≤ R.card)
      (hcross : ∀ x ∈ U, 2 ≤ (R.filter (G.Adj x)).card) :
      ∀ x ∈ U ∪ {v}, OutsideSupport G x (((core G).erase v \ R) ∪ {v}) := by
    intro x hx
    have ho (y : α) (hy : y ∈ R) : y ∉ (((core G).erase v \ R) ∪ {v}) := by
      simp [(mem_filter.mp (hR hy)).2.ne.symm, hy]
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (hcross x hx)
      exact ⟨a, b, (mem_filter.mp ha).2, (mem_filter.mp hb).2, hab,
        ho a (mem_filter.mp ha).1, ho b (mem_filter.mp hb).1⟩
    · obtain rfl := mem_singleton.mp hx
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
      exact ⟨a, b, (mem_filter.mp (hR ha)).2, (mem_filter.mp (hR hb)).2, hab, ho a ha, ho b hb⟩
  obtain ⟨c, _, _, hf, hs⟩ := pinned_doubling_cut G (D := {v}) (O := ∅)
    (singleton_subset_iff.mpr hv) (empty_subset _) (by simp) hPQ
    (fun b => by cases b; exact hW ▸ pin Q P hQ hq hcrossP; exact hW ▸ pin P Q hP hp hcrossQ)
    (by
      rw [hW]
      intro x hx hxP
      have hdeg := (mem_core G).mp (mem_of_mem_erase hx)
      have hd := cut_neighbor_count G x ((core G).erase v) {v} (by simp)
      have hU : (core G).erase v ∪ {v} = core G := by
        rw [union_singleton, insert_erase hv]
      rw [hU] at hd ⊢
      by_cases ha : G.Adj x v
      · have hsingle : ({v} : Finset α).filter (G.Adj x) = {v} := by simp [ha]
        rw [hsingle, card_singleton] at hd
        by_cases he : G.degree x = 3
        · have hn : (G.neighborFinset x \ core G).Nonempty := by
            by_contra! hn
            rw [sdiff_eq_empty_iff_subset] at hn
            have e : coreNeighbors G x = G.neighborFinset x := by
              ext y
              simp only [coreNeighbors, mem_filter, G.mem_neighborFinset]
              exact ⟨And.right, fun hy => ⟨hn ((G.mem_neighborFinset x y).mpr hy), hy⟩⟩
            exact hxP (hblock x (mem_filter.mpr ⟨mem_of_mem_erase hx, ha.symm⟩) he e)
          have := card_pos.mpr hn
          omega
        · omega
      · have hsingle : ({v} : Finset α).filter (G.Adj x) = ∅ := by simp [ha]
        rw [hsingle, card_empty] at hd
        omega)
    (sub P hP) (sub Q hQ)
  rw [hW] at hf hs
  exact ⟨c, by simpa only [union_singleton] using hf,
    by simpa only [union_singleton, card_singleton, card_empty, Nat.sub_zero] using hs⟩


theorem even_cycle_neighborhood {v x : α} (hv : v ∈ core G)
    (p : G.Walk x x) (hc : p.IsCycle) (he : Even p.length)
    (hN : ∀ w ∈ p.support, w ∈ coreNeighbors G v)
    (hblock : ∀ w ∈ coreNeighbors G v, G.degree w = 3 →
      coreNeighbors G w = G.neighborFinset w → w ∈ p.support) :
    ∃ c : α → Bool,
      (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) ∧
      (insert v (side ((core G).erase v) c false)).card +
        (insert v (side ((core G).erase v) c true)).card = (core G).card + 1 := by
  have hthree := hc.three_le_length
  have hpar := Nat.even_iff.mp he
  have hfour : 4 ≤ p.length := by omega
  let pins (b : ℕ) := ((range p.length).filter (fun i => i % 2 = b)).image p.getVert
  have hmem (i b : ℕ) (hi : i < p.length) (hb : i % 2 = b) : p.getVert i ∈ pins b :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi, hb⟩)
  have hinj {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
      (hij : p.getVert i = p.getVert j) : i = j :=
    hc.getVert_injOn' (show i ≤ p.length - 1 by omega)
      (show j ≤ p.length - 1 by omega) hij
  have hsub (b : ℕ) : pins b ⊆ coreNeighbors G v := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact hN _ (p.getVert_mem_support i)
  have hsize (i b : ℕ) (hi : i < 2) (hb : i % 2 = b) : 2 ≤ (pins b).card :=
    one_lt_card.mpr ⟨_, hmem i b (by omega) hb, _, hmem (i + 2) b (by omega) (by omega),
      fun e => by have := hinj (i := i) (j := i + 2) (by omega) (by omega) e; omega⟩
  have hcross (b : ℕ) (hb : b ≤ 1) :
      ∀ w ∈ pins b, 2 ≤ ((pins (1 - b)).filter (G.Adj w)).card := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    let j := if i = 0 then p.length - 1 else i - 1
    let k := if i + 1 = p.length then 0 else i + 1
    have hj : j < p.length := by dsimp [j]; split <;> omega
    have hk : k < p.length := by dsimp [k]; split <;> omega
    have hjp : j % 2 = 1 - b := by dsimp [j]; split <;> omega
    have hkp : k % 2 = 1 - b := by dsimp [k]; split <;> omega
    have hjk : j ≠ k := by dsimp [j,k]; split <;> split <;> omega
    have haj : G.Adj (p.getVert i) (p.getVert j) := by
      dsimp [j]
      split
      · rename_i e
        subst i
        simpa [show p.length - 1 + 1 = p.length by omega] using
          (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
      · simpa [show i - 1 + 1 = i by omega] using
          (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    have hak : G.Adj (p.getVert i) (p.getVert k) := by
      dsimp [k]
      split
      · rename_i e
        simpa [e] using p.adj_getVert_succ hi'
      · exact p.adj_getVert_succ hi'
    exact one_lt_card.mpr ⟨_, mem_filter.mpr ⟨hmem j _ hj hjp, haj⟩,
      _, mem_filter.mpr ⟨hmem k _ hk hkp, hak⟩, fun e => hjk (hinj hj hk e)⟩
  refine double_with_pins G hv (hsub 0) (hsub 1) ?_
    (hsize 0 0 (by decide) rfl) (hsize 1 1 (by decide) rfl)
    (hcross 0 (by decide)) (hcross 1 (by decide)) ?_
  · apply Finset.disjoint_left.mpr
    intro w h0 h1
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h0
    obtain ⟨j, hj, e⟩ := mem_image.mp h1
    obtain ⟨hi, hpi⟩ := mem_filter.mp hi
    obtain ⟨hj, hpj⟩ := mem_filter.mp hj
    have h := hinj (mem_range.mp hj) (mem_range.mp hi) e
    omega
  · intro w hw hd hcn
    have hs := hblock w hw hd hcn
    let i := p.support.idxOf w
    have eq : p.getVert i = w := p.getVert_support_idxOf hs
    rw [← eq]
    have hi : i < p.length ∨ p.length ≤ i := by omega
    rcases hi with hi | hi
    · by_cases h : i % 2 = 0
      · exact mem_union_left _ (hmem i 0 hi h)
      · exact mem_union_right _ (hmem i 1 hi (by omega))
    · rw [p.getVert_of_length_le hi, ← p.getVert_zero]
      exact mem_union_left _ (hmem 0 0 (by omega) rfl)


omit [Fintype α] [DecidableRel G.Adj] in
theorem feasible_insert_degree_two {S : Finset α} {y z r : α}
    (hS : Feasible G S) (hr : r ∉ S) (hz : z ∉ S)
    (hyr : G.Adj y r) (hyz : G.Adj y z) (hrz : r ≠ z)
    (hN : ∀ w, G.Adj y w → w = r ∨ w = z) :
    Feasible G (insert y S) := by
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · exact ⟨r, z, hyr, hyz, hrz,
      by simp [hyr.ne.symm, hr], by simp [hyz.ne.symm, hz]⟩
  · obtain ⟨a, b, ha, hb, hab, hoa, hob⟩ := hS w hw
    have hn : ¬ G.Adj y w := fun h => (hN w h).elim (fun h => hr (h ▸ hw))
      (fun h => hz (h ▸ hw))
    have out {x : α} (hx : G.Adj w x) (ho : x ∉ S) : x ∉ insert y S := by
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact hn hx.symm
      · exact ho h
    exact ⟨a, b, ha, hb, hab, out ha hoa, out hb hob⟩

theorem petal_augments_double {v r y z : α} {c : α → Bool}
    (hvr : v ≠ r) (hy : y ∉ core G) (hz : z ∉ core G)
    (hyr : G.Adj y r) (hyz : G.Adj y z) (hrz : r ≠ z)
    (hN : ∀ w, G.Adj y w → w = r ∨ w = z)
    (hf : ∀ b, Feasible G (insert v (side ((core G).erase v) c b)))
    (hv : v ∈ core G)
    (hs : (insert v (side ((core G).erase v) c false)).card +
      (insert v (side ((core G).erase v) c true)).card = (core G).card + 1) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
  let S (b : Bool) := insert v (side ((core G).erase v) c b)
  have hout {w : α} (hw : w ∉ core G) (b : Bool) : w ∉ S b := by
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact hw hv
    · exact hw (mem_of_mem_erase (mem_filter.mp h).1)
  have hr : r ∉ S (!c r) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hvr h.symm
    · have e := (mem_filter.mp h).2
      cases he : c r <;> simp [he] at e
  refine ⟨insert y (S (!c r)), S (c r),
    feasible_insert_degree_two G (hf _) hr (hout hz _) hyr hyz hrz hN, hf _, ?_⟩
  rw [card_insert_of_notMem (hout hy _)]
  change (S false).card + (S true).card = _ at hs
  cases c r <;> simp at * <;> omega

omit [Fintype α] in
private theorem four_vertices {N : Finset α} (hN : N.card = 4) {a b : α}
    (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    ∃ c d, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ N = {a,b,c,d} := by
  have hpair : ({a,b} : Finset α) ⊆ N := by simp [insert_subset_iff, ha, hb]
  have hcard := card_sdiff_add_card_eq_card hpair
  have htwo : (N \ {a,b}).card = 2 := by
    rw [card_pair hab, hN] at hcard
    omega
  obtain ⟨c,d,hcd,he⟩ := card_eq_two.mp htwo
  have hc : c ∈ N \ {a,b} := by rw [he]; simp
  have hd : d ∈ N \ {a,b} := by rw [he]; simp
  have hce := (mem_sdiff.mp hc).2
  have hde := (mem_sdiff.mp hd).2
  simp only [mem_insert, mem_singleton, not_or] at hce hde
  refine ⟨c,d,Ne.symm hce.1,Ne.symm hde.1,Ne.symm hce.2,Ne.symm hde.2,hcd,?_⟩
  rw [← sdiff_union_of_subset hpair, he]
  ext x
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

theorem degree_four_spanning_cycle {v : α} (hn : (coreNeighbors G v).card = 4)
    (ht : 5 ≤ ((trianglesThrough G v).filter (fun s => s ⊆ core G)).card) :
    ∃ a b c d, coreNeighbors G v = {a,b,c,d} ∧
      a ≠ b ∧ c ≠ d ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d := by
  classical
  let N := coreNeighbors G v
  let T := (trianglesThrough G v).filter (fun s => s ⊆ core G)
  let E := N.powersetCard 2
  have hE : E.card = 6 := by rw [show E = N.powersetCard 2 from rfl, card_powersetCard, show N.card = 4 from hn]; decide
  have him (s : Finset α) (hs : s ∈ T) : s.erase v ∈ E := by
    obtain ⟨ht, hsC⟩ := mem_filter.mp hs
    obtain ⟨hc, hv⟩ := (mem_trianglesThrough G).mp ht
    refine mem_powersetCard.mpr ⟨?_, by simp [card_erase_of_mem hv, hc.card_eq]⟩
    intro x hx
    exact mem_filter.mpr ⟨hsC (mem_of_mem_erase hx),
      hc.isClique hv (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm⟩
  have hinj : Set.InjOn (fun s : Finset α => s.erase v) ↑T := by
    intro s hs t hts he
    have hv := ((mem_trianglesThrough G).mp (mem_filter.mp hs).1).2
    have hv' := ((mem_trianglesThrough G).mp (mem_filter.mp hts).1).2
    change s.erase v = t.erase v at he
    rw [← insert_erase hv, ← insert_erase hv', he]
  have miss {a b : α} (h : ¬ G.Adj a b) (hab : a ≠ b) :
      ∀ s ∈ T, s.erase v ≠ {a,b} := by
    intro s hs he
    have ha : a ∈ s.erase v := by rw [he]; simp
    have hb : b ∈ s.erase v := by rw [he]; simp
    have hc := ((mem_trianglesThrough G).mp (mem_filter.mp hs).1).1
    exact h (hc.isClique (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab)
  have pair (a b : α) (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
      ({a,b} : Finset α) ∈ E := mem_powersetCard.mpr
    ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩
  have unique {a b x y : α} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) (h : ¬G.Adj a b)
      (hx : x ∈ N) (hy : y ∈ N) (hxy : x ≠ y) (hne : ({a,b} : Finset α) ≠ {x,y}) :
      G.Adj x y := by
    by_contra hnxy
    have hp := pair a b ha hb hab
    have hq := pair x y hx hy hxy
    have hq' : ({x,y} : Finset α) ∈ E.erase {a,b} := mem_erase.mpr ⟨hne.symm, hq⟩
    have hcard := card_erase_of_mem hp
    have hcard' := card_erase_of_mem hq'
    have hbnd := card_le_card_of_injOn (t := (E.erase {a,b}).erase {x,y})
      (fun s : Finset α => s.erase v)
      (fun s hs => mem_erase.mpr ⟨miss hnxy hxy s hs,
        mem_erase.mpr ⟨miss h hab s hs, him s hs⟩⟩) hinj
    change 5 ≤ T.card at ht
    omega
  by_cases h : ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨a,ha,b,hb,hab,hnab⟩ := h
    obtain ⟨c,d,hac,had,hbc,hbd,hcd,he⟩ := four_vertices hn ha hb hab
    have hc : c ∈ N := by change c ∈ coreNeighbors G v; rw [he]; simp
    have hd : d ∈ N := by change d ∈ coreNeighbors G v; rw [he]; simp
    have cross {x y : α} (hx : x ∈ N) (hy : y ∈ N) (hxy : x ≠ y)
        (hya : y ≠ a) (hyb : y ≠ b) : G.Adj x y :=
      unique ha hb hab hnab hx hy hxy (fun e => by
        have hm : y ∈ ({x,y} : Finset α) := by simp
        rw [← e] at hm
        simp [hya, hyb] at hm)
    exact ⟨a,b,c,d,he,hab,hcd,
      cross ha hc hac hac.symm hbc.symm, cross ha hd had had.symm hbd.symm,
      cross hb hc hbc hac.symm hbc.symm, cross hb hd hbd had.symm hbd.symm⟩
  · push Not at h
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < N.card by change 1 < (coreNeighbors G v).card; omega)
    obtain ⟨c,d,hac,had,hbc,hbd,hcd,he⟩ := four_vertices hn ha hb hab
    have hc : c ∈ N := by change c ∈ coreNeighbors G v; rw [he]; simp
    have hd : d ∈ N := by change d ∈ coreNeighbors G v; rw [he]; simp
    exact ⟨a,b,c,d,he,hab,hcd,h a ha c hc hac,h a ha d hd had,h b hb c hc hbc,h b hb d hd hbd⟩


theorem degree_four_doubling {v : α} (hv : v ∈ core G)
    (hn : (coreNeighbors G v).card = 4)
    (ht : 5 ≤ ((trianglesThrough G v).filter (fun s => s ⊆ core G)).card) :
    ∃ c : α → Bool,
      (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) ∧
      (insert v (side ((core G).erase v) c false)).card +
        (insert v (side ((core G).erase v) c true)).card = (core G).card + 1 := by
  obtain ⟨a,b,c,d,he,hab,hcd,hac,had,hbc,hbd⟩ := degree_four_spanning_cycle G hn ht
  have hsubP : ({a,b} : Finset α) ⊆ coreNeighbors G v := by rw [he]; simp [insert_subset_iff]
  have hsubQ : ({c,d} : Finset α) ⊆ coreNeighbors G v := by rw [he]; simp [insert_subset_iff]
  have hcross {R : Finset α} {x y z : α} (hy : y ∈ R) (hz : z ∈ R)
      (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z) :
      2 ≤ (R.filter (G.Adj x)).card :=
    one_lt_card.mpr ⟨y, mem_filter.mpr ⟨hy,hxy⟩, z, mem_filter.mpr ⟨hz,hxz⟩, hyz⟩
  refine double_with_pins G hv hsubP hsubQ ?_ (by rw [card_pair hab])
    (by rw [card_pair hcd]) ?_ ?_ ?_
  · apply Finset.disjoint_left.mpr
    intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · simp [hac.ne, had.ne]
    · simp [hbc.ne, hbd.ne]
  · intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact hcross (by simp) (by simp) hcd hac had
    · exact hcross (by simp) (by simp) hcd hbc hbd
  · intro x hx
    rcases (show x = c ∨ x = d by simpa using hx) with rfl | rfl
    · exact hcross (by simp) (by simp) hab hac.symm hbc.symm
    · exact hcross (by simp) (by simp) hab had.symm hbd.symm
  · intro x hx _ _
    rw [he] at hx
    simpa only [mem_union, mem_insert, mem_singleton, or_assoc, or_left_comm, or_comm] using hx


omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem even_cycle_of_three_paths {x y : α} (p q r : G.Walk x y)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hpq : p.support.tail.Disjoint q.reverse.support.tail)
    (hpr : p.support.tail.Disjoint r.reverse.support.tail)
    (hqr : q.support.tail.Disjoint r.reverse.support.tail)
    (lpq : 1 < p.length ∨ 1 < q.length)
    (lpr : 1 < p.length ∨ 1 < r.length)
    (lqr : 1 < q.length ∨ 1 < r.length) :
    ∃ c : G.Walk x x, c.IsCycle ∧ Even c.length := by
  have join (a b : G.Walk x y) (ha : a.IsPath) (hb : b.IsPath)
      (hd : a.support.tail.Disjoint b.reverse.support.tail)
      (hl : 1 < a.length ∨ 1 < b.length) (he : a.length % 2 = b.length % 2) :
      ∃ c : G.Walk x x, c.IsCycle ∧ Even c.length := by
    refine ⟨a.append b.reverse, ha.isCycle_append (b.isPath_reverse_iff.mpr hb) hd
      (by simpa using hl), ?_⟩
    rw [Nat.even_iff, Walk.length_append, Walk.length_reverse]
    omega
  by_cases e : p.length % 2 = q.length % 2
  · exact join p q hp hq hpq lpq e
  by_cases e' : p.length % 2 = r.length % 2
  · exact join p r hp hr hpr lpr e'
  exact join q r hq hr hqr lqr (by omega)


/-- A graph without even cycles has a leaf in every bipartite cut. -/
theorem crossing_leaf (W : Finset α) (c : α → Bool) (hne : W.Nonempty)
    (hfree : ∀ x : α, ∀ p : G.Walk x x, p.IsCycle →
      (∀ w ∈ p.support, w ∈ W) → ¬ Even p.length) :
    ∃ x ∈ W, (W.filter fun y => G.Adj x y ∧ c y ≠ c x).card ≤ 1 := by
  classical
  let ok (n : ℕ) := ∃ x y : α, ∃ p : G.Walk x y, p.IsPath ∧ p.length = n ∧
    (∀ w ∈ p.support, w ∈ W) ∧
    ∀ i ≤ p.length, c (p.getVert i) = if i % 2 = 0 then c x else !c x
  obtain ⟨z,hz⟩ := hne
  have hzero : ok 0 := ⟨z,z,.nil,.nil,rfl,by simp [hz],by simp⟩
  obtain ⟨x,y,p,hp,hlen,hs,hc⟩ := Nat.findGreatest_spec
    (Nat.zero_le (Fintype.card α)) hzero
  refine ⟨x,hs x p.start_mem_support,card_le_one.mpr ?_⟩
  have unique (w : α) (hw : w ∈ W) (h : G.Adj x w) (hne : c w ≠ c x) :
      w = p.getVert 1 := by
    have hm : w ∈ p.support := by
      by_contra hn
      let q := Walk.cons h.symm p
      have hq : q.IsPath := hp.cons hn
      apply Nat.findGreatest_is_greatest (P := ok) (k := q.length)
        (by simp [q]; omega) hq.length_lt.le
      refine ⟨w,y,q,hq,rfl,by simpa [q,hw] using hs,?_⟩
      intro i hi
      by_cases he : i = 0
      · simp [he]
      rw [show q.getVert i = p.getVert (i-1) from p.getVert_cons h.symm he,
        hc _ (by simp [q] at hi; omega)]
      split <;> split <;> first | omega | (cases ex : c x <;> cases ew : c w <;> simp_all)
    let a := p.takeUntil w hm
    have ha : a.IsPath := hp.takeUntil hm
    have hl : a.length = p.support.idxOf w := p.length_takeUntil hm
    have hw' : p.getVert a.length = w := hl ▸ p.getVert_support_idxOf hm
    have hl' : a.length ≤ p.length := by
      have hh := List.idxOf_lt_length_iff.mpr hm
      rw [p.length_support] at hh
      omega
    have ho : a.length % 2 ≠ 0 := by
      intro he
      have e := hc _ hl'
      rw [hw',ite_eq_left he] at e
      contradiction
    by_cases hl1 : a.length = 1
    · rwa [hl1,eq_comm] at hw'
    let b : G.Walk w x := Walk.cons h.symm .nil
    have hb : b.IsPath := Walk.IsPath.nil.cons (by simp [h.ne.symm])
    have hd : a.support.tail.Disjoint b.support.tail := by
      have hn := (List.nodup_cons.mp (show (x :: a.support.tail).Nodup by
        simpa only [Walk.cons_tail_support] using ha.support_nodup)).1
      simpa [b,List.disjoint_singleton] using hn
    apply False.elim
    apply hfree x (a.append b) (ha.isCycle_append hb hd (Or.inl (by omega)))
    · intro t ht
      simp only [Walk.support_append,List.mem_append] at ht
      exact ht.elim (fun h => hs _ (p.support_takeUntil_subset_support hm h))
        (fun h => by have : t = x := by simpa [b] using h
                     exact this.symm ▸ hs x p.start_mem_support)
    · rw [Nat.even_iff,Walk.length_append]
      simp [b]
      omega
  intro a ha b hb
  exact (unique a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2).trans
    (unique b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2).symm

def NoEvenOn (W : Finset α) : Prop :=
  ∀ x : α, ∀ p : G.Walk x x, p.IsCycle → (∀ w ∈ p.support, w ∈ W) → ¬ Even p.length

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem NoEvenOn.mono {W U : Finset α} (h : NoEvenOn G W) (hu : U ⊆ W) :
    NoEvenOn G U := fun x p hp hs => h x p hp (fun w hw => hu (hs w hw))

theorem noEven_low_degree {W : Finset α} (hf : NoEvenOn G W) (hn : W.Nonempty) :
    ∃ x ∈ W, (W.filter (G.Adj x)).card ≤ 2 := by
  obtain ⟨c,_,hc⟩ := exists_minimalCut G W ∅ (fun _ => false)
  obtain ⟨x,hx,hsmall⟩ := crossing_leaf G W c hn hf
  refine ⟨x,hx,?_⟩
  by_contra! hd
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := cut_free_support G hc hx (by simp)
    (D := Wᶜ) disjoint_compl_right rfl (by omega)
  have side' (y : α) (hy : G.Adj x y) (ho : y ∉ side W c (c x) ∪ Wᶜ) :
      y ∈ W.filter (fun y => G.Adj x y ∧ c y ≠ c x) := by
    simp only [side,mem_union,mem_filter,mem_compl] at *
    tauto
  exact hab (card_le_one.mp hsmall a (side' a ha ha') b (side' b hb hb'))

theorem noEven_color {W : Finset α} (hf : NoEvenOn G W) :
    ∃ f : α → Fin 3, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → f x ≠ f y := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨x,hx,hd⟩ := noEven_low_degree G hf hn
    obtain ⟨f,hf'⟩ := ih (W.erase x) (erase_ssubset hx) (hf.mono G (erase_subset ..))
    have hl : ((W.filter (G.Adj x)).image f).card < (univ : Finset (Fin 3)).card := by
      simpa using (show ((W.filter (G.Adj x)).image f).card < 3 from
        lt_of_le_of_lt card_image_le (by omega))
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hl
    have avoid (y : α) (hy : y ∈ W) (ha : G.Adj x y) : f y ≠ j :=
      fun e => hj (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,ha⟩,e⟩)
    refine ⟨fun y => if y = x then j else f y,?_⟩
    intro u hu v hv ha
    by_cases eu : u = x
    · subst u
      simpa [ha.ne.symm] using (avoid v hv ha).symm
    by_cases ev : v = x
    · subst v
      simpa [eu] using avoid u hu ha.symm
    simpa [eu,ev] using hf' u (mem_erase.mpr ⟨eu,hu⟩) v (mem_erase.mpr ⟨ev,hv⟩) ha

def arcs (W : Finset α) (R : α → α → Prop) [DecidableRel R] :=
  ∑ x ∈ W, ∑ y ∈ W, if R x y then 1 else 0

omit [Fintype α] in
theorem arcs_erase {W : Finset α} {x : α} (hx : x ∈ W) (R : α → α → Prop)
    [DecidableRel R] (hs : ∀ a b, R a b ↔ R b a) (hi : ¬ R x x) :
    arcs W R = arcs (W.erase x) R + 2 * (W.filter (R x)).card := by
  unfold arcs
  rw [← sum_erase_add _ _ hx,card_filter]
  have h (a : α) : (∑ b ∈ W, if R a b then 1 else 0) =
      (∑ b ∈ W.erase x, if R a b then 1 else 0) + (if R x a then 1 else 0) := by
    rw [← sum_erase_add _ _ hx]
    simp only [hs a x]
  rw [sum_congr (s₂ := W.erase x) rfl (fun a _ => h a),sum_add_distrib]
  have he := sum_erase_add W (fun y => if R x y then 1 else 0) hx
  simp only [ite_eq_right hi,add_zero] at he
  rw [he]
  omega

theorem cross_bound {W : Finset α} (hf : NoEvenOn G W) (c : α → Bool) :
    arcs W (fun x y => G.Adj x y ∧ c y ≠ c x) ≤ 2 * (W.card - 1) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hn
    · simp [arcs]
    obtain ⟨x,hx,hd⟩ := crossing_leaf G W c hn hf
    rw [arcs_erase hx _ (by intro a b; simp [G.adj_comm,ne_comm]) (by simp)]
    have h := ih (W.erase x) (erase_ssubset hx) (hf.mono G (erase_subset ..))
    rw [card_erase_of_mem hx] at h
    have hpos := card_pos.mpr hn
    by_cases he : W.card = 1
    · obtain ⟨a,ha⟩ := card_eq_one.mp he
      subst W
      obtain rfl := mem_singleton.mp hx
      simp [arcs]
    omega

/-- The left hand side counts each induced edge twice. -/
theorem even_cycle_free_edge_bound {W : Finset α} (hf : NoEvenOn G W) :
    arcs W G.Adj ≤ 3 * (W.card - 1) := by
  obtain ⟨f,hf'⟩ := noEven_color G hf
  let c (i : Fin 3) (v : α) := decide (f v = i)
  let e (i : Fin 3) (x y : α) := if G.Adj x y ∧ c i y ≠ c i x then 1 else 0
  have h (x : α) (hx : x ∈ W) (y : α) (hy : y ∈ W) :
      2 * (if G.Adj x y then 1 else 0) = e 0 x y + e 1 x y + e 2 x y := by
    by_cases ha : G.Adj x y
    · have hd := hf' x hx y hy ha
      have aux : ∀ a b : Fin 3, a ≠ b →
          2 = (if decide (b=0) ≠ decide (a=0) then 1 else 0) +
              (if decide (b=1) ≠ decide (a=1) then 1 else 0) +
              (if decide (b=2) ≠ decide (a=2) then 1 else 0) := by decide
      simpa [e,c,ha] using aux _ _ hd
    · simp [e,ha]
  have he : 2 * arcs W G.Adj =
      (∑ x ∈ W, ∑ y ∈ W, e 0 x y) + (∑ x ∈ W, ∑ y ∈ W, e 1 x y) +
      (∑ x ∈ W, ∑ y ∈ W, e 2 x y) := by
    unfold arcs
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => h x hx y hy
  have hb (i : Fin 3) : (∑ x ∈ W, ∑ y ∈ W, e i x y) ≤ 2 * (W.card-1) :=
    cross_bound G hf (c i)
  have := hb 0
  have := hb 1
  have := hb 2
  omega

def coreTri (v : α) := (trianglesThrough G v).filter (fun s => s ⊆ core G)

theorem coreTri_arcs (v : α) :
    2 * (coreTri G v).card ≤ arcs (coreNeighbors G v) G.Adj := by
  let N := coreNeighbors G v
  let T := coreTri G v
  have sub (s : Finset α) (hs : s ∈ T) : s.erase v ⊆ N := by
    obtain ⟨ht, hc⟩ := mem_filter.mp hs
    obtain ⟨hcl, hv⟩ := (mem_trianglesThrough G).mp ht
    intro x hx
    exact mem_filter.mpr ⟨hc (mem_of_mem_erase hx),
      hcl.isClique hv (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm⟩
  have two (s : Finset α) (hs : s ∈ T) : (N.filter fun x => x ∈ s.erase v).card = 2 := by
    obtain ⟨hcl, hv⟩ := (mem_trianglesThrough G).mp (mem_filter.mp hs).1
    rw [show N.filter (fun x => x ∈ s.erase v) = s.erase v from
      Finset.ext fun x => mem_filter.trans (and_iff_right_of_imp (fun h => sub s hs h)),
      card_erase_of_mem hv, hcl.card_eq]
  have row (x : α) :
      (T.filter fun s => x ∈ s.erase v).card ≤ (N.filter (G.Adj x)).card := by
    let A := T.filter fun s => x ∈ s.erase v
    have others (s : Finset α) (hs : s ∈ A) :
        ∃ y ∈ N.filter (G.Adj x), s.erase v = {x,y} := by
      obtain ⟨ht,hx⟩ := mem_filter.mp hs
      have hc := ((mem_trianglesThrough G).mp (mem_filter.mp ht).1).1
      have h2 : (s.erase v).card = 2 := by
        rw [← two s ht]
        exact congrArg Finset.card (ext fun z => by
          rw [mem_filter]; exact (and_iff_right_of_imp (fun h => sub s ht h)).symm)
      obtain ⟨y,hy⟩ := card_eq_one.mp (show ((s.erase v).erase x).card = 1 by
        rw [card_erase_of_mem hx,h2])
      have hm : y ∈ (s.erase v).erase x := hy.symm ▸ mem_singleton_self _
      have hy' := mem_of_mem_erase hm
      refine ⟨y,mem_filter.mpr ⟨sub s ht hy',hc.isClique (mem_of_mem_erase hx)
        (mem_of_mem_erase hy') (ne_of_mem_erase hm).symm⟩,?_⟩
      exact (insert_erase hx).symm.trans (by rw [hy])
    let _ : Nonempty α := ⟨v⟩
    choose! f hf hmem using others
    apply card_le_card_of_injOn f hf
    intro s hs t ht he
    have h1 := ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp hs).1).1).2
    have h2 := ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp ht).1).1).2
    rw [← insert_erase h1, ← insert_erase h2, hmem s hs,hmem t ht,he]
  change 2 * T.card ≤ ∑ x ∈ N, ∑ y ∈ N, if G.Adj x y then 1 else 0
  calc
    _ = ∑ s ∈ T, (N.filter fun x => x ∈ s.erase v).card := by
      rw [sum_congr rfl two]; simp [mul_comm]
    _ = ∑ x ∈ N, (T.filter fun s => x ∈ s.erase v).card := by
      simp only [card_filter]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun x _ => by simpa only [card_filter] using row x

theorem noEven_triangle_cap (v : α) (h : NoEvenOn G (coreNeighbors G v)) :
    2 * (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 1) :=
  (coreTri_arcs G v).trans (even_cycle_free_edge_bound G h)

theorem overlap_two_cap {v p a₁ a₂ : α} (hv : v ∈ core G)
    (hp : p ∈ coreNeighbors G v) (ha₁ : a₁ ∈ coreNeighbors G v) (ha₂ : a₂ ∈ coreNeighbors G v)
    (hne : a₁ ≠ a₂) (hpa₁ : G.Adj p a₁) (hpa₂ : G.Adj p a₂)
    (hdp : G.degree p = 3)
    (huniq : ∀ x ∈ coreNeighbors G v, G.degree x = 3 → coreNeighbors G x = G.neighborFinset x →
      x = p)
    (hno : ¬ ∃ c : α → Bool,
      (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) ∧
      (insert v (side ((core G).erase v) c false)).card +
        (insert v (side ((core G).erase v) c true)).card = (core G).card + 1) :
    (coreTri G v).card + ((coreNeighbors G v).card - 3) ≤
      ((coreNeighbors G v).card - 1).choose 2 + 2 := by
  classical
  let N := coreNeighbors G v
  let W := N.erase p
  let R := W \ {a₁, a₂}
  have hpv : G.Adj v p := (mem_filter.mp hp).2
  have ha₁v : G.Adj v a₁ := (mem_filter.mp ha₁).2
  have ha₂v : G.Adj v a₂ := (mem_filter.mp ha₂).2
  have hWcard : W.card = N.card - 1 := card_erase_of_mem hp
  have ha₁W : a₁ ∈ W := mem_erase.mpr ⟨hpa₁.ne.symm, ha₁⟩
  have ha₂W : a₂ ∈ W := mem_erase.mpr ⟨hpa₂.ne.symm, ha₂⟩
  have hpairSub : ({a₁, a₂} : Finset α) ⊆ W := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hRcard : R.card = N.card - 3 := by
    have hs := card_sdiff_add_card_eq_card hpairSub
    rw [card_pair hne, hWcard] at hs
    change R.card + 2 = N.card - 1 at hs
    omega
  have hno_common : ∀ w ∈ R, ¬ (G.Adj a₁ w ∧ G.Adj a₂ w) := by
    intro w hw ⟨h1, h2⟩
    have hwW : w ∈ W := (mem_sdiff.mp hw).1
    have hwN : w ∈ N := mem_of_mem_erase hwW
    have hwp : w ≠ p := ne_of_mem_erase hwW
    have hw1 : w ≠ a₁ := fun e => (mem_sdiff.mp hw).2 (by simp [e])
    have hw2 : w ≠ a₂ := fun e => (mem_sdiff.mp hw).2 (by simp [e])
    have hPsub : ({p, w} : Finset α) ⊆ N := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hQsub : ({a₁, a₂} : Finset α) ⊆ N := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hPQ : Disjoint ({p, w} : Finset α) {a₁, a₂} := by
      rw [Finset.disjoint_left]
      intro x hx hq
      simp only [mem_insert, mem_singleton] at hx hq
      rcases hx with rfl | rfl <;> rcases hq with rfl | rfl
      · exact hpa₁.ne rfl
      · exact hpa₂.ne rfl
      · exact hw1 rfl
      · exact hw2 rfl
    have hcrossP : ∀ x ∈ ({p, w} : Finset α), 2 ≤ (({a₁, a₂} : Finset α).filter (G.Adj x)).card := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [show ({a₁, a₂} : Finset α).filter (G.Adj x) = {a₁, a₂} by
          ext z; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · exact And.left
          · rintro (rfl | rfl); exact ⟨Or.inl rfl, hpa₁⟩; exact ⟨Or.inr rfl, hpa₂⟩,
          card_pair hne]
      · rw [show ({a₁, a₂} : Finset α).filter (G.Adj x) = {a₁, a₂} by
          ext z; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · exact And.left
          · rintro (rfl | rfl); exact ⟨Or.inl rfl, h1.symm⟩; exact ⟨Or.inr rfl, h2.symm⟩,
          card_pair hne]
    have hcrossQ : ∀ x ∈ ({a₁, a₂} : Finset α), 2 ≤ (({p, w} : Finset α).filter (G.Adj x)).card := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [show ({p, w} : Finset α).filter (G.Adj x) = {p, w} by
          ext z; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · exact And.left
          · rintro (rfl | rfl); exact ⟨Or.inl rfl, hpa₁.symm⟩; exact ⟨Or.inr rfl, h1⟩,
          card_pair hwp.symm]
      · rw [show ({p, w} : Finset α).filter (G.Adj x) = {p, w} by
          ext z; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · exact And.left
          · rintro (rfl | rfl); exact ⟨Or.inl rfl, hpa₂.symm⟩; exact ⟨Or.inr rfl, h2⟩,
          card_pair hwp.symm]
    exact hno (double_with_pins G hv hPsub hQsub hPQ
      (by rw [card_pair hwp.symm]) (by rw [card_pair hne]) hcrossP hcrossQ
      (fun x hx hdx hcx => by rw [huniq x hx hdx hcx]; simp))
  have hNp : G.neighborFinset p = {v, a₁, a₂} := by
    have hsub : ({v, a₁, a₂} : Finset α) ⊆ G.neighborFinset p := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset p x).mpr hpv.symm
      · exact (G.mem_neighborFinset p x).mpr hpa₁
      · exact (G.mem_neighborFinset p x).mpr hpa₂
    have hc3 : ({v, a₁, a₂} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair hne]
      simp [ha₁v.ne, ha₂v.ne]
    exact (eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdp, hc3])).symm
  let T₁ := (coreTri G v).filter (fun s => p ∈ s)
  let T₀ := (coreTri G v).filter (fun s => p ∉ s)
  have hTadd : T₁.card + T₀.card = (coreTri G v).card := card_filter_add_card_filter_not ..
  have hT1 : T₁.card ≤ 2 := by
    have hinj : T₁.card ≤ ({a₁, a₂} : Finset α).card := by
      have hpair : ∀ s ∈ T₁, ∃ y ∈ ({a₁, a₂} : Finset α), s = {v, p, y} := by
        intro s hs
        obtain ⟨hct, hps⟩ := mem_filter.mp hs
        obtain ⟨ht, _⟩ := mem_filter.mp hct
        obtain ⟨hcl, hvs⟩ := (mem_trianglesThrough G).mp ht
        have h2 : ((s.erase v).erase p).card = 1 := by
          have hp' : p ∈ s.erase v := mem_erase.mpr ⟨hpv.ne.symm, hps⟩
          rw [card_erase_of_mem hp', card_erase_of_mem hvs, hcl.card_eq]
        obtain ⟨y, hy⟩ := card_eq_one.mp h2
        have hym : y ∈ (s.erase v).erase p := hy.symm ▸ mem_singleton_self _
        have hyp : y ≠ p := ne_of_mem_erase hym
        have hyv : y ≠ v := ne_of_mem_erase (mem_of_mem_erase hym)
        have hys : y ∈ s := mem_of_mem_erase (mem_of_mem_erase hym)
        have hpy : G.Adj p y := hcl.isClique hps hys hyp.symm
        have hyNp : y ∈ ({v, a₁, a₂} : Finset α) := hNp ▸ (G.mem_neighborFinset p y).mpr hpy
        simp only [mem_insert, mem_singleton] at hyNp
        have hy12 : y ∈ ({a₁, a₂} : Finset α) := by
          rcases hyNp with rfl | rfl | rfl
          · exact (hyv rfl).elim
          · simp
          · simp
        refine ⟨y, hy12, ?_⟩
        have hp' : p ∈ s.erase v := mem_erase.mpr ⟨hpv.ne.symm, hps⟩
        have hse : s.erase v = {p, y} := (insert_erase hp').symm.trans (by rw [hy])
        exact (insert_erase hvs).symm.trans (by rw [hse])
      let _ : Nonempty α := ⟨v⟩
      choose! f hf heq using hpair
      apply card_le_card_of_injOn f hf
      intro s hs t ht he
      rw [heq s hs, heq t ht, he]
    exact hinj.trans (by rw [card_pair hne])
  let miss (w : α) : Finset α := if G.Adj a₁ w then {a₂, w} else {a₁, w}
  have hT0 : T₀.card + R.card ≤ W.card.choose 2 := by
    let E₀ := T₀.image (fun s => s.erase v)
    let M₀ := R.image miss
    have hEsub : E₀ ⊆ W.powersetCard 2 := by
      intro e he
      obtain ⟨s, hs, rfl⟩ := mem_image.mp he
      obtain ⟨hct, hpn⟩ := mem_filter.mp hs
      obtain ⟨ht, hsc⟩ := mem_filter.mp hct
      obtain ⟨hcl, hvs⟩ := (mem_trianglesThrough G).mp ht
      refine mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [card_erase_of_mem hvs, hcl.card_eq]⟩
      have hxs := mem_of_mem_erase hx
      refine mem_erase.mpr ⟨fun hxp => hpn (hxp ▸ hxs), mem_filter.mpr ⟨hsc hxs,
        hcl.isClique hvs hxs (ne_of_mem_erase hx).symm⟩⟩
    have hMsub : M₀ ⊆ W.powersetCard 2 := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      have hwW : w ∈ W := (mem_sdiff.mp hw).1
      have hw1 : a₁ ≠ w := fun h => (mem_sdiff.mp hw).2 (by simp [h])
      have hw2 : a₂ ≠ w := fun h => (mem_sdiff.mp hw).2 (by simp [h])
      dsimp only [miss]
      split_ifs
      · refine mem_powersetCard.mpr ⟨fun x hx => ?_, card_pair hw2⟩
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · refine mem_powersetCard.mpr ⟨fun x hx => ?_, card_pair hw1⟩
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hdis : Disjoint E₀ M₀ := by
      rw [Finset.disjoint_left]
      intro e he hm
      obtain ⟨s, hs, rfl⟩ := mem_image.mp he
      obtain ⟨w, hw, hwe⟩ := mem_image.mp hm
      have hcl := ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp hs).1).1).1
      have hw1 : a₁ ≠ w := fun h => (mem_sdiff.mp hw).2 (by simp [h])
      have hw2 : a₂ ≠ w := fun h => (mem_sdiff.mp hw).2 (by simp [h])
      dsimp only [miss] at hwe
      split_ifs at hwe with ha
      · have h2m : a₂ ∈ s.erase v := hwe ▸ by simp
        have hwm : w ∈ s.erase v := hwe ▸ by simp
        exact (hno_common w hw) ⟨ha, hcl.isClique (mem_of_mem_erase h2m) (mem_of_mem_erase hwm) hw2⟩
      · have h1m : a₁ ∈ s.erase v := hwe ▸ by simp
        have hwm : w ∈ s.erase v := hwe ▸ by simp
        exact ha (hcl.isClique (mem_of_mem_erase h1m) (mem_of_mem_erase hwm) hw1)
    have hEcard : E₀.card = T₀.card := by
      apply card_image_of_injOn
      intro s hs t ht he
      dsimp only at he
      have hvs := ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp hs).1).1).2
      have hvt := ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp ht).1).1).2
      rw [← insert_erase hvs, ← insert_erase hvt, he]
    have hMcard : M₀.card = R.card := by
      apply card_image_of_injOn
      intro w₁ hw₁ w₂ hw₂ he
      have h1 : w₁ ∈ miss w₁ \ {a₁, a₂} := by
        dsimp only [miss]; split_ifs <;> simp [mem_sdiff, (mem_sdiff.mp hw₁).2]
      have h2 : w₁ ∈ miss w₂ \ {a₁, a₂} := he ▸ h1
      dsimp only [miss] at h2
      split_ifs at h2 <;> simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at h2 <;> tauto
    have hun := card_le_card (union_subset hEsub hMsub)
    rw [card_union_of_disjoint hdis, hEcard, hMcard, card_powersetCard] at hun
    exact hun
  rw [hWcard, hRcard] at hT0
  change T₀.card + ((coreNeighbors G v).card - 3) ≤ ((coreNeighbors G v).card - 1).choose 2 at hT0
  omega

end WrittenOnTheWallII.GraphConjecture384b
