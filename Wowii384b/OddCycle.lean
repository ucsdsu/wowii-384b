module

public import Wowii384b.EvenCycle

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

def PairBlockerFree (v u₁ u₂ x : α) : Prop :=
  let a := (coreNeighbors G x).card
  let b := (G.neighborFinset x \ core G).card
  let d := (({u₁,u₂} : Finset α).filter (G.Adj x)).card
  (¬ G.Adj x v → ¬ ((a = 3 ∧ b = 0 ∧ 1 ≤ d) ∨
    ((a = 4 ∧ b = 0 ∨ a = 2 ∧ b = 1) ∧ d = 2))) ∧
  (G.Adj x v → ¬ (a = 3 ∧ b = 0 ∧ d = 2))

theorem odd_cycle_doubling_cut {v u₁ u₂ : α} {P Q : Finset α}
    (hv : v ∈ core G) (hu₁ : u₁ ∈ coreNeighbors G v) (hu₂ : u₂ ∈ coreNeighbors G v)
    (hu : u₁ ≠ u₂) (hPQ : Disjoint P Q)
    (hP : P ⊆ coreNeighbors G v \ {u₁,u₂}) (hQ : Q ⊆ coreNeighbors G v \ {u₁,u₂})
    (hcrossP : ∀ x ∈ P ∪ {u₁,u₂}, ∃ y ∈ Q, G.Adj x y)
    (hcrossQ : ∀ x ∈ Q ∪ {u₁,u₂}, ∃ y ∈ P, G.Adj x y)
    (hsafe : ∀ x ∈ core G \ ({u₁,u₂} ∪ {v}), x ∉ P ∪ Q →
      PairBlockerFree G v u₁ u₂ x) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 1 := by
  let D : Finset α := {u₁,u₂}
  let W := core G \ (D ∪ {v})
  have hn₁ := (mem_filter.mp hu₁).2
  have hn₂ := (mem_filter.mp hu₂).2
  have hD : D ⊆ core G := by
    simp [D, insert_subset_iff, (mem_filter.mp hu₁).1, (mem_filter.mp hu₂).1]
  have hDv : Disjoint D {v} := by
    apply Finset.disjoint_left.mpr
    intro x hx hxv
    obtain rfl := mem_singleton.mp hxv
    simp [D, hn₁.ne, hn₂.ne] at hx
  have hsub (R : Finset α) (hR : R ⊆ coreNeighbors G v \ D) : R ⊆ W := by
    intro w hw
    obtain ⟨hw, hd⟩ := mem_sdiff.mp (hR hw)
    obtain ⟨hw, ha⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨hw, by simp [hd, ha.ne.symm]⟩
  have hWD : Disjoint W D :=
    Finset.disjoint_left.mpr fun _ hw hd => (mem_sdiff.mp hw).2 (mem_union_left _ hd)
  have pin (R U : Finset α) (hR : R ⊆ coreNeighbors G v \ D)
      (hU : U ⊆ coreNeighbors G v \ D)
      (hc : ∀ x ∈ U ∪ D, ∃ y ∈ R, G.Adj x y) :
      ∀ x ∈ U ∪ D, OutsideSupport G x ((W \ R) ∪ D) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hc x hx
    have hxv : G.Adj x v := by
      rcases mem_union.mp hx with hx | hx
      · exact (mem_filter.mp (mem_sdiff.mp (hU hx)).1).2.symm
      · rcases (show x = u₁ ∨ x = u₂ by simpa [D] using hx) with rfl | rfl
        · exact hn₁.symm
        · exact hn₂.symm
    have hyv := (mem_filter.mp (mem_sdiff.mp (hR hy)).1).2
    refine ⟨v,y,hxv,hxy,hyv.ne,?_,?_⟩
    · have hvD : v ∉ D := fun hd => Finset.disjoint_left.mp hDv hd (by simp)
      simp [W,hvD]
    · simp [hy,(mem_sdiff.mp (hR hy)).2]
  have hfree : ∀ x ∈ W, x ∉ P ∪ Q →
      3 ≤ (W.filter (G.Adj x)).card + 2 * (G.neighborFinset x \ (W ∪ D)).card := by
    intro x hx hp
    have hd := cut_neighbor_count G x W D hWD
    have hcore := cut_neighbor_count G x (core G) ∅ (by simp)
    simp only [filter_empty, card_empty, Nat.add_zero, union_empty] at hcore
    change (coreNeighbors G x).card + _ = G.degree x at hcore
    have hdeg := (mem_core G).mp (mem_sdiff.mp hx).1
    have hlim : (D.filter (G.Adj x)).card ≤ 2 := (card_filter_le _ _).trans_eq (card_pair hu)
    have hV : W ∪ D = (core G).erase v := by
      ext z
      have hne (hz : z ∈ D) : z ≠ v := fun e =>
        Finset.disjoint_left.mp hDv hz (mem_singleton.mpr e)
      simp only [W, mem_union, mem_sdiff, mem_singleton, mem_erase]
      by_cases hz : z ∈ D
      · simp [hz, hne hz, hD hz]
      · simp [hz, and_comm]
    have hfixed : G.neighborFinset x \ (W ∪ D) =
        (G.neighborFinset x \ core G) ∪ ({v} : Finset α).filter (G.Adj x) := by
      rw [hV]
      ext z
      simp only [mem_union, mem_sdiff, mem_filter, mem_erase, mem_singleton, G.mem_neighborFinset]
      tauto
    have hdis : Disjoint (G.neighborFinset x \ core G) (({v} : Finset α).filter (G.Adj x)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain rfl := mem_singleton.mp (mem_filter.mp hz').1
      exact (mem_sdiff.mp hz).2 hv
    rw [hfixed, card_union_of_disjoint hdis] at hd ⊢
    obtain ⟨h₀,h₁⟩ := (show _ ∧ _ from hsafe x hx hp)
    change (D.filter (G.Adj x)).card ≤ 2 at hlim
    by_cases ha : G.Adj x v
    · have he : ({v} : Finset α).filter (G.Adj x) = {v} := by simp [ha]
      rw [he, card_singleton] at hd ⊢
      have hh := h₁ ha
      change ¬ (_ ∧ _ ∧ (D.filter (G.Adj x)).card = 2) at hh
      omega
    · have he : ({v} : Finset α).filter (G.Adj x) = ∅ := by simp [ha]
      rw [he, card_empty] at hd ⊢
      have hh := h₀ ha
      change ¬ ((_ ∧ _ ∧ 1 ≤ (D.filter (G.Adj x)).card) ∨
        (_ ∧ (D.filter (G.Adj x)).card = 2)) at hh
      omega
  obtain ⟨c,_,_,hf,hs⟩ := pinned_doubling_cut G hD (singleton_subset_iff.mpr hv) hDv hPQ
    (fun b => by cases b; exact pin Q P hQ hP hcrossP; exact pin P Q hP hQ hcrossQ)
    hfree (hsub P hP) (hsub Q hQ)
  refine ⟨_,_,hf false,hf true,?_⟩
  rw [show D.card = 2 from card_pair hu, card_singleton] at hs
  omega


omit [Fintype α] [DecidableRel G.Adj] in
private theorem odd_cycle_path_colors {u : α} (p : G.Walk u u) (hc : p.IsCycle)
    (ho : Odd p.length) :
    ∃ c : α → Bool,
      (∀ x ∈ p.support, x ≠ u → ∃ y ∈ p.support, y ≠ u ∧ G.Adj x y ∧ c x ≠ c y) ∧
      (∀ b : Bool, ∃ y ∈ p.support, y ≠ u ∧ G.Adj u y ∧ c y = b) := by
  have hthree := hc.three_le_length
  obtain ⟨k,hk⟩ := ho
  let c (w : α) : Bool := decide (p.support.idxOf w % 2 = 0)
  have get_color (i : ℕ) (hi : 0 < i) (hi' : i < p.length) :
      c (p.getVert i) = decide (i % 2 = 0) := by
    let j := p.support.idxOf (p.getVert i)
    have he : p.getVert j = p.getVert i := p.getVert_support_idxOf (p.getVert_mem_support i)
    have hne : p.getVert i ≠ u := fun h => by
      have := (hc.getVert_endpoint_iff (show i ≤ p.length by omega)).mp h
      omega
    have hj : j < p.length := by
      by_contra! h
      exact hne (he ▸ p.getVert_of_length_le h)
    have hji := hc.getVert_injOn' (show j ≤ p.length - 1 by omega)
      (show i ≤ p.length - 1 by omega) he
    change decide (j % 2 = 0) = _
    rw [hji]
  have not_end (i : ℕ) (hi : 0 < i) (hi' : i < p.length) : p.getVert i ≠ u := by
    intro h
    have := (hc.getVert_endpoint_iff (show i ≤ p.length by omega)).mp h
    omega
  refine ⟨c, ?_, ?_⟩
  · intro x hx hxu
    let i := p.support.idxOf x
    have he : p.getVert i = x := p.getVert_support_idxOf hx
    have hi : 0 < i := by
      by_contra! h
      exact hxu (he ▸ (show p.getVert i = u by simp [show i = 0 by omega]))
    have hi' : i < p.length := by
      by_contra! h
      exact hxu (he ▸ p.getVert_of_length_le h)
    rw [← he]
    by_cases h : i = 1
    · refine ⟨p.getVert 2, p.getVert_mem_support _, not_end _ (by omega) (by omega), ?_, ?_⟩
      · simpa [h] using p.adj_getVert_succ hi'
      · rw [get_color i hi hi', get_color 2 (by omega) (by omega), h]
        decide
    · have hj : i - 1 < p.length := by omega
      refine ⟨p.getVert (i - 1), p.getVert_mem_support _, not_end _ (by omega) hj, ?_, ?_⟩
      · simpa [show i - 1 + 1 = i by omega] using (p.adj_getVert_succ hj).symm
      · rw [get_color i hi hi', get_color (i - 1) (by omega) hj]
        by_cases hpi : i % 2 = 0
        · simp [hpi, show (i - 1) % 2 ≠ 0 by omega]
        · simp [hpi, show (i - 1) % 2 = 0 by omega]
  · intro b
    cases b
    · refine ⟨p.getVert 1, p.getVert_mem_support _, not_end _ (by omega) (by omega), ?_, ?_⟩
      · simpa using p.adj_getVert_succ (i := 0) (by omega)
      · exact get_color 1 (by omega) (by omega)
    · refine ⟨p.getVert (p.length - 1), p.getVert_mem_support _, not_end _ (by omega) (by omega), ?_, ?_⟩
      · simpa [show p.length - 1 + 1 = p.length by omega] using
          (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
      · rw [get_color (p.length - 1) (by omega) (by omega),
          show (p.length - 1) % 2 = 0 by omega]
        rfl


omit [Fintype α] [DecidableRel G.Adj] in
private theorem compatible_odd_cycle_colors {u₁ u₂ : α}
    (p : G.Walk u₁ u₁) (q : G.Walk u₂ u₂)
    (hp : p.IsCycle) (hq : q.IsCycle) (hop : Odd p.length) (hoq : Odd q.length)
    (h₁ : u₁ ∉ q.support) (h₂ : u₂ ∉ p.support)
    (hi : ∀ x ∈ p.support, ∀ y ∈ p.support, x ∈ q.support → y ∈ q.support → x = y) :
    ∃ c : α → Bool,
      (∀ x ∈ (p.support.toFinset ∪ q.support.toFinset) \ {u₁,u₂},
        ∃ y ∈ (p.support.toFinset ∪ q.support.toFinset) \ {u₁,u₂}, G.Adj x y ∧ c x ≠ c y) ∧
      (∀ x ∈ ({u₁,u₂} : Finset α), ∀ b : Bool,
        ∃ y ∈ (p.support.toFinset ∪ q.support.toFinset) \ {u₁,u₂}, G.Adj x y ∧ c y = b) := by
  obtain ⟨c₁,hc₁,hu₁⟩ := odd_cycle_path_colors G p hp hop
  obtain ⟨c₂,hc₂,hu₂⟩ := odd_cycle_path_colors G q hq hoq
  classical
  let flip := if e : ∃ w, w ∈ p.support ∧ w ∈ q.support then
    decide (c₁ (Classical.choose e) ≠ c₂ (Classical.choose e)) else false
  let c (x : α) := if x ∈ p.support then c₁ x else Bool.xor (c₂ x) flip
  have hcp (x : α) (hx : x ∈ p.support) : c x = c₁ x := ite_eq_left hx
  have hcq (x : α) (hx : x ∈ q.support) : c x = Bool.xor (c₂ x) flip := by
    by_cases he : x ∈ p.support
    · have hw : ∃ w, w ∈ p.support ∧ w ∈ q.support := ⟨x,he,hx⟩
      have hs := Classical.choose_spec hw
      have eq := hi _ he _ hs.1 hx hs.2
      have hf : flip = decide (c₁ x ≠ c₂ x) := by unfold flip; rw [dite_eq_left hw, ← eq]
      rw [hcp x he,hf]
      cases c₁ x <;> cases c₂ x <;> rfl
    · exact ite_eq_right he
  have memp (x : α) (hx : x ∈ p.support) (hne : x ≠ u₁) :
      x ∈ (p.support.toFinset ∪ q.support.toFinset) \ {u₁,u₂} := by
    have hne' : x ≠ u₂ := fun e => h₂ (e ▸ hx)
    simp [hx,hne,hne']
  have memq (x : α) (hx : x ∈ q.support) (hne : x ≠ u₂) :
      x ∈ (p.support.toFinset ∪ q.support.toFinset) \ {u₁,u₂} := by
    have hne' : x ≠ u₁ := fun e => h₁ (e ▸ hx)
    simp [hx,hne,hne']
  refine ⟨c,?_ ,?_⟩
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hne₁ : x ≠ u₁ := fun e => hn (by simp [e])
    have hne₂ : x ≠ u₂ := fun e => hn (by simp [e])
    rcases mem_union.mp hx with hx | hx
    · have h := List.mem_toFinset.mp hx
      obtain ⟨y,hy,hyu,hxy,hcolor⟩ := hc₁ x h hne₁
      exact ⟨y,memp y hy hyu,hxy,by rwa [hcp x h,hcp y hy]⟩
    · have h := List.mem_toFinset.mp hx
      obtain ⟨y,hy,hyu,hxy,hcolor⟩ := hc₂ x h hne₂
      refine ⟨y,memq y hy hyu,hxy,?_⟩
      rw [hcq x h,hcq y hy]
      cases flip <;> cases he : c₂ x <;> cases hf : c₂ y <;> simp_all
  · intro x hx b
    rcases (show x = u₁ ∨ x = u₂ by simpa using hx) with rfl | rfl
    · obtain ⟨y,hy,hyu,hxy,hcolor⟩ := hu₁ b
      exact ⟨y,memp y hy hyu,hxy,by rwa [hcp y hy]⟩
    · obtain ⟨y,hy,hyu,hxy,hcolor⟩ := hu₂ (Bool.xor b flip)
      refine ⟨y,memq y hy hyu,hxy,?_⟩
      rw [hcq y hy,hcolor]
      cases b <;> cases flip <;> rfl


theorem odd_cycle_pair_doubling {v u₁ u₂ : α} (hv : v ∈ core G) (hu : u₁ ≠ u₂)
    (p : G.Walk u₁ u₁) (q : G.Walk u₂ u₂)
    (hp : p.IsCycle) (hq : q.IsCycle) (hop : Odd p.length) (hoq : Odd q.length)
    (h₁ : u₁ ∉ q.support) (h₂ : u₂ ∉ p.support)
    (hi : ∀ x ∈ p.support, ∀ y ∈ p.support, x ∈ q.support → y ∈ q.support → x = y)
    (hnp : ∀ x ∈ p.support, x ∈ coreNeighbors G v)
    (hnq : ∀ x ∈ q.support, x ∈ coreNeighbors G v)
    (hsafe : ∀ x ∈ core G \ ({u₁,u₂} ∪ {v}),
      x ∉ p.support → x ∉ q.support → PairBlockerFree G v u₁ u₂ x) :
    ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 1 := by
  obtain ⟨c,hcross,hd⟩ := compatible_odd_cycle_colors G p q hp hq hop hoq h₁ h₂ hi
  let W := (p.support.toFinset ∪ q.support.toFinset) \ {u₁,u₂}
  have hsub : W ⊆ coreNeighbors G v \ {u₁,u₂} := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp hx).elim
      (fun hx => hnp x (List.mem_toFinset.mp hx))
      (fun hx => hnq x (List.mem_toFinset.mp hx)),hn⟩
  have hpin (b : Bool) : ∀ x ∈ side W c b ∪ {u₁,u₂},
      ∃ y ∈ side W c (!b), G.Adj x y := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hw,he⟩ := mem_filter.mp hx
      obtain ⟨y,hy,hxy,hne⟩ := hcross x hw
      refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,hxy⟩
      cases b <;> cases hyc : c y <;> simp_all
    · obtain ⟨y,hy,hxy,he⟩ := hd x hx (!b)
      exact ⟨y,mem_filter.mpr ⟨hy,he⟩,hxy⟩
  refine odd_cycle_doubling_cut G hv (hnp _ p.start_mem_support) (hnq _ q.start_mem_support)
    hu ?_ ((filter_subset _ _).trans hsub) ((filter_subset _ _).trans hsub)
    (hpin false) (hpin true) ?_
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact Bool.noConfusion ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
  · intro x hx hx'
    have hno : x ∉ W := by
      intro hw
      apply hx'
      cases e : c x
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,e⟩)
    have hne : x ∉ ({u₁,u₂} : Finset α) := fun he =>
      (mem_sdiff.mp hx).2 (mem_union_left _ he)
    exact hsafe x hx
      (fun h => hno (mem_sdiff.mpr ⟨mem_union_left _ (List.mem_toFinset.mpr h),hne⟩))
      (fun h => hno (mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr h),hne⟩))


theorem low_triangle_count_reduction
    (hlow : ∀ v : α, G.degree v < 3 → G.numTrianglesAtVertex v = 0) :
    (counts G).card ≤ (core G).card ∨
      ((counts G).card = (core G).card + 1 ∧
        Set.InjOn (numTrianglesAtVertex G) ↑(core G) ∧
        (∀ v ∈ core G, 0 < G.numTrianglesAtVertex v)) := by
  let f := numTrianglesAtVertex G
  let I := (core G).image f
  have hsub : counts G ⊆ insert 0 I := by
    intro t ht
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    by_cases hv : v ∈ core G
    · exact mem_insert_of_mem (mem_image_of_mem f hv)
    · have hd : G.degree v < 3 := Nat.lt_of_not_ge (fun h => hv ((mem_core G).mpr h))
      rw [hlow v hd]
      exact mem_insert_self _ _
  have hb := card_le_card hsub
  have hi := card_insert_le 0 I
  have hI : I.card ≤ (core G).card := card_image_le
  by_cases hl : (counts G).card ≤ (core G).card
  · exact Or.inl hl
  · have hIe : I.card = (core G).card := by omega
    refine Or.inr ⟨by omega, injOn_of_card_image_eq hIe, ?_⟩
    have hzero : 0 ∉ I := by
      intro hz
      rw [insert_eq_of_mem hz] at hb
      omega
    intro v hv
    exact Nat.pos_of_ne_zero fun h => hzero (h ▸ mem_image_of_mem f hv)

theorem triangles_subset_core_of_low_zero
    (hlow : ∀ x : α, G.degree x < 3 → G.numTrianglesAtVertex x = 0)
    {v : α} {s : Finset α} (hs : s ∈ trianglesThrough G v) : s ⊆ core G := by
  intro x hx
  rw [mem_core]
  by_contra! hd
  have htx : s ∈ trianglesThrough G x :=
    (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp hs).1,hx⟩
  have ht : 0 < G.numTrianglesAtVertex x := card_pos.mpr ⟨s,htx⟩
  rw [hlow x hd] at ht
  exact (Nat.lt_irrefl _) ht

theorem case_two_obstruction
    (h : G.Connected) (hn : 2 < Fintype.card α)
    (hlow : ∀ x : α, G.degree x < 3 → G.numTrianglesAtVertex x = 0)
    (hdeg3 : ∀ x : α, (coreNeighbors G x).card = 3 →
      ∃ y, G.Adj x y ∧ G.degree y < 3)
    (hfail : ¬ (G.kDominationNumber 2 : ℤ) ≤
      ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋) :
    (counts G).card = (core G).card + 1 ∧
    Even (core G).card ∧
    Set.InjOn (numTrianglesAtVertex G) ↑(core G) ∧
    (∀ x ∈ core G, 0 < G.numTrianglesAtVertex x) ∧
    (∀ x ∈ core G, (coreNeighbors G x).card = 4 →
      G.numTrianglesAtVertex x ≤ 4) ∧
    (∀ v ∈ core G, ∀ x : α, ∀ p : G.Walk x x, p.IsCycle →
      (∀ w ∈ p.support, w ∈ coreNeighbors G v) → ¬ Even p.length) := by
  have hstrong {A B : Finset α} (hA : Feasible G A) (hB : Feasible G B)
      (hs : (counts G).card ≤ A.card + B.card) : False := by
    by_cases ha : (counts G).card ≤ 2 * A.card
    · exact hfail (bound_of_feasible G hA ha)
    · exact hfail (bound_of_feasible G hB (by omega))
  have he : ¬ Even (counts G).card := fun hh => hfail (conjecture384b_of_even G h hn hh)
  rcases low_triangle_count_reduction G hlow with hm | ⟨hm,hi,hpos⟩
  · obtain ⟨S,hS,hSm⟩ := core_cut G
    exact (hfail (bound_of_feasible G hS (hm.trans hSm))).elim
  · have hpar : Even (core G).card := by
      rw [Nat.even_iff] at he ⊢
      omega
    refine ⟨hm,hpar,hi,hpos,?_,?_⟩
    · intro v hv hdegree
      by_contra! ht
      have htri : 5 ≤ ((trianglesThrough G v).filter (fun s => s ⊆ core G)).card := by
        rw [filter_true_of_mem (fun _ hs => triangles_subset_core_of_low_zero G hlow hs)]
        exact ht
      obtain ⟨c,hc,hs⟩ := degree_four_doubling G hv hdegree htri
      exact hstrong (hc false) (hc true) (by omega)
    · intro v hv x p hp hNp heven
      have hblock (w : α) (_ : w ∈ coreNeighbors G v) (hd : G.degree w = 3)
          (hN : coreNeighbors G w = G.neighborFinset w) : w ∈ p.support := by
        have he : (coreNeighbors G w).card = 3 := by rw [hN,card_neighborFinset_eq_degree,hd]
        obtain ⟨y,hy,hdy⟩ := hdeg3 w he
        have hym : y ∈ coreNeighbors G w := hN ▸ (G.mem_neighborFinset w y).mpr hy
        exact (Nat.not_le_of_lt hdy ((mem_core G).mp (mem_filter.mp hym).1)).elim
      obtain ⟨c,hc,hs⟩ := even_cycle_neighborhood G hv p hp heven hNp hblock
      exact hstrong (hc false) (hc true) (by omega)


theorem single_pair_blocker_requires_triangles {S T : Finset α} {w : α}
    (hS : 3 ≤ S.card) (hT : 3 ≤ T.card) (hinter : (S ∩ T).card ≤ 1)
    (hdegree : G.degree w ≤ 4)
    (hblock : ∀ a ∈ S \ T, ∀ b ∈ T \ S, G.Adj w a ∧ G.Adj w b) :
    S.card = 3 ∧ T.card = 3 ∧ (S ∩ T).card = 1 ∧
      G.neighborFinset w = (S \ T) ∪ (T \ S) := by
  have hs := card_sdiff_add_card_inter S T
  have ht := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at ht
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (S \ T).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (T \ S).card by omega)
  have hsub : (S \ T) ∪ (T \ S) ⊆ G.neighborFinset w := by
    intro x hx
    apply (G.mem_neighborFinset w x).mpr
    exact (mem_union.mp hx).elim (fun h => (hblock x h b hb).1)
      (fun h => (hblock a ha x h).2)
  have hd : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hsum := card_union_of_disjoint hd
  have hcard := card_le_card hsub
  rw [card_neighborFinset_eq_degree,hsum] at hcard
  refine ⟨by omega,by omega,by omega,?_⟩
  symm
  apply eq_of_subset_of_card_le hsub
  rw [card_neighborFinset_eq_degree,hsum]
  omega


theorem case_two_outside_pair_blocker_budget
    (h : G.Connected) (hn : 2 < Fintype.card α)
    (hlow : ∀ x : α, G.degree x < 3 → G.numTrianglesAtVertex x = 0)
    (hdeg3 : ∀ x : α, (coreNeighbors G x).card = 3 →
      ∃ y, G.Adj x y ∧ G.degree y < 3)
    (hfail : ¬ (G.kDominationNumber 2 : ℤ) ≤
      ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋)
    (v : α) (hv : v ∈ core G) :
    let B := ((core G).erase v).filter (fun w => ¬ G.Adj v w ∧
      (((coreNeighbors G w).card = 4 ∧ (G.neighborFinset w \ core G).card = 0) ∨
        ((coreNeighbors G w).card = 2 ∧ (G.neighborFinset w \ core G).card = 1)))
    B.card ≤ 4 ∧ B.card + (coreNeighbors G v).card + 1 ≤ (core G).card := by
  classical
  obtain ⟨_,_,hinj,hpos,hcap,_⟩ := case_two_obstruction G h hn hlow hdeg3 hfail
  intro B
  have hB : B ⊆ (core G).erase v := filter_subset _ _
  have hc : B.image (numTrianglesAtVertex G) ⊆ Icc 1 4 := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    have hwC := mem_of_mem_erase (hB hw)
    refine mem_Icc.mpr ⟨hpos w hwC,?_⟩
    rcases (mem_filter.mp hw).2.2 with ⟨ha,_⟩ | ⟨ha,_⟩
    · exact hcap w hwC ha
    · have hchoose : G.numTrianglesAtVertex w ≤ (coreNeighbors G w).card.choose 2 := by
        apply triangles_le_choose G
        intro s hs u hu
        obtain ⟨hk,hws⟩ := (mem_trianglesThrough G).mp hs
        exact mem_filter.mpr ⟨triangles_subset_core_of_low_zero G hlow hs (mem_of_mem_erase hu),
          hk.isClique hws (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm⟩
      rw [ha] at hchoose
      exact hchoose.trans (by decide)
  have hlim := card_le_card hc
  rw [card_image_of_injOn (fun _ hx _ hy he =>
    hinj (mem_of_mem_erase (hB hx)) (mem_of_mem_erase (hB hy)) he), Nat.card_Icc] at hlim
  have hdis : Disjoint B (coreNeighbors G v) := Finset.disjoint_left.mpr fun _ hb hn =>
    (mem_filter.mp hb).2.1 (mem_filter.mp hn).2
  have hu : B ∪ coreNeighbors G v ⊆ (core G).erase v := by
    apply union_subset hB
    intro w hw
    exact mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
  have hb := card_le_card hu
  rw [card_union_of_disjoint hdis,card_erase_of_mem hv] at hb
  have hpos := card_pos.mpr ⟨v,hv⟩
  exact ⟨by omega,by omega⟩


theorem deletion_double (v : α) (hv : v ∈ core G)
    (hsafe : ∀ x ∈ coreNeighbors G v, G.degree x = 3 →
      coreNeighbors G x ≠ G.neighborFinset x)
    (hlarge : ∀ S, Feasible G S → S.card + 1 < (coreNeighbors G v).card) :
    ∃ c : α → Bool,
      (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) ∧
      (insert v (side ((core G).erase v) c false)).card +
        (insert v (side ((core G).erase v) c true)).card = (core G).card + 1 := by
  let W := (core G).erase v
  obtain ⟨c,_,hc⟩ := exists_minimalCut G W ∅ (fun _ => false)
  have supported (b : Bool) (x : α) (hx : x ∈ side W c b) :
      OutsideSupport G x (insert v (side W c b)) := by
    obtain ⟨hw,he⟩ := mem_filter.mp hx
    have hd := (mem_core G).mp (mem_of_mem_erase hw)
    have hD : Disjoint W {v} := by simp [W]
    have count := cut_neighbor_count G x W {v} hD
    have hu : W ∪ {v} = core G := by rw [union_singleton,insert_erase hv]
    have hdeg : 3 ≤ (W.filter (G.Adj x)).card +
        2 * (G.neighborFinset x \ (W ∪ {v})).card := by
      rw [hu] at count ⊢
      by_cases ha : G.Adj x v
      · have hsingle : ({v} : Finset α).filter (G.Adj x) = (if G.Adj x v then {v} else ∅) := by simp [ha]
        simp only [hsingle,ha,↓reduceIte,card_singleton] at count
        by_cases e : G.degree x = 3
        · have hn : 0 < (G.neighborFinset x \ core G).card := by
            by_contra! h
            have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega :
              (G.neighborFinset x \ core G).card = 0))
            apply hsafe x (mem_filter.mpr ⟨mem_of_mem_erase hw,ha.symm⟩) e
            ext y
            simp only [coreNeighbors,mem_filter,G.mem_neighborFinset]
            exact ⟨And.right,fun hh => ⟨hsub ((G.mem_neighborFinset x y).mpr hh),hh⟩⟩
          omega
        omega
      · have hsingle : ({v} : Finset α).filter (G.Adj x) = (if G.Adj x v then {v} else ∅) := by simp [ha]
        simp only [hsingle,ha,↓reduceIte,card_empty] at count
        omega
    simpa only [OutsideSupport,union_singleton] using
      cut_free_support G hc hw (notMem_empty _) hD he hdeg
  have hf (b : Bool) : Feasible G (side W c b) := by
    intro x hx
    obtain ⟨a,z,ha,hz,haz,h1,h2⟩ := supported b x hx
    exact ⟨a,z,ha,hz,haz,fun h => h1 (mem_insert_of_mem h),fun h => h2 (mem_insert_of_mem h)⟩
  have hsum : (side W c false).card + (side W c true).card = (core G).card-1 := by
    have ht : side W c true = W.filter (fun x => ¬ c x = false) := by ext x; simp [side]
    rw [ht,side,card_filter_add_card_filter_not,card_erase_of_mem hv]
  refine ⟨c,?_,?_⟩
  · intro b
    have h := hlarge _ (hf b)
    have hout : 1 < (coreNeighbors G v \ side W c b).card := by
      have ha := card_sdiff_add_card_inter (coreNeighbors G v) (side W c b)
      have hi := card_le_card (inter_subset_right (s₁ := coreNeighbors G v) (s₂ := side W c b))
      omega
    obtain ⟨a,ha,z,hz,haz⟩ := one_lt_card.mp hout
    have witness (w : α) (hw : w ∈ coreNeighbors G v \ side W c b) :
        G.Adj v w ∧ w ∉ insert v (side W c b) := by
      obtain ⟨hn,ho⟩ := mem_sdiff.mp hw
      have had := (mem_filter.mp hn).2
      exact ⟨had,by simp [had.ne.symm,ho]⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨a,z,(witness _ ha).1,(witness _ hz).1,haz,(witness _ ha).2,(witness _ hz).2⟩
    exact supported b x hx
  have hpos := card_pos.mpr (show (core G).Nonempty from ⟨v,hv⟩)
  have ho (b) : v ∉ side W c b := by simp [side,W]
  rw [card_insert_of_notMem (ho false), card_insert_of_notMem (ho true)]
  omega

/-- A vertex whose deletion leaves enough support cannot have more than
half the core plus one neighbors in a Case II obstruction. -/
theorem deletion_degree_bound (v : α) (hv : v ∈ core G)
    (hsafe : ∀ x ∈ coreNeighbors G v, G.degree x = 3 →
      coreNeighbors G x ≠ G.neighborFinset x)
    (hbad : ∀ S, Feasible G S → 2*S.card ≤ (core G).card) :
    2*(coreNeighbors G v).card ≤ (core G).card + 2 := by
  by_contra! hh
  obtain ⟨_,hf,hs⟩ := deletion_double G v hv hsafe
    (fun S hS => by have := hbad S hS; omega)
  have := hbad _ (hf true)
  have := hbad _ (hf false)
  omega

/-- No parity or size restriction. The deletion argument avoids a cactus decomposition. -/
theorem case_two_has_pivot
    (hm : (counts G).card = (core G).card + 1)
    (hne : (core G).Nonempty)
    (hlow : ∀ x : α, G.degree x < 3 → G.numTrianglesAtVertex x = 0)
    (hf : ∀ S, Feasible G S → 2*S.card < (counts G).card) :
    ∃ x ∈ core G, G.degree x = 3 ∧ coreNeighbors G x = G.neighborFinset x := by
  classical
  by_contra! hn
  obtain ⟨_,hi,hpos⟩ := (low_triangle_count_reduction G hlow).resolve_left (by omega)
  have small (v : α) (hv : v ∈ core G) : G.numTrianglesAtVertex v < (core G).card := by
    have safe : ∀ x ∈ coreNeighbors G v, G.degree x = 3 →
        coreNeighbors G x ≠ G.neighborFinset x :=
      fun x hx => hn x (mem_filter.mp hx).1
    have hd := deletion_degree_bound G v hv safe (fun S hs => by have := hf S hs; omega)
    have he : NoEvenOn G (coreNeighbors G v) := by
      intro x p hc hs hp
      obtain ⟨c,hc',hc''⟩ := even_cycle_neighborhood G hv p hc hp hs
        (fun w hw hd he => (safe w hw hd he).elim)
      have hb := hf _ (hc' true)
      have ha := hf _ (hc' false)
      omega
    have ht := noEven_triangle_cap G v he
    have hall : coreTri G v = trianglesThrough G v :=
      filter_eq_self.mpr (fun _ hs => triangles_subset_core_of_low_zero G hlow hs)
    rw [hall] at ht
    change 2*G.numTrianglesAtVertex v ≤ _ at ht
    have := card_pos.mpr hne
    omega
  have sub : (core G).image (numTrianglesAtVertex G) ⊆ Ico 1 (core G).card := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_Ico.mpr ⟨hpos _ hv,small _ hv⟩
  have hh := card_le_card sub
  rw [card_image_of_injOn hi,Nat.card_Ico] at hh
  have := card_pos.mpr hne
  omega

end WrittenOnTheWallII.GraphConjecture384b
