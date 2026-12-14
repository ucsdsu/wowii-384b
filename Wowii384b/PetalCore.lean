module

public import Wowii384b.PetalLabel
public import Wowii384b.PetalData

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.PetalTree
open Finset SimpleGraph OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
set_option maxHeartbeats 4000000

theorem initial_valid {f : ℕ → α} {n : ℕ} {pair : Bool} {N : List ℕ}
    (hf : Set.InjOn f ↑(range n))
    (hp : ∀ i < n, G.Adj (f 0) (f i) ↔ i ∈ [1,2,3])
    (hq : pair → ∀ i < n, G.Adj (f 4) (f i) ↔ i ∈ N)
    (hc : pair → f 4 ∈ pivots G ∧ G.numTrianglesAtVertex (f 4) = 3)
    (ha : G.Adj (f 1) (f 2)) (hb : G.Adj (f 1) (f 3))
    (hne : n = 8 → ¬ G.Adj (f 2) (f 3)) : Valid G n f (initial pair (n == 8) N) := by
  intro i hi j hj b he
  unfold initial at he
  split at he
  · rename_i h
    cases he
    rw [beq_iff_eq] at h
    rw [h,List.contains_iff_mem,hp j hj]
  split at he
  · rename_i h
    cases he
    rw [beq_iff_eq] at h
    rw [h,G.adj_comm,List.contains_iff_mem,hp i hi]
  split at he
  · rename_i h
    cases he
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [h.2,List.contains_iff_mem,hq h.1 j hj]
  split at he
  · rename_i h
    cases he
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [h.2,G.adj_comm,List.contains_iff_mem,hq h.1 i hi]
  split at he
  · rename_i h
    cases he
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    simp only [iff_true]
    rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact ha
    · exact hb
    · exact ha.symm
    · exact hb.symm
  split at he
  · rename_i h
    cases he
    simp only [Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at h
    obtain ⟨⟨⟨h,hai⟩,haj⟩,hne⟩ := h
    exact ⟨fun _ => rfl, fun _ => clique (hc h).1 (hc h).2 ((hq h i hi).mpr hai)
      ((hq h j hj).mpr haj) (fun heq => hne (hf (mem_range.mpr hi) (mem_range.mpr hj) heq))⟩
  split at he
  · rename_i h
    cases he
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with ⟨hh,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · simp [hne hh]
    · rw [G.adj_comm]; simp [hne hh]
  · cases he

private theorem pivot_adj_core {p x : α} (hp : p ∈ pivots G) (hx : G.Adj p x) : x ∈ core G := by
  have he := ((mem_pivots G).mp hp).2.2
  exact (mem_filter.mp (he.symm ▸ (G.mem_neighborFinset ..).mpr hx)).1

private theorem labeled {n : ℕ} {pair : Bool} {p q : α}
    (hn : 7 ≤ n) (hcard : (core G).card = n)
    (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hp : p ∈ pivots G) (ht : 2 ≤ G.numTrianglesAtVertex p)
    (hq : pair → p ≠ q ∧ q ∈ pivots G ∧ G.numTrianglesAtVertex q = 3)
    (hplain : n = 8 → G.numTrianglesAtVertex p = 2) :
    ∃ (f : ℕ → α) (x y z : Bool) (N : List ℕ),
      Set.InjOn f ↑(range n) ∧ (range n).image f = core G ∧
      f 0 = p ∧ (pair → f 4 = q) ∧
      N = (if pair then neighbors x y z else []) ∧
      (∀ i ∈ N, i < n) ∧ Valid G n f (initial pair (n == 8) N) := by
  obtain ⟨a,b,c,hab,hac,hbc,hN,hab',hac',hbc'⟩ := path hp ht
  have hpc := ((mem_pivots G).mp hp).1
  have hpa : G.Adj p a := (G.mem_neighborFinset ..).mp (hN ▸ by simp)
  have hpb : G.Adj p b := (G.mem_neighborFinset ..).mp (hN ▸ by simp)
  have hpc' : G.Adj p c := (G.mem_neighborFinset ..).mp (hN ▸ by simp)
  have hpq (h : pair) : ¬ G.Adj p q := fun ha =>
    pivot_count_three_not_adj_pivot G hinj (hq h).2.1 hp (hq h).2.2 ha.symm
  have hqa (h : pair) : a ≠ q := fun he => hpq h (he ▸ hpa)
  have hqb (h : pair) : b ≠ q := fun he => hpq h (he ▸ hpb)
  have hqc (h : pair) : c ≠ q := fun he => hpq h (he ▸ hpc')
  let L := [p,a,b,c] ++ if pair then [q] else []
  let E := if pair then G.neighborFinset q \ {a,b,c} else ∅
  have hL : L.Nodup := by
    cases pair <;> simp_all [L,hpa.ne,hpb.ne,hpc'.ne]
  have hLC : L.toFinset ⊆ core G := by
    intro v hv
    rw [List.mem_toFinset, List.mem_append] at hv
    rcases hv with hv | hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact hpc
      · exact pivot_adj_core hp hpa
      · exact pivot_adj_core hp hpb
      · exact pivot_adj_core hp hpc'
    · split at hv
      · rename_i h
        obtain rfl := List.mem_singleton.mp hv
        exact ((mem_pivots G).mp (hq h).2.1).1
      · simp at hv
  have hEC : E ⊆ core G := by
    intro v hv
    unfold E at hv
    split at hv
    · rename_i h
      exact pivot_adj_core (hq h).2.1 ((G.mem_neighborFinset ..).mp (mem_sdiff.mp hv).1)
    · simp at hv
  have hdis : ∀ v ∈ E, v ∉ L := by
    intro v hv hvl
    unfold E at hv
    split at hv
    · rename_i h
      obtain ⟨hva,hvn⟩ := mem_sdiff.mp hv
      have ha := (G.mem_neighborFinset ..).mp hva
      simp only [L,h,ite_true,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hvl
      rcases hvl with (rfl|rfl|rfl|rfl)|rfl
      · exact hpq h ha.symm
      · exact hvn (by simp)
      · exact hvn (by simp)
      · exact hvn (by simp)
      · exact ha.ne rfl
    · simp at hv
  obtain ⟨f,hf,him,hpre,hlen,hex⟩ := extendPrefix p hL hLC hEC hdis
  rw [hcard] at hf him hlen
  have f0 : f 0 = p := by simpa [L] using hpre 0 (by simp [L])
  have f1 : f 1 = a := by simpa [L] using hpre 1 (by simp [L])
  have f2 : f 2 = b := by simpa [L] using hpre 2 (by simp [L])
  have f3 : f 3 = c := by simpa [L] using hpre 3 (by simp [L])
  have f4 (h : pair) : f 4 = q := by simpa [L,h] using hpre 4 (by simp [L,h])
  have first : ∀ i < n, G.Adj (f 0) (f i) ↔ i ∈ [1,2,3] := by
    intro i hi
    rw [f0,← G.mem_neighborFinset,hN]
    simp only [mem_insert,mem_singleton,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (he|he|he)
      · exact Or.inl (hf (mem_range.mpr hi) (mem_range.mpr (by omega)) (he.trans f1.symm))
      · exact Or.inr (Or.inl (hf (mem_range.mpr hi) (mem_range.mpr (by omega)) (he.trans f2.symm)))
      · exact Or.inr (Or.inr (hf (mem_range.mpr hi) (mem_range.mpr (by omega)) (he.trans f3.symm)))
    · rintro (rfl|rfl|rfl) <;> simp [f1,f2,f3]
  let x := decide (G.Adj q a)
  let y := decide (G.Adj q b)
  let z := decide (G.Adj q c)
  let N := if pair then neighbors x y z else []
  have second_spec (h : pair) : (∀ i ∈ N, i < n) ∧ (∀ i < n, G.Adj q (f i) ↔ i ∈ N) := by
    have hlen' : 5 + (G.neighborFinset q \ {a,b,c}).card ≤ n := by simpa [L,E,h] using hlen
    have hex' : ∀ i, 5 ≤ i → i < 5 + (G.neighborFinset q \ {a,b,c}).card →
        f i ∈ G.neighborFinset q \ {a,b,c} := by simpa [L,E,h] using hex
    simpa [N,h,x,y,z] using second hf f1 f2 f3 hab hac hbc (hq h).2.1 hlen' hex'
  refine ⟨f,x,y,z,N,hf,him,f0,f4,rfl,?_,?_⟩
  · cases pair
    · simp [N]
    · exact (second_spec rfl).1
  · refine initial_valid hf first (fun h => by simpa [f4 h] using (second_spec h).2)
      (fun h => by simpa [f4 h] using (hq h).2) (by simpa [f1,f2] using hab')
      (by simpa [f1,f3] using hac') (fun h => by simpa [f2,f3] using hbc' (hplain h))

private theorem core_draw {n : ℕ} {pair : Bool} {p q : α} (root : α)
    (hn : 7 ≤ n) (hcard : (core G).card = n) (hs : (n,pair) ∈ sizes)
    (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hp : p ∈ pivots G) (ht : 2 ≤ G.numTrianglesAtVertex p)
    (hq : pair → p ≠ q ∧ q ∈ pivots G ∧ G.numTrianglesAtVertex q = 3)
    (hcover : ∀ v ∈ pivots G, v = p ∨ (pair ∧ v = q))
    (hplain : n = 8 → G.numTrianglesAtVertex p = 2)
    (hroot : n ≠ 8 → root ∈ core G ∧ root ∉ pivots G ∧ ∃ x ∈ core G, G.Adj root x)
    (hfull : ∀ v ∈ core G, (n = 8 ∨ v ≠ root) → G.neighborFinset v = coreNeighbors G v) :
    ∃ S, Feasible G S ∧ S.card = (n+2)/2 ∧ S ⊆ core G ∧ (n ≠ 8 → root ∉ S) := by
  obtain ⟨f,x,y,z,N,hf,him,f0,f4,hN,hNn,hA⟩ := labeled hn hcard hinj hp ht hq hplain
  have rank : ∃ r, r ≤ n ∧ (r = n ↔ n = 8) ∧ (n ≠ 8 → f r = root) := by
    by_cases he : n = 8
    · exact ⟨n,le_rfl,by simp [he],fun h => (h he).elim⟩
    · obtain ⟨r,hr,hrf⟩ := mem_image.mp (him.symm ▸ (hroot he).1)
      have hrn := mem_range.mp hr
      exact ⟨r,hrn.le,by simp [he,hrn.ne],fun _ => hrf⟩
  obtain ⟨r,hr,hrn,fr⟩ := rank
  have hr0 : r ≠ 0 := by
    intro he
    by_cases h8 : n = 8
    · have := hrn.mpr h8; omega
    · have hfr := fr h8
      rw [he,f0] at hfr
      exact (hroot h8).2.1 (hfr ▸ hp)
  have hr4 (h : pair) : r ≠ 4 := by
    intro he
    by_cases h8 : n = 8
    · have := hrn.mpr h8; omega
    · have hfr := fr h8
      rw [he,f4 h] at hfr
      exact (hroot h8).2.1 (hfr ▸ (hq h).2.1)
  have hdegree (i : ℕ) (hi : i < n) (hir : i ≠ r) : cap pair i + 2 ≤ G.degree (f i) := by
    by_cases h0 : i = 0
    · subst i
      rw [f0,((mem_pivots G).mp hp).2.1]
      simp [cap]
    by_cases h4 : pair = true ∧ i = 4
    · obtain ⟨h,rfl⟩ := h4
      rw [f4 h,((mem_pivots G).mp (hq h).2.1).2.1]
      simp [cap,h]
    have hc : f i ∈ core G := him ▸ mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    have hnot : f i ∉ pivots G := by
      intro h
      rcases hcover _ h with he | ⟨hp',he⟩
      · exact h0 (hf (mem_range.mpr hi) (mem_range.mpr (by omega)) (he.trans f0.symm))
      · exact h4 ⟨hp',hf (mem_range.mpr hi) (mem_range.mpr (by omega)) (he.trans (f4 hp').symm)⟩
    have hnr : n = 8 ∨ f i ≠ root := by
      by_cases h : n = 8
      · exact Or.inl h
      · exact Or.inr (fun he => hir (hf (mem_range.mpr hi)
          (mem_range.mpr (lt_of_le_of_ne hr (fun hr' => h (hrn.mp hr')))) (he.trans (fr h).symm)))
    have hd := (mem_core G).mp hc
    have hd' : G.degree (f i) ≠ 3 := fun e => hnot ((mem_pivots G).mpr ⟨hc,e,(hfull _ hc hnr).symm⟩)
    have hcap : cap pair i = 2 := by cases pair <;> simp_all [cap]
    omega
  have hadj (h : r < n) : ∃ j < n, G.Adj (f r) (f j) := by
    have h8 : n ≠ 8 := fun he => h.ne (hrn.mpr he)
    obtain ⟨v,hv,ha⟩ := (hroot h8).2.2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (him.symm ▸ hv)
    exact ⟨j,mem_range.mp hj,by simpa [fr h8] using ha⟩
  obtain ⟨t,hcheck⟩ := covered (a := x) (b := y) (c := z) hs hN hNn hr hr0 hr4 hrn
  obtain ⟨S,hS,hSc,hsub,hout⟩ := sound hf hdegree hadj hA t hcheck
  refine ⟨S,hS,hSc,him ▸ hsub,?_⟩
  intro h8
  rw [← fr h8]
  exact hout (lt_of_le_of_ne hr (fun hr' => h8 (hrn.mp hr')))

private theorem two_pivots (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hI : (pivots G).image G.numTrianglesAtVertex = {2,3}) :
    ∃ p ∈ pivots G, ∃ q ∈ pivots G,
      G.numTrianglesAtVertex p = 2 ∧ G.numTrianglesAtVertex q = 3 ∧ p ≠ q ∧
      ∀ v ∈ pivots G, v = p ∨ v = q := by
  obtain ⟨p,hp,htp⟩ := mem_image.mp (hI.symm ▸ (by simp : 2 ∈ ({2,3} : Finset ℕ)))
  obtain ⟨q,hq,htq⟩ := mem_image.mp (hI.symm ▸ (by simp : 3 ∈ ({2,3} : Finset ℕ)))
  refine ⟨p,hp,q,hq,htp,htq,fun h => by simp [h,htq] at htp,?_⟩
  intro v hv
  have h : G.numTrianglesAtVertex v ∈ ({2,3} : Finset ℕ) := hI ▸ mem_image_of_mem _ hv
  simp only [mem_insert,mem_singleton] at h
  have hc := ((mem_pivots G).mp hv).1
  exact h.imp (fun hvp => hinj hc ((mem_pivots G).mp hp).1 (hvp.trans htp.symm))
    (fun hvq => hinj hc ((mem_pivots G).mp hq).1 (hvq.trans htq.symm))

private theorem petal_draw {n : ℕ} {pair : Bool} {p q : α}
    (hP : PetalCore G) (hcard : (counts G).card = n+2)
    (hn : 7 ≤ n) (h8 : n ≠ 8) (hs : (n,pair) ∈ sizes)
    (hp : p ∈ pivots G) (ht : 2 ≤ G.numTrianglesAtVertex p)
    (hq : pair → p ≠ q ∧ q ∈ pivots G ∧ G.numTrianglesAtVertex q = 3)
    (hcover : ∀ v ∈ pivots G, v = p ∨ (pair ∧ v = q)) :
    ∃ S, Feasible G S ∧ (n+3)/2 ≤ S.card := by
  obtain ⟨r,hr,y,z,hy,hz,hry,hrz,hyz,hNy,_,hNr,hfull,_⟩ := hP.petal
  have hrp : r ∉ pivots G := fun h => hy (pivot_adj_core h hry)
  have hra : ∃ x ∈ core G, G.Adj r x := by
    by_contra! h
    have hsub : G.neighborFinset r ⊆ {y,z} := fun x hx =>
      hNr ▸ mem_sdiff.mpr ⟨hx,fun hc => h x hc ((G.mem_neighborFinset ..).mp hx)⟩
    have hle := card_le_card hsub
    rw [card_pair hyz.ne,G.card_neighborFinset_eq_degree] at hle
    have := (mem_core G).mp hr
    omega
  have hcc : (core G).card = n := by have := hP.card_eq; omega
  obtain ⟨S,hS,hSc,hsub,hrS⟩ := core_draw r hn hcc hs hP.inj_counts hp ht hq hcover
    (fun h => (h8 h).elim) (fun _ => ⟨hr,hrp,hra⟩)
    (fun v hv h => hfull v hv (h.resolve_left h8))
  have hyS : y ∉ S := fun h => hy (hsub h)
  have hy_adj (w : α) (ha : G.Adj y w) : w = r ∨ w = z := by
    have hw : w ∈ ({r,z} : Finset α) := hNy ▸ (G.mem_neighborFinset ..).mpr ha
    simpa only [mem_insert,mem_singleton] using hw
  refine ⟨insert y S,feasible_insert_degree_two G hS (hrS h8) (fun h => hz (hsub h))
    hry.symm hyz hrz.ne hy_adj,?_⟩
  rw [card_insert_of_notMem hyS,hSc]
  omega

private theorem petal_pair {n : ℕ} (hP : PetalCore G)
    (hcard : (counts G).card = n+2) (hn : 7 ≤ n) (h8 : n ≠ 8)
    (hs : (n,true) ∈ sizes) (hI : (pivots G).image G.numTrianglesAtVertex = {2,3}) :
    ∃ S, Feasible G S ∧ (n+3)/2 ≤ S.card := by
  obtain ⟨p,hp,q,hq,htp,htq,hne,hcover⟩ := two_pivots hP.inj_counts hI
  exact petal_draw hP hcard hn h8 hs hp (by omega) (fun _ => ⟨hne,hq,htq⟩)
    (fun v hv => (hcover v hv).imp_right (fun h => ⟨rfl,h⟩))

private theorem petal_one {n t : ℕ} (hP : PetalCore G)
    (hcard : (counts G).card = n+2) (hn : 7 ≤ n) (h8 : n ≠ 8)
    (hs : (n,false) ∈ sizes) (hI : (pivots G).image G.numTrianglesAtVertex = {t}) :
    ∃ S, Feasible G S ∧ (n+3)/2 ≤ S.card := by
  obtain ⟨p,hp,htp⟩ := mem_image.mp (hI.symm ▸ mem_singleton_self t)
  refine petal_draw (q := p) hP hcard hn h8 hs hp (hP.ge_two _ ((mem_pivots G).mp hp).1)
    (by simp) ?_
  intro v hv
  have ht : G.numTrianglesAtVertex v ∈ ({t} : Finset ℕ) := hI ▸ mem_image_of_mem _ hv
  exact Or.inl (hP.inj_counts ((mem_pivots G).mp hv).1 ((mem_pivots G).mp hp).1
    ((mem_singleton.mp ht).trans htp.symm))

private theorem petal_small {n : ℕ} (hP : PetalCore G)
    (hcard : (counts G).card = n+2) (hn : 7 ≤ n) (h8 : n ≠ 8)
    (hs : (n,false) ∈ sizes) (hs' : (n,true) ∈ sizes) (hpiv : (pivots G).Nonempty) :
    ∃ S, Feasible G S ∧ (n+3)/2 ≤ S.card := by
  rcases petal_pivot_cases G hP hpiv with hI | hI | hI
  · exact petal_one hP hcard hn h8 hs hI
  · exact petal_one hP hcard hn h8 hs hI
  · exact petal_pair hP hcard hn h8 hs' hI

end WrittenOnTheWallII.GraphConjecture384b.PetalTree

namespace WrittenOnTheWallII.GraphConjecture384b
open Finset SimpleGraph PetalTree

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem petal_9 (hP : PetalCore G) (hcard : (counts G).card = 9) (hpiv : (pivots G).Nonempty) :
    ∃ S : Finset α, Feasible G S ∧ (9+1)/2 ≤ S.card :=
  petal_small (n := 7) hP hcard (by decide) (by decide) (by decide) (by decide) hpiv

theorem petal_11 (hP : PetalCore G) (hcard : (counts G).card = 11) (hpiv : (pivots G).Nonempty) :
    ∃ S : Finset α, Feasible G S ∧ (11+1)/2 ≤ S.card :=
  petal_small (n := 9) hP hcard (by decide) (by decide) (by decide) (by decide) hpiv

theorem petal_13_p23 (hP : PetalCore G) (hcard : (counts G).card = 13)
    (hI : (pivots G).image G.numTrianglesAtVertex = {2,3}) :
    ∃ S : Finset α, Feasible G S ∧ (13+1)/2 ≤ S.card :=
  petal_pair (n := 11) hP hcard (by decide) (by decide) (by decide) hI

theorem caseII_9_p23 (hII : CaseIICore G) (hcard : (counts G).card = 9)
    (hge : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v)
    (hI : (pivots G).image G.numTrianglesAtVertex = {2,3}) :
    ∃ S : Finset α, Feasible G S ∧ (9+1)/2 ≤ S.card := by
  obtain ⟨p,hp,q,hq,htp,htq,hne,hcover⟩ := two_pivots hII.inj_counts hI
  have hcc : (core G).card = 8 := by have := hII.card_eq; omega
  have hplain : ∀ v ∈ core G, G.neighborFinset v = coreNeighbors G v := by
    rcases hII.shape with h | ⟨v,hv,_,_,_,_,ht,-⟩
    · exact h
    · have := hge v hv; omega
  obtain ⟨S,hS,hSc,-⟩ := core_draw p (pair := true) (by decide) hcc (by decide)
    hII.inj_counts hp (by omega) (fun _ => ⟨hne,hq,htq⟩)
    (fun v hv => (hcover v hv).imp_right (fun h => ⟨rfl,h⟩))
    (fun _ => htp) (by simp) (fun v hv _ => hplain v hv)
  exact ⟨S,hS,hSc.ge⟩

end WrittenOnTheWallII.GraphConjecture384b
