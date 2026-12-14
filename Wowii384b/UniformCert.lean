module

public import Wowii384b.EarPinCap
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b
namespace UniformCert
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- A proposed set may lose vertices when a draw gives them too little support. -/
def kept (S : Finset α) := S.filter fun v => 2 ≤ (G.neighborFinset v \ S).card

theorem kept_feasible (S : Finset α) : Feasible G (kept G S) := by
  intro v hv
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (mem_filter.mp hv).2
  have out {x} (hx : x ∈ G.neighborFinset v \ S) : G.Adj v x ∧ x ∉ kept G S :=
    ⟨(G.mem_neighborFinset ..).mp (mem_sdiff.mp hx).1,
     fun h => (mem_sdiff.mp hx).2 (mem_filter.mp h).1⟩
  exact ⟨a,b,(out ha).1,(out hb).1,hab,(out ha).2,(out hb).2⟩

def check (h denominator bonus : ℕ) (hits : List ℕ) : Bool :=
  decide (denominator * (h/2) < bonus + hits.sum)

/-- Integer draw counts suffice. The sample space may include repeated proposals. -/
theorem check_sound {h bonus : ℕ} {hits : List ℕ} {ι : Type*}
    (A : Finset ι) (proposal : ι → Finset α)
    (hcredit : bonus + hits.sum ≤ ∑ i ∈ A, (kept G (proposal i)).card)
    (hc : check h A.card bonus hits = true) :
    ∃ S, Feasible G S ∧ (h+1)/2 ≤ S.card := by
  by_contra! bad
  have he : (∑ i ∈ A, (kept G (proposal i)).card) ≤ A.card * (h/2) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => by have := bad _ (kept_feasible G (proposal i)); omega
  exact (of_decide_eq_true hc).not_ge (hcredit.trans he)

structure Profile where
  total : ℕ
  zero : ℕ
  one : ℕ
  deriving DecidableEq

def Profile.combine (a b : Profile) : Profile :=
  ⟨a.total*b.total,a.zero*b.zero,a.one*b.zero+a.zero*b.one⟩

def Profile.success (a : Profile) (need : ℕ) : ℕ :=
  if need = 0 then a.total else if need = 1 then a.total-a.zero else a.total-a.zero-a.one

def profile {ι : Type*} (A : Finset ι) (f : ι → ℕ) : Profile :=
  ⟨A.card,(A.filter fun i => f i = 0).card,(A.filter fun i => f i = 1).card⟩

theorem success_eq {ι : Type*} (A : Finset ι) (f : ι → ℕ) (need : ℕ) (hn : need ≤ 2) :
    (profile A f).success need = (A.filter fun i => need ≤ f i).card := by
  classical
  have h := card_filter_add_card_filter_not (s := A) (fun i => need ≤ f i)
  interval_cases need
  · simp [profile,Profile.success]
  · have he : (A.filter fun i => ¬ 1 ≤ f i) = A.filter fun i => f i = 0 := by
      ext i; simp only [mem_filter]; grind
    rw [he] at h
    simp [profile,Profile.success]; omega
  · have he : (A.filter fun i => ¬ 2 ≤ f i) =
        (A.filter fun i => f i = 0) ∪ (A.filter fun i => f i = 1) := by
      ext i; simp only [mem_filter,mem_union]; grind
    rw [he,card_union_of_disjoint (disjoint_left.mpr fun i hi hi' =>
      Nat.zero_ne_one ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2))] at h
    simp [profile,Profile.success]; omega

theorem profile_product {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (f : ι → ℕ) (g : κ → ℕ) :
    profile (A ×ˢ B) (fun p => f p.1 + g p.2) = (profile A f).combine (profile B g) := by
  classical
  have hz : ((A ×ˢ B).filter fun p => f p.1 + g p.2 = 0) =
      (A.filter fun i => f i = 0) ×ˢ (B.filter fun j => g j = 0) := by
    rw [← filter_product]
    exact filter_congr fun _ _ => by omega
  have ho : ((A ×ˢ B).filter fun p => f p.1 + g p.2 = 1) =
      ((A.filter fun i => f i = 1) ×ˢ (B.filter fun j => g j = 0)) ∪
      ((A.filter fun i => f i = 0) ×ˢ (B.filter fun j => g j = 1)) := by
    rw [← filter_product, ← filter_product, ← filter_or]
    exact filter_congr fun _ _ => by omega
  unfold profile Profile.combine
  rw [hz,ho,card_union_of_disjoint,card_product,card_product,card_product,card_product]
  exact disjoint_left.mpr fun p hp hq => Nat.one_ne_zero
    ((mem_filter.mp (mem_product.mp hp).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hq).1).2)

def group (m z r : ℕ) : Profile :=
  ⟨m.choose r,(m-z).choose r,if r = 0 then 0 else z*(m-z).choose (r-1)⟩

omit [Fintype α] in
theorem profile_group (U N : Finset α) (hn : N ⊆ U) (r : ℕ) :
    profile (U.powersetCard r) (fun D => (N ∩ D).card) = group U.card N.card r := by
  have hz : ((U.powersetCard r).filter fun D => (N ∩ D).card = 0) =
      (U \ N).powersetCard r := by
    ext D
    simp only [mem_filter,mem_powersetCard,card_eq_zero,← disjoint_iff_inter_eq_empty,
      Finset.disjoint_left,subset_iff,mem_sdiff]
    grind
  have ho : ((U.powersetCard r).filter fun D => (N ∩ D).card = 1).card =
      if r = 0 then 0 else N.card*(U.card-N.card).choose (r-1) := by
    split
    next h => simp [h]
    next h =>
      rw [← card_sdiff_of_subset hn,← card_powersetCard,← card_product]
      symm
      apply card_bij (fun p _ => insert p.1 p.2)
      · rintro ⟨x,D⟩ hp
        obtain ⟨hx,hd⟩ := mem_product.mp hp
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hd
        have hxD : x ∉ D := fun hh => (mem_sdiff.mp (hs hh)).2 hx
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (hn hx)
          (hs.trans sdiff_subset),?_⟩,?_⟩
        · change (insert x D).card = r; rw [card_insert_of_notMem hxD]; change D.card = r-1 at hc; omega
        have he : N ∩ insert x D = {x} := by
          ext a; simp only [mem_inter,mem_insert,mem_singleton]
          exact ⟨fun ha => ha.2.resolve_right fun hh => (mem_sdiff.mp (hs hh)).2 ha.1,
            by rintro rfl; exact ⟨hx,Or.inl rfl⟩⟩
        rw [he,card_singleton]
      · rintro ⟨x,D⟩ hp ⟨y,E⟩ hq he
        obtain ⟨hx,hd⟩ := mem_product.mp hp
        obtain ⟨hy,he'⟩ := mem_product.mp hq
        have hs := (mem_powersetCard.mp hd).1
        have ht := (mem_powersetCard.mp he').1
        change insert x D = insert y E at he
        have hxy : x = y := (mem_insert.mp (he ▸ mem_insert_self x D : x ∈ insert y E)).resolve_right
          fun hh => (mem_sdiff.mp (ht hh)).2 hx
        subst y
        have heq := congrArg (fun A : Finset α => A.erase x) he
        simp only [erase_insert (show x ∉ D from fun a => (mem_sdiff.mp (hs a)).2 hx),
          erase_insert (show x ∉ E from fun a => (mem_sdiff.mp (ht a)).2 hx)] at heq
        exact Prod.ext rfl heq
      · intro D hd
        obtain ⟨hm,hc⟩ := mem_filter.mp hd
        obtain ⟨hs,hr⟩ := mem_powersetCard.mp hm
        obtain ⟨x,hx⟩ := card_eq_one.mp hc
        obtain ⟨hnx,hdx⟩ := mem_inter.mp (hx.symm ▸ mem_singleton_self x : x ∈ N ∩ D)
        refine ⟨(x,D.erase x),mem_product.mpr ⟨hnx,mem_powersetCard.mpr
          ⟨?_,by rw [card_erase_of_mem hdx,hr]⟩⟩,insert_erase hdx⟩
        intro y hy
        obtain ⟨hne,hyD⟩ := mem_erase.mp hy
        exact mem_sdiff.mpr ⟨hs hyD,fun hny => hne (mem_singleton.mp
          (hx ▸ mem_inter.mpr ⟨hny,hyD⟩ : y ∈ ({x} : Finset α)))⟩
  unfold profile group
  rw [hz,ho,card_powersetCard,card_powersetCard,card_sdiff_of_subset hn]


abbrev Plan (α : Type*) := List (Finset α × ℕ)

def pool : Plan α → Finset α
  | [] => ∅
  | (U,_)::p => U ∪ pool p

def Separated : Plan α → Prop
  | [] => True
  | (U,_)::p => Disjoint U (pool p) ∧ Separated p

def draws : Plan α → Finset (Finset α)
  | [] => {∅}
  | (U,r)::p => (U.powersetCard r ×ˢ draws p).image (fun d => d.1 ∪ d.2)

def histogram (v : α) (N : Finset α) : Plan α → Profile
  | [] => ⟨1,1,0⟩
  | (U,r)::p => (group (U.erase v).card (N ∩ U.erase v).card r).combine (histogram v N p)

omit [Fintype α] in
theorem drawn_subset {p : Plan α} {D : Finset α} (hd : D ∈ draws p) : D ⊆ pool p := by
  induction p generalizing D with
  | nil => simp [draws] at hd; simp [hd]
  | cons a p ih =>
    obtain ⟨U,r⟩ := a
    obtain ⟨⟨B,C⟩,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hb,hc⟩ := mem_product.mp hm
    exact union_subset_union (mem_powersetCard.mp hb).1 (ih hc)

omit [Fintype α] in
theorem profile_image {ι : Type*} (A : Finset ι) (g : ι → Finset α)
    (hin : Set.InjOn g A) (f : Finset α → ℕ) (k : ι → ℕ)
    (he : ∀ i ∈ A, f (g i) = k i) :
    profile (A.image g) f = profile A k := by
  have hh (j : ℕ) : ((A.image g).filter fun D => f D = j).card =
      (A.filter fun i => k i = j).card := by
    rw [filter_image, card_image_of_injOn (hin.mono (filter_subset _ _))]
    exact congrArg card (filter_congr fun i hi => by rw [he i hi])
  unfold profile
  rw [hh,hh,card_image_of_injOn hin]

omit [Fintype α] in
theorem histogram_eq (p : Plan α) (hp : Separated p) (v : α) (N : Finset α) :
    profile ((draws p).filter fun D => v ∉ D) (fun D => (N ∩ D).card) = histogram v N p := by
  induction p with
  | nil => simp [draws,profile,histogram,filter_singleton]
  | cons a p ih =>
    obtain ⟨U,r⟩ := a
    obtain ⟨hdis,hs⟩ := hp
    let A := (U.erase v).powersetCard r
    let B := (draws p).filter fun D => v ∉ D
    have he : ((draws ((U,r)::p)).filter fun D => v ∉ D) =
        (A ×ˢ B).image (fun d => d.1 ∪ d.2) := by
      rw [draws,filter_image]
      apply congrArg (image _)
      ext ⟨X,Y⟩
      simp only [A,B,mem_filter,mem_product,mem_powersetCard,mem_union]
      have hx : X ⊆ U.erase v ↔ X ⊆ U ∧ v ∉ X := by
        simp only [subset_iff,mem_erase]; grind
      rw [hx]; tauto
    have sub {d : Finset α × Finset α} (hd : d ∈ A ×ˢ B) :
        d.1 ⊆ U.erase v ∧ d.2 ⊆ pool p :=
      ⟨(mem_powersetCard.mp (mem_product.mp hd).1).1,
        drawn_subset (mem_filter.mp (mem_product.mp hd).2).1⟩
    have inj : Set.InjOn (fun d : Finset α × Finset α => d.1 ∪ d.2) ↑(A ×ˢ B) := by
      intro a ha b hb hab
      have sa := sub ha
      have sb := sub hb
      change a.1 ∪ a.2 = b.1 ∪ b.2 at hab
      have dis := Finset.disjoint_left.mp hdis
      apply Prod.ext <;> ext x <;> have h := Finset.ext_iff.mp hab x <;>
        simp only [mem_union] at h <;> simp only [subset_iff,mem_erase] at sa sb <;> grind
    rw [he,histogram,← ih hs,← profile_group _ _ inter_subset_right r,← profile_product]
    apply profile_image _ _ inj
    intro d hd
    obtain ⟨ha,hb⟩ := sub hd
    have hleft : (N ∩ U.erase v) ∩ d.1 = N ∩ d.1 := by
      rw [inter_assoc,inter_eq_right.mpr ha]
    rw [hleft,inter_union_distrib_left,card_union_of_disjoint]
    exact hdis.mono ((inter_subset_right.trans ha).trans (erase_subset ..))
      (inter_subset_right.trans hb)

omit [Fintype α] in
theorem stratified_success (p : Plan α) (hp : Separated p) (v : α) (N : Finset α)
    (need : ℕ) (hle : need ≤ 2) :
    (histogram v N p).success need =
      ((draws p).filter fun D => v ∉ D ∧ need ≤ (N ∩ D).card).card := by
  rw [← histogram_eq p hp, success_eq _ _ need hle,filter_filter]


/-- The vertices in B are always selected. The other candidates come from
the undrawn part of the pool. Neighbors outside both sets give fixed credit. -/
def need (U B : Finset α) (v : α) := 2 - (G.neighborFinset v \ (U ∪ B)).card

def proposal (p : Plan α) (B D : Finset α) := B ∪ (pool p \ D)

theorem stratified_credit (p : Plan α) (hp : Separated p) (B : Finset α)
    (hb : Disjoint B (pool p))
    (hs : ∀ D ∈ draws p, B ⊆ kept G (proposal p B D)) :
    (draws p).card * B.card +
      (∑ v ∈ pool p, (histogram v (G.neighborFinset v) p).success (need G (pool p) B v)) ≤
      ∑ D ∈ draws p, (kept G (proposal p B D)).card := by
  let good (v : α) (D : Finset α) :=
    v ∉ D ∧ need G (pool p) B v ≤ (G.neighborFinset v ∩ D).card
  classical
  have credit (v : α) : (histogram v (G.neighborFinset v) p).success (need G (pool p) B v)
      = ∑ D ∈ draws p, if good v D then 1 else 0 := by
    rw [stratified_success p hp _ _ (need G (pool p) B v) (Nat.sub_le ..),card_filter]
  rw [sum_congr rfl (fun v _ => credit v),sum_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro D hd
  rw [← card_filter,← card_union_of_disjoint (hb.mono_right (filter_subset _ _))]
  apply card_le_card
  refine union_subset (hs D hd) ?_
  intro v hv
  obtain ⟨hu,hout,hgood⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_union_right _ (mem_sdiff.mpr ⟨hu,hout⟩),?_⟩
  let N := G.neighborFinset v
  have hD := drawn_subset hd
  have hdis : Disjoint (N \ (pool p ∪ B)) (N ∩ D) := by
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_union_left _ (hD (mem_inter.mp hy).2))
  have sub : (N \ (pool p ∪ B)) ∪ (N ∩ D) ⊆ N \ proposal p B D := by
    intro x hx
    simp only [proposal,mem_union,mem_inter,mem_sdiff] at hx ⊢
    have hno : x ∈ D → x ∉ B := fun hx' hB => Finset.disjoint_left.mp hb hB (hD hx')
    tauto
  have hle := card_le_card sub
  rw [card_union_of_disjoint hdis] at hle
  change 2 - (N \ (pool p ∪ B)).card ≤ (N ∩ D).card at hgood
  change 2 ≤ (N \ proposal p B D).card
  omega


/-- If a vertex touches no pivot, the deletion cut and the cycle construction
both double it. An obstruction can have only three neighbors per pivot
outside the resulting linear triangle bound. -/
theorem pivot_budget (r : Finset α) (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hm : (counts G).card = (core G).card + a)
    (hi : Set.InjOn G.numTrianglesAtVertex (core G))
    (ht : ∀ v ∈ core G, a ≤ G.numTrianglesAtVertex v)
    (hall : ∀ v ∈ core G, v ∉ r → coreTri G v = trianglesThrough G v)
    (hd : ∀ v ∈ core G, v ∉ r → ∀ c : α → Bool,
      (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) →
      (insert v (side ((core G).erase v) c false)).card +
        (insert v (side ((core G).erase v) c true)).card = (core G).card + 1 → False)
    (hn : 9 ≤ (counts G).card)
    (bad : ∀ S, Feasible G S → 2*S.card < (counts G).card) :
    (core G).card + a ≤ 12*(pivots G).card + 4*r.card + 1 := by
  let U := (pivots G).biUnion (fun v => G.neighborFinset v)
  have hu : U.card ≤ (pivots G).card * 3 := by
    calc
      _ ≤ ∑ x ∈ pivots G, (G.neighborFinset x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ pivots G, 3 := sum_le_sum fun x hx => by
        rw [G.card_neighborFinset_eq_degree,((mem_pivots G).mp hx).2.1]
      _ = _ := by simp
  let W := core G \ (U ∪ r)
  let L := 3*((core G).card+a-1)/4
  have sub : W.image G.numTrianglesAtVertex ⊆ Icc a L := by
    intro t ht'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht'
    obtain ⟨hv,hout⟩ := mem_sdiff.mp hv
    have hr : v ∉ r := fun h => hout (mem_union_right _ h)
    have safe : ∀ x ∈ coreNeighbors G v, G.degree x = 3 →
        coreNeighbors G x ≠ G.neighborFinset x := by
      intro x hx he he'
      obtain ⟨hm',hadj⟩ := mem_filter.mp hx
      exact hout (mem_union_left _ (mem_biUnion.mpr
        ⟨x,(mem_pivots G).mpr ⟨hm',he,he'⟩,(G.mem_neighborFinset ..).mpr hadj.symm⟩))
    have deg : 2*(coreNeighbors G v).card ≤ (core G).card+a+1 := by
      by_contra! hh
      obtain ⟨c,hf,hs⟩ := deletion_double G v hv safe
        (fun S hS => by have := bad S hS; omega)
      exact hd v hv hr c hf hs
    have free : NoEvenOn G (coreNeighbors G v) := by
      intro x p hc hs hp
      obtain ⟨c,hf,hs'⟩ := even_cycle_neighborhood G hv p hc hp hs
        (fun w hw hw' he => (safe w hw hw' he).elim)
      exact hd v hv hr c hf hs'
    have bound := noEven_triangle_cap G v free
    rw [hall v hv hr] at bound
    change 2*G.numTrianglesAtVertex v ≤ _ at bound
    apply mem_Icc.mpr
    exact ⟨ht v hv,by unfold L; omega⟩
  have hc := card_le_card sub
  have hw : W ⊆ core G := sdiff_subset
  rw [card_image_of_injOn (hi.mono hw),Nat.card_Icc] at hc
  have hs : (core G).card ≤ W.card + (U ∪ r).card := card_le_card_sdiff_add_card
  have := card_union_le U r
  unfold L at hc
  omega

theorem petal_pivot_budget (hp : PetalCore G) (hn : 9 ≤ (counts G).card)
    (bad : ∀ S, Feasible G S → 2*S.card < (counts G).card) :
    (counts G).card ≤ 12*(pivots G).card + 5 := by
  obtain ⟨r,hr,y,z,hy,hz,hry,hrz,hyz,hyN,_,_,hfull,_⟩ := hp.petal
  have he := hp.card_eq
  rw [he]
  apply le_trans (b := 12*(pivots G).card + 4*({r} : Finset α).card + 1) _ (by simp)
  refine pivot_budget G {r} 2 (by decide) (by decide) he hp.inj_counts hp.ge_two ?_ ?_ hn bad
  · intro v hv hvr
    apply filter_eq_self.mpr
    intro t ht w hw
    by_cases h : w = v
    · exact h.symm ▸ hv
    obtain ⟨hc,htv⟩ := (mem_trianglesThrough G).mp ht
    have hm := (G.mem_neighborFinset v w).mpr (hc.isClique htv hw (Ne.symm h))
    rw [hfull v hv (by simpa using hvr)] at hm
    exact (mem_filter.mp hm).1
  intro v hv hvr c hf hs
  have hN (w : α) (hw : G.Adj y w) : w = r ∨ w = z := by
    simpa [hyN] using (G.mem_neighborFinset y w).mpr hw
  obtain ⟨A,B,hA,hB,hAB⟩ := petal_augments_double G (by simpa using hvr : v ≠ r)
    hy hz hry.symm hyz hrz.ne hN hf hv hs
  have := bad A hA
  have := bad B hB
  omega

theorem caseII_pivot_budget (hp : CaseIICore G) (hn : 9 ≤ (counts G).card)
    (bad : ∀ S, Feasible G S → 2*S.card < (counts G).card) :
    (counts G).card ≤ 12*(pivots G).card + 1 := by
  have he := hp.card_eq
  rw [he]
  suffices (core G).card+1 ≤ 12*(pivots G).card + 4*(∅ : Finset α).card + 1 by simpa
  refine pivot_budget G ∅ 1 (by decide) (by decide) he hp.inj_counts hp.pos_counts ?_ ?_ hn bad
  · exact fun _ _ _ => filter_eq_self.mpr fun _ ht =>
      triangles_subset_core_of_low_zero G hp.low_zero ht
  intro v _ _ c hf hs
  have := bad _ (hf false)
  have := bad _ (hf true)
  omega

end UniformCert
end WrittenOnTheWallII.GraphConjecture384b
