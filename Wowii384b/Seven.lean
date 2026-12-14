module

public import Wowii384b.SmallCases

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b
open Finset SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

-- Contributions from the ten possible edges on five vertices.
def bit (b : Bool) : ℕ := if b then 1 else 0

set_option maxHeartbeats 4000000 in
private theorem impossible5 : ∀ (ab : Bool) (ac : Bool) (ad : Bool) (ae : Bool) (bc : Bool) (bd : Bool) (be : Bool) (cd : Bool) (ce : Bool) (de : Bool),
    let ta := bit (ab && ac && bc) + bit (ab && ad && bd) + bit (ab && ae && be) + bit (ac && ad && cd) + bit (ac && ae && ce) + bit (ad && ae && de)
    let tb := bit (ab && bc && ac) + bit (ab && bd && ad) + bit (ab && be && ae) + bit (bc && bd && cd) + bit (bc && be && ce) + bit (bd && be && de)
    let tc := bit (ac && bc && ab) + bit (ac && cd && ad) + bit (ac && ce && ae) + bit (bc && cd && bd) + bit (bc && ce && be) + bit (cd && ce && de)
    let td := bit (ad && bd && ab) + bit (ad && cd && ac) + bit (ad && de && ae) + bit (bd && cd && bc) + bit (bd && de && be) + bit (cd && de && ce)
    let te := bit (ae && be && ab) + bit (ae && ce && ac) + bit (ae && de && ad) + bit (be && ce && bc) + bit (be && de && bd) + bit (ce && de && cd)
    ((2 ≤ ta + 1) && (2 ≤ tb + 1) && (2 ≤ tc + 1) && (2 ≤ td + 1) && (2 ≤ te + 1) && ((5 ≤ ta) || (5 ≤ tb) || (5 ≤ tc) || (5 ≤ td) || (5 ≤ te)) &&
      !(ta == tb && tb == tc) &&
      !(ta == tb && tb == td) &&
      !(ta == tb && tb == te) &&
      !(ta == tc && tc == td) &&
      !(ta == tc && tc == te) &&
      !(ta == td && td == te) &&
      !(tb == tc && tc == td) &&
      !(tb == tc && tc == te) &&
      !(tb == td && td == te) &&
      !(tc == td && td == te)) = false := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem impossible6 : ∀ (ab : Bool) (ac : Bool) (ad : Bool) (ae : Bool) (bc : Bool) (bd : Bool) (be : Bool) (cd : Bool) (ce : Bool) (de : Bool),
    let ta := bit (ab && ac && bc) + bit (ab && ad && bd) + bit (ab && ae && be) + bit (ac && ad && cd) + bit (ac && ae && ce) + bit (ad && ae && de) + bit ab + bit ac + bit ad + bit ae
    let tb := bit (ab && bc && ac) + bit (ab && bd && ad) + bit (ab && be && ae) + bit (bc && bd && cd) + bit (bc && be && ce) + bit (bd && be && de) + bit ab + bit bc + bit bd + bit be
    let tc := bit (ac && bc && ab) + bit (ac && cd && ad) + bit (ac && ce && ae) + bit (bc && cd && bd) + bit (bc && ce && be) + bit (cd && ce && de) + bit ac + bit bc + bit cd + bit ce
    let td := bit (ad && bd && ab) + bit (ad && cd && ac) + bit (ad && de && ae) + bit (bd && cd && bc) + bit (bd && de && be) + bit (cd && de && ce) + bit ad + bit bd + bit cd + bit de
    let te := bit (ae && be && ab) + bit (ae && ce && ac) + bit (ae && de && ad) + bit (be && ce && bc) + bit (be && de && bd) + bit (ce && de && cd) + bit ae + bit be + bit ce + bit de
    (ta != tb && ta != tc && ta != td && ta != te && tb != tc && tb != td && tb != te && tc != td && tc != te && td != te) = false := by
  decide +kernel

def inside (x : α) (S : Finset α) : ℕ :=
  ((trianglesThrough G x).filter fun t => t.erase x ⊆ S).card

def edge (x y : α) : Bool := decide (G.Adj x y)

private theorem inside_insert {x y : α} {S : Finset α} (h : y ∉ S) (hx : x ∉ S) (hne : x ≠ y) :
    inside G x (insert y S) = inside G x S +
      ∑ z ∈ S, bit (edge G x y && edge G x z && edge G y z) := by
  let A := (trianglesThrough G x).filter fun t => t.erase x ⊆ insert y S
  let B := S.filter fun z => edge G x y && edge G x z && edge G y z
  have he : A.filter (fun t => y ∉ t) =
      (trianglesThrough G x).filter (fun t => t.erase x ⊆ S) := by
    ext t
    simp only [A, mem_filter, subset_iff, mem_erase, mem_insert]
    grind
  have hc : B.card = (A.filter (fun t => y ∈ t)).card := by
    apply card_bij (fun z _ => {x,y,z})
    · intro z hz
      simp [B,edge] at hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨triangle_mem G hz.2.1.1 hz.2.1.2 hz.2.2,
        by simp only [subset_iff,mem_erase,mem_insert,mem_singleton]; grind⟩, by simp⟩
    · intro z hz w hw heq
      have hz' := (mem_filter.mp hz).1
      have : z ∈ ({x,y,w} : Finset α) := heq ▸ (by simp : z ∈ ({x,y,z} : Finset α))
      simp at this
      grind
    · intro t ht
      obtain ⟨ht,hy⟩ := mem_filter.mp ht
      obtain ⟨ht,hs⟩ := mem_filter.mp ht
      obtain ⟨a,b,ha,hb,hab,rfl⟩ := triangle_shape G ht
      simp only [mem_insert,mem_singleton] at hy
      simp only [subset_iff,mem_erase,mem_insert,mem_singleton] at hs
      rcases hy with rfl | rfl | rfl
      · contradiction
      · exact ⟨b,by simp [B,edge,ha,hb,hab,hs ⟨hb.ne.symm,by simp⟩ |>.resolve_left hab.ne.symm],rfl⟩
      · exact ⟨a,by simp [B,edge,ha,hb,hab.symm,hs ⟨ha.ne.symm,by simp⟩ |>.resolve_left hab.ne],
          by ext; simp; tauto⟩
  have hd := card_filter_add_card_filter_not (s := A) (p := fun t => y ∈ t)
  rw [← hc, he, add_comm] at hd
  unfold inside
  rw [← hd]
  simp [B,bit]

private theorem inside_empty (x : α) : inside G x ∅ = 0 := by
  unfold inside
  exact Nat.eq_zero_of_le_zero (triangle_family_le_choose G (N := ∅) (filter_subset _ _)
    (fun _ ht => (mem_filter.mp ht).2))

omit [Fintype α] [DecidableEq α] in
private theorem edge_comm (x y : α) : edge G x y = edge G y x := by simp [edge,G.adj_comm]

set_option maxHeartbeats 1000000 in
private theorem expand5 (a b c d e : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    : inside G a {b,c,d,e} =
    bit ((edge G a b) && (edge G a c) && (edge G b c)) +
    bit ((edge G a b) && (edge G a d) && (edge G b d)) +
    bit ((edge G a b) && (edge G a e) && (edge G b e)) +
    bit ((edge G a c) && (edge G a d) && (edge G c d)) +
    bit ((edge G a c) && (edge G a e) && (edge G c e)) +
    bit ((edge G a d) && (edge G a e) && (edge G d e)) := by
  simp only [show ∀ x : α, ({x} : Finset α) = insert x ∅ from fun _ => rfl]
  simp (disch := simp <;> grind) only [inside_insert, inside_empty, sum_insert,sum_empty,add_zero,zero_add]
  ac_rfl

set_option maxHeartbeats 1000000 in
private theorem expand6 (a b c d e v : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hav : a ≠ v) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbv : b ≠ v) (hcd : c ≠ d) (hce : c ≠ e) (hcv : c ≠ v) (hde : d ≠ e) (hdv : d ≠ v) (hev : e ≠ v)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) (hvd : G.Adj v d) (hve : G.Adj v e)
    : inside G a {b,c,d,e,v} =
    bit ((edge G a b) && (edge G a c) && (edge G b c)) +
    bit ((edge G a b) && (edge G a d) && (edge G b d)) +
    bit ((edge G a b) && (edge G a e) && (edge G b e)) +
    bit ((edge G a c) && (edge G a d) && (edge G c d)) +
    bit ((edge G a c) && (edge G a e) && (edge G c e)) +
    bit ((edge G a d) && (edge G a e) && (edge G d e)) +
    bit (edge G a b) +
    bit (edge G a c) +
    bit (edge G a d) +
    bit (edge G a e) := by
  simp only [show ∀ x : α, ({x} : Finset α) = insert x ∅ from fun _ => rfl]
  simp (disch := simp <;> grind) only [inside_insert, inside_empty, sum_insert,sum_empty,add_zero,zero_add, show edge G a v = true by simp [edge,hva.symm], show edge G b v = true by simp [edge,hvb.symm], show edge G c v = true by simp [edge,hvc.symm], show edge G d v = true by simp [edge,hvd.symm], show edge G e v = true by simp [edge,hve.symm],Bool.and_true]
  ac_rfl

set_option maxHeartbeats 2000000 in
private theorem exclude5 (H : Finset α) (hm : H.card = 5)
    (hi : Set.InjOn (numTrianglesAtVertex G) ↑H)
    (hl : ∀ x ∈ H, 2 ≤ G.numTrianglesAtVertex x)
    (hb : ∀ x ∈ H, inside G x (H.erase x) ≤ G.numTrianglesAtVertex x ∧
      G.numTrianglesAtVertex x ≤ inside G x (H.erase x) + 1)
    (ht : ∃ x ∈ H, 6 ≤ G.numTrianglesAtVertex x) : False := by
  obtain ⟨a,S,haS,rfl,hS⟩ := card_eq_succ.mp hm
  obtain ⟨b,c,d,e,hbc,hbd,hbe,hcd,hce,hde,rfl⟩ := card_eq_four.mp hS
  simp only [mem_insert,mem_singleton,not_or] at haS
  have haH : a ∈ ({a,b,c,d,e} : Finset α) := by simp
  have hbH : b ∈ ({a,b,c,d,e} : Finset α) := by simp
  have hcH : c ∈ ({a,b,c,d,e} : Finset α) := by simp
  have hdH : d ∈ ({a,b,c,d,e} : Finset α) := by simp
  have heH : e ∈ ({a,b,c,d,e} : Finset α) := by simp
  have ta := expand5 G a b c d e
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have bounda := hb a haH
  rw [show (({a,b,c,d,e} : Finset α).erase a) = {b,c,d,e} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at bounda
  have tb := expand5 G b a c d e
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [edge_comm G b a] at tb
  have boundb := hb b hbH
  rw [show (({a,b,c,d,e} : Finset α).erase b) = {a,c,d,e} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at boundb
  have tc := expand5 G c a b d e
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [edge_comm G c a, edge_comm G c b] at tc
  have boundc := hb c hcH
  rw [show (({a,b,c,d,e} : Finset α).erase c) = {a,b,d,e} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at boundc
  have td := expand5 G d a b c e
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [edge_comm G d a, edge_comm G d b, edge_comm G d c] at td
  have boundd := hb d hdH
  rw [show (({a,b,c,d,e} : Finset α).erase d) = {a,b,c,e} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at boundd
  have te := expand5 G e a b c d
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [edge_comm G e a, edge_comm G e b, edge_comm G e c, edge_comm G e d] at te
  have bounde := hb e heH
  rw [show (({a,b,c,d,e} : Finset α).erase e) = {a,b,c,d} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at bounde
  have bad := impossible5 (edge G a b) (edge G a c) (edge G a d) (edge G a e) (edge G b c) (edge G b d) (edge G b e) (edge G c d) (edge G c e) (edge G d e)
  dsimp only at bad
  rw [← ta, ← tb, ← tc, ← td, ← te] at bad
  apply Bool.false_ne_true
  rw [← bad]
  simp only [Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq,(show ∀ b : Bool, (!b) = true ↔ ¬ b = true by decide),beq_iff_eq]
  have nab : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex b := fun h => (show a ≠ b by grind) (hi haH hbH h)
  have nac : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex c := fun h => (show a ≠ c by grind) (hi haH hcH h)
  have nad : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex d := fun h => (show a ≠ d by grind) (hi haH hdH h)
  have nae : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex e := fun h => (show a ≠ e by grind) (hi haH heH h)
  have nbc : G.numTrianglesAtVertex b ≠ G.numTrianglesAtVertex c := fun h => (show b ≠ c by grind) (hi hbH hcH h)
  have nbd : G.numTrianglesAtVertex b ≠ G.numTrianglesAtVertex d := fun h => (show b ≠ d by grind) (hi hbH hdH h)
  have nbe : G.numTrianglesAtVertex b ≠ G.numTrianglesAtVertex e := fun h => (show b ≠ e by grind) (hi hbH heH h)
  have ncd : G.numTrianglesAtVertex c ≠ G.numTrianglesAtVertex d := fun h => (show c ≠ d by grind) (hi hcH hdH h)
  have nce : G.numTrianglesAtVertex c ≠ G.numTrianglesAtVertex e := fun h => (show c ≠ e by grind) (hi hcH heH h)
  have nde : G.numTrianglesAtVertex d ≠ G.numTrianglesAtVertex e := fun h => (show d ≠ e by grind) (hi hdH heH h)
  simp only [mem_insert,mem_singleton] at ht
  have la := hl a haH
  have lb := hl b hbH
  have lc := hl c hcH
  have ld := hl d hdH
  have le := hl e heH
  rcases ht with ⟨x,hx,ht⟩
  clear ta tb tc td te bad
  repeat' apply And.intro
  all_goals try omega

set_option maxHeartbeats 2000000 in
private theorem exclude6 (H : Finset α) (hm : H.card = 5)
    (hi : Set.InjOn (numTrianglesAtVertex G) ↑H)
    (v : α) (hv : v ∉ H) (ha : ∀ x ∈ H, G.Adj v x)
    (hb : ∀ x ∈ H, inside G x (insert v (H.erase x)) = G.numTrianglesAtVertex x) : False := by
  obtain ⟨a,S,haS,rfl,hS⟩ := card_eq_succ.mp hm
  obtain ⟨b,c,d,e,hbc,hbd,hbe,hcd,hce,hde,rfl⟩ := card_eq_four.mp hS
  simp only [mem_insert,mem_singleton,not_or] at haS
  have haH : a ∈ ({a,b,c,d,e} : Finset α) := by simp
  have hbH : b ∈ ({a,b,c,d,e} : Finset α) := by simp
  have hcH : c ∈ ({a,b,c,d,e} : Finset α) := by simp
  have hdH : d ∈ ({a,b,c,d,e} : Finset α) := by simp
  have heH : e ∈ ({a,b,c,d,e} : Finset α) := by simp
  simp only [mem_insert,mem_singleton,not_or] at hv
  have ta := expand6 G a b c d e v
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (ha a haH) (ha b hbH) (ha c hcH) (ha d hdH) (ha e heH)
  have bounda := hb a haH
  rw [show insert v (({a,b,c,d,e} : Finset α).erase a) = {b,c,d,e,v} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at bounda
  have tb := expand6 G b a c d e v
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (ha b hbH) (ha a haH) (ha c hcH) (ha d hdH) (ha e heH)
  rw [edge_comm G b a] at tb
  have boundb := hb b hbH
  rw [show insert v (({a,b,c,d,e} : Finset α).erase b) = {a,c,d,e,v} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at boundb
  have tc := expand6 G c a b d e v
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (ha c hcH) (ha a haH) (ha b hbH) (ha d hdH) (ha e heH)
  rw [edge_comm G c a, edge_comm G c b] at tc
  have boundc := hb c hcH
  rw [show insert v (({a,b,c,d,e} : Finset α).erase c) = {a,b,d,e,v} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at boundc
  have td := expand6 G d a b c e v
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (ha d hdH) (ha a haH) (ha b hbH) (ha c hcH) (ha e heH)
  rw [edge_comm G d a, edge_comm G d b, edge_comm G d c] at td
  have boundd := hb d hdH
  rw [show insert v (({a,b,c,d,e} : Finset α).erase d) = {a,b,c,e,v} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at boundd
  have te := expand6 G e a b c d v
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (ha e heH) (ha a haH) (ha b hbH) (ha c hcH) (ha d hdH)
  rw [edge_comm G e a, edge_comm G e b, edge_comm G e c, edge_comm G e d] at te
  have bounde := hb e heH
  rw [show insert v (({a,b,c,d,e} : Finset α).erase e) = {a,b,c,d,v} by
    ext; simp only [mem_insert,mem_erase,mem_singleton]; grind] at bounde
  have bad := impossible6 (edge G a b) (edge G a c) (edge G a d) (edge G a e) (edge G b c) (edge G b d) (edge G b e) (edge G c d) (edge G c e) (edge G d e)
  dsimp only at bad
  rw [← ta, ← tb, ← tc, ← td, ← te] at bad
  apply Bool.false_ne_true
  rw [← bad]
  simp only [Bool.and_eq_true, bne_iff_ne]
  have nab : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex b := fun h => (show a ≠ b by grind) (hi haH hbH h)
  have nac : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex c := fun h => (show a ≠ c by grind) (hi haH hcH h)
  have nad : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex d := fun h => (show a ≠ d by grind) (hi haH hdH h)
  have nae : G.numTrianglesAtVertex a ≠ G.numTrianglesAtVertex e := fun h => (show a ≠ e by grind) (hi haH heH h)
  have nbc : G.numTrianglesAtVertex b ≠ G.numTrianglesAtVertex c := fun h => (show b ≠ c by grind) (hi hbH hcH h)
  have nbd : G.numTrianglesAtVertex b ≠ G.numTrianglesAtVertex d := fun h => (show b ≠ d by grind) (hi hbH hdH h)
  have nbe : G.numTrianglesAtVertex b ≠ G.numTrianglesAtVertex e := fun h => (show b ≠ e by grind) (hi hbH heH h)
  have ncd : G.numTrianglesAtVertex c ≠ G.numTrianglesAtVertex d := fun h => (show c ≠ d by grind) (hi hcH hdH h)
  have nce : G.numTrianglesAtVertex c ≠ G.numTrianglesAtVertex e := fun h => (show c ≠ e by grind) (hi hcH heH h)
  have nde : G.numTrianglesAtVertex d ≠ G.numTrianglesAtVertex e := fun h => (show d ≠ e by grind) (hi hdH heH h)
  grind

-- Two different triangles sharing a high-count vertex each supply a
-- representative. Only edges lying in triangles matter for the other two.
private theorem two_attachments {H : Finset α} (hm : H.card = 5)
    (hh : ∀ w, w ∈ H ↔ 2 ≤ G.numTrianglesAtVertex w)
    {x y z : α} {s t : Finset α}
    (hs : s ∈ trianglesThrough G x) (ht : t ∈ trianglesThrough G x)
    (hne : s ≠ t) (hy : y ∈ s) (hz : z ∈ t) (hyH : y ∉ H) (hzH : z ∉ H) :
    ∃ S, Feasible G S ∧ 4 ≤ S.card := by
  obtain ⟨hsc,hxs⟩ := (mem_trianglesThrough G).mp hs
  obtain ⟨htc,hxt⟩ := (mem_trianglesThrough G).mp ht
  have hu {u : α} (h : u ∉ H) : ∀ p ∈ trianglesThrough G u, ∀ q ∈ trianglesThrough G u, p = q := by
    apply card_le_one.mp
    change G.numTrianglesAtVertex u ≤ 1
    rw [hh] at h
    omega
  have hys := (mem_trianglesThrough G).mpr ⟨hsc,hy⟩
  have hzt := (mem_trianglesThrough G).mpr ⟨htc,hz⟩
  have hyt : y ∉ t := fun h => hne (hu hyH s hys t ((mem_trianglesThrough G).mpr ⟨htc,h⟩))
  have hzs : z ∉ s := fun h => hne (hu hzH s ((mem_trianglesThrough G).mpr ⟨hsc,h⟩) t hzt)
  have hyz : y ≠ z := fun e => hyt (e.symm ▸ hz)
  have hst := card_union_add_card_inter s t
  have hpos := card_pos.mpr (show (s ∩ t).Nonempty from ⟨x,mem_inter.mpr ⟨hxs,hxt⟩⟩)
  have hsub : {y,z} ⊆ (s ∪ t) \ H := by simp [insert_subset_iff,hy,hz,hyH,hzH]
  have h2 := card_le_card hsub
  rw [card_pair hyz] at h2
  have h₁ := card_sdiff_add_card_inter (s ∪ t) H
  rw [inter_comm] at h₁
  have h₂ := card_sdiff_add_card_inter H (s ∪ t)
  rw [hsc.card_eq,htc.card_eq] at hst
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (s := H \ (s ∪ t)) (show 2 ≤ _ by omega)
  have hRH : R ⊆ H := hR.trans sdiff_subset
  have hyR : y ∉ R := fun h => hyH (hRH h)
  have hzR : z ∉ R := fun h => hzH (hRH h)
  let S := insert y (insert z R)
  refine ⟨S,?_,by simp [S,hyz,hyR,hzR,hr]⟩
  intro w hw
  simp only [S,mem_insert] at hw
  rcases hw with rfl | rfl | hw
  · obtain ⟨a,b,ha,hb,hab,rfl⟩ := triangle_shape G hys
    refine ⟨a,b,ha,hb,hab.ne,?_,?_⟩ <;>
      simp only [S,mem_insert] <;> grind
  · obtain ⟨a,b,ha,hb,hab,rfl⟩ := triangle_shape G hzt
    refine ⟨a,b,ha,hb,hab.ne,?_,?_⟩ <;>
      simp only [S,mem_insert] <;> grind
  · have hout := (mem_sdiff.mp (hR hw)).2
    let N := G.neighborFinset w \ {y,z}
    have hb := triangles_le_choose G (v := w) (N := N) (by
      intro p hp a ha
      obtain ⟨hc,hw'⟩ := (mem_trianglesThrough G).mp hp
      have hap := mem_of_mem_erase ha
      refine mem_sdiff.mpr ⟨(G.mem_neighborFinset w a).mpr
        (hc.isClique hw' hap (ne_of_mem_erase ha).symm),?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · have e := hu hyH _ hys _ ((mem_trianglesThrough G).mpr ⟨hc,hap⟩)
        exact hout (mem_union_left _ (e.symm ▸ hw'))
      · have e := hu hzH _ hzt _ ((mem_trianglesThrough G).mpr ⟨hc,hap⟩)
        exact hout (mem_union_right _ (e.symm ▸ hw')))
    have h3 : 3 ≤ N.card := by
      have hl := (hh w).mp (hRH hw)
      by_contra! hn
      have hc := Nat.choose_mono 2 (show N.card ≤ 2 by omega)
      change N.card.choose 2 ≤ 1 at hc
      omega
    have hsub' : N ∩ R ⊆ R.erase w := by
      intro a ha
      obtain ⟨hn,hr'⟩ := mem_inter.mp ha
      exact mem_erase.mpr ⟨((G.mem_neighborFinset w a).mp (mem_sdiff.mp hn).1).ne.symm,hr'⟩
    have hl := card_le_card hsub'
    rw [card_erase_of_mem hw,hr] at hl
    have hc := card_sdiff_add_card_inter N R
    obtain ⟨a,ha,b,hb',hab⟩ := one_lt_card.mp (show 1 < (N \ R).card by omega)
    have good {u : α} (h : u ∈ N \ R) : G.Adj w u ∧ u ∉ S := by
      simp [N,S] at h ⊢
      tauto
    exact ⟨a,b,(good ha).1,(good hb').1,hab,(good ha).2,(good hb').2⟩

theorem conjecture384b_of_card_le_seven (h : G.Connected)
    (hn : 2 < Fintype.card α) (hT : (counts G).card ≤ 7) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  classical
  change (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋
  by_contra fail
  obtain ⟨he,hm⟩ := core_order_of_seven_count_obstruction G h hn hT fail
  let H := univ.filter fun x => 2 ≤ G.numTrianglesAtVertex x
  have hh (x : α) : x ∈ H ↔ 2 ≤ G.numTrianglesAtVertex x := by simp [H]
  have hsub : H ⊆ core G := fun x hx => mem_core_of_triangles G ((hh x).mp hx)
  have him : 5 ≤ (H.image (numTrianglesAtVertex G)).card := by
    have hu : counts G ⊆ H.image (numTrianglesAtVertex G) ∪ range 2 := by
      intro k hk
      obtain ⟨x,_,rfl⟩ := mem_image.mp hk
      by_cases hx : x ∈ H
      · exact mem_union_left _ (mem_image_of_mem _ hx)
      · exact mem_union_right _ (mem_range.mpr (lt_of_not_ge (mt (hh x).mpr hx)))
    have hb := (card_le_card hu).trans (card_union_le ..)
    rw [card_range] at hb
    omega
  have hcard := card_le_card hsub
  have hlow := him.trans card_image_le
  by_cases h5 : H.card = 5
  · have hi := injOn_of_card_image_eq (s := H) (f := numTrianglesAtVertex G)
      (le_antisymm card_image_le (by omega))
    have hmax : ∃ x ∈ H, 6 ≤ G.numTrianglesAtVertex x := by
      by_contra! hmax
      have hs : counts G ⊆ range 6 := by
        intro k hk
        obtain ⟨x,_,rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (by by_contra! hx; exact (hmax x ((hh x).mpr (by omega))).not_ge hx)
      have := card_le_card hs
      rw [card_range] at this
      omega
    apply exclude5 G H h5 hi (fun x => (hh x).mp) _ hmax
    intro x hx
    let P := fun s : Finset α => s.erase x ⊆ H.erase x
    have low {s : Finset α} (hs : ¬ P s) : ∃ y ∈ s, y ∉ H := by
      by_contra! h'
      exact hs (fun y hy => mem_erase.mpr ⟨ne_of_mem_erase hy,h' y (mem_of_mem_erase hy)⟩)
    have h1 : ((trianglesThrough G x).filter (fun s => ¬ P s)).card ≤ 1 := by
      apply card_le_one.mpr
      intro s hs t ht
      obtain ⟨hs,hsp⟩ := mem_filter.mp hs
      obtain ⟨ht,htp⟩ := mem_filter.mp ht
      obtain ⟨y,hy,hyH⟩ := low hsp
      obtain ⟨z,hz,hzH⟩ := low htp
      by_contra hne
      obtain ⟨S,hS,h4⟩ := two_attachments G h5 hh hs ht hne hy hz hyH hzH
      exact fail (bound_of_feasible G hS (by omega))
    have hd := card_filter_add_card_filter_not (s := trianglesThrough G x) (p := P)
    change inside G x (H.erase x) + _ = G.numTrianglesAtVertex x at hd
    omega
  have h6 : (core G).card = 6 := by omega
  have hEq := eq_of_subset_of_card_le hsub (by omega)
  have high (x : α) (hx : x ∈ core G) := (hh x).mp (hEq.symm ▸ hx)
  have hz (y : α) (hy : y ∉ core G) : G.numTrianglesAtVertex y = 0 := by
    by_contra! ht
    obtain ⟨S,hS,hc⟩ := extend_core_cut G hy (Nat.pos_of_ne_zero ht) high h (card_pos.mp (by omega))
    exact fail (bound_of_feasible G hS (by omega))
  have hi : Set.InjOn (numTrianglesAtVertex G) ↑(core G) := by
    apply injOn_of_card_image_eq
    apply le_antisymm card_image_le
    have hs : counts G ⊆ insert 0 ((core G).image (numTrianglesAtVertex G)) := by
      intro k hk
      obtain ⟨x,_,rfl⟩ := mem_image.mp hk
      by_cases hx : x ∈ core G
      · exact mem_insert_of_mem (mem_image_of_mem _ hx)
      · simp [hz x hx]
    have := (card_le_card hs).trans (card_insert_le ..)
    omega
  have internal (x : α) (_ : x ∈ core G) (s : Finset α) (hs : s ∈ trianglesThrough G x) :
      s ⊆ core G := by
    intro y hy
    by_contra hout
    have hy' : 0 < (trianglesThrough G y).card :=
      card_pos.mpr ⟨s,(mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp hs).1,hy⟩⟩
    change 0 < G.numTrianglesAtVertex y at hy'
    exact hy'.ne' (hz y hout)
  obtain ⟨v,hv,hN⟩ := core_six_universal G h6 (fun x hx => by have := high x hx; omega) hi internal
  have hm' : ((core G).erase v).card = 5 := by rw [card_erase_of_mem hv,h6]
  have heq : coreNeighbors G v = (core G).erase v := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm,(mem_filter.mp hx).1⟩
  apply exclude6 G ((core G).erase v) hm' (hi.mono (by simp)) v (by simp)
  · intro x hx
    rw [← heq] at hx
    exact (mem_filter.mp hx).2
  · intro x hx
    unfold inside
    rw [filter_true_of_mem]
    · rfl
    · intro s hs a ha
      have ha' := internal x (mem_of_mem_erase hx) s hs (mem_of_mem_erase ha)
      have := ne_of_mem_erase ha
      simp only [mem_insert,mem_erase]
      grind

end WrittenOnTheWallII.GraphConjecture384b
