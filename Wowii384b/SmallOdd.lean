module

public import Wowii384b.JointEarMain
public import Wowii384b.JointEarDispatch
public import Wowii384b.OneResidual

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open Finset SimpleGraph

set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

namespace SmallOdd
def bval (b : Bool) : ℕ := if b then 1 else 0

def inside (x : α) (S : Finset α) : ℕ :=
  ((trianglesThrough G x).filter fun t => t.erase x ⊆ S).card

def edge (x y : α) : Bool := decide (G.Adj x y)

private theorem inside_insert {x y : α} {S : Finset α} (h : y ∉ S) (hx : x ∉ S) (hne : x ≠ y) :
    inside G x (insert y S) = inside G x S +
      ∑ z ∈ S, bval (edge G x y && edge G x z && edge G y z) := by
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
  simp [B,bval]

private theorem inside_empty (x : α) : inside G x ∅ = 0 := by
  unfold inside
  exact Nat.eq_zero_of_le_zero (triangle_family_le_choose G (N := ∅) (filter_subset _ _)
    (fun _ ht => (mem_filter.mp ht).2))

omit [Fintype α] [DecidableEq α] in
private theorem edge_comm (x y : α) : edge G x y = edge G y x := by simp [edge,G.adj_comm]


private theorem impossible : ∀ (xa xb xc xd ya yb yc yd ab ac ad bc bd cd : Bool),
    let tx := bval (xa && ya) + bval (xb && yb) + bval (xc && yc) + bval (xd && yd) + bval (xa && xb && ab) + bval (xa && xc && ac) + bval (xa && xd && ad) + bval (xb && xc && bc) + bval (xb && xd && bd) + bval (xc && xd && cd) + 1
    let ty := bval (ya && xa) + bval (yb && xb) + bval (yc && xc) + bval (yd && xd) + bval (ya && yb && ab) + bval (ya && yc && ac) + bval (ya && yd && ad) + bval (yb && yc && bc) + bval (yb && yd && bd) + bval (yc && yd && cd) + 1
    let ta := bval (xa && ya) + bval (xa && ab && xb) + bval (xa && ac && xc) + bval (xa && ad && xd) + bval (ya && ab && yb) + bval (ya && ac && yc) + bval (ya && ad && yd) + bval (ab && ac && bc) + bval (ab && ad && bd) + bval (ab) + bval (ac && ad && cd) + bval (ac)
    let tb := bval (xb && yb) + bval (xb && ab && xa) + bval (xb && bc && xc) + bval (xb && bd && xd) + bval (yb && ab && ya) + bval (yb && bc && yc) + bval (yb && bd && yd) + bval (ab && bc && ac) + bval (ab && bd && ad) + bval (ab) + bval (bc && bd && cd) + bval (bc)
    let tc := bval (xc && yc) + bval (xc && ac && xa) + bval (xc && bc && xb) + bval (xc && cd && xd) + bval (yc && ac && ya) + bval (yc && bc && yb) + bval (yc && cd && yd) + bval (ac && bc && ab) + bval (ac && cd && ad) + bval (ac) + bval (bc && cd && bd) + bval (bc)
    let td := bval (xd && yd) + bval (xd && ad && xa) + bval (xd && bd && xb) + bval (xd && cd && xc) + bval (yd && ad && ya) + bval (yd && bd && yb) + bval (yd && cd && yc) + bval (ad && bd && ab) + bval (ad && cd && ac) + bval (bd && cd && bc)
    let tp := bval (ab) + bval (ac) + bval (bc)
    ((2 ≤ tx) && (2 ≤ ty) && (2 ≤ ta) && (2 ≤ tb) && (2 ≤ tc) && (2 ≤ td) && (2 ≤ tp) && tx != ty && tx != ta && tx != tb && tx != tc && tx != td && tx != tp && ty != ta && ty != tb && ty != tc && ty != td && ty != tp && ta != tb && ta != tc && ta != td && ta != tp && tb != tc && tb != td && tb != tp && tc != td && tc != tp && td != tp) = false := by decide +kernel


private theorem asInside {v : α} (hv : v ∈ core G) :
    (coreTri G v).card = inside G v ((core G).erase v) := by
  unfold coreTri inside
  congr 1
  ext s
  simp only [mem_filter, subset_iff, mem_erase]
  grind

set_option linter.unusedSimpArgs false in
private theorem exclude (hE : EarCore G) {x y a b c d p e : α}
    (he : lowTri G = {e}) (hNe : G.neighborFinset e = {x,y})
    (hxy : G.Adj x y) (hp : G.neighborFinset p = {a,b,c})
    (hc : core G = {x,y,a,b,c,d,p})

    (nxy : x ≠ y) (nxa : x ≠ a) (nxb : x ≠ b) (nxc : x ≠ c) (nxd : x ≠ d) (nxp : x ≠ p) (nya : y ≠ a) (nyb : y ≠ b) (nyc : y ≠ c) (nyd : y ≠ d) (nyp : y ≠ p) (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nap : a ≠ p) (nbc : b ≠ c) (nbd : b ≠ d) (nbp : b ≠ p) (ncd : c ≠ d) (ncp : c ≠ p) (ndp : d ≠ p) : False := by
  have eq (v : α) (hv : v ∈ core G) : G.numTrianglesAtVertex v = inside G v ((core G).erase v) + (if v = x ∨ v = y then 1 else 0) := by
    have hadj : G.Adj v e ↔ (v = x ∨ v = y) := by
      rw [G.adj_comm, ← G.mem_neighborFinset, hNe]
      simp
    rw [(earCore_counts_and_ears G hE hv).1, asInside G hv, he, filter_singleton]
    by_cases h : v = x ∨ v = y
    · rw [ite_eq_left (hadj.mpr h), ite_eq_left h, card_singleton]
    · rw [ite_eq_right (fun h' => h (hadj.mp h')), ite_eq_right h, card_empty]
  have e₀ : edge G x y = true := by simp [edge,hxy]
  have b₀ : bval false = 0 := rfl
  have ex : edge G x p = false := by simp only [edge, decide_eq_false_iff_not]; rw [G.adj_comm, ← G.mem_neighborFinset, hp]; simp [nxa, nxb, nxc]
  have ey : edge G y p = false := by simp only [edge, decide_eq_false_iff_not]; rw [G.adj_comm, ← G.mem_neighborFinset, hp]; simp [nya, nyb, nyc]
  have ea : edge G a p = true := by simp only [edge, decide_eq_true_eq]; rw [G.adj_comm, ← G.mem_neighborFinset, hp]; simp [nab, nac]
  have eb : edge G b p = true := by simp only [edge, decide_eq_true_eq]; rw [G.adj_comm, ← G.mem_neighborFinset, hp]; simp [Ne.symm nab, nbc]
  have ec : edge G c p = true := by simp only [edge, decide_eq_true_eq]; rw [G.adj_comm, ← G.mem_neighborFinset, hp]; simp [Ne.symm nac, Ne.symm nbc]
  have ed : edge G d p = false := by simp only [edge, decide_eq_false_iff_not]; rw [G.adj_comm, ← G.mem_neighborFinset, hp]; simp [Ne.symm nad, Ne.symm nbd, Ne.symm ncd]
  have ryx := edge_comm G y x
  have rax := edge_comm G a x
  have rbx := edge_comm G b x
  have rcx := edge_comm G c x
  have rdx := edge_comm G d x
  have rpx := edge_comm G p x
  have ray := edge_comm G a y
  have rby := edge_comm G b y
  have rcy := edge_comm G c y
  have rdy := edge_comm G d y
  have rpy := edge_comm G p y
  have rba := edge_comm G b a
  have rca := edge_comm G c a
  have rda := edge_comm G d a
  have rpa := edge_comm G p a
  have rcb := edge_comm G c b
  have rdb := edge_comm G d b
  have rpb := edge_comm G p b
  have rdc := edge_comm G d c
  have rpc := edge_comm G p c
  have rpd := edge_comm G p d
  have mx : x ∈ core G := by rw [hc]; simp
  have tx := eq x mx
  rw [show (core G).erase x = {y,a,b,c,d,p} by
    rw [hc]; ext; simp only [mem_erase, mem_insert, mem_singleton]; grind] at tx
  simp only [show ∀ z : α, ({z} : Finset α) = insert z ∅ from fun _ => rfl] at tx
  simp (disch := simp [nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp]) only [inside_insert, inside_empty, sum_insert, sum_empty, add_zero, zero_add] at tx
  simp only [e₀, ex, ey, ea, eb, ec, ed, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, b₀, add_zero, zero_add, nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp, or_true, true_or, or_false, ite_true, ite_false] at tx
  have my : y ∈ core G := by rw [hc]; simp
  have ty := eq y my
  rw [show (core G).erase y = {x,a,b,c,d,p} by
    rw [hc]; ext; simp only [mem_erase, mem_insert, mem_singleton]; grind] at ty
  simp only [show ∀ z : α, ({z} : Finset α) = insert z ∅ from fun _ => rfl] at ty
  simp (disch := simp [nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp]) only [inside_insert, inside_empty, sum_insert, sum_empty, add_zero, zero_add] at ty
  simp only [ryx, e₀, ex, ey, ea, eb, ec, ed, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, b₀, add_zero, zero_add, nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp, or_true, true_or, or_false, ite_true, ite_false] at ty
  have ma : a ∈ core G := by rw [hc]; simp
  have ta := eq a ma
  rw [show (core G).erase a = {x,y,b,c,d,p} by
    rw [hc]; ext; simp only [mem_erase, mem_insert, mem_singleton]; grind] at ta
  simp only [show ∀ z : α, ({z} : Finset α) = insert z ∅ from fun _ => rfl] at ta
  simp (disch := simp [nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp]) only [inside_insert, inside_empty, sum_insert, sum_empty, add_zero, zero_add] at ta
  simp only [rax, ray, e₀, ex, ey, ea, eb, ec, ed, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, b₀, add_zero, zero_add, nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp, or_true, true_or, or_false, ite_true, ite_false] at ta
  have mb : b ∈ core G := by rw [hc]; simp
  have tb := eq b mb
  rw [show (core G).erase b = {x,y,a,c,d,p} by
    rw [hc]; ext; simp only [mem_erase, mem_insert, mem_singleton]; grind] at tb
  simp only [show ∀ z : α, ({z} : Finset α) = insert z ∅ from fun _ => rfl] at tb
  simp (disch := simp [nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp]) only [inside_insert, inside_empty, sum_insert, sum_empty, add_zero, zero_add] at tb
  simp only [rbx, rby, rba, e₀, ex, ey, ea, eb, ec, ed, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, b₀, add_zero, zero_add, nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp, or_true, true_or, or_false, ite_true, ite_false] at tb
  have mc : c ∈ core G := by rw [hc]; simp
  have tc := eq c mc
  rw [show (core G).erase c = {x,y,a,b,d,p} by
    rw [hc]; ext; simp only [mem_erase, mem_insert, mem_singleton]; grind] at tc
  simp only [show ∀ z : α, ({z} : Finset α) = insert z ∅ from fun _ => rfl] at tc
  simp (disch := simp [nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp]) only [inside_insert, inside_empty, sum_insert, sum_empty, add_zero, zero_add] at tc
  simp only [rcx, rcy, rca, rcb, e₀, ex, ey, ea, eb, ec, ed, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, b₀, add_zero, zero_add, nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp, or_true, true_or, or_false, ite_true, ite_false] at tc
  have md : d ∈ core G := by rw [hc]; simp
  have td := eq d md
  rw [show (core G).erase d = {x,y,a,b,c,p} by
    rw [hc]; ext; simp only [mem_erase, mem_insert, mem_singleton]; grind] at td
  simp only [show ∀ z : α, ({z} : Finset α) = insert z ∅ from fun _ => rfl] at td
  simp (disch := simp [nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp]) only [inside_insert, inside_empty, sum_insert, sum_empty, add_zero, zero_add] at td
  simp only [rdx, rdy, rda, rdb, rdc, e₀, ex, ey, ea, eb, ec, ed, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, b₀, add_zero, zero_add, nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp, or_true, true_or, or_false, ite_true, ite_false] at td
  have mp : p ∈ core G := by rw [hc]; simp
  have tp := eq p mp
  rw [show (core G).erase p = {x,y,a,b,c,d} by
    rw [hc]; ext; simp only [mem_erase, mem_insert, mem_singleton]; grind] at tp
  simp only [show ∀ z : α, ({z} : Finset α) = insert z ∅ from fun _ => rfl] at tp
  simp (disch := simp [nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp]) only [inside_insert, inside_empty, sum_insert, sum_empty, add_zero, zero_add] at tp
  simp only [rpx, rpy, rpa, rpb, rpc, rpd, e₀, ex, ey, ea, eb, ec, ed, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, b₀, add_zero, zero_add, nxy, Ne.symm nxy, nxa, Ne.symm nxa, nxb, Ne.symm nxb, nxc, Ne.symm nxc, nxd, Ne.symm nxd, nxp, Ne.symm nxp, nya, Ne.symm nya, nyb, Ne.symm nyb, nyc, Ne.symm nyc, nyd, Ne.symm nyd, nyp, Ne.symm nyp, nab, Ne.symm nab, nac, Ne.symm nac, nad, Ne.symm nad, nap, Ne.symm nap, nbc, Ne.symm nbc, nbd, Ne.symm nbd, nbp, Ne.symm nbp, ncd, Ne.symm ncd, ncp, Ne.symm ncp, ndp, Ne.symm ndp, or_true, true_or, or_false, ite_true, ite_false] at tp
  have bad := impossible (edge G x a) (edge G x b) (edge G x c) (edge G x d) (edge G y a) (edge G y b) (edge G y c) (edge G y d) (edge G a b) (edge G a c) (edge G a d) (edge G b c) (edge G b d) (edge G c d)
  dsimp only at bad
  simp only [add_comm, add_left_comm, add_assoc] at bad tx ty ta tb tc td tp
  rw [← tx, ← ty, ← ta, ← tb, ← tc, ← td, ← tp] at bad
  apply Bool.false_ne_true
  rw [← bad]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]
  exact ⟨hE.ge_two _ mx,
    hE.ge_two _ my,
    hE.ge_two _ ma,
    hE.ge_two _ mb,
    hE.ge_two _ mc,
    hE.ge_two _ md,
    hE.ge_two _ mp,
    fun h => nxy (hE.inj_counts mx my h),
    fun h => nxa (hE.inj_counts mx ma h),
    fun h => nxb (hE.inj_counts mx mb h),
    fun h => nxc (hE.inj_counts mx mc h),
    fun h => nxd (hE.inj_counts mx md h),
    fun h => nxp (hE.inj_counts mx mp h),
    fun h => nya (hE.inj_counts my ma h),
    fun h => nyb (hE.inj_counts my mb h),
    fun h => nyc (hE.inj_counts my mc h),
    fun h => nyd (hE.inj_counts my md h),
    fun h => nyp (hE.inj_counts my mp h),
    fun h => nab (hE.inj_counts ma mb h),
    fun h => nac (hE.inj_counts ma mc h),
    fun h => nad (hE.inj_counts ma md h),
    fun h => nap (hE.inj_counts ma mp h),
    fun h => nbc (hE.inj_counts mb mc h),
    fun h => nbd (hE.inj_counts mb md h),
    fun h => nbp (hE.inj_counts mb mp h),
    fun h => ncd (hE.inj_counts mc md h),
    fun h => ncp (hE.inj_counts mc mp h),
    fun h => ndp (hE.inj_counts md mp h)⟩

private theorem no_disjoint (hE : EarCore G) (hh : (counts G).card = 9)
    {x y p e : α} (he : lowTri G = {e}) (hne : G.neighborFinset e = {x,y})
    (hx : x ∈ core G) (hy : y ∈ core G) (hxy : G.Adj x y)
    (hp : p ∈ core G) (hn : G.neighborFinset p = coreNeighbors G p)
    (hd : (G.neighborFinset p).card = 3)
    (hpx : p ≠ x) (hpy : p ≠ y) (nx : ¬ G.Adj x p) (ny : ¬ G.Adj y p) : False := by
  obtain ⟨a,b,c,nab,nac,nbc,hN⟩ := card_eq_three.mp hd
  have sub : ({a,b,c} : Finset α) ⊆ core G := by
    rw [← hN,hn]
    exact filter_subset _ _
  have npx : x ∉ ({a,b,c} : Finset α) := by rw [← hN,G.mem_neighborFinset]; exact fun h => nx h.symm
  have npy : y ∉ ({a,b,c} : Finset α) := by rw [← hN,G.mem_neighborFinset]; exact fun h => ny h.symm
  have npp : p ∉ ({a,b,c} : Finset α) := by rw [← hN,G.mem_neighborFinset]; simp
  have nxy := hxy.ne
  let T : Finset α := {x,y,p,a,b,c}
  have hT : T ⊆ core G := insert_subset hx (insert_subset hy (insert_subset hp sub))
  simp only [mem_insert, mem_singleton, not_or] at npx npy npp
  have tcard : T.card = 6 := by
    simp [T,nxy,Ne.symm hpx,Ne.symm hpy,npx,npy,npp,nab,nac,nbc]
  have hdiff : (core G \ T).card = 1 := by
    rw [card_sdiff_of_subset hT]
    have := hE.card_eq
    omega
  obtain ⟨d,hd⟩ := card_eq_one.mp hdiff
  have nd : d ∉ T := (mem_sdiff.mp (hd.symm ▸ mem_singleton_self d : d ∈ core G \ T)).2
  have hc : core G = {x,y,a,b,c,d,p} := by
    have h := sdiff_union_of_subset hT
    rw [hd] at h
    rw [← h]
    ext
    simp only [T,mem_insert,mem_union,mem_singleton]
    tauto
  simp only [T,mem_insert,mem_singleton,not_or] at nd
  exact exclude G hE he hne hxy hN hc
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)

def disjointSpec (s : JSpec) : Bool :=
  s.degree == 3 && !s.pivots.isEmpty &&
  (List.range s.types.length).all (fun a => !(bit (s.tyOf a) 3 && bit (s.tyOf a) 0))

private theorem exclude_spec {s : JSpec} (D : JointData G s) (hE : EarCore G)
    (hh : (counts G).card = 9) (hs : disjointSpec s = true) : False := by
  simp only [disjointSpec,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.all_eq_true] at hs
  have hd : 0 < D.piv.length := by
    have hl := congrArg List.length D.piv_counts
    rw [List.length_map] at hl
    rw [hl]
    exact List.length_pos_iff.mpr (by intro he; have := hs.1.2; simp [he] at this)
  let p := D.piv[0]
  have hp : p ∈ D.piv := List.getElem_mem hd
  have hP := List.mem_toFinset.mpr hp
  have aux (v : α) (hv : v ∈ core G) (he : G.Adj D.e₁ v) (heq : v = D.x ∨ v = D.y) :
      p ≠ v ∧ ¬ G.Adj v p := by
    have hn : v ∉ D.piv := by
      intro h
      have hu := D.piv_set.unsup v (List.mem_toFinset.mpr h)
      have hh' : D.e₁ ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr he.symm
      rw [hu] at hh'
      have hlow : D.e₁ ∈ lowTri G := by rw [D.ear_one]; exact mem_singleton_self _
      exact ((mem_lowTri G).mp hlow).1 (mem_filter.mp hh').1
    obtain ⟨i,hi,hv'⟩ := (D.groups_cover v).mp ⟨hv,hn⟩
    have aux' := hs.2 i (List.mem_range.mpr (D.groups_len ▸ hi))
    have hb := (D.mask_end i hi v hv').mp heq
    refine ⟨fun h => hn (h ▸ hp), fun h => ?_⟩
    have hb' := (D.mask_piv i hi v hv' 0 hd).mp h
    simp [hb,hb'] at aux'
  have hx := aux D.x D.hx D.he₁x (Or.inl rfl)
  have hy := aux D.y D.hy D.he₁y (Or.inr rfl)
  exact no_disjoint G hE hh D.ear_one D.hNe₁ D.hx D.hy D.hxy (D.piv_set.core hP)
    (D.piv_set.unsup p hP) ((D.piv_deg p hp).trans hs.1.1) hx.1 hy.1 hx.2 hy.2

def certs9_0 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [2], [0, 1, 8], [1, 3, 2], 0, false⟩,
    ⟨[([0, 0, 2], 72607767), ([0, 1, 0], 22518961), ([0, 2, 0], 28744963), ([1, 0, 0], 73600461)], [3166198, 319171, (-3485374), 10437488, 3485372, (-631443), 6970744, 0], [124198923, 124198923, 151206517, 222315816, 222315816, 223182841]⟩),
  (⟨9, 0, 3, [2], [0, 1, 8], [1, 3, 2], 1, false⟩,
    ⟨[([0, 0, 2], 67089255), ([0, 1, 0], 10166891), ([0, 2, 0], 46962259), ([1, 0, 0], 61523295)], [(-4222562), 8213850, (-3991327), 8555874, (-4742758), 259318, 19343864, 52150093], [156710596, 157482589, 166618169, 210450010, 210450010, 232884222]⟩),
  (⟨9, 0, 3, [2], [0, 1, 8, 9], [2, 2, 1, 1], 0, false⟩,
    ⟨[([0, 0, 1, 1], 35296950), ([0, 1, 0, 0], 18127604), ([0, 1, 1, 1], 21889019), ([0, 2, 0, 0], 42601040), ([1, 0, 0, 0], 21034382)], [(-1423508), 1685061, (-404663), 143100, (-4026485), (-2236463), (-3045252), (-2568070), 32888, (-547765), 4548737, 0], [73857348, 73857348, 111189863, 129101035, 129101035, 136250730]⟩),
  (⟨9, 0, 3, [2], [0, 1, 8, 9], [2, 2, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1], 36026628), ([0, 1, 0, 0], 3951623), ([0, 1, 1, 1], 29315044), ([0, 2, 0, 0], 58013426), ([1, 0, 0, 0], 19713306)], [(-9233477), 4344437, 4821965, 67042, (-5820567), (-9784317), (-10690525), (-2198016), (-1268483), 4754915, 9528863, 20051937], [68572126, 68892669, 109280896, 131372626, 131372626, 132833807]⟩),
  (⟨9, 0, 3, [2], [0, 1, 8, 9], [2, 2, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1], 21602820), ([0, 1, 1, 1], 54745060), ([0, 2, 0, 0], 43775748), ([1, 0, 0, 0], 12565656)], [(-15829321), 452488, 12499981, 2876713, (-15922150), (-11761076), (-14071289), (-13921670), (-15298177), 9623243, 12846148, 16809923], [70274248, 70274248, 90082740, 118069044, 118172625, 118447433]⟩),
  (⟨9, 0, 3, [2], [0, 1, 8, 9], [2, 2, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1], 38564318), ([0, 1, 1, 1], 44427583), ([0, 2, 0, 0], 46709908), ([1, 0, 0, 0], 12935304)], [(-8061855), 2926364, 3940736, 1194677, (-17260205), (-4833475), (-9016730), (-16422690), (-4796969), 2746043, 11740145, (-12885255)], [75057527, 75057527, 75293641, 104010846, 105356935, 105489150]⟩),
  (⟨9, 0, 3, [2], [0, 1, 9], [3, 1, 2], 1, false⟩,
    ⟨[([0, 0, 2], 43307520), ([0, 1, 0], 54265356), ([0, 1, 2], 59061948), ([1, 0, 0], 23970002), ([1, 0, 2], 23818390)], [(-6480170), 2827555, 3652610, (-12393221), (-17118358), (-3747613), 13055334, 0], [70706979, 70706979, 176804611, 192680115, 192680115, 193922969]⟩),
  (⟨9, 0, 3, [2], [0, 1, 9], [3, 1, 2], 2, false⟩,
    ⟨[([0, 0, 2], 43516569), ([0, 1, 0], 23516643), ([0, 1, 2], 87063297), ([1, 0, 0], 18365156), ([1, 0, 2], 30269341)], [(-8322227), 1670377, 6651834, (-3744774), (-19356741), (-5088887), 15081482, 1266381], [116178237, 116178237, 139058909, 139872537, 141604446, 158415650]⟩)]

private theorem certs9_0_ok : certs9_0.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_1 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [2], [0, 1, 9], [3, 1, 2], 3, false⟩,
    ⟨[([0, 0, 2], 49716756), ([0, 1, 0], 29314029), ([0, 1, 2], 81376920), ([1, 0, 0], 18252825), ([1, 0, 2], 28277940)], [(-6438450), 1805247, 4633187, (-3456973), (-17251607), (-4805734), 13049421, (-7516525)], [110024410, 110024410, 135734394, 135734394, 153509933, 153509933]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8], [1, 3, 2], 0, false⟩,
    ⟨[([0, 0, 2], 71064960), ([0, 1, 0], 20657460), ([0, 2, 0], 31017440), ([1, 0, 0], 73910340)], [4018116, 2256628, (-6274751), 11357714, 6274745, (-352519), 4513258, 0], [128797527, 137418323, 146168130, 216880571, 216880571, 216880571]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8], [1, 3, 2], 0, true⟩,
    ⟨[([0, 0, 2], 74534853), ([0, 1, 0], 20241064), ([0, 2, 0], 32126898), ([1, 0, 0], 68361261)], [3668133, 1179826, (-4847972), 9824580, 8516101, 17142, 2359655, 0], [131980566, 137044843, 137044843, 211596838, 211596838, 211596838]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8], [1, 3, 2], 3, false⟩,
    ⟨[([0, 0, 2], 61794357), ([0, 1, 0], 20637402), ([0, 2, 0], 51864273), ([1, 0, 0], 20700618)], [2430508, 18333850, (-20764438), 20065868, 28193755, (-12437591), 36667726, (-26887979)], [185443129, 185443129, 185443129, 193485230, 193485230, 194839575]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8, 9], [2, 2, 1, 1], 0, false⟩,
    ⟨[([0, 0, 1, 1], 34747552), ([0, 1, 0, 0], 15372114), ([0, 1, 1, 1], 22487248), ([0, 2, 0, 0], 40971162), ([1, 0, 0, 0], 24281281)], [(-3437458), 889627, 1173287, 1374530, (-5477300), (-7134687), (-6364558), (-2762917), (-1859444), (-201252), 4528326, 0], [63803971, 64418913, 110452330, 140210911, 140210911, 140210911]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8, 9], [2, 2, 1, 1], 0, true⟩,
    ⟨[([0, 0, 1, 1], 30253792), ([0, 1, 0, 0], 8275569), ([0, 1, 1, 1], 29781803), ([0, 2, 0, 0], 45860994), ([1, 0, 0, 0], 23885235)], [(-1040936), 116018, 348984, 575921, (-1621974), (-6403567), (-5103653), (-697972), (-1035832), (-226946), 1383898, 0], [60699642, 94218916, 94736149, 120928582, 120928582, 121173564]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8, 9], [2, 2, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1], 42085634), ([0, 1, 0, 0], 5920443), ([0, 1, 1, 1], 35909834), ([0, 2, 0, 0], 48224502), ([1, 0, 0, 0], 13014655)], [(-16185593), 263335, 12059554, 3862645, (-3319721), (-15899493), (-12724388), 383961, (-7461992), 8196888, 8252016, 15641383], [49170590, 81319642, 108468056, 125581006, 125581006, 125581006]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8, 9], [2, 2, 1, 1], 1, true⟩,
    ⟨[([0, 0, 1, 1], 37509678), ([0, 1, 0, 0], 2381388), ([0, 1, 1, 1], 40689898), ([0, 2, 0, 0], 48633014), ([1, 0, 0, 0], 13857368)], [(-13195945), (-1766634), 11232602, 3729926, (-4866984), (-13170356), (-11708523), 2618732, (-9226522), 7502657, 3926646, 16047098], [45762983, 91994764, 93912541, 114831282, 114831282, 114831282]⟩)]

private theorem certs9_1_ok : certs9_1.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_2 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [3], [0, 1, 8, 9], [2, 2, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1], 51449130), ([0, 1, 0, 0], 5430514), ([0, 1, 1, 1], 39681368), ([0, 2, 0, 0], 41923406), ([1, 0, 0, 0], 8201850)], [(-18060786), (-3497844), 15955583, 5602993, (-2480790), (-18532881), (-5461334), (-97324), (-14703852), 10352581, 4210339, 10734017], [79287246, 79287246, 97010092, 102266928, 107728262, 107728262]⟩),
  (⟨9, 0, 3, [3], [0, 1, 8, 9], [2, 2, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1], 52361198), ([0, 1, 0, 0], 15086423), ([0, 1, 1, 1], 28687934), ([0, 2, 0, 0], 45377642), ([1, 0, 0, 0], 7356223)], [(-6114132), 583265, 4197476, 1333339, 6606767, (-8749753), (-204998), (-1018339), (-2083429), 2864128, 3833242, (-803928)], [100471022, 100471022, 100471022, 100565487, 100754746, 100770485]⟩),
  (⟨9, 0, 3, [3], [0, 1, 9], [3, 1, 2], 1, false⟩,
    ⟨[([0, 0, 2], 49552278), ([0, 1, 0], 63799164), ([0, 1, 2], 63799173), ([1, 0, 0], 21266391), ([1, 0, 2], 19683404)], [(-2374484), (-2374484), 4748965, 4748965, (-14036133), (-9497933), 4748965, 0], [91504329, 91504329, 165379298, 179415431, 179415431, 179415431]⟩),
  (⟨9, 0, 3, [3], [0, 1, 9], [3, 1, 2], 1, true⟩,
    ⟨[([0, 0, 2], 47038557), ([0, 1, 0], 64713243), ([0, 1, 2], 64713255), ([1, 0, 0], 21571085), ([1, 0, 2], 19607230)], [(-2945784), (-2945784), 5891566, 5891566, (-11783133), (-11783133), 5891566, 0], [158884329, 95090364, 95090364, 182450595, 182450595, 182450595]⟩),
  (⟨9, 0, 3, [3], [0, 1, 9], [3, 1, 2], 2, false⟩,
    ⟨[([0, 0, 2], 49658355), ([0, 1, 0], 36188067), ([0, 1, 2], 80644545), ([1, 0, 0], 16767076), ([1, 0, 2], 27735935)], [(-5875538), (-1104084), 6979604, 7533678, (-15939325), (-9187772), 11751058, 2245040], [121835230, 121835230, 142098112, 142098112, 157600484, 157600484]⟩),
  (⟨9, 0, 3, [3], [0, 1, 9], [3, 1, 2], 3, false⟩,
    ⟨[([0, 0, 2], 51182163), ([0, 1, 0], 37345830), ([0, 1, 2], 78540123), ([1, 0, 0], 16928101), ([1, 0, 2], 27382527)], [(-5530968), (-641159), 6172107, 5899906, (-15741838), (-7454421), 11061921, (-6172121)], [117932277, 117932277, 139622341, 139622341, 155364179, 155364179]⟩),
  (⟨9, 0, 3, [2, 3], [2, 3, 9], [2, 1, 2], 1, false⟩,
    ⟨[([0, 0, 2], 100000000)], [(-2144727), (-1072364), 3217087, 0, (-10723630), (-5122303), 6194663, (-6434178), 0], [30859010, 30859010, 42175976, 42175976, 42175976]⟩),
  (⟨9, 0, 3, [2, 3], [2, 3, 9], [2, 1, 2], 2, false⟩,
    ⟨[([0, 0, 2], 100000000)], [(-2447612), (-1223807), 3671416, 0, (-11410980), (-5843337), 7067140, (-7342835), (-1223807)], [23649033, 33560516, 35060013, 46470993, 46470993]⟩)]

private theorem certs9_2_ok : certs9_2.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_3 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [2, 3], [2, 3, 9], [2, 1, 2], 3, false⟩,
    ⟨[([0, 0, 2], 100000000)], [(-2243722), (-1121861), 3365580, 0, (-11031628), (-5235349), 6357208, (-6731163), (-2243722)], [31786044, 31786044, 32346973, 43378601, 43378601]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 9, 10], [1, 1, 1, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1, 1], 100000000)], [(-7205392), (-7205392), 3418711, 5609573, 5382472, 0, (-4918705), (-6417101), (-10453615), (-10624105), (-10372791), (-12587867), (-2190873), (-1963771), 227097, 5953317, 3191607, 3418711], [24353651, 24353651, 25643414, 36515436, 36515436]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 9, 10], [1, 1, 1, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1, 1], 100000000)], [(-7355631), (-7355631), 4039663, 5465401, 5206159, 0, (-5852672), (-5989249), (-9882721), (-11395298), (-9939078), (-12561793), (-1425745), (-1166502), 259238, 6635742, 3780423, (-3315961)], [23723341, 23723341, 23723341, 36118783, 36118783]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 9, 10], [1, 1, 1, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1, 1], 100000000)], [(-6470473), (-6470473), 4325393, 4454244, 4161273, 0, (-5580098), (-5030721), (-8817495), (-10795870), (-8353715), (-10631748), (-128860), 164114, 292967, 6449524, 4032422, (-9763264)], [19679310, 19679310, 19907621, 31159555, 31159555]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 9, 11], [1, 2, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1], 93455068), ([0, 1, 1, 1], 53272466)], [(-4363295), (-8726588), 5617005, 7472869, 0, (-7836249), (-2542231), (-19960603), (-23672329), (-1855866), 14741768, (-2507431), 0], [58424113, 58424113, 66400299, 66400299, 81002130]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 9, 11], [1, 2, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1], 93085274), ([0, 1, 1, 1], 53457363)], [(-4609825), (-9219646), 6405680, 7423779, 0, (-10051686), (-2466446), (-18424890), (-24067208), (-1018103), 17127946, (-3591723), (-4609825)], [49695155, 59365303, 66520798, 66520798, 86115190]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 9, 11], [1, 2, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1], 93791498), ([0, 1, 1, 1], 53104251)], [(-4139004), (-8278007), 5581619, 6835386, 0, (-7826106), (-2337249), (-18849914), (-21948782), (-1253769), 14302354, (-2885237), (-8278007)], [56330032, 56330032, 59608578, 60518599, 77158202]⟩),
  (⟨9, 0, 3, [2, 3], [1, 3, 10], [2, 1, 2], 1, false⟩,
    ⟨[([0, 0, 2], 100000000)], [(-2699157), (-1349579), 4048732, 0, (-13147499), (-6747889), (-5398312), 5398310, 0], [34740740, 34740740, 47888239, 47888239, 47888239]⟩)]

private theorem certs9_3_ok : certs9_3.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_4 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [2, 3], [1, 3, 10], [2, 1, 2], 2, false⟩,
    ⟨[([0, 0, 2], 100000000)], [(-3202843), (-1601422), 4804262, 0, (-14282946), (-8007107), (-6405685), 6405683, (-1601422)], [25622735, 39905681, 39905681, 53818473, 53818473]⟩),
  (⟨9, 0, 3, [2, 3], [1, 3, 10], [2, 1, 2], 3, false⟩,
    ⟨[([0, 0, 2], 100000000)], [(-2852904), (-1426453), 4279354, 0, (-13430876), (-7132259), (-5705807), 5705805, (-2852904)], [36254099, 36254099, 36254099, 49684975, 49684975]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 10, 11], [2, 1, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1], 92934442), ([1, 0, 1, 1], 53532779)], [(-9420751), (-4710377), 7220557, 6910563, 0, (-20806534), (-19590393), (-11930935), (-11620941), 309992, 748892, 18841497, 0], [76243791, 76243791, 76243791, 76243791, 96583076]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 10, 11], [2, 1, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1], 92034542), ([1, 0, 1, 1], 53982729)], [(-10620620), (-5467175), 8524147, 7563641, 313729, (-19942845), (-21198641), (-13991324), (-13030819), 960503, 271131, 21241233, (-5153445)], [65958440, 83586195, 83586195, 83586195, 89957711]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 10, 11], [2, 1, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1], 93377006), ([1, 0, 1, 1], 53311497)], [(-8830667), (-4415334), 6870309, 6375685, 0, (-19512783), (-18775243), (-11285645), (-10791020), 494623, 1113910, 17661328, (-8830667)], [71883891, 71883891, 71883891, 71883891, 91773044]⟩),
  (⟨9, 0, 3, [2, 3], [2, 3, 8, 9], [1, 2, 1, 1], 1, false⟩,
    ⟨[([0, 2, 0, 0], 100000000)], [(-2316905), 6950709, (-2316905), (-2316905), (-11584517), 0, 0, 9544257, 8524128, 0, 10841032, 9267612, 5187096], [47911482, 57455739, 57455739, 67276642, 82007995]⟩),
  (⟨9, 0, 3, [2, 3], [2, 3, 8, 9], [1, 2, 1, 1], 2, false⟩,
    ⟨[([0, 2, 0, 0], 100000000)], [(-2340951), 7022848, (-2340951), (-2340951), (-11704749), 0, 0, 9739064, 8756222, 0, 11097172, 9363797, 3091482], [48552363, 58291427, 58291427, 68405757, 81236303]⟩),
  (⟨9, 0, 3, [2, 3], [2, 3, 8, 9], [1, 2, 1, 1], 3, false⟩,
    ⟨[([0, 2, 0, 0], 100000000)], [(-2241835), 6725502, (-2241835), (-2241835), (-11209172), 0, 0, 9536691, 8700451, 0, 10942285, 8967335, (-1672480)], [46811629, 56348320, 56348320, 66454365, 74318576]⟩)]

private theorem certs9_4_ok : certs9_4.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_5 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [2, 3], [1, 3, 8, 10], [1, 2, 1, 1], 1, false⟩,
    ⟨[([0, 2, 0, 0], 100000000)], [(-1296775), 7435900, (-3244545), (-2894587), (-8617639), 1947767, 1597811, 10292875, 13225071, (-349958), 13459989, 9082632, 11292875], [18384028, 73871974, 73871974, 74363852, 87572682]⟩),
  (⟨9, 0, 3, [2, 3], [1, 3, 8, 10], [1, 2, 1, 1], 2, false⟩,
    ⟨[([0, 2, 0, 0], 100000000)], [(-1358109), 10629926, (-6542318), (-2729560), (-8161992), 5184151, 1371447, (-501175), 16089041, (-3812758), 16075700, 15800759, 11069286], [24180483, 84964296, 84964296, 98633877, 99135187]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 8, 11], [1, 1, 1, 1, 1], 0, false⟩,
    ⟨[([0, 0, 1, 1, 1], 100000000)], [(-2724288), (-2724288), 1929068, (-587210), 4106711, 0, (-4653357), (-2137078), (-5073125), (-4653357), (-2137078), (-6831000), (-2137078), (-2177644), (-4693922), 10313688, 6622990, 0], [1130102, 41368945, 41368945, 41368945, 56755758]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 8, 11], [1, 1, 1, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1, 1], 100000000)], [(-6439904), (-6439904), 4052812, 3699254, 5127726, 0, (-6636801), (-10139161), (-3712925), (-10492716), (-10139161), (-11567631), (-574245), (-1074918), (-1428472), 6650463, 5481284, 3125013], [23123349, 23123349, 33634409, 36811778, 46921673]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 8, 11], [1, 1, 1, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1, 1], 100000000)], [(-7201314), (-7201314), 4646983, 4989703, 4765922, 0, (-6758520), (-10058277), (-3656835), (-11848299), (-12191018), (-11967237), (-342722), (-118941), 223778, 5425639, 4423201, (-2554326)], [17747221, 27751334, 27751334, 30900363, 39935493]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 8, 11], [1, 1, 1, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1, 1], 100000000)], [(-5683251), (-5683251), 4460685, 3676994, 3228801, 0, (-5920201), (-9360247), (-3010107), (-10143937), (-9360247), (-8912053), 783685, 1231882, 448192, 5253297, 4012489, (-8053533)], [21844931, 21844931, 21844931, 23739055, 32002459]⟩),
  (⟨9, 0, 3, [2, 3], [0, 3, 9, 10], [1, 2, 1, 1], 1, false⟩,
    ⟨[([0, 1, 1, 1], 51244748), ([0, 2, 0, 0], 97510504)], [(-474191), 1422569, (-474191), (-474191), (-2021132), 0, 0, 1846220, 2370949, 0, 2320411, 1896759, 1372031], [61152195, 63173327, 63173327, 66690857, 68711989]⟩),
  (⟨9, 0, 3, [2, 3], [0, 3, 9, 10], [1, 2, 1, 1], 2, false⟩,
    ⟨[([0, 1, 1, 1], 51275910), ([0, 2, 0, 0], 97448180)], [(-486062), 1458182, (-486062), (-486062), (-2081872), 0, 0, 1907653, 2430304, 0, 2393714, 1944243, 935532], [61446596, 63528468, 63528468, 66683495, 68765367]⟩)]

private theorem certs9_5_ok : certs9_5.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_6 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [2, 3], [0, 3, 9, 10], [1, 2, 1, 1], 3, false⟩,
    ⟨[([0, 1, 1, 1], 51265842), ([0, 2, 0, 0], 97468316)], [(-482226), 1446676, (-482226), (-482226), (-2089645), 0, 0, 1928901, 2411127, 0, 2411127, 1928902, (-160742)], [61392576, 63482221, 63482221, 65571862, 67661507]⟩),
  (⟨9, 0, 3, [2, 3], [0, 2, 3, 9, 11], [1, 1, 1, 1, 1], 1, false⟩,
    ⟨[([0, 0, 0, 1, 1], 28579751), ([0, 0, 1, 1, 1], 35710125), ([0, 1, 0, 1, 1], 35710124)], [(-2376796), (-2376796), (-2376796), 3332962, 3797412, 0, 0, (-5709758), 0, 0, (-5709758), (-6174210), (-4210964), (-6174210), (-464454), 12761962, (-1912344), 0], [27049986, 27049986, 38309522, 38309522, 38309522]⟩),
  (⟨9, 0, 3, [2, 3], [0, 2, 3, 9, 11], [1, 1, 1, 1, 1], 2, false⟩,
    ⟨[([0, 0, 0, 1, 1], 28623493), ([0, 0, 1, 1, 1], 35688254), ([0, 1, 0, 1, 1], 35688253)], [(-2354925), (-2354925), (-2354925), 3404997, 3659764, 0, 0, (-5459576), 0, 0, (-5759924), (-6014690), (-4276253), (-6014690), (-254770), 12645860, (-2100157), (-2354925)], [27015587, 27015587, 37035320, 37035320, 37035320]⟩),
  (⟨9, 0, 3, [2, 3], [0, 2, 3, 9, 11], [1, 1, 1, 1, 1], 3, false⟩,
    ⟨[([0, 0, 0, 1, 1], 28871436), ([0, 0, 1, 1, 1], 35564282), ([0, 1, 0, 1, 1], 35564282)], [(-2230954), (-2230954), (-2230954), 3222714, 3470135, 0, 0, (-5183793), 0, 0, (-5453669), (-5701091), (-4134710), (-5701091), (-247425), 12066746, (-1983531), (-4461905)], [25679497, 25679497, 35286172, 35286172, 35286172]⟩),
  (⟨9, 0, 3, [2, 3], [0, 1, 3, 10, 11], [1, 1, 1, 1, 1], 1, false⟩,
    ⟨[([0, 0, 0, 1, 1], 27409014), ([0, 0, 1, 1, 1], 36295493), ([0, 1, 0, 1, 1], 36295493)], [(-2962164), (-2962164), (-2962164), 3961479, 4925002, 0, 0, (-5231111), (-2067813), 0, (-6834454), (-5533270), (-6923646), (-7887168), (-963525), 1571785, 11848646, 0], [38850003, 38850003, 41112585, 41112585, 45684457]⟩),
  (⟨9, 0, 3, [2, 3], [0, 1, 3, 10, 11], [1, 1, 1, 1, 1], 2, false⟩,
    ⟨[([0, 0, 0, 1, 1], 27204251), ([0, 0, 1, 1, 1], 36397874), ([0, 1, 0, 1, 1], 36397875)], [(-3064546), (-3064546), (-3064546), 4195219, 4998408, 0, 0, (-6437267), (-1565882), 0, (-4969183), (-5732054), (-7259767), (-8062956), (-803191), 1536829, 12258173, (-3064546)], [35168141, 39917730, 41483612, 41483612, 46574591]⟩),
  (⟨9, 0, 3, [2, 3], [0, 1, 3, 10, 11], [1, 1, 1, 1, 1], 3, false⟩,
    ⟨[([0, 0, 0, 1, 1], 27826889), ([0, 0, 1, 1, 1], 36086556), ([0, 1, 0, 1, 1], 36086555)], [(-2753226), (-2753226), (-2753226), 3741159, 4518509, 0, 0, (-6396883), (-1248226), 0, (-4842856), (-5423301), (-6494386), (-7271738), (-777354), 1682137, 11012894, (-5506451)], [36275526, 36275526, 37523752, 37523752, 42723718]⟩),
  (⟨9, 0, 3, [2, 3], [0, 1, 2, 11], [1, 1, 1, 2], 2, false⟩,
    ⟨[([0, 0, 0, 2], 25000000), ([0, 0, 1, 2], 25000000), ([0, 1, 0, 2], 25000000), ([1, 0, 0, 2], 25000000)], [(-1480729), (-1480729), (-1480729), 4442182, 0, 0, (-2243107), 0, (-5024589), (-7403641), 6505314, 5922910, 0], [30196957, 30196957, 32440064, 32440064, 41726860]⟩)]

private theorem certs9_6_ok : certs9_6.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_7 : List (JSpec × JCert) := [
  (⟨9, 0, 3, [2, 3], [0, 1, 2, 11], [1, 1, 1, 2], 3, false⟩,
    ⟨[([0, 0, 0, 2], 25000000), ([0, 0, 1, 2], 25000000), ([0, 1, 0, 2], 25000000), ([1, 0, 0, 2], 25000000)], [(-1458937), (-1458937), (-1458937), 4376805, 0, 0, (-2191843), 0, (-4971981), (-7294678), 6430913, 5835740, (-1458937)], [29773876, 29773876, 31965719, 31965719, 41176770]⟩),
  (⟨9, 0, 4, [], [0, 8], [5, 2], 0, false⟩,
    ⟨[([0, 2], 115076100), ([1, 0], 28345548), ([1, 2], 76318488), ([2, 0], 36160372)], [0, 0, (-44419392), 0], [398652484, 477816792, 477816792, 477816792, 477816792, 477816792, 725428420]⟩),
  (⟨9, 0, 4, [], [0, 8], [5, 2], 0, true⟩,
    ⟨[([0, 2], 115076100), ([1, 0], 28345548), ([1, 2], 76318488), ([2, 0], 36160372)], [0, 0, (-44419392), 0], [398652484, 477816792, 477816792, 477816792, 477816792, 477816792, 725428420]⟩),
  (⟨9, 0, 4, [], [0, 8], [5, 2], 1, false⟩,
    ⟨[([0, 2], 166153640), ([1, 2], 85517744), ([2, 0], 40625764)], [(-39496632), 39496626, (-50938086), 26841010], [252937768, 425753146, 495390842, 495390842, 495390842, 515570114, 637447406]⟩),
  (⟨9, 0, 4, [], [0, 8], [5, 2], 1, true⟩,
    ⟨[([0, 2], 147936830), ([1, 0], 1204366), ([1, 2], 87748752), ([2, 0], 40729758)], [(-37420245), 37420238, (-38125844), 12762762], [239669480, 401188964, 519827467, 519827467, 519827467, 519827467, 602038658]⟩),
  (⟨9, 0, 4, [], [0, 8], [5, 2], 2, false⟩,
    ⟨[([0, 2], 183062070), ([1, 0], 3174044), ([1, 2], 78915272), ([2, 0], 40649135)], [(-38243491), 38243487, (-38317827), (-15708850)], [405771174, 405771174, 405771174, 482994580, 482994580, 490082568, 610702321]⟩),
  (⟨9, 0, 4, [], [0, 8], [5, 2], 3, false⟩,
    ⟨[([0, 2], 171736650), ([1, 0], 25092530), ([1, 2], 72353154), ([2, 0], 34103493)], [(-2244121), 2244115, (-26460866), (-42520052)], [463835740, 463835740, 463835740, 463835740, 463835740, 463835740, 549492629]⟩),
  (⟨9, 0, 4, [2], [0, 1, 8, 9], [1, 3, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1], 56726223), ([0, 1, 0, 0], 18967943), ([0, 1, 1, 1], 20348148), ([0, 2, 0, 0], 21992838), ([1, 0, 0, 0], 59346990)], [(-904419), (-1902008), 1606928, 1199493, 607380, (-287316), (-2909320), (-2891835), (-1459865), 407432, 6873998, 3060262], [111712430, 126945012, 171346736, 184530528, 185684622, 202598440]⟩)]

private theorem certs9_7_ok : certs9_7.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_8 : List (JSpec × JCert) := [
  (⟨9, 0, 4, [2], [0, 1, 8, 9], [1, 3, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1], 57941067), ([0, 1, 0, 0], 18124107), ([0, 1, 1, 1], 21471800), ([0, 2, 0, 0], 24541325), ([1, 0, 0, 0], 49647237)], [(-2739817), (-4072773), 5387869, 1424710, 659300, (-1385388), (-4965048), (-9186828), (-1634946), 3963159, 15852865, 2961387], [135892070, 135892070, 138781344, 187769281, 187769281, 215045754]⟩),
  (⟨9, 0, 4, [2], [0, 1, 8, 9], [1, 3, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1], 57910536), ([0, 1, 0, 0], 17980421), ([0, 1, 1, 1], 21585420), ([0, 2, 0, 0], 23307996), ([1, 0, 0, 0], 53467953)], [(-2718723), (-1922502), 4641221, 0, 4208693, (-7359944), (-4000390), (-7510194), 1772250, 4641221, 15246840, (-2228138)], [137099276, 137099276, 138084983, 188909668, 191015557, 203641553]⟩),
  (⟨9, 0, 4, [2], [0, 1, 9], [2, 2, 2], 1, false⟩,
    ⟨[([0, 0, 2], 30082394), ([0, 1, 0], 18204322), ([0, 1, 2], 15129012), ([0, 2, 0], 34065708), ([1, 0, 0], 19375784), ([1, 0, 2], 15216831)], [(-1444867), 117091, 1327773, (-3123917), (-5545282), (-1933116), 3612164, 0], [66302580, 66302580, 91190713, 114174701, 130801701, 130801701]⟩),
  (⟨9, 0, 4, [2], [0, 1, 9], [2, 2, 2], 2, false⟩,
    ⟨[([0, 0, 2], 36947384), ([0, 1, 0], 11983196), ([0, 1, 2], 19359054), ([0, 2, 0], 35198910), ([1, 0, 0], 19651080), ([1, 0, 2], 12933523)], [(-455932), (-883142), 1339064, (-4782680), (-4112477), (-8326288), 12300242, 4899793], [72267816, 72267816, 80035242, 110451472, 140958252, 140958252]⟩),
  (⟨9, 0, 4, [2], [0, 1, 9], [2, 2, 2], 3, false⟩,
    ⟨[([0, 0, 2], 37564342), ([0, 1, 0], 12271836), ([0, 1, 2], 19808384), ([0, 2, 0], 34022950), ([1, 0, 0], 19345649), ([1, 0, 2], 12780485)], [(-187837), (-1494898), 1682729, (-4620983), (-3741131), (-10149686), 13074108, (-187837)], [71784310, 71784310, 77482676, 106884643, 142720813, 142720813]⟩),
  (⟨9, 0, 4, [3], [1, 8], [4, 2], 1, false⟩,
    ⟨[([0, 2], 453356700), ([1, 0], 86489709), ([2, 0], 66780744)], [(-32539500), 32539496, (-40631314), 60575081, 122201819], [360002751, 608821181, 814587029, 822666715, 822666715, 941708052]⟩),
  (⟨9, 0, 4, [3], [1, 8], [4, 2], 1, true⟩,
    ⟨[([0, 2], 474356340), ([1, 0], 83769798), ([2, 0], 65094078)], [(-33053363), 33053357, (-40567762), 81272137, 130281660], [352673151, 655491048, 795913163, 885627061, 885627061, 920968065]⟩),
  (⟨9, 0, 4, [3], [1, 8], [4, 2], 2, false⟩,
    ⟨[([0, 2], 454235448), ([1, 0], 89940432), ([2, 0], 64333804)], [(-9801049), 9801007, (-29744445), 37880681, 54867462], [566663702, 566663702, 754858462, 754858462, 759789001, 874543339]⟩)]

private theorem certs9_8_ok : certs9_8.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_9 : List (JSpec × JCert) := [
  (⟨9, 0, 4, [3], [1, 8], [4, 2], 3, false⟩,
    ⟨[([0, 2], 528692268), ([1, 0], 79029852), ([2, 0], 59198054)], [(-11017184), 11017180, (-47787584), 49822693, (-608573)], [550343888, 550343888, 738394487, 738394487, 746657812, 873475248]⟩),
  (⟨9, 0, 4, [3], [0, 1, 8, 9], [1, 3, 1, 1], 0, false⟩,
    ⟨[([0, 0, 1, 1], 58743810), ([0, 1, 0, 0], 20148107), ([0, 1, 1, 1], 19801635), ([0, 2, 0, 0], 20394336), ([1, 0, 0, 0], 60223956)], [(-65134), (-363114), 195401, 232845, 167711, (-117787), (-375596), (-871704), (-1126786), (-37445), 400557, 0], [103380586, 120908125, 184742140, 184742140, 184742140, 187079200]⟩),
  (⟨9, 0, 4, [3], [0, 1, 8, 9], [1, 3, 1, 1], 0, true⟩,
    ⟨[([0, 0, 1, 1], 54235743), ([0, 1, 0, 0], 20167175), ([0, 1, 1, 1], 19866400), ([0, 2, 0, 0], 22082290), ([1, 0, 0, 0], 59416662)], [381901, (-1787820), 642113, 763803, 2933524, 442746, (-1466763), (-3332258), (-4400287), (-121691), 824648, 0], [113766158, 118761254, 135471289, 196239507, 196239507, 204192119]⟩),
  (⟨9, 0, 4, [3], [0, 1, 8, 9], [1, 3, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1], 45585642), ([0, 1, 0, 0], 15155312), ([0, 1, 1, 1], 22781565), ([0, 2, 0, 0], 24835968), ([1, 0, 0, 0], 66095823)], [(-4636659), (-8194063), 9492998, 3337694, 7447458, (-8801713), (-8602974), (-7530675), (-1328499), 6155291, 19773455, 16600905], [88006212, 145147804, 188121026, 204047027, 204047027, 233111690]⟩),
  (⟨9, 0, 4, [3], [0, 1, 8, 9], [1, 3, 1, 1], 1, true⟩,
    ⟨[([0, 0, 1, 1], 43023069), ([0, 1, 0, 0], 10571041), ([0, 1, 1, 1], 26970454), ([0, 2, 0, 0], 25172986), ([1, 0, 0, 0], 68833488)], [(-3327635), (-6100912), 9766214, (-337686), 8643958, (-5307153), (-10051047), (-7829115), 643788, 10103891, 25254921, 12726654], [88616233, 150589531, 173727406, 217674805, 217674805, 224730172]⟩),
  (⟨9, 0, 4, [3], [0, 1, 8, 9], [1, 3, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1], 50351994), ([0, 1, 0, 0], 14727414), ([0, 1, 1, 1], 26730183), ([0, 2, 0, 0], 21761960), ([1, 0, 0, 0], 59989335)], [(-7919520), (-10808021), 7270189, 11457285, 6922467, (-3358650), (-16429922), (-19600085), 4993067, (-4187116), 21448731, 11512304], [135917084, 135917084, 147534501, 200371936, 200400036, 234443108]⟩),
  (⟨9, 0, 4, [3], [0, 1, 8, 9], [1, 3, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1], 56715114), ([0, 1, 0, 0], 14497784), ([0, 1, 1, 1], 24032568), ([0, 2, 0, 0], 24609172), ([1, 0, 0, 0], 53866314)], [(-3398329), (-1563213), 5354647, (-393123), 6036812, (-8752978), (-2092382), (-11978458), (-890005), 5747770, 23326000, (-4161748)], [146523029, 146523029, 147090177, 195166112, 200501709, 215570681]⟩),
  (⟨9, 0, 4, [3], [0, 1, 9], [2, 2, 2], 1, false⟩,
    ⟨[([0, 0, 2], 28083876), ([0, 1, 0], 18265085), ([0, 1, 2], 15198562), ([0, 2, 0], 34800372), ([1, 0, 0], 19911845), ([1, 0, 2], 15182384)], [(-1696017), (-21572), 1717585, (-3348892), (-5521590), (-4153409), 4631512, 0], [66464489, 66464489, 93746137, 115437932, 137331430, 137331430]⟩)]

private theorem certs9_9_ok : certs9_9.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_10 : List (JSpec × JCert) := [
  (⟨9, 0, 4, [3], [0, 1, 9], [2, 2, 2], 1, true⟩,
    ⟨[([0, 0, 2], 20082216), ([0, 1, 0], 17081729), ([0, 1, 2], 17279745), ([0, 2, 0], 34033700), ([1, 0, 0], 20895769), ([1, 0, 2], 17684799)], [(-2368502), 540072, 1828427, (-5171906), (-4089631), (-2352059), 7544754, 0], [85328177, 69476044, 69476044, 135143943, 135143943, 137437952]⟩),
  (⟨9, 0, 4, [3], [0, 1, 9], [2, 2, 2], 2, false⟩,
    ⟨[([0, 0, 2], 34000602), ([0, 1, 0], 485692), ([0, 1, 2], 29644182), ([0, 2, 0], 35664478), ([1, 0, 0], 25774097), ([1, 0, 2], 9263489)], [(-3481060), 337842, 3143180, (-7249986), (-11013395), (-10933194), 4867163, 14321845], [71543316, 71556420, 82556711, 112530956, 112530956, 134021546]⟩),
  (⟨9, 0, 4, [3], [0, 1, 9], [2, 2, 2], 3, false⟩,
    ⟨[([0, 0, 2], 38601640), ([0, 1, 0], 6983039), ([0, 1, 2], 22466799), ([0, 2, 0], 40697688), ([1, 0, 0], 20053227), ([1, 0, 2], 10847271)], [(-1364528), 31301, 1333217, (-7937636), (-4669125), (-14954795), 9094926, (-1088796)], [71554330, 71554330, 73838925, 107413351, 138586334, 138586334]⟩),
  (⟨9, 0, 4, [4], [1, 8], [4, 2], 1, false⟩,
    ⟨[([0, 2], 428751072), ([1, 0], 89906817), ([2, 0], 68603610)], [(-33069285), 33069279, (-41886543), 38460998, 198219012], [370673469, 557844990, 835466953, 835466953, 835466953, 971864379]⟩),
  (⟨9, 0, 4, [4], [1, 8], [4, 2], 1, true⟩,
    ⟨[([0, 2], 523652580), ([1, 0], 77428149), ([2, 0], 61105804)], [(-38948627), 38948624, (-89431764), 103701385, 246472316], [389125949, 678197470, 818637061, 975677613, 975677613, 1073023100]⟩),
  (⟨9, 0, 4, [4], [1, 8], [4, 2], 2, false⟩,
    ⟨[([0, 2], 455568084), ([1, 0], 90640209), ([2, 0], 63645180)], [1288430, (-1288506), (-51300125), 45719470, 110515298], [600818062, 600818062, 801136100, 801136100, 801136100, 948343910]⟩),
  (⟨9, 0, 4, [4], [1, 8], [4, 2], 3, false⟩,
    ⟨[([0, 2], 649006668), ([1, 0], 54809202), ([2, 0], 55292754)], [22913397, (-22913440), (-113972081), 73728952, (-739895)], [571774162, 571774162, 755605070, 755605070, 815186933, 983968216]⟩),
  (⟨9, 0, 4, [4], [0, 1, 8, 9], [1, 3, 1, 1], 0, false⟩,
    ⟨[([0, 0, 1, 1], 58710204), ([0, 1, 0, 0], 20148053), ([0, 1, 1, 1], 19802351), ([0, 2, 0, 0], 20408902), ([1, 0, 0, 0], 60211878)], [(-60854), (-378851), 182560, 257142, 196288, (-182561), (-317997), (-840819), (-1211133), (-74583), 160296, 0], [103312427, 120662339, 184695738, 184695738, 184695738, 186646752]⟩)]

private theorem certs9_10_ok : certs9_10.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_11 : List (JSpec × JCert) := [
  (⟨9, 0, 4, [4], [0, 1, 8, 9], [1, 3, 1, 1], 0, true⟩,
    ⟨[([0, 0, 1, 1], 54344124), ([0, 1, 0, 0], 20149515), ([0, 1, 1, 1], 19890687), ([0, 2, 0, 0], 22057655), ([1, 0, 0, 0], 59362305)], [396496, (-1775980), 586488, 792993, 2965468, 499748, (-1482736), (-3138950), (-4448206), (-206506), (-483238), 0], [113129877, 116011066, 135637674, 195280899, 195280899, 200360954]⟩),
  (⟨9, 0, 4, [4], [0, 1, 8, 9], [1, 3, 1, 1], 1, false⟩,
    ⟨[([0, 0, 1, 1], 39479760), ([0, 1, 0, 0], 13962484), ([0, 1, 1, 1], 24835467), ([0, 2, 0, 0], 29188358), ([1, 0, 0, 0], 56561313)], [(-14292959), (-10983293), 19583191, 5693028, 150968, (-14779861), (-15507397), (-8240967), (-10750233), 13890154, 13322340, 33983160], [104814519, 128786136, 187648772, 190176870, 190176870, 241469256]⟩),
  (⟨9, 0, 4, [4], [0, 1, 8, 9], [1, 3, 1, 1], 1, true⟩,
    ⟨[([0, 0, 1, 1], 36971139), ([0, 1, 0, 0], 4473208), ([0, 1, 1, 1], 29775267), ([0, 2, 0, 0], 32207283), ([1, 0, 0, 0], 63661587)], [(-13105774), (-7175875), 19926244, 355358, 3898663, (-10245809), (-20570231), (-5678792), (-3711887), 19570879, 22994227, 30082249], [113404519, 139729202, 166083230, 220173748, 220173748, 228469998]⟩),
  (⟨9, 0, 4, [4], [0, 1, 8, 9], [1, 3, 1, 1], 2, false⟩,
    ⟨[([0, 0, 1, 1], 42539697), ([0, 1, 0, 0], 3388560), ([0, 1, 1, 1], 31181650), ([0, 2, 0, 0], 33545509), ([1, 0, 0, 0], 53113146)], [(-10789955), 4907080, 6071508, (-188717), (-6838652), (-3085577), (-8866810), (-14923967), (-7274029), 6260217, 21651082, 17233457], [148483671, 148483671, 150443967, 205792029, 210121413, 224104556]⟩),
  (⟨9, 0, 4, [4], [0, 1, 8, 9], [1, 3, 1, 1], 3, false⟩,
    ⟨[([0, 0, 1, 1], 51687936), ([0, 1, 0, 0], 1252948), ([0, 1, 1, 1], 33941857), ([0, 2, 0, 0], 28520327), ([1, 0, 0, 0], 57166668)], [(-10052375), 3521843, 5637563, 892917, 2421504, (-14465802), (-8611808), (-15137308), (-5910938), 4744644, 25321944, (-12661897)], [139937118, 139937118, 141084960, 196025350, 200356170, 213712338]⟩),
  (⟨9, 0, 4, [4], [0, 1, 9], [2, 2, 2], 1, false⟩,
    ⟨[([0, 0, 2], 26992642), ([0, 1, 0], 18413917), ([0, 1, 2], 15109053), ([0, 2, 0], 35317116), ([1, 0, 0], 20307074), ([1, 0, 2], 15015077)], [(-1890987), (-125303), 2016287, (-3531369), (-6498512), (-4782392), 2640799, 0], [65098062, 65098062, 95096092, 111603913, 137836399, 137836399]⟩),
  (⟨9, 0, 4, [4], [0, 1, 9], [2, 2, 2], 1, true⟩,
    ⟨[([0, 0, 2], 15902574), ([0, 1, 0], 17005466), ([0, 1, 2], 17691029), ([0, 2, 0], 34587020), ([1, 0, 0], 21940232), ([1, 0, 2], 18118476)], [(-2922047), 569928, 2352116, (-6195652), (-5261386), (-2881795), 2676201, 0], [82919713, 67512817, 67512817, 130245750, 130245750, 133587501]⟩),
  (⟨9, 0, 4, [4], [0, 1, 9], [2, 2, 2], 2, false⟩,
    ⟨[([0, 0, 2], 30684096), ([0, 1, 0], 3427704), ([0, 1, 2], 31493158), ([0, 2, 0], 30615808), ([1, 0, 0], 21250040), ([1, 0, 2], 13179146)], [(-8681156), 2757349, 5923758, (-8104290), (-10941043), (-13021375), (-2022368), 15245330], [62871345, 62871345, 75138964, 105679052, 105938874, 116753779]⟩)]

private theorem certs9_11_ok : certs9_11.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_12 : List (JSpec × JCert) := [
  (⟨9, 0, 4, [4], [0, 1, 9], [2, 2, 2], 3, false⟩,
    ⟨[([0, 0, 2], 36330030), ([0, 1, 0], 4774819), ([0, 1, 2], 27813470), ([0, 2, 0], 37014768), ([1, 0, 0], 17742593), ([1, 0, 2], 12996719)], [(-5368570), 1674445, 3694100, (-10093277), (-8887120), (-15613297), 2506884, (-3091257)], [64495794, 64495794, 68626345, 95547836, 124144997, 124144997]⟩),
  (⟨9, 0, 4, [5], [0, 1, 8, 9], [1, 3, 1, 1], 0, true⟩,
    ⟨[([0, 0, 1, 1], 53216832), ([0, 1, 0, 0], 20486998), ([0, 1, 1, 1], 19407376), ([0, 2, 0, 0], 22160090), ([1, 0, 0, 0], 60619776)], [13999, (-1668434), 698940, 955491, 1710431, (-698941), (-941493), (-3751257), (-5233849), (-256553), (-1411884), 0], [115399167, 117551229, 117551229, 198358507, 198358507, 202180472]⟩),
  (⟨9, 0, 4, [5], [0, 1, 8, 9], [1, 3, 1, 1], 1, true⟩,
    ⟨[([0, 0, 1, 1], 25663824), ([0, 1, 0, 0], 3020435), ([0, 1, 1, 1], 30711353), ([0, 2, 0, 0], 39742637), ([1, 0, 0, 0], 53912901)], [(-25945667), 10305030, 18864433, (-3223876), (-12199103), (-16210391), (-14041141), 12614547, (-13785996), 22088291, 318189, 53444808], [110843886, 122663028, 122663028, 196402993, 196402993, 199139461]⟩),
  (⟨9, 0, 4, [5], [0, 1, 9], [2, 2, 2], 2, false⟩,
    ⟨[([0, 0, 2], 19370320), ([0, 1, 0], 11796094), ([0, 1, 2], 28581196), ([0, 2, 0], 37779668), ([1, 0, 0], 12445527), ([1, 0, 2], 18602189)], [(-7002366), 4021084, 2981244, (-5149674), (-5939142), (-6043957), (-85246), 3584500], [74381315, 74381315, 74381315, 101056761, 106995903, 106995903]⟩),
  (⟨9, 0, 4, [5], [0, 1, 9], [2, 2, 2], 3, false⟩,
    ⟨[([0, 0, 2], 23614374), ([0, 1, 0], 11749170), ([0, 1, 2], 28268467), ([0, 2, 0], 32869396), ([1, 0, 0], 12879678), ([1, 0, 2], 18860800)], [(-6343250), 2429657, 3913555, (-5941751), (-4292432), (-8581243), 264972, (-5467803)], [72078224, 72078224, 72078224, 99444266, 103736698, 103736698]⟩),
  (⟨9, 0, 3, [2, 3], [1, 2, 3, 9, 10], [1, 1, 1, 1, 1], 0, false⟩,
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 3, [2, 3], [2, 3, 8, 9], [1, 2, 1, 1], 0, false⟩,
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 3, [2, 3], [0, 3, 9, 10], [1, 2, 1, 1], 0, false⟩,
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1]⟩)]

private theorem certs9_12_ok : certs9_12.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_13 : List (JSpec × JCert) := [
  (⟨9, 0, 4, [2], [1, 8], [4, 2], 0, false⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 4, [2], [1, 8], [4, 2], 1, false⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 4, [2], [1, 8], [4, 2], 2, false⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 4, [2], [1, 8], [4, 2], 3, false⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 4, [2], [0, 1, 8, 9], [1, 3, 1, 1], 0, false⟩,
    ⟨[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 4, [3], [1, 8], [4, 2], 0, false⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 4, [3], [1, 8], [4, 2], 0, true⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩),
  (⟨9, 0, 4, [4], [1, 8], [4, 2], 0, false⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩)]

private theorem certs9_13_ok : certs9_13.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9_14 : List (JSpec × JCert) := [
  (⟨9, 0, 4, [4], [1, 8], [4, 2], 0, true⟩,
    ⟨[], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]⟩)]

private theorem certs9_14_ok : certs9_14.all (fun p => checkJointEar p.1 p.2) = true := by decide +kernel

def certs9 : List (JSpec × JCert) := certs9_0 ++ certs9_1 ++ certs9_2 ++ certs9_3 ++ certs9_4 ++ certs9_5 ++ certs9_6 ++ certs9_7 ++ certs9_8 ++ certs9_9 ++ certs9_10 ++ certs9_11 ++ certs9_12 ++ certs9_13 ++ certs9_14
private theorem certs9_ok : ∀ p ∈ certs9, checkJointEar p.1 p.2 = true := by
  intro p hp
  unfold certs9 at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact List.all_eq_true.mp certs9_0_ok p hp
  · exact List.all_eq_true.mp certs9_1_ok p hp
  · exact List.all_eq_true.mp certs9_2_ok p hp
  · exact List.all_eq_true.mp certs9_3_ok p hp
  · exact List.all_eq_true.mp certs9_4_ok p hp
  · exact List.all_eq_true.mp certs9_5_ok p hp
  · exact List.all_eq_true.mp certs9_6_ok p hp
  · exact List.all_eq_true.mp certs9_7_ok p hp
  · exact List.all_eq_true.mp certs9_8_ok p hp
  · exact List.all_eq_true.mp certs9_9_ok p hp
  · exact List.all_eq_true.mp certs9_10_ok p hp
  · exact List.all_eq_true.mp certs9_11_ok p hp
  · exact List.all_eq_true.mp certs9_12_ok p hp
  · exact List.all_eq_true.mp certs9_13_ok p hp
  · exact List.all_eq_true.mp certs9_14_ok p hp

def rest9 : List JSpec := [
  ⟨9, 0, 3, [2], [0, 1, 8], [1, 3, 2], 2, false⟩,
  ⟨9, 0, 3, [2], [0, 1, 8], [1, 3, 2], 3, false⟩,
  ⟨9, 0, 3, [3], [0, 1, 8], [1, 3, 2], 1, false⟩,
  ⟨9, 0, 3, [3], [0, 1, 8], [1, 3, 2], 1, true⟩,
  ⟨9, 0, 3, [3], [0, 1, 8], [1, 3, 2], 2, false⟩,
  ⟨9, 0, 3, [2, 3], [1, 3, 8, 10], [1, 2, 1, 1], 0, false⟩,
  ⟨9, 0, 3, [2, 3], [1, 3, 8, 10], [1, 2, 1, 1], 3, false⟩]

private theorem cover9 : coveredOne 9 (certs9.map Prod.fst ++ rest9) = true := by decide +kernel

private theorem rest_ok : rest9.all disjointSpec = true := by decide +kernel
end SmallOdd
open SmallOdd

variable {G}
theorem odd_9_one (hE : EarCore G) {e : α} (hone : lowTri G = {e}) (hcard : (counts G).card = 9) :
    ∃ S, Feasible G S ∧ 5 ≤ S.card := by
  apply one_ear_of_residual hE hone hcard rfl certs9 rest9 certs9_ok cover9
  intro s hs D
  exact (exclude_spec G D hE hcard (List.all_eq_true.mp rest_ok s hs)).elim

end WrittenOnTheWallII.GraphConjecture384b.JointEar
