module

public import Wowii384b.JointEarMain

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Refine a partition while keeping the pivot and endpoint masks. -/
def JointData.refine {s : JSpec} (D : JointData G s) (r : JSpec) (groups : List (Finset α))
    (f : ℕ → ℕ) (hlen : groups.length = r.types.length) (hcard : groups.map Finset.card = r.sizes)
    (hdis : ∀ i < groups.length, ∀ j < groups.length, i ≠ j →
      Disjoint (groups.getD i ∅) (groups.getD j ∅))
    (hcov : ∀ v, (v ∈ core G ∧ v ∉ D.piv) ↔ ∃ a < groups.length, v ∈ groups.getD a ∅)
    (hsub : ∀ i < groups.length, f i < D.groups.length ∧ r.tyOf i = s.tyOf (f i) ∧
      groups.getD i ∅ ⊆ D.groups.getD (f i) ∅)
    (hd : r.degree = s.degree) (hp : r.pivots = s.pivots) (hk : r.kind = s.kind)
    (hq : r.q = s.q) (hl : r.low = s.low) : JointData G r where
  piv := D.piv
  groups := groups
  e₁ := D.e₁
  x := D.x
  y := D.y
  piv_nodup := D.piv_nodup
  piv_set := D.piv_set
  piv_counts := D.piv_counts.trans hp.symm
  piv_deg p h := (D.piv_deg p h).trans hd.symm
  piv_le2 := D.piv_le2
  groups_len := hlen
  groups_card := hcard
  groups_disj := hdis
  groups_cover := hcov
  mask_piv i hi v hv j hj := by
    obtain ⟨h, e, sub⟩ := hsub i hi
    rw [e]; exact D.mask_piv _ h v (sub hv) j hj
  mask_unused i hi j hj h := by
    rw [(hsub i hi).2.1]; exact D.mask_unused _ (hsub i hi).1 j hj h
  mask_end i hi v hv := by
    obtain ⟨h, e, sub⟩ := hsub i hi
    rw [e]; exact D.mask_end _ h v (sub hv)
  mask_A i hi := by rw [(hsub i hi).2.1]; exact D.mask_A _ (hsub i hi).1
  mask_ge i hi := by rw [(hsub i hi).2.1]; exact D.mask_ge _ (hsub i hi).1
  kind_one := hk.trans D.kind_one
  ear_one := D.ear_one
  hx := D.hx
  hy := D.hy
  hxy := D.hxy
  he₁x := D.he₁x
  he₁y := D.he₁y
  hNe₁ := D.hNe₁
  hq := hq.trans D.hq
  hlow := hl.trans D.hlow
  regime := by rw [hd, hp]; exact D.regime

def commonBase (h t q : ℕ) (l : Bool) (d n : ℕ) : JSpec :=
  ⟨h, 0, d, [t], [0,1,8], [n,d,2], q, l⟩

def commonSpec (s : JSpec) (a b : ℕ) : JSpec :=
  {s with types := [0,0,1,1,8], sizes := [s.sizes.getD 0 0 - a,a,s.degree - b,b,2]}

def commonAllow (n d a b i : ℕ) (Z : List ℕ) : Bool :=
  (0 < [n-a,a,d-b,b,2].getD i 0) &&
  ((Z.getD 4 0 == 2) == (i == 1 || i == 3)) &&
  (i != 4 || (Z.getD 1 0 == a && Z.getD 3 0 == b))

end WrittenOnTheWallII.GraphConjecture384b.JointEar
