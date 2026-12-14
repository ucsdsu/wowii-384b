module

public import Wowii384b.ManyRegions

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset

def layouts (p n : ℕ) : List (List ℕ) :=
  vecs (List.replicate n (2^p - 1))

def pop (n : ℕ) (reg a b : List ℕ) (t : ℕ) : ℤ :=
  if t < 4 then
    (if t = 0 then (n : ℤ) - reg.sum else (reg.getD (t-1) 0 : ℤ)) -
      (a.count t : ℤ) - b.count t
  else if t < 8 then a.count (t-4) else b.count (t-8)

def mk (h k : ℕ) (p reg a b : List ℕ) : JSpec :=
  let f := pop (h - 2 - p.length) reg a b
  let ts := (List.range 12).filter fun t => 0 < f t
  ⟨h,k,3,p,ts,ts.map fun t => (f t).toNat,0,false⟩

def covered (h : ℕ) (specs : List JSpec) : Bool :=
  patterns.all fun p =>
    (regions 3 p).all fun reg =>
      [1,2].all fun k =>
        (layouts p.length k).all fun a =>
          (layouts p.length 2).all fun b =>
            !((List.range 4).all fun t => 0 ≤ pop (h - 2 - p.length) reg a b t) ||
              specs.contains (mk h k p reg a b) ||
              (k == 2 && specs.contains (mk h k p reg b a))

theorem covered_mem {h k : ℕ} {p reg a b : List ℕ} {specs : List JSpec} (hc : covered h specs = true)
    (hp : p ∈ patterns) (hr : reg ∈ regions 3 p) (hk : k ∈ [1,2])
    (ha : a ∈ layouts p.length k) (hb : b ∈ layouts p.length 2)
    (hf : ∀ t < 4, 0 ≤ pop (h - 2 - p.length) reg a b t) :
    mk h k p reg a b ∈ specs ∨ (k = 2 ∧ mk h k p reg b a ∈ specs) := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hc p hp) reg hr) k hk) a ha) b hb
  have hn : ((List.range 4).all fun t => 0 ≤ pop (h - 2 - p.length) reg a b t) = true := by
    simpa [List.all_eq_true] using hf
  simpa [hn] using hh

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
