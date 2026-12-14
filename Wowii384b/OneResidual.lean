module

public import Wowii384b.JointEarMain
public import Wowii384b.JointEarDispatch

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Close a one-ear core using the certificates or a proof for the remaining cases. -/
theorem one_ear_of_residual (hE : EarCore G) {e : α} (hone : lowTri G = {e}) {h : ℕ}
    (hcard : (counts G).card = h) (hodd : h % 2 = 1) (certs : List (JSpec × JCert))
    (residual : List JSpec) (hok : ∀ p ∈ certs, checkJointEar p.1 p.2 = true)
    (hcov : coveredOne h (certs.map Prod.fst ++ residual) = true)
    (hres : ∀ s ∈ residual, JointData G s → ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card) :
    ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ S, Feasible G S → S.card ≤ h / 2 := fun S hS => by have := hcon S hS; omega
  obtain ⟨degree, pivots, reg, ex, ey, q, low, s, hc1, hc2, hc3, hc4, hs, hrem, ⟨D⟩⟩ :=
    one_ear_pattern hE hone hcard hodd hno
  have hmem := List.mem_append.mp (coveredOne_sound hcov hc1 hc2 hc3 hc4 hs hrem)
  suffices hex : ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card by
    obtain ⟨S, hS, hSc⟩ := hex
    exact (Nat.not_lt_of_ge hSc) (hcon S hS)
  rcases hmem with hcert | hrest
  · obtain ⟨p, hp, hps⟩ := List.mem_map.mp hcert
    have hck := hok p hp
    rw [hps] at hck
    have hs' : s.h = h ∧ (s.pivots = [] → s.degree = 4) := by
      unfold mkSpec at hs
      dsimp only at hs
      split at hs
      · cases hs
        refine ⟨rfl, ?_⟩
        intro hp
        simp only [oneCases, List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at hc1
        rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hc1 <;> simp_all
      · cases hs
    obtain ⟨S, hS, hSc⟩ := joint_ear_sound hE D (hs'.1 ▸ hcard) (hs'.1 ▸ hodd) hck hs'.2
    exact ⟨S, hS, hs'.1 ▸ hSc⟩
  · exact hres s hrest D

end WrittenOnTheWallII.GraphConjecture384b.JointEar
