module

public import Wowii384b.ManyData
public import Wowii384b.ManyOption

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

private theorem endpoint_in_partition {piv : List α} (hpG : piv.toFinset = pivots G)
    {e v : α} (he : e ∈ lowTri G) (hv : v ∈ G.neighborFinset e) (hc : v ∈ core G) :
    v ∈ core G \ piv.toFinset := by
  refine mem_sdiff.mpr ⟨hc, ?_⟩
  rw [hpG]
  intro hp
  have hev : e ∈ G.neighborFinset v := (G.mem_neighborFinset v e).mpr ((G.mem_neighborFinset e v).mp hv).symm
  rw [← ((mem_pivots G).mp hp).2.2] at hev
  exact ((mem_lowTri G).mp he).1 (mem_filter.mp hev).1

theorem close_pair {h k : ℕ} (hE : EarCore G) (hcard : (counts G).card = h) (hodd : h % 2 = 1)
    (certs : List (JSpec × JCert)) (hok : ∀ c ∈ certs, checkJointEar c.1 c.2 = true)
    (hcov : covered h (certs.map Prod.fst) = true)
    (a b : List α) (ha : a.Nodup) (hb : b.Nodup) (hab : Disjoint a.toFinset b.toFinset)
    (haC : a.toFinset ⊆ core G) (hbC : b.toFinset ⊆ core G)
    (hk : k = 1 ∨ k = 2) (hal : a.length = k) (hbl : b.length = 2)
    {e₁ e₂ : α} (he₁ : e₁ ∈ lowTri G) (he₂ : e₂ ∈ lowTri G) (he : e₁ ≠ e₂)
    (hN : G.neighborFinset e₁ ∪ G.neighborFinset e₂ = a.toFinset ∪ b.toFinset)
    (hm₁ : k = 2 → G.neighborFinset e₁ = a.toFinset)
    (hm₂ : k = 2 → G.neighborFinset e₂ = b.toFinset)
    (hcond : ∀ {s : JSpec} (D : PairData G s), s.kind = k →
      D.A = a.toFinset → D.B = b.toFinset → D.Conditions)
    (hcond' : ∀ {s : JSpec} (D : PairData G s), k = 2 → s.kind = 2 →
      D.A = b.toFinset → D.B = a.toFinset → D.Conditions) :
    ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  obtain ⟨piv, reg, hpnd, hpG, hp, hr, hreg⟩ := pivot_regions hE
  have hU v (hv : v ∈ a.toFinset ∪ b.toFinset) : v ∈ core G \ piv.toFinset := by
    have hc := (mem_union.mp hv).elim (fun hv => haC hv) (fun hv => hbC hv)
    rw [← hN] at hv
    exact (mem_union.mp hv).elim (fun hv => endpoint_in_partition hpG he₁ hv hc)
      (fun hv => endpoint_in_partition hpG he₂ hv hc)
  have haU : a.toFinset ⊆ core G \ piv.toFinset := fun _ hv => hU _ (mem_union_left _ hv)
  have hbU : b.toFinset ⊆ core G \ piv.toFinset := fun _ hv => hU _ (mem_union_right _ hv)
  have hn₁ : G.neighborFinset e₁ ⊆ a.toFinset ∪ b.toFinset := hN ▸ subset_union_left
  have hn₂ : G.neighborFinset e₂ ⊆ a.toFinset ∪ b.toFinset := hN ▸ subset_union_right
  obtain ⟨hLa, hLb, hf, D, hA, hB⟩ := build_pair hE hcard piv a b reg hpnd hpG hp hr hreg
    ha hb hab haU hbU hk hal hbl he₁ he₂ he hn₁ hn₂
    (fun h => (hm₁ h).subset) (fun h => (hm₂ h).subset)
  have hk' : k ∈ [1,2] := by simpa using hk
  rcases covered_mem hcov hp hr hk' hLa hLb hf with hmem | ⟨hk2, hmem⟩
  · obtain ⟨cert, hc, hspec⟩ := List.mem_map.mp hmem
    have hck := hok cert hc
    rw [hspec] at hck
    exact many_sound hE D hcard hodd hck (hcond D rfl hA hB)
  · obtain ⟨_, _, _, D', hA', hB'⟩ := build_pair hE hcard piv b a reg hpnd hpG hp hr hreg
      hb ha hab.symm hbU haU (Or.inr (rfl : 2 = 2)) hbl (hal.trans hk2) he₂ he₁ he.symm
      (union_comm a.toFinset b.toFinset ▸ hn₂) (union_comm a.toFinset b.toFinset ▸ hn₁)
      (fun _ => (hm₂ hk2).subset) (fun _ => (hm₁ hk2).subset)
    obtain ⟨cert, hc, hspec⟩ := List.mem_map.mp hmem
    have hck := hok cert hc
    rw [hspec, hk2] at hck
    exact many_sound hE D' hcard hodd hck (hcond' D' hk2 rfl hA' hB')

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
