module

public import Wowii384b.JointEarDispatch

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

def patterns : List (List ℕ) := [[], [2], [3], [2,3]]

theorem pivot_regions (hE : EarCore G) :
    ∃ (piv : List α) (reg : List ℕ), piv.Nodup ∧ piv.toFinset = pivots G ∧
      piv.map G.numTrianglesAtVertex ∈ patterns ∧ reg ∈ regions 3 (piv.map G.numTrianglesAtVertex) ∧
      ∀ t, 1 ≤ t → t < 4 →
      ((core G \ piv.toFinset).filter (fun v => maskL G piv v = t)).card = reg.getD (t - 1) 0 := by
  have hPsub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
  obtain ⟨hPle, hPind⟩ := pivots_independent_of_ge_two G hE.inj_counts hE.ge_two
  have hPset : PivotSet G (pivots G) :=
    ⟨hPsub, fun p hp => ((mem_pivots G).mp hp).2.2.symm, hPind⟩
  have hPdeg : ∀ p ∈ pivots G, (G.neighborFinset p).card = 3 := fun p hp => by
    rw [card_neighborFinset_eq_degree, ((mem_pivots G).mp hp).2.1]
  have hP23 : ∀ p ∈ pivots G, G.numTrianglesAtVertex p = 2 ∨ G.numTrianglesAtVertex p = 3 := by
    intro p hp
    have h2 := hE.ge_two p (hPsub hp)
    have h3 := pivot_triangles_le_three G hp
    omega
  by_cases hPne : (pivots G).Nonempty
  · -- one or two degree-3 pivots
    have hcard12 : (pivots G).card = 1 ∨ (pivots G).card = 2 := by
      have := hPne.card_pos
      omega
    rcases hcard12 with h1 | h2
    · obtain ⟨p, hp⟩ := card_eq_one.mp h1
      have hpP : p ∈ pivots G := hp ▸ mem_singleton_self p
      have hpN := ((mem_pivots G).mp hpP).2.2.symm
      have hreg := single_regions (G := G) hpN
      rw [hPdeg p hpP] at hreg
      refine ⟨[p],[3],by simp,by simp [hp],?_,by simp [regions], hreg⟩
      rcases hP23 p hpP with h | h <;> simp [patterns,h]
    · obtain ⟨p₁, p₂, hne, hp⟩ := card_eq_two.mp h2
      have hp₁ : p₁ ∈ pivots G := by rw [hp]; simp
      have hp₂ : p₂ ∈ pivots G := by rw [hp]; simp
      have key : ∀ a b, a ∈ pivots G → b ∈ pivots G → a ≠ b → pivots G = {a, b} →
          G.numTrianglesAtVertex a = 2 → G.numTrianglesAtVertex b = 3 → ?_ := ?_
      · rcases hP23 p₁ hp₁ with h1 | h1 <;> rcases hP23 p₂ hp₂ with h2 | h2
        · exact absurd (hE.inj_counts (hPsub hp₁) (hPsub hp₂) (h1.trans h2.symm)) hne
        · exact key p₁ p₂ hp₁ hp₂ hne hp h1 h2
        · exact key p₂ p₁ hp₂ hp₁ hne.symm (by rw [hp, pair_comm]) h2 h1
        · exact absurd (hE.inj_counts (hPsub hp₁) (hPsub hp₂) (h1.trans h2.symm)) hne
      intro a b ha hb hab hP ha2 hb3
      have hNa := ((mem_pivots G).mp ha).2.2.symm
      have hNb := ((mem_pivots G).mp hb).2.2.symm
      have hda := hPdeg a ha
      have hdb := hPdeg b hb
      have hnab : ¬ G.Adj a b := hPind a ha b hb
      have hUa : ∀ v, G.Adj v a → v ∈ core G ∧ v ≠ a ∧ v ≠ b := by
        intro v hv
        have : v ∈ G.neighborFinset a := (G.mem_neighborFinset a v).mpr hv.symm
        rw [hNa] at this
        refine ⟨(mem_filter.mp this).1, hv.ne, ?_⟩
        rintro rfl
        exact hnab hv.symm
      have hUb : ∀ v, G.Adj v b → v ∈ core G ∧ v ≠ a ∧ v ≠ b := by
        intro v hv
        have : v ∈ G.neighborFinset b := (G.mem_neighborFinset b v).mpr hv.symm
        rw [hNb] at this
        refine ⟨(mem_filter.mp this).1, ?_, hv.ne⟩
        rintro rfl
        exact hnab hv
      have hc2 : (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2 := by
        by_contra hc
        have hcle : (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 3 :=
          hda ▸ card_le_card inter_subset_left
        have h1 : G.neighborFinset a ∩ G.neighborFinset b = G.neighborFinset a :=
          eq_of_subset_of_card_le inter_subset_left (by omega)
        have h2 : G.neighborFinset a = G.neighborFinset b :=
          eq_of_subset_of_card_le (by rw [← h1]; exact inter_subset_right) (by omega)
        have s1 := overlap_sum G hPset ha
        have s2 := overlap_sum G hPset hb
        rw [h2] at s1
        omega
      have htoF : [a, b].toFinset = pivots G := by rw [hP]; simp
      have hreg : ∀ t, 1 ≤ t → t < 4 →
          ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = t)).card =
            [3 - (G.neighborFinset a ∩ G.neighborFinset b).card,
              3 - (G.neighborFinset a ∩ G.neighborFinset b).card,
              (G.neighborFinset a ∩ G.neighborFinset b).card].getD (t - 1) 0 := by
        intro t h1 h4
        have hsa := card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
        have hsb := card_sdiff_add_card_inter (G.neighborFinset b) (G.neighborFinset a)
        rw [inter_comm] at hsb
        interval_cases t
        · have : ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = 1)) =
              G.neighborFinset a \ G.neighborFinset b := by
            ext v
            by_cases hva : G.Adj v a <;> by_cases hvb : G.Adj v b <;>
              simp [maskL, hva, hvb, G.adj_comm a v, G.adj_comm b v, hUa v, hUb v]
          rw [this]
          simp
          omega
        · have : ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = 2)) =
              G.neighborFinset b \ G.neighborFinset a := by
            ext v
            by_cases hva : G.Adj v a <;> by_cases hvb : G.Adj v b <;>
              simp [maskL, hva, hvb, G.adj_comm a v, G.adj_comm b v, hUa v, hUb v]
          rw [this]
          simp
          omega
        · have : ((core G \ [a, b].toFinset).filter (fun v => maskL G [a, b] v = 3)) =
              G.neighborFinset a ∩ G.neighborFinset b := by
            ext v
            by_cases hva : G.Adj v a <;> by_cases hvb : G.Adj v b <;>
              simp [maskL, hva, hvb, G.adj_comm a v, G.adj_comm b v, hUa v, hUb v]
          rw [this]
          simp
      refine ⟨[a,b],_,by simp [hab], htoF, by simp [patterns,ha2,hb3],?_,hreg⟩
      simp only [regions, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
      simp only [show (3 : ℕ) ≠ 4 by decide, ite_false, List.mem_map, List.mem_range]
      exact ⟨_, by omega, rfl⟩
  · have hP0 : pivots G = ∅ := not_nonempty_iff_eq_empty.mp hPne
    refine ⟨[],[],by simp,by simp [hP0],by simp [patterns],by simp [regions],?_⟩
    intro t ht ht4
    interval_cases t <;> simp [maskL]

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
