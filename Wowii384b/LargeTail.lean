module

public import Wowii384b.Sampling
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

def increment (i : Fin 8) : ℚ :=
  contribution (i.val + 4) - contribution (i.val + 3)

def cutoff (i : Fin 8) : ℕ := (i.val + 3).choose 2 + 1

private theorem increment_nonneg (i : Fin 8) : 0 ≤ increment i := by
  fin_cases i <;> norm_num [increment, contribution]

private theorem count_at_degree (i : Fin 8) :
    (counts G).card ≤ ((core G).filter (fun v => i.val + 4 ≤ G.degree v)).card + cutoff i := by
  let H := (counts G).filter (fun t => cutoff i ≤ t)
  let L := (counts G).filter (fun t => ¬ cutoff i ≤ t)
  let D := (core G).filter (fun v => i.val + 4 ≤ G.degree v)
  have hH : H ⊆ D.image (numTrianglesAtVertex G) := by
    intro t ht
    obtain ⟨ht, hl⟩ := mem_filter.mp ht
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    have hd : i.val + 4 ≤ G.degree v := by
      by_contra! hd
      have hu := (triangles_le_degree G v).trans
        (Nat.choose_mono 2 (show G.degree v ≤ i.val + 3 by omega))
      change G.numTrianglesAtVertex v ≤ (i.val + 3).choose 2 at hu
      unfold cutoff at hl
      omega
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_core G).mpr (by omega), hd⟩)
  have hLc : L.card ≤ cutoff i := by
    rw [← card_range (cutoff i)]
    apply card_le_card
    simp [L, subset_iff]
  have hHc : H.card ≤ D.card := (card_le_card hH).trans card_image_le
  have he : H.card + L.card = (counts G).card := card_filter_add_card_filter_not ..
  change _ ≤ D.card + _
  omega

private theorem expand_contribution (d : ℕ) (hd : 3 ≤ d) (hd' : d ≤ 11) :
    contribution d = contribution 3 + ∑ i : Fin 8, if i.val + 4 ≤ d then increment i else 0 := by
  interval_cases d <;> norm_num [Fin.sum_univ_succ, increment, contribution]

private theorem tail_expectation (hT : 54 ≤ (counts G).card) :
    (((counts G).card : ℚ) - 1) / 2 <
      ∑ v ∈ core G, contribution (min 11 (G.degree v)) := by
  classical
  let t : ℚ := (counts G).card
  let D (i : Fin 8) := (core G).filter (fun v => i.val + 4 ≤ G.degree v)
  have hbaseN := count_le_core_add_two G
  have hbase : t - 2 ≤ ((core G).card : ℚ) := by
    have hcast : t ≤ ((core G).card : ℚ) + 2 := by dsimp [t]; exact_mod_cast hbaseN
    linarith
  have hdeg (i : Fin 8) : t - cutoff i ≤ ((D i).card : ℚ) := by
    have hcast : t ≤ ((D i).card : ℚ) + cutoff i := by dsimp [t, D]; exact_mod_cast count_at_degree G i
    linarith
  have hexpand :
      (∑ v ∈ core G, contribution (min 11 (G.degree v))) =
        ((core G).card : ℚ) * contribution 3 +
          ∑ i : Fin 8, ((D i).card : ℚ) * increment i := by
    calc
      _ = ∑ v ∈ core G, (contribution 3 +
            ∑ i : Fin 8, if i.val + 4 ≤ G.degree v then increment i else 0) := by
          apply sum_congr rfl
          intro v hv
          have hm : 3 ≤ min 11 (G.degree v) := le_min (by decide) ((mem_core G).mp hv)
          rw [expand_contribution _ hm (min_le_left _ _)]
          apply congrArg (contribution 3 + ·)
          apply sum_congr rfl
          intro i _
          simp [show i.val + 4 ≤ 11 by have := i.isLt; omega]
      _ = _ := by
        rw [sum_add_distrib, sum_comm (s := core G) (t := (univ : Finset (Fin 8)))]
        simp only [sum_const, nsmul_eq_mul]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp [D, sum_const, nsmul_eq_mul]
  have hlower : (t - 2) * contribution 3 +
      ∑ i : Fin 8, (t - cutoff i) * increment i ≤
      ∑ v ∈ core G, contribution (min 11 (G.degree v)) := by
    rw [hexpand]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hbase (by norm_num [contribution])
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdeg i) (increment_nonneg i)
  apply lt_of_lt_of_le _ hlower
  have ht : (54 : ℚ) ≤ t := by dsimp [t]; exact_mod_cast hT
  change (t - 1) / 2 < _
  norm_num [Fin.sum_univ_succ, contribution, increment, cutoff, Nat.choose]
  linarith only [ht]

-- This regime uses only the degree bounds, so connectedness and order are redundant.
set_option linter.unusedVariables false in
theorem conjecture384b_of_card_ge_54 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α)
    (hT : 54 ≤ (Finset.univ.image (numTrianglesAtVertex G)).card) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  let k := ((counts G).card - 1) / 2
  have hp : 1 ≤ (counts G).card := by change 54 ≤ (counts G).card at hT; omega
  have hk : (2 * k + 1 : ℕ) ≤ (counts G).card := by dsimp [k]; omega
  have hcast : (2 : ℚ) * k + 1 ≤ ((counts G).card : ℚ) := by exact_mod_cast hk
  obtain ⟨S, hS, hs⟩ := exists_sample_ge G (k := k) (f := fun v => min 11 (G.degree v))
    (fun v _ => min_le_right _ _) (lt_of_le_of_lt (by linarith) (tail_expectation G hT))
  exact bound_of_feasible G hS (by change ((counts G).card - 1) / 2 < S.card at hs; omega)

end WrittenOnTheWallII.GraphConjecture384b
