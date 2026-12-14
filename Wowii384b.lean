module

public import Wowii384b.Certs19_43
public import Wowii384b.Certs19_29
public import Wowii384b.JointCert
public import Wowii384b.OddCycle
public import Wowii384b.EvenCycle
public import Wowii384b.Seven
public import Wowii384b.LargeTail
public import Wowii384b.FixedSample
public import Wowii384b.CaseIIComplete
public import Wowii384b.Certs17
public import Wowii384b.ManyComplete
public import Wowii384b.PetalCore
public import Wowii384b.SmallOdd
public import Wowii384b.Strata11_17

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem conjecture384b_proved_regimes (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α)
    (hT : Even (counts G).card ∨ (counts G).card ≤ 8 ∨ 44 ≤ (counts G).card) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  rcases hT with hT | hT | hT
  · exact conjecture384b_of_even G h hn hT
  · by_cases h7 : (counts G).card ≤ 7
    · exact conjecture384b_of_card_le_seven G h hn h7
    · exact conjecture384b_of_even G h hn ⟨4, by change (counts G).card = 4 + 4; omega⟩
  · by_cases ht : 54 ≤ (counts G).card
    · exact conjecture384b_of_card_ge_54 G h hn ht
    by_cases he : Even (counts G).card
    · exact conjecture384b_of_even G h hn he
    rw [Nat.even_iff] at he
    apply conjecture384b_fixed_sample G (m := (counts G).card - 1) (by omega) (by omega) (by omega)
    rw [Nat.even_iff]
    omega

theorem conjecture384b_of_card_ge_31 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) (hl : 31 ≤ (counts G).card) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  by_cases he : Even (counts G).card
  · exact conjecture384b_proved_regimes G h hn (Or.inl he)
  by_cases hu : 44 ≤ (counts G).card
  · exact conjecture384b_proved_regimes G h hn (Or.inr (Or.inr hu))
  rw [Nat.even_iff] at he
  obtain ⟨S,hs,hsize⟩ := odd_31_43 G h hl (by omega) (by omega)
  exact bound_of_feasible G hs hsize

theorem conjecture384b_of_card_ge_19 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) (hl : 19 ≤ (counts G).card) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  by_cases hu : 31 ≤ (counts G).card
  · exact conjecture384b_of_card_ge_31 G h hn hu
  by_cases he : Even (counts G).card
  · exact conjecture384b_proved_regimes G h hn (Or.inl he)
  rw [Nat.even_iff] at he
  obtain ⟨S,hs,hsize⟩ := Certs19_29.odd_19_29 G h hl (by omega) (by omega)
  exact bound_of_feasible G hs hsize


/-- Any counterexample yields a smaller verification problem on a pruned
core. The pruned graph can be disconnected. -/
theorem remaining_obstruction (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α)
    (fail : ¬ (G.kDominationNumber 2 : ℤ) ≤
      ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋) :
    ∃ (H : SimpleGraph α) (_ : DecidableRel H.Adj),
      counts H = counts G ∧ 9 ≤ (counts H).card ∧ (counts H).card ≤ 17 ∧
      (counts H).card % 2 = 1 ∧
      (∀ S, Feasible H S → 2*S.card < (counts H).card) ∧
      ((CaseIICore H ∧ (counts H).card ≤ 12*(pivots H).card + 1) ∨
       (PetalCore H ∧ (pivots H).Nonempty ∧ (counts H).card ≤ 12*(pivots H).card + 5) ∨
       (EarCore H ∧ EarKind H ∧ ((lowTri H).card = 1 → 15 ≤ (counts H).card))) := by
  have lo : 9 ≤ (counts G).card := by
    by_contra! hh
    exact fail (conjecture384b_proved_regimes G h hn (Or.inr (Or.inl (by omega))))
  have hi : (counts G).card < 19 :=
    Nat.lt_of_not_ge (fun hh => fail (conjecture384b_of_card_ge_19 G h hn hh))
  have odd : ¬ Even (counts G).card :=
    fun he => fail (conjecture384b_proved_regimes G h hn (Or.inl he))
  rw [Nat.even_iff] at odd
  rcases odd_case_reduction G h lo with ⟨S,hs,hS⟩ | ⟨H,inst,hf,he,shape⟩
  · exact (fail (bound_of_feasible G hs hS)).elim
  have eq := congrArg Finset.card he
  have bad : ∀ S, Feasible H S → 2*S.card < (counts H).card := by
    intro S hs
    by_contra! hsize
    exact fail (bound_of_feasible G (hf _ hs) (by omega))
  refine ⟨H,inst,he,by omega,by omega,by omega,bad,?_⟩
  rcases shape with c|c|c
  · exact Or.inl ⟨c,UniformCert.caseII_pivot_budget H c (by omega) bad⟩
  · have bound := UniformCert.petal_pivot_budget H c (by omega) bad
    exact Or.inr (Or.inl ⟨c,Finset.card_pos.mp (by omega),bound⟩)
  · refine Or.inr (Or.inr ⟨c, earCore_split H c, ?_⟩)
    intro hone
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hone
    by_contra! h15
    have small : (counts H).card = 9 ∨ (counts H).card = 11 ∨ (counts H).card = 13 := by omega
    rcases small with h9 | h11 | h13
    · obtain ⟨S, hS, hSc⟩ := JointEar.odd_9_one c he h9
      have := bad S hS
      omega
    · obtain ⟨S, hS, hSc⟩ := JointEar.odd_11_one c he h11
      have := bad S hS
      omega
    · obtain ⟨S, hS, hSc⟩ := JointEar.odd_13_one c he h13
      have := bad S hS
      omega

private theorem caseII_9 (G : SimpleGraph α) [DecidableRel G.Adj]
    (hII : CaseIICore G) (hcard : (counts G).card = 9) :
    ∃ S : Finset α, Feasible G S ∧ (9 + 1) / 2 ≤ S.card := by
  by_cases h1 : 1 ∈ counts G
  · obtain ⟨H, inst, hf, hc, he, e, hl⟩ := caseII_to_ear G hII h1
    let _ := inst
    obtain ⟨S, hS, hsize⟩ := JointEar.odd_9_one he hl (hc ▸ hcard)
    exact ⟨S, hf S hS, hsize⟩
  · have hge := caseII_ge_two G hII h1
    by_cases hI : (pivots G).image G.numTrianglesAtVertex = {2, 3}
    · exact caseII_9_p23 G hII hcard hge hI
    · exact caseII_9_high G hII hcard hge hI

theorem conjecture384b (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  change (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋
  by_cases h17G : (counts G).card = 17
  · obtain ⟨S, hS, hsize⟩ := Certs17.odd_17 G h h17G
    exact bound_of_feasible G hS hsize
  by_contra hfail
  obtain ⟨H, inst, hcnt, hlo, hhi, hodd, hbad, hshape⟩ := remaining_obstruction G h hn hfail
  have hn17 : (counts H).card ≠ 17 := by rw [hcnt]; exact h17G
  let _ := inst
  have closes {k : ℕ} (hk : (counts H).card = k)
      (hw : ∃ S : Finset α, Feasible H S ∧ (k + 1) / 2 ≤ S.card) : False := by
    obtain ⟨S, hS, hsize⟩ := hw
    have hlt := hbad S hS
    omega
  have hcard : (counts H).card = 9 ∨ (counts H).card = 11 ∨ (counts H).card = 13 ∨
      (counts H).card = 15 := by omega
  rcases hshape with ⟨hII, _⟩ | ⟨hP, hpiv, _⟩ | ⟨hE, _, hone⟩
  · rcases hcard with hk | hk | hk | hk
    · exact closes hk (caseII_9 H hII hk)
    · exact closes hk (caseII_11 H hII hk)
    · exact closes hk (caseII_13 H hII hk)
    · exact closes hk (caseII_15 H hII hk)
  · rcases hcard with hk | hk | hk | hk
    · exact closes hk (petal_9 H hP hk hpiv)
    · exact closes hk (petal_11 H hP hk hpiv)
    · rcases OtherBridge.petal_pivot_cases H hP hpiv with hI | hI | hI
      · exact closes hk (Strata11_17.petal_13_p2 H hP hk hI)
      · exact closes hk (Strata11_17.petal_13_p3 H hP hk hI)
      · exact closes hk (petal_13_p23 H hP hk hI)
    · rcases OtherBridge.petal_pivot_cases H hP hpiv with hI | hI | hI
      · exact closes hk (Strata11_17.petal_15_p2 H hP hk hI)
      · exact closes hk (Strata11_17.petal_15_p3 H hP hk hI)
      · exact closes hk (Strata11_17.petal_15_p23 H hP hk hI)
  · by_cases h1 : (lowTri H).card = 1
    · have h15 := hone h1
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      have hk : (counts H).card = 15 := by omega
      exact closes hk (JointEar.odd_15_one hE he hk)
    · have hm : 2 ≤ (lowTri H).card := by
        have := hE.ears_nonempty.card_pos
        omega
      rcases hcard with hk | hk | hk | hk
      · exact closes hk (JointEar.odd_9_many hE hm hk)
      · exact closes hk (JointEar.odd_11_many hE hm hk)
      · exact closes hk (JointEar.odd_13_many hE hm hk)
      · exact closes hk (JointEar.odd_15_many hE hm hk)

end WrittenOnTheWallII.GraphConjecture384b
