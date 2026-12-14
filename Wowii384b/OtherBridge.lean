module

public import Wowii384b.JointCert
public import Wowii384b.EvenCycle
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.OtherBridge
open SimpleGraph Finset UniformCert JointCert

/-- Fast kernel binomial coefficient using `descFactorial / factorial`, provably equal to `Nat.choose`. -/
def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseF_eq (n k : ℕ) : chooseF n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- `pick n r = C(n, r) - C(n - 3, r) - 3 * C(n - 3, r - 1)` (independent pivot selection count). -/
def pickF (n r : ℕ) : ℕ :=
  chooseF n r - chooseF (n - 3) r - (if r = 0 then 0 else 3 * chooseF (n - 3) (r - 1))

/-- `coverage n r k b`: undrawn target with `k` ordinary neighbors and `b` fixed outside supports. -/
def covF (n r k b : ℕ) : ℕ :=
  if 2 ≤ b then chooseF (n - 1) r
  else if b = 1 then chooseF (n - 1) r - chooseF (n - 1 - k) r
  else chooseF (n - 1) r - chooseF (n - 1 - k) r -
    (if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))

/-- Exact `outside_score(n, r, k, links, tag)` from `verify_v7.py`.
`a, b, c` are the numbers of independent pivot neighbors with overlap `0, 1, 2`;
`tag` is `0` (none), `1` (`w`), `2` (`y`), `3` (`z`). -/
def outsideScoreF (n r k a b c tag : ℕ) : ℕ :=
  if a = 0 ∧ b = 0 ∧ c = 0 ∧ tag = 0 then covF n r k 0
  else
    let loss0 := chooseF (n - 1 - k) r
    let one0 := if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1)
    let loss1 := if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else loss0
    let one1 :=
      if tag = 1 ∨ tag = 3 then 0
      else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
      else one0
    let one2 :=
      if 0 < c then 0
      else if 0 < b then min one1 (if r < 2 then 0 else chooseF (n - 2 - k) (r - 2))
      else if 0 < a then min one1 (if r < 3 then 0 else k * chooseF (n - 3 - k) (r - 3))
      else one1
    let sure := b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)
    let loss2 :=
      if 2 ≤ sure then 0
      else if 1 ≤ sure ∧ 0 < a then min loss1 (if r < 2 then 0 else chooseF (n - 3 - k) (r - 2))
      else loss1
    chooseF (n - 1) r - loss2 - one2

/-- `single_capacity` using ONLY our Lean-proved `degree_four_doubling` (`4` at `d = 4`, `C(d, 2)` else). -/
def singleCapF (d : ℕ) : ℕ := if d = 4 then 4 else chooseF d 2

/-- Specification of an `other_dual` stratum (`plain`, `stub`, or `petal`). -/
structure OtherSpec where
  h : ℕ
  /-- `0` = plain, `1` = stub, `2` = petal. -/
  mode : ℕ
  pivots : List ℕ
  adjacent : Bool
  r : ℕ

/-- Compact dual certificate for `OtherSpec` (ZERO stored rows!). -/
structure OtherCert where
  /-- 7 signed integer prices: `[slot0, slot1, slot2, w, y, z, root]`. -/
  prices : List ℤ
  /-- `(rank, bound)` pairs for each of the `n` ordinary vertices. -/
  ranks : List Rank

def OtherSpec.slots (s : OtherSpec) : List ℕ :=
  let base : List ℕ := s.pivots.foldl (fun acc cnt =>
    if s.adjacent && cnt ≤ 2 then acc
    else
      let inc := if cnt = 1 then [1, 2, 0] else if cnt = 2 then [0, 2, 1] else [0, 0, 3]
      [acc.getD 0 0 + inc.getD 0 0, acc.getD 1 0 + inc.getD 1 0, acc.getD 2 0 + inc.getD 2 0]) [0, 0, 0]
  if s.adjacent then base ++ [1, 1, 1] else base ++ [0, 0, 0]

def OtherSpec.bonus (s : OtherSpec) : ℤ :=
  let pet := s.mode == 2
  let m := s.h - 1 - (if pet then 1 else 0)
  let n := m - s.pivots.length
  let den := chooseF n s.r
  let petB := if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0
  let indCount := (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).length
  let indB := indCount * pickF n s.r
  let adjB := if s.adjacent then
    den - chooseF (n - 3) s.r + (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0
  Int.ofNat (petB + indB + adjB) - Int.ofNat (den * (s.h / 2))

def OtherSpec.goal (s : OtherSpec) : List ℤ :=
  (s.slots.map Int.ofNat) ++ [if s.mode == 2 then 1 else 0]

def otherFlowVal (ps : List ℤ) (a b c tag root : ℕ) : ℤ :=
  ps.getD 0 0 * a + ps.getD 1 0 * b + ps.getD 2 0 * c +
  ps.getD 3 0 * (if tag = 1 then 1 else 0) +
  ps.getD 4 0 * (if tag = 2 then 1 else 0) +
  ps.getD 5 0 * (if tag = 3 then 1 else 0) +
  ps.getD 6 0 * root

def natAll : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | k + 1, f => f (k + 1) && natAll k f

theorem natAll_iff (n : ℕ) (f : ℕ → Bool) :
    natAll n f = true ↔ ∀ k ≤ n, f k = true := by
  induction n with
  | zero => simp [natAll]
  | succ n ih =>
    simp only [natAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact h2 k (Nat.lt_succ_iff.mp hlt)
    · intro h
      exact ⟨h (n + 1) le_rfl, fun k hk => h k (Nat.le_succ_of_le hk)⟩

/-- Smallest `n` natural numbers `≥ lo` not appearing in `excl`. -/
def expectedRanks (lo n : ℕ) (excl : List ℕ) : List ℕ :=
  (((List.range (n + excl.length)).map (· + lo)).filter fun t => !excl.contains t).take n

/-- Check every admissible `(a, b, c, tag, root, leaf, k)` on the fly in the kernel! -/
def checkOtherDualFrom (high : Bool) (s : OtherSpec) (cert : OtherCert) : Bool :=
  let pet := s.mode == 2
  let stub := s.mode == 1
  let m := s.h - 1 - (if pet then 1 else 0)
  let n := m - s.pivots.length
  let lo := if pet || (high && s.mode == 0) then 2 else 1
  let sl := s.slots
  let s0 := min 1 (sl.getD 0 0)
  let s1 := min 2 (sl.getD 1 0)
  let s2 := min 2 (sl.getD 2 0)
  let pinRank := if stub then 1 else 0
  let okOpts :=
    natAll s0 fun a =>
    natAll s1 fun b =>
    natAll s2 fun c =>
      if a + b + c > 3 then true
      else natAll 3 fun tag =>
        if (tag = 1 ∧ sl.getD 3 0 = 0) ∨ (tag = 2 ∧ sl.getD 4 0 = 0) ∨ (tag = 3 ∧ sl.getD 5 0 = 0) then true
        else
          let j := a + b + c + (if tag = 1 then 2 else if tag = 0 then 0 else 1)
          let inc := b + 2 * c + (if tag = 1 then 2 else if tag = 3 then 1 else 0)
          natAll (if pet then 1 else 0) fun root =>
          natAll (if stub then 1 else 0) fun leaf =>
            if root = 1 ∧ leaf = 1 then true
            else natAll (n - 1) fun k =>
              let d := k + j
              if d > m - 1 then true
              else if root = 0 ∧ leaf = 0 ∧ d < 4 then true
              else if leaf = 1 ∧ d ≠ 2 then true
              else if root = 1 ∧ d < 1 then true
              else if (0 < b ∧ (1 > k ∨ 1 > n - 1 - k)) ∨
                      (0 < c ∧ 2 > k) ∨
                      (0 < a ∧ 2 > n - 1 - k) then true
              else
                let cap0 := chooseF k 2 + inc + root
                let cap :=
                  if leaf = 1 then 1
                  else if root = 1 then cap0
                  else
                    let c1 := min cap0 (if j = 0 then 3 * (d - 1) / 2 else singleCapF d)
                    if j = 1 ∧ c = 1 then min c1 (chooseF k 2 + 2 - (d - 4)) else c1
                let val :=
                  if root = 1 then chooseF (n - 1) s.r
                  else if leaf = 1 then (if 0 < j then chooseF (n - 1) s.r else covF n s.r 2 1)
                  else outsideScoreF n s.r k a b c tag
                let v : ℤ := Int.ofNat val + otherFlowVal cert.prices a b c tag root
                let ep := leaf == 1
                cert.ranks.all fun rk =>
                  !(decide (rk.number ≤ cap) && (pinRank == 0 || rk.number != pinRank || ep)) ||
                  decide (rk.bound ≤ v)
  let g := s.goal
  let chargeSum := (List.range 7).foldl (fun acc i => acc + cert.prices.getD i 0 * g.getD i 0) 0
  let rankSum := (cert.ranks.map Rank.bound).sum
  decide (1 ≤ s.r ∧ s.r < n) &&
  (cert.ranks.map Rank.number == expectedRanks lo n s.pivots) &&
  okOpts &&
  decide (0 < s.bonus - chargeSum + rankSum)

def checkOtherDual := checkOtherDualFrom false

section Soundness

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

omit [Fintype α] in
/-- Helper: number of `r`-subsets of `U` missing a fixed subset `S ⊆ U` and containing `T ⊆ U \ S`. -/
theorem card_powersetCard_inter_subset {U S T : Finset α} (hS : S ⊆ U) (hT : T ⊆ U)
    (hdis : Disjoint S T) (r : ℕ) :
    ((U.powersetCard r).filter fun D => Disjoint S D ∧ T ⊆ D).card =
      if r < T.card then 0 else (U.card - S.card - T.card).choose (r - T.card) := by
  by_cases hr : r < T.card
  · rw [ite_eq_left hr, card_eq_zero, filter_eq_empty_iff]
    intro D hD ⟨_, hTD⟩
    have := card_le_card hTD
    rw [(mem_powersetCard.mp hD).2] at this
    omega
  · rw [ite_eq_right hr]
    let R := U \ (S ∪ T)
    have hST : S ∪ T ⊆ U := union_subset hS hT
    have hRcard : R.card = U.card - S.card - T.card := by
      rw [card_sdiff_of_subset hST, card_union_of_disjoint hdis]; omega
    rw [← hRcard, ← card_powersetCard]
    apply card_bij (fun D _ => D \ T)
    · intro D hD
      obtain ⟨hDp, hSD, hTD⟩ := mem_filter.mp hD
      obtain ⟨hDU, hDr⟩ := mem_powersetCard.mp hDp
      refine mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨hxD, hxT⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hDU hxD, fun h => (mem_union.mp h).elim
          (fun hs => Finset.disjoint_left.mp hSD hs hxD) hxT⟩
      · rw [card_sdiff_of_subset hTD, hDr]
    · intro D₁ hD₁ D₂ hD₂ heq
      have h1 := (mem_filter.mp hD₁).2.2
      have h2 := (mem_filter.mp hD₂).2.2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
    · intro E hE
      obtain ⟨hER, hEr⟩ := mem_powersetCard.mp hE
      have hET : Disjoint E T := Finset.disjoint_left.mpr fun x hxE hxT =>
        (mem_sdiff.mp (hER hxE)).2 (mem_union_right _ hxT)
      refine ⟨E ∪ T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hER.trans sdiff_subset) hT, ?_⟩,
        ?_, subset_union_right⟩, ?_⟩
      · rw [card_union_of_disjoint hET, hEr]; omega
      · rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_right.mpr fun x hxE hxS => (mem_sdiff.mp (hER hxE)).2 (mem_union_left _ hxS), hdis⟩
      · rw [union_sdiff_cancel_right hET]

omit [Fintype α] in
/-- Helper: number of `r`-subsets of `U` meeting `N ⊆ U` in exactly 1 element, missing `S`, and containing `T`
(where `N, S, T ⊆ U` are pairwise disjoint). -/
theorem card_powersetCard_one_hit {U N S T : Finset α} (hN : N ⊆ U) (hS : S ⊆ U) (hT : T ⊆ U)
    (hNS : Disjoint N S) (hNT : Disjoint N T) (hST : Disjoint S T) (r : ℕ) :
    ((U.powersetCard r).filter fun D => (N ∩ D).card = 1 ∧ Disjoint S D ∧ T ⊆ D).card =
      if r < T.card + 1 then 0 else N.card * (U.card - N.card - S.card - T.card).choose (r - T.card - 1) := by
  by_cases hr : r < T.card + 1
  · rw [ite_eq_left hr, card_eq_zero, filter_eq_empty_iff]
    intro D hD ⟨h1, _, hTD⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hxN : x ∈ N := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
    have hxD : x ∈ D := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hxT : x ∉ T := Finset.disjoint_left.mp hNT hxN
    have hsub : insert x T ⊆ D := insert_subset hxD hTD
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hxT, (mem_powersetCard.mp hD).2] at hle
    omega
  · rw [ite_eq_right hr]
    let R := U \ (N ∪ S ∪ T)
    have hRcard : R.card = U.card - N.card - S.card - T.card := by
      have h1 : N ∪ S ∪ T ⊆ U := union_subset (union_subset hN hS) hT
      have h2 : Disjoint (N ∪ S) T := disjoint_union_left.mpr ⟨hNT, hST⟩
      rw [card_sdiff_of_subset h1, card_union_of_disjoint h2, card_union_of_disjoint hNS]; omega
    rw [← hRcard, ← card_powersetCard, ← card_product]
    symm
    apply card_bij (fun p _ => insert p.1 (p.2 ∪ T))
    · rintro ⟨x, E⟩ hp
      obtain ⟨hxN, hEp⟩ := mem_product.mp hp
      obtain ⟨hER, hEr⟩ := mem_powersetCard.mp hEp
      have hxT : x ∉ T := Finset.disjoint_left.mp hNT hxN
      have hxE : x ∉ E := fun h => (mem_sdiff.mp (hER h)).2 (mem_union_left _ (mem_union_left _ hxN))
      have hET : Disjoint E T := Finset.disjoint_left.mpr fun z hzE hzT =>
        (mem_sdiff.mp (hER hzE)).2 (mem_union_right _ hzT)
      have hEN : Disjoint E N := Finset.disjoint_left.mpr fun z hzE hzN =>
        (mem_sdiff.mp (hER hzE)).2 (mem_union_left _ (mem_union_left _ hzN))
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (hN hxN) (union_subset (hER.trans sdiff_subset) hT), ?_⟩,
        ?_, ?_, subset_union_right.trans (subset_insert ..)⟩
      · rw [card_insert_of_notMem (by simp [hxE, hxT]), card_union_of_disjoint hET, hEr]; omega
      · have hinter : N ∩ insert x (E ∪ T) = {x} := by
          ext z; simp only [mem_inter, mem_insert, mem_union, mem_singleton]
          constructor
          · rintro ⟨hzN, rfl | hzE | hzT⟩
            · rfl
            · exact (Finset.disjoint_left.mp hEN hzE hzN).elim
            · exact (Finset.disjoint_left.mp hNT hzN hzT).elim
          · rintro rfl; exact ⟨hxN, Or.inl rfl⟩
        rw [hinter, card_singleton]
      · rw [Finset.disjoint_insert_right, Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_left.mp hNS hxN,
          Finset.disjoint_right.mpr fun z hzE hzS => (mem_sdiff.mp (hER hzE)).2 (mem_union_left _ (mem_union_right _ hzS)), hST⟩
    · rintro ⟨x₁, E₁⟩ hp₁ ⟨x₂, E₂⟩ hp₂ heq
      obtain ⟨hx₁N, hE₁p⟩ := mem_product.mp hp₁
      obtain ⟨hx₂N, hE₂p⟩ := mem_product.mp hp₂
      have hE₁R := (mem_powersetCard.mp hE₁p).1
      have hE₂R := (mem_powersetCard.mp hE₂p).1
      change insert x₁ (E₁ ∪ T) = insert x₂ (E₂ ∪ T) at heq
      have hx₁_in : x₁ ∈ insert x₂ (E₂ ∪ T) := heq ▸ mem_insert_self ..
      have hx₁₂ : x₁ = x₂ := by
        simp only [mem_insert, mem_union] at hx₁_in
        rcases hx₁_in with rfl | h | h
        · rfl
        · exact ((mem_sdiff.mp (hE₂R h)).2 (mem_union_left _ (mem_union_left _ hx₁N))).elim
        · exact (Finset.disjoint_left.mp hNT hx₁N h).elim
      subst x₂
      have hE₁E₂ : E₁ = E₂ := by
        ext z
        have hz := Finset.ext_iff.mp heq z
        simp only [mem_insert, mem_union] at hz
        constructor
        · intro hz₁
          have hzr := (mem_sdiff.mp (hE₁R hz₁)).2
          have hzx : z ≠ x₁ := fun e => hzr (mem_union_left _ (mem_union_left _ (e ▸ hx₁N)))
          have hzT : z ∉ T := fun e => hzr (mem_union_right _ e)
          rcases hz.mp (Or.inr (Or.inl hz₁)) with rfl | h | h
          · exact (hzx rfl).elim
          · exact h
          · exact (hzT h).elim
        · intro hz₂
          have hzr := (mem_sdiff.mp (hE₂R hz₂)).2
          have hzx : z ≠ x₁ := fun e => hzr (mem_union_left _ (mem_union_left _ (e ▸ hx₁N)))
          have hzT : z ∉ T := fun e => hzr (mem_union_right _ e)
          rcases hz.mpr (Or.inr (Or.inl hz₂)) with rfl | h | h
          · exact (hzx rfl).elim
          · exact h
          · exact (hzT h).elim
      exact Prod.ext rfl hE₁E₂
    · intro D hD
      obtain ⟨hDp, h1, hSD, hTD⟩ := mem_filter.mp hD
      obtain ⟨hDU, hDr⟩ := mem_powersetCard.mp hDp
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hxN : x ∈ N := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
      have hxD : x ∈ D := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
      have hxT : x ∉ T := Finset.disjoint_left.mp hNT hxN
      let E := (D.erase x) \ T
      have hER : E ⊆ R := fun z hz => by
        obtain ⟨hz1, hzT⟩ := mem_sdiff.mp hz
        obtain ⟨hzx, hzD⟩ := mem_erase.mp hz1
        refine mem_sdiff.mpr ⟨hDU hzD, fun h => ?_⟩
        rcases mem_union.mp h with h1 | hzT'
        · rcases mem_union.mp h1 with hzN | hzS
          · exact hzx (mem_singleton.mp (hx ▸ mem_inter.mpr ⟨hzN, hzD⟩ : z ∈ ({x} : Finset α)))
          · exact Finset.disjoint_left.mp hSD hzS hzD
        · exact hzT hzT'
      have hEr : E.card = r - T.card - 1 := by
        have hTsub : T ⊆ D.erase x := fun z hz => mem_erase.mpr ⟨fun e => hxT (e ▸ hz), hTD hz⟩
        rw [card_sdiff_of_subset hTsub, card_erase_of_mem hxD, hDr]; omega
      refine ⟨(x, E), mem_product.mpr ⟨hxN, mem_powersetCard.mpr ⟨hER, hEr⟩⟩, ?_⟩
      ext z; simp only [E, mem_insert, mem_union, mem_sdiff, mem_erase]
      by_cases hzx : z = x
      · subst z; simp [hxD]
      · by_cases hzT : z ∈ T
        · simp [hzx, hzT, hTD hzT]
        · simp [hzx, hzT]

/-- Structure of an adjacent `{1, 2}` pivot pair in `CaseIICore G`:
`N(p₁) = {p₂, w, y}`, `N(p₂) = {p₁, w, z}`, with `w, y, z ∈ core G \ pivots G` pairwise distinct,
`¬ G.Adj w y`, and `G.Adj w z`. -/
theorem adj_pivot_pair_shape (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hpos : ∀ v ∈ core G, 1 ≤ G.numTrianglesAtVertex v) {p₁ p₂ : α}
    (hp₁ : p₁ ∈ pivots G) (hp₂ : p₂ ∈ pivots G) (hadj : G.Adj p₁ p₂)
    (ht1 : G.numTrianglesAtVertex p₁ = 1) (ht2 : G.numTrianglesAtVertex p₂ = 2) :
    ∃ w y z, w ∈ core G \ pivots G ∧ y ∈ core G \ pivots G ∧ z ∈ core G \ pivots G ∧
      w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z := by
  classical
  obtain ⟨hp₁c, hd₁, hN₁⟩ := (mem_pivots G).mp hp₁
  obtain ⟨hp₂c, hd₂, hN₂⟩ := (mem_pivots G).mp hp₂
  have h12_ne : p₁ ≠ p₂ := hadj.ne
  -- No 3rd pivot can touch `p₁` or `p₂` (since any other pivot has count 3, and count-3 pivots touch no pivot).
  have hno_other_piv : ∀ q ∈ pivots G, q ≠ p₁ → q ≠ p₂ → ¬ G.Adj p₁ q ∧ ¬ G.Adj p₂ q := by
    intro q hq hq1 hq2
    have hqc := ((mem_pivots G).mp hq).1
    have hqt_pos := hpos q hqc
    have hqt_le := pivot_triangles_le_three G hq
    have hq_ne1 : G.numTrianglesAtVertex q ≠ 1 := fun e => hq1 (hinj hqc hp₁c (e.trans ht1.symm))
    have hq_ne2 : G.numTrianglesAtVertex q ≠ 2 := fun e => hq2 (hinj hqc hp₂c (e.trans ht2.symm))
    have hqt3 : G.numTrianglesAtVertex q = 3 := by omega
    exact ⟨fun h => pivot_count_three_not_adj_pivot G hinj hq hp₁ hqt3 h.symm,
      fun h => pivot_count_three_not_adj_pivot G hinj hq hp₂ hqt3 h.symm⟩
  -- Every neighbor of `p₁` other than `p₂` lies in `core G \ pivots G`, and similarly for `p₂`.
  have hN₁_U : ∀ u ∈ (G.neighborFinset p₁).erase p₂, u ∈ core G \ pivots G := fun u hu => by
    obtain ⟨hup2, huN⟩ := mem_erase.mp hu
    have huc : u ∈ core G := (mem_filter.mp (hN₁ ▸ huN)).1
    have hup1 : u ≠ p₁ := ((G.mem_neighborFinset ..).mp huN).ne.symm
    exact mem_sdiff.mpr ⟨huc, fun hp => (hno_other_piv u hp hup1 hup2).1 ((G.mem_neighborFinset ..).mp huN)⟩
  have hN₂_U : ∀ u ∈ (G.neighborFinset p₂).erase p₁, u ∈ core G \ pivots G := fun u hu => by
    obtain ⟨hup1, huN⟩ := mem_erase.mp hu
    have huc : u ∈ core G := (mem_filter.mp (hN₂ ▸ huN)).1
    have hup2 : u ≠ p₂ := ((G.mem_neighborFinset ..).mp huN).ne.symm
    exact mem_sdiff.mpr ⟨huc, fun hp => (hno_other_piv u hp hup1 hup2).2 ((G.mem_neighborFinset ..).mp huN)⟩
  have hc1 : ((G.neighborFinset p₁).erase p₂).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hadj), G.card_neighborFinset_eq_degree, hd₁]
  have hc2 : ((G.neighborFinset p₂).erase p₁).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hadj.symm), G.card_neighborFinset_eq_degree, hd₂]
  obtain ⟨a, b, hab, h1_eq⟩ := card_eq_two.mp hc1
  obtain ⟨c, d, hcd, h2_eq⟩ := card_eq_two.mp hc2
  have hN₁_eq : G.neighborFinset p₁ = {p₂, a, b} := by
    rw [← insert_erase ((G.mem_neighborFinset ..).mpr hadj), h1_eq]
  have hN₂_eq : G.neighborFinset p₂ = {p₁, c, d} := by
    rw [← insert_erase ((G.mem_neighborFinset ..).mpr hadj.symm), h2_eq]
  -- Count triangles of a degree-3 vertex `v` with `neighborFinset v = {x, y, z}`:
  -- equals `(if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0)`!
  have tri_deg3 (v x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hNv : G.neighborFinset v = {x, y, z}) :
      G.numTrianglesAtVertex v =
        (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
    have hvx : G.Adj v x := (G.mem_neighborFinset ..).mp (hNv ▸ by simp)
    have hvy : G.Adj v y := (G.mem_neighborFinset ..).mp (hNv ▸ by simp)
    have hvz : G.Adj v z := (G.mem_neighborFinset ..).mp (hNv ▸ by simp)
    have himg : (trianglesThrough G v).image (fun s => s.erase v) =
        (({({x, y} : Finset α), {x, z}, {y, z}} : Finset (Finset α)).filter fun e =>
          (e = {x, y} ∧ G.Adj x y) ∨ (e = {x, z} ∧ G.Adj x z) ∨ (e = {y, z} ∧ G.Adj y z)) := by
      ext e; simp only [mem_image, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp ht
        have h2 : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.card_eq]
        obtain ⟨u₁, u₂, hu12, hte⟩ := card_eq_two.mp h2
        have hu1e : u₁ ∈ t.erase v := by rw [hte]; simp
        have hu2e : u₂ ∈ t.erase v := by rw [hte]; simp
        have hu1t : u₁ ∈ t := mem_of_mem_erase hu1e
        have hu2t : u₂ ∈ t := mem_of_mem_erase hu2e
        have hv1 : G.Adj v u₁ := hcl.isClique hvt hu1t (ne_of_mem_erase hu1e).symm
        have hv2 : G.Adj v u₂ := hcl.isClique hvt hu2t (ne_of_mem_erase hu2e).symm
        have h12 : G.Adj u₁ u₂ := hcl.isClique hu1t hu2t hu12
        have h1m : u₁ ∈ ({x, y, z} : Finset α) := hNv ▸ (G.mem_neighborFinset ..).mpr hv1
        have h2m : u₂ ∈ ({x, y, z} : Finset α) := hNv ▸ (G.mem_neighborFinset ..).mpr hv2
        simp only [mem_insert, mem_singleton] at h1m h2m
        rw [hte]
        rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2 <;> subst u₁ <;> subst u₂
        · exact (hu12 rfl).elim
        · exact ⟨Or.inl rfl, Or.inl ⟨rfl, h12⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inl (pair_comm y x), Or.inl ⟨pair_comm y x, h12.symm⟩⟩
        · exact (hu12 rfl).elim
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inr (Or.inl (pair_comm z x)), Or.inr (Or.inl ⟨pair_comm z x, h12.symm⟩)⟩
        · exact ⟨Or.inr (Or.inr (pair_comm z y)), Or.inr (Or.inr ⟨pair_comm z y, h12.symm⟩)⟩
        · exact (hu12 rfl).elim
      · rintro ⟨_, (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
        · exact ⟨{v, x, y}, triangle_mem G hvx hvy h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hvx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hvy.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{v, x, z}, triangle_mem G hvx hvz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hvx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hvz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{v, y, z}, triangle_mem G hvy hvz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hvy.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hvz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
    have hinj : Set.InjOn (fun s : Finset α => s.erase v) ↑(trianglesThrough G v) := by
      intro s₁ hs₁ s₂ hs₂ heq
      change s₁.erase v = s₂.erase v at heq
      have hv1 := ((mem_trianglesThrough G).mp hs₁).2
      have hv2 := ((mem_trianglesThrough G).mp hs₂).2
      rw [← insert_erase hv1, ← insert_erase hv2, heq]
    have hcard_eq : G.numTrianglesAtVertex v = ((trianglesThrough G v).image (fun s => s.erase v)).card := by
      change (trianglesThrough G v).card = _
      exact (card_image_of_injOn hinj).symm
    rw [hcard_eq, himg]
    have hp12 : ({x, y} : Finset α) ≠ {x, z} := fun e => by
      have : y ∈ ({x, z} : Finset α) := e ▸ by simp
      simp [hxy.symm, hyz] at this
    have hp13 : ({x, y} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    have hp23 : ({x, z} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    rw [filter_insert, filter_insert, filter_singleton]
    have h1 : ({x, y} : Finset α) ∉ ({({x, z} : Finset α), {y, z}} : Finset (Finset α)) := by simp [hp12, hp13]
    have h2 : ({x, z} : Finset α) ∉ ({{y, z}} : Finset (Finset α)) := by simp [hp23]
    by_cases hxyA : G.Adj x y <;> by_cases hxzA : G.Adj x z <;> by_cases hyzA : G.Adj y z <;>
      simp [hxyA, hxzA, hyzA, hp12, hp13, hp23, hp12.symm, hp13.symm, hp23.symm]
  have ha_er : a ∈ (G.neighborFinset p₁).erase p₂ := h1_eq ▸ by simp
  have hb_er : b ∈ (G.neighborFinset p₁).erase p₂ := h1_eq ▸ by simp
  have hc_er : c ∈ (G.neighborFinset p₂).erase p₁ := h2_eq ▸ by simp
  have hd_er : d ∈ (G.neighborFinset p₂).erase p₁ := h2_eq ▸ by simp
  have ht1_eq := tri_deg3 p₁ p₂ a b (ne_of_mem_erase ha_er).symm (ne_of_mem_erase hb_er).symm hab hN₁_eq
  have ht2_eq := tri_deg3 p₂ p₁ c d (ne_of_mem_erase hc_er).symm (ne_of_mem_erase hd_er).symm hcd hN₂_eq
  rw [ht1] at ht1_eq
  rw [ht2] at ht2_eq
  -- From `ht2_eq = 2`, at least ONE of `c, d` is adjacent to `p₁`!
  have hex_cd : G.Adj p₁ c ∨ G.Adj p₁ d := by
    by_contra h; push Not at h; by_cases hcdA : G.Adj c d <;> simp [h.1, h.2, hcdA] at ht2_eq
  -- Helper: given `w ∈ {a, b} ∩ {c, d}`, `y` the other of `{a, b}`, `z` the other of `{c, d}`, close!
  have finish (w y z : α) (hw1 : w ∈ (G.neighborFinset p₁).erase p₂) (hy1 : y ∈ (G.neighborFinset p₁).erase p₂)
      (hz2 : z ∈ (G.neighborFinset p₂).erase p₁) (hwy : w ≠ y) (hwz : w ≠ z)
      (hN1' : G.neighborFinset p₁ = {p₂, w, y}) (hN2' : G.neighborFinset p₂ = {p₁, w, z}) :
      ∃ w y z, w ∈ core G \ pivots G ∧ y ∈ core G \ pivots G ∧ z ∈ core G \ pivots G ∧
        w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
        G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
        ¬ G.Adj w y ∧ G.Adj w z := by
    have hp2w : G.Adj p₂ w := (G.mem_neighborFinset ..).mp (hN2' ▸ by simp)
    have hp1w : G.Adj p₁ w := (G.mem_neighborFinset ..).mp (hN1' ▸ by simp)
    have ht1' := tri_deg3 p₁ p₂ w y (ne_of_mem_erase hw1).symm (ne_of_mem_erase hy1).symm hwy hN1'
    have ht2' := tri_deg3 p₂ p₁ w z hp1w.ne (ne_of_mem_erase hz2).symm hwz hN2'
    rw [ht1, ite_eq_left hp2w] at ht1'
    have hnot_p2y : ¬ G.Adj p₂ y := fun h => by rw [ite_eq_left h] at ht1'; split_ifs at ht1' <;> omega
    have hnot_wy : ¬ G.Adj w y := fun h => by rw [ite_eq_left h, ite_eq_right hnot_p2y] at ht1'; omega
    have hyz : y ≠ z := fun e => hnot_p2y (e ▸ (G.mem_neighborFinset ..).mp (hN2' ▸ by simp))
    have hnot_p1z : ¬ G.Adj p₁ z := fun h => by
      have hz_in : z ∈ ({p₂, w, y} : Finset α) := hN1' ▸ (G.mem_neighborFinset ..).mpr h
      simp only [mem_insert, mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hz2)).ne rfl
      · exact hwz rfl
      · exact hyz rfl
    rw [ht2, ite_eq_left hp1w, ite_eq_right hnot_p1z] at ht2'
    have hwz_adj : G.Adj w z := by by_contra h; simp [h] at ht2'
    exact ⟨w, y, z, hN₁_U w hw1, hN₁_U y hy1, hN₂_U z hz2, hwy, hwz, hyz, hN1', hN2', hnot_wy, hwz_adj⟩
  rcases hex_cd with hp1c | hp1d
  · have hc_in : c ∈ ({p₂, a, b} : Finset α) := hN₁_eq ▸ (G.mem_neighborFinset ..).mpr hp1c
    simp only [mem_insert, mem_singleton] at hc_in
    rcases hc_in with rfl | rfl | rfl
    · exact (((G.mem_neighborFinset ..).mp (mem_of_mem_erase hc_er)).ne rfl).elim
    · exact finish c b d ha_er hb_er hd_er hab hcd hN₁_eq hN₂_eq
    · exact finish c a d hb_er ha_er hd_er hab.symm hcd
        (by rw [hN₁_eq]; ext u; simp; tauto) hN₂_eq
  · have hd_in : d ∈ ({p₂, a, b} : Finset α) := hN₁_eq ▸ (G.mem_neighborFinset ..).mpr hp1d
    simp only [mem_insert, mem_singleton] at hd_in
    rcases hd_in with rfl | rfl | rfl
    · exact (((G.mem_neighborFinset ..).mp (mem_of_mem_erase hd_er)).ne rfl).elim
    · exact finish d b c ha_er hb_er hc_er hab hcd.symm hN₁_eq
        (by rw [hN₂_eq]; ext u; simp; tauto)
    · exact finish d a c hb_er ha_er hc_er hab.symm hcd.symm
        (by rw [hN₁_eq]; ext u; simp; tauto) (by rw [hN₂_eq]; ext u; simp; tauto)

omit [Fintype α] [DecidableRel G.Adj] in
/-- Universal rank-domination lemma: if `f : α → ℕ` is injective on `U` and `rs` is a list of
length `U.card` such that every `t ∈ U.image f` with `t < rs[i]` appears earlier in `rs`,
there exists `vs : List α` with `vs.Nodup`, `vs.toFinset = U`, `r ≤ f v` pointwise,
and if `rs` is strictly increasing and `f v ≥ lo` on `U`, then `r = lo` pairs only with `f v = lo` when `lo ∈ U.image f`. -/
theorem exists_rank_matching {U : Finset α} {f : α → ℕ} (hinj : Set.InjOn f U)
    {rs : List ℕ} (hlen : rs.length = U.card)
    (hcover : ∀ i (hi : i < rs.length), ∀ t : ℕ, t ∈ U.image f → t < rs[i] →
      ∃ (j : ℕ) (hj : j < i), t = rs[j]'(lt_trans hj hi))
    {lo : ℕ} (hlo : ∀ v ∈ U, lo ≤ f v) (hr_lo : ∀ r ∈ rs, lo ≤ r) (hstrict : rs.Pairwise (· < ·)) :
    ∃ vs : List α, vs.Nodup ∧ vs.toFinset = U ∧
      List.Forall₂ (fun r v => r ≤ f v ∧ (r = lo → lo ∈ U.image f → f v = lo)) rs vs := by
  let ts := (U.image f).sort (· ≤ ·)
  have hts_len : ts.length = U.card := by
    rw [Finset.length_sort, card_image_of_injOn hinj]
  have hts_strict : ts.Pairwise (· < ·) := ((U.image f).sortedLT_sort).pairwise
  -- Key: for every `i < rs.length`, `rs[i] ≤ ts[i]`!
  have hle : ∀ i (hi : i < rs.length), rs[i] ≤ ts[i]'(by omega) := by
    intro i hi
    by_contra! hlt
    have hsub : ((range (i + 1)).image fun k => if hk : k < ts.length then ts[k] else 0) ⊆
        (range i).image fun j => if hj : j < rs.length then rs[j] else 0 := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
      have hk_lt : k < i + 1 := mem_range.mp hk
      have hk_ts : k < ts.length := by omega
      simp only [hk_ts, ↓reduceDIte]
      have ht_mem : ts[k] ∈ U.image f := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hk_ts)
      have ht_le : ts[k] ≤ ts[i]'(by omega) := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk_lt) with rfl | hki
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hts_strict) k i hk_ts (by omega) hki)
      obtain ⟨j, hji, htj⟩ := hcover i hi ts[k] ht_mem (lt_of_le_of_lt ht_le hlt)
      refine mem_image.mpr ⟨j, mem_range.mpr hji, ?_⟩
      have hj_rs : j < rs.length := by omega
      simp [hj_rs, htj]
    have hc1 : ((range (i + 1)).image fun k => if hk : k < ts.length then ts[k] else 0).card = i + 1 := by
      rw [card_image_of_injOn, card_range]
      intro a ha b hb heq
      have ha' : a < ts.length := by have := mem_range.mp ha; omega
      have hb' : b < ts.length := by have := mem_range.mp hb; omega
      simp only [ha', hb', ↓reduceDIte] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (ne_of_lt ((List.pairwise_iff_getElem.mp hts_strict) a b ha' hb' h)) heq
      · exact (ne_of_gt ((List.pairwise_iff_getElem.mp hts_strict) b a hb' ha' h)) heq
    have hc2 : ((range i).image fun j => if hj : j < rs.length then rs[j] else 0).card ≤ i :=
      card_image_le.trans (by simp)
    have := card_le_card hsub
    omega
  -- Map each `t ∈ ts` back to its unique `v ∈ U` with `f v = t` via `ts.attach`!
  classical
  let vs : List α := ts.attach.map fun ⟨t, ht⟩ =>
    (mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp ht)).choose
  have hvs_len : vs.length = U.card := by simp [vs, hts_len]
  have hvs_mem : ∀ (i : ℕ) (hi : i < vs.length),
      vs[i] ∈ U ∧ f vs[i] = ts[i]'(by omega) := by
    intro i hi
    have hi_ts : i < ts.length := by omega
    have hget : vs[i] = (mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hi_ts))).choose := by
      simp [vs]
    rw [hget]
    exact (mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hi_ts))).choose_spec
  have hvs_nd : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp only at heq
    have h1 := (hvs_mem i.val i.isLt).2
    have h2 := (hvs_mem j.val j.isLt).2
    have hts_eq : ts[i.val]'(by have := i.isLt; omega) = ts[j.val]'(by have := j.isLt; omega) := by
      rw [← h1, ← h2, heq]
    have hts_nd : ts.Nodup := (U.image f).sort_nodup (· ≤ ·)
    have hval := (List.nodup_iff_injective_getElem.mp hts_nd)
      (a₁ := ⟨i.val, by have := i.isLt; omega⟩) (a₂ := ⟨j.val, by have := j.isLt; omega⟩) hts_eq
    exact Fin.ext (congrArg (Fin.val (n := ts.length)) hval)
  have hvs_set : vs.toFinset = U := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
      exact (hvs_mem i hi).1
    · rw [List.toFinset_card_of_nodup hvs_nd, hvs_len]
  refine ⟨vs, hvs_nd, hvs_set, ?_⟩
  have forall2_of_get : ∀ (l₁ : List ℕ) (l₂ : List α), l₁.length = l₂.length →
      (∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i] ≤ f l₂[i] ∧ (l₁[i] = lo → lo ∈ U.image f → f l₂[i] = lo)) →
      List.Forall₂ (fun r v => r ≤ f v ∧ (r = lo → lo ∈ U.image f → f v = lo)) l₁ l₂ := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ hl _; cases l₂ with
      | nil => exact List.Forall₂.nil
      | cons _ _ => simp at hl
    | cons a l₁ ih =>
      intro l₂ hl hget; cases l₂ with
      | nil => simp at hl
      | cons b l₂ =>
        refine List.Forall₂.cons (hget 0 (by simp) (by simp)) (ih l₂ (by simpa using hl) ?_)
        intro i h1 h2
        exact hget (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)
  refine forall2_of_get rs vs (by omega) fun i hi1 hi2 => ?_
  rw [(hvs_mem i hi2).2]
  refine ⟨hle i hi1, fun hreq hlo_mem => ?_⟩
  have hts0_le : ts[0]'(by omega) ≤ lo := by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (r := (· ≤ ·))).mpr hlo_mem)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hjeq.le
    · exact (le_of_lt ((List.pairwise_iff_getElem.mp hts_strict) 0 j (by omega) hj hjpos)).trans hjeq.le
  have hi0 : i = 0 := by
    by_contra hne
    have h0i : 0 < i := Nat.pos_of_ne_zero hne
    have hlt := (List.pairwise_iff_getElem.mp hstrict) 0 i (by omega) hi1 h0i
    have h0lo := hr_lo rs[0] (List.getElem_mem (by omega))
    omega
  subst hi0
  have h0ts : 0 < ts.length := by omega
  have hv0 : ts[0]'h0ts ∈ U.image f := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem h0ts)
  obtain ⟨v0, hv0U, hv0eq⟩ := mem_image.mp hv0
  have := hlo v0 hv0U
  omega

/-- Overlap-slot count of an independent degree-3 pivot `p` with `N(p) ⊆ U`:
the counts `(a, b, c)` of `v ∈ N(p)` having `|(N(v) ∩ U) ∩ N(p)| = 0, 1, 2` equal
`(1, 2, 0)` for `t(p) = 1`, `(0, 2, 1)` for `t(p) = 2`, `(0, 0, 3)` for `t(p) = 3`. -/
theorem ind_pivot_overlap_slots {U : Finset α} {p : α}
    (hp : p ∈ pivots G) (hNU : G.neighborFinset p ⊆ U)
    (ht_pos : 1 ≤ G.numTrianglesAtVertex p) :
    let Np := G.neighborFinset p
    let ov (v : α) := ((G.neighborFinset v ∩ U) ∩ Np).card
    ((Np.filter fun v => ov v = 0).card,
     (Np.filter fun v => ov v = 1).card,
     (Np.filter fun v => ov v = 2).card) =
      if G.numTrianglesAtVertex p = 1 then (1, 2, 0)
      else if G.numTrianglesAtVertex p = 2 then (0, 2, 1)
      else (0, 0, 3) := by
  classical
  dsimp only
  obtain ⟨hpc, hd3, _⟩ := (mem_pivots G).mp hp
  have hcard3 : (G.neighborFinset p).card = 3 := by rw [G.card_neighborFinset_eq_degree, hd3]
  obtain ⟨x, y, z, hxy, hxz, hyz, hNp⟩ := card_eq_three.mp hcard3
  have hxU : x ∈ U := hNU (hNp ▸ by simp)
  have hyU : y ∈ U := hNU (hNp ▸ by simp)
  have hzU : z ∈ U := hNU (hNp ▸ by simp)
  -- Express `ov u` for `u ∈ {x, y, z}` in terms of the 3 indicator bits `(G.Adj x y, G.Adj x z, G.Adj y z)`!
  have ov_eq (u a b : α) (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
      (hNp' : G.neighborFinset p = {u, a, b}) (haU : a ∈ U) (hbU : b ∈ U) :
      ((G.neighborFinset u ∩ U) ∩ G.neighborFinset p).card =
        (if G.Adj u a then 1 else 0) + (if G.Adj u b then 1 else 0) := by
    have hset : (G.neighborFinset u ∩ U) ∩ G.neighborFinset p =
        ({a, b} : Finset α).filter (G.Adj u) := by
      ext w; simp only [hNp', mem_inter, mem_filter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨huw, _⟩, rfl | rfl | rfl⟩
        · exact (huw.ne rfl).elim
        · exact ⟨Or.inl rfl, huw⟩
        · exact ⟨Or.inr rfl, huw⟩
      · rintro ⟨rfl | rfl, huw⟩
        · exact ⟨⟨huw, haU⟩, Or.inr (Or.inl rfl)⟩
        · exact ⟨⟨huw, hbU⟩, Or.inr (Or.inr rfl)⟩
    rw [hset, filter_insert, filter_singleton]
    by_cases h1 : G.Adj u a <;> by_cases h2 : G.Adj u b <;> simp [h1, h2, hab]
  have ov_x := ov_eq x y z hxy hxz hyz hNp hyU hzU
  have ov_y := ov_eq y x z hxy.symm hyz hxz (by rw [hNp]; ext w; simp; tauto) hxU hzU
  have ov_z := ov_eq z x y hxz.symm hyz.symm hxy (by rw [hNp]; ext w; simp; tauto) hxU hyU
  -- Also express `G.numTrianglesAtVertex p` as the sum of the same 3 bits!
  have ht_eq : G.numTrianglesAtVertex p =
      (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
    have hpx : G.Adj p x := (G.mem_neighborFinset ..).mp (hNp ▸ by simp)
    have hpy : G.Adj p y := (G.mem_neighborFinset ..).mp (hNp ▸ by simp)
    have hpz : G.Adj p z := (G.mem_neighborFinset ..).mp (hNp ▸ by simp)
    have himg : (trianglesThrough G p).image (fun s => s.erase p) =
        (({({x, y} : Finset α), {x, z}, {y, z}} : Finset (Finset α)).filter fun e =>
          (e = {x, y} ∧ G.Adj x y) ∨ (e = {x, z} ∧ G.Adj x z) ∨ (e = {y, z} ∧ G.Adj y z)) := by
      ext e; simp only [mem_image, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨hcl, hpt⟩ := (mem_trianglesThrough G).mp ht
        have h2 : (t.erase p).card = 2 := by rw [card_erase_of_mem hpt, hcl.card_eq]
        obtain ⟨u₁, u₂, hu12, hte⟩ := card_eq_two.mp h2
        have hu1e : u₁ ∈ t.erase p := by rw [hte]; simp
        have hu2e : u₂ ∈ t.erase p := by rw [hte]; simp
        have hu1t := mem_of_mem_erase hu1e; have hu2t := mem_of_mem_erase hu2e
        have h12 : G.Adj u₁ u₂ := hcl.isClique hu1t hu2t hu12
        have h1m : u₁ ∈ ({x, y, z} : Finset α) :=
          hNp ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hpt hu1t (ne_of_mem_erase hu1e).symm)
        have h2m : u₂ ∈ ({x, y, z} : Finset α) :=
          hNp ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hpt hu2t (ne_of_mem_erase hu2e).symm)
        simp only [mem_insert, mem_singleton] at h1m h2m; rw [hte]
        rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2 <;> subst u₁ <;> subst u₂
        · exact (hu12 rfl).elim
        · exact ⟨Or.inl rfl, Or.inl ⟨rfl, h12⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inl (pair_comm y x), Or.inl ⟨pair_comm y x, h12.symm⟩⟩
        · exact (hu12 rfl).elim
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr ⟨rfl, h12⟩)⟩
        · exact ⟨Or.inr (Or.inl (pair_comm z x)), Or.inr (Or.inl ⟨pair_comm z x, h12.symm⟩)⟩
        · exact ⟨Or.inr (Or.inr (pair_comm z y)), Or.inr (Or.inr ⟨pair_comm z y, h12.symm⟩)⟩
        · exact (hu12 rfl).elim
      · rintro ⟨_, (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)⟩
        · exact ⟨{p, x, y}, triangle_mem G hpx hpy h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hpx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hpy.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{p, x, z}, triangle_mem G hpx hpz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hpx.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hpz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
        · exact ⟨{p, y, z}, triangle_mem G hpy hpz h, by
            ext u; simp only [mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨hpy.ne.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hpz.ne.symm, Or.inr (Or.inr rfl)⟩⟩
    have hinj : Set.InjOn (fun s : Finset α => s.erase p) ↑(trianglesThrough G p) := fun s₁ hs₁ s₂ hs₂ heq => by
      change s₁.erase p = s₂.erase p at heq
      rw [← insert_erase ((mem_trianglesThrough G).mp hs₁).2, ← insert_erase ((mem_trianglesThrough G).mp hs₂).2, heq]
    have hc_eq : G.numTrianglesAtVertex p = ((trianglesThrough G p).image (fun s => s.erase p)).card := by
      change (trianglesThrough G p).card = _; exact (card_image_of_injOn hinj).symm
    have hp12 : ({x, y} : Finset α) ≠ {x, z} := fun e => by
      have : y ∈ ({x, z} : Finset α) := e ▸ by simp
      simp [hxy.symm, hyz] at this
    have hp13 : ({x, y} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    have hp23 : ({x, z} : Finset α) ≠ {y, z} := fun e => by
      have : x ∈ ({y, z} : Finset α) := e ▸ by simp
      simp [hxy, hxz] at this
    rw [hc_eq, himg, filter_insert, filter_insert, filter_singleton]
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;>
      simp [h1, h2, h3, hp12, hp13, hp23, hp12.symm, hp13.symm, hp23.symm]
  -- Evaluate `(card (Np.filter ...))` cleanly using a helper that doesn't rewrite `Np` inside `ov`!
  have hfilt (P : α → Prop) [DecidablePred P] :
      ((G.neighborFinset p).filter P).card =
        (if P x then 1 else 0) + (if P y then 1 else 0) + (if P z then 1 else 0) := by
    rw [hNp, filter_insert, filter_insert, filter_singleton]
    by_cases hx : P x <;> by_cases hy : P y <;> by_cases hz : P z <;>
      simp [hx, hy, hz, hxy, hxz, hyz]
  rw [hfilt, hfilt, hfilt]
  simp only [ov_x, ov_y, ov_z]
  rw [ht_eq] at ht_pos ⊢
  have hsym1 : G.Adj y x ↔ G.Adj x y := G.adj_comm y x
  have hsym2 : G.Adj z x ↔ G.Adj x z := G.adj_comm z x
  have hsym3 : G.Adj z y ↔ G.Adj y z := G.adj_comm z y
  simp only [hsym1, hsym2, hsym3]
  by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;>
    simp [h1, h2, h3] at ht_pos ⊢

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem outsideScoreF_le_of_bounds {n r k a b c tag av kpt f0 f1 : ℕ}
    (hav : av = chooseF (n - 1) r)
    (hmaster : av ≤ kpt + f0 + f1)
    (hf0_0 : f0 ≤ chooseF (n - 1 - k) r)
    (hf0_t1 : tag = 1 → f0 ≤ if r = 0 then 0 else chooseF (n - 2 - k) (r - 1))
    (hf0_s2 : 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) → f0 = 0)
    (hf0_s1 : 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) → 0 < a →
      f0 ≤ if r < 2 then 0 else chooseF (n - 3 - k) (r - 2))
    (hf1_0 : f1 ≤ if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))
    (hf1_t13 : tag = 1 ∨ tag = 3 → f1 = 0)
    (hf1_t2 : tag = 2 → f1 ≤ if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
    (hf1_c : 0 < c → f1 = 0)
    (hf1_b : 0 < b → f1 ≤ if r < 2 then 0 else chooseF (n - 2 - k) (r - 2))
    (hf1_a : 0 < a → f1 ≤ if r < 3 then 0 else k * chooseF (n - 3 - k) (r - 3)) :
    outsideScoreF n r k a b c tag ≤ kpt := by
  have hsub : ∀ {l o : ℕ}, f0 ≤ l → f1 ≤ o → av - l - o ≤ kpt := by intro l o hl ho; omega
  unfold outsideScoreF
  by_cases hzero : a = 0 ∧ b = 0 ∧ c = 0 ∧ tag = 0
  · rw [ite_eq_left hzero]; unfold covF
    simp only [Nat.not_le.mpr (show 0 < 2 by decide), ↓reduceIte, zero_ne_one]
    rw [← hav]; exact hsub hf0_0 hf1_0
  · rw [ite_eq_right hzero]; dsimp only
    rw [← hav]
    have hl1 : f0 ≤ if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else chooseF (n - 1 - k) r := by
      by_cases ht1 : tag = 1
      · rw [ite_eq_left ht1]; exact hf0_t1 ht1
      · rw [ite_eq_right ht1]; exact hf0_0
    have hl2 : f0 ≤ if 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) then 0
        else if 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) ∧ 0 < a then
          min (if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else chooseF (n - 1 - k) r)
            (if r < 2 then 0 else chooseF (n - 3 - k) (r - 2))
        else if tag = 1 then (if r = 0 then 0 else chooseF (n - 2 - k) (r - 1)) else chooseF (n - 1 - k) r := by
      by_cases hs2 : 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)
      · rw [ite_eq_left hs2]; exact (hf0_s2 hs2).le
      · rw [ite_eq_right hs2]
        by_cases hs1 : 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0) ∧ 0 < a
        · rw [ite_eq_left hs1]; exact le_min hl1 (hf0_s1 hs1.1 hs1.2)
        · rw [ite_eq_right hs1]; exact hl1
    have ho1 : f1 ≤ if tag = 1 ∨ tag = 3 then 0
        else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
        else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1) := by
      by_cases ht13 : tag = 1 ∨ tag = 3
      · rw [ite_eq_left ht13]; exact (hf1_t13 ht13).le
      · rw [ite_eq_right ht13]
        by_cases ht2 : tag = 2
        · rw [ite_eq_left ht2]; exact hf1_t2 ht2
        · rw [ite_eq_right ht2]; exact hf1_0
    have ho2 : f1 ≤ if 0 < c then 0
        else if 0 < b then min (if tag = 1 ∨ tag = 3 then 0
            else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
            else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))
          (if r < 2 then 0 else chooseF (n - 2 - k) (r - 2))
        else if 0 < a then min (if tag = 1 ∨ tag = 3 then 0
            else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
            else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1))
          (if r < 3 then 0 else k * chooseF (n - 3 - k) (r - 3))
        else if tag = 1 ∨ tag = 3 then 0
          else if tag = 2 then (if r < 2 then 0 else k * chooseF (n - 2 - k) (r - 2))
          else if r = 0 then 0 else k * chooseF (n - 1 - k) (r - 1) := by
      by_cases hc : 0 < c
      · rw [ite_eq_left hc]; exact (hf1_c hc).le
      · rw [ite_eq_right hc]
        by_cases hb : 0 < b
        · rw [ite_eq_left hb]; exact le_min ho1 (hf1_b hb)
        · rw [ite_eq_right hb]
          by_cases ha : 0 < a
          · rw [ite_eq_left ha]; exact le_min ho1 (hf1_a ha)
          · rw [ite_eq_right ha]; exact ho1
    exact hsub hl2 ho2

/-- Core per-vertex delayed-pivot soundness bound:
for any ordinary vertex `v ∈ U`, `outsideScoreF` lower-bounds the number of `r`-draws keeping `v`. -/
theorem outsideScore_le_kept {U P_ind : Finset α} {v : α} {r : ℕ}
    (hvU : v ∈ U) (hUP : Disjoint U P_ind)
    (hP_deg : ∀ q ∈ P_ind, G.degree q = 3 ∧ G.neighborFinset q ⊆ U)
    (adj : Bool) (p₁ p₂ w y z : α)
    (hadj_hyp : adj = true →
      p₁ ∉ U ∧ p₂ ∉ U ∧ p₁ ∉ P_ind ∧ p₂ ∉ P_ind ∧ p₁ ≠ p₂ ∧
      w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z)
    (prop : Finset α → Finset α)
    (hprop_U : ∀ D ∈ U.powersetCard r, prop D ∩ U = U \ D)
    (hprop_P : ∀ D ∈ U.powersetCard r, prop D ∩ P_ind =
      P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card)
    (hprop_adj : adj = true → ∀ D ∈ U.powersetCard r,
      prop D ∩ {p₁, p₂} =
        if w ∈ D ∧ y ∈ D ∧ z ∈ D then {p₁, p₂}
        else if y ∈ D then {p₁}
        else if z ∈ D then {p₂}
        else if w ∈ D then {p₁}
        else ∅) :
    let N_U := G.neighborFinset v ∩ U
    let P_v := P_ind.filter (G.Adj v)
    let a := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 0).card
    let b := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1).card
    let c := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2).card
    let tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
    outsideScoreF U.card r N_U.card a b c tag ≤
      ((U.powersetCard r).filter fun D => v ∈ kept G (prop D)).card := by
  dsimp only
  set A := U.powersetCard r
  set N_U := G.neighborFinset v ∩ U
  set P_v := P_ind.filter (G.Adj v)
  set P0 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 0
  set P1 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1
  set P2 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2
  set a := P0.card
  set b := P1.card
  set c := P2.card
  set tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
  set Av := A.filter fun D => v ∉ D
  set Av0 := Av.filter fun D => (N_U ∩ D).card = 0
  set Av1 := Av.filter fun D => (N_U ∩ D).card = 1
  set fail0 := Av0.filter fun D => v ∉ kept G (prop D)
  set fail1 := Av1.filter fun D => v ∉ kept G (prop D)
  have hv_notNU : v ∉ N_U := fun h => ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1).ne rfl
  have hNU_sub : N_U ⊆ U := inter_subset_right
  -- Step 1: `Av.card = C(n - 1, r)`, `Av0.card = C(n - 1 - k, r)`, `Av1.card = k * C(n - 1 - k, r - 1)`.
  have hAv_card : Av.card = (U.card - 1).choose r := by
    have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
      (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) r
    simp only [card_singleton, card_empty, Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte,
      disjoint_singleton_left, empty_subset, and_true] at h1
    exact h1
  have hAv0_card : Av0.card = (U.card - 1 - N_U.card).choose r := by
    have h1 := card_powersetCard_inter_subset (U := U) (S := insert v N_U) (T := ∅)
      (insert_subset hvU hNU_sub) (empty_subset _) (disjoint_empty_right _) r
    have hcard : (insert v N_U).card = N_U.card + 1 := card_insert_of_notMem hv_notNU
    have heq : Av0 = A.filter fun D => Disjoint (insert v N_U) D ∧ ∅ ⊆ D := by
      ext D; simp only [Av0, Av, mem_filter, disjoint_insert_left, empty_subset, and_true,
        card_eq_zero, ← disjoint_iff_inter_eq_empty]
      tauto
    rw [heq, h1, hcard]
    simp only [card_empty, Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte, show U.card - (N_U.card + 1) = U.card - 1 - N_U.card by omega]
  have hAv1_card : Av1.card = if r = 0 then 0 else N_U.card * (U.card - 1 - N_U.card).choose (r - 1) := by
    have h1 := card_powersetCard_one_hit (U := U) (N := N_U) (S := {v}) (T := ∅)
      hNU_sub (singleton_subset_iff.mpr hvU) (empty_subset _)
      (disjoint_singleton_right.mpr hv_notNU) (disjoint_empty_right _) (disjoint_empty_right _) r
    have heq : Av1 = A.filter fun D => (N_U ∩ D).card = 1 ∧ Disjoint ({v} : Finset α) D ∧ ∅ ⊆ D := by
      ext D; simp only [Av1, Av, mem_filter, disjoint_singleton_left, empty_subset, and_true]; tauto
    rw [heq, h1]
    simp only [card_singleton, card_empty, Nat.zero_add, Nat.sub_zero, show r < 1 ↔ r = 0 by omega,
      show U.card - N_U.card - 1 = U.card - 1 - N_U.card by omega]
  -- Step 2: Every `D ∈ Av` with `2 ≤ (N_U ∩ D).card` keeps `v`!
  have hkept_of_two : ∀ D ∈ Av, 2 ≤ (N_U ∩ D).card → v ∈ kept G (prop D) := by
    intro D hD h2
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hD
    have hv_in : v ∈ prop D := by
      have hU := hprop_U D hDA
      have hvUD : v ∈ U \ D := mem_sdiff.mpr ⟨hvU, hvD⟩
      exact (mem_inter.mp (hU.symm ▸ hvUD)).1
    refine mem_filter.mpr ⟨hv_in, h2.trans (card_le_card fun u hu => ?_)⟩
    obtain ⟨huN, huD⟩ := mem_inter.mp hu
    refine mem_sdiff.mpr ⟨(mem_inter.mp huN).1, fun hup => ?_⟩
    have : u ∈ U \ D := hprop_U D hDA ▸ mem_inter.mpr ⟨hup, (mem_inter.mp huN).2⟩
    exact (mem_sdiff.mp this).2 huD
  -- Hence `Av.card - fail0.card - fail1.card ≤ (A.filter fun D => v ∈ kept G (prop D)).card`!
  have hmaster : Av.card ≤ (A.filter fun D => v ∈ kept G (prop D)).card + fail0.card + fail1.card := by
    have hsplit := card_filter_add_card_filter_not (s := Av) (fun D => v ∈ kept G (prop D))
    have hsub_keep : Av.filter (fun D => v ∈ kept G (prop D)) ⊆ A.filter (fun D => v ∈ kept G (prop D)) :=
      filter_subset_filter _ (filter_subset ..)
    have hsub_fail : Av.filter (fun D => v ∉ kept G (prop D)) ⊆ fail0 ∪ fail1 := by
      intro D hD
      obtain ⟨hDAv, hnotk⟩ := mem_filter.mp hD
      have hlt2 : (N_U ∩ D).card < 2 := by
        by_contra! hge2; exact hnotk (hkept_of_two D hDAv hge2)
      rcases (show (N_U ∩ D).card = 0 ∨ (N_U ∩ D).card = 1 by omega) with h0 | h1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hDAv, h0⟩, hnotk⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hDAv, h1⟩, hnotk⟩)
    have h1 := card_le_card hsub_keep
    have h2 := (card_le_card hsub_fail).trans (card_union_le ..)
    omega
  -- Helper: check `v ∈ kept G (prop D)` from a set `O ⊆ G.neighborFinset v \ prop D` of size `≥ 2`!
  have kept_of_out {D : Finset α} (hDA : D ∈ A) (hvD : v ∉ D) (O : Finset α)
      (hO : O ⊆ G.neighborFinset v \ prop D) (h2 : 2 ≤ O.card) : v ∈ kept G (prop D) := by
    have hv_in : v ∈ prop D := (mem_inter.mp ((hprop_U D hDA).symm ▸ mem_sdiff.mpr ⟨hvU, hvD⟩)).1
    exact mem_filter.mpr ⟨hv_in, h2.trans (card_le_card hO)⟩
  -- Helper: any `q ∈ P_v` with `|(N(q) ∩ D)| ≤ 1` lies in `G.neighborFinset v \ prop D`!
  have piv_out {D : Finset α} (hDA : D ∈ A) {q : α} (hqPv : q ∈ P_v)
      (hle1 : (G.neighborFinset q ∩ D).card ≤ 1) : q ∈ G.neighborFinset v \ prop D := by
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvq, fun hqp => ?_⟩
    have hmem : q ∈ prop D ∩ P_ind := mem_inter.mpr ⟨hqp, hqP⟩
    rw [hprop_P D hDA] at hmem
    have := (mem_filter.mp hmem).2; omega
  -- Helper: if `D ∈ Av0` and `q ∈ P1 ∪ P2`, then `q ∈ G.neighborFinset v \ prop D`!
  have piv_ge1_out_Av0 {D : Finset α} (hD0 : D ∈ Av0) {q : α} (hq : q ∈ P1 ∪ P2) :
      q ∈ G.neighborFinset v \ prop D := by
    obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hqPv : q ∈ P_v := (mem_union.mp hq).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    have hqP : q ∈ P_ind := (mem_filter.mp hqPv).1
    have hvq : G.Adj v q := (mem_filter.mp hqPv).2
    have hov_pos : 0 < (N_U ∩ G.neighborFinset q).card := by
      rcases mem_union.mp hq with h1 | h2
      · rw [(mem_filter.mp h1).2]; decide
      · rw [(mem_filter.mp h2).2]; decide
    obtain ⟨u, hu⟩ := card_pos.mp hov_pos
    obtain ⟨huNU, huNq⟩ := mem_inter.mp hu
    have huD : u ∉ D := fun h => by
      have := card_pos.mpr ⟨u, mem_inter.mpr ⟨huNU, h⟩⟩; omega
    have huv : u ≠ v := fun e => hv_notNU (e ▸ huNU)
    have hsub : G.neighborFinset q ∩ D ⊆ ((G.neighborFinset q).erase v).erase u := fun x hx => by
      obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun e => huD (e ▸ hxD), mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩⟩
    have hle1 : (G.neighborFinset q ∩ D).card ≤ 1 := by
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv, huNq⟩),
        card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm),
        G.card_neighborFinset_eq_degree, (hP_deg q hqP).1] at h1
      exact h1
    exact piv_out hDA hqPv hle1
  -- Helper: if `tag = 1` or `tag = 3`, then `p₂ ∈ G.neighborFinset v \ prop D` for ALL `D ∈ Av` (Wait: for `tag = 1`, `w ∉ D` and for `Av0`, `z ∉ D` -> `p₂ ∉ prop D`; for `tag = 3`, `z ∉ D` -> `p₂ ∉ prop D` for ALL `D ∈ Av`!)
  have tag_w_p2_out_Av0 {D : Finset α} (hD0 : D ∈ Av0) (htag : tag = 1) :
      p₂ ∈ G.neighborFinset v \ prop D ∧ (y ∉ D → p₁ ∈ G.neighborFinset v \ prop D) ∧
      (adj = true ∧ v = w) := by
    have h1 : adj = true ∧ v = w := by
      dsimp [tag] at htag; split_ifs at htag with h1 h2 h3
      · exact h1
      all_goals omega
    obtain ⟨hadj, hvw⟩ := h1
    obtain ⟨hp1U, hp2U, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hNp1, hNp2, _, hwz_adj⟩ := hadj_hyp hadj
    obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hwD : w ∉ D := hvw ▸ hvD
    have hzNU : z ∈ N_U := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw ▸ hwz_adj), hzU⟩
    have hzD : z ∉ D := fun h => by have := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzNU, h⟩⟩; omega
    have hpa := hprop_adj hadj D hDA
    have hwp2 : G.Adj w p₂ := ((G.mem_neighborFinset ..).mp (hNp2 ▸ by simp)).symm
    have hwp1 : G.Adj w p₁ := ((G.mem_neighborFinset ..).mp (hNp1 ▸ by simp)).symm
    refine ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp2), fun h => ?_⟩, fun hyD => ?_, hadj, hvw⟩
    · have hm : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
      rw [hpa] at hm; simp [hwD, hzD] at hm
      split_ifs at hm <;> simp [hp12.symm] at hm
    · refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp1), fun h => ?_⟩
      have hm : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
      rw [hpa] at hm; simp [hwD, hzD, hyD] at hm
  have tag_z_p2_out_Av {D : Finset α} (hDAv : D ∈ Av) (htag : tag = 3) :
      p₂ ∈ G.neighborFinset v \ prop D ∧ (adj = true ∧ v = z) := by
    have h3 : adj = true ∧ v = z := by
      dsimp [tag] at htag; split_ifs at htag with h1 h2 h3 <;> first | exact h3 | omega
    obtain ⟨hadj, hvz⟩ := h3
    obtain ⟨_, _, _, _, hp12, _, _, _, _, _, _, _, hNp2, _, _⟩ := hadj_hyp hadj
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hzD : z ∉ D := hvz ▸ hvD
    have hpa := hprop_adj hadj D hDA
    have hzp2 : G.Adj z p₂ := ((G.mem_neighborFinset ..).mp (hNp2 ▸ by simp)).symm
    refine ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvz.symm ▸ hzp2), fun h => ?_⟩, hadj, hvz⟩
    have hm : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
    rw [hpa] at hm; simp [hzD] at hm
    split_ifs at hm <;> simp [hp12.symm] at hm
  -- Now prove the `fail0` upper bounds:
  have hfail0_le0 : fail0.card ≤ chooseF (U.card - 1 - N_U.card) r := by
    rw [chooseF_eq, ← hAv0_card]; exact card_le_card (filter_subset ..)
  have hfail0_le_tag1 (htag : tag = 1) : fail0.card ≤ if r = 0 then 0 else chooseF (U.card - 2 - N_U.card) (r - 1) := by
    have h1 : adj = true ∧ v = w := by
      dsimp [tag] at htag; split_ifs at htag with h1 h2 h3
      · exact h1
      all_goals omega
    obtain ⟨hadj, hvw⟩ := h1
    obtain ⟨_, _, _, _, hp12, hwU, hyU, _, hwy, _, _, _, _, hnwy, _⟩ := hadj_hyp hadj
    have hy_not : y ∉ insert v N_U := by
      simp only [mem_insert, not_or]
      exact ⟨by rw [hvw]; exact hwy.symm, fun h => hnwy (hvw ▸ (G.mem_neighborFinset ..).mp (mem_inter.mp h).1)⟩
    have hsub : fail0 ⊆ A.filter fun D => Disjoint (insert v N_U) D ∧ {y} ⊆ D := by
      intro D hD
      obtain ⟨hD0, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      obtain ⟨hp2_out, hp1_out, _⟩ := tag_w_p2_out_Av0 hD0 htag
      have hyD : y ∈ D := by
        by_contra hny
        apply hnotk (kept_of_out hDA hvD {p₁, p₂} (insert_subset (hp1_out hny) (singleton_subset_iff.mpr hp2_out))
          (by rw [card_pair hp12]))
      refine mem_filter.mpr ⟨hDA, disjoint_insert_left.mpr ⟨hvD, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)⟩,
        singleton_subset_iff.mpr hyD⟩
    have hc := card_powersetCard_inter_subset (U := U) (S := insert v N_U) (T := {y})
      (insert_subset hvU hNU_sub) (singleton_subset_iff.mpr hyU) (disjoint_singleton_right.mpr hy_not) r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_insert_of_notMem hv_notNU, card_singleton] at hle
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, show (0 : ℕ) < 1 by decide] at hle ⊢; exact hle
    · simp only [hr0, ↓reduceIte, show ¬ r < 1 by omega, chooseF_eq] at hle ⊢
      rwa [show U.card - (N_U.card + 1) - 1 = U.card - 2 - N_U.card by omega] at hle
  have hfail0_sure2 (hsure : 2 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)) : fail0.card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro D hD0 hnotk
    obtain ⟨hDAv, _⟩ := mem_filter.mp hD0
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hdis12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun q h1 h2 => by
      have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
    by_cases ht13 : tag = 1 ∨ tag = 3
    · have hp2_out : p₂ ∈ G.neighborFinset v \ prop D :=
        ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).1) (fun h => (tag_z_p2_out_Av hDAv h).1)
      have hp2_notP : p₂ ∉ P1 ∪ P2 := fun hm => by
        have hadj : adj = true := ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).2.2.1) (fun h => (tag_z_p2_out_Av hDAv h).2.1)
        have hqP : p₂ ∈ P_ind := (mem_filter.mp ((mem_union.mp hm).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1))).1
        exact (hadj_hyp hadj).2.2.2.1 hqP
      apply hnotk (kept_of_out hDA hvD (insert p₂ (P1 ∪ P2))
        (insert_subset hp2_out fun q hq => piv_ge1_out_Av0 hD0 hq) ?_)
      rw [card_insert_of_notMem hp2_notP, card_union_of_disjoint hdis12]
      simp only [ht13, ↓reduceIte] at hsure; omega
    · apply hnotk (kept_of_out hDA hvD (P1 ∪ P2) (fun q hq => piv_ge1_out_Av0 hD0 hq) ?_)
      rw [card_union_of_disjoint hdis12]
      simp only [ht13, ↓reduceIte] at hsure; omega
  have hfail0_sure1_a (hsure : 1 ≤ b + c + (if tag = 1 ∨ tag = 3 then 1 else 0)) (ha : 0 < a) :
      fail0.card ≤ if r < 2 then 0 else chooseF (U.card - 3 - N_U.card) (r - 2) := by
    obtain ⟨q, hq0⟩ := card_pos.mp ha
    obtain ⟨hqPv, hq_ov0⟩ := mem_filter.mp hq0
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    have hq_deg := (hP_deg q hqP).1; have hq_subU := (hP_deg q hqP).2
    have hc2 : ((G.neighborFinset q).erase v).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm), G.card_neighborFinset_eq_degree, hq_deg]
    obtain ⟨e₁, e₂, he12, heq_er⟩ := card_eq_two.mp hc2
    let T : Finset α := {e₁, e₂}
    have hT_eq : T = (G.neighborFinset q).erase v := heq_er.symm
    have hT_subU : T ⊆ U := hT_eq ▸ (erase_subset ..).trans hq_subU
    have hT_disj : Disjoint (insert v N_U) T := by
      rw [Finset.disjoint_left]; intro x hxS hxT
      rw [hT_eq] at hxT
      obtain ⟨hxv, hxq⟩ := mem_erase.mp hxT
      rcases mem_insert.mp hxS with rfl | hxNU
      · exact hxv rfl
      · have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxNU, hxq⟩⟩; omega
    have hsub : fail0 ⊆ A.filter fun D => Disjoint (insert v N_U) D ∧ T ⊆ D := by
      intro D hD
      obtain ⟨hD0, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h0⟩ := mem_filter.mp hD0
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      -- `v` already has `≥ 1` outside neighbor `u_sure ≠ q` (from `P1 ∪ P2` or `{p₂}`)!
      have hex_sure : ∃ u_sure ∈ G.neighborFinset v \ prop D, u_sure ≠ q := by
        by_cases h12 : 0 < (P1 ∪ P2).card
        · obtain ⟨q', hq'⟩ := card_pos.mp h12
          refine ⟨q', piv_ge1_out_Av0 hD0 hq', fun e => ?_⟩
          subst q'; rcases mem_union.mp hq' with h1 | h2
          · have := (mem_filter.mp h1).2; omega
          · have := (mem_filter.mp h2).2; omega
        · have ht13 : tag = 1 ∨ tag = 3 := by
            have hdis12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
              have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; omega
            rw [card_union_of_disjoint hdis12] at h12
            by_contra hn; simp [hn] at hsure; omega
          have hp2_out := ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).1) (fun h => (tag_z_p2_out_Av hDAv h).1)
          have hadj := ht13.elim (fun h => (tag_w_p2_out_Av0 hD0 h).2.2.1) (fun h => (tag_z_p2_out_Av hDAv h).2.1)
          exact ⟨p₂, hp2_out, fun e => (hadj_hyp hadj).2.2.2.1 (e ▸ hqP)⟩
      obtain ⟨u_sure, hu_out, hu_neq⟩ := hex_sure
      -- Hence `q` CANNOT be outside `prop D`, so `2 ≤ (N(q) ∩ D).card`, forcing `T ⊆ D`!
      have hq_ge2 : 2 ≤ (G.neighborFinset q ∩ D).card := by
        by_contra! hlt2
        exact hnotk (kept_of_out hDA hvD {u_sure, q}
          (insert_subset hu_out (singleton_subset_iff.mpr (piv_out hDA hqPv (by omega))))
          (by rw [card_pair hu_neq]))
      have hTD : T ⊆ D := by
        have hsubT : G.neighborFinset q ∩ D ⊆ T := fun x hx => by
          obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
          rw [hT_eq]; exact mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩
        have heq_sub : G.neighborFinset q ∩ D = T :=
          eq_of_subset_of_card_le hsubT (by rw [hT_eq, hc2]; exact hq_ge2)
        exact heq_sub ▸ inter_subset_right
      exact mem_filter.mpr ⟨hDA, disjoint_insert_left.mpr ⟨hvD, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)⟩, hTD⟩
    have hc := card_powersetCard_inter_subset (U := U) (S := insert v N_U) (T := T)
      (insert_subset hvU hNU_sub) hT_subU hT_disj r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_insert_of_notMem hv_notNU, hT_eq, hc2] at hle
    by_cases hr2 : r < 2
    · simp only [hr2, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr2, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - (N_U.card + 1) - 2 = U.card - 3 - N_U.card by omega] at hle
  -- Now prove the `fail1` upper bounds!
  -- Helper: for `D ∈ Av1`, if `∃ p ∈ N(v) \ prop D` with `p ∉ U`, then `v ∈ kept G (prop D)`!
  have kept_Av1_of_out {D : Finset α} (hD1 : D ∈ Av1) {p : α}
      (hp_out : p ∈ G.neighborFinset v \ prop D) (hpU : p ∉ U) : v ∈ kept G (prop D) := by
    obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hu_mem : u ∈ N_U ∩ D := hu ▸ mem_singleton_self u
    have huNU := (mem_inter.mp hu_mem).1; have huD := (mem_inter.mp hu_mem).2
    have hu_out : u ∈ G.neighborFinset v \ prop D :=
      mem_sdiff.mpr ⟨(mem_inter.mp huNU).1, fun hup =>
        (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨hup, (mem_inter.mp huNU).2⟩)).2 huD⟩
    have hpu : p ≠ u := fun e => hpU (e ▸ (mem_inter.mp huNU).2)
    exact kept_of_out hDA hvD {p, u} (insert_subset hp_out (singleton_subset_iff.mpr hu_out)) (by rw [card_pair hpu])
  have hfail1_le0 : fail1.card ≤ if r = 0 then 0 else N_U.card * chooseF (U.card - 1 - N_U.card) (r - 1) := by
    have hle := card_le_card (filter_subset (fun D => v ∉ kept G (prop D)) Av1)
    rw [hAv1_card] at hle
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr0, ↓reduceIte, chooseF_eq] at hle ⊢; exact hle
  have hfail1_tag13 (ht13 : tag = 1 ∨ tag = 3) : fail1.card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro D hD1 hnotk
    obtain ⟨hDAv, _⟩ := mem_filter.mp hD1
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    rcases ht13 with ht1 | ht3
    · have h1 : adj = true ∧ v = w := by
        dsimp [tag] at ht1; split_ifs at ht1 with h1 h2 h3
        · exact h1
        all_goals omega
      obtain ⟨hadj, hvw⟩ := h1
      obtain ⟨hp1U, hp2U, _, _, hp12, _, _, _, _, _, _, hNp1, hNp2, _, _⟩ := hadj_hyp hadj
      have hpa := hprop_adj hadj D hDA
      have hwD : w ∉ D := hvw ▸ hvD
      have hwp1 : G.Adj w p₁ := ((G.mem_neighborFinset ..).mp (hNp1 ▸ by simp)).symm
      have hwp2 : G.Adj w p₂ := ((G.mem_neighborFinset ..).mp (hNp2 ▸ by simp)).symm
      by_cases hp1_in : p₁ ∈ prop D
      · have hp2_not : p₂ ∉ prop D := fun hp2_in => by
          have hm1 : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨hp1_in, by simp⟩
          have hm2 : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨hp2_in, by simp⟩
          rw [hpa] at hm1 hm2; simp [hwD] at hm1 hm2
          split_ifs at hm1 hm2 <;> simp [hp12, hp12.symm] at hm1 hm2
        exact hnotk (kept_Av1_of_out hD1 (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp2), hp2_not⟩) hp2U)
      · exact hnotk (kept_Av1_of_out hD1 (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvw.symm ▸ hwp1), hp1_in⟩) hp1U)
    · obtain ⟨hp2_out, hadj, _⟩ := tag_z_p2_out_Av hDAv ht3
      exact hnotk (kept_Av1_of_out hD1 hp2_out (hadj_hyp hadj).2.1)
  have hfail1_tag2 (ht2 : tag = 2) : fail1.card ≤ if r < 2 then 0 else N_U.card * chooseF (U.card - 2 - N_U.card) (r - 2) := by
    have h2 : adj = true ∧ v = y := by
      dsimp [tag] at ht2; split_ifs at ht2 with h1 h2 h3
      · omega
      · exact h2
      all_goals omega
    obtain ⟨hadj, hvy⟩ := h2
    obtain ⟨hp1U, _, _, _, hp12, hwU, hyU, _, hwy, _, _, hNp1, _, hnwy, _⟩ := hadj_hyp hadj
    have hw_notNU : w ∉ N_U := fun h => hnwy ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1 |> fun ha => (hvy ▸ ha).symm)
    have hsub : fail1 ⊆ A.filter fun D => (N_U ∩ D).card = 1 ∧ Disjoint ({v} : Finset α) D ∧ {w} ⊆ D := by
      intro D hD
      obtain ⟨hD1, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      have hyD : y ∉ D := hvy ▸ hvD
      have hyp1 : G.Adj y p₁ := ((G.mem_neighborFinset ..).mp (hNp1 ▸ by simp)).symm
      have hp1_in : p₁ ∈ prop D := by
        by_contra hn; exact hnotk (kept_Av1_of_out hD1 (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hvy.symm ▸ hyp1), hn⟩) hp1U)
      have hm1 : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨hp1_in, by simp⟩
      rw [hprop_adj hadj D hDA] at hm1
      have hwD : w ∈ D := by
        by_contra hnw; simp [hyD, hnw] at hm1; split_ifs at hm1 <;> simp [hp12] at hm1
      exact mem_filter.mpr ⟨hDA, h1, disjoint_singleton_left.mpr hvD, singleton_subset_iff.mpr hwD⟩
    have hc := card_powersetCard_one_hit (U := U) (N := N_U) (S := {v}) (T := {w})
      hNU_sub (singleton_subset_iff.mpr hvU) (singleton_subset_iff.mpr hwU)
      (disjoint_singleton_right.mpr hv_notNU) (disjoint_singleton_right.mpr hw_notNU)
      (disjoint_singleton.mpr (by rw [hvy]; exact hwy.symm)) r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_singleton, card_singleton] at hle
    by_cases hr2 : r < 2
    · simp only [hr2, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr2, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - N_U.card - 1 - 1 = U.card - 2 - N_U.card by omega, show r - 1 - 1 = r - 2 by omega] at hle
  have hfail1_c (hc_pos : 0 < c) : fail1.card = 0 := by
    obtain ⟨q, hq2⟩ := card_pos.mp hc_pos
    obtain ⟨hqPv, hq_ov2⟩ := mem_filter.mp hq2
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    rw [card_eq_zero, filter_eq_empty_iff]
    intro D hD1 hnotk
    obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
    obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
    have hNq_sub : G.neighborFinset q ⊆ insert v N_U := by
      have hsub1 : insert v (N_U ∩ G.neighborFinset q) ⊆ G.neighborFinset q :=
        insert_subset ((G.mem_neighborFinset ..).mpr hvq.symm) inter_subset_right
      have hcard1 : (insert v (N_U ∩ G.neighborFinset q)).card = 3 := by
        rw [card_insert_of_notMem (fun h => hv_notNU (mem_inter.mp h).1), hq_ov2]
      have heq : insert v (N_U ∩ G.neighborFinset q) = G.neighborFinset q :=
        eq_of_subset_of_card_le hsub1 (by rw [G.card_neighborFinset_eq_degree, (hP_deg q hqP).1, hcard1])
      rw [← heq]; exact insert_subset_insert v inter_subset_left
    have hle1 : (G.neighborFinset q ∩ D).card ≤ 1 := by
      have hsub : G.neighborFinset q ∩ D ⊆ N_U ∩ D := fun x hx => by
        obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
        rcases mem_insert.mp (hNq_sub hxq) with rfl | hxNU
        · exact (hvD hxD).elim
        · exact mem_inter.mpr ⟨hxNU, hxD⟩
      exact (card_le_card hsub).trans h1.le
    exact hnotk (kept_Av1_of_out hD1 (piv_out hDA hqPv hle1) (Finset.disjoint_right.mp hUP hqP))
  have hfail1_b (hb_pos : 0 < b) : fail1.card ≤ if r < 2 then 0 else chooseF (U.card - 2 - N_U.card) (r - 2) := by
    obtain ⟨q, hq1⟩ := card_pos.mp hb_pos
    obtain ⟨hqPv, hq_ov1⟩ := mem_filter.mp hq1
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    obtain ⟨s, hs_eq⟩ := card_eq_one.mp hq_ov1
    have hs_in : s ∈ N_U ∩ G.neighborFinset q := hs_eq ▸ mem_singleton_self s
    have hsNU := (mem_inter.mp hs_in).1; have hsNq := (mem_inter.mp hs_in).2
    have hsv : s ≠ v := fun e => hv_notNU (e ▸ hsNU)
    have hc1 : (((G.neighborFinset q).erase v).erase s).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hsv, hsNq⟩),
        card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm),
        G.card_neighborFinset_eq_degree, (hP_deg q hqP).1]
    obtain ⟨e, he_eq⟩ := card_eq_one.mp hc1
    have he_er : e ∈ ((G.neighborFinset q).erase v).erase s := he_eq ▸ mem_singleton_self e
    have hes : e ≠ s := ne_of_mem_erase he_er
    have hev : e ≠ v := ne_of_mem_erase (mem_of_mem_erase he_er)
    have heNq : e ∈ G.neighborFinset q := mem_of_mem_erase (mem_of_mem_erase he_er)
    have heU : e ∈ U := (hP_deg q hqP).2 heNq
    have he_notNU : e ∉ N_U := fun h => hes (mem_singleton.mp (hs_eq ▸ mem_inter.mpr ⟨h, heNq⟩ : e ∈ ({s} : Finset α)))
    have hNq_eq : G.neighborFinset q = {v, s, e} := by
      rw [← insert_erase ((G.mem_neighborFinset ..).mpr hvq.symm),
        ← insert_erase (mem_erase.mpr ⟨hsv, hsNq⟩), he_eq]
    have hsub : fail1 ⊆ A.filter fun D => Disjoint (insert v (N_U.erase s)) D ∧ {s, e} ⊆ D := by
      intro D hD
      obtain ⟨hD1, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      have hq_ge2 : 2 ≤ (G.neighborFinset q ∩ D).card := by
        by_contra! hlt2
        exact hnotk (kept_Av1_of_out hD1 (piv_out hDA hqPv (by omega)) (Finset.disjoint_right.mp hUP hqP))
      have hseD : ({s, e} : Finset α) ⊆ D := by
        have hsub' : G.neighborFinset q ∩ D ⊆ {s, e} := fun x hx => by
          obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
          rw [hNq_eq] at hxq; simp only [mem_insert, mem_singleton] at hxq
          rcases hxq with rfl | rfl | rfl
          · exact (hvD hxD).elim
          · simp
          · simp
        have heq' : G.neighborFinset q ∩ D = {s, e} :=
          eq_of_subset_of_card_le hsub' (by rw [card_pair hes.symm]; exact hq_ge2)
        exact heq' ▸ inter_subset_right
      have hdis : Disjoint (insert v (N_U.erase s)) D := by
        rw [disjoint_insert_left]
        refine ⟨hvD, Finset.disjoint_left.mpr fun x hx hxD => ?_⟩
        obtain ⟨hxs, hxNU⟩ := mem_erase.mp hx
        have hsD : s ∈ D := hseD (by simp)
        have hpair : ({s, x} : Finset α) ⊆ N_U ∩ D :=
          insert_subset (mem_inter.mpr ⟨hsNU, hsD⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxNU, hxD⟩))
        have := card_le_card hpair; rw [card_pair hxs.symm, h1] at this; omega
      exact mem_filter.mpr ⟨hDA, hdis, hseD⟩
    have hc := card_powersetCard_inter_subset (U := U) (S := insert v (N_U.erase s)) (T := {s, e})
      (insert_subset hvU ((erase_subset ..).trans hNU_sub))
      (insert_subset (hNU_sub hsNU) (singleton_subset_iff.mpr heU))
      (Finset.disjoint_left.mpr fun x hxS hxT => by
        simp only [mem_insert, mem_singleton, mem_erase] at hxS hxT
        rcases hxT with rfl | rfl
        · rcases hxS with h | ⟨h, _⟩; exact hsv h; exact h rfl
        · rcases hxS with h | ⟨_, h⟩; exact hev h; exact he_notNU h) r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_insert_of_notMem (fun h => hv_notNU (mem_of_mem_erase h)), card_erase_of_mem hsNU,
      card_pair hes.symm] at hle
    have hNpos : 1 ≤ N_U.card := card_pos.mpr ⟨s, hsNU⟩
    by_cases hr2 : r < 2
    · simp only [hr2, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr2, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - (N_U.card - 1 + 1) - 2 = U.card - 2 - N_U.card by omega] at hle
  have hfail1_a (ha_pos : 0 < a) : fail1.card ≤ if r < 3 then 0 else N_U.card * chooseF (U.card - 3 - N_U.card) (r - 3) := by
    obtain ⟨q, hq0⟩ := card_pos.mp ha_pos
    obtain ⟨hqPv, hq_ov0⟩ := mem_filter.mp hq0
    obtain ⟨hqP, hvq⟩ := mem_filter.mp hqPv
    have hc2 : ((G.neighborFinset q).erase v).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm), G.card_neighborFinset_eq_degree, (hP_deg q hqP).1]
    obtain ⟨e₁, e₂, he12, heq_er⟩ := card_eq_two.mp hc2
    let T : Finset α := {e₁, e₂}
    have hT_eq : T = (G.neighborFinset q).erase v := heq_er.symm
    have hT_subU : T ⊆ U := hT_eq ▸ (erase_subset ..).trans (hP_deg q hqP).2
    have hT_disj_NU : Disjoint N_U T := Finset.disjoint_left.mpr fun x hxNU hxT => by
      rw [hT_eq] at hxT
      have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxNU, mem_of_mem_erase hxT⟩⟩; omega
    have hT_disj_v : Disjoint ({v} : Finset α) T := disjoint_singleton_left.mpr (by rw [hT_eq]; simp)
    have hsub : fail1 ⊆ A.filter fun D => (N_U ∩ D).card = 1 ∧ Disjoint ({v} : Finset α) D ∧ T ⊆ D := by
      intro D hD
      obtain ⟨hD1, hnotk⟩ := mem_filter.mp hD
      obtain ⟨hDAv, h1⟩ := mem_filter.mp hD1
      obtain ⟨hDA, hvD⟩ := mem_filter.mp hDAv
      have hq_ge2 : 2 ≤ (G.neighborFinset q ∩ D).card := by
        by_contra! hlt2
        exact hnotk (kept_Av1_of_out hD1 (piv_out hDA hqPv (by omega)) (Finset.disjoint_right.mp hUP hqP))
      have hTD : T ⊆ D := by
        have hsub' : G.neighborFinset q ∩ D ⊆ T := fun x hx => by
          obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
          rw [hT_eq]; exact mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩
        exact (eq_of_subset_of_card_le hsub' (by rw [hT_eq, hc2]; exact hq_ge2)) ▸ inter_subset_right
      exact mem_filter.mpr ⟨hDA, h1, disjoint_singleton_left.mpr hvD, hTD⟩
    have hc := card_powersetCard_one_hit (U := U) (N := N_U) (S := {v}) (T := T)
      hNU_sub (singleton_subset_iff.mpr hvU) hT_subU
      (disjoint_singleton_right.mpr hv_notNU) hT_disj_NU hT_disj_v r
    have hle := (card_le_card hsub).trans hc.le
    rw [card_singleton, hT_eq, hc2] at hle
    by_cases hr3 : r < 3
    · simp only [hr3, ↓reduceIte] at hle ⊢; exact hle
    · simp only [hr3, ↓reduceIte, chooseF_eq] at hle ⊢
      rwa [show U.card - N_U.card - 1 - 2 = U.card - 3 - N_U.card by omega, show r - 2 - 1 = r - 3 by omega] at hle
  exact outsideScoreF_le_of_bounds (by rw [hAv_card, chooseF_eq]) hmaster
    hfail0_le0 hfail0_le_tag1 hfail0_sure2 hfail0_sure1_a
    hfail1_le0 hfail1_tag13 hfail1_tag2 hfail1_c hfail1_b hfail1_a

omit [Fintype α] [DecidableRel G.Adj] in
/-- Reusable rank-domination specialization for `expectedRanks lo n excl`:
if `f : α → ℕ` is injective on `U` with `U.card = n`, `∀ v ∈ U, lo ≤ f v`, and `∀ v ∈ U, f v ∉ excl`,
then there is a nodup listing `vs` of `U` with `(expectedRanks lo n excl)[i] ≤ f vs[i]` for all `i`. -/
theorem expectedRanks_matching {U : Finset α} {f : α → ℕ} {lo n : ℕ} {excl : List ℕ}
    (hinj : Set.InjOn f U) (hcard : U.card = n)
    (hlo : ∀ v ∈ U, lo ≤ f v) (hexcl : ∀ v ∈ U, f v ∉ excl) :
    ∃ vs : List α, vs.Nodup ∧ vs.toFinset = U ∧
      List.Forall₂ (fun r v => r ≤ f v ∧ (r = lo → lo ∈ U.image f → f v = lo))
        (expectedRanks lo n excl) vs := by
  let L := ((List.range (n + excl.length)).map (· + lo)).filter fun t => !excl.contains t
  have hL_strict : L.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
  have hL_nd : L.Nodup := hL_strict.imp fun h => ne_of_lt h
  have hL_ge : n ≤ L.length := by
    let S : Finset ℕ := (range (n + excl.length)).image (· + lo)
    have hScard : S.card = n + excl.length := by
      rw [card_image_of_injective _ (fun a b h => by omega), card_range]
    have hLset : L.toFinset = S \ excl.toFinset := by
      ext t; simp [L, S]
    have hle := card_sdiff_add_card_inter S excl.toFinset
    have hinter : (S ∩ excl.toFinset).card ≤ excl.length :=
      (card_le_card inter_subset_right).trans excl.toFinset_card_le
    rw [← List.toFinset_card_of_nodup hL_nd, hLset]
    omega
  have hrs_len : (expectedRanks lo n excl).length = U.card := by
    change (L.take n).length = U.card
    rw [List.length_take, hcard]; omega
  have hr_lo : ∀ r ∈ expectedRanks lo n excl, lo ≤ r := fun r hr => by
    have hrL : r ∈ L := List.mem_of_mem_take hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hrL).1
    omega
  refine exists_rank_matching hinj hrs_len ?_ hlo hr_lo hL_strict.take
  intro i hi t ht hlt
  obtain ⟨v, hvU, rfl⟩ := mem_image.mp ht
  have hvlo := hlo v hvU
  have hvex := hexcl v hvU
  have hi_L : i < L.length := by rw [hrs_len, hcard] at hi; omega
  have hget_eq : (expectedRanks lo n excl)[i] = L[i] := List.getElem_take
  have hLi_mem : L[i] ∈ ((List.range (n + excl.length)).map (· + lo)) :=
    (List.mem_filter.mp (List.getElem_mem hi_L)).1
  obtain ⟨k, hk, hkeq⟩ := List.mem_map.mp hLi_mem
  have hk_lt : k < n + excl.length := List.mem_range.mp hk
  have hfv_in : f v ∈ L := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨f v - lo, List.mem_range.mpr ?_, by omega⟩, ?_⟩
    · rw [hget_eq] at hlt; omega
    · simp [hvex]
  obtain ⟨j, hjL, hjeq⟩ := List.mem_iff_getElem.mp hfv_in
  have hji : j < i := by
    by_contra! hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt'
    · rw [hget_eq, hjeq] at hlt; exact lt_irrefl _ hlt
    · have := (List.pairwise_iff_getElem.mp hL_strict) i j hi_L hjL hlt'
      rw [hget_eq] at hlt; omega
  refine ⟨j, hji, ?_⟩
  rw [← hjeq]; exact List.getElem_take.symm

/-- Triangle-count decomposition for any `v ∈ U` in an `OtherBridge` configuration. -/
private theorem tri_cap_other {U P_ind : Finset α} {v : α}
    (hvU : v ∈ U) (_hUP : Disjoint U P_ind)
    (hP_ind : ∀ q ∈ P_ind, G.neighborFinset q ⊆ U)
    (hP_ov : ∀ q ∈ P_ind, G.Adj v q → ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card ≤ 2)
    (adj : Bool) (p₁ p₂ w y z : α)
    (hadj_hyp : adj = true →
      p₁ ∉ U ∧ p₂ ∉ U ∧ p₁ ∉ P_ind ∧ p₂ ∉ P_ind ∧ p₁ ≠ p₂ ∧
      w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z)
    (extCap : ℕ)
    (hcore_part : core G = U ∪ P_ind ∪ (if adj then {p₁, p₂} else ∅))
    (hext : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G).card ≤ extCap) :
    let N_U := G.neighborFinset v ∩ U
    let P_v := P_ind.filter (G.Adj v)
    let b := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1).card
    let c := (P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2).card
    let tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
    G.numTrianglesAtVertex v ≤ chooseF N_U.card 2 + b + 2 * c +
      (if tag = 1 then 2 else if tag = 3 then 1 else 0) + extCap := by
  dsimp only
  set N_U := G.neighborFinset v ∩ U
  set P_v := P_ind.filter (G.Adj v)
  set P0 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 0
  set P1 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 1
  set P2 := P_v.filter fun q => (N_U ∩ G.neighborFinset q).card = 2
  set tag := if adj ∧ v = w then 1 else if adj ∧ v = y then 2 else if adj ∧ v = z then 3 else 0
  set T := trianglesThrough G v
  set T_ext := T.filter fun t => ¬ t ⊆ core G
  set T_core := T.filter fun t => t ⊆ core G
  have hT_split : T.card = T_core.card + T_ext.card :=
    (card_filter_add_card_filter_not (s := T) (fun t => t ⊆ core G)).symm
  -- Partition `T_core` into `T_UU` (`t.erase v ⊆ N_U`), `T_P` (`∃ q ∈ P_v, q ∈ t`), `T_adj` (`adj ∧ (p₁ ∈ t ∨ p₂ ∈ t)`).
  set T_UU := T_core.filter fun t => t.erase v ⊆ N_U
  set T_P := T_core.filter fun t => ∃ q ∈ P_v, q ∈ t
  set T_adj := T_core.filter fun t => adj = true ∧ (p₁ ∈ t ∨ p₂ ∈ t)
  have hTcore_sub : T_core ⊆ T_UU ∪ T_P ∪ T_adj := by
    intro t ht
    obtain ⟨htT, htC⟩ := mem_filter.mp ht
    obtain ⟨u₁, u₂, hvu1, hvu2, hu12, rfl⟩ := triangle_shape G htT
    have hu1C : u₁ ∈ core G := htC (by simp)
    have hu2C : u₂ ∈ core G := htC (by simp)
    rw [hcore_part] at hu1C hu2C
    by_cases h1 : u₁ ∈ U ∧ u₂ ∈ U
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, fun x hx => ?_⟩))
      obtain ⟨hxv, hxt⟩ := mem_erase.mp hx
      simp only [mem_insert, mem_singleton] at hxt
      rcases hxt with rfl | rfl | rfl
      · exact (hxv rfl).elim
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvu1, h1.1⟩
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvu2, h1.2⟩
    · simp only [mem_union] at hu1C hu2C
      by_cases hp : u₁ ∈ P_ind ∨ u₂ ∈ P_ind
      · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, ?_⟩))
        rcases hp with h | h
        · exact ⟨u₁, mem_filter.mpr ⟨h, hvu1⟩, by simp⟩
        · exact ⟨u₂, mem_filter.mpr ⟨h, hvu2⟩, by simp⟩
      · push Not at hp h1
        refine mem_union_right _ (mem_filter.mpr ⟨ht, ?_⟩)
        have ha : adj = true := by
          by_contra hna; simp [hna] at hu1C hu2C
          rcases hu1C with h | h; exact h1 (by tauto) (by tauto); exact hp.1 h
        refine ⟨ha, ?_⟩
        simp only [ha, ↓reduceIte, mem_insert, mem_singleton] at hu1C hu2C
        by_cases h1U : u₁ ∈ U
        · have h2nU : u₂ ∉ U := h1 h1U
          rcases hu2C with (h | h) | (rfl | rfl)
          · exact (h2nU h).elim
          · exact (hp.2 h).elim
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
        · rcases hu1C with (h | h) | (rfl | rfl)
          · exact (h1U h).elim
          · exact (hp.1 h).elim
          · exact Or.inl (by simp)
          · exact Or.inr (by simp)
  -- Bound 1: `T_UU.card ≤ chooseF N_U.card 2`.
  have hTUU_le : T_UU.card ≤ chooseF N_U.card 2 := by
    rw [chooseF_eq, ← card_powersetCard]
    have hinj : Set.InjOn (fun t : Finset α => t.erase v) ↑T_UU := fun t₁ h₁ t₂ h₂ heq => by
      change t₁.erase v = t₂.erase v at heq
      rw [← insert_erase ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp h₁).1).1).2,
        ← insert_erase ((mem_trianglesThrough G).mp (mem_filter.mp (mem_filter.mp h₂).1).1).2, heq]
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro e he
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    obtain ⟨htc, hsub⟩ := mem_filter.mp ht
    obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
    exact mem_powersetCard.mpr ⟨hsub, by rw [card_erase_of_mem hvt, hcl.card_eq]⟩
  -- Bound 2: `T_P.card ≤ P1.card + 2 * P2.card`.
  have hTP_le : T_P.card ≤ P1.card + 2 * P2.card := by
    have hsub : T_P ⊆ P_v.biUnion fun q => (N_U ∩ G.neighborFinset q).image fun u => ({v, q, u} : Finset α) := by
      intro t ht
      obtain ⟨htc, q, hqPv, hqt⟩ := mem_filter.mp ht
      obtain ⟨htT, _⟩ := mem_filter.mp htc
      obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp htT
      have hqP := (mem_filter.mp hqPv).1
      have hvq := (mem_filter.mp hqPv).2
      have hc1 : ((t.erase v).erase q).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hvq.ne.symm, hqt⟩), card_erase_of_mem hvt, hcl.card_eq]
      obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
      have huer : u ∈ (t.erase v).erase q := hu_eq ▸ mem_singleton_self u
      have huq : u ≠ q := ne_of_mem_erase huer
      have huv : u ≠ v := ne_of_mem_erase (mem_of_mem_erase huer)
      have hut : u ∈ t := mem_of_mem_erase (mem_of_mem_erase huer)
      have hqu : G.Adj q u := hcl.isClique hqt hut huq.symm
      have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
      have huU : u ∈ U := hP_ind q hqP ((G.mem_neighborFinset ..).mpr hqu)
      refine mem_biUnion.mpr ⟨q, hqPv, mem_image.mpr ⟨u, mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvu, huU⟩,
        (G.mem_neighborFinset ..).mpr hqu⟩, ?_⟩⟩
      rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hvq.ne.symm, hqt⟩), hu_eq]
    calc T_P.card ≤ (P_v.biUnion fun q => (N_U ∩ G.neighborFinset q).image fun u => ({v, q, u} : Finset α)).card :=
          card_le_card hsub
      _ ≤ ∑ q ∈ P_v, ((N_U ∩ G.neighborFinset q).image fun u => ({v, q, u} : Finset α)).card := card_biUnion_le
      _ ≤ ∑ q ∈ P_v, (N_U ∩ G.neighborFinset q).card := sum_le_sum fun _ _ => card_image_le
      _ = P1.card + 2 * P2.card := by
        have hpart : P_v = P0 ∪ P1 ∪ P2 := by
          ext q; simp only [P0, P1, P2, mem_union, mem_filter]
          constructor
          · intro hq
            have hle := hP_ov q (mem_filter.mp hq).1 (mem_filter.mp hq).2
            have h3 : (N_U ∩ G.neighborFinset q).card = 0 ∨ (N_U ∩ G.neighborFinset q).card = 1 ∨
                (N_U ∩ G.neighborFinset q).card = 2 := by omega
            rcases h3 with h | h | h
            · exact Or.inl (Or.inl ⟨hq, h⟩)
            · exact Or.inl (Or.inr ⟨hq, h⟩)
            · exact Or.inr ⟨hq, h⟩
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hd01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun q h0 h1 => by
          have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
        have hd012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_left.mpr fun q h01 h2 => by
          have := (mem_filter.mp h2).2
          rcases mem_union.mp h01 with h0 | h1
          · have := (mem_filter.mp h0).2; omega
          · have := (mem_filter.mp h1).2; omega
        rw [hpart, sum_union hd012, sum_union hd01]
        have s0 : ∑ q ∈ P0, (N_U ∩ G.neighborFinset q).card = 0 :=
          sum_eq_zero fun q hq => (mem_filter.mp hq).2
        have s1 : ∑ q ∈ P1, (N_U ∩ G.neighborFinset q).card = P1.card := by
          rw [sum_congr rfl fun q hq => (mem_filter.mp hq).2, sum_const, smul_eq_mul, mul_one]
        have s2 : ∑ q ∈ P2, (N_U ∩ G.neighborFinset q).card = 2 * P2.card := by
          rw [sum_congr rfl fun q hq => (mem_filter.mp hq).2, sum_const, smul_eq_mul, mul_comm]
        omega
  -- Bound 3: `T_adj.card ≤ if tag = 1 then 2 else if tag = 3 then 1 else 0`.
  have hTadj_le : T_adj.card ≤ if tag = 1 then 2 else if tag = 3 then 1 else 0 := by
    by_cases hadj : adj = true
    · obtain ⟨hp1U, hp2U, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hNp1, hNp2, hnwy, hwz_adj⟩ := hadj_hyp hadj
      by_cases hvw : v = w
      · have htag : tag = 1 := by simp [tag, hadj, hvw]
        rw [ite_eq_left htag]
        have hsub : T_adj ⊆ ({({v, p₁, p₂} : Finset α), {v, p₂, z}} : Finset (Finset α)) := by
          intro t ht
          obtain ⟨htc, _, hp12t⟩ := mem_filter.mp ht
          obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
          rcases hp12t with hp1t | hp2t
          · have hp1v : p₁ ≠ v := fun e => hp1U (e ▸ hvU)
            have hc1 : ((t.erase v).erase p₁).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hp1v, hp1t⟩), card_erase_of_mem hvt, hcl.card_eq]
            obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
            have huer : u ∈ (t.erase v).erase p₁ := hu_eq ▸ mem_singleton_self u
            have hup1 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
            have hut := mem_of_mem_erase (mem_of_mem_erase huer)
            have hp1u : G.Adj p₁ u := hcl.isClique hp1t hut hup1.symm
            have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
            have hu_in : u ∈ ({p₂, w, y} : Finset α) := hNp1 ▸ (G.mem_neighborFinset ..).mpr hp1u
            simp only [mem_insert, mem_singleton] at hu_in
            have ht_eq : t = {v, p₁, u} := by
              rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hp1v, hp1t⟩), hu_eq]
            rcases hu_in with hu | hu | hu
            · subst u; rw [ht_eq]; simp
            · exact (huv (hu.trans hvw.symm)).elim
            · subst u; exact (hnwy (hvw ▸ hvu)).elim
          · have hp2v : p₂ ≠ v := fun e => hp2U (e ▸ hvU)
            have hc1 : ((t.erase v).erase p₂).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hp2v, hp2t⟩), card_erase_of_mem hvt, hcl.card_eq]
            obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
            have huer : u ∈ (t.erase v).erase p₂ := hu_eq ▸ mem_singleton_self u
            have hup2 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
            have hut := mem_of_mem_erase (mem_of_mem_erase huer)
            have hp2u : G.Adj p₂ u := hcl.isClique hp2t hut hup2.symm
            have hu_in : u ∈ ({p₁, w, z} : Finset α) := hNp2 ▸ (G.mem_neighborFinset ..).mpr hp2u
            simp only [mem_insert, mem_singleton] at hu_in
            have ht_eq : t = {v, p₂, u} := by
              rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hp2v, hp2t⟩), hu_eq]
            rcases hu_in with hu | hu | hu
            · subst u; rw [ht_eq]; simp only [mem_insert, mem_singleton]; left; ext x; simp; tauto
            · exact (huv (hu.trans hvw.symm)).elim
            · subst u; rw [ht_eq]; simp
        exact (card_le_card hsub).trans (card_le_two)
      · by_cases hvz : v = z
        · have htag : tag = 3 := by simp [tag, hadj, hvz, hwz.symm, hyz.symm]
          rw [ite_eq_right (by omega), ite_eq_left htag]
          have hsub : T_adj ⊆ {({v, p₂, w} : Finset α)} := by
            intro t ht
            obtain ⟨htc, _, hp12t⟩ := mem_filter.mp ht
            obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
            rcases hp12t with hp1t | hp2t
            · have hv_in : v ∈ ({p₂, w, y} : Finset α) :=
                hNp1 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp1t hvt (fun e => hp1U (e ▸ hvU)))
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with rfl | h | h
              · exact (hp2U hvU).elim
              · exact (hvw h).elim
              · exact (hyz (h.symm.trans hvz)).elim
            · have hp2v : p₂ ≠ v := fun e => hp2U (e ▸ hvU)
              have hc1 : ((t.erase v).erase p₂).card = 1 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hp2v, hp2t⟩), card_erase_of_mem hvt, hcl.card_eq]
              obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
              have huer : u ∈ (t.erase v).erase p₂ := hu_eq ▸ mem_singleton_self u
              have hup2 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
              have hut := mem_of_mem_erase (mem_of_mem_erase huer)
              have hp2u : G.Adj p₂ u := hcl.isClique hp2t hut hup2.symm
              have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
              have hu_in : u ∈ ({p₁, w, z} : Finset α) := hNp2 ▸ (G.mem_neighborFinset ..).mpr hp2u
              simp only [mem_insert, mem_singleton] at hu_in
              have ht_eq : t = {v, p₂, u} := by
                rw [← insert_erase hvt, ← insert_erase (mem_erase.mpr ⟨hp2v, hp2t⟩), hu_eq]
              rcases hu_in with hu | hu | hu
              · subst u
                have hv_in : v ∈ ({p₂, w, y} : Finset α) :=
                  hNp1 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                simp only [mem_insert, mem_singleton] at hv_in
                rcases hv_in with rfl | h | h
                · exact (hp2U hvU).elim
                · exact (hvw h).elim
                · exact (hyz (h.symm.trans hvz)).elim
              · subst u; rw [ht_eq]; simp
              · exact (huv (hu.trans hvz.symm)).elim
          exact (card_le_card hsub).trans (by simp)
        · have hzero : T_adj = ∅ := by
            rw [filter_eq_empty_iff]; intro t htc ⟨_, hp12t⟩
            obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp htc).1
            rcases hp12t with hp1t | hp2t
            · have hv_in : v ∈ ({p₂, w, y} : Finset α) :=
                hNp1 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp1t hvt (fun e => hp1U (e ▸ hvU)))
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with rfl | h | hvy
              · exact hp2U hvU
              · exact hvw h
              · -- `v = y`, so `p₁ ∈ t`, the third vertex `u ∈ N(p₁) = {p₂, w, y}` must be adj to `y`!
                have hp1v : p₁ ≠ v := fun e => hp1U (e ▸ hvU)
                have hc1 : ((t.erase v).erase p₁).card = 1 := by
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hp1v, hp1t⟩), card_erase_of_mem hvt, hcl.card_eq]
                obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
                have huer : u ∈ (t.erase v).erase p₁ := hu_eq ▸ mem_singleton_self u
                have hup1 := ne_of_mem_erase huer; have huv := ne_of_mem_erase (mem_of_mem_erase huer)
                have hut := mem_of_mem_erase (mem_of_mem_erase huer)
                have hu_in : u ∈ ({p₂, w, y} : Finset α) :=
                  hNp1 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp1t hut hup1.symm)
                have hvu : G.Adj v u := hcl.isClique hvt hut huv.symm
                simp only [mem_insert, mem_singleton] at hu_in
                rcases hu_in with rfl | rfl | rfl
                · have hv2 : v ∈ ({p₁, w, z} : Finset α) := hNp2 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                  simp only [mem_insert, mem_singleton] at hv2
                  rcases hv2 with rfl | h | h
                  · exact hp1U hvU
                  · exact hvw h
                  · exact hvz h
                · exact hnwy (hvy ▸ hvu).symm
                · exact huv hvy.symm
            · have hv_in : v ∈ ({p₁, w, z} : Finset α) :=
                hNp2 ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hp2t hvt (fun e => hp2U (e ▸ hvU)))
              simp only [mem_insert, mem_singleton] at hv_in
              rcases hv_in with rfl | h | h
              · exact hp1U hvU
              · exact hvw h
              · exact hvz h
          rw [hzero, card_empty]; exact Nat.zero_le _
    · have hzero : T_adj = ∅ := by rw [filter_eq_empty_iff]; intro t _ h; exact hadj h.1
      rw [hzero, card_empty]; exact Nat.zero_le _
  have hTcore_le : T_core.card ≤ T_UU.card + T_P.card + T_adj.card :=
    (card_le_card hTcore_sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  change T.card ≤ _
  omega

set_option maxHeartbeats 800000 in
/-- Unified soundness theorem for `checkOtherDual` covering plain, stub, and petal reduced cores. -/
theorem other_dual_core {high : Bool} {s : OtherSpec} {cert : OtherCert}
    (hcheck : checkOtherDualFrom high s cert = true)
    (hodd : Odd s.h)
    (hmode : s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2)
    (hcore_card : (core G).card = s.h - 1 - (if s.mode == 2 then 1 else 0))
    (hinj : Set.InjOn G.numTrianglesAtVertex (core G))
    (hlo : ∀ v ∈ core G, (if s.mode == 2 || (high && s.mode == 0) then 2 else 1) ≤ G.numTrianglesAtVertex v)
    (hpiv_list : s.pivots.Nodup ∧ s.pivots.toFinset = (pivots G).image G.numTrianglesAtVertex)
    (hadj_iff : s.adjacent = true ↔ ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂)
    (hlow_zero : s.mode ≠ 2 → ∀ x, G.degree x < 3 → G.numTrianglesAtVertex x = 0)
    (hplain : s.mode = 0 → ∀ v ∈ core G, G.neighborFinset v = coreNeighbors G v)
    (hstub : s.mode = 1 → ∃ stub_v ∈ core G, ∃ stub_w ∉ core G, G.Adj stub_v stub_w ∧
      (coreNeighbors G stub_v).card = 2 ∧ G.numTrianglesAtVertex stub_v = 1 ∧
      G.neighborFinset stub_v \ core G = {stub_w} ∧
      ∀ v ∈ core G, v ≠ stub_v → G.neighborFinset v = coreNeighbors G v)
    (hpetal : s.mode = 2 → ∃ r_pet ∈ core G, ∃ y_pet z_pet, y_pet ∉ core G ∧ z_pet ∉ core G ∧
      G.Adj r_pet y_pet ∧ G.Adj r_pet z_pet ∧ G.Adj y_pet z_pet ∧
      G.neighborFinset y_pet = {r_pet, z_pet} ∧ G.neighborFinset z_pet = {r_pet, y_pet} ∧
      G.neighborFinset r_pet \ core G = {y_pet, z_pet} ∧
      (∀ v ∈ core G, v ≠ r_pet → G.neighborFinset v = coreNeighbors G v)) :
    ∃ S : Finset α, Feasible G S ∧ (s.h + 1) / 2 ≤ S.card := by
  classical
  by_contra! hno
  -- Under `hno`, EVERY feasible set has size `≤ s.h / 2`!
  have hno_le : ∀ S, Feasible G S → S.card ≤ s.h / 2 := fun S hS => by
    have := hno S hS; obtain ⟨k, hk⟩ := hodd; omega
  -- Unpack `hcheck`:
  simp only [checkOtherDualFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨hr_lo, hr_lt⟩, hranks_eq⟩, hokOpts⟩, hpos_score⟩ := hcheck
  set pet := s.mode == 2
  set stub := s.mode == 1
  set m := s.h - 1 - (if pet then 1 else 0)
  set n := m - s.pivots.length
  set lo := if pet || (high && s.mode == 0) then 2 else 1
  set U := core G \ pivots G
  have hpiv_sub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
  have hpiv_card : (pivots G).card = s.pivots.length := by
    rw [← List.toFinset_card_of_nodup hpiv_list.1, hpiv_list.2,
      card_image_of_injOn (hinj.mono hpiv_sub)]
  have hU_card : U.card = n := by
    rw [card_sdiff_of_subset hpiv_sub, hcore_card, hpiv_card]
  have hU_pos : 0 < U.card := by
    rw [hU_card]; dsimp only [n, m, pet]; simp only [beq_iff_eq]; omega
  have hlo_ge1 : ∀ v ∈ core G, 1 ≤ G.numTrianglesAtVertex v := fun v hv => by
    have h1 := hlo v hv
    dsimp only [lo, pet] at h1
    split at h1 <;> omega
  have hpiv_le3 : ∀ p ∈ pivots G, 1 ≤ G.numTrianglesAtVertex p ∧ G.numTrianglesAtVertex p ≤ 3 := fun p hp =>
    ⟨hlo_ge1 p (hpiv_sub hp), pivot_triangles_le_three G hp⟩
  -- Build the adjacent pivot pair `(p₁, p₂, w, y, z)` if `s.adjacent = true`, or dummy values otherwise!
  have hex_adj : ∃ p₁ p₂ w y z : α,
      (s.adjacent = true →
        p₁ ∈ pivots G ∧ p₂ ∈ pivots G ∧ G.Adj p₁ p₂ ∧
        G.numTrianglesAtVertex p₁ = 1 ∧ G.numTrianglesAtVertex p₂ = 2 ∧
        w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
        G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
        ¬ G.Adj w y ∧ G.Adj w z) := by
    by_cases ha : s.adjacent = true
    · obtain ⟨q₁, hq₁, q₂, hq₂, hqadj⟩ := hadj_iff.mp ha
      -- One of `q₁, q₂` has `t = 1` and the other has `t = 2`!
      have hne12 : q₁ ≠ q₂ := hqadj.ne
      have hnt3_1 : G.numTrianglesAtVertex q₁ ≠ 3 := fun e =>
        pivot_count_three_not_adj_pivot G hinj hq₁ hq₂ e hqadj
      have hnt3_2 : G.numTrianglesAtVertex q₂ ≠ 3 := fun e =>
        pivot_count_three_not_adj_pivot G hinj hq₂ hq₁ e hqadj.symm
      have hge1 := (hpiv_le3 q₁ hq₁).1; have hle1 := (hpiv_le3 q₁ hq₁).2
      have hge2 := (hpiv_le3 q₂ hq₂).1; have hle2 := (hpiv_le3 q₂ hq₂).2
      have htne : G.numTrianglesAtVertex q₁ ≠ G.numTrianglesAtVertex q₂ := fun e =>
        hne12 (hinj (hpiv_sub hq₁) (hpiv_sub hq₂) e)
      have h12_pair : ∃ p₁ p₂, p₁ ∈ pivots G ∧ p₂ ∈ pivots G ∧ G.Adj p₁ p₂ ∧
          G.numTrianglesAtVertex p₁ = 1 ∧ G.numTrianglesAtVertex p₂ = 2 := by
        by_cases h1 : G.numTrianglesAtVertex q₁ = 1
        · exact ⟨q₁, q₂, hq₁, hq₂, hqadj, h1, by omega⟩
        · exact ⟨q₂, q₁, hq₂, hq₁, hqadj.symm, by omega, by omega⟩
      obtain ⟨p₁, p₂, hp₁, hp₂, hp12, ht1, ht2⟩ := h12_pair
      obtain ⟨w, y, z, hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩ :=
        adj_pivot_pair_shape G hinj hlo_ge1 hp₁ hp₂ hp12 ht1 ht2
      exact ⟨p₁, p₂, w, y, z, fun _ => ⟨hp₁, hp₂, hp12, ht1, ht2, hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩⟩
    · obtain ⟨v₀, _⟩ := card_pos.mp hU_pos
      exact ⟨v₀, v₀, v₀, v₀, v₀, fun h => (ha h).elim⟩
  obtain ⟨p₁, p₂, w, y, z, hadj_data⟩ := hex_adj
  -- Partition `pivots G` into `P_ind` and `if s.adjacent then {p₁, p₂} else ∅`!
  let P_ind : Finset α := if s.adjacent then (pivots G) \ {p₁, p₂} else pivots G
  have hPind_sub : P_ind ⊆ pivots G := by
    dsimp only [P_ind]; split_ifs; exact sdiff_subset; exact Subset.rfl
  have hUP : Disjoint U P_ind :=
    Finset.disjoint_left.mpr fun v hvU hvP => (mem_sdiff.mp hvU).2 (hPind_sub hvP)
  have hcore_part : core G = U ∪ P_ind ∪ (if s.adjacent then {p₁, p₂} else ∅) := by
    ext v; dsimp only [U, P_ind]
    by_cases ha : s.adjacent = true
    · obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
      simp only [ha, ↓reduceIte, mem_union, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · intro hvC; by_cases hvp : v ∈ pivots G
        · by_cases h12 : v = p₁ ∨ v = p₂; exact Or.inr h12; exact Or.inl (Or.inr ⟨hvp, h12⟩)
        · exact Or.inl (Or.inl ⟨hvC, hvp⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (rfl | rfl))
        · exact h
        · exact hpiv_sub h
        · exact hpiv_sub hp₁
        · exact hpiv_sub hp₂
    · simp only [Bool.not_eq_true] at ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte, union_empty, mem_union, mem_sdiff]
      constructor
      · intro hvC; by_cases hvp : v ∈ pivots G; exact Or.inr hvp; exact Or.inl ⟨hvC, hvp⟩
      · rintro (⟨h, _⟩ | h); exact h; exact hpiv_sub h
  -- Every `q ∈ P_ind` has `G.degree q = 3` and `G.neighborFinset q ⊆ U`!
  have hP_deg : ∀ q ∈ P_ind, G.degree q = 3 ∧ G.neighborFinset q ⊆ U := by
    intro q hq
    have hqp : q ∈ pivots G := hPind_sub hq
    obtain ⟨hqc, hd3, hcn⟩ := (mem_pivots G).mp hqp
    refine ⟨hd3, fun u hu => mem_sdiff.mpr ⟨?_, fun hup => ?_⟩⟩
    · rw [← hcn] at hu; exact (mem_filter.mp hu).1
    · have hqu : G.Adj q u := (G.mem_neighborFinset ..).mp hu
      have ha : s.adjacent = true := hadj_iff.mpr ⟨q, hqp, u, hup, hqu⟩
      obtain ⟨hp₁, hp₂, hp12, ht1, ht2, _⟩ := hadj_data ha
      have hq_not12 : q ≠ p₁ ∧ q ≠ p₂ := by
        simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at hq
        exact hq.2
      have hqt3 : G.numTrianglesAtVertex q = 3 := by
        have h1 := (hpiv_le3 q hqp).1; have h3 := (hpiv_le3 q hqp).2
        have hn1 : G.numTrianglesAtVertex q ≠ 1 := fun e => hq_not12.1 (hinj hqc (hpiv_sub hp₁) (e.trans ht1.symm))
        have hn2 : G.numTrianglesAtVertex q ≠ 2 := fun e => hq_not12.2 (hinj hqc (hpiv_sub hp₂) (e.trans ht2.symm))
        omega
      exact pivot_count_three_not_adj_pivot G hinj hqp hup hqt3 hqu
  have hadj_hyp : s.adjacent = true →
      p₁ ∉ U ∧ p₂ ∉ U ∧ p₁ ∉ P_ind ∧ p₂ ∉ P_ind ∧ p₁ ≠ p₂ ∧
      w ∈ U ∧ y ∈ U ∧ z ∈ U ∧ w ≠ y ∧ w ≠ z ∧ y ≠ z ∧
      G.neighborFinset p₁ = {p₂, w, y} ∧ G.neighborFinset p₂ = {p₁, w, z} ∧
      ¬ G.Adj w y ∧ G.Adj w z := fun ha => by
    obtain ⟨hp₁, hp₂, hp12, _, _, hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩ := hadj_data ha
    refine ⟨fun h => (mem_sdiff.mp h).2 hp₁, fun h => (mem_sdiff.mp h).2 hp₂, ?_, ?_, hp12.ne,
      hw, hy, hz, hwy, hwz, hyz, hN1, hN2, hnwy, hwz_adj⟩ <;>
    simp [P_ind, ha]
  -- Extract optional petal root/vertices and optional stub vertex!
  have hex_pet : ∃ r_pet y_pet z_pet : α,
      (s.mode = 2 → r_pet ∈ U ∧ y_pet ∉ core G ∧ z_pet ∉ core G ∧
        G.Adj r_pet y_pet ∧ G.Adj r_pet z_pet ∧ G.Adj y_pet z_pet ∧
        G.neighborFinset y_pet = {r_pet, z_pet} ∧ G.neighborFinset z_pet = {r_pet, y_pet} ∧
        G.neighborFinset r_pet \ core G = {y_pet, z_pet} ∧
        ∀ v ∈ core G, v ≠ r_pet → G.neighborFinset v = coreNeighbors G v) := by
    by_cases hm2 : s.mode = 2
    · obtain ⟨r_pet, hrC, y_pet, z_pet, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, hrest⟩ := hpetal hm2
      have hrU : r_pet ∈ U := mem_sdiff.mpr ⟨hrC, fun hrp => by
        have hcn := ((mem_pivots G).mp hrp).2.2
        have : y_pet ∈ G.neighborFinset r_pet \ core G := hNr ▸ by simp
        exact (mem_sdiff.mp this).2 (by rw [← hcn] at this; exact (mem_filter.mp (mem_sdiff.mp this).1).1)⟩
      exact ⟨r_pet, y_pet, z_pet, fun _ => ⟨hrU, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, hrest⟩⟩
    · obtain ⟨v₀, _⟩ := card_pos.mp hU_pos
      exact ⟨v₀, v₀, v₀, fun h => (hm2 h).elim⟩
  obtain ⟨r_pet, y_pet, z_pet, hpet_data⟩ := hex_pet
  have hex_stub : ∃ stub_v stub_w : α,
      (s.mode = 1 → stub_v ∈ U ∧ stub_w ∉ core G ∧ G.Adj stub_v stub_w ∧
        (coreNeighbors G stub_v).card = 2 ∧ G.numTrianglesAtVertex stub_v = 1 ∧
        G.neighborFinset stub_v \ core G = {stub_w} ∧
        ∀ v ∈ core G, v ≠ stub_v → G.neighborFinset v = coreNeighbors G v) := by
    by_cases hm1 : s.mode = 1
    · obtain ⟨sv, hsvC, sw, hswC, hsvw, hcn2, ht1, hNs, hrest⟩ := hstub hm1
      have hsvU : sv ∈ U := mem_sdiff.mpr ⟨hsvC, fun hsvp => by
        obtain ⟨_, hd3, hcn⟩ := (mem_pivots G).mp hsvp
        rw [hcn, G.card_neighborFinset_eq_degree] at hcn2; omega⟩
      exact ⟨sv, sw, fun _ => ⟨hsvU, hswC, hsvw, hcn2, ht1, hNs, hrest⟩⟩
    · obtain ⟨v₀, _⟩ := card_pos.mp hU_pos
      exact ⟨v₀, v₀, fun h => (hm1 h).elim⟩
  obtain ⟨stub_v, stub_w, hstub_data⟩ := hex_stub
  -- Define the unified proposal `prop : Finset α → Finset α` on `A := U.powersetCard s.r`!
  let A := U.powersetCard s.r
  let adjSet (D : Finset α) : Finset α :=
    if !s.adjacent then ∅
    else if w ∈ D ∧ y ∈ D ∧ z ∈ D then {p₁, p₂}
    else if y ∈ D then {p₁}
    else if z ∈ D then {p₂}
    else if w ∈ D then {p₁}
    else ∅
  let petSet (D : Finset α) : Finset α :=
    if s.mode = 2 ∧ r_pet ∈ D then {y_pet} else ∅
  let prop (D : Finset α) : Finset α :=
    (U \ D) ∪ (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) ∪ adjSet D ∪ petSet D
  -- Disjointness of the 4 parts of `prop D`:
  have hpart_disj_adj_U (D : Finset α) : Disjoint (adjSet D) U := by
    dsimp only [adjSet]; by_cases ha : s.adjacent = true
    · obtain ⟨hp1U, hp2U, _⟩ := hadj_hyp ha
      simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [Finset.disjoint_left, hp1U, hp2U]
    · simp [ha]
  have hpart_disj_adj_P (D : Finset α) : Disjoint (adjSet D) P_ind := by
    dsimp only [adjSet]; by_cases ha : s.adjacent = true
    · obtain ⟨_, _, hp1P, hp2P, _⟩ := hadj_hyp ha
      simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [Finset.disjoint_left, hp1P, hp2P]
    · simp [ha]
  have hpart_disj_pet_core (D : Finset α) : Disjoint (petSet D) (core G) := by
    dsimp only [petSet]; split_ifs with h
    · exact disjoint_singleton_left.mpr (hpet_data h.1).2.1
    · exact disjoint_empty_left _
  have hprop_U : ∀ D ∈ A, prop D ∩ U = U \ D := fun D _ => by
    ext x; simp only [prop, mem_inter, mem_union, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨(((hx | hx) | hx) | hx), hxU⟩
      · exact hx
      · exact (Finset.disjoint_left.mp hUP hxU hx.1).elim
      · exact (Finset.disjoint_right.mp (hpart_disj_adj_U D) hxU hx).elim
      · exact (Finset.disjoint_left.mp (hpart_disj_pet_core D) hx (mem_sdiff.mp hxU).1).elim
    · rintro ⟨hxU, hxD⟩; exact ⟨Or.inl (Or.inl (Or.inl ⟨hxU, hxD⟩)), hxU⟩
  have hprop_P : ∀ D ∈ A, prop D ∩ P_ind = P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card := fun D _ => by
    ext x; simp only [prop, mem_inter, mem_union, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨(((hx | hx) | hx) | hx), hxP⟩
      · exact (Finset.disjoint_left.mp hUP hx.1 hxP).elim
      · exact hx
      · exact (Finset.disjoint_right.mp (hpart_disj_adj_P D) hxP hx).elim
      · exact (Finset.disjoint_left.mp (hpart_disj_pet_core D) hx (hpiv_sub (hPind_sub hxP))).elim
    · rintro ⟨hxP, hge⟩; exact ⟨Or.inl (Or.inl (Or.inr ⟨hxP, hge⟩)), hxP⟩
  have hprop_adj : s.adjacent = true → ∀ D ∈ A,
      prop D ∩ {p₁, p₂} =
        if w ∈ D ∧ y ∈ D ∧ z ∈ D then {p₁, p₂}
        else if y ∈ D then {p₁} else if z ∈ D then {p₂} else if w ∈ D then {p₁} else ∅ := fun ha D _ => by
    obtain ⟨hp1U, hp2U, hp1P, hp2P, _⟩ := hadj_hyp ha
    have hsub12 : adjSet D ⊆ {p₁, p₂} := by
      dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
    have heq : prop D ∩ {p₁, p₂} = adjSet D := by
      ext x; simp only [prop, mem_inter, mem_union, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨(((hx | hx) | hx) | hx), hx12⟩
        · simp only [mem_insert, mem_singleton] at hx12
          rcases hx12 with rfl | rfl; exact (hp1U hx.1).elim; exact (hp2U hx.1).elim
        · simp only [mem_insert, mem_singleton] at hx12
          rcases hx12 with rfl | rfl; exact (hp1P hx.1).elim; exact (hp2P hx.1).elim
        · exact hx
        · have hxC : x ∈ core G := by
            obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
            simp only [mem_insert, mem_singleton] at hx12
            rcases hx12 with rfl | rfl; exact hpiv_sub hp₁; exact hpiv_sub hp₂
          exact (Finset.disjoint_left.mp (hpart_disj_pet_core D) hx hxC).elim
      · intro hx; exact ⟨Or.inl (Or.inr hx), hsub12 hx⟩
    rw [heq]; dsimp only [adjSet]; simp [ha]
  -- Bonus lower bound: sum of kept vertices OUTSIDE `U` across all `D ∈ A` is `≥ petB + indB + adjB`!
  have hPind_card : P_ind.card = (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).length := by
    by_cases ha : s.adjacent = true
    · obtain ⟨hp₁, hp₂, hp12, ht1, ht2, _⟩ := hadj_data ha
      have hsub : ({p₁, p₂} : Finset α) ⊆ pivots G := insert_subset hp₁ (singleton_subset_iff.mpr hp₂)
      have h12_mem : (1 : ℕ) ∈ s.pivots ∧ (2 : ℕ) ∈ s.pivots := by
        constructor
        · rw [← List.mem_toFinset, hpiv_list.2]; exact mem_image.mpr ⟨p₁, hp₁, ht1⟩
        · rw [← List.mem_toFinset, hpiv_list.2]; exact mem_image.mpr ⟨p₂, hp₂, ht2⟩
      have hfilt_eq : (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).toFinset =
          s.pivots.toFinset \ {1, 2} := by
        ext t; simp only [ha, Bool.true_and, List.mem_toFinset, List.mem_filter,
          Bool.not_eq_true', decide_eq_false_iff_not, mem_sdiff, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨hm, hgt⟩; exact ⟨hm, by omega, by omega⟩
        · rintro ⟨hm, hne1, hne2⟩
          have : t ∈ (pivots G).image G.numTrianglesAtVertex := hpiv_list.2 ▸ List.mem_toFinset.mpr hm
          obtain ⟨q, hq, rfl⟩ := mem_image.mp this
          have := (hpiv_le3 q hq).1; exact ⟨hm, by omega⟩
      have hnd_f : (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).Nodup := hpiv_list.1.filter _
      rw [← List.toFinset_card_of_nodup hnd_f, hfilt_eq,
        card_sdiff_of_subset (insert_subset (List.mem_toFinset.mpr h12_mem.1)
          (singleton_subset_iff.mpr (List.mem_toFinset.mpr h12_mem.2))),
        List.toFinset_card_of_nodup hpiv_list.1, card_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [P_ind, ha, ↓reduceIte, card_sdiff_of_subset hsub, hpiv_card, card_pair hp12.ne]
    · simp only [Bool.not_eq_true] at ha
      simp only [P_ind, ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
        List.filter_true, hpiv_card]
  have hbonus_kept :
      (if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) +
      P_ind.card * pickF n s.r +
      (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r + (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0) +
      ∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card ≤
      ∑ D ∈ A, (kept G (prop D)).card := by
    -- Split `kept G (prop D)` into `U`, `P_ind`, `adjSet D`, `petSet D`!
    have hsplit (D : Finset α) (hDA : D ∈ A) :
        (petSet D).card +
        (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card).card +
        (adjSet D).card +
        (U.filter fun v => v ∈ kept G (prop D)).card ≤ (kept G (prop D)).card := by
      have hpet_k : petSet D ⊆ kept G (prop D) := fun x hx => by
        dsimp only [petSet] at hx; split_ifs at hx with hp
        · have hxy := mem_singleton.mp hx; subst x
          obtain ⟨hrU, hyC, hzC, hry, hrz, hyz, hNy, hNz, _, _⟩ := hpet_data hp.1
          have hmem : y_pet ∈ prop D := mem_union.mpr (Or.inr (by simp [petSet, hp]))
          have hr_not : r_pet ∉ prop D := fun h => (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨h, hrU⟩)).2 hp.2
          have hz_not : z_pet ∉ prop D := by
            intro h; simp only [prop, mem_union, mem_sdiff, mem_filter] at h
            rcases h with (((h | h) | h) | h)
            · exact hzC (mem_sdiff.mp h.1).1
            · exact hzC (hpiv_sub (hPind_sub h.1))
            · have ha : s.adjacent = true := by
                dsimp only [adjSet] at h; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h
              obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
              have hsub12 : adjSet D ⊆ {p₁, p₂} := by
                dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> simp
              rcases mem_insert.mp (hsub12 h) with rfl | h2
              · exact hzC (hpiv_sub hp₁)
              · exact hzC (hpiv_sub (mem_singleton.mp h2 ▸ hp₂))
            · simp only [petSet, hp, and_self, ↓reduceIte, mem_singleton] at h
              exact hyz.ne h.symm
          refine mem_filter.mpr ⟨hmem, ?_⟩
          have hsub : ({r_pet, z_pet} : Finset α) ⊆ G.neighborFinset y_pet \ prop D :=
            insert_subset (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hry.symm, hr_not⟩)
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hyz, hz_not⟩))
          exact (by rw [card_pair hrz.ne] : 2 ≤ ({r_pet, z_pet} : Finset α).card).trans (card_le_card hsub)
        · simp at hx
      have hP_k : (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) ⊆ kept G (prop D) := fun q hq => by
        obtain ⟨hqP, hge⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hq))))), hge.trans (card_le_card fun x hx => ?_)⟩
        obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
        have hxU : x ∈ U := (mem_powersetCard.mp hDA).1 hxD
        exact mem_sdiff.mpr ⟨hxq, fun hxp => (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨hxp, hxU⟩)).2 hxD⟩
      have hadj_k : adjSet D ⊆ kept G (prop D) := fun p hp => by
        have ha : s.adjacent = true := by dsimp only [adjSet] at hp; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at hp
        obtain ⟨hp1U, hp2U, hp1P, hp2P, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hN1, hN2, _, _⟩ := hadj_hyp ha
        have hnotU : ∀ u ∈ U, u ∈ D → u ∉ prop D := fun u huU huD hup =>
          (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨hup, huU⟩)).2 huD
        have hp_in : p ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hp)))
        have hpa := hprop_adj ha D hDA
        dsimp only [adjSet] at hp; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        have mk2 (a b : α) (hne : a ≠ b) (ha1 : a ∈ G.neighborFinset p) (ha2 : a ∉ prop D)
            (hb1 : b ∈ G.neighborFinset p) (hb2 : b ∉ prop D) : p ∈ kept G (prop D) :=
          mem_filter.mpr ⟨hp_in, (by rw [card_pair hne] : 2 ≤ ({a, b} : Finset α).card).trans
            (card_le_card (insert_subset (mem_sdiff.mpr ⟨ha1, ha2⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hb1, hb2⟩))))⟩
        by_cases h1 : w ∈ D ∧ y ∈ D ∧ z ∈ D
        · simp only [h1, ↓reduceIte] at hp
          rcases mem_insert.mp hp with rfl | hp2
          · exact mk2 w y hwy (hN1 ▸ by simp) (hnotU w hwU h1.1) (hN1 ▸ by simp) (hnotU y hyU h1.2.1)
          · have hpe := mem_singleton.mp hp2; subst p
            exact mk2 w z hwz (hN2 ▸ by simp) (hnotU w hwU h1.1) (hN2 ▸ by simp) (hnotU z hzU h1.2.2)
        · simp only [h1, ↓reduceIte] at hp hpa
          by_cases h2 : y ∈ D
          · simp only [h2, ↓reduceIte, mem_singleton] at hp hpa
            subst p
            have hp2_not : p₂ ∉ prop D := fun h => by
              have : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
              rw [hpa] at this; simp [hp12.symm] at this
            exact mk2 p₂ y (fun e => hp2U (e ▸ hyU)) (hN1 ▸ by simp) hp2_not (hN1 ▸ by simp) (hnotU y hyU h2)
          · simp only [h2, ↓reduceIte] at hp hpa
            by_cases h3 : z ∈ D
            · simp only [h3, ↓reduceIte, mem_singleton] at hp hpa
              subst p
              have hp1_not : p₁ ∉ prop D := fun h => by
                have : p₁ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
                rw [hpa] at this; simp [hp12] at this
              exact mk2 p₁ z (fun e => hp1U (e ▸ hzU)) (hN2 ▸ by simp) hp1_not (hN2 ▸ by simp) (hnotU z hzU h3)
            · simp only [h3, ↓reduceIte] at hp hpa
              by_cases h4 : w ∈ D
              · simp only [h4, ↓reduceIte, mem_singleton] at hp hpa
                subst p
                have hp2_not : p₂ ∉ prop D := fun h => by
                  have : p₂ ∈ prop D ∩ {p₁, p₂} := mem_inter.mpr ⟨h, by simp⟩
                  rw [hpa] at this; simp [hp12.symm] at this
                exact mk2 p₂ w (fun e => hp2U (e ▸ hwU)) (hN1 ▸ by simp) hp2_not (hN1 ▸ by simp) (hnotU w hwU h4)
              · simp [h4] at hp
      have hU_k : (U.filter fun v => v ∈ kept G (prop D)) ⊆ kept G (prop D) := fun _ h => (mem_filter.mp h).2
      have hsub_all := union_subset (union_subset (union_subset hpet_k hP_k) hadj_k) hU_k
      have hd1 : Disjoint (petSet D) (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) :=
        Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp (hpart_disj_pet_core D) h1 (hpiv_sub (hPind_sub (mem_filter.mp h2).1))
      have hd2 : Disjoint (petSet D ∪ P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) (adjSet D) :=
        disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
          have ha : s.adjacent = true := by dsimp only [adjSet] at h2; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h2
          obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
          have hsub12 : adjSet D ⊆ {p₁, p₂} := by
            dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
          have hxC : x ∈ core G := by
            rcases mem_insert.mp (hsub12 h2) with rfl | h; exact hpiv_sub hp₁; exact hpiv_sub (mem_singleton.mp h ▸ hp₂)
          exact Finset.disjoint_left.mp (hpart_disj_pet_core D) h1 hxC,
          (hpart_disj_adj_P D).symm.mono_left (filter_subset ..)⟩
      have hd3 : Disjoint (petSet D ∪ (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card) ∪ adjSet D)
          (U.filter fun v => v ∈ kept G (prop D)) :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨
          Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp (hpart_disj_pet_core D) h1 (mem_sdiff.mp (mem_filter.mp h2).1).1,
          hUP.symm.mono (filter_subset ..) (filter_subset ..)⟩,
          (hpart_disj_adj_U D).mono_right (filter_subset ..)⟩
      have hcard_u := card_le_card hsub_all
      rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hcard_u
      exact hcard_u
    -- Sum `hsplit` over `D ∈ A` and evaluate each of the 4 terms!
    have hsum_le := sum_le_sum hsplit
    simp only [sum_add_distrib] at hsum_le
    -- Term 1: `∑ D ∈ A, (petSet D).card = if pet then ... else 0`
    have hT1 : (if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) =
        ∑ D ∈ A, (petSet D).card := by
      by_cases hm2 : s.mode = 2
      · have hpet_t : pet = true := by simp [pet, hm2]
        rw [ite_eq_left hpet_t]
        have hrU := (hpet_data hm2).1
        have hstep : ∑ D ∈ A, (petSet D).card = (A.filter fun D => Disjoint (∅ : Finset α) D ∧ {r_pet} ⊆ D).card := by
          rw [card_filter]
          refine sum_congr rfl fun D _ => ?_
          dsimp only [petSet]; by_cases hrD : r_pet ∈ D <;> simp [hm2, hrD]
        rw [hstep, card_powersetCard_inter_subset (empty_subset _) (singleton_subset_iff.mpr hrU) (disjoint_empty_left _) s.r]
        rw [card_empty, card_singleton, hU_card]
        by_cases hr0 : s.r = 0
        · simp [hr0]
        · simp [hr0, show ¬ s.r < 1 by omega, chooseF_eq]
      · have hpet_f : pet = false := by simp [pet, hm2]
        rw [ite_eq_right (by simp [hpet_f])]
        symm; exact sum_eq_zero fun D _ => by simp [petSet, hm2]
    -- Term 2: `∑ D ∈ A, (P_ind.filter ...).card = P_ind.card * pickF n s.r`
    have hT2 : P_ind.card * pickF n s.r =
        ∑ D ∈ A, (P_ind.filter fun q => 2 ≤ (G.neighborFinset q ∩ D).card).card := by
      simp only [card_filter]
      rw [sum_comm]
      have hq_cnt : ∀ q ∈ P_ind, ∑ D ∈ A, (if 2 ≤ (G.neighborFinset q ∩ D).card then 1 else 0) = pickF n s.r := by
        intro q hq
        rw [← card_filter, ← success_eq A (fun D => (G.neighborFinset q ∩ D).card) 2 le_rfl,
          profile_group U (G.neighborFinset q) (hP_deg q hq).2 s.r]
        have hq3 : (G.neighborFinset q).card = 3 := by rw [G.card_neighborFinset_eq_degree, (hP_deg q hq).1]
        simp only [Profile.success, group, hU_card, hq3, pickF, chooseF_eq]
        rfl
      rw [sum_congr rfl hq_cnt, sum_const, smul_eq_mul]
    -- Term 3: `∑ D ∈ A, (adjSet D).card = adjB`
    have hT3 : (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r +
        (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0) =
        ∑ D ∈ A, (adjSet D).card := by
      by_cases ha : s.adjacent = true
      · rw [ite_eq_left ha]
        obtain ⟨_, _, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, _⟩ := hadj_hyp ha
        have hstep : ∀ D ∈ A, (adjSet D).card =
            (if ¬ Disjoint ({w, y, z} : Finset α) D then 1 else 0) +
            (if ({w, y, z} : Finset α) ⊆ D then 1 else 0) := fun D _ => by
          dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hwD : w ∈ D <;> by_cases hyD : y ∈ D <;> by_cases hzD : z ∈ D <;>
            simp [hwD, hyD, hzD, hp12, Finset.disjoint_left, insert_subset_iff]
        rw [sum_congr rfl hstep, sum_add_distrib, ← card_filter, ← card_filter]
        have h3card : ({w, y, z} : Finset α).card = 3 := by
          rw [card_insert_of_notMem (by simp [hwy, hwz]), card_pair hyz]
        have h3sub : ({w, y, z} : Finset α) ⊆ U := insert_subset hwU (insert_subset hyU (singleton_subset_iff.mpr hzU))
        have hc_ge1 : (A.filter fun D => ¬ Disjoint ({w, y, z} : Finset α) D).card =
            chooseF n s.r - chooseF (n - 3) s.r := by
          have hcomp := card_filter_add_card_filter_not (s := A) (p := fun D => Disjoint ({w, y, z} : Finset α) D)
          have hc0 : (A.filter fun D => Disjoint ({w, y, z} : Finset α) D).card = chooseF (n - 3) s.r := by
            have h1 := card_powersetCard_inter_subset (U := U) (S := {w, y, z}) (T := ∅)
              h3sub (empty_subset _) (disjoint_empty_right _) s.r
            simp only [empty_subset, and_true, card_empty, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
              hU_card, h3card] at h1
            rw [h1, chooseF_eq]
          have hAcard : A.card = chooseF n s.r := by rw [card_powersetCard, hU_card, chooseF_eq]
          omega
        have hc_all3 : (A.filter fun D => ({w, y, z} : Finset α) ⊆ D).card =
            if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3) := by
          have h1 := card_powersetCard_inter_subset (U := U) (S := ∅) (T := {w, y, z})
            (empty_subset _) h3sub (disjoint_empty_left _) s.r
          simp only [disjoint_empty_left, true_and, card_empty, Nat.sub_zero, hU_card, h3card] at h1
          rw [h1]; by_cases hr3 : s.r < 3 <;> simp [hr3, chooseF_eq]
        rw [hc_ge1, hc_all3]
      · rw [ite_eq_right ha]; symm; exact sum_eq_zero fun D _ => by simp [adjSet, ha]
    -- Term 4: `∑ D ∈ A, (U.filter ...).card = ∑ v ∈ U, (A.filter ...).card`
    have hT4 : ∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card =
        ∑ D ∈ A, (U.filter fun v => v ∈ kept G (prop D)).card := by
      simp only [card_filter]; rw [sum_comm]
    rw [hT1, hT2, hT3, hT4]
    exact hsum_le
  -- Now define per-vertex parameters `(a v, b v, c v, tag v, root v, leaf v, k v)` for `v ∈ U`!
  let N_U (v : α) := G.neighborFinset v ∩ U
  let P_v (v : α) := P_ind.filter (G.Adj v)
  let va (v : α) := ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0).card
  let vb (v : α) := ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1).card
  let vc (v : α) := ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2).card
  let vtag (v : α) : ℕ := if s.adjacent ∧ v = w then 1 else if s.adjacent ∧ v = y then 2 else if s.adjacent ∧ v = z then 3 else 0
  let vroot (v : α) : ℕ := if s.mode = 2 ∧ v = r_pet then 1 else 0
  let vleaf (v : α) : ℕ := if s.mode = 1 ∧ v = stub_v then 1 else 0
  -- Verify total slot sums over `U` match `s.goal` AND expose individual slot totals!
  have hslot_all :
      (∑ v ∈ U, va v = s.slots.getD 0 0) ∧
      (∑ v ∈ U, vb v = s.slots.getD 1 0) ∧
      (∑ v ∈ U, vc v = s.slots.getD 2 0) ∧
      (∑ v ∈ U, (if vtag v = 1 then (1 : ℕ) else 0) = s.slots.getD 3 0) ∧
      (∑ v ∈ U, (if vtag v = 2 then (1 : ℕ) else 0) = s.slots.getD 4 0) ∧
      (∑ v ∈ U, (if vtag v = 3 then (1 : ℕ) else 0) = s.slots.getD 5 0) ∧
      (∑ v ∈ U, otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v) =
      (List.range 7).foldl (fun acc i => acc + cert.prices.getD i 0 * s.goal.getD i 0) 0) := by
    -- Compute the 7 sums over `U`!
    have hind_slots : ∀ sidx : ℕ, sidx ≤ 2 →
        ∑ v ∈ U, ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = sidx).card =
        ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
          ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = sidx).card := fun sidx _ => by
      simp only [card_filter, P_v, N_U, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have hNqU := (hP_deg q hq).2
      rw [← sum_subset hNqU (fun v _ hv => by
        simp [show ¬ G.Adj v q from fun h => hv ((G.mem_neighborFinset ..).mpr h.symm)])]
      refine sum_congr rfl fun v hv => ?_
      have hvq : G.Adj v q := ((G.mem_neighborFinset ..).mp hv).symm
      simp [hvq]
    have hsl_fold : ∀ (ps : List ℕ) (acc0 acc1 acc2 : ℕ),
        (ps.foldl (fun (acc : List ℕ) cnt =>
          if s.adjacent && cnt ≤ 2 then acc
          else
            let inc := if cnt = 1 then [1, 2, 0] else if cnt = 2 then [0, 2, 1] else [0, 0, 3]
            [acc.getD 0 0 + inc.getD 0 0, acc.getD 1 0 + inc.getD 1 0, acc.getD 2 0 + inc.getD 2 0])
          [acc0, acc1, acc2]) =
        [acc0 + (ps.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else if cnt = 1 then 1 else 0).sum,
         acc1 + (ps.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else if cnt = 1 then 2 else if cnt = 2 then 2 else 0).sum,
         acc2 + (ps.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else if cnt = 1 then 0 else if cnt = 2 then 1 else 3).sum] := by
      intro ps; induction ps with
      | nil => intro a0 a1 a2; simp
      | cons cnt ps ih =>
        intro a0 a1 a2
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hskip : (s.adjacent && cnt ≤ 2) = true
        · simp only [hskip, ↓reduceIte, Nat.zero_add]; exact ih a0 a1 a2
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h1 h2 <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
            rw [ih] <;> simp [Nat.add_assoc]
    have hPind_img : P_ind.image G.numTrianglesAtVertex =
        (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).toFinset := by
      ext t; simp only [mem_image, List.mem_toFinset, List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨q, hqP, rfl⟩
        have hqp := hPind_sub hqP
        have htm : G.numTrianglesAtVertex q ∈ s.pivots :=
          List.mem_toFinset.mp (hpiv_list.2 ▸ mem_image_of_mem _ hqp)
        refine ⟨htm, ?_⟩
        by_cases ha : s.adjacent = true
        · simp only [ha, Bool.true_and, decide_eq_false_iff_not, not_le]
          obtain ⟨hp₁, hp₂, _, ht1, ht2, _⟩ := hadj_data ha
          simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at hqP
          have h1 := (hpiv_le3 q hqp).1; have h3 := (hpiv_le3 q hqp).2
          have hn1 : G.numTrianglesAtVertex q ≠ 1 := fun e => hqP.2.1 (hinj (hpiv_sub hqp) (hpiv_sub hp₁) (e.trans ht1.symm))
          have hn2 : G.numTrianglesAtVertex q ≠ 2 := fun e => hqP.2.2 (hinj (hpiv_sub hqp) (hpiv_sub hp₂) (e.trans ht2.symm))
          omega
        · simp [ha]
      · rintro ⟨htm, hkeep⟩
        have htimg : t ∈ (pivots G).image G.numTrianglesAtVertex := hpiv_list.2 ▸ List.mem_toFinset.mpr htm
        obtain ⟨q, hqp, rfl⟩ := mem_image.mp htimg
        refine ⟨q, ?_, rfl⟩
        dsimp only [P_ind]; by_cases ha : s.adjacent = true
        · simp only [ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or]
          obtain ⟨_, _, _, ht1, ht2, _⟩ := hadj_data ha
          simp only [ha, Bool.true_and, decide_eq_false_iff_not, not_le] at hkeep
          exact ⟨hqp, fun e => by subst e; omega, fun e => by subst e; omega⟩
        · simp [ha, hqp]
    have hsum_Pind : ∀ (f : ℕ → ℕ),
        ∑ q ∈ P_ind, f (G.numTrianglesAtVertex q) =
        (s.pivots.map fun cnt => if s.adjacent && cnt ≤ 2 then 0 else f cnt).sum := fun f => by
      have hinjP : Set.InjOn G.numTrianglesAtVertex P_ind := hinj.mono (hPind_sub.trans hpiv_sub)
      rw [← sum_image (fun a ha b hb heq => hinjP ha hb heq), hPind_img]
      have hnd : (s.pivots.filter fun cnt => !(s.adjacent && cnt ≤ 2)).Nodup := hpiv_list.1.filter _
      rw [List.sum_toFinset _ hnd]
      have haux : ∀ (l : List ℕ), ((l.filter fun cnt => !(s.adjacent && decide (cnt ≤ 2))).map f).sum =
          (l.map fun cnt => if s.adjacent && decide (cnt ≤ 2) then 0 else f cnt).sum := by
        intro l; induction l with
        | nil => simp
        | cons cnt ps ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h : (s.adjacent && decide (cnt ≤ 2)) = true
          · rw [h]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · have hf : (s.adjacent && decide (cnt ≤ 2)) = false := Bool.eq_false_iff.mpr h
            rw [hf]; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]
      exact haux s.pivots
    have hs0 : ∑ v ∈ U, va v = s.slots.getD 0 0 := by
      rw [hind_slots 0 (by decide)]
      have h1 : ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
            ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = 0).card =
          ∑ q ∈ P_ind, (if G.numTrianglesAtVertex q = 1 then 1 else 0) :=
        sum_congr rfl fun q hq => by
          have hov := ind_pivot_overlap_slots G (hPind_sub hq) (hP_deg q hq).2 (hpiv_le3 q (hPind_sub hq)).1
          have hfst := congrArg Prod.fst hov
          dsimp only at hfst; rw [hfst]; split_ifs <;> rfl
      rw [h1, hsum_Pind (fun t => if t = 1 then 1 else 0)]
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> simp
    have hs1 : ∑ v ∈ U, vb v = s.slots.getD 1 0 := by
      rw [hind_slots 1 (by decide)]
      have h1 : ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
            ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = 1).card =
          ∑ q ∈ P_ind, (if G.numTrianglesAtVertex q = 1 then 2 else if G.numTrianglesAtVertex q = 2 then 2 else 0) :=
        sum_congr rfl fun q hq => by
          have hov := ind_pivot_overlap_slots G (hPind_sub hq) (hP_deg q hq).2 (hpiv_le3 q (hPind_sub hq)).1
          have hsnd := congrArg (fun p => p.2.1) hov
          dsimp only at hsnd; rw [hsnd]; split_ifs <;> rfl
      rw [h1, hsum_Pind (fun t => if t = 1 then 2 else if t = 2 then 2 else 0)]
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> simp
    have hs2 : ∑ v ∈ U, vc v = s.slots.getD 2 0 := by
      rw [hind_slots 2 (by decide)]
      have h1 : ∑ q ∈ P_ind, ((G.neighborFinset q).filter fun v =>
            ((G.neighborFinset v ∩ U) ∩ G.neighborFinset q).card = 2).card =
          ∑ q ∈ P_ind, (if G.numTrianglesAtVertex q = 1 then 0 else if G.numTrianglesAtVertex q = 2 then 1 else 3) :=
        sum_congr rfl fun q hq => by
          have hov := ind_pivot_overlap_slots G (hPind_sub hq) (hP_deg q hq).2 (hpiv_le3 q (hPind_sub hq)).1
          have hthd := congrArg (fun p => p.2.2) hov
          dsimp only at hthd; rw [hthd]; split_ifs <;> rfl
      rw [h1, hsum_Pind (fun t => if t = 1 then 0 else if t = 2 then 1 else 3)]
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> simp
    have htag_sum (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
        ∑ v ∈ U, (if vtag v = k then (1 : ℕ) else 0) = s.slots.getD (2 + k) 0 := by
      have hsl_base_len : (s.pivots.foldl (fun (acc : List ℕ) cnt =>
          if s.adjacent && cnt ≤ 2 then acc
          else
            let inc := if cnt = 1 then [1, 2, 0] else if cnt = 2 then [0, 2, 1] else [0, 0, 3]
            [acc.getD 0 0 + inc.getD 0 0, acc.getD 1 0 + inc.getD 1 0, acc.getD 2 0 + inc.getD 2 0])
          [0, 0, 0]).length = 3 := by rw [hsl_fold]; rfl
      by_cases ha : s.adjacent = true
      · obtain ⟨_, _, _, _, _, hwU, hyU, hzU, hwy, hwz, hyz, _⟩ := hadj_hyp ha
        have hrhs : s.slots.getD (2 + k) 0 = 1 := by
          unfold OtherSpec.slots; rw [hsl_fold]; simp only [ha, ↓reduceIte]
          rcases hk with rfl | rfl | rfl <;> rfl
        rw [hrhs]
        rcases hk with rfl | rfl | rfl
        · rw [sum_eq_single w]
          · simp [vtag, ha]
          · intro v _ hvw; simp [vtag, ha, hvw]; split_ifs <;> simp
          · intro h; exact (h hwU).elim
        · rw [sum_eq_single y]
          · simp [vtag, ha, hwy.symm]
          · intro v _ hvy; simp [vtag, ha, hvy]; split_ifs <;> simp
          · intro h; exact (h hyU).elim
        · rw [sum_eq_single z]
          · simp [vtag, ha, hwz.symm, hyz.symm]
          · intro v _ hvz; simp [vtag, ha, hvz]; split_ifs <;> simp
          · intro h; exact (h hzU).elim
      · have hrhs : s.slots.getD (2 + k) 0 = 0 := by
          unfold OtherSpec.slots; rw [hsl_fold]; simp only [ha, Bool.false_eq_true, ↓reduceIte]
          rcases hk with rfl | rfl | rfl <;> rfl
        rw [hrhs]; exact sum_eq_zero fun v _ => by
          have : vtag v = 0 := by simp [vtag, ha]
          rw [this]; rcases hk with rfl | rfl | rfl <;> rfl
    have hroot_sum : ∑ v ∈ U, vroot v = if s.mode == 2 then 1 else 0 := by
      by_cases hm2 : s.mode = 2
      · have hrU := (hpet_data hm2).1
        simp only [hm2, beq_self_eq_true, ↓reduceIte]
        rw [sum_eq_single r_pet]
        · simp [vroot, hm2]
        · intro v _ hvr; simp [vroot, hm2, hvr]
        · intro h; exact (h hrU).elim
      · simp only [beq_iff_eq, hm2, ↓reduceIte]
        exact sum_eq_zero fun v _ => by simp [vroot, hm2]
    -- Combine all 7 terms in `ℤ`!
    have hr7 : (List.range 7).foldl (fun acc i => acc + cert.prices.getD i 0 * s.goal.getD i 0) 0 =
        cert.prices.getD 0 0 * s.goal.getD 0 0 + cert.prices.getD 1 0 * s.goal.getD 1 0 +
        cert.prices.getD 2 0 * s.goal.getD 2 0 + cert.prices.getD 3 0 * s.goal.getD 3 0 +
        cert.prices.getD 4 0 * s.goal.getD 4 0 + cert.prices.getD 5 0 * s.goal.getD 5 0 +
        cert.prices.getD 6 0 * s.goal.getD 6 0 := by
      simp [List.range_succ]
    have hsl_len6 : s.slots.length = 6 := by
      unfold OtherSpec.slots; rw [hsl_fold]; split_ifs <;> rfl
    have hg_get : ∀ i < 6, s.goal.getD i 0 = Int.ofNat (s.slots.getD i 0) := fun i hi => by
      unfold OtherSpec.goal
      have hlen : (s.slots.map Int.ofNat).length = 6 := by simp [hsl_len6]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem?_map, List.getD_eq_getElem?_getD]
      have hsome : i < s.slots.length := by omega
      simp [hsome]
    have hg6 : s.goal.getD 6 0 = if s.mode == 2 then 1 else 0 := by
      unfold OtherSpec.goal
      have hlen : (s.slots.map Int.ofNat).length = 6 := by simp [hsl_len6]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hlen]
    refine ⟨hs0, hs1, hs2, htag_sum 1 (Or.inl rfl), htag_sum 2 (Or.inr (Or.inl rfl)),
      htag_sum 3 (Or.inr (Or.inr rfl)), ?_⟩
    rw [hr7, hg_get 0 (by decide), hg_get 1 (by decide), hg_get 2 (by decide),
      hg_get 3 (by decide), hg_get 4 (by decide), hg_get 5 (by decide), hg6]
    simp only [otherFlowVal, sum_add_distrib, ← mul_sum]
    have cast_sum (f : α → ℕ) : (∑ v ∈ U, (f v : ℤ)) = ((∑ v ∈ U, f v : ℕ) : ℤ) :=
      (Nat.cast_sum U f).symm
    have cast_ite (P : α → Prop) [DecidablePred P] :
        (∑ v ∈ U, (if P v then (1 : ℤ) else 0)) = ((∑ v ∈ U, if P v then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; refine sum_congr rfl fun v _ => by split_ifs <;> rfl
    simp only [cast_sum, cast_ite, hs0, hs1, hs2, htag_sum 1 (Or.inl rfl),
      htag_sum 2 (Or.inr (Or.inl rfl)), htag_sum 3 (Or.inr (Or.inr rfl)), hroot_sum]
    change _ = _
    by_cases hm2 : s.mode = 2 <;> simp [hm2]
  obtain ⟨hs0_sum, hs1_sum, hs2_sum, ht1_sum, ht2_sum, ht3_sum, hslot_sums⟩ := hslot_all
  -- Now get the rank matching `vs` for `U` against `cert.ranks`!
  have hU_lo : ∀ v ∈ U, lo ≤ G.numTrianglesAtVertex v := fun v hv => hlo v (mem_sdiff.mp hv).1
  have hU_excl : ∀ v ∈ U, G.numTrianglesAtVertex v ∉ s.pivots := fun v hv hm => by
    have htimg : G.numTrianglesAtVertex v ∈ (pivots G).image G.numTrianglesAtVertex :=
      hpiv_list.2 ▸ List.mem_toFinset.mpr hm
    obtain ⟨q, hqp, hqt⟩ := mem_image.mp htimg
    exact (mem_sdiff.mp hv).2 (hinj (hpiv_sub hqp) (mem_sdiff.mp hv).1 hqt ▸ hqp)
  obtain ⟨vs, hvs_nd, hvs_set, hvs_le⟩ :=
    expectedRanks_matching (hinj.mono sdiff_subset) hU_card hU_lo hU_excl
  have hranks_eq' : cert.ranks.map Rank.number = expectedRanks lo n s.pivots := by
    dsimp only [lo, n, m, pet]; simpa only [beq_iff_eq] using hranks_eq
  rw [← hranks_eq'] at hvs_le
  have hrf : List.Forall₂ (fun rk v => rk.number ≤ G.numTrianglesAtVertex v ∧
      (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo))
      cert.ranks vs :=
    List.forall₂_map_left_iff.mp hvs_le
  -- Under `hno_le`, NO doubling cut `c : α → Bool` can exist on any `v ∈ U` with `vroot v = 0`!
  have hno_double : ∀ {v : α}, v ∈ U → vroot v = 0 →
      ¬ ∃ c : α → Bool,
        (∀ b, Feasible G (insert v (side ((core G).erase v) c b))) ∧
        (insert v (side ((core G).erase v) c false)).card +
          (insert v (side ((core G).erase v) c true)).card = (core G).card + 1 := by
    intro v hvU hvrt ⟨c, hfeas, hsum⟩
    have hvC : v ∈ core G := (mem_sdiff.mp hvU).1
    obtain ⟨k, hk⟩ := hodd
    by_cases hm2 : s.mode = 2
    · obtain ⟨_, hyC, hzC, hry, hrz, hyz, hNy, _, _, _⟩ := hpet_data hm2
      have hvr : v ≠ r_pet := fun e => by simp [vroot, hm2, e] at hvrt
      have hN : ∀ w, G.Adj y_pet w → w = r_pet ∨ w = z_pet := fun w hw => by
        have hm : w ∈ ({r_pet, z_pet} : Finset α) := hNy ▸ (G.mem_neighborFinset ..).mpr hw
        simpa using hm
      obtain ⟨SA, SB, hFA, hFB, hAB⟩ := petal_augments_double G hvr hyC hzC hry.symm hyz hrz.ne hN hfeas hvC hsum
      have hA := hno_le SA hFA; have hB := hno_le SB hFB
      have hcm : (core G).card = s.h - 2 := by rw [hcore_card]; dsimp only [m, pet]; simp [hm2]; omega
      omega
    · have hA := hno_le _ (hfeas false); have hB := hno_le _ (hfeas true)
      have hcm : (core G).card = s.h - 1 := by rw [hcore_card]; dsimp only [m, pet]; simp [hm2]
      omega
  -- Prove per-vertex bound: for every `(rk, v)` in `hrf`, `rk.bound ≤ kept_count v + otherFlowVal v`!
  have hbound_each : List.Forall₂
      (fun rk v => rk.bound ≤ Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v))
      cert.ranks vs := by
    have hmem_pair : List.Forall₂
        (fun rk v => rk ∈ cert.ranks ∧ v ∈ U ∧ rk.number ≤ G.numTrianglesAtVertex v ∧
          (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo))
        cert.ranks vs := by
      have h1 : ∀ (l₁ : List Rank) (l₂ : List α),
          List.Forall₂ (fun rk v => rk.number ≤ G.numTrianglesAtVertex v ∧
            (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo)) l₁ l₂ →
          (∀ rk ∈ l₁, rk ∈ cert.ranks) → (∀ v ∈ l₂, v ∈ U) →
          List.Forall₂ (fun rk v => rk ∈ cert.ranks ∧ v ∈ U ∧ rk.number ≤ G.numTrianglesAtVertex v ∧
            (rk.number = lo → lo ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = lo)) l₁ l₂ := by
        intro l₁ l₂ h
        induction h with
        | nil => intros; exact .nil
        | @cons a b l₁ l₂ hab _ ih =>
          intro h1 h2
          exact .cons ⟨h1 a (List.mem_cons_self ..), h2 b (List.mem_cons_self ..), hab.1, hab.2⟩
            (ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)))
      exact h1 cert.ranks vs hrf (fun _ h => h) (fun v hv => by
        change v ∈ core G \ pivots G; rw [← hvs_set]; exact List.mem_toFinset.mpr hv)
    refine hmem_pair.imp fun {rk v} ⟨hrk_mem, hvU, hrk_le, hrk_pin⟩ => ?_
    have hvC : v ∈ core G := (mem_sdiff.mp hvU).1
    have hv_notP : v ∉ pivots G := (mem_sdiff.mp hvU).2
    -- Bounds on `va v, vb v, vc v, vtag v, vroot v, vleaf v, (N_U v).card`:
    have hva_le1 : va v ≤ 1 := by
      have hsub : ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0).image G.numTrianglesAtVertex ⊆ {1} := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1
        have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov := ind_pivot_overlap_slots G (hPind_sub hqP) (hP_deg q hqP).2 (hpiv_le3 q (hPind_sub hqP)).1
        have hv_in : v ∈ (G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 0 :=
          mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq.symm, (mem_filter.mp hq).2⟩
        have hpos : 0 < ((G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 0).card := card_pos.mpr ⟨v, hv_in⟩
        have hfst := congrArg Prod.fst hov; dsimp only at hfst
        by_cases h1 : G.numTrianglesAtVertex q = 1
        · exact mem_singleton.mpr h1
        · by_cases h2 : G.numTrianglesAtVertex q = 2
          · rw [ite_eq_right h1, ite_eq_left h2] at hfst; rw [hfst] at hpos; omega
          · rw [ite_eq_right h1, ite_eq_right h2] at hfst; rw [hfst] at hpos; omega
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0) :=
        hinj.mono (fun q hq => hpiv_sub (hPind_sub (mem_filter.mp (mem_filter.mp hq).1).1))
      dsimp only [va]; rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans (by simp)
    have hvb_le2 : vb v ≤ 2 := by
      have hsub : ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1).image G.numTrianglesAtVertex ⊆ {1, 2} := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1
        have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov := ind_pivot_overlap_slots G (hPind_sub hqP) (hP_deg q hqP).2 (hpiv_le3 q (hPind_sub hqP)).1
        have hv_in : v ∈ (G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 1 :=
          mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq.symm, (mem_filter.mp hq).2⟩
        have hpos : 0 < ((G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 1).card := card_pos.mpr ⟨v, hv_in⟩
        have hsnd := congrArg (fun p => p.2.1) hov; dsimp only at hsnd
        by_cases h1 : G.numTrianglesAtVertex q = 1
        · simp [h1]
        · by_cases h2 : G.numTrianglesAtVertex q = 2
          · simp [h2]
          · simp only [h1, h2, ↓reduceIte] at hsnd; rw [hsnd] at hpos; omega
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1) :=
        hinj.mono (fun q hq => hpiv_sub (hPind_sub (mem_filter.mp (mem_filter.mp hq).1).1))
      dsimp only [vb]; rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans card_le_two
    have hvc_le2 : vc v ≤ 2 := by
      have hsub : ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2).image G.numTrianglesAtVertex ⊆ {2, 3} := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1
        have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov := ind_pivot_overlap_slots G (hPind_sub hqP) (hP_deg q hqP).2 (hpiv_le3 q (hPind_sub hqP)).1
        have hv_in : v ∈ (G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 2 :=
          mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq.symm, (mem_filter.mp hq).2⟩
        have hpos : 0 < ((G.neighborFinset q).filter fun u =>
            ((G.neighborFinset u ∩ U) ∩ G.neighborFinset q).card = 2).card := card_pos.mpr ⟨v, hv_in⟩
        have hthd := congrArg (fun p => p.2.2) hov; dsimp only at hthd
        by_cases h1 : G.numTrianglesAtVertex q = 1
        · simp only [h1, ↓reduceIte] at hthd; rw [hthd] at hpos; omega
        · by_cases h2 : G.numTrianglesAtVertex q = 2
          · simp [h2]
          · have h3 := (hpiv_le3 q (hPind_sub hqP)).2; have h1' := (hpiv_le3 q (hPind_sub hqP)).1
            simp [show G.numTrianglesAtVertex q = 3 by omega]
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2) :=
        hinj.mono (fun q hq => hpiv_sub (hPind_sub (mem_filter.mp (mem_filter.mp hq).1).1))
      dsimp only [vc]; rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans card_le_two
    have hva_le : va v ≤ min 1 (s.slots.getD 0 0) :=
      le_min hva_le1 (hs0_sum ▸ single_le_sum (fun _ _ => Nat.zero_le _) hvU)
    have hvb_le : vb v ≤ min 2 (s.slots.getD 1 0) :=
      le_min hvb_le2 (hs1_sum ▸ single_le_sum (fun _ _ => Nat.zero_le _) hvU)
    have hvc_le : vc v ≤ min 2 (s.slots.getD 2 0) :=
      le_min hvc_le2 (hs2_sum ▸ single_le_sum (fun _ _ => Nat.zero_le _) hvU)
    have hP_ov : ∀ q ∈ P_v v, (N_U v ∩ G.neighborFinset q).card ≤ 2 := fun q hq => by
      have hqP := (mem_filter.mp hq).1; have hvq := (mem_filter.mp hq).2
      have hsub : N_U v ∩ G.neighborFinset q ⊆ (G.neighborFinset q).erase v := fun u hu =>
        mem_erase.mpr ⟨fun e => ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hu).1).1).ne e.symm,
          (mem_inter.mp hu).2⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm), G.card_neighborFinset_eq_degree,
        (hP_deg q hqP).1] at hle
      exact hle
    have habc_eq : va v + vb v + vc v = (P_v v).card := by
      have hpart : P_v v = ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0) ∪
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1) ∪
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2) := by
        ext q; simp only [mem_union, mem_filter]
        constructor
        · intro hq
          have hle := hP_ov q hq
          have h3 : (N_U v ∩ G.neighborFinset q).card = 0 ∨ (N_U v ∩ G.neighborFinset q).card = 1 ∨
              (N_U v ∩ G.neighborFinset q).card = 2 := by omega
          rcases h3 with h | h | h
          · exact Or.inl (Or.inl ⟨hq, h⟩)
          · exact Or.inl (Or.inr ⟨hq, h⟩)
          · exact Or.inr ⟨hq, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd01 : Disjoint ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0)
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1) :=
        Finset.disjoint_left.mpr fun q h0 h1 => by have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
      have hd012 : Disjoint (((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 0) ∪
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 1))
          ((P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2) :=
        Finset.disjoint_left.mpr fun q h01 h2 => by
          have := (mem_filter.mp h2).2
          rcases mem_union.mp h01 with h0 | h1
          · have := (mem_filter.mp h0).2; omega
          · have := (mem_filter.mp h1).2; omega
      conv_rhs => rw [hpart, card_union_of_disjoint hd012, card_union_of_disjoint hd01]
    have habc_le3 : va v + vb v + vc v ≤ 3 := by
      rw [habc_eq]
      have hsub : (P_v v).image G.numTrianglesAtVertex ⊆ {1, 2, 3} := by
        intro t ht; obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        have := hpiv_le3 q (hPind_sub (mem_filter.mp hq).1)
        simp only [mem_insert, mem_singleton]; omega
      have hinj' : Set.InjOn G.numTrianglesAtVertex ↑(P_v v) :=
        hinj.mono fun q hq => hpiv_sub (hPind_sub (mem_filter.mp hq).1)
      rw [← card_image_of_injOn hinj']
      exact (card_le_card hsub).trans card_le_three
    have hvtag_le3 : vtag v ≤ 3 := by dsimp only [vtag]; split_ifs <;> omega
    have hvtag_ok : ¬ ((vtag v = 1 ∧ s.slots.getD 3 0 = 0) ∨ (vtag v = 2 ∧ s.slots.getD 4 0 = 0) ∨
        (vtag v = 3 ∧ s.slots.getD 5 0 = 0)) := by
      rintro (⟨h1, hz⟩ | ⟨h2, hz⟩ | ⟨h3, hz⟩)
      · have hle := single_le_sum (f := fun u => if vtag u = 1 then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hvU
        rw [ht1_sum, hz, ite_eq_left h1] at hle; omega
      · have hle := single_le_sum (f := fun u => if vtag u = 2 then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hvU
        rw [ht2_sum, hz, ite_eq_left h2] at hle; omega
      · have hle := single_le_sum (f := fun u => if vtag u = 3 then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hvU
        rw [ht3_sum, hz, ite_eq_left h3] at hle; omega
    have hvroot_le : vroot v ≤ if pet then 1 else 0 := by
      dsimp only [vroot, pet]; by_cases hm2 : s.mode = 2 <;> simp [hm2]; split_ifs <;> omega
    have hvleaf_le : vleaf v ≤ if stub then 1 else 0 := by
      dsimp only [vleaf, stub]; by_cases hm1 : s.mode = 1 <;> simp [hm1]; split_ifs <;> omega
    have hnot_rl : ¬ (vroot v = 1 ∧ vleaf v = 1) := by
      dsimp only [vroot, vleaf]; rintro ⟨h1, h2⟩; split_ifs at h1; split_ifs at h2; omega
    have hk_le : (N_U v).card ≤ n - 1 := by
      have hsub : N_U v ⊆ U.erase v := fun u hu =>
        mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hu).1).ne.symm, (mem_inter.mp hu).2⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hvU, hU_card] at this; exact this
    -- Core degree `d = (coreNeighbors G v).card = (N_U v).card + j`!
    set j := va v + vb v + vc v + (if vtag v = 1 then 2 else if vtag v = 0 then 0 else 1)
    have hdeg_core : (coreNeighbors G v).card = (N_U v).card + j := by
      have hpart_cn : coreNeighbors G v = N_U v ∪ P_v v ∪
          (if s.adjacent then ({p₁, p₂} : Finset α).filter (G.Adj v) else ∅) := by
        ext u; simp only [coreNeighbors, N_U, P_v, mem_union, mem_filter, mem_inter, G.mem_neighborFinset]
        rw [hcore_part]; simp only [mem_union]
        by_cases ha : s.adjacent = true
        · simp only [ha, ↓reduceIte, mem_filter]
          constructor
          · rintro ⟨((h | h) | h), hv⟩
            · exact Or.inl (Or.inl ⟨hv, h⟩)
            · exact Or.inl (Or.inr ⟨h, hv⟩)
            · exact Or.inr ⟨h, hv⟩
          · rintro ((⟨hv, h⟩ | ⟨h, hv⟩) | ⟨h, hv⟩)
            · exact ⟨Or.inl (Or.inl h), hv⟩
            · exact ⟨Or.inl (Or.inr h), hv⟩
            · exact ⟨Or.inr h, hv⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, notMem_empty, or_false]
          constructor
          · rintro ⟨h | h, hv⟩
            · exact Or.inl ⟨hv, h⟩
            · exact Or.inr ⟨h, hv⟩
          · rintro (⟨hv, h⟩ | ⟨h, hv⟩)
            · exact ⟨Or.inl h, hv⟩
            · exact ⟨Or.inr h, hv⟩
      have hdis1 : Disjoint (N_U v) (P_v v) := hUP.mono inter_subset_right (filter_subset ..)
      have hdis2 : Disjoint (N_U v ∪ P_v v) (if s.adjacent then ({p₁, p₂} : Finset α).filter (G.Adj v) else ∅) := by
        by_cases ha : s.adjacent = true
        · obtain ⟨hp1U, hp2U, hp1P, hp2P, _⟩ := hadj_hyp ha
          simp only [ha, ↓reduceIte]
          exact Finset.disjoint_right.mpr fun u hu => by
            have hu12 := (mem_filter.mp hu).1; simp only [mem_insert, mem_singleton] at hu12
            simp only [mem_union, not_or]
            rcases hu12 with rfl | rfl
            · exact ⟨fun h => hp1U (mem_inter.mp h).2, fun h => hp1P (mem_filter.mp h).1⟩
            · exact ⟨fun h => hp2U (mem_inter.mp h).2, fun h => hp2P (mem_filter.mp h).1⟩
        · simp [ha]
      have hadj_cnt : (if s.adjacent then ({p₁, p₂} : Finset α).filter (G.Adj v) else ∅).card =
          if vtag v = 1 then 2 else if vtag v = 0 then 0 else 1 := by
        by_cases ha : s.adjacent = true
        · obtain ⟨hp1U, hp2U, _, _, hp12, hwU, hyU, hzU, hwy, hwz, hyz, hN1, hN2, _, _⟩ := hadj_hyp ha
          simp only [ha, ↓reduceIte]
          have h1_iff : G.Adj v p₁ ↔ v = w ∨ v = y := by
            rw [G.adj_comm, ← G.mem_neighborFinset, hN1]; simp only [mem_insert, mem_singleton]
            exact ⟨fun h => h.elim (fun e => (hp2U (e ▸ hvU)).elim) id, Or.inr⟩
          have h2_iff : G.Adj v p₂ ↔ v = w ∨ v = z := by
            rw [G.adj_comm, ← G.mem_neighborFinset, hN2]; simp only [mem_insert, mem_singleton]
            exact ⟨fun h => h.elim (fun e => (hp1U (e ▸ hvU)).elim) id, Or.inr⟩
          rw [filter_insert, filter_singleton]
          by_cases hvw : v = w
          · have ht : vtag v = 1 := by simp [vtag, ha, hvw]
            rw [ht, ite_eq_left (h1_iff.mpr (Or.inl hvw)), ite_eq_left (h2_iff.mpr (Or.inl hvw))]
            simp [hp12]
          · by_cases hvy : v = y
            · have ht : vtag v = 2 := by simp [vtag, ha, hvy, hwy.symm]
              rw [ht, ite_eq_left (h1_iff.mpr (Or.inr hvy)), ite_eq_right (fun h => (h2_iff.mp h).elim hvw (fun e => hyz (hvy.symm.trans e)))]
              simp
            · by_cases hvz : v = z
              · have ht : vtag v = 3 := by simp [vtag, ha, hvz, hwz.symm, hyz.symm]
                rw [ht, ite_eq_right (fun h => (h1_iff.mp h).elim hvw hvy), ite_eq_left (h2_iff.mpr (Or.inr hvz))]
                simp
              · have ht : vtag v = 0 := by simp [vtag, ha, hvw, hvy, hvz]
                rw [ht, ite_eq_right (fun h => (h1_iff.mp h).elim hvw hvy), ite_eq_right (fun h => (h2_iff.mp h).elim hvw hvz)]
                simp
        · have : vtag v = 0 := by simp [vtag, ha]
          simp [ha, this]
      rw [hpart_cn, card_union_of_disjoint hdis2, card_union_of_disjoint hdis1, ← habc_eq, hadj_cnt]
      dsimp only [j]; omega
    have hd_le : (N_U v).card + j ≤ m - 1 := by
      rw [← hdeg_core]
      have hsub : coreNeighbors G v ⊆ (core G).erase v := fun u hu =>
        mem_erase.mpr ⟨((mem_filter.mp hu).2).ne.symm, (mem_filter.mp hu).1⟩
      have := card_le_card hsub; rw [card_erase_of_mem hvC, hcore_card] at this; exact this
    have hv_no_ext : vroot v = 0 → vleaf v = 0 → G.neighborFinset v = coreNeighbors G v := fun hrt hlf => by
      rcases hmode with hm0 | hm1 | hm2
      · exact hplain hm0 v hvC
      · exact (hstub_data hm1).2.2.2.2.2.2 v hvC fun e => by simp [vleaf, hm1, e] at hlf
      · exact (hpet_data hm2).2.2.2.2.2.2.2.2.2 v hvC fun e => by simp [vroot, hm2, e] at hrt
    have hnot_dlt4 : ¬ (vroot v = 0 ∧ vleaf v = 0 ∧ (N_U v).card + j < 4) := by
      rintro ⟨hrt, hlf, hlt4⟩
      rw [← hdeg_core] at hlt4
      have hcn_eq := hv_no_ext hrt hlf
      have hd_ge3 : 3 ≤ G.degree v := (mem_core G).mp hvC
      have hd_eq : G.degree v = (coreNeighbors G v).card := by rw [← hcn_eq, G.card_neighborFinset_eq_degree]
      have hd3 : G.degree v = 3 := by omega
      exact hv_notP ((mem_pivots G).mpr ⟨hvC, hd3, hcn_eq.symm⟩)
    have hnot_leaf_d : ¬ (vleaf v = 1 ∧ (N_U v).card + j ≠ 2) := by
      rintro ⟨hlf, hne2⟩
      have hm1 : s.mode = 1 ∧ v = stub_v := by dsimp only [vleaf] at hlf; split_ifs at hlf with h; exact h
      rw [← hdeg_core, hm1.2, (hstub_data hm1.1).2.2.2.1] at hne2; exact hne2 rfl
    have hnot_root_d : ¬ (vroot v = 1 ∧ (N_U v).card + j < 1) := by
      rintro ⟨hrt, hlt1⟩
      have hm2 : s.mode = 2 ∧ v = r_pet := by dsimp only [vroot] at hrt; split_ifs at hrt with h; exact h
      obtain ⟨_, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, _⟩ := hpet_data hm2.1
      -- `r_pet` has `t ≥ 2` and only 1 external triangle `{r_pet, y_pet, z_pet}`, so `coreNeighbors G r_pet` is nonempty!
      have hge2 : 2 ≤ G.numTrianglesAtVertex r_pet := by
        have := hlo r_pet (hm2.2 ▸ hvC); dsimp only [lo, pet] at this; simpa [hm2.1] using this
      have hsub_t : trianglesThrough G r_pet ⊆ {({r_pet, y_pet, z_pet} : Finset α)} := by
        intro t ht
        obtain ⟨u₁, u₂, hr1, hr2, h12, rfl⟩ := triangle_shape G ht
        have hcn0 : coreNeighbors G r_pet = ∅ := card_eq_zero.mp (by rw [← hm2.2, hdeg_core]; omega)
        have h1notC : u₁ ∉ core G := fun h => by
          have : u₁ ∈ coreNeighbors G r_pet := mem_filter.mpr ⟨h, hr1⟩
          rw [hcn0] at this; exact notMem_empty _ this
        have h2notC : u₂ ∉ core G := fun h => by
          have : u₂ ∈ coreNeighbors G r_pet := mem_filter.mpr ⟨h, hr2⟩
          rw [hcn0] at this; exact notMem_empty _ this
        have h1m : u₁ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hr1, h1notC⟩
        have h2m : u₂ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hr2, h2notC⟩
        simp only [mem_insert, mem_singleton] at h1m h2m ⊢
        rcases h1m with hu1 | hu1 <;> rcases h2m with hu2 | hu2 <;> subst u₁ <;> subst u₂
        · exact (h12.ne rfl).elim
        · rfl
        · congr 1; exact pair_comm z_pet y_pet
        · exact (h12.ne rfl).elim
      have hle1 : G.numTrianglesAtVertex r_pet ≤ 1 := (card_le_card hsub_t).trans (by simp)
      omega
    have hnot_k_bounds : ¬ ((0 < vb v ∧ (1 > (N_U v).card ∨ 1 > n - 1 - (N_U v).card)) ∨
        (0 < vc v ∧ 2 > (N_U v).card) ∨ (0 < va v ∧ 2 > n - 1 - (N_U v).card)) := by
      have hv_notNU : v ∉ N_U v := fun h => ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1).ne rfl
      have hcompl_card : (U \ insert v (N_U v)).card = n - 1 - (N_U v).card := by
        rw [card_sdiff_of_subset (insert_subset hvU inter_subset_right), card_insert_of_notMem hv_notNU, hU_card]; omega
      rintro (⟨hb, h1 | h2⟩ | ⟨hc, h2⟩ | ⟨ha, h2⟩)
      · obtain ⟨q, hq⟩ := card_pos.mp hb
        have hov1 := (mem_filter.mp hq).2
        have : 1 ≤ (N_U v).card := by rw [← hov1]; exact card_le_card inter_subset_left
        omega
      · obtain ⟨q, hq⟩ := card_pos.mp hb
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1; have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov1 := (mem_filter.mp hq).2
        have hsub : (G.neighborFinset q) \ insert v (N_U v) ⊆ U \ insert v (N_U v) :=
          sdiff_subset_sdiff (hP_deg q hqP).2 Subset.rfl
        have hle := card_le_card hsub
        have hinter : (G.neighborFinset q ∩ insert v (N_U v)).card = 2 := by
          have heq : G.neighborFinset q ∩ insert v (N_U v) = insert v (N_U v ∩ G.neighborFinset q) := by
            ext x; simp only [mem_inter, mem_insert]; constructor
            · rintro ⟨hxq, rfl | hxN⟩; exact Or.inl rfl; exact Or.inr ⟨hxN, hxq⟩
            · rintro (rfl | ⟨hxN, hxq⟩); exact ⟨(G.mem_neighborFinset ..).mpr hvq.symm, Or.inl rfl⟩; exact ⟨hxq, Or.inr hxN⟩
          rw [heq, card_insert_of_notMem (fun h => hv_notNU (mem_inter.mp h).1), hov1]
        have hsdiff := card_sdiff_add_card_inter (G.neighborFinset q) (insert v (N_U v))
        rw [G.card_neighborFinset_eq_degree, (hP_deg q hqP).1, hinter] at hsdiff
        rw [hcompl_card] at hle; omega
      · obtain ⟨q, hq⟩ := card_pos.mp hc
        have hov2 := (mem_filter.mp hq).2
        have : 2 ≤ (N_U v).card := by rw [← hov2]; exact card_le_card inter_subset_left
        omega
      · obtain ⟨q, hq⟩ := card_pos.mp ha
        have hqP := (mem_filter.mp (mem_filter.mp hq).1).1; have hvq := (mem_filter.mp (mem_filter.mp hq).1).2
        have hov0 := (mem_filter.mp hq).2
        have hsub : (G.neighborFinset q) \ insert v (N_U v) ⊆ U \ insert v (N_U v) :=
          sdiff_subset_sdiff (hP_deg q hqP).2 Subset.rfl
        have hle := card_le_card hsub
        have hinter : (G.neighborFinset q ∩ insert v (N_U v)).card = 1 := by
          have heq : G.neighborFinset q ∩ insert v (N_U v) = {v} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]; constructor
            · rintro ⟨hxq, rfl | hxN⟩; rfl
              · have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxN, hxq⟩⟩; omega
            · rintro rfl; exact ⟨(G.mem_neighborFinset ..).mpr hvq.symm, Or.inl rfl⟩
          rw [heq, card_singleton]
        have hsdiff := card_sdiff_add_card_inter (G.neighborFinset q) (insert v (N_U v))
        rw [G.card_neighborFinset_eq_degree, (hP_deg q hqP).1, hinter] at hsdiff
        rw [hcompl_card] at hle; omega
    -- Instantiate `hokOpts` via `natAll_iff`!
    have hm_eq : (s.h - 1 - if s.mode = 2 then 1 else 0) = m := by dsimp only [m, pet]; simp only [beq_iff_eq]
    have hn_eq : (s.h - 1 - if s.mode = 2 then 1 else 0) - s.pivots.length = n := by rw [hm_eq]
    have hopt := (natAll_iff ..).mp hokOpts (va v) hva_le
    have hopt := (natAll_iff ..).mp hopt (vb v) hvb_le
    have hopt := (natAll_iff ..).mp hopt (vc v) hvc_le
    simp only [show ¬ (va v + vb v + vc v > 3) by omega, ↓reduceIte] at hopt
    have hopt := (natAll_iff ..).mp hopt (vtag v) hvtag_le3
    simp only [hvtag_ok, ↓reduceIte] at hopt
    have hopt := (natAll_iff ..).mp hopt (vroot v) (by simpa only [pet, beq_iff_eq] using hvroot_le)
    have hopt := (natAll_iff ..).mp hopt (vleaf v) (by simpa only [stub, beq_iff_eq] using hvleaf_le)
    simp only [hnot_rl, ↓reduceIte] at hopt
    have hopt := (natAll_iff ..).mp hopt (N_U v).card (by rwa [hn_eq])
    rw [hm_eq] at hopt
    rw [ite_eq_right (show ¬ ((N_U v).card + j > m - 1) by omega), ite_eq_right hnot_dlt4,
      ite_eq_right hnot_leaf_d, ite_eq_right hnot_root_d, ite_eq_right hnot_k_bounds] at hopt
    have hrk_ok := (List.all_eq_true.mp hopt) rk hrk_mem
    -- Show `rk` IS eligible (so `rk.bound ≤ val + otherFlowVal`)!
    have hcap_ge : G.numTrianglesAtVertex v ≤
        let inc := vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0)
        let cap0 := chooseF (N_U v).card 2 + inc + vroot v
        let d := (N_U v).card + j
        if vleaf v = 1 then 1
        else if vroot v = 1 then cap0
        else
          let c1 := min cap0 (if j = 0 then 3 * (d - 1) / 2 else singleCapF d)
          if j = 1 ∧ vc v = 1 then min c1 (chooseF (N_U v).card 2 + 2 - (d - 4)) else c1 := by
      dsimp only
      by_cases hlf : vleaf v = 1
      · rw [ite_eq_left hlf]
        have hm1 : s.mode = 1 ∧ v = stub_v := by dsimp only [vleaf] at hlf; split_ifs at hlf with h; exact h
        rw [hm1.2, (hstub_data hm1.1).2.2.2.2.1]
      · rw [ite_eq_right hlf]
        have hext_cap : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G).card ≤ vroot v := by
          by_cases hrt : vroot v = 1
          · rw [hrt]
            have hm2 : s.mode = 2 ∧ v = r_pet := by dsimp only [vroot] at hrt; split_ifs at hrt with h; exact h
            obtain ⟨_, hyC, hzC, hry, hrz, hyz, hNy, hNz, hNr, _⟩ := hpet_data hm2.1
            have hsub : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G) ⊆ {({r_pet, y_pet, z_pet} : Finset α)} := by
              intro t ht
              obtain ⟨htT, hnotC⟩ := mem_filter.mp ht
              obtain ⟨u₁, u₂, hv1, hv2, h12, rfl⟩ := triangle_shape G htT
              rw [hm2.2] at hv1 hv2 ⊢
              have hex_out : u₁ ∉ core G ∨ u₂ ∉ core G := by
                by_contra hall; push Not at hall
                apply hnotC; intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl; exact hm2.2 ▸ hvC; exact hall.1; exact hall.2
              have hboth : (u₁ = y_pet ∧ u₂ = z_pet) ∨ (u₁ = z_pet ∧ u₂ = y_pet) := by
                rcases hex_out with h1 | h2
                · have h1m : u₁ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hv1, h1⟩
                  simp only [mem_insert, mem_singleton] at h1m
                  rcases h1m with rfl | rfl
                  · have h2m : u₂ ∈ ({r_pet, z_pet} : Finset α) := hNy ▸ (G.mem_neighborFinset ..).mpr h12
                    simp only [mem_insert, mem_singleton] at h2m
                    rcases h2m with rfl | rfl; exact (hv2.ne rfl).elim; exact Or.inl ⟨rfl, rfl⟩
                  · have h2m : u₂ ∈ ({r_pet, y_pet} : Finset α) := hNz ▸ (G.mem_neighborFinset ..).mpr h12
                    simp only [mem_insert, mem_singleton] at h2m
                    rcases h2m with rfl | rfl; exact (hv2.ne rfl).elim; exact Or.inr ⟨rfl, rfl⟩
                · have h2m : u₂ ∈ ({y_pet, z_pet} : Finset α) := hNr ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hv2, h2⟩
                  simp only [mem_insert, mem_singleton] at h2m
                  rcases h2m with rfl | rfl
                  · have h1m : u₁ ∈ ({r_pet, z_pet} : Finset α) := hNy ▸ (G.mem_neighborFinset ..).mpr h12.symm
                    simp only [mem_insert, mem_singleton] at h1m
                    rcases h1m with rfl | rfl; exact (hv1.ne rfl).elim; exact Or.inr ⟨rfl, rfl⟩
                  · have h1m : u₁ ∈ ({r_pet, y_pet} : Finset α) := hNz ▸ (G.mem_neighborFinset ..).mpr h12.symm
                    simp only [mem_insert, mem_singleton] at h1m
                    rcases h1m with rfl | rfl; exact (hv1.ne rfl).elim; exact Or.inl ⟨rfl, rfl⟩
              rcases hboth with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;> subst u₁ <;> subst u₂
              · simp
              · simp only [mem_singleton]; congr 1; exact pair_comm z_pet y_pet
            exact (card_le_card hsub).trans (by simp)
          · have hrt0 : vroot v = 0 := by dsimp only [vroot] at hrt ⊢; split_ifs at hrt ⊢ <;> omega
            have hlf0 : vleaf v = 0 := by dsimp only [vleaf] at hlf ⊢; split_ifs at hlf ⊢ <;> omega
            have hcn_eq := hv_no_ext hrt0 hlf0
            have hemp : ((trianglesThrough G v).filter fun t => ¬ t ⊆ core G) = ∅ := by
              rw [filter_eq_empty_iff]; intro t ht hnotC
              apply hnotC; intro x hx
              by_cases hxv : x = v
              · exact hxv ▸ hvC
              · have hvx : G.Adj v x := ((mem_trianglesThrough G).mp ht).1.isClique ((mem_trianglesThrough G).mp ht).2 hx (Ne.symm hxv)
                exact (mem_filter.mp (hcn_eq ▸ (G.mem_neighborFinset ..).mpr hvx)).1
            rw [hemp, card_empty]; exact Nat.zero_le _
        have hcap0_raw := tri_cap_other G hvU hUP (fun q hq => (hP_deg q hq).2)
          (fun q hq hvq => hP_ov q (mem_filter.mpr ⟨hq, hvq⟩)) s.adjacent p₁ p₂ w y z hadj_hyp
          (vroot v) hcore_part hext_cap
        have hcap0 : G.numTrianglesAtVertex v ≤
            chooseF (N_U v).card 2 + (vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0)) + vroot v := by
          change G.numTrianglesAtVertex v ≤
            chooseF (N_U v).card 2 + vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0) + vroot v at hcap0_raw
          omega
        by_cases hrt : vroot v = 1
        · rw [ite_eq_left hrt]; exact hcap0
        · rw [ite_eq_right hrt]
          have hrt0 : vroot v = 0 := by dsimp only [vroot] at hrt ⊢; split_ifs at hrt ⊢ <;> omega
          have hlf0 : vleaf v = 0 := by dsimp only [vleaf] at hlf ⊢; split_ifs at hlf ⊢ <;> omega
          have hcn_eq := hv_no_ext hrt0 hlf0
          have hcoreTri_eq : (coreTri G v).card = G.numTrianglesAtVertex v := by
            change ((trianglesThrough G v).filter fun t => t ⊆ core G).card = (trianglesThrough G v).card
            congr 1; rw [filter_eq_self]
            intro t ht x hx
            by_cases hxv : x = v
            · exact hxv ▸ hvC
            · have hvx : G.Adj v x := ((mem_trianglesThrough G).mp ht).1.isClique ((mem_trianglesThrough G).mp ht).2 hx (Ne.symm hxv)
              exact (mem_filter.mp (hcn_eq ▸ (G.mem_neighborFinset ..).mpr hvx)).1
          have hno_dbl := hno_double hvU hrt0
          have hc1_le : G.numTrianglesAtVertex v ≤
              min (chooseF (N_U v).card 2 + (vb v + 2 * vc v + (if vtag v = 1 then 2 else if vtag v = 3 then 1 else 0)) + vroot v)
                (if j = 0 then 3 * ((N_U v).card + j - 1) / 2 else singleCapF ((N_U v).card + j)) := by
            refine le_min hcap0 ?_
            by_cases hj0 : j = 0
            · rw [ite_eq_left hj0]
              -- `j = 0` means NO neighbor of `v` is a pivot, so `NoEvenOn G (coreNeighbors G v)` holds!
              have hno_piv_nb : ∀ u ∈ coreNeighbors G v, ¬ (G.degree u = 3 ∧ coreNeighbors G u = G.neighborFinset u) := by
                intro u hu ⟨hd3, hcn⟩
                have hup : u ∈ pivots G := (mem_pivots G).mpr ⟨(mem_filter.mp hu).1, hd3, hcn⟩
                have hvu : G.Adj v u := (mem_filter.mp hu).2
                by_cases huP : u ∈ P_ind
                · have : 1 ≤ (P_v v).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨huP, hvu⟩⟩
                  dsimp only [j] at hj0; omega
                · have ha : s.adjacent = true := by
                    by_contra hna; apply huP; simp [P_ind, hna, hup]
                  have hu12 : u = p₁ ∨ u = p₂ := by
                    simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at huP
                    by_contra h; push Not at h; exact huP ⟨hup, h⟩
                  obtain ⟨hp1U, hp2U, _, _, _, _, _, _, _, _, _, hN1, hN2, _, _⟩ := hadj_hyp ha
                  have hv_in : v = w ∨ v = y ∨ v = z := by
                    rcases hu12 with rfl | rfl
                    · have hm : v ∈ ({p₂, w, y} : Finset α) := hN1 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                      simp only [mem_insert, mem_singleton] at hm
                      rcases hm with rfl | rfl | rfl; exact (hp2U hvU).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
                    · have hm : v ∈ ({p₁, w, z} : Finset α) := hN2 ▸ (G.mem_neighborFinset ..).mpr hvu.symm
                      simp only [mem_insert, mem_singleton] at hm
                      rcases hm with rfl | rfl | rfl; exact (hp1U hvU).elim; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
                  have htag_ne0 : vtag v ≠ 0 := by
                    dsimp only [vtag]
                    by_cases h1 : v = w
                    · rw [ite_eq_left ⟨ha, h1⟩]; decide
                    · by_cases h2 : v = y
                      · rw [ite_eq_right (fun h => h1 h.2), ite_eq_left ⟨ha, h2⟩]; decide
                      · have h3 : v = z := (hv_in.resolve_left h1).resolve_left h2
                        rw [ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => h2 h.2), ite_eq_left ⟨ha, h3⟩]; decide
                  dsimp only [j] at hj0
                  by_cases h1 : vtag v = 1
                  · rw [ite_eq_left h1] at hj0; omega
                  · rw [ite_eq_right h1, ite_eq_right htag_ne0] at hj0; omega
              have hnoEven : NoEvenOn G (coreNeighbors G v) := by
                intro x p hc hN he
                exact hno_dbl (even_cycle_neighborhood G hvC p hc he hN fun u hu hd3 hcn => (hno_piv_nb u hu ⟨hd3, hcn⟩).elim)
              have hcap_ev := noEven_triangle_cap G v hnoEven
              rw [hcoreTri_eq, hdeg_core] at hcap_ev; omega
            · rw [ite_eq_right hj0]
              unfold singleCapF
              by_cases hd4 : (N_U v).card + j = 4
              · rw [ite_eq_left hd4]
                by_contra! hgt4
                exact hno_dbl (degree_four_doubling G hvC (by rw [hdeg_core, hd4])
                  (by change 5 ≤ (coreTri G v).card; rw [hcoreTri_eq]; omega))
              · rw [ite_eq_right hd4, chooseF_eq]
                -- Trivial bound: `numTrianglesAtVertex v ≤ d.choose 2`!
                rw [← hdeg_core, ← card_powersetCard]
                have hinj' : Set.InjOn (fun t : Finset α => t.erase v) ↑(trianglesThrough G v) := fun t₁ h₁ t₂ h₂ heq => by
                  change t₁.erase v = t₂.erase v at heq
                  rw [← insert_erase ((mem_trianglesThrough G).mp h₁).2,
                    ← insert_erase ((mem_trianglesThrough G).mp h₂).2, heq]
                change (trianglesThrough G v).card ≤ _
                rw [← card_image_of_injOn hinj']
                apply card_le_card; intro e he
                obtain ⟨t, ht, rfl⟩ := mem_image.mp he
                obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp ht
                refine mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [card_erase_of_mem hvt, hcl.card_eq]⟩
                obtain ⟨hxv, hxt⟩ := mem_erase.mp hx
                exact hcn_eq ▸ (G.mem_neighborFinset ..).mpr (hcl.isClique hvt hxt (Ne.symm hxv))
          by_cases hj1c1 : j = 1 ∧ vc v = 1
          · rw [ite_eq_left hj1c1]
            refine le_min hc1_le ?_
            -- Extract the UNIQUE pivot neighbor `q ∈ P2` of `v` and apply `overlap_two_cap`!
            obtain ⟨q, hq2⟩ := card_eq_one.mp hj1c1.2
            have hq_mem : q ∈ (P_v v).filter fun q => (N_U v ∩ G.neighborFinset q).card = 2 :=
              hq2 ▸ mem_singleton_self q
            have hqPv := (mem_filter.mp hq_mem).1
            have hqP := (mem_filter.mp hqPv).1; have hvq := (mem_filter.mp hqPv).2
            have hq_ov2 := (mem_filter.mp hq_mem).2
            obtain ⟨a₁, a₂, ha12, ha_eq⟩ := card_eq_two.mp hq_ov2
            have ha1m : a₁ ∈ N_U v ∩ G.neighborFinset q := ha_eq ▸ by simp
            have ha2m : a₂ ∈ N_U v ∩ G.neighborFinset q := ha_eq ▸ by simp
            have huniq : ∀ x ∈ coreNeighbors G v, G.degree x = 3 → coreNeighbors G x = G.neighborFinset x → x = q := by
              intro x hx hd3 hcn
              have hxp : x ∈ pivots G := (mem_pivots G).mpr ⟨(mem_filter.mp hx).1, hd3, hcn⟩
              have hvx : G.Adj v x := (mem_filter.mp hx).2
              have htag0 : vtag v = 0 := by dsimp only [j] at hj1c1; split_ifs at hj1c1 <;> omega
              have hxP : x ∈ P_ind := by
                by_contra hnxP
                have ha : s.adjacent = true := by by_contra hna; apply hnxP; simp [P_ind, hna, hxp]
                have hx12 : x = p₁ ∨ x = p₂ := by
                  simp only [P_ind, ha, ↓reduceIte, mem_sdiff, mem_insert, mem_singleton, not_or] at hnxP
                  by_contra h; push Not at h; exact hnxP ⟨hxp, h⟩
                obtain ⟨hp1U, hp2U, _, _, _, _, _, _, _, _, _, hN1, hN2, _, _⟩ := hadj_hyp ha
                rcases hx12 with rfl | rfl
                · have hm : v ∈ ({p₂, w, y} : Finset α) := hN1 ▸ (G.mem_neighborFinset ..).mpr hvx.symm
                  simp only [mem_insert, mem_singleton] at hm
                  rcases hm with h | h | h
                  · exact hp2U (h ▸ hvU)
                  · simp [vtag, ha, h] at htag0
                  · simp only [vtag, ha, h, true_and] at htag0
                    by_cases h1 : y = w
                    · rw [ite_eq_left h1] at htag0; omega
                    · rw [ite_eq_right h1] at htag0; simp at htag0
                · have hm : v ∈ ({p₁, w, z} : Finset α) := hN2 ▸ (G.mem_neighborFinset ..).mpr hvx.symm
                  simp only [mem_insert, mem_singleton] at hm
                  rcases hm with h | h | h
                  · exact hp1U (h ▸ hvU)
                  · simp [vtag, ha, h] at htag0
                  · simp only [vtag, ha, h, true_and] at htag0
                    by_cases h1 : z = w
                    · rw [ite_eq_left h1] at htag0; omega
                    · by_cases h2 : z = y
                      · rw [ite_eq_right h1, ite_eq_left h2] at htag0; omega
                      · rw [ite_eq_right h1, ite_eq_right h2] at htag0; simp at htag0
              have hPv1 : (P_v v).card = 1 := by
                have := hj1c1.1; dsimp only [j] at this; rw [htag0] at this; omega
              obtain ⟨q', hq'⟩ := card_eq_one.mp hPv1
              have h1 : x = q' := mem_singleton.mp (hq' ▸ mem_filter.mpr ⟨hxP, hvx⟩)
              have h2 : q = q' := mem_singleton.mp (hq' ▸ hqPv)
              exact h1.trans h2.symm
            have hov_cap := overlap_two_cap G hvC
              (mem_filter.mpr ⟨hpiv_sub (hPind_sub hqP), hvq⟩)
              (mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (mem_inter.mp ha1m).1).2).1,
                (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp ha1m).1).1⟩)
              (mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (mem_inter.mp ha2m).1).2).1,
                (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp ha2m).1).1⟩)
              ha12 ((G.mem_neighborFinset ..).mp (mem_inter.mp ha1m).2)
              ((G.mem_neighborFinset ..).mp (mem_inter.mp ha2m).2)
              (hP_deg q hqP).1 huniq hno_dbl
            rw [hcoreTri_eq, hdeg_core, hj1c1.1, show (N_U v).card + 1 - 1 = (N_U v).card by omega,
              ← chooseF_eq] at hov_cap
            omega
          · rw [ite_eq_right hj1c1]; exact hc1_le
    -- Eligibility of `rk`: `rk.number ≤ cap` AND if `stub` and `rk.number = 1` then `vleaf v = 1`!
    have hpin_ok : ((if s.mode = 1 then 1 else 0) == 0 || rk.number != (if s.mode = 1 then 1 else 0) || (vleaf v == 1)) = true := by
      by_cases hm1 : s.mode = 1
      · have hlo1 : lo = 1 := by simp [lo, pet, hm1]
        by_cases hr1 : rk.number = 1
        · obtain ⟨hsvU, _, _, _, hst1, _, _⟩ := hstub_data hm1
          have h1in : 1 ∈ U.image G.numTrianglesAtVertex := mem_image.mpr ⟨stub_v, hsvU, hst1⟩
          have hvt_lo : G.numTrianglesAtVertex v = lo := hrk_pin (hr1.trans hlo1.symm) (hlo1.symm ▸ h1in)
          have hvt1 : G.numTrianglesAtVertex v = 1 := hvt_lo.trans hlo1
          have hveq : v = stub_v := hinj hvC (mem_sdiff.mp hsvU).1 (hvt1.trans hst1.symm)
          simp [hm1, vleaf, hveq]
        · simp [hm1, hr1]
      · simp [hm1]
    have hval_le_v :
        (if vroot v = 1 then chooseF n.pred s.r
         else if vleaf v = 1 then (if 0 < j then chooseF n.pred s.r else covF n s.r 2 1)
         else outsideScoreF n s.r (N_U v).card (va v) (vb v) (vc v) (vtag v)) ≤
        (A.filter fun D => v ∈ kept G (prop D)).card := by
      by_cases hrt : vroot v = 1
      · rw [ite_eq_left hrt]
        have hm2 : s.mode = 2 ∧ v = r_pet := by dsimp only [vroot] at hrt; split_ifs at hrt with h; exact h
        obtain ⟨hrU, hyC, hzC, hry, hrz, hyz, _, _, _, _⟩ := hpet_data hm2.1
        have hAv_sub : (A.filter fun D => v ∉ D) ⊆ A.filter fun D => v ∈ kept G (prop D) := by
          intro D hD
          obtain ⟨hDA, hvD⟩ := mem_filter.mp hD
          have hrD : r_pet ∉ D := hm2.2 ▸ hvD
          have hv_in : v ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvU, hvD⟩))))))
          have hnot_out (u : α) (huC : u ∉ core G) (hu_ne : u ≠ y_pet ∨ r_pet ∉ D) : u ∉ prop D := by
            intro h; simp only [prop, mem_union, mem_sdiff, mem_filter] at h
            rcases h with (((h | h) | h) | h)
            · exact huC (mem_sdiff.mp h.1).1
            · exact huC (hpiv_sub (hPind_sub h.1))
            · have ha : s.adjacent = true := by dsimp only [adjSet] at h; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h
              obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
              have hsub12 : adjSet D ⊆ {p₁, p₂} := by
                dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> simp
              rcases mem_insert.mp (hsub12 h) with rfl | h2; exact huC (hpiv_sub hp₁); exact huC (hpiv_sub (mem_singleton.mp h2 ▸ hp₂))
            · simp only [petSet, hm2.1, hrD, and_false, ↓reduceIte, notMem_empty] at h
          refine mem_filter.mpr ⟨hDA, mem_filter.mpr ⟨hv_in, ?_⟩⟩
          have hsub2 : ({y_pet, z_pet} : Finset α) ⊆ G.neighborFinset v \ prop D :=
            insert_subset (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm2.2.symm ▸ hry), hnot_out y_pet hyC (Or.inr hrD)⟩)
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm2.2.symm ▸ hrz), hnot_out z_pet hzC (Or.inr hrD)⟩))
          exact (by rw [card_pair hyz.ne] : 2 ≤ ({y_pet, z_pet} : Finset α).card).trans (card_le_card hsub2)
        have hAv_c : (A.filter fun D => v ∉ D).card = chooseF (n - 1) s.r := by
          have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
            (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) s.r
          simp only [empty_subset, and_true, disjoint_singleton_left, card_singleton, card_empty,
            Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card] at h1
          rw [h1, chooseF_eq]
        exact hAv_c.symm ▸ card_le_card hAv_sub
      · rw [ite_eq_right hrt]
        by_cases hlf : vleaf v = 1
        · rw [ite_eq_left hlf]
          have hm1 : s.mode = 1 ∧ v = stub_v := by dsimp only [vleaf] at hlf; split_ifs at hlf with h; exact h
          obtain ⟨hsvU, hswC, hsvw, hcn2, hst1, hNs, _⟩ := hstub_data hm1.1
          have hsw_notP : ∀ D ∈ A, stub_w ∉ prop D := fun D _ h => by
            simp only [prop, mem_union, mem_sdiff, mem_filter] at h
            rcases h with (((h | h) | h) | h)
            · exact hswC (mem_sdiff.mp h.1).1
            · exact hswC (hpiv_sub (hPind_sub h.1))
            · have ha : s.adjacent = true := by dsimp only [adjSet] at h; by_contra hna; simp [Bool.eq_false_iff.mpr hna] at h
              obtain ⟨hp₁, hp₂, _⟩ := hadj_data ha
              have hsub12 : adjSet D ⊆ {p₁, p₂} := by
                dsimp only [adjSet]; simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> simp
              rcases mem_insert.mp (hsub12 h) with rfl | h2; exact hswC (hpiv_sub hp₁); exact hswC (hpiv_sub (mem_singleton.mp h2 ▸ hp₂))
            · simp [petSet, hm1.1] at h
          -- In `stub` (`mode = 1`), `t(stub_v) = 1` so no pivot has `t = 1`, hence `s.adjacent = false`!
          have hadj_f : s.adjacent = false := by
            by_contra ha; simp only [Bool.not_eq_false] at ha
            obtain ⟨hp₁, _, _, ht1, _⟩ := hadj_data ha
            exact (mem_sdiff.mp hsvU).2 (hinj (hpiv_sub hp₁) (mem_sdiff.mp hsvU).1 (ht1.trans hst1.symm) ▸ hp₁)
          by_cases hjpos : 0 < j
          · rw [ite_eq_left hjpos]
            -- `stub_v` has a pivot neighbor `q ∈ P_ind` AND a core neighbor `u`, and `{stub_v, q, u}` is its unique triangle!
            have hAv_sub : (A.filter fun D => v ∉ D) ⊆ A.filter fun D => v ∈ kept G (prop D) := by
              intro D hD
              obtain ⟨hDA, hvD⟩ := mem_filter.mp hD
              have hPv_pos : 0 < (P_v v).card := by
                have hvtag0 : vtag v = 0 := by simp [vtag, hadj_f]
                dsimp only [j] at hjpos
                simp only [hvtag0, zero_ne_one, ↓reduceIte, Nat.add_zero] at hjpos
                rw [← habc_eq]; omega
              obtain ⟨q, hqPv⟩ := card_pos.mp hPv_pos
              have hqP := (mem_filter.mp hqPv).1; have hvq := (mem_filter.mp hqPv).2
              have hq_in_cn : q ∈ coreNeighbors G v := mem_filter.mpr ⟨hpiv_sub (hPind_sub hqP), hvq⟩
              have hc1 : ((coreNeighbors G v).erase q).card = 1 := by
                rw [card_erase_of_mem hq_in_cn, hm1.2, hcn2]
              obtain ⟨u, hu_eq⟩ := card_eq_one.mp hc1
              have hu_er : u ∈ (coreNeighbors G v).erase q := hu_eq ▸ mem_singleton_self u
              have huq : u ≠ q := ne_of_mem_erase hu_er
              have hu_cn := mem_of_mem_erase hu_er
              have hvu : G.Adj v u := (mem_filter.mp hu_cn).2
              -- Since `t(v) = 1` and `stub_w` has degree `< 3` (hence 0 triangles!), `{v, q, u}` MUST be a triangle!
              have hqu : G.Adj q u := by
                have ht_pos_v : 0 < (trianglesThrough G v).card := by
                  change (trianglesThrough G stub_v).card = 1 at hst1
                  rw [hm1.2, hst1]; exact Nat.zero_lt_one
                obtain ⟨t, ht⟩ := card_pos.mp ht_pos_v
                obtain ⟨x₁, x₂, hv1, hv2, h12, rfl⟩ := triangle_shape G ht
                have hno_w (x : α) (hx : G.Adj v x) (hx_tri : x ∈ ({v, x₁, x₂} : Finset α)) : x ∈ coreNeighbors G v := by
                  by_contra hnotC
                  have hxw : x = stub_w := mem_singleton.mp (hNs ▸ mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm1.2 ▸ hx),
                    fun hc => hnotC (mem_filter.mpr ⟨hc, hx⟩)⟩)
                  have hdeg_lt : G.degree stub_w < 3 := by
                    by_contra hge; exact hswC ((mem_core G).mpr (by omega))
                  have ht0 := hlow_zero (by omega) stub_w hdeg_lt
                  have hpos : 0 < (trianglesThrough G stub_w).card :=
                    card_pos.mpr ⟨{v, x₁, x₂}, (mem_trianglesThrough G).mpr ⟨((mem_trianglesThrough G).mp ht).1, hxw ▸ hx_tri⟩⟩
                  change (trianglesThrough G stub_w).card = 0 at ht0; omega
                have hcn_eq' : coreNeighbors G v = {q, u} := by rw [← insert_erase hq_in_cn, hu_eq]
                have hx1 : x₁ ∈ ({q, u} : Finset α) := hcn_eq' ▸ hno_w x₁ hv1 (by simp)
                have hx2 : x₂ ∈ ({q, u} : Finset α) := hcn_eq' ▸ hno_w x₂ hv2 (by simp)
                simp only [mem_insert, mem_singleton] at hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
                · exact (h12.ne rfl).elim
                · exact h12
                · exact h12.symm
                · exact (h12.ne rfl).elim
              have huU : u ∈ U := (hP_deg q hqP).2 ((G.mem_neighborFinset ..).mpr hqu)
              have hv_in : v ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvU, hvD⟩))))))
              have hw_out : stub_w ∈ G.neighborFinset v \ prop D :=
                mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm1.2.symm ▸ hsvw), hsw_notP D hDA⟩
              refine mem_filter.mpr ⟨hDA, mem_filter.mpr ⟨hv_in, ?_⟩⟩
              by_cases huD : u ∈ D
              · have hu_out : u ∈ G.neighborFinset v \ prop D :=
                  mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvu, fun h =>
                    (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨h, huU⟩)).2 huD⟩
                have hwu : stub_w ≠ u := fun e => hswC (e ▸ (mem_sdiff.mp huU).1)
                exact (by rw [card_pair hwu] : 2 ≤ ({stub_w, u} : Finset α).card).trans
                  (card_le_card (insert_subset hw_out (singleton_subset_iff.mpr hu_out)))
              · -- `v ∉ D` and `u ∉ D`, both in `N(q)` of size 3, so `(N(q) ∩ D).card ≤ 1` -> `q ∉ prop D`!
                have hq_le1 : (G.neighborFinset q ∩ D).card ≤ 1 := by
                  have hsub : G.neighborFinset q ∩ D ⊆ ((G.neighborFinset q).erase v).erase u := fun x hx => by
                    obtain ⟨hxq, hxD⟩ := mem_inter.mp hx
                    exact mem_erase.mpr ⟨fun e => huD (e ▸ hxD), mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hxq⟩⟩
                  have hle := card_le_card hsub
                  rw [card_erase_of_mem (mem_erase.mpr ⟨hvu.ne.symm, (G.mem_neighborFinset ..).mpr hqu⟩),
                    card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq.symm),
                    G.card_neighborFinset_eq_degree, (hP_deg q hqP).1] at hle
                  exact hle
                have hq_out : q ∈ G.neighborFinset v \ prop D :=
                  mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvq, fun h => by
                    have hm : q ∈ prop D ∩ P_ind := mem_inter.mpr ⟨h, hqP⟩
                    rw [hprop_P D hDA] at hm; have := (mem_filter.mp hm).2; omega⟩
                have hwq : stub_w ≠ q := fun e => hswC (e ▸ hpiv_sub (hPind_sub hqP))
                exact (by rw [card_pair hwq] : 2 ≤ ({stub_w, q} : Finset α).card).trans
                  (card_le_card (insert_subset hw_out (singleton_subset_iff.mpr hq_out)))
            have hAv_c : (A.filter fun D => v ∉ D).card = chooseF (n - 1) s.r := by
              have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
                (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) s.r
              simp only [empty_subset, and_true, disjoint_singleton_left, card_singleton, card_empty,
                Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card] at h1
              rw [h1, chooseF_eq]
            exact hAv_c.symm ▸ card_le_card hAv_sub
          · rw [ite_eq_right hjpos]
            -- `j = 0`, so `(N_U v).card = 2`. Whenever `v ∉ D` and `(N_U v ∩ D).card ≥ 1`, `v` has `stub_w` + 1 neighbor in `D` -> kept!
            have hNU2 : (N_U v).card = 2 := by have h := hdeg_core; rw [hm1.2, hcn2] at h; omega
            have hsub : ((A.filter fun D => v ∉ D) \ (A.filter fun D => Disjoint (insert v (N_U v)) D)) ⊆
                A.filter fun D => v ∈ kept G (prop D) := by
              intro D hD
              obtain ⟨hDv, hnot_dis⟩ := mem_sdiff.mp hD
              obtain ⟨hDA, hvD⟩ := mem_filter.mp hDv
              have hne : (N_U v ∩ D).Nonempty := by
                by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
                exact hnot_dis (mem_filter.mpr ⟨hDA, disjoint_insert_left.mpr ⟨hvD, disjoint_iff_inter_eq_empty.mpr hemp⟩⟩)
              obtain ⟨u, hu⟩ := hne
              have huNU := (mem_inter.mp hu).1; have huD := (mem_inter.mp hu).2
              have hv_in : v ∈ prop D := mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hvU, hvD⟩))))))
              have hw_out : stub_w ∈ G.neighborFinset v \ prop D :=
                mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr (hm1.2.symm ▸ hsvw), hsw_notP D hDA⟩
              have hu_out : u ∈ G.neighborFinset v \ prop D :=
                mem_sdiff.mpr ⟨(mem_inter.mp huNU).1, fun h =>
                  (mem_sdiff.mp (hprop_U D hDA ▸ mem_inter.mpr ⟨h, (mem_inter.mp huNU).2⟩)).2 huD⟩
              have hwu : stub_w ≠ u := fun e => hswC (e ▸ (mem_sdiff.mp (mem_inter.mp huNU).2).1)
              exact mem_filter.mpr ⟨hDA, mem_filter.mpr ⟨hv_in,
                (by rw [card_pair hwu] : 2 ≤ ({stub_w, u} : Finset α).card).trans
                  (card_le_card (insert_subset hw_out (singleton_subset_iff.mpr hu_out)))⟩⟩
            have h1 := card_powersetCard_inter_subset (U := U) (S := {v}) (T := ∅)
              (singleton_subset_iff.mpr hvU) (empty_subset _) (disjoint_empty_right _) s.r
            simp only [empty_subset, and_true, disjoint_singleton_left, card_singleton, card_empty,
              Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card] at h1
            have h2 := card_powersetCard_inter_subset (U := U) (S := insert v (N_U v)) (T := ∅)
              (insert_subset hvU inter_subset_right) (empty_subset _) (disjoint_empty_right _) s.r
            have hv_notNU : v ∉ N_U v := fun h => ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1).ne rfl
            simp only [empty_subset, and_true, card_insert_of_notMem hv_notNU, card_empty,
              Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hU_card, hNU2] at h2
            have hsub_c : ((A.filter fun D => v ∉ D) \ (A.filter fun D => Disjoint (insert v (N_U v)) D)).card ≥
                chooseF (n - 1) s.r - chooseF (n - 3) s.r := by
              have hle := card_le_card_sdiff_add_card (s := A.filter fun D => v ∉ D)
                (t := A.filter fun D => Disjoint (insert v (N_U v)) D)
              rw [h1, h2, show n - (2 + 1) = n - 3 by omega, ← chooseF_eq, ← chooseF_eq] at hle; omega
            have hcov : covF n s.r 2 1 = chooseF (n - 1) s.r - chooseF (n - 3) s.r := by
              unfold covF; simp [show n - 1 - 2 = n - 3 by omega]
            rw [hcov]; exact hsub_c.trans (card_le_card hsub)
        · rw [ite_eq_right hlf]
          have hos := outsideScore_le_kept G hvU hUP hP_deg s.adjacent p₁ p₂ w y z hadj_hyp prop hprop_U hprop_P hprop_adj
          simpa only [hU_card] using hos
    -- Extract `rk.bound ≤ val + otherFlowVal` from `hrk_ok`!
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq] at hrk_ok
    have hle_val : rk.bound ≤ Int.ofNat (if vroot v = 1 then chooseF (n - 1) s.r
        else if vleaf v = 1 then (if 0 < j then chooseF (n - 1) s.r else covF n s.r 2 1)
        else outsideScoreF n s.r (N_U v).card (va v) (vb v) (vc v) (vtag v)) +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v) := by
      rcases hrk_ok with (hbad | hbad) | hgood
      · exact (hbad (hrk_le.trans hcap_ge)).elim
      · rw [hpin_ok] at hbad; exact absurd hbad (by decide)
      · exact hgood
    have hval_int : Int.ofNat (if vroot v = 1 then chooseF (n - 1) s.r
        else if vleaf v = 1 then (if 0 < j then chooseF (n - 1) s.r else covF n s.r 2 1)
        else outsideScoreF n s.r (N_U v).card (va v) (vb v) (vc v) (vtag v)) ≤
        Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card :=
      Int.ofNat_le.mpr hval_le_v
    omega
  -- Sum `hbound_each` over `cert.ranks` / `vs`!
  have hsum_ranks :
      (cert.ranks.map Rank.bound).sum ≤
      Int.ofNat (∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card) +
      ∑ v ∈ U, otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v) := by
    have hsum_list : ∀ {l₁ : List Rank} {l₂ : List α} (f : α → ℤ),
        List.Forall₂ (fun rk v => rk.bound ≤ f v) l₁ l₂ →
        (l₁.map Rank.bound).sum ≤ (l₂.map f).sum := by
      intro l₁ l₂ f h; induction h with
      | nil => simp
      | cons hab _ ih => simp only [List.map_cons, List.sum_cons]; omega
    have hle := hsum_list (fun v => Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
      otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v)) hbound_each
    have hvs_sum : (vs.map fun v => Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v)).sum =
        ∑ v ∈ U, (Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card +
        otherFlowVal cert.prices (va v) (vb v) (vc v) (vtag v) (vroot v)) := by
      have hU_eq : U = vs.toFinset := hvs_set.symm
      rw [hU_eq, List.sum_toFinset _ hvs_nd]
    rw [hvs_sum, sum_add_distrib] at hle
    have hcast : ∑ v ∈ U, Int.ofNat (A.filter fun D => v ∈ kept G (prop D)).card =
        Int.ofNat (∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card) := by
      simp only [Int.ofNat_eq_natCast, Nat.cast_sum]
    rw [← hcast]; exact hle
  -- Finally, combine `hsum_ranks`, `hslot_sums`, `hbonus_kept`, and `hno_le` to contradict `hpos_score`!
  have hupper_kept : ∑ D ∈ A, (kept G (prop D)).card ≤ chooseF n s.r * (s.h / 2) := by
    have hA_card : A.card = chooseF n s.r := by rw [card_powersetCard, hU_card, chooseF_eq]
    rw [← hA_card, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun D _ => hno_le _ (kept_feasible G (prop D))
  have hbonus_eq : s.bonus =
      Int.ofNat ((if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) +
        P_ind.card * pickF n s.r +
        (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r +
          (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0)) -
      Int.ofNat (chooseF n s.r * (s.h / 2)) := by
    unfold OtherSpec.bonus; rw [hPind_card]
  rw [hbonus_eq, ← hslot_sums] at hpos_score
  have hbk_int : Int.ofNat ((if pet then (if s.r = 0 then 0 else chooseF (n - 1) (s.r - 1)) else 0) +
      P_ind.card * pickF n s.r +
      (if s.adjacent then chooseF n s.r - chooseF (n - 3) s.r +
        (if s.r < 3 then 0 else chooseF (n - 3) (s.r - 3)) else 0)) +
      Int.ofNat (∑ v ∈ U, (A.filter fun D => v ∈ kept G (prop D)).card) ≤
      Int.ofNat (chooseF n s.r * (s.h / 2)) := by
    simp only [Int.ofNat_eq_natCast]
    exact_mod_cast hbonus_kept.trans hupper_kept
  omega

/-- Specialization of `other_dual_core` to `CaseIICore` (`mode = 0` plain or `mode = 1` stub). -/
theorem other_dual_caseII {h r : ℕ} {pivs : List ℕ} {adj : Bool} {cert : OtherCert}
    (hII : CaseIICore G) (hcard : (counts G).card = h) (hodd : Odd h)
    (hpiv_list : pivs.Nodup ∧ pivs.toFinset = (pivots G).image G.numTrianglesAtVertex)
    (hadj_iff : adj = true ↔ ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂)
    (hmode_shape :
      (∀ v ∈ core G, G.neighborFinset v = coreNeighbors G v) ∧
        checkOtherDual ⟨h, 0, pivs, adj, r⟩ cert = true ∨
      (∃ s ∈ core G, ∃ w ∉ core G, G.Adj s w ∧ (coreNeighbors G s).card = 2 ∧
        G.numTrianglesAtVertex s = 1 ∧ G.neighborFinset s \ core G = {w} ∧
        ∀ v ∈ core G, v ≠ s → G.neighborFinset v = coreNeighbors G v) ∧
        checkOtherDual ⟨h, 1, pivs, adj, r⟩ cert = true) :
    ∃ S : Finset α, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  rcases hmode_shape with ⟨hpl, hc⟩ | ⟨hst, hc⟩
  · exact other_dual_core G (high := false) (s := ⟨h, 0, pivs, adj, r⟩) hc hodd (Or.inl rfl)
      (by have := hII.card_eq; simp; omega) hII.inj_counts (by simpa using hII.pos_counts)
      hpiv_list hadj_iff (fun _ => hII.low_zero) (fun _ => hpl)
      (fun h => by simp at h) (fun h => by simp at h)
  · exact other_dual_core G (high := false) (s := ⟨h, 1, pivs, adj, r⟩) hc hodd (Or.inr (Or.inl rfl))
      (by have := hII.card_eq; simp; omega) hII.inj_counts (by simpa using hII.pos_counts)
      hpiv_list hadj_iff (fun _ => hII.low_zero) (fun h => by simp at h)
      (fun _ => hst) (fun h => by simp at h)

/-- Specialization of `other_dual_core` to `PetalCore` (`mode = 2`, independent pivots). -/
theorem other_dual_petal {h r : ℕ} {pivs : List ℕ} {cert : OtherCert}
    (hP : PetalCore G) (hcard : (counts G).card = h) (hodd : Odd h)
    (hpiv_list : pivs.Nodup ∧ pivs.toFinset = (pivots G).image G.numTrianglesAtVertex)
    (hc : checkOtherDual ⟨h, 2, pivs, false, r⟩ cert = true) :
    ∃ S : Finset α, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  have hadj_iff : false = true ↔ ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂ := by
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨p₁, hp₁, p₂, hp₂, hadj⟩
      exact ((pivots_independent_of_ge_two G hP.inj_counts hP.ge_two).2 p₁ hp₁ p₂ hp₂ hadj).elim
  obtain ⟨r_pet, hr, y, z, hy, hz, hry, hrz, hyz, hNy, hNz, hNr, hrest, _⟩ := hP.petal
  exact other_dual_core G (high := false) (s := ⟨h, 2, pivs, false, r⟩) hc hodd (Or.inr (Or.inr rfl))
    (by have := hP.card_eq; simp; omega) hP.inj_counts (by simpa using hP.ge_two)
    hpiv_list hadj_iff (fun h => absurd rfl h) (fun h => by simp at h)
    (fun h => by simp at h)
    (fun _ => ⟨r_pet, hr, y, z, hy, hz, hry, hrz, hyz, hNy, hNz, hNr, hrest⟩)

/-- Classification of `(pivots G).image G.numTrianglesAtVertex` and pivot adjacency for `CaseIICore`. -/
theorem caseII_pivot_cases (hII : CaseIICore G) :
    let I := (pivots G).image G.numTrianglesAtVertex
    let adj := ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂
    (I = {1} ∧ ¬ adj) ∨ (I = {2} ∧ ¬ adj) ∨ (I = {3} ∧ ¬ adj) ∨
    (I = {1, 2} ∧ ¬ adj) ∨ (I = {1, 2} ∧ adj) ∨ (I = {1, 3} ∧ ¬ adj) ∨
    (I = {2, 3} ∧ ¬ adj) ∨ (I = {1, 2, 3} ∧ ¬ adj) ∨ (I = {1, 2, 3} ∧ adj) := by
  classical
  dsimp only
  have hsub : (pivots G).image G.numTrianglesAtVertex ⊆ {1, 2, 3} := by
    intro t ht; obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have h1 := hII.pos_counts p ((mem_pivots G).mp hp).1
    have h3 := pivot_triangles_le_three G hp
    simp only [mem_insert, mem_singleton]; omega
  have hne : ((pivots G).image G.numTrianglesAtVertex).Nonempty := hII.has_pivot.image _
  have hadj_imp : (∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂) →
      1 ∈ (pivots G).image G.numTrianglesAtVertex ∧ 2 ∈ (pivots G).image G.numTrianglesAtVertex := by
    rintro ⟨p₁, hp₁, p₂, hp₂, hadj⟩
    have hnt3_1 : G.numTrianglesAtVertex p₁ ≠ 3 := fun e =>
      pivot_count_three_not_adj_pivot G hII.inj_counts hp₁ hp₂ e hadj
    have hnt3_2 : G.numTrianglesAtVertex p₂ ≠ 3 := fun e =>
      pivot_count_three_not_adj_pivot G hII.inj_counts hp₂ hp₁ e hadj.symm
    have h1 := hII.pos_counts p₁ ((mem_pivots G).mp hp₁).1
    have h2 := hII.pos_counts p₂ ((mem_pivots G).mp hp₂).1
    have h3 := pivot_triangles_le_three G hp₁; have h4 := pivot_triangles_le_three G hp₂
    have hne12 : G.numTrianglesAtVertex p₁ ≠ G.numTrianglesAtVertex p₂ := fun e =>
      hadj.ne (hII.inj_counts ((mem_pivots G).mp hp₁).1 ((mem_pivots G).mp hp₂).1 e)
    by_cases hp1 : G.numTrianglesAtVertex p₁ = 1
    · exact ⟨mem_image.mpr ⟨p₁, hp₁, hp1⟩, mem_image.mpr ⟨p₂, hp₂, by omega⟩⟩
    · exact ⟨mem_image.mpr ⟨p₂, hp₂, by omega⟩, mem_image.mpr ⟨p₁, hp₁, by omega⟩⟩
  by_cases h1 : 1 ∈ (pivots G).image G.numTrianglesAtVertex <;>
  by_cases h2 : 2 ∈ (pivots G).image G.numTrianglesAtVertex <;>
  by_cases h3 : 3 ∈ (pivots G).image G.numTrianglesAtVertex
  · by_cases ha : ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by ext t; simp only [mem_insert, mem_singleton]; exact ⟨fun ht => by simpa using hsub ht, by rintro (rfl | rfl | rfl) <;> assumption⟩, ha⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; exact ⟨fun ht => by simpa using hsub ht, by rintro (rfl | rfl | rfl) <;> assumption⟩, ha⟩)))))))
  · by_cases ha : ∃ p₁ ∈ pivots G, ∃ p₂ ∈ pivots G, G.Adj p₁ p₂
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h3 ht).elim; rintro (rfl | rfl) <;> assumption, ha⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h3 ht).elim; rintro (rfl | rfl) <;> assumption, ha⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact (h2 ht).elim; exact Or.inr rfl; rintro (rfl | rfl) <;> assumption, fun ha => h2 (hadj_imp ha).2⟩)))))
  · exact Or.inl ⟨by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; rfl; exact (h2 ht).elim; exact (h3 ht).elim; rintro rfl; exact h1, fun ha => h2 (hadj_imp ha).2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_insert, mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact (h1 ht).elim; exact Or.inl rfl; exact Or.inr rfl; rintro (rfl | rfl) <;> assumption, fun ha => h1 (hadj_imp ha).1⟩))))))
  · exact Or.inr (Or.inl ⟨by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact (h1 ht).elim; rfl; exact (h3 ht).elim; rintro rfl; exact h2, fun ha => h1 (hadj_imp ha).1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl; exact (h1 ht).elim; exact (h2 ht).elim; rfl; rintro rfl; exact h3, fun ha => h1 (hadj_imp ha).1⟩))
  · obtain ⟨t, ht⟩ := hne; have := hsub ht; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> contradiction

/-- Classification of `(pivots G).image G.numTrianglesAtVertex` for `PetalCore` (with nonempty pivots). -/
theorem petal_pivot_cases (hP : PetalCore G) (hpiv : (pivots G).Nonempty) :
    let I := (pivots G).image G.numTrianglesAtVertex
    I = {2} ∨ I = {3} ∨ I = {2, 3} := by
  classical
  dsimp only
  have hsub : (pivots G).image G.numTrianglesAtVertex ⊆ {2, 3} := by
    intro t ht; obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have h2 := hP.ge_two p ((mem_pivots G).mp hp).1
    have h3 := pivot_triangles_le_three G hp
    simp only [mem_insert, mem_singleton]; omega
  by_cases h2 : 2 ∈ (pivots G).image G.numTrianglesAtVertex <;>
  by_cases h3 : 3 ∈ (pivots G).image G.numTrianglesAtVertex
  · exact Or.inr (Or.inr (by ext t; simp only [mem_insert, mem_singleton]; exact ⟨fun ht => by simpa using hsub ht, by rintro (rfl | rfl) <;> assumption⟩))
  · exact Or.inl (by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; rfl; exact (h3 ht).elim; rintro rfl; exact h2)
  · exact Or.inr (Or.inl (by ext t; simp only [mem_singleton]; constructor; intro ht; have := hsub ht; simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact (h2 ht).elim; rfl; rintro rfl; exact h3))
  · obtain ⟨t, ht⟩ := hpiv.image G.numTrianglesAtVertex; have := hsub ht; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction

end Soundness

end WrittenOnTheWallII.GraphConjecture384b.OtherBridge
