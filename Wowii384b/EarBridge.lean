module

public import Wowii384b.OtherBridge
public import Wowii384b.EarPinCap

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.EarBridge
open SimpleGraph Finset UniformCert JointCert OtherBridge

/-! ### 1. On-the-Fly Kernel Checker for Ear Dual Certificates -/

/-- Specification of an `EarCore` stratum (`one` or `many` ears). -/
structure EarSpec where
  h : ℕ
  many : Bool
  pivots : List ℕ
  q : ℕ
  low : Bool
  r : ℕ

/-- Compact dual certificate for `EarSpec` (ZERO stored rows!). -/
structure EarCert where
  /-- 7 signed integer prices: `[p_a, p_j, p_w, p_ep, p_extra, p_exc, p_c]`. -/
  prices : List ℤ
  /-- `(rank, bound)` pairs for each of the `n` ordinary vertices. -/
  ranks : List Rank

/-- Delayed-pivot credit for an unsupported ordinary vertex (`b = 0`). -/
def delayedF (n r k j : ℕ) (weak : Bool) : ℕ :=
  if j = 0 then covF n r k 0
  else if j = 1 then
    chooseF (n - 1) r - chooseF (n - 1 - k) r -
      (if weak && 2 ≤ r then chooseF (n - 2 - k) (r - 2) else 0)
  else chooseF (n - 1) r

/-- Exchange gain for an unsupported vertex with `j = 0` seeing `u ∈ {0, 1, 2}` endpoints of `e₁`. -/
def earSwapGain0 (n r k u : ℕ) : ℕ :=
  if u = 0 then 0
  else if u = 1 then (if r < 2 then 0 else (k - 1) * chooseF (n - 2 - k) (r - 2))
  else (if r = 0 then 0 else 2 * chooseF (n - 1 - k) (r - 1))

def EarSpec.bonus (s : EarSpec) : ℤ :=
  let m := s.h - 2
  let p := s.pivots.length
  let n := m - p
  let den := chooseF n s.r
  let e2 := if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2)
  Int.ofNat (p * pickF n s.r + (if s.many then 2 else 1) * e2) - Int.ofNat (den * (s.h / 2))

def EarSpec.goal (s : EarSpec) : List ℤ :=
  [0, Int.ofNat (3 * s.pivots.length), if s.pivots.contains 2 then 2 else 0,
   2, if s.many then 1 else 0, 0, if s.q ≤ 2 then Int.ofNat s.q else 0]

def earFlowVal (ps : List ℤ) (aF j w ep extra exc c : ℤ) : ℤ :=
  ps.getD 0 0 * aF + ps.getD 1 0 * j + ps.getD 2 0 * w + ps.getD 3 0 * ep +
  ps.getD 4 0 * extra + ps.getD 5 0 * exc + ps.getD 6 0 * c

def earChargeSum (ps g : List ℤ) : ℤ :=
  (List.range 7).foldl (fun acc i => acc + ps.getD i 0 * g.getD i 0) 0

def checkEarOpt (ranks : List Rank) (low : Bool) (cap : ℕ) (isEp : Bool) (val : ℤ) : Bool :=
  ranks.all fun rk =>
    !(decide (rk.number ≤ cap) && (!low || rk.number != 2 || isEp)) ||
    decide (rk.bound ≤ val)

/-- On-the-fly kernel checker for `EarSpec` + `EarCert` (no row tables!). -/
def checkEarDual (s : EarSpec) (cert : EarCert) : Bool :=
  let m := s.h - 2
  let p := s.pivots.length
  let n := m - p
  let has2 := s.pivots.contains 2
  let useExc := s.q == 0 && !s.low
  let p2 := cert.prices.getD 2 0
  let p4 := cert.prices.getD 4 0
  let p5 := cert.prices.getD 5 0
  let p6 := cert.prices.getD 6 0
  let okSigns :=
    decide (0 ≤ p2) &&
    decide (p4 ≤ 0) &&
    (if useExc then decide (0 ≤ p5) else p5 == 0) &&
    (if s.q ≤ 2 then decide (0 ≤ p6) else p6 == 0)
  let okUnsup :=
    natAll p fun j =>
    natAll (n - 1) fun k =>
      let d := k + j
      if k = 0 ∨ d < 4 ∨ d > m - 1 then true
      else
        let baseCap := min (chooseF d 2) (chooseF k 2 + 2 * j)
        natAll (if 0 < s.q then 2 else 1) fun u =>
          if k < u ∨ n - 3 < k - u then true
          else
            let cVal : ℤ := if u = 2 then 1 else 0
            if j = 0 then
              let val : ℕ := delayedF n s.r k 0 false + earSwapGain0 n s.r k u
              if u = 1 && useExc then
                let capNE := min baseCap (3 * (d - 1) / 2)
                let capEX := min baseCap (chooseF (d - 1) 2 + 1)
                let vNE := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 cVal
                let vEX := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 1 cVal
                checkEarOpt cert.ranks s.low capNE false vNE &&
                checkEarOpt cert.ranks s.low capEX false vEX
              else
                let cap := min baseCap (pinCap d u s.q s.low)
                let v := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 cVal
                checkEarOpt cert.ranks s.low cap false v
            else if j = 1 then
              let g1 := if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0
              let valS := delayedF n s.r k 1 false + g1
              let vS := Int.ofNat valS + earFlowVal cert.prices (-Int.ofNat u) 1 0 0 0 0 cVal
              let okS := checkEarOpt cert.ranks s.low baseCap false vS
              if has2 && k + 1 ≤ n - 1 then
                let capW := min baseCap (chooseF k 2 + 1)
                let valW := delayedF n s.r k 1 true + g1
                let vW := Int.ofNat valW + earFlowVal cert.prices (-Int.ofNat u) 1 1 0 0 0 cVal
                okS && checkEarOpt cert.ranks s.low capW false vW
              else okS
            else
              let val := delayedF n s.r k j false
              let v := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 0 0 cVal
              checkEarOpt cert.ranks s.low baseCap false v
  let okSup :=
    natAll p fun j =>
    natAll (m - 1) fun a =>
      if a < 2 ∨ a < j ∨ a - j ≥ n then true
      else
        let k := a - j
        let bOpts : List ℕ := if s.many then [1, a] else [1]
        bOpts.all fun b =>
          let capSup := chooseF k 2 + 2 * j + b
          let valSup := if 0 < j ∨ 2 ≤ b then chooseF (n - 1) s.r else covF n s.r a 1
          let okEp :=
            if k = 0 then true
            else
              let capEp := if s.q = 3 then capSup else min capSup (chooseF (a - 1) 2 + s.q + b)
              let v0 := Int.ofNat valSup + earFlowVal cert.prices (Int.ofNat (k - 1)) (Int.ofNat j) 0 1 0 0 0
              let ok0 := checkEarOpt cert.ranks s.low capEp true v0
              if useExc && b = 1 && 3 ≤ a then
                let v1 := Int.ofNat valSup + earFlowVal cert.prices (Int.ofNat (k - 1)) (Int.ofNat j) 0 1 0 (-1) 0
                ok0 && checkEarOpt cert.ranks s.low (min capEp (a - 1)) true v1
              else ok0
          let okExtra :=
            if !s.many then true
            else natAll (if 0 < s.q then 2 else 1) fun u =>
              if k < u ∨ n - 3 < k - u then true
              else
                let gE := if u = 1 && j = 0 && b = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0
                let vE := Int.ofNat (valSup + gE) +
                  earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 1 0 (if u = 2 then 1 else 0)
                checkEarOpt cert.ranks s.low capSup false vE
          okEp && okExtra
  let okRanks := (cert.ranks.map Rank.number) == expectedRanks 2 n s.pivots
  let sumB := cert.ranks.foldl (fun acc rk => acc + rk.bound) (0 : ℤ)
  let pDotG := earChargeSum cert.prices s.goal
  okSigns && okRanks && okUnsup && okSup && decide (0 < s.bonus + sumB - pDotG)

/-! ### 2. Combinatorial Helpers for `EarCore` -/

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Exceptional predicate at `q = 0`: `v` sees endpoint `a`, `b(a) = 1`, and `v` hits every core triangle of `a`. -/
def isExcFor (a v : α) : Prop :=
  G.Adj v a ∧ ((lowTri G).filter (G.Adj a)).card = 1 ∧ ∀ t ∈ coreTri G a, v ∈ t

/-- At `q = 0` and `low = false`, an endpoint `a` with `b(a) = 1` admits at most 1 exceptional vertex,
and only if `t(a) + 1 ≤ |coreNeighbors G a|`. -/
theorem ear_q0_exc_endpoint (hE : EarCore G) {a b : α}
    (ha : a ∈ core G) (hb : b ∈ core G) (hab : G.Adj a b)
    (hq0 : coreNeighbors G a ∩ coreNeighbors G b = ∅)
    (hnot_low : ¬ (G.numTrianglesAtVertex a = 2 ∧ ((lowTri G).filter (G.Adj a)).card = 1))
    {S : Finset α} (hS : ∀ v ∈ S, v ∈ core G ∧ v ≠ a ∧ v ≠ b ∧ isExcFor G a v) :
    S.card ≤ if ((lowTri G).filter (G.Adj a)).card = 1 ∧
        G.numTrianglesAtVertex a + 1 ≤ (coreNeighbors G a).card then 1 else 0 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨v₀, hv₀S⟩ := hne
    obtain ⟨_, hv₀a, hv₀b, hv₀_adj, hba1, hall⟩ := hS v₀ hv₀S
    have hta := (earCore_counts_and_ears G hE ha).1
    have hta2 := hE.ge_two a ha
    have hta3 : 3 ≤ G.numTrianglesAtVertex a := by
      by_contra! hlt; exact hnot_low ⟨by omega, hba1⟩
    have hct2 : 2 ≤ (coreTri G a).card := by omega
    -- Every `t ∈ coreTri G a` has `t = {a, v₀, w}` with `w ∈ coreNeighbors G a \ {b, v₀}`,
    -- giving an injection `coreTri G a → coreNeighbors G a \ {b, v₀}`!
    have hex_w : ∀ t ∈ coreTri G a, ∃ w ∈ (coreNeighbors G a) \ {b, v₀}, t = {a, v₀, w} := by
      intro t ht
      obtain ⟨ht_th, hsubc⟩ := mem_filter.mp ht
      obtain ⟨hcl, hat⟩ := (mem_trianglesThrough G).mp ht_th
      have hv₀t : v₀ ∈ t := hall t ht
      have hv₀er : v₀ ∈ t.erase a := mem_erase.mpr ⟨hv₀a, hv₀t⟩
      have hcard1 : ((t.erase a).erase v₀).card = 1 := by
        rw [card_erase_of_mem hv₀er, card_erase_of_mem hat, hcl.card_eq]
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard1
      have hwm : w ∈ (t.erase a).erase v₀ := hw_eq.symm ▸ mem_singleton_self _
      have hwv₀ : w ≠ v₀ := ne_of_mem_erase hwm
      have hwa : w ≠ a := ne_of_mem_erase (mem_of_mem_erase hwm)
      have hwt : w ∈ t := mem_of_mem_erase (mem_of_mem_erase hwm)
      have haw : G.Adj a w := hcl.isClique hat hwt hwa.symm
      have hv₀w : G.Adj v₀ w := hcl.isClique hv₀t hwt hwv₀.symm
      have hwb : w ≠ b := by
        intro h
        subst w
        have hmem : v₀ ∈ coreNeighbors G a ∩ coreNeighbors G b :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨(hS v₀ hv₀S).1, hv₀_adj.symm⟩,
            mem_filter.mpr ⟨(hS v₀ hv₀S).1, hv₀w.symm⟩⟩
        rw [hq0] at hmem; exact notMem_empty _ hmem
      refine ⟨w, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hsubc hwt, haw⟩, by simp [hwb, hwv₀]⟩, ?_⟩
      rw [← insert_erase hat, ← insert_erase hv₀er, hw_eq]
    have hdeg_ge : G.numTrianglesAtVertex a + 1 ≤ (coreNeighbors G a).card := by
      let _ : Nonempty α := ⟨a⟩
      choose! f hf hfeq using hex_w
      have hinj : (coreTri G a).card ≤ ((coreNeighbors G a) \ {b, v₀}).card := by
        apply card_le_card_of_injOn f (fun t ht => hf t ht)
        intro t₁ ht₁ t₂ ht₂ heq
        rw [hfeq t₁ ht₁, hfeq t₂ ht₂, heq]
      have hsub2 : ({b, v₀} : Finset α) ⊆ coreNeighbors G a := by
        simp only [insert_subset_iff, singleton_subset_iff, coreNeighbors, mem_filter]
        exact ⟨⟨hb, hab⟩, ⟨(hS v₀ hv₀S).1, hv₀_adj.symm⟩⟩
      rw [card_sdiff_of_subset hsub2, card_pair hv₀b.symm] at hinj
      omega
    rw [ite_eq_left ⟨hba1, hdeg_ge⟩]
    -- Since `(coreTri G a).card ≥ 2`, two distinct core triangles of `a` share at most `{a, v₀}`,
    -- so `S = {v₀}` (`S.card ≤ 1`)!
    obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := one_lt_card.mp (show 1 < (coreTri G a).card by omega)
    have hsub1 : S ⊆ {v₀} := by
      intro v hvS
      rw [mem_singleton]
      by_contra hvv₀
      obtain ⟨_, hva, _, _, _, hvall⟩ := hS v hvS
      have h1 : ({a, v₀, v} : Finset α) ⊆ t₁ := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨((mem_trianglesThrough G).mp (mem_filter.mp ht₁).1).2, hall t₁ ht₁, hvall t₁ ht₁⟩
      have h2 : ({a, v₀, v} : Finset α) ⊆ t₂ := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨((mem_trianglesThrough G).mp (mem_filter.mp ht₂).1).2, hall t₂ ht₂, hvall t₂ ht₂⟩
      have hcard3 : ({a, v₀, v} : Finset α).card = 3 := by
        rw [card_insert_of_notMem (by simp [hv₀a.symm, hva.symm]), card_pair (Ne.symm hvv₀)]
      have heq1 : ({a, v₀, v} : Finset α) = t₁ :=
        eq_of_subset_of_card_le h1 (by rw [hcard3, ((mem_trianglesThrough G).mp (mem_filter.mp ht₁).1).1.card_eq])
      have heq2 : ({a, v₀, v} : Finset α) = t₂ :=
        eq_of_subset_of_card_le h2 (by rw [hcard3, ((mem_trianglesThrough G).mp (mem_filter.mp ht₂).1).1.card_eq])
      exact ht12 (heq1.symm.trans heq2)
    exact (card_le_card hsub1).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

/-- At `q = 0` and `low = false`, a non-exceptional `u = 1` vertex with `j = 0` obeys `3 * (d - 1) / 2`. -/
theorem ear_q0_not_exc_cap (hE : EarCore G) {e a b v : α}
    (heL : e ∈ lowTri G) (ha : a ∈ core G) (hb : b ∈ core G) (hv : v ∈ core G)
    (hva : v ≠ a) (hvb : v ≠ b)
    (hea : G.Adj e a) (heb : G.Adj e b) (hab : G.Adj a b)
    (heN : G.neighborFinset e = {a, b})
    (hva_adj : G.Adj v a) (hvb_nadj : ¬ G.Adj v b)
    (_hq0 : coreNeighbors G a ∩ coreNeighbors G b = ∅)
    (hnot_low : ¬ (G.numTrianglesAtVertex b = 2 ∧ ((lowTri G).filter (G.Adj b)).card = 1))
    (hnot_exc : ¬ isExcFor G a v)
    (hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G)
    (hno : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2) :
    (coreTri G v).card ≤ 3 * ((coreNeighbors G v).card - 1) / 2 := by
  classical
  have he : e ∉ core G := ((mem_lowTri G).mp heL).1
  have extra_of_b2 (r : α) (her : G.Adj e r) (hb2 : 2 ≤ ((lowTri G).filter (G.Adj r)).card) :
      ∃ e' ∉ core G, e' ≠ e ∧ G.Adj r e' := by
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.mp (show 1 < ((lowTri G).filter (G.Adj r)).card by omega)
    by_cases h1 : e₁ = e
    · subst e₁
      obtain ⟨he₂L, hre₂⟩ := mem_filter.mp he₂
      exact ⟨e₂, ((mem_lowTri G).mp he₂L).1, hne.symm, hre₂⟩
    · obtain ⟨he₁L, hre₁⟩ := mem_filter.mp he₁
      exact ⟨e₁, ((mem_lowTri G).mp he₁L).1, h1, hre₁⟩
  have tri_to_pair (r : α) (t : Finset α) (ht : t ∈ coreTri G r) (hvt : v ∉ t) :
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj r u₁ ∧ G.Adj r u₂ ∧ G.Adj u₁ u₂ := by
    obtain ⟨ht_th, hsubc⟩ := mem_filter.mp ht
    obtain ⟨hcl, hrt⟩ := (mem_trianglesThrough G).mp ht_th
    have hcard2 : (t.erase r).card = 2 := by rw [card_erase_of_mem hrt, hcl.card_eq]
    obtain ⟨u₁, u₂, hne, her_eq⟩ := card_eq_two.mp hcard2
    have h1 : u₁ ∈ t.erase r := her_eq ▸ by simp
    have h2 : u₂ ∈ t.erase r := her_eq ▸ by simp
    exact ⟨u₁, u₂, mem_erase.mpr ⟨fun h => hvt (h ▸ mem_of_mem_erase h1), hsubc (mem_of_mem_erase h1)⟩,
      mem_erase.mpr ⟨fun h => hvt (h ▸ mem_of_mem_erase h2), hsubc (mem_of_mem_erase h2)⟩,
      hcl.isClique hrt (mem_of_mem_erase h1) (ne_of_mem_erase h1).symm,
      hcl.isClique hrt (mem_of_mem_erase h2) (ne_of_mem_erase h2).symm,
      hcl.isClique (mem_of_mem_erase h1) (mem_of_mem_erase h2) hne⟩
  have v_not_mem_tri_b {t : Finset α} (ht : t ∈ coreTri G b) : v ∉ t := fun hvt => by
    obtain ⟨hcl, hbt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp ht).1
    exact hvb_nadj (hcl.isClique hvt hbt hvb)
  have hba_pos : 1 ≤ ((lowTri G).filter (G.Adj a)).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, hea.symm⟩⟩
  have hbb_pos : 1 ≤ ((lowTri G).filter (G.Adj b)).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, heb.symm⟩⟩
  have hta := (earCore_counts_and_ears G hE ha).1
  have htb := (earCore_counts_and_ears G hE hb).1
  have hta2 := hE.ge_two a ha
  have htb2 := hE.ge_two b hb
  have ha_surv : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj a e') ∨
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj a u₁ ∧ G.Adj a u₂ ∧ G.Adj u₁ u₂ := by
    by_cases hba2 : 2 ≤ ((lowTri G).filter (G.Adj a)).card
    · exact Or.inl (extra_of_b2 a hea hba2)
    · have hba1 : ((lowTri G).filter (G.Adj a)).card = 1 := by omega
      have hnot_all : ¬ ∀ t ∈ coreTri G a, v ∈ t := fun h => hnot_exc ⟨hva_adj, hba1, h⟩
      push Not at hnot_all
      obtain ⟨t, ht, hvt⟩ := hnot_all
      exact Or.inr (tri_to_pair a t ht hvt)
  have hb_surv : (∃ e' ∉ core G, e' ≠ e ∧ G.Adj b e') ∨
      ∃ u₁ u₂, u₁ ∈ (core G).erase v ∧ u₂ ∈ (core G).erase v ∧ G.Adj b u₁ ∧ G.Adj b u₂ ∧ G.Adj u₁ u₂ := by
    by_cases hbb2 : 2 ≤ ((lowTri G).filter (G.Adj b)).card
    · exact Or.inl (extra_of_b2 b heb hbb2)
    · obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (coreTri G b).card by omega)
      exact Or.inr (tri_to_pair b t ht (v_not_mem_tri_b ht))
  have hb_two : 2 ≤ ((lowTri G).filter (G.Adj b)).card ∨ 2 ≤ (coreTri G b).card := by
    by_contra! hlt
    exact hnot_low ⟨by omega, by omega⟩
  refine ear_shortest_even_cycle_cap G he ha hb hv hva hvb hea heb hab heN hvb_nadj hnopiv hno ?_ ?_
  · intro _
    rcases hb_two with hbb2 | hct2
    · exact Or.inl (extra_of_b2 b heb hbb2)
    · right; right
      rw [filter_true_of_mem (fun _ ht => v_not_mem_tri_b ht)]
      exact hct2
  · intro _
    exact ⟨ha_surv, hb_surv, fun h => absurd hva_adj h⟩

omit [Fintype α] [DecidableRel G.Adj] in
/-- Counting draws `D ∈ A.powersetCard r` with `|B ∩ D| = 1` and `x ∈ D` when `B ⊆ A` and `x ∈ A \ B`. -/
theorem card_powersetCard_one_hit_with_mem {A B : Finset α} {r : ℕ} {x : α}
    (hBA : B ⊆ A) (hxA : x ∈ A) (hxB : x ∉ B) :
    ((A.powersetCard r).filter fun D => (B ∩ D).card = 1 ∧ x ∈ D).card =
      if r < 2 then 0 else B.card * ((A \ B).erase x).card.choose (r - 2) := by
  by_cases hr : r < 2
  · rw [ite_eq_left hr]
    apply card_eq_zero.mpr; rw [filter_eq_empty_iff]; intro D hD ⟨h1, hxD⟩
    obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hD
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have hwm : w ∈ B ∩ D := hw ▸ mem_singleton_self w
    have hwx : w ≠ x := fun h => hxB (h ▸ (mem_inter.mp hwm).1)
    have h2 : 2 ≤ D.card := one_lt_card.mpr ⟨w, (mem_inter.mp hwm).2, x, hxD, hwx⟩
    omega
  · rw [ite_eq_right hr]
    let f : α × Finset α → Finset α := fun p => insert p.1 (insert x p.2)
    have hcard_prod : (B ×ˢ ((A \ B).erase x).powersetCard (r - 2)).card =
        B.card * ((A \ B).erase x).card.choose (r - 2) := by
      rw [card_product, card_powersetCard]
    rw [← hcard_prod]
    symm
    apply Finset.card_bij (fun p _ => f p)
    · intro ⟨w, E⟩ hp
      obtain ⟨hwB, hEp⟩ := mem_product.mp hp
      obtain ⟨hEsub, hEcard⟩ := mem_powersetCard.mp hEp
      have hwx : w ≠ x := fun h => hxB (h ▸ hwB)
      have hxE : x ∉ E := fun h => (mem_erase.mp (hEsub h)).1 rfl
      have hwE : w ∉ E := fun h => (mem_sdiff.mp (mem_of_mem_erase (hEsub h))).2 hwB
      have hsubA : insert w (insert x E) ⊆ A := by
        intro z hz; simp only [mem_insert] at hz
        rcases hz with rfl | rfl | hzE
        · exact hBA hwB
        · exact hxA
        · exact (mem_sdiff.mp (mem_of_mem_erase (hEsub hzE))).1
      have hcardD : (insert w (insert x E)).card = r := by
        rw [card_insert_of_notMem (by simp [hwx, hwE]), card_insert_of_notMem hxE, hEcard]; omega
      have hinter : B ∩ insert w (insert x E) = {w} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hzB, rfl | rfl | hzE⟩
          · rfl
          · exact (hxB hzB).elim
          · exact ((mem_sdiff.mp (mem_of_mem_erase (hEsub hzE))).2 hzB).elim
        · rintro rfl; exact ⟨hwB, Or.inl rfl⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubA, hcardD⟩, by rw [hinter, card_singleton],
        by simp [f]⟩
    · intro ⟨w₁, E₁⟩ hp₁ ⟨w₂, E₂⟩ hp₂ heq
      obtain ⟨hw₁B, hE₁p⟩ := mem_product.mp hp₁
      obtain ⟨hw₂B, hE₂p⟩ := mem_product.mp hp₂
      have hE₁sub := (mem_powersetCard.mp hE₁p).1
      have hE₂sub := (mem_powersetCard.mp hE₂p).1
      have hw12 : w₁ = w₂ := by
        change insert w₁ (insert x E₁) = insert w₂ (insert x E₂) at heq
        have h1 : w₁ ∈ insert w₂ (insert x E₂) := heq ▸ by simp
        simp only [mem_insert] at h1
        rcases h1 with rfl | rfl | h1E
        · rfl
        · exact (hxB hw₁B).elim
        · exact ((mem_sdiff.mp (mem_of_mem_erase (hE₂sub h1E))).2 hw₁B).elim
      subst hw12
      have hE12 : E₁ = E₂ := by
        ext z
        have hz_iff : z ∈ insert w₁ (insert x E₁) ↔ z ∈ insert w₁ (insert x E₂) := by
          change z ∈ f (w₁, E₁) ↔ z ∈ f (w₁, E₂); rw [heq]
        simp only [mem_insert] at hz_iff
        constructor
        · intro hz1
          have hzw : z ≠ w₁ := fun h => (mem_sdiff.mp (mem_of_mem_erase (hE₁sub hz1))).2 (h ▸ hw₁B)
          have hzx : z ≠ x := (mem_erase.mp (hE₁sub hz1)).1
          exact ((hz_iff.mp (Or.inr (Or.inr hz1))).resolve_left hzw).resolve_left hzx
        · intro hz2
          have hzw : z ≠ w₁ := fun h => (mem_sdiff.mp (mem_of_mem_erase (hE₂sub hz2))).2 (h ▸ hw₁B)
          have hzx : z ≠ x := (mem_erase.mp (hE₂sub hz2)).1
          exact ((hz_iff.mpr (Or.inr (Or.inr hz2))).resolve_left hzw).resolve_left hzx
      exact Prod.ext rfl hE12
    · intro D hD
      obtain ⟨hDp, h1, hxD⟩ := mem_filter.mp hD
      obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hDp
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      have hwm : w ∈ B ∩ D := hw ▸ mem_singleton_self w
      have hwB : w ∈ B := (mem_inter.mp hwm).1
      have hwD : w ∈ D := (mem_inter.mp hwm).2
      have hwx : w ≠ x := fun h => hxB (h ▸ hwB)
      let E := (D.erase w).erase x
      refine ⟨(w, E), mem_product.mpr ⟨hwB, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · intro z hzE
        have hzx : z ≠ x := ne_of_mem_erase hzE
        have hzw : z ≠ w := ne_of_mem_erase (mem_of_mem_erase hzE)
        have hzD : z ∈ D := mem_of_mem_erase (mem_of_mem_erase hzE)
        have hzB : z ∉ B := fun hzB => hzw (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hzB, hzD⟩))
        exact mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨hDA hzD, hzB⟩⟩
      · have hxDw : x ∈ D.erase w := mem_erase.mpr ⟨hwx.symm, hxD⟩
        rw [card_erase_of_mem hxDw, card_erase_of_mem hwD, hDr]; omega
      · dsimp only [f, E]
        have hxDw : x ∈ D.erase w := mem_erase.mpr ⟨hwx.symm, hxD⟩
        rw [insert_erase hxDw, insert_erase hwD]

omit [Fintype α] [DecidableRel G.Adj] in
/-- Counting draws `D ∈ A.powersetCard r` with `B ∩ D = {w}` for a fixed `w ∈ B ⊆ A`. -/
theorem card_powersetCard_inter_eq_singleton {A B : Finset α} {r : ℕ} {w : α}
    (hBA : B ⊆ A) (hwB : w ∈ B) :
    ((A.powersetCard r).filter fun D => B ∩ D = {w}).card =
      if r = 0 then 0 else (A \ B).card.choose (r - 1) := by
  by_cases hr : r = 0
  · subst hr; rw [ite_eq_left rfl]
    apply card_eq_zero.mpr; rw [filter_eq_empty_iff]; intro D hD h1
    have hD0 : D = ∅ := card_eq_zero.mp (mem_powersetCard.mp hD).2
    subst hD0; simp at h1
  · rw [ite_eq_right hr, ← card_powersetCard]
    symm
    apply Finset.card_bij (fun E _ => insert w E)
    · intro E hE
      obtain ⟨hEsub, hEcard⟩ := mem_powersetCard.mp hE
      have hwE : w ∉ E := fun h => (mem_sdiff.mp (hEsub h)).2 hwB
      have hsubA : insert w E ⊆ A := insert_subset (hBA hwB) (hEsub.trans sdiff_subset)
      have hinter : B ∩ insert w E = {w} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hzB, h⟩ => h.elim id (fun hzE => ((mem_sdiff.mp (hEsub hzE)).2 hzB).elim),
          fun h => by subst h; exact ⟨hwB, Or.inl rfl⟩⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubA, by rw [card_insert_of_notMem hwE, hEcard]; omega⟩,
        hinter⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      have hw1 : w ∉ E₁ := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hE₁).1 h)).2 hwB
      have hw2 : w ∉ E₂ := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hE₂).1 h)).2 hwB
      have := congrArg (fun S => S.erase w) heq
      simpa [erase_insert hw1, erase_insert hw2] using this
    · intro D hD
      obtain ⟨hDp, hinter⟩ := mem_filter.mp hD
      obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hDp
      have hwD : w ∈ D := (mem_inter.mp (hinter ▸ mem_singleton_self w)).2
      refine ⟨D.erase w, mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hwD, hDr]⟩,
        insert_erase hwD⟩
      intro z hz
      have hzw := ne_of_mem_erase hz; have hzD := mem_of_mem_erase hz
      exact mem_sdiff.mpr ⟨hDA hzD, fun hzB => hzw (mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨hzB, hzD⟩))⟩

omit [Fintype α] [DecidableRel G.Adj] in
/-- Counting draws `D ∈ A.powersetCard r` with `x ∈ D ∧ y ∈ D` for distinct `x, y ∈ A`. -/
theorem card_powersetCard_pair_mem {A : Finset α} {r : ℕ} {x y : α}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y) :
    ((A.powersetCard r).filter fun D => x ∈ D ∧ y ∈ D).card =
      if r < 2 then 0 else (A.card - 2).choose (r - 2) := by
  by_cases hr : r < 2
  · rw [ite_eq_left hr]
    apply card_eq_zero.mpr; rw [filter_eq_empty_iff]; intro D hD ⟨hxD, hyD⟩
    have hDr := (mem_powersetCard.mp hD).2
    have h2 : 2 ≤ D.card := one_lt_card.mpr ⟨x, hxD, y, hyD, hxy⟩
    omega
  · rw [ite_eq_right hr]
    have hcard : ((A.erase x).erase y).card = A.card - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyA⟩), card_erase_of_mem hxA]; omega
    rw [← hcard, ← card_powersetCard]
    symm
    apply Finset.card_bij (fun E _ => insert x (insert y E))
    · intro E hE
      obtain ⟨hEsub, hEcard⟩ := mem_powersetCard.mp hE
      have hyE : y ∉ E := fun h => (mem_erase.mp (hEsub h)).1 rfl
      have hxE : x ∉ E := fun h => (mem_erase.mp (mem_of_mem_erase (hEsub h))).1 rfl
      have hsubA : insert x (insert y E) ⊆ A :=
        insert_subset hxA (insert_subset hyA (hEsub.trans ((erase_subset ..).trans (erase_subset ..))))
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubA, by
        rw [card_insert_of_notMem (by simp [hxy, hxE]), card_insert_of_notMem hyE, hEcard]; omega⟩,
        by simp, by simp⟩
    · intro E₁ hE₁ E₂ hE₂ heq
      have hy1 : y ∉ E₁ := fun h => (mem_erase.mp ((mem_powersetCard.mp hE₁).1 h)).1 rfl
      have hx1 : x ∉ E₁ := fun h => (mem_erase.mp (mem_of_mem_erase ((mem_powersetCard.mp hE₁).1 h))).1 rfl
      have hy2 : y ∉ E₂ := fun h => (mem_erase.mp ((mem_powersetCard.mp hE₂).1 h)).1 rfl
      have hx2 : x ∉ E₂ := fun h => (mem_erase.mp (mem_of_mem_erase ((mem_powersetCard.mp hE₂).1 h))).1 rfl
      have h1 := congrArg (fun S => (S.erase x).erase y) heq
      simpa [erase_insert (by simp [hxy, hx1] : x ∉ insert y E₁),
             erase_insert (by simp [hxy, hx2] : x ∉ insert y E₂),
             erase_insert hy1, erase_insert hy2] using h1
    · intro D hD
      obtain ⟨hDp, hxD, hyD⟩ := mem_filter.mp hD
      obtain ⟨hDA, hDr⟩ := mem_powersetCard.mp hDp
      have hyDx : y ∈ D.erase x := mem_erase.mpr ⟨hxy.symm, hyD⟩
      refine ⟨(D.erase x).erase y, mem_powersetCard.mpr ⟨?_, by
        rw [card_erase_of_mem hyDx, card_erase_of_mem hxD, hDr]; omega⟩,
        by rw [insert_erase hyDx, insert_erase hxD]⟩
      intro z hz
      exact mem_erase.mpr ⟨ne_of_mem_erase hz,
        mem_erase.mpr ⟨ne_of_mem_erase (mem_of_mem_erase hz),
          hDA (mem_of_mem_erase (mem_of_mem_erase hz))⟩⟩

omit [Fintype α] [DecidableRel G.Adj] in
private theorem card_powersetCard_disj {A B : Finset α} {r : ℕ} (hBA : B ⊆ A) :
    ((A.powersetCard r).filter fun D => B ∩ D = ∅).card = (A \ B).card.choose r := by
  have h := card_powersetCard_inter_subset hBA (empty_subset A) (disjoint_empty_right B) r
  simp only [card_empty, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, empty_subset, and_true,
    Finset.disjoint_iff_inter_eq_empty] at h
  rwa [card_sdiff_of_subset hBA]

omit [Fintype α] [DecidableRel G.Adj] in
private theorem card_powersetCard_one {A B : Finset α} {r : ℕ} (hBA : B ⊆ A) :
    ((A.powersetCard r).filter fun D => (B ∩ D).card = 1).card =
      if r = 0 then 0 else B.card * (A \ B).card.choose (r - 1) := by
  have h := card_powersetCard_one_hit hBA (empty_subset A) (empty_subset A)
    (disjoint_empty_right B) (disjoint_empty_right B) (disjoint_empty_right ∅) r
  simp only [card_empty, zero_add, Nat.sub_zero, empty_subset, disjoint_empty_left, and_true] at h
  rw [card_sdiff_of_subset hBA]
  by_cases hr0 : r = 0
  · subst hr0; simp at h ⊢
  · rw [ite_eq_right hr0]; rwa [ite_eq_right (by omega : ¬ r < 1)] at h

/-! ### 3. Main Soundness Theorem for `EarBridge` -/

private theorem choose_two_step_le {N m r : ℕ} (hm : m + 2 ≤ N) (hr : 2 ≤ r) :
    m.choose r + (m - 1).choose (r - 2) ≤ N.choose r := by
  have h1 : (m + 2).choose r ≤ N.choose r := Nat.choose_le_choose r hm
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
  have e1 : (m + 2).choose (t + 2) = (m + 1).choose (t + 1) + (m + 1).choose (t + 2) :=
    Nat.choose_succ_succ _ _
  have e2 : (m + 1).choose (t + 2) = m.choose (t + 1) + m.choose (t + 2) := Nat.choose_succ_succ _ _
  have e3 : (m + 1).choose (t + 1) = m.choose t + m.choose (t + 1) := Nat.choose_succ_succ _ _
  have h4 : (m - 1).choose t ≤ m.choose t := Nat.choose_le_choose t (Nat.sub_le m 1)
  rw [Nat.add_sub_cancel]
  omega

set_option maxHeartbeats 6000000 in
/-- Soundness of `checkEarDual`: any `EarCore` graph matching `s : EarSpec` with a verified
`cert : EarCert` admits a feasible set of size `≥ (h + 1) / 2`. -/
theorem ear_dual_sound (hE : EarCore G) {s : EarSpec} {cert : EarCert}
    (hcard : (counts G).card = s.h) (_hodd : Odd s.h) (_hr_le : s.r ≤ (core G \ pivots G).card)
    (hpiv_list : s.pivots.Nodup ∧ (∀ x ∈ s.pivots, x ∈ (pivots G).image G.numTrianglesAtVertex) ∧
      (∀ x ∈ (pivots G).image G.numTrianglesAtVertex, x ∈ s.pivots))
    (hmany : s.many = true ↔ 2 ≤ (lowTri G).card)
    {e₁ x y : α} (he₁ : e₁ ∈ lowTri G) (hx : x ∈ core G) (hy : y ∈ core G)
    (he₁x : G.Adj e₁ x) (he₁y : G.Adj e₁ y) (hxy : G.Adj x y) (hNe₁ : G.neighborFinset e₁ = {x, y})
    (hq : s.q = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card)
    (hlow : s.low = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
      (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1)))
    (hcheck : checkEarDual s cert = true) :
    ∃ S, Feasible G S ∧ (s.h + 1) / 2 ≤ S.card := by
  by_contra hno_feas
  push Not at hno_feas
  -- Basic cardinalities and pivot facts
  have hm_card : (core G).card = s.h - 2 := by have := hE.card_eq; omega
  have hpiv_sub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
  obtain ⟨hpiv_le2, hpiv_ind⟩ := pivots_independent_of_ge_two G hE.inj_counts hE.ge_two
  have hpiv_card : (pivots G).card = s.pivots.length := by
    have h1 : ((pivots G).image G.numTrianglesAtVertex).card = (pivots G).card :=
      card_image_of_injOn (hE.inj_counts.mono fun v hv => hpiv_sub hv)
    have h2 : (pivots G).image G.numTrianglesAtVertex = s.pivots.toFinset := by
      ext t; simp only [List.mem_toFinset]; exact ⟨hpiv_list.2.2 t, hpiv_list.2.1 t⟩
    rw [← h1, h2, List.toFinset_card_of_nodup hpiv_list.1]
  have hpiv_in23 : ∀ p ∈ pivots G, G.numTrianglesAtVertex p = 2 ∨ G.numTrianglesAtVertex p = 3 := by
    intro p hp
    have h2 := hE.ge_two p (hpiv_sub hp)
    have h3 := pivot_triangles_le_three G hp
    omega
  let U := core G \ pivots G
  let m := s.h - 2
  let p := s.pivots.length
  let n := m - p
  have hU_card : U.card = n := by
    rw [card_sdiff_of_subset hpiv_sub, hm_card, hpiv_card]
  have hno_dbl_pair : ¬ ∃ A B, Feasible G A ∧ Feasible G B ∧ A.card + B.card = (core G).card + 2 := by
    rintro ⟨A, B, hA, hB, hAB⟩
    have := hno_feas A hA; have := hno_feas B hB; omega
  have hno_dbl_v : ∀ {v : α}, v ∈ core G → ¬ ∃ S, Feasible G S ∧ (core G).card + 2 ≤ 2 * S.card := by
    rintro _ _ ⟨S, hS, hSc⟩
    have := hno_feas S hS; omega
  -- Every pivot has `neighborFinset ⊆ U` and degree 3, and cannot touch any ear!
  have hpiv_NU : ∀ q' ∈ pivots G, G.neighborFinset q' ⊆ U ∧ (G.neighborFinset q').card = 3 := by
    intro q' hq'
    obtain ⟨_, hd3, hcn⟩ := (mem_pivots G).mp hq'
    refine ⟨fun w hw => mem_sdiff.mpr ⟨(mem_filter.mp (hcn ▸ hw)).1, fun hwp =>
      hpiv_ind q' hq' w hwp ((G.mem_neighborFinset ..).mp hw)⟩, by rw [card_neighborFinset_eq_degree, hd3]⟩
  have hear_end_U : ∀ {e a b : α}, e ∈ lowTri G → a ∈ core G → b ∈ core G →
      G.Adj e a → G.Adj e b → a ∈ U ∧ b ∈ U := by
    intro e a b heL ha hb hea heb
    have hec : e ∉ core G := ((mem_lowTri G).mp heL).1
    refine ⟨mem_sdiff.mpr ⟨ha, fun hap => hec (mem_filter.mp (((mem_pivots G).mp hap).2.2 ▸
      (G.mem_neighborFinset ..).mpr hea.symm)).1⟩,
      mem_sdiff.mpr ⟨hb, fun hbp => hec (mem_filter.mp (((mem_pivots G).mp hbp).2.2 ▸
      (G.mem_neighborFinset ..).mpr heb.symm)).1⟩⟩
  have ⟨hxU, hyU⟩ := hear_end_U he₁ hx hy he₁x he₁y
  have he₁c : e₁ ∉ core G := ((mem_lowTri G).mp he₁).1
  -- Extract optional second ear `e₂` when `s.many = true`
  have hex_e2 : s.many = true → ∃ e₂ x₂ y₂, e₂ ∈ lowTri G ∧ e₂ ≠ e₁ ∧
      x₂ ∈ U ∧ y₂ ∈ U ∧ G.Adj e₂ x₂ ∧ G.Adj e₂ y₂ ∧ G.Adj x₂ y₂ ∧
      G.neighborFinset e₂ = {x₂, y₂} ∧ (x₂ ∉ ({x, y} : Finset α) ∨ y₂ ∉ ({x, y} : Finset α)) := by
    intro hm
    have h2 : 1 < (lowTri G).card := by have := hmany.mp hm; omega
    obtain ⟨a, haL, b, hbL, hab⟩ := one_lt_card.mp h2
    have ⟨e₂, he₂L, he₂ne⟩ : ∃ e₂ ∈ lowTri G, e₂ ≠ e₁ :=
      if h : a = e₁ then ⟨b, hbL, fun h' => hab (h.trans h'.symm)⟩ else ⟨a, haL, h⟩
    obtain ⟨x₂, y₂, hx₂, hy₂, he₂x, he₂y, hx₂y₂, hNe₂⟩ := hE.ear_shape e₂ he₂L
    have ⟨hx₂U, hy₂U⟩ := hear_end_U he₂L hx₂ hy₂ he₂x he₂y
    have hnot_both : x₂ ∉ ({x, y} : Finset α) ∨ y₂ ∉ ({x, y} : Finset α) := by
      by_contra h
      push Not at h
      have hsub : ({x₂, y₂} : Finset α) ⊆ {x, y} := by simp [insert_subset_iff, h.1, h.2]
      have heq : ({x₂, y₂} : Finset α) = {x, y} :=
        eq_of_subset_of_card_le hsub (by rw [card_pair hx₂y₂.ne, card_pair hxy.ne])
      exact he₂ne (hE.ear_distinct e₂ he₂L e₁ he₁ (by rw [hNe₂, hNe₁, heq]))
    exact ⟨e₂, x₂, y₂, he₂L, he₂ne, hx₂U, hy₂U, he₂x, he₂y, hx₂y₂, hNe₂, hnot_both⟩
  -- Pick concrete `e₂, x₂, y₂` using Classical.choose (guarded by `s.many = true`)
  have : Nonempty α := ⟨x⟩
  let e₂ : α := if hm : s.many = true then Classical.choose (hex_e2 hm) else e₁
  let x₂ : α := if hm : s.many = true then Classical.choose (Classical.choose_spec (hex_e2 hm)) else x
  let y₂ : α := if hm : s.many = true then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_e2 hm))) else y
  have he₂_spec : s.many = true → e₂ ∈ lowTri G ∧ e₂ ≠ e₁ ∧ x₂ ∈ U ∧ y₂ ∈ U ∧
      G.Adj e₂ x₂ ∧ G.Adj e₂ y₂ ∧ G.Adj x₂ y₂ ∧ G.neighborFinset e₂ = {x₂, y₂} ∧
      (x₂ ∉ ({x, y} : Finset α) ∨ y₂ ∉ ({x, y} : Finset α)) := by
    intro hm
    have he2 : e₂ = Classical.choose (hex_e2 hm) := dite_eq_left hm
    have hx2 : x₂ = Classical.choose (Classical.choose_spec (hex_e2 hm)) := dite_eq_left hm
    have hy2 : y₂ = Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_e2 hm))) := dite_eq_left hm
    rw [he2, hx2, hy2]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_e2 hm)))
  -- Unpack `hcheck`
  unfold checkEarDual at hcheck
  dsimp only at hcheck
  have band : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := fun {a b} h => by
    cases a <;> cases b <;> simp_all
  obtain ⟨hc1, hpos⟩ := band hcheck
  obtain ⟨hc2, hsup_ok⟩ := band hc1
  obtain ⟨hc3, hunsup_ok⟩ := band hc2
  obtain ⟨hc4, hranks_eq⟩ := band hc3
  obtain ⟨hc5, hp6_sign⟩ := band hc4
  obtain ⟨hc6, hp5_sign⟩ := band hc5
  obtain ⟨hp2_nn, hp4_np⟩ := band hc6
  replace hpos := of_decide_eq_true hpos
  replace hranks_eq := beq_iff_eq.mp hranks_eq
  replace hp2_nn := of_decide_eq_true hp2_nn
  replace hp4_np := of_decide_eq_true hp4_np
  clear band hc1 hc2 hc3 hc4 hc5 hc6 hcheck
  set has2 := s.pivots.contains 2
  set useExc := (s.q == 0 && !s.low)
  -- Fold the checker's inlined `s.h - 2 - s.pivots.length` etc. back into `n`, `m`, `p`!
  rw [show s.h - 2 - s.pivots.length = n from rfl, show s.h - 2 = m from rfl,
    show s.pivots.length = p from rfl] at hsup_ok hunsup_ok
  -- Define the swap proposal `earProp D` for any `D ∈ U.powersetCard s.r`!
  let earProp (D : Finset α) : Finset α :=
    let baseU :=
      if x ∈ D ∧ y ∉ D then (U \ D).erase y
      else if y ∈ D ∧ x ∉ D then (U \ D).erase x
      else U \ D
    let pivS := (pivots G).filter fun q' => 2 ≤ (G.neighborFinset q' ∩ D).card
    let e1S : Finset α := if x ∈ D ∨ y ∈ D then {e₁} else ∅
    let e2S : Finset α := if s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D then {e₂} else ∅
    baseU ∪ pivS ∪ e1S ∪ e2S
  -- Helper: `v ∈ U` membership in `earProp D`
  have hmem_earProp_U (D : Finset α) (hDU : D ⊆ U) (v : α) (hvU : v ∈ U) :
      v ∈ earProp D ↔ v ∉ D ∧ ¬ (v = y ∧ x ∈ D ∧ y ∉ D) ∧ ¬ (v = x ∧ y ∈ D ∧ x ∉ D) := by
    have hvc : v ∈ core G := (mem_sdiff.mp hvU).1
    have hvP : v ∉ pivots G := (mem_sdiff.mp hvU).2
    have hve1 : v ≠ e₁ := fun h => he₁c (h ▸ hvc)
    have hve2 : s.many = true → v ≠ e₂ := fun hm h =>
      ((mem_lowTri G).mp (he₂_spec hm).1).1 (h ▸ hvc)
    simp only [earProp, mem_union, mem_filter]
    have hnotP : ¬ (v ∈ pivots G ∧ 2 ≤ (G.neighborFinset v ∩ D).card) := fun h => hvP h.1
    have hnotE1 : v ∉ (if x ∈ D ∨ y ∈ D then ({e₁} : Finset α) else ∅) := by
      by_cases h : x ∈ D ∨ y ∈ D
      · rw [ite_eq_left h, mem_singleton]; exact hve1
      · rw [ite_eq_right h]; exact notMem_empty _
    have hnotE2 : v ∉ (if s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D then ({e₂} : Finset α) else ∅) := by
      by_cases h : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D
      · rw [ite_eq_left h, mem_singleton]; exact hve2 h.1
      · rw [ite_eq_right h]; exact notMem_empty _
    simp only [hnotP, hnotE1, hnotE2, or_false]
    by_cases h1 : x ∈ D ∧ y ∉ D
    · rw [ite_eq_left h1, mem_erase, mem_sdiff]
      constructor
      · rintro ⟨hvy, _, hvD⟩; exact ⟨hvD, fun h => hvy h.1, fun h => h1.2 h.2.1⟩
      · rintro ⟨hvD, hny, _⟩; exact ⟨fun h => hny ⟨h, h1⟩, hvU, hvD⟩
    · rw [ite_eq_right h1]
      by_cases h2 : y ∈ D ∧ x ∉ D
      · rw [ite_eq_left h2, mem_erase, mem_sdiff]
        constructor
        · rintro ⟨hvx, _, hvD⟩; exact ⟨hvD, fun h => h1 h.2, fun h => hvx h.1⟩
        · rintro ⟨hvD, _, hnx⟩; exact ⟨fun h => hnx ⟨h, h2⟩, hvU, hvD⟩
      · rw [ite_eq_right h2, mem_sdiff]
        constructor
        · rintro ⟨_, hvD⟩; exact ⟨hvD, fun h => h1 h.2, fun h => h2 h.2⟩
        · rintro ⟨hvD, _, _⟩; exact ⟨hvU, hvD⟩
  -- Every `w ∈ D` (`D ⊆ U`) is outside `earProp D`!
  have hD_not_earProp (D : Finset α) (hDU : D ⊆ U) {w : α} (hwD : w ∈ D) : w ∉ earProp D := fun h =>
    ((hmem_earProp_U D hDU w (hDU hwD)).mp h).1 hwD
  -- Every `q' ∈ pivots G` with `2 ≤ |N(q') ∩ D|` is in `kept G (earProp D)`!
  have hpiv_kept (D : Finset α) (hDU : D ⊆ U) (q' : α) (hq' : q' ∈ pivots G) :
      q' ∈ earProp D ↔ 2 ≤ (G.neighborFinset q' ∩ D).card := by
    have hqU : q' ∉ U := fun h => (mem_sdiff.mp h).2 hq'
    have hqc : q' ∈ core G := hpiv_sub hq'
    have hqne1 : q' ≠ e₁ := fun h => he₁c (h ▸ hqc)
    have hqne2 : s.many = true → q' ≠ e₂ := fun hm h => ((mem_lowTri G).mp (he₂_spec hm).1).1 (h ▸ hqc)
    simp only [earProp, mem_union, mem_filter]
    have hnotBase : q' ∉ (if x ∈ D ∧ y ∉ D then (U \ D).erase y
        else if y ∈ D ∧ x ∉ D then (U \ D).erase x else U \ D) := by
      by_cases h1 : x ∈ D ∧ y ∉ D
      · rw [ite_eq_left h1]; exact fun h => hqU (mem_sdiff.mp (mem_of_mem_erase h)).1
      · rw [ite_eq_right h1]; by_cases h2 : y ∈ D ∧ x ∉ D
        · rw [ite_eq_left h2]; exact fun h => hqU (mem_sdiff.mp (mem_of_mem_erase h)).1
        · rw [ite_eq_right h2]; exact fun h => hqU (mem_sdiff.mp h).1
    have hnotE1 : q' ∉ (if x ∈ D ∨ y ∈ D then ({e₁} : Finset α) else ∅) := by
      by_cases h : x ∈ D ∨ y ∈ D
      · rw [ite_eq_left h, mem_singleton]; exact hqne1
      · rw [ite_eq_right h]; exact notMem_empty _
    have hnotE2 : q' ∉ (if s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D then ({e₂} : Finset α) else ∅) := by
      by_cases h : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D
      · rw [ite_eq_left h, mem_singleton]; exact hqne2 h.1
      · rw [ite_eq_right h]; exact notMem_empty _
    simp only [hnotBase, hnotE1, hnotE2, false_or, or_false, hq', true_and]
  have mem_kept_of_two {S : Finset α} {v a b : α} (hv : v ∈ S) (hva : G.Adj v a) (hvb : G.Adj v b)
      (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) : v ∈ kept G S :=
    mem_filter.mpr ⟨hv, one_lt_card.mpr ⟨a, mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hva, ha⟩,
      b, mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hvb, hb⟩, hab⟩⟩
  have hpiv_in_kept (D : Finset α) (hDU : D ⊆ U) (q' : α) (hq' : q' ∈ pivots G)
      (h2 : 2 ≤ (G.neighborFinset q' ∩ D).card) : q' ∈ kept G (earProp D) := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (G.neighborFinset q' ∩ D).card by omega)
    exact mem_kept_of_two ((hpiv_kept D hDU q' hq').mpr h2)
      ((G.mem_neighborFinset ..).mp (mem_inter.mp ha).1)
      ((G.mem_neighborFinset ..).mp (mem_inter.mp hb).1) hab
      (hD_not_earProp D hDU (mem_inter.mp ha).2) (hD_not_earProp D hDU (mem_inter.mp hb).2)
  -- `e₁` when `x ∈ D ∨ y ∈ D` is ALWAYS in `kept G (earProp D)`!
  have he1_in_kept (D : Finset α) (hDU : D ⊆ U) (hxyD : x ∈ D ∨ y ∈ D) :
      e₁ ∈ kept G (earProp D) := by
    have hmem : e₁ ∈ earProp D := by
      simp only [earProp, mem_union, ite_eq_left hxyD]; exact Or.inl (Or.inr (mem_singleton_self e₁))
    have hx_out : x ∉ earProp D := fun h => by
      have hm := (hmem_earProp_U D hDU x hxU).mp h
      rcases hxyD with hxD | hyD
      · exact hm.1 hxD
      · exact hm.2.2 ⟨rfl, hyD, hm.1⟩
    have hy_out : y ∉ earProp D := fun h => by
      have hm := (hmem_earProp_U D hDU y hyU).mp h
      rcases hxyD with hxD | hyD
      · exact hm.2.1 ⟨rfl, hxD, hm.1⟩
      · exact hm.1 hyD
    exact mem_kept_of_two hmem he₁x he₁y hxy.ne hx_out hy_out
  -- `e₂` when `s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D` is ALWAYS in `kept G (earProp D)`!
  have he2_in_kept (D : Finset α) (hDU : D ⊆ U) (hm : s.many = true) (hx₂D : x₂ ∈ D) (hy₂D : y₂ ∈ D) :
      e₂ ∈ kept G (earProp D) := by
    have hspec := he₂_spec hm
    have hmem : e₂ ∈ earProp D := by
      have hcond : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D := ⟨hm, hx₂D, hy₂D⟩
      simp only [earProp, mem_union, ite_eq_left hcond]; exact Or.inr (mem_singleton_self e₂)
    exact mem_kept_of_two hmem hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1.ne
      (hD_not_earProp D hDU hx₂D) (hD_not_earProp D hDU hy₂D)
  -- Every ear `e ∈ lowTri G` adjacent to an undrawn `v ∈ U \ D` (and not `e₁` if `x ∈ D ∨ y ∈ D`) is outside `earProp D`!
  have hear_outside_of_notMem (D : Finset α) (hDU : D ⊆ U) {v e : α} (hvU : v ∈ U) (hvD : v ∉ D)
      (heL : e ∈ lowTri G) (hve : G.Adj v e)
      (hnot_e1_act : e = e₁ → ¬ (x ∈ D ∨ y ∈ D)) : e ∉ earProp D := by
    have hec : e ∉ core G := ((mem_lowTri G).mp heL).1
    simp only [earProp, mem_union, mem_filter]
    rintro (((hB | hP) | hE1) | hE2)
    · have : e ∈ U := by
        by_cases h1 : x ∈ D ∧ y ∉ D
        · rw [ite_eq_left h1] at hB; exact (mem_sdiff.mp (mem_of_mem_erase hB)).1
        · rw [ite_eq_right h1] at hB; by_cases h2 : y ∈ D ∧ x ∉ D
          · rw [ite_eq_left h2] at hB; exact (mem_sdiff.mp (mem_of_mem_erase hB)).1
          · rw [ite_eq_right h2] at hB; exact (mem_sdiff.mp hB).1
      exact hec (mem_sdiff.mp this).1
    · exact hec (hpiv_sub hP.1)
    · by_cases h : x ∈ D ∨ y ∈ D
      · rw [ite_eq_left h, mem_singleton] at hE1; exact hnot_e1_act hE1 h
      · rw [ite_eq_right h] at hE1; exact notMem_empty _ hE1
    · by_cases h : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D
      · rw [ite_eq_left h, mem_singleton] at hE2; subst e
        have hN := (he₂_spec h.1).2.2.2.2.2.2.2.1
        have hv12 : v ∈ ({x₂, y₂} : Finset α) := hN ▸ (G.mem_neighborFinset ..).mpr hve.symm
        simp only [mem_insert, mem_singleton] at hv12
        exact hv12.elim (fun e => hvD (e ▸ h.2.1)) (fun e => hvD (e ▸ h.2.2))
      · rw [ite_eq_right h] at hE2; exact notMem_empty _ hE2
  -- Define `credit v D` for each `v ∈ U`!
  let credit (v : α) (D : Finset α) : Prop :=
    if v = x then x ∈ kept G (earProp D) ∨ (x ∉ D ∧ y ∈ D ∧ e₁ ∈ kept G (earProp D))
    else if v = y then y ∈ kept G (earProp D) ∨ (y ∉ D ∧ x ∈ D ∧ e₁ ∈ kept G (earProp D))
    else v ∈ kept G (earProp D)
  let _ : ∀ v D, Decidable (credit v D) := fun v D => by unfold credit; infer_instance
  -- Decompose `(kept G (earProp D)).card` into `pivots + e₁(both) + e₂(both) + ∑_{v ∈ U} [credit v D]`!
  have hkept_decomp (D : Finset α) (hDU : D ⊆ U) :
      ((pivots G).filter fun q' => 2 ≤ (G.neighborFinset q' ∩ D).card).card +
      (if x ∈ D ∧ y ∈ D then 1 else 0) +
      (if s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D then 1 else 0) +
      (U.filter fun v => credit v D).card ≤ (kept G (earProp D)).card := by
    let P_hit := (pivots G).filter fun q' => 2 ≤ (G.neighborFinset q' ∩ D).card
    let E1_set : Finset α := if x ∈ D ∨ y ∈ D then {e₁} else ∅
    let E2_set : Finset α := if s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D then {e₂} else ∅
    let U_hit := U.filter fun v => v ∈ kept G (earProp D)
    have hsub : P_hit ∪ E1_set ∪ E2_set ∪ U_hit ⊆ kept G (earProp D) := by
      intro w hw
      simp only [mem_union] at hw
      rcases hw with ((hwP | hw1) | hw2) | hwU
      · exact hpiv_in_kept D hDU w (mem_filter.mp hwP).1 (mem_filter.mp hwP).2
      · by_cases h : x ∈ D ∨ y ∈ D
        · simp only [E1_set, ite_eq_left h, mem_singleton] at hw1; subst w; exact he1_in_kept D hDU h
        · simp only [E1_set, ite_eq_right h] at hw1; exact (notMem_empty _ hw1).elim
      · by_cases h : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D
        · simp only [E2_set, ite_eq_left h, mem_singleton] at hw2; subst w; exact he2_in_kept D hDU h.1 h.2.1 h.2.2
        · simp only [E2_set, ite_eq_right h] at hw2; exact (notMem_empty _ hw2).elim
      · exact (mem_filter.mp hwU).2
    have hdisj1 : Disjoint P_hit E1_set := Finset.disjoint_left.mpr fun w hwP hw1 => by
      by_cases h : x ∈ D ∨ y ∈ D
      · simp only [E1_set, ite_eq_left h, mem_singleton] at hw1; subst w
        exact he₁c (hpiv_sub (mem_filter.mp hwP).1)
      · simp only [E1_set, ite_eq_right h] at hw1; exact notMem_empty _ hw1
    have hdisj2 : Disjoint (P_hit ∪ E1_set) E2_set := Finset.disjoint_left.mpr fun w hw hw2 => by
      by_cases h : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D
      · simp only [E2_set, ite_eq_left h, mem_singleton] at hw2; subst w
        rcases mem_union.mp hw with hwP | hw1
        · exact ((mem_lowTri G).mp (he₂_spec h.1).1).1 (hpiv_sub (mem_filter.mp hwP).1)
        · by_cases h1 : x ∈ D ∨ y ∈ D
          · simp only [E1_set, ite_eq_left h1, mem_singleton] at hw1; exact (he₂_spec h.1).2.1 hw1
          · simp only [E1_set, ite_eq_right h1] at hw1; exact notMem_empty _ hw1
      · simp only [E2_set, ite_eq_right h] at hw2; exact notMem_empty _ hw2
    have hdisj3 : Disjoint (P_hit ∪ E1_set ∪ E2_set) U_hit := Finset.disjoint_left.mpr fun w hw hwU => by
      have hw_u := (mem_filter.mp hwU).1
      rcases mem_union.mp hw with hw' | hw2
      · rcases mem_union.mp hw' with hwP | hw1
        · exact (mem_sdiff.mp hw_u).2 (mem_filter.mp hwP).1
        · by_cases h1 : x ∈ D ∨ y ∈ D
          · simp only [E1_set, ite_eq_left h1, mem_singleton] at hw1; subst w
            exact he₁c (mem_sdiff.mp hw_u).1
          · simp only [E1_set, ite_eq_right h1] at hw1; exact notMem_empty _ hw1
      · by_cases h2 : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D
        · simp only [E2_set, ite_eq_left h2, mem_singleton] at hw2; subst w
          exact ((mem_lowTri G).mp (he₂_spec h2.1).1).1 (mem_sdiff.mp hw_u).1
        · simp only [E2_set, ite_eq_right h2] at hw2; exact notMem_empty _ hw2
    have hcard_union : P_hit.card + E1_set.card + E2_set.card + U_hit.card ≤ (kept G (earProp D)).card := by
      have := card_le_card hsub
      rwa [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1] at this
    -- Compare `(if x ∈ D ∧ y ∈ D then 1 else 0) + (U.filter (credit · D)).card` with `E1_set.card + U_hit.card`!
    have hswap_bal : (if x ∈ D ∧ y ∈ D then 1 else 0) + (U.filter fun v => credit v D).card ≤
        E1_set.card + U_hit.card := by
      have hx_swap : x ∉ D ∧ y ∈ D → (U.filter fun v => credit v D) = insert x U_hit ∧ x ∉ U_hit := by
        rintro ⟨hxD, hyD⟩
        have hx_notU : x ∉ U_hit := fun hm =>
          ((hmem_earProp_U D hDU x hxU).mp (mem_filter.mp (mem_filter.mp hm).2).1).2.2 ⟨rfl, hyD, hxD⟩
        refine ⟨?_, hx_notU⟩
        ext v; simp only [mem_filter, mem_insert, U_hit]
        constructor
        · rintro ⟨hvU, hcr⟩
          by_cases hvx : v = x
          · exact Or.inl hvx
          · right; refine ⟨hvU, ?_⟩
            by_cases hvy : v = y
            · subst hvy; simp only [credit, ite_eq_right hvx, ↓reduceIte] at hcr
              exact hcr.resolve_right (fun h => h.1 hyD)
            · simpa [credit, hvx, hvy] using hcr
        · rintro (rfl | ⟨hvU, hvk⟩)
          · exact ⟨hxU, by simp [credit, hxD, hyD, he1_in_kept D hDU (Or.inr hyD)]⟩
          · refine ⟨hvU, ?_⟩
            by_cases hvx : v = x
            · exact (hx_notU (mem_filter.mpr ⟨hvU, hvk⟩ |> fun h => hvx ▸ h)).elim
            · by_cases hvy : v = y
              · subst hvy; simp only [credit, ite_eq_right hxy.ne.symm, ↓reduceIte]; exact Or.inl hvk
              · simp [credit, hvx, hvy, hvk]
      have hy_swap : y ∉ D ∧ x ∈ D → (U.filter fun v => credit v D) = insert y U_hit ∧ y ∉ U_hit := by
        rintro ⟨hyD, hxD⟩
        have hy_notU : y ∉ U_hit := fun hm =>
          ((hmem_earProp_U D hDU y hyU).mp (mem_filter.mp (mem_filter.mp hm).2).1).2.1 ⟨rfl, hxD, hyD⟩
        refine ⟨?_, hy_notU⟩
        ext v; simp only [mem_filter, mem_insert, U_hit]
        constructor
        · rintro ⟨hvU, hcr⟩
          by_cases hvy : v = y
          · exact Or.inl hvy
          · right; refine ⟨hvU, ?_⟩
            by_cases hvx : v = x
            · subst hvx; simp only [credit, ↓reduceIte] at hcr
              exact hcr.resolve_right (fun h => h.1 hxD)
            · simpa [credit, hvx, hvy] using hcr
        · rintro (rfl | ⟨hvU, hvk⟩)
          · exact ⟨hyU, by simp [credit, hxy.ne.symm, hyD, hxD, he1_in_kept D hDU (Or.inl hxD)]⟩
          · refine ⟨hvU, ?_⟩
            by_cases hvx : v = x
            · subst hvx; simp only [credit, ↓reduceIte]; exact Or.inl hvk
            · by_cases hvy : v = y
              · exact (hy_notU (mem_filter.mpr ⟨hvU, hvk⟩ |> fun h => hvy ▸ h)).elim
              · simp [credit, hvx, hvy, hvk]
      by_cases hxD : x ∈ D
      · by_cases hyD : y ∈ D
        · have heq : (U.filter fun v => credit v D) = U_hit := by
            ext v; simp only [mem_filter, U_hit]
            refine and_congr_right fun _ => ?_
            by_cases hvx : v = x
            · subst hvx; simp [credit, hxD]
            · by_cases hvy : v = y
              · subst hvy; simp [credit, hxy.ne.symm, hyD]
              · simp [credit, hvx, hvy]
          rw [heq, ite_eq_left ⟨hxD, hyD⟩]; simp [E1_set, hxD]
        · obtain ⟨heq, hnot⟩ := hy_swap ⟨hyD, hxD⟩
          rw [heq, card_insert_of_notMem hnot, ite_eq_right (fun h => hyD h.2)]
          simp [E1_set, hxD]
      · by_cases hyD : y ∈ D
        · obtain ⟨heq, hnot⟩ := hx_swap ⟨hxD, hyD⟩
          rw [heq, card_insert_of_notMem hnot, ite_eq_right (fun h => hxD h.1)]
          simp [E1_set, hyD]
        · have heq : (U.filter fun v => credit v D) = U_hit := by
            ext v; simp only [mem_filter, U_hit]
            refine and_congr_right fun _ => ?_
            by_cases hvx : v = x
            · subst hvx; simp [credit, hyD]
            · by_cases hvy : v = y
              · subst hvy; simp [credit, hxy.ne.symm, hxD]
              · simp [credit, hvx, hvy]
          rw [heq, ite_eq_right (fun h => hxD h.1)]; simp [E1_set, hxD, hyD]
    have hE2_card : E2_set.card = if s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D then 1 else 0 := by
      by_cases h : s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D
      · simp [E2_set, h]
      · simp [E2_set, h]
    dsimp only [P_hit] at hcard_union
    omega
  -- Sum over `draws := U.powersetCard s.r`!
  let draws := U.powersetCard s.r
  have hdraws_card : draws.card = chooseF n s.r := by
    rw [card_powersetCard, hU_card, chooseF_eq]
  have hupper : ∑ D ∈ draws, (kept G (earProp D)).card ≤ draws.card * (s.h / 2) := by
    calc ∑ D ∈ draws, (kept G (earProp D)).card
        ≤ ∑ _D ∈ draws, (s.h / 2) := Finset.sum_le_sum fun D _ => by
          have := hno_feas (kept G (earProp D)) (kept_feasible G (earProp D))
          omega
      _ = draws.card * (s.h / 2) := by simp
  -- Evaluate the bonus sums over `draws`:
  have hpiv_sum : ∑ D ∈ draws, ((pivots G).filter fun q' => 2 ≤ (G.neighborFinset q' ∩ D).card).card =
      p * pickF n s.r := by
    have hswap : ∀ D ∈ draws, ((pivots G).filter fun q' => 2 ≤ (G.neighborFinset q' ∩ D).card).card =
        ∑ q' ∈ pivots G, if 2 ≤ (G.neighborFinset q' ∩ D).card then 1 else 0 := fun _ _ => card_filter ..
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    calc ∑ q' ∈ pivots G, ∑ D ∈ draws, (if 2 ≤ (G.neighborFinset q' ∩ D).card then 1 else 0)
        = ∑ _q' ∈ pivots G, pickF n s.r := Finset.sum_congr rfl fun q' hq' => by
          rw [← card_filter]
          obtain ⟨hNqU, hNq3⟩ := hpiv_NU q' hq'
          have h0 := card_powersetCard_disj (r := s.r) hNqU
          have h1 := card_powersetCard_one (r := s.r) hNqU
          have hpart : (draws.filter fun D => 2 ≤ (G.neighborFinset q' ∩ D).card).card +
              (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 0).card +
              (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 1).card = draws.card := by
            have hc1 : (draws.filter fun D => 2 ≤ (G.neighborFinset q' ∩ D).card).card +
                (draws.filter fun D => ¬ 2 ≤ (G.neighborFinset q' ∩ D).card).card = draws.card :=
              card_filter_add_card_filter_not ..
            have hlt2 : (draws.filter fun D => ¬ 2 ≤ (G.neighborFinset q' ∩ D).card) =
                (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 0) ∪
                (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 1) := by
              ext D; simp only [mem_filter, mem_union]; constructor
              · rintro ⟨hD, hlt⟩; have : (G.neighborFinset q' ∩ D).card = 0 ∨ (G.neighborFinset q' ∩ D).card = 1 := by omega
                exact this.elim (fun h => Or.inl ⟨hD, h⟩) (fun h => Or.inr ⟨hD, h⟩)
              · rintro (⟨hD, h0⟩ | ⟨hD, h1⟩) <;> exact ⟨hD, by omega⟩
            have hd01 : Disjoint (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 0)
                (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 1) :=
              Finset.disjoint_left.mpr fun D h0 h1 => by
                have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
            rw [hlt2, card_union_of_disjoint hd01] at hc1; omega
          have h0' : (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 0).card = (n - 3).choose s.r := by
            have hEq : (draws.filter fun D => (G.neighborFinset q' ∩ D).card = 0) =
                (draws.filter fun D => G.neighborFinset q' ∩ D = ∅) := by
              ext D; simp [card_eq_zero]
            rw [hEq, h0, card_sdiff_of_subset hNqU, hU_card, hNq3]
          rw [h0', h1, card_sdiff_of_subset hNqU, hU_card, hNq3, hdraws_card, chooseF_eq] at hpart
          unfold pickF; rw [chooseF_eq, chooseF_eq]
          by_cases hr0 : s.r = 0
          · rw [hr0] at hpart ⊢; simp at hpart ⊢; omega
          · rw [ite_eq_right hr0] at hpart ⊢; rw [chooseF_eq]; omega
      _ = p * pickF n s.r := by rw [Finset.sum_const, smul_eq_mul, hpiv_card]
  have he1_sum : ∑ D ∈ draws, (if x ∈ D ∧ y ∈ D then (1 : ℕ) else 0) =
      if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2) := by
    rw [← card_filter, card_powersetCard_pair_mem hxU hyU hxy.ne, hU_card]
    by_cases hr2 : s.r < 2 <;> simp [hr2, chooseF_eq]
  have he2_sum : ∑ D ∈ draws, (if s.many = true ∧ x₂ ∈ D ∧ y₂ ∈ D then (1 : ℕ) else 0) =
      if s.many = true then (if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2)) else 0 := by
    by_cases hm : s.many = true
    · simp only [hm, true_and, ↓reduceIte, ← card_filter]
      have hspec := he₂_spec hm
      rw [card_powersetCard_pair_mem hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2.2.1.ne, hU_card]
      by_cases hr2 : s.r < 2 <;> simp [hr2, chooseF_eq]
    · simp [hm]
  -- Credit count per vertex `v ∈ U`:
  let creditCnt (v : α) : ℕ := (draws.filter fun D => credit v D).card
  have hsum_main : p * pickF n s.r + (if s.many then 2 else 1) *
      (if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2)) +
      ∑ v ∈ U, creditCnt v ≤ chooseF n s.r * (s.h / 2) := by
    have h1 := Finset.sum_le_sum (s := draws) fun D hD => hkept_decomp D (mem_powersetCard.mp hD).1
    simp only [Finset.sum_add_distrib] at h1
    rw [hpiv_sum, he1_sum, he2_sum] at h1
    have hswapU : ∑ D ∈ draws, (U.filter fun v => credit v D).card = ∑ v ∈ U, creditCnt v := by
      calc ∑ D ∈ draws, (U.filter fun v => credit v D).card
          = ∑ D ∈ draws, ∑ v ∈ U, (if credit v D then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ v ∈ U, ∑ D ∈ draws, (if credit v D then 1 else 0) := Finset.sum_comm
        _ = ∑ v ∈ U, creditCnt v := Finset.sum_congr rfl fun _ _ => (card_filter ..).symm
    rw [hswapU] at h1
    have h2 : ∑ D ∈ draws, (kept G (earProp D)).card ≤ chooseF n s.r * (s.h / 2) :=
      hdraws_card ▸ hupper
    have hcomb := h1.trans h2
    by_cases hm : s.many = true
    · simp only [hm, ↓reduceIte] at hcomb ⊢; omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hcomb ⊢; omega
  -- Per-vertex structural invariants & flow variables on `U`:
  let N_U (v : α) : Finset α := G.neighborFinset v ∩ U
  let P_v (v : α) : Finset α := (pivots G).filter (G.Adj v)
  let vb (v : α) : ℕ := ((lowTri G).filter (G.Adj v)).card
  let vu (v : α) : ℕ := ((N_U v).filter fun w => w = x ∨ w = y).card
  let vep (v : α) : ℤ := if v = x ∨ v = y then 1 else 0
  let vextra (v : α) : ℤ := if ¬ (v = x ∨ v = y) ∧ 1 ≤ vb v then 1 else 0
  let vj (v : α) : ℕ := (P_v v).card
  let vweak (v : α) : ℤ :=
    if ¬ (v = x ∨ v = y) ∧ vb v = 0 ∧ vj v = 1 ∧
      ∃ q' ∈ P_v v, (N_U v ∩ G.neighborFinset q').card = 1 then 1 else 0
  let vaF (v : α) : ℤ :=
    if v = x ∨ v = y then Int.ofNat ((N_U v).card - 1) else -Int.ofNat (vu v)
  let vallow (v : α) : ℕ :=
    if (v = x ∨ v = y) ∧ vb v = 1 ∧ G.numTrianglesAtVertex v + 1 ≤ (coreNeighbors G v).card then 1 else 0
  let _ : ∀ a v, Decidable (isExcFor G a v) := fun _ _ => Classical.propDecidable _
  -- Reusable overlap helpers from `ind_pivot_overlap_slots`:
  have hpiv_ov_ge1 (q' : α) (hq' : q' ∈ pivots G) (v : α) (hvq' : G.Adj v q') :
      1 ≤ (N_U v ∩ G.neighborFinset q').card := by
    have hqt2 := hE.ge_two q' (hpiv_sub hq')
    have hov := ind_pivot_overlap_slots G hq' (hpiv_NU q' hq').1 (by omega)
    have h0 := congrArg (fun t => t.1) hov; dsimp only at h0
    rw [ite_eq_right (by omega : G.numTrianglesAtVertex q' ≠ 1)] at h0
    by_contra! hlt
    have hv_in : v ∈ (G.neighborFinset q').filter fun w => ((G.neighborFinset w ∩ U) ∩ G.neighborFinset q').card = 0 :=
      mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm, by change (N_U v ∩ G.neighborFinset q').card = 0; omega⟩
    have hpos : 0 < ((G.neighborFinset q').filter fun w => ((G.neighborFinset w ∩ U) ∩ G.neighborFinset q').card = 0).card :=
      card_pos.mpr ⟨v, hv_in⟩
    rw [h0] at hpos; split_ifs at hpos <;> exact Nat.lt_irrefl 0 hpos
  have hpiv_ov_t3 (q' : α) (hq' : q' ∈ pivots G) (v : α) (hvq' : G.Adj v q') (ht3 : G.numTrianglesAtVertex q' = 3) :
      (N_U v ∩ G.neighborFinset q').card = 2 := by
    have hov := ind_pivot_overlap_slots G hq' (hpiv_NU q' hq').1 (by omega)
    have h0 := congrArg (fun t => t.1) hov; dsimp only at h0
    have h1 := congrArg (fun t => t.2.1) hov; dsimp only at h1
    rw [ht3] at h0 h1; simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h0 h1
    have hle2 : (N_U v ∩ G.neighborFinset q').card ≤ 2 := by
      have hsub : N_U v ∩ G.neighborFinset q' ⊆ (G.neighborFinset q').erase v := fun w hw =>
        mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm, (mem_inter.mp hw).2⟩
      have := card_le_card hsub
      rwa [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm), (hpiv_NU q' hq').2] at this
    by_contra hne2
    have h01 : (N_U v ∩ G.neighborFinset q').card = 0 ∨ (N_U v ∩ G.neighborFinset q').card = 1 := by omega
    rcases h01 with hc0 | hc1
    · have hpos : 0 < ((G.neighborFinset q').filter fun w => ((G.neighborFinset w ∩ U) ∩ G.neighborFinset q').card = 0).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm, hc0⟩⟩
      rw [h0] at hpos; exact Nat.not_lt_zero _ hpos
    · have hpos : 0 < ((G.neighborFinset q').filter fun w => ((G.neighborFinset w ∩ U) ∩ G.neighborFinset q').card = 1).card :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm, hc1⟩⟩
      rw [h1] at hpos; exact Nat.not_lt_zero _ hpos
  have hpiv_ov1_card (q' : α) (hq' : q' ∈ pivots G) (ht2 : G.numTrianglesAtVertex q' = 2) :
      ((G.neighborFinset q').filter fun w => (N_U w ∩ G.neighborFinset q').card = 1).card = 2 := by
    have hov := ind_pivot_overlap_slots G hq' (hpiv_NU q' hq').1 (by omega)
    have h1 := congrArg (fun t => t.2.1) hov; dsimp only at h1
    rw [ht2] at h1; simpa [N_U] using h1
  let vexc (v : α) : ℤ :=
    if useExc = true then
      if v = x ∨ v = y then -Int.ofNat (vallow v)
      else if vb v = 0 ∧ vj v = 0 ∧ vu v = 1 ∧ (isExcFor G x v ∨ isExcFor G y v) then 1 else 0
    else 0
  let vc (v : α) : ℤ := if ¬ (v = x ∨ v = y) ∧ vu v = 2 then 1 else 0
  -- Global flow sums over `U`:
  have hsum_aF : ∑ v ∈ U, vaF v = 0 := by
    have hsplit_xy (w : α) (hw : w ∈ ({x, y} : Finset α)) :
        (N_U w).card - 1 = ((U \ {x, y}).filter (G.Adj w)).card := by
      have hsub : (U \ {x, y}).filter (G.Adj w) = (N_U w).erase (if w = x then y else x) := by
        ext z; simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton, not_or, mem_erase, N_U,
          mem_inter, G.mem_neighborFinset]
        rcases mem_insert.mp hw with rfl | hwy
        · simp only [↓reduceIte]
          exact ⟨fun ⟨⟨hzU, _, hzy⟩, hxz⟩ => ⟨hzy, hxz, hzU⟩,
            fun ⟨hzy, hxz, hzU⟩ => ⟨⟨hzU, hxz.ne.symm, hzy⟩, hxz⟩⟩
        · rw [mem_singleton.mp hwy]; simp only [hxy.ne.symm, ↓reduceIte]
          exact ⟨fun ⟨⟨hzU, hzx, _⟩, hyz⟩ => ⟨hzx, hyz, hzU⟩,
            fun ⟨hzx, hyz, hzU⟩ => ⟨⟨hzU, hzx, hyz.ne.symm⟩, hyz⟩⟩
      have hoth_mem : (if w = x then y else x) ∈ N_U w := by
        rcases mem_insert.mp hw with rfl | hwy
        · simp [N_U, hyU, hxy]
        · rw [mem_singleton.mp hwy]; simp [N_U, hxy.ne.symm, hxU, hxy.symm]
      rw [hsub, card_erase_of_mem hoth_mem]
    have hsum_pos : ((N_U x).card - 1) + ((N_U y).card - 1) = ∑ v ∈ U \ {x, y}, vu v := by
      rw [hsplit_xy x (by simp), hsplit_xy y (by simp), card_filter, card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v hv
      have hvu_eq : vu v = (if G.Adj x v then 1 else 0) + (if G.Adj y v then 1 else 0) := by
        have hf : (N_U v).filter (fun w => w = x ∨ w = y) =
            (if G.Adj x v then {x} else ∅) ∪ (if G.Adj y v then {y} else ∅) := by
          ext w; simp only [mem_filter, N_U, mem_inter, G.mem_neighborFinset, mem_union]
          by_cases h1 : G.Adj x v <;> by_cases h2 : G.Adj y v
          · simp only [h1, h2, ↓reduceIte, mem_singleton]
            constructor
            · exact fun ⟨_, h⟩ => h
            · rintro (rfl | rfl)
              · exact ⟨⟨h1.symm, hxU⟩, Or.inl rfl⟩
              · exact ⟨⟨h2.symm, hyU⟩, Or.inr rfl⟩
          · simp only [h1, h2, ↓reduceIte, mem_singleton, notMem_empty, or_false]
            constructor
            · exact fun ⟨⟨hvw, _⟩, h⟩ => h.resolve_right (fun e => h2 (e ▸ hvw).symm)
            · rintro rfl; exact ⟨⟨h1.symm, hxU⟩, Or.inl rfl⟩
          · simp only [h1, h2, ↓reduceIte, mem_singleton, notMem_empty, false_or]
            constructor
            · exact fun ⟨⟨hvw, _⟩, h⟩ => h.resolve_left (fun e => h1 (e ▸ hvw).symm)
            · rintro rfl; exact ⟨⟨h2.symm, hyU⟩, Or.inr rfl⟩
          · simp only [h1, h2, ↓reduceIte, notMem_empty, or_false, iff_false, not_and]
            rintro ⟨hvw, _⟩ (rfl | rfl); exact h1 hvw.symm; exact h2 hvw.symm
        change ((N_U v).filter (fun w => w = x ∨ w = y)).card = _
        rw [hf, card_union_of_disjoint]
        · by_cases h1 : G.Adj x v <;> by_cases h2 : G.Adj y v <;> simp [h1, h2]
        · by_cases h1 : G.Adj x v <;> by_cases h2 : G.Adj y v <;> simp [h1, h2, hxy.ne]
      exact hvu_eq.symm
    have hsub_xy : ({x, y} : Finset α) ⊆ U := by simp [insert_subset_iff, hxU, hyU]
    rw [← Finset.sum_sdiff hsub_xy]
    have h1 : ∑ v ∈ ({x, y} : Finset α), vaF v = Int.ofNat (((N_U x).card - 1) + ((N_U y).card - 1)) := by
      rw [Finset.sum_pair hxy.ne]; simp [vaF]
    have h2 : ∑ v ∈ U \ {x, y}, vaF v = -Int.ofNat (∑ v ∈ U \ {x, y}, vu v) := by
      have : ∀ v ∈ U \ {x, y}, vaF v = -Int.ofNat (vu v) := fun v hv => by
        have hnot := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton, not_or] at hnot
        simp [vaF, hnot.1, hnot.2]
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
      simp [Int.ofNat_eq_natCast]
    rw [h1, h2, hsum_pos]; omega
  have hsum_j : ∑ v ∈ U, Int.ofNat (vj v) = Int.ofNat (3 * p) := by
    have hnat : ∑ v ∈ U, vj v = 3 * p := by
      calc ∑ v ∈ U, ((pivots G).filter (G.Adj v)).card
          = ∑ v ∈ U, ∑ q' ∈ pivots G, (if G.Adj v q' then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => card_filter ..
        _ = ∑ q' ∈ pivots G, ∑ v ∈ U, (if G.Adj v q' then 1 else 0) := Finset.sum_comm
        _ = ∑ q' ∈ pivots G, (G.neighborFinset q').card := Finset.sum_congr rfl fun q' hq' => by
            rw [← card_filter]
            congr 1; ext v; simp only [mem_filter, G.mem_neighborFinset]
            exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(hpiv_NU q' hq').1 ((G.mem_neighborFinset ..).mpr h), h.symm⟩⟩
        _ = ∑ _q' ∈ pivots G, 3 := Finset.sum_congr rfl fun q' hq' => (hpiv_NU q' hq').2
        _ = 3 * p := by rw [Finset.sum_const, smul_eq_mul, hpiv_card, mul_comm]
    rw [← hnat]; simp [Int.ofNat_eq_natCast]
  have hsum_w : ∑ v ∈ U, vweak v ≤ if has2 then 2 else 0 := by
    have hnat : (U.filter fun v => vweak v = 1).card ≤ if has2 then 2 else 0 := by
      by_cases h2 : ∃ q₂ ∈ pivots G, G.numTrianglesAtVertex q₂ = 2
      · obtain ⟨q₂, hq₂, htq₂⟩ := h2
        have hhas2 : has2 = true := by
          simp only [has2, List.contains_eq_mem, decide_eq_true_eq]
          exact hpiv_list.2.2 2 (mem_image.mpr ⟨q₂, hq₂, htq₂⟩)
        rw [ite_eq_left hhas2]
        have hsub : (U.filter fun v => vweak v = 1) ⊆
            (G.neighborFinset q₂).filter fun v => (N_U v ∩ G.neighborFinset q₂).card = 1 := by
          intro v hv
          obtain ⟨hvU, hvw⟩ := mem_filter.mp hv
          have hcond : ¬ (v = x ∨ v = y) ∧ vb v = 0 ∧ vj v = 1 ∧
              ∃ q' ∈ P_v v, (N_U v ∩ G.neighborFinset q').card = 1 := by
            by_contra hc; simp only [vweak, ite_eq_right hc] at hvw; omega
          obtain ⟨_, _, _, q', hq'Pv, hov1⟩ := hcond
          have hq'P := (mem_filter.mp hq'Pv).1; have hvq' := (mem_filter.mp hq'Pv).2
          have hqq2 : q' = q₂ := by
            rcases hpiv_in23 q' hq'P with ht2 | ht3
            · exact hE.inj_counts (hpiv_sub hq'P) (hpiv_sub hq₂) (ht2.trans htq₂.symm)
            · have := hpiv_ov_t3 q' hq'P v hvq' ht3; omega
          subst q'
          exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hvq'.symm, hov1⟩
        exact (card_le_card hsub).trans (hpiv_ov1_card q₂ hq₂ htq₂).le
      · push Not at h2
        have hno2 : has2 = false := by
          by_contra h
          have hmem : 2 ∈ s.pivots := by simpa [has2] using h
          obtain ⟨q₂, hq₂, htq₂⟩ := mem_image.mp (hpiv_list.2.1 2 hmem)
          exact h2 q₂ hq₂ htq₂
        rw [ite_eq_right (by simp [hno2])]
        apply Nat.le_of_eq; apply card_eq_zero.mpr; rw [filter_eq_empty_iff]; intro v _ hvw
        have hcond : ¬ (v = x ∨ v = y) ∧ vb v = 0 ∧ vj v = 1 ∧
            ∃ q' ∈ P_v v, (N_U v ∩ G.neighborFinset q').card = 1 := by
          by_contra hc; simp only [vweak, ite_eq_right hc] at hvw; omega
        obtain ⟨_, _, _, q', hq'Pv, hov1⟩ := hcond
        have hq'P := (mem_filter.mp hq'Pv).1; have hvq' := (mem_filter.mp hq'Pv).2
        have ht3 : G.numTrianglesAtVertex q' = 3 := (hpiv_in23 q' hq'P).resolve_left (h2 q' hq'P)
        have := hpiv_ov_t3 q' hq'P v hvq' ht3; omega
    have hsum_eq : ∑ v ∈ U, vweak v = Int.ofNat (U.filter fun v => vweak v = 1).card := by
      rw [card_filter]; simp only [Int.ofNat_eq_natCast, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro v _
      have hv : vweak v = 0 ∨ vweak v = 1 := by
        simp only [vweak]; split_ifs <;> simp
      rcases hv with hv | hv <;> simp [hv]
    rw [hsum_eq]
    by_cases h : has2 = true <;> simp [h] at hnat ⊢ <;> omega
  have hsum_ep : ∑ v ∈ U, vep v = 2 := by
    have hsub : ({x, y} : Finset α) ⊆ U := by simp [insert_subset_iff, hxU, hyU]
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hxy.ne]
    have h0 : ∑ v ∈ U \ {x, y}, vep v = 0 := Finset.sum_eq_zero fun v hv => by
      have := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton, not_or] at this
      simp [vep, this.1, this.2]
    rw [h0]; simp [vep]
  have hsum_extra : (if s.many then (1 : ℤ) else 0) ≤ ∑ v ∈ U, vextra v := by
    by_cases hm : s.many = true
    · rw [ite_eq_left hm]
      obtain ⟨he₂L, _, hx₂U, hy₂U, he₂x, he₂y, _, _, hnot⟩ := he₂_spec hm
      have hex_z : ∃ z ∈ U, vextra z = 1 := by
        rcases hnot with hnx | hny
        · simp only [mem_insert, mem_singleton, not_or] at hnx
          refine ⟨x₂, hx₂U, ite_eq_left ⟨not_or.mpr hnx, card_pos.mpr ⟨e₂, mem_filter.mpr ⟨he₂L, he₂x.symm⟩⟩⟩⟩
        · simp only [mem_insert, mem_singleton, not_or] at hny
          refine ⟨y₂, hy₂U, ite_eq_left ⟨not_or.mpr hny, card_pos.mpr ⟨e₂, mem_filter.mpr ⟨he₂L, he₂y.symm⟩⟩⟩⟩
      obtain ⟨z, hzU, hzv⟩ := hex_z
      have hnn : ∀ v ∈ U, (0 : ℤ) ≤ vextra v := fun v _ => by dsimp [vextra]; split_ifs <;> omega
      calc (1 : ℤ) = vextra z := hzv.symm
        _ ≤ ∑ v ∈ U, vextra v := Finset.single_le_sum hnn hzU
    · rw [ite_eq_right hm]
      exact Finset.sum_nonneg fun v _ => by dsimp [vextra]; split_ifs <;> omega
  have hsum_exc : ∑ v ∈ U, vexc v ≤ 0 := by
    by_cases hu : useExc = true
    · have hq0_raw : coreNeighbors G x ∩ coreNeighbors G y = ∅ := by
        have hq0 : s.q = 0 := by simp [useExc] at hu; exact hu.1
        rw [hq0] at hq
        exact card_eq_zero.mp (by omega)
      have hlow_f : s.low = false := by simp [useExc] at hu; exact hu.2
      have hnot_low_x : ¬ (G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) := fun h => by
        rw [hlow] at hlow_f; exact Bool.noConfusion ((decide_eq_true (Or.inl h)).symm.trans hlow_f)
      have hnot_low_y : ¬ (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1) := fun h => by
        rw [hlow] at hlow_f; exact Bool.noConfusion ((decide_eq_true (Or.inr h)).symm.trans hlow_f)
      let Ex := (U \ {x, y}).filter fun v => vb v = 0 ∧ vj v = 0 ∧ vu v = 1 ∧ isExcFor G x v
      let Ey := (U \ {x, y}).filter fun v => vb v = 0 ∧ vj v = 0 ∧ vu v = 1 ∧ isExcFor G y v
      have hEx_le : Ex.card ≤ vallow x := by
        have h := ear_q0_exc_endpoint G hE hx hy hxy hq0_raw hnot_low_x (S := Ex) (fun v hv => by
          obtain ⟨hvs, _, _, _, hev⟩ := mem_filter.mp hv
          have hvU := (mem_sdiff.mp hvs).1
          have hne := (mem_sdiff.mp hvs).2; simp only [mem_insert, mem_singleton, not_or] at hne
          exact ⟨(mem_sdiff.mp hvU).1, hne.1, hne.2, hev⟩)
        simpa [vallow, vb] using h
      have hEy_le : Ey.card ≤ vallow y := by
        have h := ear_q0_exc_endpoint G hE hy hx hxy.symm (by rw [Finset.inter_comm]; exact hq0_raw) hnot_low_y (S := Ey) (fun v hv => by
          obtain ⟨hvs, _, _, _, hev⟩ := mem_filter.mp hv
          have hvU := (mem_sdiff.mp hvs).1
          have hne := (mem_sdiff.mp hvs).2; simp only [mem_insert, mem_singleton, not_or] at hne
          exact ⟨(mem_sdiff.mp hvU).1, hne.2, hne.1, hev⟩)
        simpa [vallow, vb] using h
      have hsub_xy : ({x, y} : Finset α) ⊆ U := by simp [insert_subset_iff, hxU, hyU]
      rw [← Finset.sum_sdiff hsub_xy, Finset.sum_pair hxy.ne]
      have hpos_sum : ∑ v ∈ U \ {x, y}, vexc v =
          Int.ofNat ((U \ {x, y}).filter fun v => vb v = 0 ∧ vj v = 0 ∧ vu v = 1 ∧
            (isExcFor G x v ∨ isExcFor G y v)).card := by
        rw [card_filter]; simp only [Int.ofNat_eq_natCast, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro v hv
        have hne := (mem_sdiff.mp hv).2; simp only [mem_insert, mem_singleton, not_or] at hne
        simp [vexc, hu, hne.1, hne.2]
      have hsub_un : ((U \ {x, y}).filter fun v => vb v = 0 ∧ vj v = 0 ∧ vu v = 1 ∧
          (isExcFor G x v ∨ isExcFor G y v)) ⊆ Ex ∪ Ey := by
        intro v hv
        obtain ⟨hvs, h1, h2, h3, h4 | h4⟩ := mem_filter.mp hv
        · exact mem_union_left _ (mem_filter.mpr ⟨hvs, h1, h2, h3, h4⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hvs, h1, h2, h3, h4⟩)
      have hcard_le : ((U \ {x, y}).filter fun v => vb v = 0 ∧ vj v = 0 ∧ vu v = 1 ∧
          (isExcFor G x v ∨ isExcFor G y v)).card ≤ vallow x + vallow y :=
        (card_le_card hsub_un).trans ((card_union_le Ex Ey).trans (Nat.add_le_add hEx_le hEy_le))
      rw [hpos_sum]
      simp only [vexc, hu, ↓reduceIte, true_or, or_true]
      have hcard_i : Int.ofNat ((U \ {x, y}).filter fun v => vb v = 0 ∧ vj v = 0 ∧ vu v = 1 ∧
          (isExcFor G x v ∨ isExcFor G y v)).card ≤ Int.ofNat (vallow x + vallow y) := Int.ofNat_le.mpr hcard_le
      simp only [Int.ofNat_eq_natCast, Nat.cast_add] at hcard_i ⊢; omega
    · have h0 : ∑ v ∈ U, vexc v = 0 := Finset.sum_eq_zero fun v _ => by simp [vexc, hu]
      rw [h0]
  have hsum_c : s.q ≤ 2 → ∑ v ∈ U, vc v ≤ Int.ofNat s.q := by
    intro hq2
    have hq_raw : (coreNeighbors G x ∩ coreNeighbors G y).card = s.q := by omega
    have hsub : (U.filter fun v => ¬ (v = x ∨ v = y) ∧ vu v = 2) ⊆
        coreNeighbors G x ∩ coreNeighbors G y := by
      intro v hv
      obtain ⟨hvU, _, hvu2⟩ := mem_filter.mp hv
      have hsub2 : ((N_U v).filter fun w => w = x ∨ w = y) ⊆ {x, y} := fun w hw => by
        rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
      have heq2 : ((N_U v).filter fun w => w = x ∨ w = y) = {x, y} :=
        eq_of_subset_of_card_le hsub2 (by rw [card_pair hxy.ne]; exact hvu2.ge)
      have hvx : G.Adj v x := by
        have hxm : x ∈ (N_U v).filter fun w => w = x ∨ w = y := heq2.symm ▸ (by simp)
        exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hxm).1).1
      have hvy : G.Adj v y := by
        have hym : y ∈ (N_U v).filter fun w => w = x ∨ w = y := heq2.symm ▸ (by simp)
        exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hym).1).1
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hvU).1, hvx.symm⟩,
        mem_filter.mpr ⟨(mem_sdiff.mp hvU).1, hvy.symm⟩⟩
    have hcard_c : (U.filter fun v => ¬ (v = x ∨ v = y) ∧ vu v = 2).card ≤ s.q :=
      (card_le_card hsub).trans hq_raw.le
    have hsum_eq : ∑ v ∈ U, vc v = Int.ofNat (U.filter fun v => ¬ (v = x ∨ v = y) ∧ vu v = 2).card := by
      rw [card_filter]; simp only [Int.ofNat_eq_natCast, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro v _; dsimp only [vc]; split_ifs <;> simp
    rw [hsum_eq]; exact Int.ofNat_le.mpr hcard_c
  -- Total flow sum bound: `∑ v ∈ U, earFlowVal cert.prices ... ≤ earChargeSum cert.prices s.goal`!
  have hflow_le : ∑ v ∈ U, earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
      (vep v) (vextra v) (vexc v) (vc v) ≤ earChargeSum cert.prices s.goal := by
    have hdot : earChargeSum cert.prices s.goal =
        cert.prices.getD 0 0 * 0 + cert.prices.getD 1 0 * Int.ofNat (3 * p) +
        cert.prices.getD 2 0 * (if has2 then 2 else 0) + cert.prices.getD 3 0 * 2 +
        cert.prices.getD 4 0 * (if s.many then 1 else 0) + cert.prices.getD 5 0 * 0 +
        cert.prices.getD 6 0 * (if s.q ≤ 2 then Int.ofNat s.q else 0) := by
      unfold earChargeSum EarSpec.goal
      simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, p, has2]
      ring
    rw [hdot]
    simp only [earFlowVal, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_aF, hsum_j, hsum_ep]
    have ht2 : cert.prices.getD 2 0 * ∑ v ∈ U, vweak v ≤ cert.prices.getD 2 0 * (if has2 then 2 else 0) :=
      mul_le_mul_of_nonneg_left hsum_w hp2_nn
    have ht4 : cert.prices.getD 4 0 * ∑ v ∈ U, vextra v ≤ cert.prices.getD 4 0 * (if s.many then 1 else 0) :=
      mul_le_mul_of_nonpos_left hsum_extra hp4_np
    have ht5 : cert.prices.getD 5 0 * ∑ v ∈ U, vexc v ≤ cert.prices.getD 5 0 * 0 := by
      have hp5_u : (if useExc = true then decide (0 ≤ cert.prices.getD 5 0) else cert.prices.getD 5 0 == 0) = true := hp5_sign
      by_cases hu : useExc = true
      · rw [ite_eq_left hu, decide_eq_true_eq] at hp5_u
        exact mul_le_mul_of_nonneg_left hsum_exc hp5_u
      · rw [ite_eq_right hu, beq_iff_eq] at hp5_u
        rw [hp5_u]; simp
    have ht6 : cert.prices.getD 6 0 * ∑ v ∈ U, vc v ≤
        cert.prices.getD 6 0 * (if s.q ≤ 2 then Int.ofNat s.q else 0) := by
      have hp6_u : (if s.q ≤ 2 then decide (0 ≤ cert.prices.getD 6 0) else cert.prices.getD 6 0 == 0) = true := hp6_sign
      by_cases hq2 : s.q ≤ 2
      · rw [ite_eq_left hq2] at hp6_u; rw [decide_eq_true_eq] at hp6_u
        rw [ite_eq_left hq2]; exact mul_le_mul_of_nonneg_left (hsum_c hq2) hp6_u
      · rw [ite_eq_right hq2] at hp6_u; rw [beq_iff_eq] at hp6_u
        rw [ite_eq_right hq2, hp6_u]; simp
    linarith
  -- Match `U` against `cert.ranks` using `expectedRanks_matching`!
  obtain ⟨vs, hvs_nd, hvs_set, hvs_f2⟩ := expectedRanks_matching
    (hE.inj_counts.mono fun v hv => (mem_sdiff.mp hv).1) hU_card
    (fun v hv => hE.ge_two v (mem_sdiff.mp hv).1)
    (fun v hv hmem => by
      obtain ⟨q', hq'P, hq't⟩ := mem_image.mp (hpiv_list.2.1 _ hmem)
      exact (mem_sdiff.mp hv).2 ((hE.inj_counts (mem_sdiff.mp hv).1 (hpiv_sub hq'P) hq't.symm) ▸ hq'P))
  rw [← hranks_eq, List.forall₂_map_left_iff] at hvs_f2
  -- Helper: credit lower bound for each `v ∈ U`!
  -- First, for any `v ∈ U`, `v` is NOT drawn in `D` -> `v ∈ (U.erase v).powersetCard s.r`!
  have hcredit_supported_full (v : α) (hvU : v ∈ U) (hb1 : 1 ≤ vb v)
      (hcond : 1 ≤ vj v ∨ 2 ≤ vb v) :
      chooseF (n - 1) s.r ≤ creditCnt v := by
    have hsub : (U.erase v).powersetCard s.r ⊆ draws.filter (fun D => credit v D) := by
      intro D hD
      obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hD
      have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
      have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU, hDr⟩, ?_⟩
      -- If `v ∈ {x, y}` and partner is in `D`, credit holds via `e₁`!
      by_cases hvx_sw : v = x ∧ y ∈ D
      · rcases hvx_sw with ⟨hvx, hyD⟩; rw [hvx] at hvD ⊢; simp [credit, hvD, hyD, he1_in_kept D hDU (Or.inr hyD)]
      by_cases hvy_sw : v = y ∧ x ∈ D
      · rcases hvy_sw with ⟨hvy, hxD⟩; rw [hvy] at hvD ⊢; simp [credit, hxy.ne.symm, hvD, hxD, he1_in_kept D hDU (Or.inl hxD)]
      -- Otherwise `v ∈ earProp D` AND every `e ∈ (lowTri G).filter (G.Adj v)` is outside `earProp D`!
      have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
        ⟨hvD, fun h => hvy_sw ⟨h.1, h.2.1⟩, fun h => hvx_sw ⟨h.1, h.2.1⟩⟩
      have hear_out : ∀ e ∈ (lowTri G).filter (G.Adj v), e ∉ earProp D := fun e he => by
        obtain ⟨heL, hve⟩ := mem_filter.mp he
        exact hear_outside_of_notMem D hDU hvU hvD heL hve fun heq hxyD => by
          subst e
          have hvxy : v ∈ ({x, y} : Finset α) := hNe₁ ▸ (G.mem_neighborFinset ..).mpr hve.symm
          simp only [mem_insert, mem_singleton] at hvxy
          rcases hvxy with rfl | rfl
          · exact hxyD.elim hvD (fun hyD => hvx_sw ⟨rfl, hyD⟩)
          · exact hxyD.elim (fun hxD => hvy_sw ⟨rfl, hxD⟩) hvD
      have hkept : v ∈ kept G (earProp D) := by
        rcases hcond with hj1 | hb2
        · obtain ⟨e, he⟩ := card_pos.mp (show 0 < vb v by omega)
          obtain ⟨q', hq'Pv⟩ := card_pos.mp (show 0 < vj v by omega)
          have heL := (mem_filter.mp he).1; have hve := (mem_filter.mp he).2
          have hq'P := (mem_filter.mp hq'Pv).1; have hvq' := (mem_filter.mp hq'Pv).2
          have heq' : e ≠ q' := fun h => ((mem_lowTri G).mp heL).1 (h ▸ hpiv_sub hq'P)
          by_cases hq_in : q' ∈ earProp D
          · have h2D := (hpiv_kept D hDU q' hq'P).mp hq_in
            have hv_nb : v ∈ G.neighborFinset q' := (G.mem_neighborFinset ..).mpr hvq'.symm
            have hov_pos : 0 < (N_U v ∩ G.neighborFinset q').card := hpiv_ov_ge1 q' hq'P v hvq'
            obtain ⟨w, hw⟩ := card_pos.mp hov_pos
            have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1
            have hq'w := (G.mem_neighborFinset ..).mp (mem_inter.mp hw).2
            have hwD : w ∈ D := by
              by_contra hwD
              have hsub1 : G.neighborFinset q' ∩ D ⊆ (G.neighborFinset q').erase v \ {w} := fun z hz => by
                obtain ⟨hzq, hzD⟩ := mem_inter.mp hz
                exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvD (h ▸ hzD), hzq⟩,
                  by simp [show z ≠ w from fun h => hwD (h ▸ hzD)]⟩
              have hle1 := card_le_card hsub1
              rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvw.ne.symm, (G.mem_neighborFinset ..).mpr hq'w⟩)),
                card_erase_of_mem hv_nb, (hpiv_NU q' hq'P).2, card_singleton] at hle1
              omega
            have hew : e ≠ w := fun h => ((mem_lowTri G).mp heL).1
              (h ▸ (mem_sdiff.mp ((hpiv_NU q' hq'P).1 (mem_inter.mp hw).2)).1)
            exact mem_kept_of_two hv_in hve hvw hew (hear_out e he) (hD_not_earProp D hDU hwD)
          · exact mem_kept_of_two hv_in hve hvq' heq' (hear_out e he) hq_in
        · obtain ⟨e', he', e'', he'', hne⟩ := one_lt_card.mp (show 1 < vb v by omega)
          exact mem_kept_of_two hv_in (mem_filter.mp he').2 (mem_filter.mp he'').2 hne
            (hear_out e' he') (hear_out e'' he'')
      by_cases hvx : v = x
      · rw [hvx] at hkept ⊢; simp only [credit, ↓reduceIte]; exact Or.inl hkept
      · by_cases hvy : v = y
        · rw [hvy] at hkept ⊢; simp only [credit, ite_eq_right hxy.ne.symm, ↓reduceIte]; exact Or.inl hkept
        · simp [credit, hvx, hvy, hkept]
    have hle := card_le_card hsub
    rwa [card_powersetCard, card_erase_of_mem hvU, hU_card, ← chooseF_eq] at hle
  -- Now prove the per-vertex inequality `rk.bound ≤ creditCnt v + earFlowVal ...` for EVERY matched `(rk, v)`!
  have hvertex_bound (rk : Rank) (v : α) (hrk_mem : rk ∈ cert.ranks) (hvU : v ∈ U)
      (hrk_le : rk.number ≤ G.numTrianglesAtVertex v)
      (hrk_pin : rk.number = 2 → (2 : ℕ) ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = 2) :
      rk.bound ≤ Int.ofNat (creditCnt v) +
        earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
          (vep v) (vextra v) (vexc v) (vc v) := by
    have hvC : v ∈ core G := (mem_sdiff.mp hvU).1
    have hvNP : v ∉ pivots G := (mem_sdiff.mp hvU).2
    set k := (N_U v).card
    set j := vj v
    set d := (coreNeighbors G v).card
    set u := vu v
    have hkv : (N_U v).card = k := rfl
    have hjv : vj v = j := rfl
    have huv : vu v = u := rfl
    have hcore_part : core G = U ∪ pivots G := (sdiff_union_of_subset hpiv_sub).symm
    have hd_eq : d = k + j := by
      have hpart : coreNeighbors G v = N_U v ∪ P_v v := by
        ext w; simp only [coreNeighbors, N_U, P_v, mem_union, mem_filter, mem_inter, G.mem_neighborFinset]
        rw [hcore_part]; simp only [mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨h2, h1⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, h2⟩
          · exact ⟨Or.inr h1, h2⟩
      have hdisj : Disjoint (N_U v) (P_v v) := Finset.disjoint_left.mpr fun w h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_filter.mp h2).1
      rw [show d = (coreNeighbors G v).card from rfl, hpart, card_union_of_disjoint hdisj]
    have hj_le_p : j ≤ p := (card_le_card (filter_subset ..)).trans hpiv_card.le
    have hk_le : k ≤ n - 1 := by
      have hsub : N_U v ⊆ U.erase v := fun w hw =>
        mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
      have := card_le_card hsub; rwa [card_erase_of_mem hvU, hU_card] at this
    have hd_le_m1 : d ≤ m - 1 := by
      have hsub : coreNeighbors G v ⊆ (core G).erase v := fun w hw =>
        mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩
      have := card_le_card hsub; rwa [card_erase_of_mem hvC, hm_card] at this
    -- Triangle count decomposition: `t(v) = |coreTri v| + b(v)` and `|coreTri v| ≤ C(k, 2) + 2 * j`!
    have ht_ear := earCore_counts_and_ears G hE hvC
    have hcoreTri_kj : (coreTri G v).card ≤ chooseF k 2 + 2 * j := by
      have hpart : (coreTri G v).card = ((coreTri G v).filter fun t => t ⊆ U).card +
          ((coreTri G v).filter fun t => ¬ (t ⊆ U)).card :=
        (card_filter_add_card_filter_not ..).symm
      have hU_tri : ((coreTri G v).filter fun t => t ⊆ U).card ≤ chooseF k 2 := by
        rw [chooseF_eq]
        refine triangle_family_le_choose G (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).1) ?_
        intro t ht w hw
        obtain ⟨hct, hsubU⟩ := mem_filter.mp ht
        obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp hct).1
        exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (hcl.isClique hvt (mem_of_mem_erase hw)
          (ne_of_mem_erase hw).symm), hsubU (mem_of_mem_erase hw)⟩
      have hP_tri : ((coreTri G v).filter fun t => ¬ (t ⊆ U)).card ≤ 2 * j := by
        have hcov : ((coreTri G v).filter fun t => ¬ (t ⊆ U)) ⊆
            (P_v v).biUnion fun q' => (coreTri G v).filter fun t => q' ∈ t := by
          intro t ht
          obtain ⟨hct, hnotU⟩ := mem_filter.mp ht
          obtain ⟨ht_th, hsubC⟩ := mem_filter.mp hct
          rw [subset_iff] at hnotU; push Not at hnotU
          obtain ⟨q', hq't, hq'nU⟩ := hnotU
          have hq'P : q' ∈ pivots G := by
            by_contra hnp; exact hq'nU (mem_sdiff.mpr ⟨hsubC hq't, hnp⟩)
          obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp ht_th
          have hvq' : G.Adj v q' := hcl.isClique hvt hq't (fun h => hvNP (h ▸ hq'P))
          exact mem_biUnion.mpr ⟨q', mem_filter.mpr ⟨hq'P, hvq'⟩, mem_filter.mpr ⟨hct, hq't⟩⟩
        have hper (q' : α) (hq' : q' ∈ P_v v) :
            ((coreTri G v).filter fun t => q' ∈ t).card ≤ (N_U v ∩ G.neighborFinset q').card := by
          have hvq' := (mem_filter.mp hq').2
          have hq'P := (mem_filter.mp hq').1
          have hex : ∀ t ∈ (coreTri G v).filter (fun t => q' ∈ t),
              ∃ w ∈ N_U v ∩ G.neighborFinset q', t = {v, q', w} := by
            intro t ht
            obtain ⟨hct, hq't⟩ := mem_filter.mp ht
            obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp hct).1
            have hq'er : q' ∈ t.erase v := mem_erase.mpr ⟨hvq'.ne.symm, hq't⟩
            have h1 : ((t.erase v).erase q').card = 1 := by
              rw [card_erase_of_mem hq'er, card_erase_of_mem hvt, hcl.card_eq]
            obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
            have hwm : w ∈ (t.erase v).erase q' := hw_eq.symm ▸ mem_singleton_self _
            have hwq' : w ≠ q' := ne_of_mem_erase hwm
            have hwv : w ≠ v := ne_of_mem_erase (mem_of_mem_erase hwm)
            have hwt : w ∈ t := mem_of_mem_erase (mem_of_mem_erase hwm)
            have hvw : G.Adj v w := hcl.isClique hvt hwt hwv.symm
            have hq'w : G.Adj q' w := hcl.isClique hq't hwt hwq'.symm
            exact ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvw,
              (hpiv_NU q' hq'P).1 ((G.mem_neighborFinset ..).mpr hq'w)⟩,
              (G.mem_neighborFinset ..).mpr hq'w⟩, by rw [← insert_erase hvt, ← insert_erase hq'er, hw_eq]⟩
          choose! f hf hfeq using hex
          apply card_le_card_of_injOn f (fun t ht => hf t ht)
          intro t₁ ht₁ t₂ ht₂ heq; rw [hfeq t₁ ht₁, hfeq t₂ ht₂, heq]
        calc ((coreTri G v).filter fun t => ¬ (t ⊆ U)).card
            ≤ ((P_v v).biUnion fun q' => (coreTri G v).filter fun t => q' ∈ t).card := card_le_card hcov
          _ ≤ ∑ q' ∈ P_v v, ((coreTri G v).filter fun t => q' ∈ t).card := card_biUnion_le
          _ ≤ ∑ q' ∈ P_v v, (N_U v ∩ G.neighborFinset q').card := Finset.sum_le_sum hper
          _ ≤ ∑ _q' ∈ P_v v, 2 := Finset.sum_le_sum fun q' hq' => by
              have hq'P := (mem_filter.mp hq').1; have hvq' := (mem_filter.mp hq').2
              have hsub : N_U v ∩ G.neighborFinset q' ⊆ (G.neighborFinset q').erase v := fun w hw =>
                mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm,
                  (mem_inter.mp hw).2⟩
              have := card_le_card hsub
              rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm), (hpiv_NU q' hq'P).2] at this
              exact this
          _ = 2 * j := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    -- Also single-pivot overlap-1 sharper cap: if `j = 1` and the unique pivot has overlap 1, `|coreTri v| ≤ C(k, 2) + 1`!
    have hcoreTri_weak : j = 1 → ∀ q' ∈ P_v v, (N_U v ∩ G.neighborFinset q').card = 1 →
        (coreTri G v).card ≤ chooseF k 2 + 1 := by
      intro hj1 q' hq'Pv hov1
      have hPq' : P_v v = {q'} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hq'Pv) (by rw [card_singleton]; exact hj1.le)).symm
      have hpart : (coreTri G v).card = ((coreTri G v).filter fun t => t ⊆ U).card +
          ((coreTri G v).filter fun t => ¬ (t ⊆ U)).card :=
        (card_filter_add_card_filter_not ..).symm
      have hU_tri : ((coreTri G v).filter fun t => t ⊆ U).card ≤ chooseF k 2 := by
        rw [chooseF_eq]
        refine triangle_family_le_choose G (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).1) ?_
        intro t ht w hw
        obtain ⟨hct, hsubU⟩ := mem_filter.mp ht
        obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp hct).1
        exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (hcl.isClique hvt (mem_of_mem_erase hw)
          (ne_of_mem_erase hw).symm), hsubU (mem_of_mem_erase hw)⟩
      have hP_tri : ((coreTri G v).filter fun t => ¬ (t ⊆ U)).card ≤ 1 := by
        have hsub : ((coreTri G v).filter fun t => ¬ (t ⊆ U)) ⊆ (coreTri G v).filter fun t => q' ∈ t := by
          intro t ht
          obtain ⟨hct, hnotU⟩ := mem_filter.mp ht
          obtain ⟨ht_th, hsubC⟩ := mem_filter.mp hct
          rw [subset_iff] at hnotU; push Not at hnotU
          obtain ⟨q'', hq''t, hq''nU⟩ := hnotU
          have hq''P : q'' ∈ pivots G := by by_contra hnp; exact hq''nU (mem_sdiff.mpr ⟨hsubC hq''t, hnp⟩)
          obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp ht_th
          have hq''_mem : q'' ∈ P_v v := mem_filter.mpr ⟨hq''P, hcl.isClique hvt hq''t (fun h => hvNP (h ▸ hq''P))⟩
          rw [hPq', mem_singleton] at hq''_mem; subst q''
          exact mem_filter.mpr ⟨hct, hq''t⟩
        have hvq' := (mem_filter.mp hq'Pv).2; have hq'P := (mem_filter.mp hq'Pv).1
        have hex : ∀ t ∈ (coreTri G v).filter (fun t => q' ∈ t),
            ∃ w ∈ N_U v ∩ G.neighborFinset q', t = {v, q', w} := by
          intro t ht
          obtain ⟨hct, hq't⟩ := mem_filter.mp ht
          obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp (mem_filter.mp hct).1
          have hq'er : q' ∈ t.erase v := mem_erase.mpr ⟨hvq'.ne.symm, hq't⟩
          have h1 : ((t.erase v).erase q').card = 1 := by
            rw [card_erase_of_mem hq'er, card_erase_of_mem hvt, hcl.card_eq]
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
          have hwm : w ∈ (t.erase v).erase q' := hw_eq.symm ▸ mem_singleton_self _
          have hwq' : w ≠ q' := ne_of_mem_erase hwm
          have hwv : w ≠ v := ne_of_mem_erase (mem_of_mem_erase hwm)
          have hwt : w ∈ t := mem_of_mem_erase (mem_of_mem_erase hwm)
          have hvw : G.Adj v w := hcl.isClique hvt hwt hwv.symm
          have hq'w : G.Adj q' w := hcl.isClique hq't hwt hwq'.symm
          exact ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvw,
            (hpiv_NU q' hq'P).1 ((G.mem_neighborFinset ..).mpr hq'w)⟩,
            (G.mem_neighborFinset ..).mpr hq'w⟩, by rw [← insert_erase hvt, ← insert_erase hq'er, hw_eq]⟩
        choose! f hf hfeq using hex
        have hle := card_le_card_of_injOn f (fun t ht => hf t ht) (fun t₁ ht₁ t₂ ht₂ heq => by
          rw [hfeq t₁ ht₁, hfeq t₂ ht₂, heq])
        exact (card_le_card hsub).trans (hle.trans hov1.le)
      omega
    -- Helper to apply `checkEarOpt` to `rk`:
    have apply_opt' (cap : ℕ) (isEp : Bool) (val : ℤ)
        (hopt : checkEarOpt cert.ranks s.low cap isEp val = true)
        (hcap : rk.number ≤ cap)
        (hlow_ok : s.low = true → rk.number = 2 → isEp = true) :
        rk.bound ≤ val := by
      unfold checkEarOpt at hopt
      have h2 := List.all_eq_true.mp hopt rk hrk_mem
      have hd1 : decide (rk.number ≤ cap) = true := decide_eq_true hcap
      have hd2 : (!s.low || rk.number != 2 || isEp) = true := by
        by_cases hlt : s.low = true
        · by_cases hr2 : rk.number = 2
          · simp [hlt, hr2, hlow_ok hlt hr2]
          · simp [hlt, hr2]
        · simp [Bool.eq_false_iff.mpr hlt]
      rw [hd1, hd2] at h2
      simpa using h2
    -- Note: if `s.low = true` and `rk.number = 2`, then `v` MUST be `x` or `y`!
    have hlow_is_ep : s.low = true → rk.number = 2 → v = x ∨ v = y := by
      intro hlt hr2
      have h2_mem : (2 : ℕ) ∈ U.image G.numTrianglesAtVertex := by
        rw [hlow] at hlt
        rcases of_decide_eq_true hlt with ⟨htx, _⟩ | ⟨hty, _⟩
        · exact mem_image.mpr ⟨x, hxU, htx⟩
        · exact mem_image.mpr ⟨y, hyU, hty⟩
      have htv2 : G.numTrianglesAtVertex v = 2 := hrk_pin hr2 h2_mem
      rw [hlow] at hlt
      rcases of_decide_eq_true hlt with ⟨htx, _⟩ | ⟨hty, _⟩
      · exact Or.inl (hE.inj_counts hvC hx (htv2.trans htx.symm))
      · exact Or.inr (hE.inj_counts hvC hy (htv2.trans hty.symm))
    -- Now split on `v ∈ {x, y}` vs `v ∉ {x, y}`!
    by_cases hvep : v = x ∨ v = y
    · -- CASE 1: `v ∈ {x, y}` (marked endpoint)!
      have hvep_eq : vep v = 1 := ite_eq_left hvep
      have hvextra_eq : vextra v = 0 := ite_eq_right fun h => h.1 hvep
      have hvw_eq : vweak v = 0 := ite_eq_right fun h => h.1 hvep
      have hvc_eq : vc v = 0 := ite_eq_right fun h => h.1 hvep
      have hvaF_eq : vaF v = Int.ofNat (k - 1) := ite_eq_left hvep
      have hb_pos : 1 ≤ vb v := by
        rcases hvep with rfl | rfl
        · exact card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he₁, he₁x.symm⟩⟩
        · exact card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he₁, he₁y.symm⟩⟩
      have hk_pos : 1 ≤ k := by
        rcases hvep with rfl | rfl
        · exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxy, hyU⟩⟩
        · exact card_pos.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxy.symm, hxU⟩⟩
      have hd_ge2 : 2 ≤ d := by
        have hdeg : G.degree v = d + vb v := by
          rw [← card_neighborFinset_eq_degree, ← card_sdiff_add_card_inter (G.neighborFinset v) (core G),
            hE.ext_eq_ears v hvC]
          have hinter : G.neighborFinset v ∩ core G = coreNeighbors G v := by
            ext w; simp [coreNeighbors, and_comm]
          rw [hinter]; change vb v + d = d + vb v; omega
        have hdeg3 := (mem_core G).mp hvC
        have hba : vb v ≤ d := ht_ear.2
        omega
      -- Endpoint cap when `s.q < 3`: `t(v) ≤ C(d - 1, 2) + s.q + b(v)`!
      have hep_cap : s.q ≠ 3 → G.numTrianglesAtVertex v ≤ chooseF (d - 1) 2 + s.q + vb v := by
        intro hq3
        have hq_eq : (coreNeighbors G x ∩ coreNeighbors G y).card = s.q := by omega
        have ht_v : G.numTrianglesAtVertex v = (coreTri G v).card + vb v := ht_ear.1
        rcases hvep with hvx | hvy
        · have h1 := ear_endpoint_cap G (mem_filter.mpr ⟨hy, hxy⟩)
          rw [hq_eq, ← chooseF_eq] at h1
          have h1' : (coreTri G v).card ≤ chooseF ((coreNeighbors G v).card - 1) 2 + s.q := hvx.symm ▸ h1
          change (coreTri G v).card ≤ chooseF (d - 1) 2 + s.q at h1'
          omega
        · have h1 := ear_endpoint_cap G (mem_filter.mpr ⟨hx, hxy.symm⟩)
          rw [inter_comm, hq_eq, ← chooseF_eq] at h1
          have h1' : (coreTri G v).card ≤ chooseF ((coreNeighbors G v).card - 1) 2 + s.q := hvy.symm ▸ h1
          change (coreTri G v).card ≤ chooseF (d - 1) 2 + s.q at h1'
          omega
      -- Choose representative `bRep ∈ (if s.many then [1, d] else [1])`!
      have hb_cases : vb v = 1 ∨ (s.many = true ∧ 2 ≤ vb v ∧ vb v ≤ d) := by
        by_cases hb1 : vb v = 1
        · exact Or.inl hb1
        · have hb2 : 2 ≤ vb v := by omega
          have hm : s.many = true := hmany.mpr (hb2.trans (card_le_card (filter_subset ..)))
          exact Or.inr ⟨hm, hb2, ht_ear.2⟩
      -- Credit lower bound for endpoint `v`:
      have hcred_ep (bRep : ℕ) (hb_match : (bRep = 1 ∧ vb v = 1) ∨ (bRep = d ∧ 2 ≤ vb v)) :
          (if 0 < j ∨ 2 ≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1) ≤ creditCnt v := by
        by_cases hfull : 0 < j ∨ 2 ≤ bRep
        · rw [ite_eq_left hfull]
          refine hcredit_supported_full v hvU hb_pos ?_
          rcases hfull with hj | hb2
          · exact Or.inl hj
          · rcases hb_match with ⟨rfl, _⟩ | ⟨_, h2⟩
            · omega
            · exact Or.inr h2
        · rw [ite_eq_right hfull]
          have hj0 : j = 0 := by omega
          have hdk : d = k := by omega
          rw [hdk]
          unfold covF
          simp only [show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte]
          -- Count failures `D ∈ (U.erase v).powersetCard s.r` with `¬ credit v D`:
          have hfail_sub : ((U.erase v).powersetCard s.r).filter (fun D => ¬ credit v D) ⊆
              ((U.erase v).powersetCard s.r).filter (fun D => N_U v ∩ D = ∅) := by
            intro D hD
            obtain ⟨hDp, hnc⟩ := mem_filter.mp hD
            obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
            have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
            have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
            refine mem_filter.mpr ⟨hDp, ?_⟩
            by_contra hne
            obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hne
            have hwNU := (mem_inter.mp hw).1; have hwD := (mem_inter.mp hw).2
            have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp hwNU).1
            apply hnc
            rcases hvep with hvx | hvy
            · rw [hvx] at hvD hvw ⊢
              by_cases hyD : y ∈ D
              · simp [credit, hvD, hyD, he1_in_kept D hDU (Or.inr hyD)]
              · have hx_in : x ∈ earProp D := (hmem_earProp_U D hDU x hxU).mpr
                  ⟨hvD, fun h => hxy.ne h.1, fun h => hyD h.2.1⟩
                have he1_out : e₁ ∉ earProp D :=
                  hear_outside_of_notMem D hDU hxU hvD he₁ he₁x.symm fun _ h => h.elim hvD hyD
                have he1w : e₁ ≠ w := fun h => he₁c (h ▸ (mem_sdiff.mp (hDU hwD)).1)
                simp only [credit, ↓reduceIte]
                exact Or.inl (mem_kept_of_two hx_in he₁x.symm hvw he1w he1_out
                  (hD_not_earProp D hDU hwD))
            · rw [hvy] at hvD hvw ⊢
              by_cases hxD : x ∈ D
              · simp [credit, hxy.ne.symm, hvD, hxD, he1_in_kept D hDU (Or.inl hxD)]
              · have hy_in : y ∈ earProp D := (hmem_earProp_U D hDU y hyU).mpr
                  ⟨hvD, fun h => hxD h.2.1, fun h => hxy.ne.symm h.1⟩
                have he1_out : e₁ ∉ earProp D :=
                  hear_outside_of_notMem D hDU hyU hvD he₁ he₁y.symm fun _ h => h.elim hxD hvD
                have he1w : e₁ ≠ w := fun h => he₁c (h ▸ (mem_sdiff.mp (hDU hwD)).1)
                simp only [credit, ite_eq_right hxy.ne.symm, ↓reduceIte]
                exact Or.inl (mem_kept_of_two hy_in he₁y.symm hvw he1w he1_out
                  (hD_not_earProp D hDU hwD))
          have hNU_sub : N_U v ⊆ U.erase v := fun w hw =>
            mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
          have hfail_card : (((U.erase v).powersetCard s.r).filter fun D => ¬ credit v D).card ≤
              chooseF (n - 1 - k) s.r := by
            refine (card_le_card hfail_sub).trans ?_
            rw [card_powersetCard_disj hNU_sub, card_sdiff_of_subset hNU_sub,
              card_erase_of_mem hvU, hU_card, chooseF_eq]
          have hpart : (((U.erase v).powersetCard s.r).filter fun D => credit v D).card +
              (((U.erase v).powersetCard s.r).filter fun D => ¬ credit v D).card = chooseF (n - 1) s.r := by
            rw [card_filter_add_card_filter_not, card_powersetCard, card_erase_of_mem hvU, hU_card, chooseF_eq]
          have hle_cr : (((U.erase v).powersetCard s.r).filter fun D => credit v D).card ≤ creditCnt v :=
            card_le_card fun D hD => mem_filter.mpr ⟨mem_powersetCard.mpr
              ⟨(mem_powersetCard.mp (mem_filter.mp hD).1).1.trans (erase_subset ..),
                (mem_powersetCard.mp (mem_filter.mp hD).1).2⟩, (mem_filter.mp hD).2⟩
          omega
      -- Instantiate `hsup_ok` at `(j, d)`!
      have hsup_jd := (natAll_iff (m - 1) _).mp ((natAll_iff p _).mp hsup_ok j hj_le_p) d hd_le_m1
      have hnot_skip : ¬ (d < 2 ∨ d < j ∨ d - j ≥ n) := by omega
      rw [ite_eq_right hnot_skip] at hsup_jd
      have hk_sub : d - j = k := by omega
      -- Helper to close endpoint given `bRep` in `bOpts`
      have finish_ep (bRep : ℕ) (hb_mem : bRep ∈ (if s.many then [1, d] else [1]))
          (hb_le : vb v ≤ bRep) (hb_match : (bRep = 1 ∧ vb v = 1) ∨ (bRep = d ∧ 2 ≤ vb v)) :
          rk.bound ≤ Int.ofNat (creditCnt v) +
            earFlowVal cert.prices (vaF v) (Int.ofNat j) (vweak v) (vep v) (vextra v) (vexc v) (vc v) := by
        have hstep := List.all_eq_true.mp hsup_jd bRep hb_mem
        replace hstep := Bool.and_eq_true_iff.mp hstep
        have hokEp := hstep.1
        rw [hk_sub, ite_eq_right (by omega : k ≠ 0)] at hokEp
        have hcred_i : Int.ofNat (if 0 < j ∨ 2 ≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1) ≤
            Int.ofNat (creditCnt v) := Int.ofNat_le.mpr (hcred_ep bRep hb_match)
        have hcap_le : rk.number ≤ (if s.q = 3 then chooseF k 2 + 2 * j + bRep
            else min (chooseF k 2 + 2 * j + bRep) (chooseF (d - 1) 2 + s.q + bRep)) := by
          have ht_v : G.numTrianglesAtVertex v = (coreTri G v).card + vb v := ht_ear.1
          have h1 : G.numTrianglesAtVertex v ≤ chooseF k 2 + 2 * j + bRep := by omega
          by_cases hq3 : s.q = 3
          · rw [ite_eq_left hq3]; exact hrk_le.trans h1
          · rw [ite_eq_right hq3]; exact hrk_le.trans (le_min h1 (by have := hep_cap hq3; omega))
        rw [hvep_eq, hvextra_eq, hvw_eq, hvc_eq, hvaF_eq]
        -- Check whether `vexc v` is `-1` (when `useExc = true ∧ vallow v = 1`) or `0`!
        have hact_iff : (useExc && bRep == 1 && decide (3 ≤ d)) = true ↔ (useExc = true ∧ bRep = 1 ∧ 3 ≤ d) := by
          simp [Bool.and_eq_true, and_assoc]
        by_cases hact : useExc = true ∧ bRep = 1 ∧ 3 ≤ d
        · have hokEp' := hokEp
          have hb_t : (useExc && (bRep == 1) && decide (3 ≤ d)) = true := hact_iff.mpr hact
          change (if (useExc && (bRep == 1) && decide (3 ≤ d)) = true then _ else _) = true at hokEp'
          rw [ite_eq_left hb_t, Bool.and_eq_true] at hokEp'
          by_cases hvall : vallow v = 1
          · have hvexc_eq : vexc v = -1 := by simp [vexc, hact.1, hvep, hvall]
            have htd : G.numTrianglesAtVertex v + 1 ≤ d := by
              by_contra h
              have hv0 : vallow v = 0 := ite_eq_right fun c => h c.2.2
              omega
            rw [hvexc_eq]
            have hbd := apply_opt' _ true _ hokEp'.2 (le_min hcap_le (by omega)) (fun _ _ => rfl)
            omega
          · have hvall0 : vallow v = 0 := by dsimp [vallow] at hvall ⊢; split_ifs at hvall ⊢ <;> omega
            have hvexc_eq : vexc v = 0 := by simp [vexc, hact.1, hvep, hvall0]
            rw [hvexc_eq]
            have hbd := apply_opt' _ true _ hokEp'.1 hcap_le (fun _ _ => rfl)
            omega
        · have hokEp' := hokEp
          have hb_f : ¬ ((useExc && (bRep == 1) && decide (3 ≤ d)) = true) := fun h => hact (hact_iff.mp h)
          change (if (useExc && (bRep == 1) && decide (3 ≤ d)) = true then _ else _) = true at hokEp'
          rw [ite_eq_right hb_f] at hokEp'
          have hvexc0 : vexc v = 0 := by
            by_cases hu : useExc = true
            · simp only [vexc, hu, ↓reduceIte, hvep]
              have : vallow v = 0 := by
                dsimp [vallow]
                by_cases hc : (v = x ∨ v = y) ∧ vb v = 1 ∧ G.numTrianglesAtVertex v + 1 ≤ d
                · exfalso; apply hact
                  have htv2 := hE.ge_two v hvC
                  refine ⟨hu, ?_, by omega⟩
                  rcases hb_match with ⟨rfl, _⟩ | ⟨_, h2⟩
                  · rfl
                  · omega
                · rw [ite_eq_right hc]
              simp [this]
            · simp [vexc, hu]
          rw [hvexc0]
          have hbd := apply_opt' _ true _ hokEp' hcap_le (fun _ _ => rfl)
          omega
      rcases hb_cases with hb1 | ⟨hm, hb2, hbd⟩
      · exact finish_ep 1 (by cases s.many <;> simp) hb1.le (Or.inl ⟨rfl, hb1⟩)
      · exact finish_ep d (by simp [hm]) hbd (Or.inr ⟨rfl, hb2⟩)
    · -- CASE 2: `v ∈ U \ {x, y}`!
      have hvx : v ≠ x := fun h => hvep (Or.inl h)
      have hvy : v ≠ y := fun h => hvep (Or.inr h)
      have hvep_eq : vep v = 0 := ite_eq_right hvep
      have hvaF_eq : vaF v = -Int.ofNat u := ite_eq_right hvep
      have hu_le_q : u ≤ if 0 < s.q then 2 else 1 := by
        have hu_le2 : u ≤ 2 := by
          have hsub : (N_U v).filter (fun w => w = x ∨ w = y) ⊆ {x, y} := fun w hw => by
            rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
          exact (card_le_card hsub).trans (card_le_two)
        by_cases hqp : 0 < s.q
        · rw [ite_eq_left hqp]; exact hu_le2
        · rw [ite_eq_right hqp]
          by_contra! hgt
          have hu2 : u = 2 := by omega
          have hsub : (N_U v).filter (fun w => w = x ∨ w = y) ⊆ {x, y} := fun w hw => by
            rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
          have heq : (N_U v).filter (fun w => w = x ∨ w = y) = {x, y} :=
            eq_of_subset_of_card_le hsub (by rw [card_pair hxy.ne]; change 2 ≤ u; omega)
          have hvx_a : G.Adj v x := by
            have hxm : x ∈ (N_U v).filter fun w => w = x ∨ w = y := heq.symm ▸ (by simp)
            exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hxm).1).1
          have hvy_a : G.Adj v y := by
            have hym : y ∈ (N_U v).filter fun w => w = x ∨ w = y := heq.symm ▸ (by simp)
            exact (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_filter.mp hym).1).1
          have hpos : 0 < (coreNeighbors G x ∩ coreNeighbors G y).card :=
            card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hvC, hvx_a.symm⟩, mem_filter.mpr ⟨hvC, hvy_a.symm⟩⟩⟩
          omega
      have hu_le_k : u ≤ k := card_le_card (filter_subset ..)
      have hku_le : k - u ≤ n - 3 := by
        have hsub : (N_U v).filter (fun w => ¬ (w = x ∨ w = y)) ⊆ ((U.erase v).erase x).erase y := by
          intro w hw
          obtain ⟨hwNU, hnot⟩ := mem_filter.mp hw
          push Not at hnot
          exact mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, mem_erase.mpr
            ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hwNU).1).ne.symm, (mem_inter.mp hwNU).2⟩⟩⟩
        have hcard_f : ((N_U v).filter fun w => ¬ (w = x ∨ w = y)).card = k - u := by
          have hadd := card_filter_add_card_filter_not (s := N_U v) (p := fun w => w = x ∨ w = y)
          change u + ((N_U v).filter fun w => ¬ (w = x ∨ w = y)).card = k at hadd; omega
        have hcard_rhs : (((U.erase v).erase x).erase y).card = n - 3 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm, mem_erase.mpr ⟨hvy.symm, hyU⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hvx.symm, hxU⟩), card_erase_of_mem hvU, hU_card]; omega
        rw [← hcard_f, ← hcard_rhs]; exact card_le_card hsub
      have hNU_sub : N_U v ⊆ U.erase v := fun w hw =>
        mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1).ne.symm, (mem_inter.mp hw).2⟩
      -- Helper: extract `(a, b) ∈ {(x, y), (y, x)}` when `u = 1`!
      have hu1_ends : u = 1 → ∃ a b, ({a, b} : Finset α) = {x, y} ∧ a ∈ N_U v ∧ b ∈ U.erase v ∧ b ∉ N_U v ∧
          G.Adj v a ∧ ¬ G.Adj v b ∧ (∀ D ⊆ U, a ∉ D → b ∈ D → a ∉ earProp D) := by
        intro hu1
        by_cases hvx_a : G.Adj v x
        · have hxN : x ∈ N_U v := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvx_a, hxU⟩
          have hvy_na : ¬ G.Adj v y := fun hvy_a => by
            have hyN : y ∈ N_U v := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvy_a, hyU⟩
            have h2 : 2 ≤ u := one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hxN, Or.inl rfl⟩,
              y, mem_filter.mpr ⟨hyN, Or.inr rfl⟩, hxy.ne⟩
            omega
          exact ⟨x, y, rfl, hxN, mem_erase.mpr ⟨hvy.symm, hyU⟩,
            fun h => hvy_na ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1), hvx_a, hvy_na,
            fun D hDU hxD hyD hm => ((hmem_earProp_U D hDU x hxU).mp hm).2.2 ⟨rfl, hyD, hxD⟩⟩
        · have hvy_a : G.Adj v y := by
            obtain ⟨w, hw⟩ := card_pos.mp (show 0 < u by omega)
            obtain ⟨hwN, rfl | rfl⟩ := mem_filter.mp hw
            · exact (hvx_a ((G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1)).elim
            · exact (G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1
          have hyN : y ∈ N_U v := mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hvy_a, hyU⟩
          exact ⟨y, x, pair_comm y x, hyN, mem_erase.mpr ⟨hvx.symm, hxU⟩,
            fun h => hvx_a ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1), hvy_a, hvx_a,
            fun D hDU hyD hxD hm => ((hmem_earProp_U D hDU y hyU).mp hm).2.1 ⟨rfl, hxD, hyD⟩⟩
      -- Split on `vb v = 0` (unsupported) vs `1 ≤ vb v` (extra supported, only possible if `s.many = true`)!
      by_cases hb0 : vb v = 0
      · -- CASE 2A: Unsupported `v ∈ U \ {x, y}` (`vb v = 0`)!
        have hvextra_eq : vextra v = 0 := ite_eq_right fun h => by omega
        have hd_ge4 : 4 ≤ d := by
          have hdeg : G.degree v = d := by
            rw [← card_neighborFinset_eq_degree, ← card_sdiff_add_card_inter (G.neighborFinset v) (core G),
              hE.ext_eq_ears v hvC]
            have hinter : G.neighborFinset v ∩ core G = coreNeighbors G v := by
              ext w; simp [coreNeighbors, and_comm]
            rw [hinter]; change vb v + d = d; omega
          have hdeg3 := (mem_core G).mp hvC
          by_contra! hlt
          have hd3 : G.degree v = 3 := by omega
          have hcn : coreNeighbors G v = G.neighborFinset v :=
            eq_of_subset_of_card_le (fun w hw => (G.mem_neighborFinset ..).mpr (mem_filter.mp hw).2)
              (by rw [card_neighborFinset_eq_degree, hdeg])
          exact hvNP ((mem_pivots G).mpr ⟨hvC, hd3, hcn⟩)
        have hk_pos : 1 ≤ k := by omega
        -- `baseCap` bound: `t(v) = |coreTri v| ≤ min (C(d, 2)) (C(k, 2) + 2 * j)`!
        have ht_eq_ct : G.numTrianglesAtVertex v = (coreTri G v).card := by
          have := ht_ear.1; change G.numTrianglesAtVertex v = (coreTri G v).card + vb v at this; omega
        have hbase_cap : G.numTrianglesAtVertex v ≤ min (chooseF d 2) (chooseF k 2 + 2 * j) := by
          rw [ht_eq_ct]
          refine le_min ?_ hcoreTri_kj
          rw [chooseF_eq]
          refine triangle_family_le_choose G (fun t ht => (mem_filter.mp ht).1) ?_
          intro t ht w hw
          obtain ⟨ht_th, hsubC⟩ := mem_filter.mp ht
          obtain ⟨hcl, hvt⟩ := (mem_trianglesThrough G).mp ht_th
          exact mem_filter.mpr ⟨hsubC (mem_of_mem_erase hw),
            hcl.isClique hvt (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm⟩
        -- Instantiate `hunsup_ok` at `(j, k, u)`!
        have hnot_s1 : ¬ (k = 0 ∨ k + j < 4 ∨ k + j > m - 1) := by omega
        have hnot_s2 : ¬ (k < u ∨ n - 3 < k - u) := by omega
        have huns_jku' :
            (if j = 0 then
              let val : ℕ := delayedF n s.r k 0 false + earSwapGain0 n s.r k u
              if u = 1 && useExc then
                let capNE := min (min (chooseF (k + j) 2) (chooseF k 2 + 2 * j))
                  (3 * (k + j - 1) / 2)
                let capEX := min (min (chooseF (k + j) 2) (chooseF k 2 + 2 * j))
                  (chooseF (k + j - 1) 2 + 1)
                let vNE := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 (if u = 2 then 1 else 0)
                let vEX := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 1 (if u = 2 then 1 else 0)
                checkEarOpt cert.ranks s.low capNE false vNE &&
                checkEarOpt cert.ranks s.low capEX false vEX
              else
                let cap := min (min (chooseF (k + j) 2) (chooseF k 2 + 2 * j))
                  (pinCap (k + j) u s.q s.low)
                let v := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) 0 0 0 0 0 (if u = 2 then 1 else 0)
                checkEarOpt cert.ranks s.low cap false v
            else if j = 1 then
              let g1 := if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0
              let valS := delayedF n s.r k 1 false + g1
              let vS := Int.ofNat valS + earFlowVal cert.prices (-Int.ofNat u) 1 0 0 0 0 (if u = 2 then 1 else 0)
              let okS := checkEarOpt cert.ranks s.low
                (min (chooseF (k + j) 2) (chooseF k 2 + 2 * j)) false vS
              if has2 && k + 1 ≤ n - 1 then
                let capW := min (min (chooseF (k + j) 2) (chooseF k 2 + 2 * j))
                  (chooseF k 2 + 1)
                let valW := delayedF n s.r k 1 true + g1
                let vW := Int.ofNat valW + earFlowVal cert.prices (-Int.ofNat u) 1 1 0 0 0 (if u = 2 then 1 else 0)
                okS && checkEarOpt cert.ranks s.low capW false vW
              else okS
            else
              let val := delayedF n s.r k j false
              let v := Int.ofNat val + earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 0 0 (if u = 2 then 1 else 0)
              checkEarOpt cert.ranks s.low
                (min (chooseF (k + j) 2) (chooseF k 2 + 2 * j)) false v) = true := by
          have h1 := (natAll_iff (n - 1) _).mp ((natAll_iff p _).mp hunsup_ok j hj_le_p) k hk_le
          rw [ite_eq_right hnot_s1] at h1
          have h2 := (natAll_iff (if 0 < s.q then 2 else 1) _).mp h1 u hu_le_q
          rw [ite_eq_right hnot_s2] at h2
          exact h2
        -- Now split on `j = 0`, `j = 1`, `j ≥ 2`!
        by_cases hj0 : j = 0
        · -- Subcase `j = 0`:
          have hvw_eq : vweak v = 0 := ite_eq_right fun h => by omega
          have hnopiv : ∀ w ∈ coreNeighbors G v, w ∉ pivots G := fun w hw hwp => by
            have : w ∈ P_v v := mem_filter.mpr ⟨hwp, (mem_filter.mp hw).2⟩
            have := card_pos.mpr ⟨w, this⟩
            change (P_v v).card = 0 at hj0; omega
          have hu_eq_cn : u = ((coreNeighbors G v).filter fun w => w = x ∨ w = y).card := by
            dsimp only [u, vu]; congr 1; ext w; simp only [mem_filter, N_U, coreNeighbors, mem_inter, G.mem_neighborFinset]
            constructor
            · rintro ⟨⟨hvw, hwU⟩, hxyw⟩; exact ⟨⟨(mem_sdiff.mp hwU).1, hvw⟩, hxyw⟩
            · rintro ⟨⟨_, hvw⟩, rfl | rfl⟩
              · exact ⟨⟨hvw, hxU⟩, Or.inl rfl⟩
              · exact ⟨⟨hvw, hyU⟩, Or.inr rfl⟩
          -- Credit lower bound for `j = 0`: `covF n s.r k 0 + earSwapGain0 n s.r k u ≤ creditCnt v`!
          have hcred0 : delayedF n s.r k 0 false + earSwapGain0 n s.r k u ≤ creditCnt v := by
            unfold delayedF; rw [ite_eq_left rfl]
            let A := (U.erase v).powersetCard s.r
            let G2 := A.filter fun D => 2 ≤ (N_U v ∩ D).card
            have hG2_card : G2.card = covF n s.r k 0 := by
              have h0 := card_powersetCard_disj (r := s.r) hNU_sub
              have h1 := card_powersetCard_one (r := s.r) hNU_sub
              have hpart : G2.card + (A.filter fun D => (N_U v ∩ D).card = 0).card +
                  (A.filter fun D => (N_U v ∩ D).card = 1).card = A.card := by
                have hc1 := card_filter_add_card_filter_not (s := A) (p := fun D => 2 ≤ (N_U v ∩ D).card)
                have hlt2 : (A.filter fun D => ¬ 2 ≤ (N_U v ∩ D).card) =
                    (A.filter fun D => (N_U v ∩ D).card = 0) ∪ (A.filter fun D => (N_U v ∩ D).card = 1) := by
                  ext D; simp only [mem_filter, mem_union]; constructor
                  · rintro ⟨hD, hlt⟩; have : (N_U v ∩ D).card = 0 ∨ (N_U v ∩ D).card = 1 := by omega
                    exact this.elim (fun h => Or.inl ⟨hD, h⟩) (fun h => Or.inr ⟨hD, h⟩)
                  · rintro (⟨hD, h0⟩ | ⟨hD, h1⟩) <;> exact ⟨hD, by omega⟩
                have hd : Disjoint (A.filter fun D => (N_U v ∩ D).card = 0)
                    (A.filter fun D => (N_U v ∩ D).card = 1) :=
                  Finset.disjoint_left.mpr fun D h0 h1 => by
                    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
                rw [hlt2, card_union_of_disjoint hd] at hc1; dsimp only [G2]; omega
              have h0' : (A.filter fun D => (N_U v ∩ D).card = 0).card = (n - 1 - k).choose s.r := by
                have hEq : (A.filter fun D => (N_U v ∩ D).card = 0) = (A.filter fun D => N_U v ∩ D = ∅) := by
                  ext D; simp [card_eq_zero]
                rw [hEq, h0, card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card]
              rw [h0', h1, card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card,
                card_powersetCard, card_erase_of_mem hvU, hU_card] at hpart
              change G2.card + (n - 1 - k).choose s.r + (if s.r = 0 then 0 else k * (n - 1 - k).choose (s.r - 1)) =
                (n - 1).choose s.r at hpart
              unfold covF; simp only [show ¬ (2 ≤ (0 : ℕ)) by decide, ↓reduceIte, zero_ne_one]
              rw [chooseF_eq, chooseF_eq]
              by_cases hr0 : s.r = 0
              · rw [hr0] at hpart ⊢; simp at hpart ⊢; omega
              · rw [ite_eq_right hr0] at hpart ⊢; rw [chooseF_eq]; omega
            have hG2_sub : G2 ⊆ draws.filter fun D => credit v D := by
              intro D hD
              obtain ⟨hDp, h2⟩ := mem_filter.mp hD
              obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
              have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
              have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
              have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
              obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := one_lt_card.mp (show 1 < (N_U v ∩ D).card by omega)
              refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU, hDr⟩, ?_⟩
              simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
              exact mem_kept_of_two hv_in
                ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₁).1).1)
                ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₂).1).1) hne
                (hD_not_earProp D hDU (mem_inter.mp hw₁).2) (hD_not_earProp D hDU (mem_inter.mp hw₂).2)
            unfold earSwapGain0
            by_cases hu0 : u = 0
            · rw [ite_eq_left hu0, add_zero, ← hG2_card]; exact card_le_card hG2_sub
            · rw [ite_eq_right hu0]
              by_cases hu1 : u = 1
              · rw [ite_eq_left hu1]
                obtain ⟨a, b, _, haN, hbU, hbN, hva, _, hswap_out⟩ := hu1_ends hu1
                let G1 := A.filter fun D => ((N_U v).erase a ∩ D).card = 1 ∧ b ∈ D ∧ a ∉ D
                have hG1_sub : G1 ⊆ draws.filter fun D => credit v D := by
                  intro D hD
                  obtain ⟨hDp, h1, hbD, haD⟩ := mem_filter.mp hD
                  obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                  have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                  have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                  have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                    ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                  obtain ⟨w, hw⟩ := card_eq_one.mp h1
                  have hwm : w ∈ (N_U v).erase a ∩ D := hw ▸ mem_singleton_self w
                  have hwa : w ≠ a := ne_of_mem_erase (mem_inter.mp hwm).1
                  have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_of_mem_erase (mem_inter.mp hwm).1)).1
                  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU, hDr⟩, ?_⟩
                  simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                  exact mem_kept_of_two hv_in hvw hva hwa
                    (hD_not_earProp D hDU (mem_inter.mp hwm).2) (hswap_out D hDU haD hbD)
                have hdisj : Disjoint G2 G1 := Finset.disjoint_left.mpr fun D h2 h1 => by
                  have h2c := (mem_filter.mp h2).2
                  obtain ⟨h1c, _, haD⟩ := (mem_filter.mp h1).2
                  have heq : N_U v ∩ D = (N_U v).erase a ∩ D := by
                    ext w; simp only [mem_inter, mem_erase]
                    exact ⟨fun ⟨hwN, hwD⟩ => ⟨⟨fun h => haD (h ▸ hwD), hwN⟩, hwD⟩, fun ⟨⟨_, hwN⟩, hwD⟩ => ⟨hwN, hwD⟩⟩
                  rw [heq] at h2c; omega
                have hG1_eq : G1 = (((U.erase v).erase a).powersetCard s.r).filter
                    (fun D => ((N_U v).erase a ∩ D).card = 1 ∧ b ∈ D) := by
                  ext D; simp only [G1, A, mem_filter, mem_powersetCard]
                  constructor
                  · rintro ⟨⟨hDsub, hDr⟩, h1, hbD, haD⟩
                    exact ⟨⟨fun w hw => mem_erase.mpr ⟨fun h => haD (h ▸ hw), hDsub hw⟩, hDr⟩, h1, hbD⟩
                  · rintro ⟨⟨hDsub, hDr⟩, h1, hbD⟩
                    exact ⟨⟨hDsub.trans (erase_subset ..), hDr⟩, h1, hbD, fun h => (mem_erase.mp (hDsub h)).1 rfl⟩
                have hG1_card : G1.card = if s.r < 2 then 0 else (k - 1) * chooseF (n - 2 - k) (s.r - 2) := by
                  rw [hG1_eq]
                  have hsub' : (N_U v).erase a ⊆ (U.erase v).erase a := erase_subset_erase a hNU_sub
                  have hba : b ≠ a := fun h => hbN (h ▸ haN)
                  have hbU' : b ∈ (U.erase v).erase a := mem_erase.mpr ⟨hba, hbU⟩
                  have hbN' : b ∉ (N_U v).erase a := fun h => hbN (mem_of_mem_erase h)
                  rw [card_powersetCard_one_hit_with_mem hsub' hbU' hbN']
                  by_cases hr2 : s.r < 2
                  · rw [ite_eq_left hr2, ite_eq_left hr2]
                  · rw [ite_eq_right hr2, ite_eq_right hr2, card_erase_of_mem haN,
                      card_erase_of_mem (mem_sdiff.mpr ⟨hbU', hbN'⟩), card_sdiff_of_subset hsub',
                      card_erase_of_mem (hNU_sub haN), card_erase_of_mem hvU, card_erase_of_mem haN,
                      hU_card, chooseF_eq]
                    have : n - 1 - 1 - (k - 1) - 1 = n - 2 - k := by omega
                    rw [this]
                have := card_le_card (union_subset hG2_sub hG1_sub)
                rw [card_union_of_disjoint hdisj, hG2_card, hG1_card] at this
                exact this
              · rw [ite_eq_right hu1]
                -- `u = 2`: `x ∈ N_U v ∧ y ∈ N_U v`!
                have hu2 : u = 2 := by
                  have : u ≤ 2 := by
                    have hsub : (N_U v).filter (fun w => w = x ∨ w = y) ⊆ {x, y} := fun w hw => by
                      rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
                    exact (card_le_card hsub).trans card_le_two
                  omega
                have hsub2 : (N_U v).filter (fun w => w = x ∨ w = y) ⊆ {x, y} := fun w hw => by
                  rcases (mem_filter.mp hw).2 with rfl | rfl <;> simp
                have heq2 : (N_U v).filter (fun w => w = x ∨ w = y) = {x, y} :=
                  eq_of_subset_of_card_le hsub2 (by rw [card_pair hxy.ne]; change 2 ≤ u; omega)
                have hxN : x ∈ N_U v := by
                  have hxm : x ∈ (N_U v).filter fun w => w = x ∨ w = y := heq2.symm ▸ (by simp)
                  exact (mem_filter.mp hxm).1
                have hyN : y ∈ N_U v := by
                  have hym : y ∈ (N_U v).filter fun w => w = x ∨ w = y := heq2.symm ▸ (by simp)
                  exact (mem_filter.mp hym).1
                have hvx_a : G.Adj v x := (G.mem_neighborFinset ..).mp (mem_inter.mp hxN).1
                have hvy_a : G.Adj v y := (G.mem_neighborFinset ..).mp (mem_inter.mp hyN).1
                let Gx := A.filter fun D => N_U v ∩ D = {x}
                let Gy := A.filter fun D => N_U v ∩ D = {y}
                have hGx_sub : Gx ⊆ draws.filter fun D => credit v D := by
                  intro D hD
                  obtain ⟨hDp, hix⟩ := mem_filter.mp hD
                  obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                  have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                  have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                  have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                    ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                  have hxD : x ∈ D := (mem_inter.mp (hix ▸ mem_singleton_self x)).2
                  have hyD : y ∉ D := fun h => hxy.ne.symm (mem_singleton.mp (hix ▸ mem_inter.mpr ⟨hyN, h⟩))
                  have hy_out : y ∉ earProp D := fun h => ((hmem_earProp_U D hDU y hyU).mp h).2.1 ⟨rfl, hxD, hyD⟩
                  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU, hDr⟩, ?_⟩
                  simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                  exact mem_kept_of_two hv_in hvx_a hvy_a hxy.ne (hD_not_earProp D hDU hxD) hy_out
                have hGy_sub : Gy ⊆ draws.filter fun D => credit v D := by
                  intro D hD
                  obtain ⟨hDp, hiy⟩ := mem_filter.mp hD
                  obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                  have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                  have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                  have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                    ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                  have hyD : y ∈ D := (mem_inter.mp (hiy ▸ mem_singleton_self y)).2
                  have hxD : x ∉ D := fun h => hxy.ne (mem_singleton.mp (hiy ▸ mem_inter.mpr ⟨hxN, h⟩))
                  have hx_out : x ∉ earProp D := fun h => ((hmem_earProp_U D hDU x hxU).mp h).2.2 ⟨rfl, hyD, hxD⟩
                  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU, hDr⟩, ?_⟩
                  simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                  exact mem_kept_of_two hv_in hvx_a hvy_a hxy.ne hx_out (hD_not_earProp D hDU hyD)
                have hd1 : Disjoint G2 Gx := Finset.disjoint_left.mpr fun D h2 hx' => by
                  have := (mem_filter.mp h2).2; rw [(mem_filter.mp hx').2, card_singleton] at this; omega
                have hd2 : Disjoint (G2 ∪ Gx) Gy := Finset.disjoint_left.mpr fun D h hy' => by
                  have hiy := (mem_filter.mp hy').2
                  rcases mem_union.mp h with h2 | hx'
                  · have := (mem_filter.mp h2).2; rw [hiy, card_singleton] at this; omega
                  · have := (mem_filter.mp hx').2.symm.trans hiy
                    have : x ∈ ({y} : Finset α) := this ▸ mem_singleton_self x
                    exact hxy.ne (mem_singleton.mp this)
                have hGx_card : Gx.card = if s.r = 0 then 0 else chooseF (n - 1 - k) (s.r - 1) := by
                  rw [card_powersetCard_inter_eq_singleton hNU_sub hxN, card_sdiff_of_subset hNU_sub,
                    card_erase_of_mem hvU, hU_card]
                  by_cases hr0 : s.r = 0 <;> simp [hr0, chooseF_eq, hkv]
                have hGy_card : Gy.card = if s.r = 0 then 0 else chooseF (n - 1 - k) (s.r - 1) := by
                  rw [card_powersetCard_inter_eq_singleton hNU_sub hyN, card_sdiff_of_subset hNU_sub,
                    card_erase_of_mem hvU, hU_card]
                  by_cases hr0 : s.r = 0 <;> simp [hr0, chooseF_eq, hkv]
                have := card_le_card (union_subset (union_subset hG2_sub hGx_sub) hGy_sub)
                rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hG2_card, hGx_card, hGy_card] at this
                have hcc : creditCnt v = (draws.filter fun D => credit v D).card := rfl
                by_cases hr0 : s.r = 0 <;> simp only [hr0, ↓reduceIte] at this ⊢ <;> omega
          -- Now apply `huns_jku'` at `j = 0`!
          rw [ite_eq_left hj0] at huns_jku'
          rw [hvep_eq, hvextra_eq, hvw_eq, hvaF_eq, hj0]
          have hvc_eq : vc v = if u = 2 then 1 else 0 := by
            simp only [vc, hvep, not_false_eq_true, true_and, huv]
          rw [hvc_eq]
          have hdk : k + 0 = d := by omega
          by_cases hu1e : u = 1 ∧ useExc = true
          · have hact_b : (decide (u = 1) && useExc) = true := by simp [hu1e.1, hu1e.2]
            rw [ite_eq_left hact_b, Bool.and_eq_true] at huns_jku'
            obtain ⟨hokNE, hokEX⟩ := huns_jku'
            have hq0_raw : coreNeighbors G x ∩ coreNeighbors G y = ∅ := by
              have hq0 : s.q = 0 := by simp [useExc] at hu1e; exact hu1e.2.1
              rw [hq0] at hq; exact card_eq_zero.mp (by omega)
            have hlow_f : s.low = false := by simp [useExc] at hu1e; exact hu1e.2.2
            by_cases hex : isExcFor G x v ∨ isExcFor G y v
            · have hvexc1 : vexc v = 1 := by simp [vexc, hu1e.2, hvep, hb0, hjv, hj0, huv, hu1e.1, hex]
              have hcapEX : (coreTri G v).card ≤ chooseF (d - 1) 2 + 1 := by
                rw [chooseF_eq]
                rcases hex with ⟨hvx_a, _, hall⟩ | ⟨hvy_a, _, hall⟩
                · exact ear_exceptional_q0_cap G (mem_filter.mpr ⟨hx, hvx_a⟩) hall
                · exact ear_exceptional_q0_cap G (mem_filter.mpr ⟨hy, hvy_a⟩) hall
              have hcap_tot : rk.number ≤ min (min (chooseF d 2) (chooseF k 2 + 0)) (chooseF (d - 1) 2 + 1) := by
                refine hrk_le.trans (le_min ?_ (by omega))
                simpa [hj0] using hbase_cap
              rw [hvexc1]
              have hbd := apply_opt' _ false _ (by simpa [hj0, hdk, hu1e.1] using hokEX)
                (by simpa [hdk] using hcap_tot) (fun hlt hr2 => (hvep (hlow_is_ep hlt hr2)).elim)
              have : Int.ofNat (delayedF n s.r k 0 false + earSwapGain0 n s.r k 1) ≤ Int.ofNat (creditCnt v) := by
                have := hcred0; rw [hu1e.1] at this; exact Int.ofNat_le.mpr this
              simp only [Int.ofNat_eq_natCast, Nat.cast_add] at this
              simpa [hu1e.1] using hbd.trans (by linarith)
            · have hvexc0 : vexc v = 0 := by simp [vexc, hu1e.2, hvep, hb0, hjv, hj0, huv, hu1e.1, hex]
              have hnot_low_x : ¬ (G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) := fun h => by
                rw [hlow] at hlow_f; exact Bool.noConfusion ((decide_eq_true (Or.inl h)).symm.trans hlow_f)
              have hnot_low_y : ¬ (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1) := fun h => by
                rw [hlow] at hlow_f; exact Bool.noConfusion ((decide_eq_true (Or.inr h)).symm.trans hlow_f)
              have hcapNE : (coreTri G v).card ≤ 3 * (d - 1) / 2 := by
                obtain ⟨a, b, hab_eq, _, _, _, hva, hvb, _⟩ := hu1_ends hu1e.1
                have ha_mem : a ∈ ({x, y} : Finset α) := hab_eq ▸ by simp
                simp only [mem_insert, mem_singleton] at ha_mem
                rcases ha_mem with ha | ha <;> subst a
                · have hby : b = y := by
                    have : b ∈ ({x, y} : Finset α) := hab_eq ▸ by simp
                    simp only [mem_insert, mem_singleton] at this
                    exact this.resolve_left (fun h => hvb (h ▸ hva))
                  subst b
                  exact ear_q0_not_exc_cap G hE he₁ hx hy hvC hvx hvy he₁x he₁y hxy hNe₁ hva hvb
                    hq0_raw hnot_low_y (fun h => hex (Or.inl h)) hnopiv hno_dbl_pair
                · have hbx : b = x := by
                    have : b ∈ ({x, y} : Finset α) := hab_eq ▸ by simp
                    simp only [mem_insert, mem_singleton] at this
                    exact this.resolve_right (fun h => hvb (h ▸ hva))
                  subst b
                  exact ear_q0_not_exc_cap G hE he₁ hy hx hvC hvy hvx he₁y he₁x hxy.symm
                    (hNe₁.trans (pair_comm _ _)) hva hvb (by rw [Finset.inter_comm]; exact hq0_raw)
                    hnot_low_x (fun h => hex (Or.inr h)) hnopiv hno_dbl_pair
              have hcap_tot : rk.number ≤ min (min (chooseF d 2) (chooseF k 2 + 0)) (3 * (d - 1) / 2) := by
                refine hrk_le.trans (le_min ?_ (by omega))
                simpa [hj0] using hbase_cap
              rw [hvexc0]
              have hbd := apply_opt' _ false _ (by simpa [hj0, hdk, hu1e.1] using hokNE)
                (by simpa [hdk] using hcap_tot) (fun hlt hr2 => (hvep (hlow_is_ep hlt hr2)).elim)
              have : Int.ofNat (delayedF n s.r k 0 false + earSwapGain0 n s.r k 1) ≤ Int.ofNat (creditCnt v) := by
                have := hcred0; rw [hu1e.1] at this; exact Int.ofNat_le.mpr this
              simp only [Int.ofNat_eq_natCast, Nat.cast_add] at this
              simpa [hu1e.1] using hbd.trans (by linarith)
          · have hvexc0 : vexc v = 0 := by
              by_cases hu : useExc = true
              · have hu_ne1 : u ≠ 1 := fun h => hu1e ⟨h, hu⟩
                simp only [vexc, hu, ↓reduceIte, ite_eq_right hvep]
                split_ifs with c
                · exact absurd c.2.2.1 hu_ne1
                · rfl
              · simp [vexc, hu]
            have hcond_f : (u = 1 && useExc) = false := by
              by_cases h1 : u = 1
              · by_cases h2 : useExc = true
                · exact (hu1e ⟨h1, h2⟩).elim
                · simp [h1, Bool.eq_false_iff.mpr h2]
              · simp [h1]
            simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at huns_jku'
            have hpin := ear_pin_cap G hE he₁ hx hy hvC hvx hvy he₁x he₁y hxy hNe₁ hnopiv hno_dbl_pair
            dsimp only at hpin
            rw [← hu_eq_cn, ← hq, ← hlow] at hpin
            change (coreTri G v).card ≤ pinCap d u s.q s.low at hpin
            have hcap_tot : rk.number ≤ min (min (chooseF d 2) (chooseF k 2 + 0)) (pinCap d u s.q s.low) := by
              refine hrk_le.trans (le_min ?_ (by omega))
              simpa [hj0] using hbase_cap
            rw [hvexc0]
            have hbd := apply_opt' _ false _ (by simpa [hj0, hdk] using huns_jku')
              (by simpa [hdk] using hcap_tot) (fun hlt hr2 => (hvep (hlow_is_ep hlt hr2)).elim)
            have : Int.ofNat (delayedF n s.r k 0 false + earSwapGain0 n s.r k u) ≤ Int.ofNat (creditCnt v) :=
              Int.ofNat_le.mpr hcred0
            simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_zero] at this hbd ⊢; linarith
        · -- Subcase `j ≥ 1`:
          have hvexc0 : vexc v = 0 := by
            by_cases hu : useExc = true
            · simp only [vexc, hu, ↓reduceIte, ite_eq_right hvep]
              split_ifs with c
              · exact absurd c.2.1 hj0
              · rfl
            · simp [vexc, hu]
          have hvc_eq : vc v = if u = 2 then 1 else 0 := by
            simp only [vc, hvep, not_false_eq_true, true_and, huv]
          by_cases hj1 : j = 1
          · -- Subcase `j = 1`:
            obtain ⟨q', hq'eq⟩ := card_eq_one.mp hj1
            have hq'Pv : q' ∈ P_v v := hq'eq ▸ mem_singleton_self q'
            have hq'P := (mem_filter.mp hq'Pv).1; have hvq' := (mem_filter.mp hq'Pv).2
            have hq_t2 := hE.ge_two q' (hpiv_sub hq'P)
            have hNq'U := (hpiv_NU q' hq'P).1
            have hov_ge1 : 1 ≤ (N_U v ∩ G.neighborFinset q').card := hpiv_ov_ge1 q' hq'P v hvq'
            have hov_le2 : (N_U v ∩ G.neighborFinset q').card ≤ 2 := by
              have hsub : N_U v ∩ G.neighborFinset q' ⊆ (G.neighborFinset q').erase v := fun w hw =>
                mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm,
                  (mem_inter.mp hw).2⟩
              have := card_le_card hsub
              rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm), (hpiv_NU q' hq'P).2] at this
              exact this
            -- Credit lower bound for `j = 1`:
            have hcred1 (wk : Bool) (hwk : wk = false → (N_U v ∩ G.neighborFinset q').card = 2) :
                delayedF n s.r k 1 wk + (if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0) ≤
                  creditCnt v := by
              let A := (U.erase v).powersetCard s.r
              let F0 := A.filter fun D => ¬ credit v D ∧ (N_U v ∩ D).card = 0
              let F1 := A.filter fun D => ¬ credit v D ∧ (N_U v ∩ D).card = 1
              -- Failure with `|N_U v ∩ D| ≥ 2` is impossible!
              have hmaster : A.card ≤ creditCnt v + F0.card + F1.card := by
                have hpart : (A.filter fun D => credit v D).card + (A.filter fun D => ¬ credit v D).card = A.card :=
                  card_filter_add_card_filter_not ..
                have hcr_le : (A.filter fun D => credit v D).card ≤ creditCnt v :=
                  card_le_card fun D hD => mem_filter.mpr ⟨mem_powersetCard.mpr
                    ⟨(mem_powersetCard.mp (mem_filter.mp hD).1).1.trans (erase_subset ..),
                      (mem_powersetCard.mp (mem_filter.mp hD).1).2⟩, (mem_filter.mp hD).2⟩
                have hsub : (A.filter fun D => ¬ credit v D) ⊆ F0 ∪ F1 := by
                  intro D hD
                  obtain ⟨hDp, hnc⟩ := mem_filter.mp hD
                  obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                  have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                  have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                  by_cases h0 : (N_U v ∩ D).card = 0
                  · exact mem_union_left _ (mem_filter.mpr ⟨hDp, hnc, h0⟩)
                  · by_cases h1 : (N_U v ∩ D).card = 1
                    · exact mem_union_right _ (mem_filter.mpr ⟨hDp, hnc, h1⟩)
                    · exfalso; apply hnc
                      have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                        ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := one_lt_card.mp (show 1 < (N_U v ∩ D).card by omega)
                      simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                      exact mem_kept_of_two hv_in
                        ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₁).1).1)
                        ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₂).1).1) hne
                        (hD_not_earProp D hDU (mem_inter.mp hw₁).2) (hD_not_earProp D hDU (mem_inter.mp hw₂).2)
                have hle := (card_le_card hsub).trans (card_union_le F0 F1)
                omega
              -- Bound `F0.card`:
              have hF0_le : F0.card + (if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0) ≤
                  chooseF (n - 1 - k) s.r := by
                by_cases hu1r : u = 1 ∧ 0 < s.r
                · simp only [hu1r.1, hu1r.2, Bool.and_self]
                  obtain ⟨a, b, _, haN, hbU, hbN, hva, _, hswap_out⟩ := hu1_ends hu1r.1
                  -- Any `D ∈ F0` MUST avoid `b` (else `a` is swapped out, and `q' ∉ earProp D`, so `{q', a}` supports `v`!)
                  have hF0_sub : F0 ⊆ (((U.erase v) \ N_U v).erase b).powersetCard s.r := by
                    intro D hD
                    obtain ⟨hDp, hnc, h0⟩ := mem_filter.mp hD
                    obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                    have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                    have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                    have hdisj : N_U v ∩ D = ∅ := card_eq_zero.mp h0
                    have hbD : b ∉ D := fun hbD => by
                      apply hnc
                      have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                        ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                      have haD : a ∉ D := fun haD => notMem_empty a (hdisj ▸ mem_inter.mpr ⟨haN, haD⟩)
                      have hq_out : q' ∉ earProp D := fun hq_in => by
                        have h2D := (hpiv_kept D hDU q' hq'P).mp hq_in
                        obtain ⟨w, hw⟩ := card_pos.mp hov_ge1
                        have hwD : w ∉ D := fun hwD => notMem_empty w (hdisj ▸ mem_inter.mpr ⟨(mem_inter.mp hw).1, hwD⟩)
                        have hvw : w ≠ v := ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm
                        have hsub1 : G.neighborFinset q' ∩ D ⊆ (G.neighborFinset q').erase v \ {w} := fun z hz => by
                          obtain ⟨hzq, hzD⟩ := mem_inter.mp hz
                          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvD (h ▸ hzD), hzq⟩,
                            by simp [show z ≠ w from fun h => hwD (h ▸ hzD)]⟩
                        have hle1 := card_le_card hsub1
                        rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvw, (mem_inter.mp hw).2⟩)),
                          card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm),
                          (hpiv_NU q' hq'P).2, card_singleton] at hle1
                        omega
                      have hqa : q' ≠ a := fun h => (mem_sdiff.mp (mem_inter.mp haN).2).2 (h ▸ hq'P)
                      simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                      exact mem_kept_of_two hv_in hvq' hva hqa hq_out (hswap_out D hDU haD hbD)
                    refine mem_powersetCard.mpr ⟨fun w hwD => mem_erase.mpr
                      ⟨fun h => hbD (h ▸ hwD), mem_sdiff.mpr ⟨hDsub hwD, fun hwN =>
                        notMem_empty w (hdisj ▸ mem_inter.mpr ⟨hwN, hwD⟩)⟩⟩, hDr⟩
                  have hle := card_le_card hF0_sub
                  rw [card_powersetCard, card_erase_of_mem (mem_sdiff.mpr ⟨hbU, hbN⟩),
                    card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card] at hle
                  have hsub_eq : n - 1 - (N_U v).card - 1 = n - 2 - k := by change n - 1 - k - 1 = n - 2 - k; omega
                  rw [hsub_eq] at hle
                  have hpas : (n - 1 - k).choose s.r = (n - 2 - k).choose s.r + (n - 2 - k).choose (s.r - 1) := by
                    have hpos1 : 1 ≤ n - 1 - k := by
                      have := card_pos.mpr ⟨b, mem_sdiff.mpr ⟨hbU, hbN⟩⟩
                      rw [card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card] at this
                      change 0 < n - 1 - k at this; omega
                    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.r ≠ 0)
                    have heq : n - 1 - k = (n - 2 - k) + 1 := by omega
                    rw [hr', heq, Nat.choose_succ_succ]; simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; omega
                  rw [chooseF_eq, chooseF_eq, hpas]; (try simp only [decide_true, ↓reduceIte]); omega
                · have hcf : (u = 1 && 0 < s.r) = false := by
                    by_cases h1 : u = 1
                    · have h2 : ¬ (0 < s.r) := fun h => hu1r ⟨h1, h⟩
                      simp [h1, h2]
                    · simp [h1]
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte, add_zero]
                  have hsub : F0 ⊆ A.filter (fun D => N_U v ∩ D = ∅) := fun D hD =>
                    mem_filter.mpr ⟨(mem_filter.mp hD).1, card_eq_zero.mp (mem_filter.mp hD).2.2⟩
                  refine (card_le_card hsub).trans ?_
                  rw [card_powersetCard_disj hNU_sub, card_sdiff_of_subset hNU_sub,
                    card_erase_of_mem hvU, hU_card, chooseF_eq]
              -- Bound `F1.card`:
              have hF1_le : F1.card ≤ if wk && 2 ≤ s.r then chooseF (n - 2 - k) (s.r - 2) else 0 := by
                by_cases hwk_f : wk = false
                · simp only [hwk_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  have hov2 := hwk hwk_f
                  apply Nat.le_of_eq; apply card_eq_zero.mpr; rw [filter_eq_empty_iff]
                  intro D hDp ⟨hnc, h1⟩
                  obtain ⟨hDsub, _⟩ := mem_powersetCard.mp hDp
                  have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                  have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                  have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                    ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                  obtain ⟨w, hw⟩ := card_eq_one.mp h1
                  have hwm : w ∈ N_U v ∩ D := hw ▸ mem_singleton_self w
                  have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
                  have hq_out : q' ∉ earProp D := fun hq_in => by
                    have h2D := (hpiv_kept D hDU q' hq'P).mp hq_in
                    have hsub_ov : N_U v ∩ G.neighborFinset q' ⊆ (G.neighborFinset q').erase v := fun z hz =>
                      mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hz).1).1).ne.symm,
                        (mem_inter.mp hz).2⟩
                    have heq_ov : N_U v ∩ G.neighborFinset q' = (G.neighborFinset q').erase v :=
                      eq_of_subset_of_card_le hsub_ov (by
                        rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm), (hpiv_NU q' hq'P).2]; omega)
                    have hsubD : G.neighborFinset q' ∩ D ⊆ N_U v ∩ D := fun z hz => by
                      obtain ⟨hzq, hzD⟩ := mem_inter.mp hz
                      have hz_er : z ∈ (G.neighborFinset q').erase v := mem_erase.mpr ⟨fun h => hvD (h ▸ hzD), hzq⟩
                      exact mem_inter.mpr ⟨(mem_inter.mp (heq_ov.symm ▸ hz_er)).1, hzD⟩
                    have := card_le_card hsubD; omega
                  have hqw : q' ≠ w := fun h => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
                  apply hnc; simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                  exact mem_kept_of_two hv_in hvq' hvw hqw hq_out (hD_not_earProp D hDU (mem_inter.mp hwm).2)
                · have hwk_t : wk = true := Bool.eq_true_of_not_eq_false hwk_f
                  by_cases hov2 : (N_U v ∩ G.neighborFinset q').card = 2
                  · -- Even better: `F1 = ∅`!
                    have h0 : F1.card = 0 := by
                      apply card_eq_zero.mpr; rw [filter_eq_empty_iff]
                      intro D hDp ⟨hnc, h1⟩
                      obtain ⟨hDsub, _⟩ := mem_powersetCard.mp hDp
                      have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                      have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                      have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                        ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                      obtain ⟨w, hw⟩ := card_eq_one.mp h1
                      have hwm : w ∈ N_U v ∩ D := hw ▸ mem_singleton_self w
                      have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
                      have hq_out : q' ∉ earProp D := fun hq_in => by
                        have h2D := (hpiv_kept D hDU q' hq'P).mp hq_in
                        have hsub_ov : N_U v ∩ G.neighborFinset q' ⊆ (G.neighborFinset q').erase v := fun z hz =>
                          mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hz).1).1).ne.symm,
                            (mem_inter.mp hz).2⟩
                        have heq_ov : N_U v ∩ G.neighborFinset q' = (G.neighborFinset q').erase v :=
                          eq_of_subset_of_card_le hsub_ov (by
                            rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm), (hpiv_NU q' hq'P).2]; omega)
                        have hsubD : G.neighborFinset q' ∩ D ⊆ N_U v ∩ D := fun z hz => by
                          obtain ⟨hzq, hzD⟩ := mem_inter.mp hz
                          have hz_er : z ∈ (G.neighborFinset q').erase v := mem_erase.mpr ⟨fun h => hvD (h ▸ hzD), hzq⟩
                          exact mem_inter.mpr ⟨(mem_inter.mp (heq_ov.symm ▸ hz_er)).1, hzD⟩
                        have := card_le_card hsubD; omega
                      have hqw : q' ≠ w := fun h => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
                      apply hnc; simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                      exact mem_kept_of_two hv_in hvq' hvw hqw hq_out (hD_not_earProp D hDU (mem_inter.mp hwm).2)
                    rw [h0]; exact Nat.zero_le _
                  · have hov1 : (N_U v ∩ G.neighborFinset q').card = 1 := by omega
                    obtain ⟨w₁, hw₁_eq⟩ := card_eq_one.mp hov1
                    have hw₁m : w₁ ∈ N_U v ∩ G.neighborFinset q' := hw₁_eq ▸ mem_singleton_self w₁
                    have hw₁N : w₁ ∈ N_U v := (mem_inter.mp hw₁m).1
                    have hw₁q : w₁ ∈ G.neighborFinset q' := (mem_inter.mp hw₁m).2
                    have hvw₁ : w₁ ≠ v := ((G.mem_neighborFinset ..).mp (mem_inter.mp hw₁N).1).ne.symm
                    have hrem1 : (((G.neighborFinset q').erase v).erase w₁).card = 1 := by
                      rw [card_erase_of_mem (mem_erase.mpr ⟨hvw₁, hw₁q⟩),
                        card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm), (hpiv_NU q' hq'P).2]
                    obtain ⟨w₂, hw₂_eq⟩ := card_eq_one.mp hrem1
                    have hw₂m : w₂ ∈ ((G.neighborFinset q').erase v).erase w₁ := hw₂_eq ▸ mem_singleton_self w₂
                    have hw21 : w₂ ≠ w₁ := ne_of_mem_erase hw₂m
                    have hw2v : w₂ ≠ v := ne_of_mem_erase (mem_of_mem_erase hw₂m)
                    have hw₂q : w₂ ∈ G.neighborFinset q' := mem_of_mem_erase (mem_of_mem_erase hw₂m)
                    have hw₂U : w₂ ∈ U.erase v := mem_erase.mpr ⟨hw2v, hNq'U hw₂q⟩
                    have hw₂nN : w₂ ∉ N_U v := fun h => hw21 (mem_singleton.mp (hw₁_eq ▸ mem_inter.mpr ⟨h, hw₂q⟩))
                    have hNq'_eq : (G.neighborFinset q').erase v = {w₁, w₂} := by
                      rw [← insert_erase (mem_erase.mpr ⟨hvw₁, hw₁q⟩), hw₂_eq]
                    -- Every `D ∈ F1` MUST have `N_U v ∩ D = {w₁}` AND `w₂ ∈ D`!
                    have hF1_sub : F1 ⊆ ((((U.erase v) \ N_U v).erase w₂).powersetCard (s.r - 2)).image
                        (fun E => insert w₁ (insert w₂ E)) := by
                      intro D hD
                      obtain ⟨hDp, hnc, h1⟩ := mem_filter.mp hD
                      obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                      have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                      have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                      have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                        ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                      obtain ⟨w, hw⟩ := card_eq_one.mp h1
                      have hwm : w ∈ N_U v ∩ D := hw ▸ mem_singleton_self w
                      have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
                      have hq_in : q' ∈ earProp D := by
                        by_contra hq_out
                        have hqw : q' ≠ w := fun h => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
                        apply hnc; simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                        exact mem_kept_of_two hv_in hvq' hvw hqw hq_out (hD_not_earProp D hDU (mem_inter.mp hwm).2)
                      have h2D := (hpiv_kept D hDU q' hq'P).mp hq_in
                      have hsub12 : G.neighborFinset q' ∩ D ⊆ {w₁, w₂} := fun z hz => by
                        obtain ⟨hzq, hzD⟩ := mem_inter.mp hz
                        exact hNq'_eq ▸ mem_erase.mpr ⟨fun h => hvD (h ▸ hzD), hzq⟩
                      have heq12 : G.neighborFinset q' ∩ D = {w₁, w₂} :=
                        eq_of_subset_of_card_le hsub12 (by rw [card_pair hw21.symm]; omega)
                      have hw₁D : w₁ ∈ D := by
                        have hm1 : w₁ ∈ G.neighborFinset q' ∩ D := heq12.symm ▸ (by simp)
                        exact (mem_inter.mp hm1).2
                      have hw₂D : w₂ ∈ D := by
                        have hm2 : w₂ ∈ G.neighborFinset q' ∩ D := heq12.symm ▸ (by simp)
                        exact (mem_inter.mp hm2).2
                      have hww1 : w = w₁ := (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hw₁N, hw₁D⟩)).symm
                      subst w
                      have hw₂Dw1 : w₂ ∈ D.erase w₁ := mem_erase.mpr ⟨hw21, hw₂D⟩
                      refine mem_image.mpr ⟨(D.erase w₁).erase w₂, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
                      · intro z hz
                        have hzw2 := ne_of_mem_erase hz
                        have hzw1 := ne_of_mem_erase (mem_of_mem_erase hz)
                        have hzD := mem_of_mem_erase (mem_of_mem_erase hz)
                        have hznN : z ∉ N_U v := fun hzN => hzw1 (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hzN, hzD⟩))
                        exact mem_erase.mpr ⟨hzw2, mem_sdiff.mpr ⟨hDsub hzD, hznN⟩⟩
                      · rw [card_erase_of_mem hw₂Dw1, card_erase_of_mem hw₁D, hDr]; omega
                      · rw [insert_erase hw₂Dw1, insert_erase hw₁D]
                    by_cases hr2 : 2 ≤ s.r
                    · simp only [hwk_t, Bool.true_and, decide_eq_true hr2, ↓reduceIte]
                      refine (card_le_card hF1_sub).trans (card_image_le.trans ?_)
                      rw [card_powersetCard, card_erase_of_mem (mem_sdiff.mpr ⟨hw₂U, hw₂nN⟩),
                        card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card, chooseF_eq]
                      have hsub_eq : n - 1 - (N_U v).card - 1 = n - 2 - k := by change n - 1 - k - 1 = n - 2 - k; omega
                      rw [hsub_eq]
                    · simp only [hwk_t, hr2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      apply Nat.le_of_eq; apply card_eq_zero.mpr; rw [filter_eq_empty_iff]
                      intro D hDp ⟨hnc, h1⟩
                      obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                      have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                      have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                      have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                        ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                      obtain ⟨w, hw⟩ := card_eq_one.mp h1
                      have hwm : w ∈ N_U v ∩ D := hw ▸ mem_singleton_self w
                      have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hwm).1).1
                      have hq_out : q' ∉ earProp D := fun hq_in => by
                        have h2D := (hpiv_kept D hDU q' hq'P).mp hq_in
                        have hleD : (G.neighborFinset q' ∩ D).card ≤ D.card := card_le_card inter_subset_right
                        omega
                      have hqw : q' ≠ w := fun h => (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hwm).1).2).2 (h ▸ hq'P)
                      apply hnc; simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                      exact mem_kept_of_two hv_in hvq' hvw hqw hq_out (hD_not_earProp D hDU (mem_inter.mp hwm).2)
              have hA_card : A.card = chooseF (n - 1) s.r := by
                rw [card_powersetCard, card_erase_of_mem hvU, hU_card, chooseF_eq]
              unfold delayedF; simp only [one_ne_zero, ↓reduceIte]
              have hW : chooseF (n - 1 - k) s.r + (if (wk && decide (2 ≤ s.r)) = true then
                  chooseF (n - 2 - k) (s.r - 2) else 0) ≤ chooseF (n - 1) s.r := by
                have hk3 : 3 ≤ k := by omega
                simp only [chooseF_eq]
                split_ifs with hw
                · have hr2 : 2 ≤ s.r := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.2
                  have e : n - 2 - k = n - 1 - k - 1 := by omega
                  rw [e]; exact choose_two_step_le (by omega) hr2
                · simp only [add_zero]; exact Nat.choose_le_choose _ (by omega)
              rw [hA_card] at hmaster; omega
            -- Apply `huns_jku'` at `j = 1`!
            rw [ite_eq_right hj0, ite_eq_left hj1] at huns_jku'
            rw [hvep_eq, hvextra_eq, hvaF_eq, hvexc0, hvc_eq, hj1]
            have hdk : k + 1 = d := by omega
            by_cases hov1 : (N_U v ∩ G.neighborFinset q').card = 1
            · -- Weak overlap 1! Must have `has2 = true` AND `k + 1 ≤ n - 1`!
              have hvw1 : vweak v = 1 := ite_eq_left ⟨hvep, hb0, hj1, q', hq'Pv, hov1⟩
              have hhas2 : has2 = true := by
                simp only [has2, List.contains_eq_mem, decide_eq_true_eq]
                have ht2 : G.numTrianglesAtVertex q' = 2 := by
                  rcases hpiv_in23 q' hq'P with ht2 | ht3
                  · exact ht2
                  · have := hpiv_ov_t3 q' hq'P v hvq' ht3; omega
                exact hpiv_list.2.2 2 (mem_image.mpr ⟨q', hq'P, ht2⟩)
              have hk1_le : k + 1 ≤ n - 1 := by
                have hdiff : ((G.neighborFinset q').erase v \ N_U v).Nonempty := by
                  apply card_pos.mp
                  have hsub : N_U v ∩ G.neighborFinset q' = N_U v ∩ (G.neighborFinset q').erase v := by
                    ext w; simp only [mem_inter, mem_erase]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((G.mem_neighborFinset ..).mp (mem_inter.mp h1).1).ne.symm, h2⟩,
                      fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
                  have hcard2 : ((G.neighborFinset q').erase v).card = 2 := by
                    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvq'.symm), (hpiv_NU q' hq'P).2]
                  have := card_sdiff_add_card_inter ((G.neighborFinset q').erase v) (N_U v)
                  rw [inter_comm, ← hsub, hov1, hcard2] at this; omega
                obtain ⟨w₂, hw₂⟩ := hdiff
                have hw₂U : w₂ ∈ (U.erase v) \ N_U v := mem_sdiff.mpr
                  ⟨mem_erase.mpr ⟨ne_of_mem_erase (mem_sdiff.mp hw₂).1,
                    hNq'U (mem_of_mem_erase (mem_sdiff.mp hw₂).1)⟩, (mem_sdiff.mp hw₂).2⟩
                have := card_pos.mpr ⟨w₂, hw₂U⟩
                rw [card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card] at this; omega
              simp only [hhas2, hk1_le, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at huns_jku'
              have hokW := huns_jku'.2
              have hcapW : rk.number ≤ min (min (chooseF d 2) (chooseF k 2 + 2)) (chooseF k 2 + 1) := by
                refine hrk_le.trans (le_min ?_ (by have := hcoreTri_weak hj1 q' hq'Pv hov1; omega))
                simpa [hj1] using hbase_cap
              have hcred := hcred1 true (fun h => Bool.noConfusion h)
              rw [hvw1]
              have hbd := apply_opt' _ false _ (by simpa [hj1, hdk] using hokW)
                (by simpa [hdk] using hcapW) (fun hlt hr2 => (hvep (hlow_is_ep hlt hr2)).elim)
              have : Int.ofNat (delayedF n s.r k 1 true + (if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0)) ≤
                  Int.ofNat (creditCnt v) := Int.ofNat_le.mpr hcred
              simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_zero, Nat.cast_one, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_ite] at this hbd ⊢; linarith
            · -- Strong overlap 2!
              have hov2 : (N_U v ∩ G.neighborFinset q').card = 2 := by omega
              have hvw0 : vweak v = 0 := ite_eq_right fun ⟨_, _, _, q'', hq''Pv, h1⟩ => by
                have hqq : q'' = q' := mem_singleton.mp (hq'eq ▸ hq''Pv)
                subst q''; omega
              have hokS : checkEarOpt cert.ranks s.low
                  (min (chooseF (k + 1) 2) (chooseF k 2 + 2)) false
                  (Int.ofNat (delayedF n s.r k 1 false + (if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0)) +
                    earFlowVal cert.prices (-Int.ofNat u) 1 0 0 0 0 (if u = 2 then 1 else 0)) = true := by
                by_cases hc : has2 = true ∧ k + 1 ≤ n - 1
                · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at huns_jku'
                  simpa [hj1] using huns_jku'.1
                · have hcf : (has2 && decide (k + 1 ≤ n - 1)) = false := by
                    by_cases h1 : has2 = true
                    · have h2 : ¬ (k + 1 ≤ n - 1) := fun h => hc ⟨h1, h⟩
                      simp [h1, h2]
                    · simp [Bool.eq_false_iff.mpr h1]
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte] at huns_jku'
                  simpa [hj1] using huns_jku'
              have hcapS : rk.number ≤ min (chooseF d 2) (chooseF k 2 + 2) := by
                refine hrk_le.trans ?_; simpa [hj1] using hbase_cap
              have hcred := hcred1 false (fun _ => hov2)
              rw [hvw0]
              have hbd := apply_opt' _ false _ hokS (by simpa [hdk] using hcapS)
                (fun hlt hr2 => (hvep (hlow_is_ep hlt hr2)).elim)
              have : Int.ofNat (delayedF n s.r k 1 false + (if u = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0)) ≤
                  Int.ofNat (creditCnt v) := Int.ofNat_le.mpr hcred
              simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_zero, Nat.cast_one, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_ite] at this hbd ⊢; linarith
          · -- Subcase `j = 2` (since `(pivots G).card ≤ 2`!):
            have hj2 : j = 2 := by have : j ≤ (pivots G).card := card_le_card (filter_subset ..); omega
            have hvw0 : vweak v = 0 := ite_eq_right fun h => by omega
            -- Full credit `chooseF (n - 1) s.r ≤ creditCnt v`!
            have hcred2 : chooseF (n - 1) s.r ≤ creditCnt v := by
              obtain ⟨q₁, q₂, hq12, hPeq⟩ := card_eq_two.mp hj2
              have hq1P : q₁ ∈ pivots G := (mem_filter.mp (hPeq ▸ by simp : q₁ ∈ P_v v)).1
              have hq2P : q₂ ∈ pivots G := (mem_filter.mp (hPeq ▸ by simp : q₂ ∈ P_v v)).1
              have hvq1 : G.Adj v q₁ := (mem_filter.mp (hPeq ▸ by simp : q₁ ∈ P_v v)).2
              have hvq2 : G.Adj v q₂ := (mem_filter.mp (hPeq ▸ by simp : q₂ ∈ P_v v)).2
              -- One of `{q₁, q₂}` has count 3 (overlap 2 with `v`), the other has count 2 (overlap ≥ 1 with `v`)!
              have hex3 : ∃ p₃ p₂, p₃ ∈ pivots G ∧ p₂ ∈ pivots G ∧ p₃ ≠ p₂ ∧
                  G.Adj v p₃ ∧ G.Adj v p₂ ∧
                  (N_U v ∩ G.neighborFinset p₃).card = 2 ∧ 1 ≤ (N_U v ∩ G.neighborFinset p₂).card := by
                have hne_t : G.numTrianglesAtVertex q₁ ≠ G.numTrianglesAtVertex q₂ :=
                  fun h => hq12 (hE.inj_counts (hpiv_sub hq1P) (hpiv_sub hq2P) h)
                rcases hpiv_in23 q₁ hq1P with ht1 | ht1
                · have ht2 : G.numTrianglesAtVertex q₂ = 3 := (hpiv_in23 q₂ hq2P).resolve_left (by omega)
                  exact ⟨q₂, q₁, hq2P, hq1P, hq12.symm, hvq2, hvq1, hpiv_ov_t3 q₂ hq2P v hvq2 ht2, hpiv_ov_ge1 q₁ hq1P v hvq1⟩
                · exact ⟨q₁, q₂, hq1P, hq2P, hq12, hvq1, hvq2, hpiv_ov_t3 q₁ hq1P v hvq1 ht1, hpiv_ov_ge1 q₂ hq2P v hvq2⟩
              obtain ⟨p₃, p₂, hp3, hp2, hp32, hvp3, hvp2, hov3, hov2⟩ := hex3
              have hsub : (U.erase v).powersetCard s.r ⊆ draws.filter (fun D => credit v D) := by
                intro D hD
                obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hD
                have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                  ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hDU, hDr⟩, ?_⟩
                simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                by_cases hp3_in : p₃ ∈ earProp D
                · have h2D := (hpiv_kept D hDU p₃ hp3).mp hp3_in
                  have hsub_ov : N_U v ∩ G.neighborFinset p₃ ⊆ (G.neighborFinset p₃).erase v := fun w hw =>
                    mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw).1).1).ne.symm,
                      (mem_inter.mp hw).2⟩
                  have heq_ov : N_U v ∩ G.neighborFinset p₃ = (G.neighborFinset p₃).erase v :=
                    eq_of_subset_of_card_le hsub_ov (by
                      rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvp3.symm), (hpiv_NU p₃ hp3).2]; omega)
                  have hsubD : G.neighborFinset p₃ ∩ D ⊆ N_U v ∩ D := fun w hw => by
                    obtain ⟨hwp, hwD⟩ := mem_inter.mp hw
                    have hwer : w ∈ (G.neighborFinset p₃).erase v := mem_erase.mpr ⟨fun h => hvD (h ▸ hwD), hwp⟩
                    rw [← heq_ov] at hwer
                    exact mem_inter.mpr ⟨(mem_inter.mp hwer).1, hwD⟩
                  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := one_lt_card.mp (show 1 < (N_U v ∩ D).card by
                    have := card_le_card hsubD; omega)
                  exact mem_kept_of_two hv_in ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₁).1).1)
                    ((G.mem_neighborFinset ..).mp (mem_inter.mp (mem_inter.mp hw₂).1).1) hne
                    (hD_not_earProp D hDU (mem_inter.mp hw₁).2) (hD_not_earProp D hDU (mem_inter.mp hw₂).2)
                · by_cases hp2_in : p₂ ∈ earProp D
                  · have h2D := (hpiv_kept D hDU p₂ hp2).mp hp2_in
                    obtain ⟨w, hw⟩ := card_pos.mp hov2
                    have hwN := (mem_inter.mp hw).1; have hwp2 := (mem_inter.mp hw).2
                    have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1
                    have hwD : w ∈ D := by
                      by_contra hwD
                      have hsub1 : G.neighborFinset p₂ ∩ D ⊆ (G.neighborFinset p₂).erase v \ {w} := fun z hz => by
                        obtain ⟨hzp, hzD⟩ := mem_inter.mp hz
                        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hvD (h ▸ hzD), hzp⟩,
                          by simp [show z ≠ w from fun h => hwD (h ▸ hzD)]⟩
                      have hle1 := card_le_card hsub1
                      rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvw.ne.symm, hwp2⟩)),
                        card_erase_of_mem ((G.mem_neighborFinset ..).mpr hvp2.symm), (hpiv_NU p₂ hp2).2,
                        card_singleton] at hle1
                      omega
                    have hp3w : p₃ ≠ w := fun h => (mem_sdiff.mp (mem_inter.mp hwN).2).2 (h ▸ hp3)
                    exact mem_kept_of_two hv_in hvp3 hvw hp3w hp3_in (hD_not_earProp D hDU hwD)
                  · exact mem_kept_of_two hv_in hvp3 hvp2 hp32 hp3_in hp2_in
              have hle := card_le_card hsub
              rwa [card_powersetCard, card_erase_of_mem hvU, hU_card, ← chooseF_eq] at hle
            rw [ite_eq_right hj0, ite_eq_right hj1] at huns_jku'
            rw [hvep_eq, hvextra_eq, hvw0, hvaF_eq, hvexc0, hvc_eq]
            have hdk : k + j = d := by omega
            have hdel2 : delayedF n s.r k j false = chooseF (n - 1) s.r := by
              unfold delayedF; rw [ite_eq_right hj0, ite_eq_right hj1]
            rw [hdel2] at huns_jku'
            have hcap2 : rk.number ≤ min (chooseF d 2) (chooseF k 2 + 2 * j) := hrk_le.trans hbase_cap
            have hbd := apply_opt' _ false _ (by simpa [hdk] using huns_jku')
              (by simpa [hdk] using hcap2) (fun hlt hr2 => (hvep (hlow_is_ep hlt hr2)).elim)
            have : Int.ofNat (chooseF (n - 1) s.r) ≤ Int.ofNat (creditCnt v) := Int.ofNat_le.mpr hcred2
            change rk.bound ≤ Int.ofNat (creditCnt v) + earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 0 0 (if u = 2 then 1 else 0)
            simp only [Int.ofNat_eq_natCast] at this hbd ⊢; linarith
      · -- CASE 2B: Extra supported `v ∈ U \ {x, y}` (`1 ≤ vb v`)!
        have hb_pos : 1 ≤ vb v := by omega
        -- Must have `s.many = true` (since `v ∉ {x, y}` sees an ear `e ∈ lowTri G`, so `e ≠ e₁`!)
        have hm_true : s.many = true := by
          obtain ⟨e, he⟩ := card_pos.mp hb_pos
          have heL := (mem_filter.mp he).1; have hve := (mem_filter.mp he).2
          have hne : e ≠ e₁ := fun h => by
            subst e
            have : v ∈ ({x, y} : Finset α) := hNe₁ ▸ (G.mem_neighborFinset ..).mpr hve.symm
            simp only [mem_insert, mem_singleton] at this; exact hvep this
          exact hmany.mpr (by have := one_lt_card.mpr ⟨e, heL, e₁, he₁, hne⟩; omega)
        have hvextra_eq : vextra v = 1 := ite_eq_left ⟨hvep, hb_pos⟩
        have hvw_eq : vweak v = 0 := ite_eq_right fun h => hb0 h.2.1
        have hvexc_eq : vexc v = 0 := by
          by_cases hu : useExc = true
          · simp only [vexc, hu, ↓reduceIte, ite_eq_right hvep]
            split_ifs with c
            · exact absurd c.1 hb0
            · rfl
          · simp [vexc, hu]
        have hvc_eq : vc v = if u = 2 then 1 else 0 := by
          simp only [vc, hvep, not_false_eq_true, true_and, huv]
        have hd_ge2 : 2 ≤ d := by
          have hdeg : G.degree v = d + vb v := by
            rw [← card_neighborFinset_eq_degree, ← card_sdiff_add_card_inter (G.neighborFinset v) (core G),
              hE.ext_eq_ears v hvC]
            have hinter : G.neighborFinset v ∩ core G = coreNeighbors G v := by
              ext w; simp [coreNeighbors, and_comm]
            rw [hinter]; change vb v + d = d + vb v; omega
          have hdeg3 := (mem_core G).mp hvC
          have hba : vb v ≤ d := ht_ear.2
          omega
        -- Instantiate `hsup_ok` at `(j, d)`!
        have hsup_jd := (natAll_iff (m - 1) _).mp ((natAll_iff p _).mp hsup_ok j hj_le_p) d hd_le_m1
        have hnot_skip : ¬ (d < 2 ∨ d < j ∨ d - j ≥ n) := by omega
        rw [ite_eq_right hnot_skip] at hsup_jd
        have hk_sub : d - j = k := by omega
        -- Helper to finish extra supported vertex for `bRep ∈ [1, d]`
        have finish_extra (bRep : ℕ) (hb_mem : bRep ∈ [1, d])
            (hb_le : vb v ≤ bRep) (hb_match : (bRep = 1 ∧ vb v = 1) ∨ (bRep = d ∧ 2 ≤ vb v)) :
            rk.bound ≤ Int.ofNat (creditCnt v) +
              earFlowVal cert.prices (vaF v) (Int.ofNat j) (vweak v) (vep v) (vextra v) (vexc v) (vc v) := by
          have hstep := List.all_eq_true.mp hsup_jd bRep (by simpa [hm_true] using hb_mem)
          replace hstep := Bool.and_eq_true_iff.mp hstep
          have hokEx := hstep.2
          simp only [hm_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk_sub] at hokEx
          have hokU := (natAll_iff (if 0 < s.q then 2 else 1) _).mp hokEx u hu_le_q
          rw [ite_eq_right (by omega : ¬ (k < u ∨ n - 3 < k - u))] at hokU
          -- Credit lower bound for extra supported vertex:
          have hcred_ex :
              (if 0 < j ∨ 2 ≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1) +
              (if u = 1 && j = 0 && bRep = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0) ≤
              creditCnt v := by
            by_cases hfull : 0 < j ∨ 2 ≤ bRep
            · have hgf : (u = 1 && j = 0 && bRep = 1 && 0 < s.r) = false := by
                rcases hfull with hj | hb2
                · have : decide (j = 0) = false := by simp [show j ≠ 0 by omega]
                  simp [this]
                · have : decide (bRep = 1) = false := by simp [show bRep ≠ 1 by omega]
                  simp [this]
              rw [ite_eq_left hfull, ite_eq_right (by simp [hgf]), add_zero]
              refine hcredit_supported_full v hvU hb_pos ?_
              rcases hfull with hj | hb2
              · exact Or.inl hj
              · rcases hb_match with ⟨rfl, _⟩ | ⟨_, h2⟩
                · omega
                · exact Or.inr h2
            · rw [ite_eq_right hfull]
              have hj0 : j = 0 := by omega
              have hbRep1 : bRep = 1 := by rcases hb_match with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
              have hdk : d = k := by omega
              rw [hdk]
              unfold covF; simp only [show ¬ (2 ≤ (1 : ℕ)) by decide, ↓reduceIte]
              obtain ⟨e, he⟩ := card_pos.mp hb_pos
              have heL := (mem_filter.mp he).1; have hve := (mem_filter.mp he).2
              have he_ne1 : e ≠ e₁ := fun h => by
                subst e
                have : v ∈ ({x, y} : Finset α) := hNe₁ ▸ (G.mem_neighborFinset ..).mpr hve.symm
                simp only [mem_insert, mem_singleton] at this; exact hvep this
              let A := (U.erase v).powersetCard s.r
              let F0 := A.filter fun D => ¬ credit v D
              -- Any `D ∈ F0` must have `N_U v ∩ D = ∅`!
              have hF0_miss : ∀ D ∈ F0, N_U v ∩ D = ∅ := fun D hD => by
                obtain ⟨hDp, hnc⟩ := mem_filter.mp hD
                obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                by_contra hne
                obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hne
                have hwN := (mem_inter.mp hw).1; have hwD := (mem_inter.mp hw).2
                have hvw := (G.mem_neighborFinset ..).mp (mem_inter.mp hwN).1
                have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                  ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                have he_out : e ∉ earProp D := hear_outside_of_notMem D hDU hvU hvD heL hve (fun h => (he_ne1 h).elim)
                have hew : e ≠ w := fun h => ((mem_lowTri G).mp heL).1 (h ▸ (mem_sdiff.mp (hDU hwD)).1)
                apply hnc; simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                exact mem_kept_of_two hv_in hve hvw hew he_out (hD_not_earProp D hDU hwD)
              have hpart : (A.filter fun D => credit v D).card + F0.card = chooseF (n - 1) s.r := by
                rw [card_filter_add_card_filter_not, card_powersetCard, card_erase_of_mem hvU, hU_card, chooseF_eq]
              have hcr_le : (A.filter fun D => credit v D).card ≤ creditCnt v :=
                card_le_card fun D hD => mem_filter.mpr ⟨mem_powersetCard.mpr
                  ⟨(mem_powersetCard.mp (mem_filter.mp hD).1).1.trans (erase_subset ..),
                    (mem_powersetCard.mp (mem_filter.mp hD).1).2⟩, (mem_filter.mp hD).2⟩
              by_cases hu1r : u = 1 ∧ 0 < s.r
              · simp only [hu1r.1, hj0, hbRep1, hu1r.2, decide_true, Bool.and_self, ↓reduceIte]
                obtain ⟨a, b, _, haN, hbU, hbN, hva, _, hswap_out⟩ := hu1_ends hu1r.1
                have hF0_sub : F0 ⊆ (((U.erase v) \ N_U v).erase b).powersetCard s.r := by
                  intro D hD
                  have hdisj := hF0_miss D hD
                  obtain ⟨hDp, hnc⟩ := mem_filter.mp hD
                  obtain ⟨hDsub, hDr⟩ := mem_powersetCard.mp hDp
                  have hDU : D ⊆ U := hDsub.trans (erase_subset ..)
                  have hvD : v ∉ D := fun h => (mem_erase.mp (hDsub h)).1 rfl
                  have hbD : b ∉ D := fun hbD => by
                    have haD : a ∉ D := fun haD => notMem_empty a (hdisj ▸ mem_inter.mpr ⟨haN, haD⟩)
                    have hv_in : v ∈ earProp D := (hmem_earProp_U D hDU v hvU).mpr
                      ⟨hvD, fun h => hvy h.1, fun h => hvx h.1⟩
                    have he_out : e ∉ earProp D := hear_outside_of_notMem D hDU hvU hvD heL hve (fun h => (he_ne1 h).elim)
                    have hea : e ≠ a := fun h => ((mem_lowTri G).mp heL).1 (h ▸ (mem_sdiff.mp (mem_inter.mp haN).2).1)
                    apply hnc; simp only [credit, ite_eq_right hvx, ite_eq_right hvy]
                    exact mem_kept_of_two hv_in hve hva hea he_out (hswap_out D hDU haD hbD)
                  exact mem_powersetCard.mpr ⟨fun w hwD => mem_erase.mpr ⟨fun h => hbD (h ▸ hwD),
                    mem_sdiff.mpr ⟨hDsub hwD, fun hwN => notMem_empty w (hdisj ▸ mem_inter.mpr ⟨hwN, hwD⟩)⟩⟩, hDr⟩
                have hle := card_le_card hF0_sub
                rw [card_powersetCard, card_erase_of_mem (mem_sdiff.mpr ⟨hbU, hbN⟩),
                  card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card] at hle
                have hsub_eq : n - 1 - (N_U v).card - 1 = n - 2 - k := by change n - 1 - k - 1 = n - 2 - k; omega
                rw [hsub_eq] at hle
                have hpas : (n - 1 - k).choose s.r = (n - 2 - k).choose s.r + (n - 2 - k).choose (s.r - 1) := by
                  have hpos1 : 1 ≤ n - 1 - k := by
                    have := card_pos.mpr ⟨b, mem_sdiff.mpr ⟨hbU, hbN⟩⟩
                    rw [card_sdiff_of_subset hNU_sub, card_erase_of_mem hvU, hU_card] at this
                    change 0 < n - 1 - k at this; omega
                  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.r ≠ 0)
                  have heq : n - 1 - k = (n - 2 - k) + 1 := by omega
                  rw [hr', heq, Nat.choose_succ_succ]; simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; omega
                have hmono := Nat.choose_le_choose s.r (show n - 1 - k ≤ n - 1 by omega)
                simp only [chooseF_eq] at hpart ⊢; omega
              · have hcf : (u = 1 && j = 0 && bRep = 1 && 0 < s.r) = false := by
                  by_cases h1 : u = 1
                  · have h2 : ¬ (0 < s.r) := fun h => hu1r ⟨h1, h⟩
                    simp [h1, h2]
                  · simp [h1]
                simp only [hcf, Bool.false_eq_true, ↓reduceIte, add_zero]
                have hsub : F0 ⊆ A.filter (fun D => N_U v ∩ D = ∅) := fun D hD =>
                  mem_filter.mpr ⟨(mem_filter.mp hD).1, hF0_miss D hD⟩
                have hle : F0.card ≤ chooseF (n - 1 - k) s.r := by
                  refine (card_le_card hsub).trans ?_
                  rw [card_powersetCard_disj hNU_sub, card_sdiff_of_subset hNU_sub,
                    card_erase_of_mem hvU, hU_card, chooseF_eq]
                omega
          have hcap_ex : rk.number ≤ chooseF k 2 + 2 * j + bRep := by
            have := ht_ear.1; change G.numTrianglesAtVertex v = (coreTri G v).card + vb v at this; omega
          rw [hvep_eq, hvextra_eq, hvw_eq, hvaF_eq, hvexc_eq, hvc_eq]
          have hbd := apply_opt' _ false _ hokU hcap_ex (fun hlt hr2 => (hvep (hlow_is_ep hlt hr2)).elim)
          have : Int.ofNat ((if 0 < j ∨ 2 ≤ bRep then chooseF (n - 1) s.r else covF n s.r d 1) +
              (if u = 1 && j = 0 && bRep = 1 && 0 < s.r then chooseF (n - 2 - k) (s.r - 1) else 0)) ≤
              Int.ofNat (creditCnt v) := Int.ofNat_le.mpr hcred_ex
          change rk.bound ≤ Int.ofNat (creditCnt v) +
            earFlowVal cert.prices (-Int.ofNat u) (Int.ofNat j) 0 0 1 0 (if u = 2 then 1 else 0)
          simp only [Int.ofNat_eq_natCast, Nat.cast_add] at this hbd ⊢; linarith
        by_cases hb1 : vb v = 1
        · exact finish_extra 1 (by simp) hb1.le (Or.inl ⟨rfl, hb1⟩)
        · exact finish_extra d (by simp) ht_ear.2 (Or.inr ⟨rfl, by omega⟩)
  -- Sum `hvertex_bound` over `cert.ranks` / `vs` and derive contradiction with `hpos`!
  have hbound_each : List.Forall₂ (fun rk v => rk.bound ≤ Int.ofNat (creditCnt v) +
      earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
        (vep v) (vextra v) (vexc v) (vc v)) cert.ranks vs := by
    have hmem_f2 : ∀ {l₁ : List Rank} {l₂ : List α},
        List.Forall₂ (fun rk v => rk.number ≤ G.numTrianglesAtVertex v ∧
          (rk.number = 2 → (2 : ℕ) ∈ U.image G.numTrianglesAtVertex → G.numTrianglesAtVertex v = 2)) l₁ l₂ →
        (∀ rk ∈ l₁, rk ∈ cert.ranks) → (∀ v ∈ l₂, v ∈ U) →
        List.Forall₂ (fun rk v => rk.bound ≤ Int.ofNat (creditCnt v) +
          earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
            (vep v) (vextra v) (vexc v) (vc v)) l₁ l₂ := by
      intro l₁ l₂ h
      induction h with
      | nil => intros; exact .nil
      | @cons rk v t₁ t₂ hrv _ ih =>
        intro h1 h2
        exact .cons (hvertex_bound rk v (h1 rk List.mem_cons_self) (h2 v List.mem_cons_self) hrv.1 hrv.2)
          (ih (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) (fun w hw => h2 w (List.mem_cons_of_mem _ hw)))
    exact hmem_f2 hvs_f2 (fun _ h => h) (fun v hv => by have h := List.mem_toFinset.mpr hv; rw [hvs_set] at h; exact h)
  have hsum_lb : cert.ranks.foldl (fun acc rk => acc + rk.bound) (0 : ℤ) ≤
      Int.ofNat (∑ v ∈ U, creditCnt v) + earChargeSum cert.prices s.goal := by
    have hfold_sum : ∀ (L : List Rank) (init : ℤ),
        L.foldl (fun acc rk => acc + rk.bound) init = init + (L.map Rank.bound).sum := by
      intro L; induction L with
      | nil => intro init; simp
      | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hfold_sum, zero_add]
    have hsum_list : ∀ {l₁ : List Rank} {l₂ : List α} (f : α → ℤ),
        List.Forall₂ (fun rk v => rk.bound ≤ f v) l₁ l₂ →
        (l₁.map Rank.bound).sum ≤ (l₂.map f).sum := by
      intro l₁ l₂ f h; induction h with
      | nil => simp
      | cons hab _ ih => simp only [List.map_cons, List.sum_cons]; omega
    let f : α → ℤ := fun v => Int.ofNat (creditCnt v) +
      earFlowVal cert.prices (vaF v) (Int.ofNat (vj v)) (vweak v)
        (vep v) (vextra v) (vexc v) (vc v)
    have hle1 : (cert.ranks.map Rank.bound).sum ≤ (vs.map f).sum := hsum_list f hbound_each
    have hle2 : (vs.map f).sum = ∑ v ∈ U, f v := by
      have hU_eq : U = vs.toFinset := hvs_set.symm
      rw [hU_eq, List.sum_toFinset _ hvs_nd]
    rw [hle2] at hle1
    simp only [f, Finset.sum_add_distrib] at hle1
    have hcast : ∑ v ∈ U, Int.ofNat (creditCnt v) = Int.ofNat (∑ v ∈ U, creditCnt v) := by
      simp [Int.ofNat_eq_natCast]
    rw [hcast] at hle1
    linarith
  have hmain_int : s.bonus + Int.ofNat (∑ v ∈ U, creditCnt v) ≤ 0 := by
    unfold EarSpec.bonus
    have h1 : Int.ofNat (p * pickF n s.r + (if s.many then 2 else 1) *
        (if s.r < 2 then 0 else chooseF (n - 2) (s.r - 2)) + ∑ v ∈ U, creditCnt v) ≤
        Int.ofNat (chooseF n s.r * (s.h / 2)) := Int.ofNat_le.mpr hsum_main
    simp only [Int.ofNat_eq_natCast] at h1 ⊢
    dsimp only [m, p, n] at h1 ⊢
    push_cast at h1 ⊢
    linarith
  linarith

/-! ### 4. Complete 20-Strata Classification for `EarCore` -/

/-- Valid `(pivots, q, low)` strata for any `EarCore` graph (20 strata: 16 with `low = false`,
and 4 with `low = true` since `low = true → 2 ∉ pivots ∧ q ≤ 1`). -/
theorem ear_strata_cases (hE : EarCore G) :
    ∃ (many : Bool) (pivs : List ℕ) (q : ℕ) (low : Bool) (e₁ x y : α),
      (many = true ↔ 2 ≤ (lowTri G).card) ∧
      (pivs = [] ∨ pivs = [2] ∨ pivs = [3] ∨ pivs = [2, 3]) ∧
      q ≤ 3 ∧
      (low = true → (pivs = [] ∨ pivs = [3]) ∧ q ≤ 1) ∧
      pivs.Nodup ∧
      (∀ t ∈ pivs, t ∈ (pivots G).image G.numTrianglesAtVertex) ∧
      (∀ t ∈ (pivots G).image G.numTrianglesAtVertex, t ∈ pivs) ∧
      e₁ ∈ lowTri G ∧ x ∈ core G ∧ y ∈ core G ∧
      G.Adj e₁ x ∧ G.Adj e₁ y ∧ G.Adj x y ∧ G.neighborFinset e₁ = {x, y} ∧
      q = min 3 (coreNeighbors G x ∩ coreNeighbors G y).card ∧
      low = decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
        (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1)) := by
  classical
  obtain ⟨e₁, he₁⟩ := hE.ears_nonempty
  obtain ⟨x, y, hx, hy, he₁x, he₁y, hxy, hNe₁⟩ := hE.ear_shape e₁ he₁
  let many : Bool := decide (2 ≤ (lowTri G).card)
  let q := min 3 (coreNeighbors G x ∩ coreNeighbors G y).card
  let low : Bool := decide ((G.numTrianglesAtVertex x = 2 ∧ ((lowTri G).filter (G.Adj x)).card = 1) ∨
    (G.numTrianglesAtVertex y = 2 ∧ ((lowTri G).filter (G.Adj y)).card = 1))
  let I := (pivots G).image G.numTrianglesAtVertex
  have hI_sub : I ⊆ {2, 3} := by
    intro t ht
    obtain ⟨q', hq'P, rfl⟩ := mem_image.mp ht
    have h2 := hE.ge_two q' ((mem_pivots G).mp hq'P).1
    have h3 := pivot_triangles_le_three G hq'P
    simp only [mem_insert, mem_singleton]; omega
  let pivs : List ℕ := (if (2 : ℕ) ∈ I then [2] else []) ++ (if (3 : ℕ) ∈ I then [3] else [])
  have hpivs_cases : pivs = [] ∨ pivs = [2] ∨ pivs = [3] ∨ pivs = [2, 3] := by
    dsimp only [pivs]; by_cases h2 : (2 : ℕ) ∈ I <;> by_cases h3 : (3 : ℕ) ∈ I <;> simp [h2, h3]
  have hpivs_nodup : pivs.Nodup := by
    rcases hpivs_cases with h | h | h | h <;> rw [h] <;> decide
  have hpivs_iff : ∀ t, t ∈ pivs ↔ t ∈ I := by
    intro t; dsimp only [pivs]
    by_cases h2 : (2 : ℕ) ∈ I <;> by_cases h3 : (3 : ℕ) ∈ I
    · simp only [h2, h3, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => h.elim (fun e => e ▸ h2) (fun e => e ▸ h3), fun ht => by simpa using hI_sub ht⟩
    · simp only [h2, h3, ↓reduceIte, List.append_nil, List.mem_singleton]
      exact ⟨fun e => e ▸ h2, fun ht => by
        have := hI_sub ht; simp only [mem_insert, mem_singleton] at this
        exact this.resolve_right (fun e => h3 (e ▸ ht))⟩
    · simp only [h2, h3, ↓reduceIte, List.nil_append, List.mem_singleton]
      exact ⟨fun e => e ▸ h3, fun ht => by
        have := hI_sub ht; simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left (fun e => h2 (e ▸ ht))⟩
    · simp only [h2, h3, ↓reduceIte, List.append_nil, List.not_mem_nil, false_iff]
      intro ht; have := hI_sub ht; simp only [mem_insert, mem_singleton] at this
      exact this.elim (fun e => h2 (e ▸ ht)) (fun e => h3 (e ▸ ht))
  have hlow_imp : low = true → (pivs = [] ∨ pivs = [3]) ∧ q ≤ 1 := by
    intro hlt
    have hlow_p := of_decide_eq_true hlt
    have h2_notI : (2 : ℕ) ∉ I := by
      intro h2I
      obtain ⟨q', hq'P, htq'⟩ := mem_image.mp h2I
      have hq'c := ((mem_pivots G).mp hq'P).1
      have hnot_ep : ∀ {a : α}, a ∈ core G → G.Adj e₁ a → a ≠ q' := by
        intro a _ hea h; subst h
        have he₁c : e₁ ∉ core G := ((mem_lowTri G).mp he₁).1
        exact he₁c (mem_filter.mp (((mem_pivots G).mp hq'P).2.2 ▸ (G.mem_neighborFinset ..).mpr hea.symm)).1
      rcases hlow_p with ⟨htx, _⟩ | ⟨hty, _⟩
      · exact hnot_ep hx he₁x (hE.inj_counts hx hq'c (htx.trans htq'.symm))
      · exact hnot_ep hy he₁y (hE.inj_counts hy hq'c (hty.trans htq'.symm))
    have hpivs_no2 : pivs = [] ∨ pivs = [3] := by
      dsimp only [pivs]; rw [ite_eq_right h2_notI]; by_cases h3 : (3 : ℕ) ∈ I <;> simp [h3]
    -- Every common neighbor `w ∈ coreNeighbors G x ∩ coreNeighbors G y` forms a distinct triangle `{x, y, w} ∈ coreTri G a`!
    have hq_le1 : q ≤ 1 := by
      have hle_ct (a b : α) (ha : a ∈ core G) (hb : b ∈ core G) (hab : G.Adj a b) :
          (coreNeighbors G a ∩ coreNeighbors G b).card ≤ (coreTri G a).card := by
        apply card_le_card_of_injOn (fun w => ({a, b, w} : Finset α))
        · intro w hw
          have hwa := (mem_inter.mp hw).1; have hwb := (mem_inter.mp hw).2
          refine mem_filter.mpr ⟨triangle_mem G hab (mem_filter.mp hwa).2 (mem_filter.mp hwb).2, ?_⟩
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact (mem_filter.mp hwa).1
        · intro w₁ hw₁ w₂ hw₂ heq
          dsimp only at heq
          have hw1a : w₁ ≠ a := (mem_filter.mp (mem_inter.mp hw₁).1).2.ne.symm
          have hw1b : w₁ ≠ b := (mem_filter.mp (mem_inter.mp hw₁).2).2.ne.symm
          have hmem : w₁ ∈ ({a, b, w₂} : Finset α) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hmem
          exact (hmem.resolve_left hw1a).resolve_left hw1b
      rcases hlow_p with ⟨htx, hbx1⟩ | ⟨hty, hby1⟩
      · have h1 := (earCore_counts_and_ears G hE hx).1
        have h2 := hle_ct x y hx hy hxy
        dsimp only [q]; omega
      · have h1 := (earCore_counts_and_ears G hE hy).1
        have h2 := hle_ct y x hy hx hxy.symm
        rw [inter_comm] at h2
        dsimp only [q]; omega
    exact ⟨hpivs_no2, hq_le1⟩
  exact ⟨many, pivs, q, low, e₁, x, y, decide_eq_true_iff, hpivs_cases, Nat.min_le_left ..,
    hlow_imp, hpivs_nodup, fun t ht => (hpivs_iff t).mp ht, fun t ht => (hpivs_iff t).mpr ht,
    he₁, hx, hy, he₁x, he₁y, hxy, hNe₁, rfl, rfl⟩

end Helpers

end WrittenOnTheWallII.GraphConjecture384b.EarBridge
