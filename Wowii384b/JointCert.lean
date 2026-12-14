module

public import Wowii384b.UniformCert

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointCert
open SimpleGraph UniformCert

structure Mode where
  weight : ℕ
  bonus : ℤ

structure Charge where
  price : ℤ
  target : ℤ
  lowerOnly : Bool

structure Row where
  cap : ℕ
  endpoint : Bool
  flowBits : ℕ
  costBits : ℕ

/-- GMP-friendly linear fold over packed nonnegative mode costs in base `base`. -/
def dotNat (base : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, bits => w * (bits % base) + dotNat base ws (bits / base)

/-- Indexed cost unpack matching `dotNat` (used only in proofs, never in `decide +kernel`). -/
def unpackNat (base : ℕ) : ℕ → ℕ → ℕ
  | 0, bits => bits % base
  | i + 1, bits => unpackNat base i (bits / base)

/-- GMP-friendly linear fold over signed flow coordinates packed as biased bytes (`+128`). -/
def dotFlow : List ℤ → ℕ → ℤ
  | [], _ => 0
  | p :: ps, bits => p * (Int.ofNat (bits % 256) - 128) + dotFlow ps (bits / 256)

/-- Indexed flow unpack matching `dotFlow` (used only in proofs, never in `decide +kernel`). -/
def unpackFlow : ℕ → ℕ → ℤ
  | 0, bits => Int.ofNat (bits % 256) - 128
  | i + 1, bits => unpackFlow i (bits / 256)

def Row.cost (base : ℕ) (x : Row) (i : ℕ) : ℕ := unpackNat base i x.costBits
def Row.flow (x : Row) (i : ℕ) : ℤ := unpackFlow i x.flowBits

theorem dotNat_eq_sum (base : ℕ) (ws : List ℕ) (bits : ℕ) :
    (dotNat base ws bits : ℤ) =
      ((List.range ws.length).map (fun i => (ws.getD i 0 : ℤ) * (unpackNat base i bits : ℤ))).sum := by
  induction ws generalizing bits with
  | nil => simp [dotNat]
  | cons w ws ih =>
    simp only [dotNat, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, unpackNat,
      Nat.cast_add, Nat.cast_mul]
    rw [ih (bits / base)]

theorem dotFlow_eq_sum (ps : List ℤ) (bits : ℕ) :
    dotFlow ps bits =
      ((List.range ps.length).map (fun i => ps.getD i 0 * unpackFlow i bits)).sum := by
  induction ps generalizing bits with
  | nil => simp [dotFlow]
  | cons p ps ih =>
    simp only [dotFlow, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, unpackFlow]
    rw [ih (bits / 256)]

structure Rank where
  number : ℕ
  bound : ℤ

structure DualCert where
  base : ℕ
  scale : ℕ
  /-- `0` for no pinned rank, `1` for stub leaf at rank 1, `2` for low ear endpoint at rank 2. -/
  pinRank : ℕ
  modes : List Mode
  charges : List Charge
  ranks : List Rank
  rows : List Row

def eligible (pinRank : ℕ) (r : Rank) (x : Row) : Bool :=
  decide (r.number ≤ x.cap) && (pinRank == 0 || r.number != pinRank || x.endpoint)

def value (c : DualCert) (x : Row) : ℤ :=
  Int.ofNat (dotNat c.base (c.modes.map Mode.weight) x.costBits) +
    dotFlow (c.charges.map Charge.price) x.flowBits

def score (c : DualCert) : ℤ :=
  (c.modes.map fun m => (m.weight : ℤ) * m.bonus).sum -
    (c.charges.map fun p => p.price * p.target).sum + (c.ranks.map Rank.bound).sum

/-- Fast GMP-friendly kernel checker: extracts weight/price lists once, then folds `div`/`mod`. -/
def checkDualCert (c : DualCert) : Bool :=
  let ws := c.modes.map Mode.weight
  let ps := c.charges.map Charge.price
  (0 < c.scale && ws.sum == c.scale) &&
  c.charges.all (fun p => !p.lowerOnly || decide (p.price ≤ 0)) &&
  c.rows.all (fun x =>
    let v := Int.ofNat (dotNat c.base ws x.costBits) + dotFlow ps x.flowBits
    c.ranks.all (fun r => !eligible c.pinRank r x || decide (r.bound ≤ v))) &&
  decide (0 < score c)

/-- Check batches independently while sharing the same base, ranks, modes, and prices. -/
theorem check_append (c : DualCert) (xs ys : List Row)
    (hx : checkDualCert { c with rows := xs } = true)
    (hy : checkDualCert { c with rows := ys } = true) :
    checkDualCert { c with rows := xs ++ ys } = true := by
  simp only [checkDualCert, score, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨hx.1.1, hx.1.2, hy.1.2⟩, hx.2⟩

def Fits (c : DualCert) (xs : List Row) : Prop :=
  List.Forall₂ (fun r x => x ∈ c.rows ∧ eligible c.pinRank r x = true) c.ranks xs ∧
  ∀ i (hi : i < c.charges.length),
    let p := c.charges[i]
    let a := (xs.map fun x => x.flow i).sum
    if p.lowerOnly then p.target ≤ a else p.target = a

private theorem transpose {α β : Type} (xs : List α) (ys : List β) (f : β → α → ℤ) :
    (xs.map (fun x => (ys.map fun y => f y x).sum)).sum =
    (ys.map (fun y => (xs.map (f y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

private theorem bounds {c : DualCert}
    (ok : ∀ x ∈ c.rows, ∀ r ∈ c.ranks, eligible c.pinRank r x = true → r.bound ≤ value c x)
    (rs : List Rank) (xs : List Row) (sub : ∀ r ∈ rs, r ∈ c.ranks)
    (fit : List.Forall₂ (fun r x => x ∈ c.rows ∧ eligible c.pinRank r x = true) rs xs) :
    (rs.map Rank.bound).sum ≤ (xs.map (value c)).sum := by
  induction fit with
  | nil => simp
  | @cons r x rs xs h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (ok x h.1 r (sub r (by simp)) h.2)
      (ih (fun i hi => sub i (by simp [hi])))

private theorem map_range_eq_map {β : Type} (l : List β) (f : β → ℤ) (d : β) :
    ((List.range l.length).map fun i => f (l.getD i d)).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, ih]

/-- Weak duality with equality constraints and lower-bound constraints (`lowerOnly`). -/
theorem positive_mode {c : DualCert} {xs : List Row} (hc : checkDualCert c = true)
    (hf : Fits c xs) :
    ∃ (i : ℕ) (hi : i < c.modes.length),
      0 < (c.modes[i]).bonus + ((xs.map fun x => Int.ofNat (x.cost c.base i)).sum : ℤ) := by
  simp only [checkDualCert, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_, sign⟩, ok⟩, pos⟩ := hc
  have hl := bounds (c := c) (fun x hx r hr he => (ok x hx r hr).resolve_left (by simp [he]))
    c.ranks xs (fun _ h => h) hf.1
  have hval_eq : (xs.map (value c)).sum =
      ((List.range c.modes.length).map fun i =>
        (((c.modes.map Mode.weight).getD i 0 : ℤ) * (xs.map fun x => (x.cost c.base i : ℤ)).sum)).sum +
      ((List.range c.charges.length).map fun i =>
        ((c.charges.map Charge.price).getD i 0 * (xs.map fun x => x.flow i).sum)).sum := by
    have hv (x : Row) : value c x =
        ((List.range c.modes.length).map fun i =>
          ((c.modes.map Mode.weight).getD i 0 : ℤ) * (x.cost c.base i : ℤ)).sum +
        ((List.range c.charges.length).map fun i =>
          (c.charges.map Charge.price).getD i 0 * x.flow i).sum := by
      unfold value Row.cost Row.flow
      rw [Int.ofNat_eq_natCast, dotNat_eq_sum, dotFlow_eq_sum, List.length_map, List.length_map]
    rw [show xs.map (value c) = xs.map (fun x =>
        ((List.range c.modes.length).map fun i =>
          ((c.modes.map Mode.weight).getD i 0 : ℤ) * (x.cost c.base i : ℤ)).sum +
        ((List.range c.charges.length).map fun i =>
          (c.charges.map Charge.price).getD i 0 * x.flow i).sum) from List.map_congr_left fun x _ => hv x]
    rw [List.sum_map_add,
      transpose xs (List.range c.modes.length) (fun i x => ((c.modes.map Mode.weight).getD i 0 : ℤ) * (x.cost c.base i : ℤ)),
      transpose xs (List.range c.charges.length) (fun i x => (c.charges.map Charge.price).getD i 0 * x.flow i)]
    congr 1
    · apply congrArg List.sum; apply List.map_congr_left; intro i _
      exact List.sum_map_mul_left xs (fun x => (x.cost c.base i : ℤ)) ((c.modes.map Mode.weight).getD i 0 : ℤ)
    · apply congrArg List.sum; apply List.map_congr_left; intro i _
      exact List.sum_map_mul_left xs (fun x => x.flow i) ((c.charges.map Charge.price).getD i 0)
  rw [hval_eq] at hl
  have hp : ((List.range c.charges.length).map fun i =>
      (c.charges.map Charge.price).getD i 0 * (xs.map fun x => x.flow i).sum).sum ≤
      (c.charges.map fun p => p.price * p.target).sum := by
    rw [← map_range_eq_map c.charges (fun p => p.price * p.target) ⟨0, 0, false⟩]
    apply List.sum_le_sum
    intro i hi
    have hlt : i < c.charges.length := List.mem_range.mp hi
    have hget_p : (c.charges.map Charge.price).getD i 0 = (c.charges[i]).price := by
      simp [List.getD_eq_getElem?_getD, hlt]
    have hget_c : c.charges.getD i ⟨0, 0, false⟩ = c.charges[i] := by
      simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget_p, hget_c]
    have he := hf.2 i hlt
    dsimp only at he
    by_cases hs : (c.charges[i]).lowerOnly = true
    · simp only [hs, ↓reduceIte] at he
      have hnonpos : (c.charges[i]).price ≤ 0 :=
        (sign c.charges[i] (List.getElem_mem hlt)).resolve_left (by simp [hs])
      exact mul_le_mul_of_nonpos_left he hnonpos
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at he
      rw [he]
  by_contra! bad
  have hm : (c.modes.map fun m => (m.weight : ℤ) * m.bonus).sum +
      ((List.range c.modes.length).map fun i =>
        ((c.modes.map Mode.weight).getD i 0 : ℤ) * (xs.map fun x => (x.cost c.base i : ℤ)).sum).sum ≤ 0 := by
    rw [← map_range_eq_map c.modes (fun m => (m.weight : ℤ) * m.bonus) ⟨0, 0⟩, ← List.sum_map_add]
    have h := List.sum_le_sum (l := List.range c.modes.length)
      (f := fun i => ((c.modes.getD i ⟨0, 0⟩).weight : ℤ) * (c.modes.getD i ⟨0, 0⟩).bonus +
        ((c.modes.map Mode.weight).getD i 0 : ℤ) * (xs.map fun x => (x.cost c.base i : ℤ)).sum)
      (g := fun _ => (0 : ℤ)) (by
        intro i hi
        have hlt : i < c.modes.length := List.mem_range.mp hi
        have hget_w : (c.modes.map Mode.weight).getD i 0 = (c.modes[i]).weight := by
          simp [List.getD_eq_getElem?_getD, hlt]
        have hget_m : c.modes.getD i ⟨0, 0⟩ = c.modes[i] := by
          simp [List.getD_eq_getElem?_getD, hlt]
        rw [hget_w, hget_m, ← mul_add]
        apply mul_nonpos_of_nonneg_of_nonpos (by omega)
        exact bad i hlt)
    simpa using h
  unfold score at pos
  omega

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- General soundness witness for mode `i`: any finite sample space `A` and proposal family
whose total kept-vertex count dominates the mode's bonus plus row costs. -/
def RealizesGen (G : SimpleGraph α) [DecidableRel G.Adj] (h base : ℕ)
    (xs : List Row) (m : Mode) (i : ℕ) : Prop :=
  ∃ (ι : Type) (A : Finset ι) (proposal : ι → Finset α) (k : ℕ),
    0 < k ∧
    m.bonus + (xs.map fun x => Int.ofNat (x.cost base i)).sum ≤
      (k : ℤ) * (((∑ D ∈ A, (kept G (proposal D)).card : ℕ) : ℤ) - ((A.card * (h / 2) : ℕ) : ℤ))

/-- Universal soundness: if `checkDualCert c = true`, `Fits c xs`, and every active mode
satisfies `RealizesGen`, then `G` has a feasible set of size `≥ (h + 1) / 2`. -/
theorem checkDualCert_sound_gen (G : SimpleGraph α) [DecidableRel G.Adj] (h : ℕ)
    {c : DualCert} {xs : List Row} (hc : checkDualCert c = true)
    (hf : Fits c xs) (hr : ∀ i (hi : i < c.modes.length), RealizesGen G h c.base xs c.modes[i] i) :
    ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  obtain ⟨i, hi, hpos⟩ := positive_mode hc hf
  obtain ⟨ι, A, proposal, k, hk, hle⟩ := hr i hi
  have hgt : 0 < (k : ℤ) * (((∑ D ∈ A, (kept G (proposal D)).card : ℕ) : ℤ) - ((A.card * (h / 2) : ℕ) : ℤ)) :=
    lt_of_lt_of_le hpos hle
  have hsum : A.card * (h / 2) < ∑ D ∈ A, (kept G (proposal D)).card := by
    by_contra! hbad
    have hnonpos : (((∑ D ∈ A, (kept G (proposal D)).card : ℕ) : ℤ) - ((A.card * (h / 2) : ℕ) : ℤ)) ≤ 0 := by
      have : ((∑ D ∈ A, (kept G (proposal D)).card : ℕ) : ℤ) ≤ ((A.card * (h / 2) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hbad
      omega
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hnonpos
    omega
  by_contra! hnone
  have hle_sum : (∑ D ∈ A, (kept G (proposal D)).card) ≤ A.card * (h / 2) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun D _ => by have := hnone _ (kept_feasible G (proposal D)); omega
  omega

/-- Stratified-plan realization witness (specializes `RealizesGen` via `stratified_credit`). -/
def Realizes (G : SimpleGraph α) [DecidableRel G.Adj] (h base : ℕ)
    (xs : List Row) (m : Mode) (i : ℕ) : Prop :=
  ∃ (p : Plan α) (B : Finset α) (vs : List α) (k : ℕ),
    0 < k ∧ Separated p ∧ Disjoint B (pool p) ∧
    (∀ D ∈ draws p, B ⊆ kept G (proposal p B D)) ∧
    vs.Nodup ∧ vs.toFinset = pool p ∧
    m.bonus = (k : ℤ) * (draws p).card * ((B.card : ℤ) - (h / 2 : ℕ)) ∧
    List.Forall₂ (fun x v => x.cost base i ≤ k *
      (histogram v (G.neighborFinset v) p).success (need G (pool p) B v)) xs vs

omit [Fintype α] [DecidableEq α] in
private theorem row_sum (base : ℕ) (xs : List Row) (vs : List α) (i k : ℕ) (f : α → ℕ)
    (hf : List.Forall₂ (fun x v => x.cost base i ≤ k * f v) xs vs) :
    (xs.map fun x => Int.ofNat (x.cost base i)).sum ≤
      (k : ℤ) * ((vs.map f).sum : ℕ) := by
  induction hf with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (by rw [← Nat.cast_mul]; exact Int.ofNat_le.mpr h) ih

theorem checkDualCert_sound (G : SimpleGraph α) [DecidableRel G.Adj] (h : ℕ)
    {c : DualCert} {xs : List Row} (hc : checkDualCert c = true)
    (hf : Fits c xs) (hr : ∀ i (hi : i < c.modes.length), Realizes G h c.base xs c.modes[i] i) :
    ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  obtain ⟨i, hi, hpos⟩ := positive_mode hc hf
  obtain ⟨p, B, vs, k, hk, hp, hb, hs, hnd, hvs, hbonus, he⟩ := hr i hi
  let f := fun v => (histogram v (G.neighborFinset v) p).success (need G (pool p) B v)
  have hc' := stratified_credit G p hp B hb hs
  change (draws p).card * B.card + (pool p).sum f ≤ _ at hc'
  rw [← hvs, List.sum_toFinset f hnd] at hc'
  apply check_sound G (draws p) (proposal p B) (hits := vs.map f) hc'
  apply decide_eq_true
  by_contra! hn
  have hle : ((draws p).card : ℤ) * (h / 2 : ℕ) ≥
      ((draws p).card : ℤ) * B.card + ((vs.map f).sum : ℕ) := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg k)
  have hrow := row_sum c.base xs vs i k f he
  rw [hbonus] at hpos
  linarith

end WrittenOnTheWallII.GraphConjecture384b.JointCert
