module

public import Wowii384b.OtherBridge

@[expose] public section

/-! Finite certificates for core subsets. A branch queries an edge. Each selected vertex
either has two known neighbors outside, or too few possible neighbors inside to miss. -/
namespace WrittenOnTheWallII.GraphConjecture384b.PetalTree
open SimpleGraph Finset
set_option maxHeartbeats 2000000

abbrev Table := ℕ → ℕ → Option Bool

inductive Tree where
  | draw (s : List ℕ)
  | split (i j : ℕ) (yes no : Tree)
  | isolated

def put (A : Table) (x y : ℕ) (b : Bool) : Table := fun i j =>
  if i == x && j == y || i == y && j == x then some b else A i j

def cap (pair : Bool) (i : ℕ) : ℕ :=
  if i == 0 || pair && i == 4 then 1 else 2

def possible (A : Table) (i j : ℕ) : Bool := i != j && A i j != some false

def supports (n : ℕ) (A : Table) (s : List ℕ) (pair : Bool) (i : ℕ) : Bool :=
  decide ((s.filter (possible A i)).length ≤ cap pair i) ||
  decide (2 ≤ ((List.range n).filter fun j => !s.contains j && A i j == some true).length)

def check (n r : ℕ) (pair : Bool) (A : Table) : Tree → Bool
  | .draw s => decide (s.length = (n+2)/2) && decide s.Nodup &&
      s.all (fun i => decide (i < n) && i != r && supports n A s pair i)
  | .isolated => decide (r < n) && !(List.range n).any (possible A r)
  | .split x y t u => check n r pair (put A x y true) t && check n r pair (put A x y false) u

/-- The first pivot has neighbors 1,2,3 with center 1. The second pivot,
when present, has label 4 and its three neighbors form a clique. -/
def initial (pair plain : Bool) (N : List ℕ) (i j : ℕ) : Option Bool :=
  if i == 0 then some ([1,2,3].contains j)
  else if j == 0 then some ([1,2,3].contains i)
  else if pair && i == 4 then some (N.contains j)
  else if pair && j == 4 then some (N.contains i)
  else if (i == 1 && (j == 2 || j == 3)) || (j == 1 && (i == 2 || i == 3)) then some true
  else if pair && N.contains i && N.contains j && i != j then some true
  else if plain && ((i == 2 && j == 3) || (i == 3 && j == 2)) then some false
  else none

def neighbors (a b c : Bool) : List ℕ :=
  let T := (if a then [1] else []) ++ (if b then [2] else []) ++ (if c then [3] else [])
  T ++ List.range' 5 (3 - T.length)

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {n r : ℕ} {pair : Bool} {f : ℕ → α} {A : Table}

def Valid (G : SimpleGraph α) (n : ℕ) (f : ℕ → α) (A : Table) : Prop :=
  ∀ i < n, ∀ j < n, ∀ b, A i j = some b → (G.Adj (f i) (f j) ↔ b = true)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem put_valid (hv : Valid G n f A) (x y : ℕ) (b : Bool)
    (hb : G.Adj (f x) (f y) ↔ b = true) : Valid G n f (put A x y b) := by
  intro i hi j hj c hc
  unfold put at hc
  split at hc
  · rename_i he
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    cases hc
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hb
    · exact (G.adj_comm _ _).trans hb
  · exact hv i hi j hj c hc

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem may (hv : Valid G n f A) {i j : ℕ} (hi : i < n) (hj : j < n)
    (ha : G.Adj (f i) (f j)) : possible A i j = true := by
  have hne : i ≠ j := fun h => ha.ne (congrArg f h)
  have hnf : A i j ≠ some false := fun h => Bool.false_ne_true ((hv i hi j hj _ h).mp ha)
  simp [possible,hne,hnf]

theorem sound (hf : Set.InjOn f ↑(range n))
    (hd : ∀ i < n, i ≠ r → cap pair i + 2 ≤ G.degree (f i))
    (hr : r < n → ∃ j < n, G.Adj (f r) (f j))
    (hv : Valid G n f A) (t : Tree) (hc : check n r pair A t = true) :
    ∃ S, Feasible G S ∧ S.card = (n+2)/2 ∧ S ⊆ (range n).image f ∧ (r < n → f r ∉ S) := by
  induction t generalizing A with
  | isolated =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at hc
    obtain ⟨j,hj,ha⟩ := hr hc.1
    have h := hc.2 j (List.mem_range.mpr hj)
    rw [may hv hc.1 hj ha] at h
    contradiction
  | split x y t u it iu =>
    rw [check, Bool.and_eq_true] at hc
    by_cases h : G.Adj (f x) (f y)
    · exact it (put_valid hv x y true (by simp [h])) hc.1
    · exact iu (put_valid hv x y false (by simp [h])) hc.2
  | draw s =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hc
    have hs : s.toFinset ⊆ range n :=
      fun i hi => mem_range.mpr (hc.2 i (List.mem_toFinset.mp hi)).1.1
    let S := s.toFinset.image f
    refine ⟨S,?_,?_,image_mono f hs,?_⟩
    · intro v h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨⟨hin,hir⟩,he⟩ := hc.2 i (List.mem_toFinset.mp hi)
      have hout : 2 ≤ (G.neighborFinset (f i) \ S).card := by
        simp only [supports, Bool.or_eq_true, decide_eq_true_eq] at he
        rcases he with he | he
        · have sub : G.neighborFinset (f i) ∩ S ⊆ (s.filter (possible A i)).toFinset.image f := by
            intro w hw
            obtain ⟨hw,hw'⟩ := mem_inter.mp hw
            obtain ⟨j,hj,rfl⟩ := mem_image.mp hw'
            exact mem_image.mpr ⟨j,List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨List.mem_toFinset.mp hj, may hv hin (mem_range.mp (hs hj)) ((G.mem_neighborFinset ..).mp hw)⟩),rfl⟩
          have hp := (card_le_card sub).trans card_image_le
          rw [List.toFinset_card_of_nodup (hc.1.2.filter _)] at hp
          have count := card_sdiff_add_card_inter (G.neighborFinset (f i)) S
          rw [G.card_neighborFinset_eq_degree] at count
          have := hd i hin hir
          omega
        · let L := (List.range n).filter fun j => !s.contains j && A i j == some true
          have sub : L.toFinset ⊆ range n := by
            intro j hj
            exact mem_range.mpr (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1)
          have sub' : L.toFinset.image f ⊆ G.neighborFinset (f i) \ S := by
            intro w hw
            obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
            have ha := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
            refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((hv i hin j
              (mem_range.mp (sub hj)) _ ha.2).mpr rfl),?_⟩
            intro hmem
            obtain ⟨k,hk,hkj⟩ := mem_image.mp hmem
            have hkj' := hf (hs hk) (sub hj) hkj
            subst k
            have := List.contains_iff_mem.mpr (List.mem_toFinset.mp hk)
            simp_all only [ha.1, Bool.false_eq_true]
          have hle := card_le_card sub'
          rw [card_image_of_injOn (hf.mono sub),List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hle
          exact he.trans hle
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hout
      exact ⟨a,b,(G.mem_neighborFinset ..).mp (mem_sdiff.mp ha).1,(G.mem_neighborFinset ..).mp (mem_sdiff.mp hb).1,
        hab,(mem_sdiff.mp ha).2,(mem_sdiff.mp hb).2⟩
    · unfold S
      rw [card_image_of_injOn (hf.mono hs), List.toFinset_card_of_nodup hc.1.2, hc.1.1]
    · intro hr' h
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      exact (hc.2 i (List.mem_toFinset.mp hi)).1.2 (hf (hs hi) (mem_range.mpr hr') he)

end WrittenOnTheWallII.GraphConjecture384b.PetalTree
