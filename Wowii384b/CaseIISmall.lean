module

public import Wowii384b.CaseIIEar
public import Wowii384b.OtherBridge

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b
open SimpleGraph Finset OtherBridge

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

private theorem high_plain {h r : ℕ} {pivs : List ℕ} {cert : OtherCert}
    (hII : CaseIICore G) (hcard : (counts G).card = h) (hodd : Odd h)
    (hge : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v)
    (hpiv : pivs.Nodup ∧ pivs.toFinset = (pivots G).image G.numTrianglesAtVertex)
    (hc : checkOtherDualFrom true ⟨h, 0, pivs, false, r⟩ cert = true) :
    ∃ S, Feasible G S ∧ (h + 1) / 2 ≤ S.card := by
  have hpl : ∀ v ∈ core G, G.neighborFinset v = coreNeighbors G v := by
    rcases hII.shape with h | ⟨s, hs, _, _, _, _, ht, -⟩
    · exact h
    · have := hge _ hs; omega
  refine other_dual_core G hc hodd (Or.inl rfl) (by have := hII.card_eq; simp; omega)
    hII.inj_counts hge hpiv ?_ (fun _ => hII.low_zero) (fun _ => hpl)
    (fun h => by simp at h) (fun h => by simp at h)
  simp only [Bool.false_eq_true, false_iff]
  rintro ⟨p, hp, q, hq, hpq⟩
  exact (pivots_independent_of_ge_two G hII.inj_counts hge).2 p hp q hq hpq

theorem caseII_high_pivots (hII : CaseIICore G) (hge : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v) :
    let I := (pivots G).image G.numTrianglesAtVertex
    I = {2} ∨ I = {3} ∨ I = {2, 3} := by
  have hn : 1 ∉ (pivots G).image G.numTrianglesAtVertex := by
    intro h
    obtain ⟨p, hp, ht⟩ := mem_image.mp h
    have := hge _ ((mem_pivots G).mp hp).1; omega
  rcases caseII_pivot_cases G hII with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h] at hn ⊢

def high_9_2 : OtherCert :=
  ⟨[0, 1, 1, 0, 0, 0, 0], [⟨3, 16⟩, ⟨4, 16⟩, ⟨5, 20⟩, ⟨6, 20⟩, ⟨7, 20⟩, ⟨8, 21⟩, ⟨9, 21⟩]⟩
private theorem high_9_2_ok : checkOtherDualFrom true ⟨9, 0, [2], false, 3⟩ high_9_2 = true := by decide +kernel
def high_9_3 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 16⟩, ⟨4, 16⟩, ⟨5, 20⟩, ⟨6, 20⟩, ⟨7, 20⟩, ⟨8, 20⟩, ⟨9, 20⟩]⟩
private theorem high_9_3_ok : checkOtherDualFrom true ⟨9, 0, [3], false, 3⟩ high_9_3 = true := by decide +kernel

theorem caseII_9_high (hII : CaseIICore G) (hcard : (counts G).card = 9)
    (hge : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v)
    (hne : (pivots G).image G.numTrianglesAtVertex ≠ {2, 3}) :
    ∃ S, Feasible G S ∧ (9 + 1) / 2 ≤ S.card := by
  rcases caseII_high_pivots G hII hge with hI | hI | hI
  · exact high_plain G hII hcard ⟨4, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_9_2_ok
  · exact high_plain G hII hcard ⟨4, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_9_3_ok
  · exact (hne hI).elim

def high_11_2 : OtherCert :=
  ⟨[0, 3, 1, 0, 0, 0, 0], [⟨3, 28⟩, ⟨4, 28⟩, ⟨5, 40⟩, ⟨6, 40⟩, ⟨7, 50⟩, ⟨8, 56⟩, ⟨9, 56⟩, ⟨10, 56⟩, ⟨11, 56⟩]⟩
private theorem high_11_2_ok : checkOtherDualFrom true ⟨11, 0, [2], false, 3⟩ high_11_2 = true := by decide +kernel
def high_11_3 : OtherCert :=
  ⟨[0, 0, 1, 0, 0, 0, 0], [⟨2, 28⟩, ⟨4, 28⟩, ⟨5, 40⟩, ⟨6, 40⟩, ⟨7, 50⟩, ⟨8, 56⟩, ⟨9, 56⟩, ⟨10, 56⟩, ⟨11, 57⟩]⟩
private theorem high_11_3_ok : checkOtherDualFrom true ⟨11, 0, [3], false, 3⟩ high_11_3 = true := by decide +kernel
def high_11_23 : OtherCert :=
  ⟨[0, 1, 0, 0, 0, 0, 0], [⟨4, 22⟩, ⟨5, 30⟩, ⟨6, 30⟩, ⟨7, 33⟩, ⟨8, 35⟩, ⟨9, 35⟩, ⟨10, 35⟩, ⟨11, 35⟩]⟩
private theorem high_11_23_ok : checkOtherDualFrom true ⟨11, 0, [2, 3], false, 3⟩ high_11_23 = true := by decide +kernel

theorem caseII_11_high (hII : CaseIICore G) (hcard : (counts G).card = 11)
    (hge : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v) :
    ∃ S, Feasible G S ∧ (11 + 1) / 2 ≤ S.card := by
  rcases caseII_high_pivots G hII hge with hI | hI | hI
  · exact high_plain G hII hcard ⟨5, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_11_2_ok
  · exact high_plain G hII hcard ⟨5, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_11_3_ok
  · exact high_plain G hII hcard ⟨5, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_11_23_ok

def high_13_2 : OtherCert :=
  ⟨[0, 7, 1, 0, 0, 0, 0], [⟨3, 115⟩, ⟨4, 115⟩, ⟨5, 155⟩, ⟨6, 155⟩, ⟨7, 185⟩, ⟨8, 203⟩, ⟨9, 203⟩, ⟨10, 206⟩, ⟨11, 206⟩, ⟨12, 210⟩, ⟨13, 210⟩]⟩
private theorem high_13_2_ok : checkOtherDualFrom true ⟨13, 0, [2], false, 4⟩ high_13_2 = true := by decide +kernel
def high_13_3 : OtherCert :=
  ⟨[0, 0, 1, 0, 0, 0, 0], [⟨2, 115⟩, ⟨4, 115⟩, ⟨5, 155⟩, ⟨6, 155⟩, ⟨7, 185⟩, ⟨8, 203⟩, ⟨9, 203⟩, ⟨10, 206⟩, ⟨11, 210⟩, ⟨12, 210⟩, ⟨13, 210⟩]⟩
private theorem high_13_3_ok : checkOtherDualFrom true ⟨13, 0, [3], false, 4⟩ high_13_3 = true := by decide +kernel
def high_13_23 : OtherCert :=
  ⟨[0, 4, 0, 0, 0, 0, 0], [⟨4, 81⟩, ⟨5, 105⟩, ⟨6, 105⟩, ⟨7, 119⟩, ⟨8, 125⟩, ⟨9, 125⟩, ⟨10, 125⟩, ⟨11, 126⟩, ⟨12, 126⟩, ⟨13, 126⟩]⟩
private theorem high_13_23_ok : checkOtherDualFrom true ⟨13, 0, [2, 3], false, 4⟩ high_13_23 = true := by decide +kernel

theorem caseII_13_high (hII : CaseIICore G) (hcard : (counts G).card = 13)
    (hge : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v) :
    ∃ S, Feasible G S ∧ (13 + 1) / 2 ≤ S.card := by
  rcases caseII_high_pivots G hII hge with hI | hI | hI
  · exact high_plain G hII hcard ⟨6, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_13_2_ok
  · exact high_plain G hII hcard ⟨6, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_13_3_ok
  · exact high_plain G hII hcard ⟨6, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_13_23_ok

def high_15_2 : OtherCert :=
  ⟨[0, 25, 15, 0, 0, 0, 0], [⟨3, 201⟩, ⟨4, 201⟩, ⟨5, 285⟩, ⟨6, 285⟩, ⟨7, 360⟩, ⟨8, 420⟩, ⟨9, 420⟩, ⟨10, 462⟩, ⟨11, 470⟩, ⟨12, 486⟩, ⟨13, 495⟩, ⟨14, 495⟩, ⟨15, 495⟩]⟩
private theorem high_15_2_ok : checkOtherDualFrom true ⟨15, 0, [2], false, 4⟩ high_15_2 = true := by decide +kernel
def high_15_3 : OtherCert :=
  ⟨[0, 0, 6, 0, 0, 0, 0], [⟨2, 201⟩, ⟨4, 201⟩, ⟨5, 285⟩, ⟨6, 285⟩, ⟨7, 360⟩, ⟨8, 420⟩, ⟨9, 420⟩, ⟨10, 462⟩, ⟨11, 486⟩, ⟨12, 486⟩, ⟨13, 486⟩, ⟨14, 486⟩, ⟨15, 495⟩]⟩
private theorem high_15_3_ok : checkOtherDualFrom true ⟨15, 0, [3], false, 4⟩ high_15_3 = true := by decide +kernel
def high_15_23 : OtherCert :=
  ⟨[0, 9, (-1), 0, 0, 0, 0], [⟨4, 155⟩, ⟨5, 215⟩, ⟨6, 215⟩, ⟨7, 265⟩, ⟨8, 301⟩, ⟨9, 301⟩, ⟨10, 314⟩, ⟨11, 314⟩, ⟨12, 324⟩, ⟨13, 324⟩, ⟨14, 324⟩, ⟨15, 328⟩]⟩
private theorem high_15_23_ok : checkOtherDualFrom true ⟨15, 0, [2, 3], false, 4⟩ high_15_23 = true := by decide +kernel

theorem caseII_15_high (hII : CaseIICore G) (hcard : (counts G).card = 15)
    (hge : ∀ v ∈ core G, 2 ≤ G.numTrianglesAtVertex v) :
    ∃ S, Feasible G S ∧ (15 + 1) / 2 ≤ S.card := by
  rcases caseII_high_pivots G hII hge with hI | hI | hI
  · exact high_plain G hII hcard ⟨7, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_15_2_ok
  · exact high_plain G hII hcard ⟨7, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_15_3_ok
  · exact high_plain G hII hcard ⟨7, by decide⟩ hge ⟨by decide, by simpa using hI.symm⟩ high_15_23_ok

end WrittenOnTheWallII.GraphConjecture384b
