module

public import Wowii384b.Certs11One
public import Wowii384b.Common11
public import Wowii384b.OneResidual

@[expose] public section

/-! One-ear cores at h = 11. Two patterns require fixing the number of edges
from a singleton group to a group of three vertices. -/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar
open Finset SimpleGraph
namespace Pin11
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Group 2 has a single vertex. Condition on its number of neighbors in group 1. -/
def pin (k a : ℕ) (Z : List ℕ) : Bool := a != 2 || Z.getD 1 0 == k

private theorem pin_sound (hE : EarCore G) (hcard : (counts G).card = 11) {s : JSpec}
    (D : JointData G s) (hh : s.h = 11) (hdeg : s.pivots ≠ [])
    (hsize : s.sizes = [2,3,1,1] ∨ s.sizes = [3,3,1,1])
    (hcert : ∀ k ≤ 3, ∃ c, checkRestricted (pin k) s c = true) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  have hlen : D.groups.length = 4 := by
    have ht := congrArg List.length D.groups_card
    rw [List.length_map] at ht
    rcases hsize with h|h <;> rw [ht,h] <;> rfl
  have card (i : ℕ) (hi : i < 4) : (D.groups.getD i ∅).card = s.sizes.getD i 0 := by
    have hh' : i < D.groups.length := hlen ▸ hi
    rw [← D.groups_card,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh',Option.getD_some,
        List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hh']
    rfl
  have hc : (D.groups.getD 2 ∅).card = 1 := by
    rw [card 2 (by decide)]
    rcases hsize with h|h <;> rw [h] <;> rfl
  obtain ⟨v,hv⟩ := card_eq_one.mp hc
  let k := (G.neighborFinset v ∩ D.groups.getD 1 ∅).card
  have hk : k ≤ 3 := by
    refine (card_le_card inter_subset_right).trans ?_
    rw [card 1 (by decide)]
    rcases hsize with h|h <;> rw [h] <;> decide
  obtain ⟨c,hc⟩ := hcert k hk
  have hcp : s.commonPivots = (D.piv.toFinset.filter fun p => G.Adj p D.x ∧ G.Adj p D.y).card := by
    apply D.commonPivots_eq
    intro i hi
    rw [hlen] at hi
    rw [← card_pos,card i hi]
    rcases hsize with h|h <;> rw [h] <;> interval_cases i <;> decide
  have hok : ∀ w ∈ D.U, pin k (D.gidx w) (D.Zof w) = true := by
    intro w hw
    by_cases he : D.gidx w = 2
    · have hm := (D.gidx_spec hw).2
      rw [he,hv,mem_singleton] at hm
      subst w
      unfold pin JointData.Zof
      rw [he,hlen]
      simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq]
      rfl
    · simp [pin,he]
  obtain ⟨S,hS,hS'⟩ := joint_ear_sound_restricted hE D (hcard.trans hh.symm) (by rw [hh]) hc hcp hok
    (fun he => (hdeg he).elim)
  exact ⟨S,hS,by rw [hh] at hS'; exact hS'⟩

private theorem pin_4_0 : checkRestricted (pin 0) ⟨11, 0, 4, [3], [0, 1, 8, 9], [3, 3, 1, 1], 3, false⟩
    ⟨[([0, 0, 1, 1], 31950603), ([0, 1, 1, 1], 25411758), ([0, 2, 1, 1], 36641145), ([0, 3, 0, 0], 31938417), ([1, 0, 0, 0], 3347400), ([1, 0, 1, 1], 36829812), ([1, 1, 0, 0], 12700313), ([1, 1, 1, 1], 14524966), ([1, 2, 0, 0], 16893922), ([2, 0, 0, 0], 44115942)], [536357, (-9883966), (-4753547), 14101057, (-104633), (-31569123), (-22972764), 40216497, (-28593992), (-18854618), 6217870, (-11633238)], [319511273, 323287243, 357395906, 416235550, 479837345, 484368953, 566228721, 577362387]⟩ = true := by decide +kernel
private theorem pin_4_1 : checkRestricted (pin 1) ⟨11, 0, 4, [3], [0, 1, 8, 9], [3, 3, 1, 1], 3, false⟩
    ⟨[([0, 0, 1, 1], 6345), ([0, 1, 1, 1], 5671362), ([0, 2, 0, 0], 27432), ([0, 2, 1, 1], 61895211), ([0, 3, 0, 0], 70646931), ([1, 0, 1, 1], 52222044), ([1, 1, 0, 0], 3747676), ([1, 1, 1, 1], 20726509), ([1, 2, 0, 0], 17687243), ([2, 0, 0, 0], 30148575)], [(-59364921), (-10220046), 10653660, 58928507, (-9057007), (-61990604), (-10194760), (-5440215), (-16673248), (-48275599), (-1202038), 0], [286548888, 287875525, 330024076, 393039001, 420678680, 460836721, 502275216, 507321387]⟩ = true := by decide +kernel
private theorem pin_4_2 : checkRestricted (pin 2) ⟨11, 0, 4, [3], [0, 1, 8, 9], [3, 3, 1, 1], 3, false⟩
    ⟨[([0, 1, 1, 1], 37743), ([0, 2, 0, 0], 91362), ([0, 2, 1, 1], 36641199), ([0, 3, 0, 0], 45940266), ([1, 0, 1, 1], 47541777), ([1, 1, 0, 0], 4466760), ([1, 1, 1, 1], 37717307), ([1, 2, 0, 0], 20290718), ([2, 0, 0, 0], 12950142)], [(-110624964), (-27173255), 40294591, 97499936, (-17509615), (-21153071), (-298266), (-63354445), (-3738587), (-57206277), (-6139421), 0], [233631907, 240459351, 312298063, 380668386, 416948693, 423419981, 454528438, 455385791]⟩ = true := by decide +kernel
private theorem pin_4_3 : checkRestricted (pin 3) ⟨11, 0, 4, [3], [0, 1, 8, 9], [3, 3, 1, 1], 3, false⟩
    ⟨[([0, 0, 1, 1], 32435100), ([0, 1, 1, 1], 14635104), ([0, 2, 0, 0], 50241), ([0, 2, 1, 1], 34974459), ([0, 3, 0, 0], 52571025), ([1, 0, 1, 1], 43995843), ([1, 1, 0, 0], 10783719), ([1, 1, 1, 1], 22799008), ([1, 2, 0, 0], 17678593), ([2, 0, 0, 0], 24225018)], [(-23523820), 1366058, (-8743102), 30900063, (-11579962), (-32363285), (-26732019), (-46299015), (-20928996), (-39643374), 7259836, 0], [305470841, 305539465, 346470220, 428357265, 478976481, 478976481, 535002211, 536667543]⟩ = true := by decide +kernel
private theorem pin_4 (hE : EarCore G) (hcard : (counts G).card = 11)
    (D : JointData G ⟨11, 0, 4, [3], [0, 1, 8, 9], [3, 3, 1, 1], 3, false⟩) : ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  refine pin_sound hE hcard D rfl (by decide) (by decide) ?_
  intro k hk
  interval_cases k
  · exact ⟨_,pin_4_0⟩
  · exact ⟨_,pin_4_1⟩
  · exact ⟨_,pin_4_2⟩
  · exact ⟨_,pin_4_3⟩
private theorem pin_3_0 : checkRestricted (pin 0) ⟨11, 0, 3, [2, 3], [1, 2, 8, 9], [2, 3, 1, 1], 3, false⟩
    ⟨[([0, 0, 1, 1], 86724312), ([0, 1, 0, 0], 35981890), ([0, 2, 0, 0], 36586416), ([1, 0, 0, 0], 31741104), ([1, 0, 1, 1], 77423985), ([2, 0, 0, 0], 77240592)], [13385802, 3702688, (-18828164), 1739639, 24877114, 28480624, (-537900), 24611862, (-12643794), (-20567805), 30090108, 7405383, (-8134503)], [288592217, 288592217, 367553274, 367553274, 372469497, 446960710, 446960710]⟩ = true := by decide +kernel
private theorem pin_3_1 : checkRestricted (pin 1) ⟨11, 0, 3, [2, 3], [1, 2, 8, 9], [2, 3, 1, 1], 3, false⟩
    ⟨[([0, 0, 1, 1], 61213296), ([0, 1, 0, 0], 2301010), ([0, 2, 0, 0], 39501970), ([1, 0, 0, 0], 4761543), ([1, 0, 1, 1], 136399116), ([2, 0, 0, 0], 131056446)], [11868789, (-8724954), (-1506583), (-1637331), 30125155, (-51963010), 5319017, 36684669, (-24792980), 130700, 55286741, (-17449886), (-36726425)], [241445808, 241445808, 287701478, 287701478, 309656056, 388567105, 388567105]⟩ = true := by decide +kernel
private theorem pin_3_2 : checkRestricted (pin 2) ⟨11, 0, 3, [2, 3], [1, 2, 8, 9], [2, 3, 1, 1], 3, false⟩
    ⟨[([0, 0, 1, 1], 7786914), ([0, 1, 0, 0], 14336116), ([0, 2, 0, 0], 54020888), ([1, 0, 1, 1], 154561596), ([2, 0, 0, 0], 78018882)], [12833900, (-4871658), 3890220, (-11852746), 20717835, (-40366510), 11667654, (-6729118), (-25053470), 15742915, 61706424, (-9743251), 0], [269896402, 269896402, 341764841, 341764841, 343462478, 380045690, 380045690]⟩ = true := by decide +kernel
private theorem pin_3_3 : checkRestricted (pin 3) ⟨11, 0, 3, [2, 3], [1, 2, 8, 9], [2, 3, 1, 1], 3, false⟩
    ⟨[([0, 0, 1, 1], 26085870), ([0, 1, 0, 0], 45062740), ([0, 2, 0, 0], 46755610), ([1, 0, 1, 1], 132403275), ([2, 0, 0, 0], 33652530)], [16513879, 252965, (-12811213), (-3955947), 11928156, 11956745, 11520425, (-40715175), (-12463585), (-8855297), 46784916, 506015, (-33672)], [292016354, 292016354, 374198591, 374198591, 374198591, 385622291, 385622291]⟩ = true := by decide +kernel
private theorem pin_3 (hE : EarCore G) (hcard : (counts G).card = 11)
    (D : JointData G ⟨11, 0, 3, [2, 3], [1, 2, 8, 9], [2, 3, 1, 1], 3, false⟩) : ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  refine pin_sound hE hcard D rfl (by decide) (by decide) ?_
  intro k hk
  interval_cases k
  · exact ⟨_,pin_3_0⟩
  · exact ⟨_,pin_3_1⟩
  · exact ⟨_,pin_3_2⟩
  · exact ⟨_,pin_3_3⟩

end Pin11

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem odd_11_one (hE : EarCore G) {e : α} (hone : lowTri G = {e}) (hcard : (counts G).card = 11) :
    ∃ S, Feasible G S ∧ 6 ≤ S.card := by
  refine one_ear_of_residual hE hone hcard rfl certs11One residual11 certs11One_ok
    certs11One_cover ?_
  intro s hs D
  simp only [residual11, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact common11_2_2_0_3 hE hcard D
  · exact common11_2_3_0_3 hE hcard D
  · exact common11_3_1_1_3 hE hcard D
  · exact common11_3_3_0_3 hE hcard D
  · exact Pin11.pin_3 hE hcard D
  · exact common11_3_3_0_4 hE hcard D
  · exact Pin11.pin_4 hE hcard D
  · exact common11_4_1_1_4 hE hcard D

end WrittenOnTheWallII.GraphConjecture384b.JointEar
