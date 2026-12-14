module

public import Wowii384b.Certs15Many.C28

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table15 : List (JSpec × JCert) := table15_0 ++ table15_1 ++ table15_2 ++ table15_3 ++ table15_4 ++ table15_5 ++ table15_6 ++ table15_7 ++ table15_8 ++ table15_9 ++ table15_10 ++ table15_11 ++ table15_12 ++ table15_13 ++ table15_14 ++ table15_15 ++ table15_16 ++ table15_17 ++ table15_18 ++ table15_19 ++ table15_20 ++ table15_21 ++ table15_22 ++ table15_23 ++ table15_24 ++ table15_25 ++ table15_26 ++ table15_27 ++ table15_28

theorem table15_ok : ∀ p ∈ table15, checkJointEar p.1 p.2 = true := by
  intro p hp
  unfold table15 at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact List.all_eq_true.mp table15_0_ok p hp
  · exact List.all_eq_true.mp table15_1_ok p hp
  · exact List.all_eq_true.mp table15_2_ok p hp
  · exact List.all_eq_true.mp table15_3_ok p hp
  · exact List.all_eq_true.mp table15_4_ok p hp
  · exact List.all_eq_true.mp table15_5_ok p hp
  · exact List.all_eq_true.mp table15_6_ok p hp
  · exact List.all_eq_true.mp table15_7_ok p hp
  · exact List.all_eq_true.mp table15_8_ok p hp
  · exact List.all_eq_true.mp table15_9_ok p hp
  · exact List.all_eq_true.mp table15_10_ok p hp
  · exact List.all_eq_true.mp table15_11_ok p hp
  · exact List.all_eq_true.mp table15_12_ok p hp
  · exact List.all_eq_true.mp table15_13_ok p hp
  · exact List.all_eq_true.mp table15_14_ok p hp
  · exact List.all_eq_true.mp table15_15_ok p hp
  · exact List.all_eq_true.mp table15_16_ok p hp
  · exact List.all_eq_true.mp table15_17_ok p hp
  · exact List.all_eq_true.mp table15_18_ok p hp
  · exact List.all_eq_true.mp table15_19_ok p hp
  · exact List.all_eq_true.mp table15_20_ok p hp
  · exact List.all_eq_true.mp table15_21_ok p hp
  · exact List.all_eq_true.mp table15_22_ok p hp
  · exact List.all_eq_true.mp table15_23_ok p hp
  · exact List.all_eq_true.mp table15_24_ok p hp
  · exact List.all_eq_true.mp table15_25_ok p hp
  · exact List.all_eq_true.mp table15_26_ok p hp
  · exact List.all_eq_true.mp table15_27_ok p hp
  · exact List.all_eq_true.mp table15_28_ok p hp

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
