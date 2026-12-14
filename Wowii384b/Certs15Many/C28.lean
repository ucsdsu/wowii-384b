module

public import Wowii384b.Certs15Many.C27

@[expose] public section

/-! Certificate checks split by split_joint_cert_checks.py. -/

namespace WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table15_28_row0 : JSpec × JCert :=
  (⟨15, 2, 3, [2, 3], [0, 5, 7, 10, 11], [7, 1, 1, 1, 1], 0, false⟩, ⟨[([0, 1, 1, 1, 1], 1102485300), ([1, 1, 1, 1, 1], 157497900), ([2, 0, 0, 1, 1], 72053430), ([2, 1, 1, 0, 0], 71285275), ([2, 1, 1, 1, 1], 53374445), ([3, 0, 0, 1, 1], 43547031), ([3, 1, 1, 0, 0], 43086204), ([3, 1, 1, 1, 1], 32339715)], [(-256128951), 93197938, 37555078, 82298847, 43077067, (-306718996), (-154415834), (-303880153), (-198418658), 55642857, 10899088, 70913405, (-44743770), (-5521990), 39221776, 320494132, 325862002], [2827717149, 3812097224, 3908909667, 4115977377, 4115977377, 4215628663, 4383440648, 4416042678, 4419857530, 4522347659, 4570458512]⟩)
private theorem table15_28_row0_ok :
    checkJointEar table15_28_row0.1 table15_28_row0.2 = true := by decide +kernel

def table15_28 : List (JSpec × JCert) :=
  [table15_28_row0]

theorem table15_28_ok : table15_28.all (fun p => checkJointEar p.1 p.2) = true := by
  simp only [table15_28, List.all_cons, List.all_nil, Bool.true_and,
    table15_28_row0_ok]

end WrittenOnTheWallII.GraphConjecture384b.JointEar.Many
