module

public import Wowii384b.EarBridge
public import Wowii384b.Odd17One

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture384b.Certs17
open SimpleGraph Finset UniformCert JointCert OtherBridge EarBridge

/-! ### Size h = 17 -/

def other_17_0_0 : OtherCert :=
  ⟨[64, 0, 0, 0, 0, 0, 0], [⟨2, 910⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1736⟩, ⟨9, 1736⟩, ⟨10, 1820⟩, ⟨11, 1820⟩, ⟨12, 1911⟩, ⟨13, 1911⟩, ⟨14, 1911⟩, ⟨15, 1911⟩, ⟨16, 1911⟩]⟩
private theorem other_17_0_0_ok : checkOtherDual ⟨17, 0, [1], false, 5⟩ other_17_0_0 = true := by decide +kernel
def other_17_0_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 910⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1736⟩, ⟨9, 1736⟩, ⟨10, 1820⟩, ⟨11, 1820⟩, ⟨12, 1911⟩, ⟨13, 1911⟩, ⟨14, 1911⟩, ⟨15, 1911⟩, ⟨16, 1911⟩]⟩
private theorem other_17_0_1_ok : checkOtherDual ⟨17, 0, [2], false, 5⟩ other_17_0_1 = true := by decide +kernel
def other_17_0_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 910⟩, ⟨2, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1736⟩, ⟨9, 1736⟩, ⟨10, 1876⟩, ⟨11, 1946⟩, ⟨12, 1946⟩, ⟨13, 1946⟩, ⟨14, 1946⟩, ⟨15, 1981⟩, ⟨16, 1981⟩]⟩
private theorem other_17_0_2_ok : checkOtherDual ⟨17, 0, [3], false, 5⟩ other_17_0_2 = true := by decide +kernel
def other_17_0_3 : OtherCert :=
  ⟨[21, (-9), (-3), 0, 0, 0, 0], [⟨3, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1176⟩, ⟨9, 1176⟩, ⟨10, 1177⟩, ⟨11, 1187⟩, ⟨12, 1227⟩, ⟨13, 1227⟩, ⟨14, 1227⟩, ⟨15, 1227⟩, ⟨16, 1237⟩]⟩
private theorem other_17_0_3_ok : checkOtherDual ⟨17, 0, [1, 2], false, 5⟩ other_17_0_3 = true := by decide +kernel
def other_17_0_4 : OtherCert :=
  ⟨[0, 0, 0, (-4), 32, (-4), 0], [⟨3, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1088⟩, ⟨9, 1088⟩, ⟨10, 1088⟩, ⟨11, 1178⟩, ⟨12, 1178⟩, ⟨13, 1178⟩, ⟨14, 1178⟩, ⟨15, 1178⟩, ⟨16, 1243⟩]⟩
private theorem other_17_0_4_ok : checkOtherDual ⟨17, 0, [1, 2], true, 5⟩ other_17_0_4 = true := by decide +kernel
def other_17_0_5 : OtherCert :=
  ⟨[21, (-3), (-9), 0, 0, 0, 0], [⟨2, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1176⟩, ⟨9, 1176⟩, ⟨10, 1177⟩, ⟨11, 1193⟩, ⟨12, 1227⟩, ⟨13, 1227⟩, ⟨14, 1227⟩, ⟨15, 1227⟩, ⟨16, 1243⟩]⟩
private theorem other_17_0_5_ok : checkOtherDual ⟨17, 0, [1, 3], false, 5⟩ other_17_0_5 = true := by decide +kernel
def other_17_0_6 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1176⟩, ⟨9, 1176⟩, ⟨10, 1196⟩, ⟨11, 1196⟩, ⟨12, 1246⟩, ⟨13, 1246⟩, ⟨14, 1246⟩, ⟨15, 1246⟩, ⟨16, 1246⟩]⟩
private theorem other_17_0_6_ok : checkOtherDual ⟨17, 0, [2, 3], false, 5⟩ other_17_0_6 = true := by decide +kernel
def other_17_0_7 : OtherCert :=
  ⟨[8, (-4), (-4), 0, 0, 0, 0], [⟨4, 456⟩, ⟨5, 596⟩, ⟨6, 596⟩, ⟨7, 696⟩, ⟨8, 729⟩, ⟨9, 729⟩, ⟨10, 729⟩, ⟨11, 747⟩, ⟨12, 758⟩, ⟨13, 758⟩, ⟨14, 758⟩, ⟨15, 758⟩, ⟨16, 772⟩]⟩
private theorem other_17_0_7_ok : checkOtherDual ⟨17, 0, [1, 2, 3], false, 5⟩ other_17_0_7 = true := by decide +kernel
def other_17_0_8 : OtherCert :=
  ⟨[0, 0, (-6), (-2), 18, (-2), 0], [⟨4, 456⟩, ⟨5, 596⟩, ⟨6, 596⟩, ⟨7, 689⟩, ⟨8, 689⟩, ⟨9, 689⟩, ⟨10, 689⟩, ⟨11, 744⟩, ⟨12, 744⟩, ⟨13, 744⟩, ⟨14, 744⟩, ⟨15, 744⟩, ⟨16, 778⟩]⟩
private theorem other_17_0_8_ok : checkOtherDual ⟨17, 0, [1, 2, 3], true, 5⟩ other_17_0_8 = true := by decide +kernel
def other_17_1_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 1210⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1736⟩, ⟨9, 1736⟩, ⟨10, 1820⟩, ⟨11, 1820⟩, ⟨12, 1911⟩, ⟨13, 1911⟩, ⟨14, 1911⟩, ⟨15, 1911⟩, ⟨16, 1911⟩]⟩
private theorem other_17_1_0_ok : checkOtherDual ⟨17, 1, [2], false, 5⟩ other_17_1_0 = true := by decide +kernel
def other_17_1_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 1210⟩, ⟨2, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1736⟩, ⟨9, 1736⟩, ⟨10, 1876⟩, ⟨11, 1946⟩, ⟨12, 1946⟩, ⟨13, 1946⟩, ⟨14, 1946⟩, ⟨15, 1981⟩, ⟨16, 1981⟩]⟩
private theorem other_17_1_1_ok : checkOtherDual ⟨17, 1, [3], false, 5⟩ other_17_1_1 = true := by decide +kernel
def other_17_1_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨1, 825⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1176⟩, ⟨9, 1176⟩, ⟨10, 1196⟩, ⟨11, 1196⟩, ⟨12, 1246⟩, ⟨13, 1246⟩, ⟨14, 1246⟩, ⟨15, 1246⟩, ⟨16, 1246⟩]⟩
private theorem other_17_1_2_ok : checkOtherDual ⟨17, 1, [2, 3], false, 5⟩ other_17_1_2 = true := by decide +kernel
def other_17_2_0 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1176⟩, ⟨9, 1176⟩, ⟨10, 1196⟩, ⟨11, 1196⟩, ⟨12, 1246⟩, ⟨13, 1246⟩, ⟨14, 1246⟩, ⟨15, 1246⟩, ⟨16, 1246⟩]⟩
private theorem other_17_2_0_ok : checkOtherDual ⟨17, 2, [2], false, 5⟩ other_17_2_0 = true := by decide +kernel
def other_17_2_1 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1176⟩, ⟨9, 1176⟩, ⟨10, 1231⟩, ⟨11, 1266⟩, ⟨12, 1266⟩, ⟨13, 1266⟩, ⟨14, 1266⟩, ⟨15, 1281⟩, ⟨16, 1281⟩]⟩
private theorem other_17_2_1_ok : checkOtherDual ⟨17, 2, [3], false, 5⟩ other_17_2_1 = true := by decide +kernel
def other_17_2_2 : OtherCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 456⟩, ⟨5, 596⟩, ⟨6, 596⟩, ⟨7, 696⟩, ⟨8, 751⟩, ⟨9, 751⟩, ⟨10, 751⟩, ⟨11, 751⟩, ⟨12, 772⟩, ⟨13, 776⟩, ⟨14, 776⟩, ⟨15, 776⟩, ⟨16, 776⟩]⟩
private theorem other_17_2_2_ok : checkOtherDual ⟨17, 2, [2, 3], false, 5⟩ other_17_2_2 = true := by decide +kernel
def ear_17_1_0 : EarCert :=
  ⟨[20, 0, 0, (-14), (-12), 103, 0], [⟨2, 910⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1736⟩, ⟨9, 1736⟩, ⟨10, 1784⟩, ⟨11, 1784⟩, ⟨12, 1934⟩, ⟨13, 1934⟩, ⟨14, 1934⟩, ⟨15, 1934⟩, ⟨16, 1934⟩]⟩
private theorem ear_17_1_0_ok : checkEarDual ⟨17, true, [], 0, false, 5⟩ ear_17_1_0 = true := by decide +kernel
def ear_17_1_1 : EarCert :=
  ⟨[18, 0, 0, (-30), 0, 0, 207], [⟨2, 910⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1736⟩, ⟨9, 1736⟩, ⟨10, 1837⟩, ⟨11, 1837⟩, ⟨12, 1946⟩, ⟨13, 1946⟩, ⟨14, 1946⟩, ⟨15, 1946⟩, ⟨16, 1946⟩]⟩
private theorem ear_17_1_1_ok : checkEarDual ⟨17, true, [], 1, false, 5⟩ ear_17_1_1 = true := by decide +kernel
def ear_17_1_2 : EarCert :=
  ⟨[1, 0, 0, (-5), 0, 0, 44], [⟨2, 910⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1708⟩, ⟨9, 1708⟩, ⟨10, 1848⟩, ⟨11, 1848⟩, ⟨12, 1946⟩, ⟨13, 1946⟩, ⟨14, 1946⟩, ⟨15, 1946⟩, ⟨16, 1946⟩]⟩
private theorem ear_17_1_2_ok : checkEarDual ⟨17, true, [], 2, false, 5⟩ ear_17_1_2 = true := by decide +kernel
def ear_17_1_3 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 910⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1246⟩, ⟨6, 1246⟩, ⟨7, 1526⟩, ⟨8, 1666⟩, ⟨9, 1736⟩, ⟨10, 1876⟩, ⟨11, 1876⟩, ⟨12, 1946⟩, ⟨13, 1946⟩, ⟨14, 1946⟩, ⟨15, 1946⟩, ⟨16, 1946⟩]⟩
private theorem ear_17_1_3_ok : checkEarDual ⟨17, true, [], 3, false, 5⟩ ear_17_1_3 = true := by decide +kernel
def ear_17_1_4 : EarCert :=
  ⟨[24, (-3), 12, (-12), (-11), 73, 0], [⟨3, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1158⟩, ⟨9, 1176⟩, ⟨10, 1205⟩, ⟨11, 1205⟩, ⟨12, 1228⟩, ⟨13, 1246⟩, ⟨14, 1246⟩, ⟨15, 1246⟩, ⟨16, 1246⟩]⟩
private theorem ear_17_1_4_ok : checkEarDual ⟨17, true, [2], 0, false, 5⟩ ear_17_1_4 = true := by decide +kernel
def ear_17_1_5 : EarCert :=
  ⟨[2, 3, 10, (-23), (-9), 0, 92], [⟨3, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1164⟩, ⟨9, 1176⟩, ⟨10, 1209⟩, ⟨11, 1209⟩, ⟨12, 1234⟩, ⟨13, 1257⟩, ⟨14, 1257⟩, ⟨15, 1257⟩, ⟨16, 1257⟩]⟩
private theorem ear_17_1_5_ok : checkEarDual ⟨17, true, [2], 1, false, 5⟩ ear_17_1_5 = true := by decide +kernel
def ear_17_1_6 : EarCert :=
  ⟨[(-2), 9, 10, (-5), (-7), 0, 41], [⟨3, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1170⟩, ⟨9, 1171⟩, ⟨10, 1215⟩, ⟨11, 1215⟩, ⟨12, 1240⟩, ⟨13, 1251⟩, ⟨14, 1258⟩, ⟨15, 1258⟩, ⟨16, 1258⟩]⟩
private theorem ear_17_1_6_ok : checkEarDual ⟨17, true, [2], 2, false, 5⟩ ear_17_1_6 = true := by decide +kernel
def ear_17_1_7 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨3, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1126⟩, ⟨9, 1176⟩, ⟨10, 1196⟩, ⟨11, 1196⟩, ⟨12, 1231⟩, ⟨13, 1246⟩, ⟨14, 1246⟩, ⟨15, 1246⟩, ⟨16, 1246⟩]⟩
private theorem ear_17_1_7_ok : checkEarDual ⟨17, true, [2], 3, false, 5⟩ ear_17_1_7 = true := by decide +kernel
def ear_17_1_8 : EarCert :=
  ⟨[26, (-9), 0, (-12), (-3), 77, 0], [⟨2, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1152⟩, ⟨9, 1176⟩, ⟨10, 1207⟩, ⟨11, 1207⟩, ⟨12, 1222⟩, ⟨13, 1246⟩, ⟨14, 1246⟩, ⟨15, 1246⟩, ⟨16, 1246⟩]⟩
private theorem ear_17_1_8_ok : checkEarDual ⟨17, true, [3], 0, false, 5⟩ ear_17_1_8 = true := by decide +kernel
def ear_17_1_9 : EarCert :=
  ⟨[0, (-11), 0, (-4), (-5), 0, 75], [⟨2, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1150⟩, ⟨9, 1176⟩, ⟨10, 1201⟩, ⟨11, 1201⟩, ⟨12, 1220⟩, ⟨13, 1255⟩, ⟨14, 1255⟩, ⟨15, 1255⟩, ⟨16, 1255⟩]⟩
private theorem ear_17_1_9_ok : checkEarDual ⟨17, true, [3], 1, false, 5⟩ ear_17_1_9 = true := by decide +kernel
def ear_17_1_10 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1021⟩, ⟨8, 1126⟩, ⟨9, 1126⟩, ⟨10, 1206⟩, ⟨11, 1206⟩, ⟨12, 1231⟩, ⟨13, 1256⟩, ⟨14, 1266⟩, ⟨15, 1266⟩, ⟨16, 1266⟩]⟩
private theorem ear_17_1_10_ok : checkEarDual ⟨17, true, [3], 2, false, 5⟩ ear_17_1_10 = true := by decide +kernel
def ear_17_1_11 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 657⟩, ⟨4, 657⟩, ⟨5, 881⟩, ⟨6, 881⟩, ⟨7, 1056⟩, ⟨8, 1126⟩, ⟨9, 1176⟩, ⟨10, 1231⟩, ⟨11, 1231⟩, ⟨12, 1231⟩, ⟨13, 1266⟩, ⟨14, 1266⟩, ⟨15, 1266⟩, ⟨16, 1266⟩]⟩
private theorem ear_17_1_11_ok : checkEarDual ⟨17, true, [3], 3, false, 5⟩ ear_17_1_11 = true := by decide +kernel
def ear_17_1_12 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 456⟩, ⟨5, 596⟩, ⟨6, 596⟩, ⟨7, 676⟩, ⟨8, 736⟩, ⟨9, 746⟩, ⟨10, 746⟩, ⟨11, 746⟩, ⟨12, 771⟩, ⟨13, 776⟩, ⟨14, 776⟩, ⟨15, 776⟩, ⟨16, 776⟩]⟩
private theorem ear_17_1_12_ok : checkEarDual ⟨17, true, [2, 3], 0, false, 5⟩ ear_17_1_12 = true := by decide +kernel
def ear_17_1_13 : EarCert :=
  ⟨[3, (-3), 2, (-2), (-2), 0, 55], [⟨4, 456⟩, ⟨5, 596⟩, ⟨6, 596⟩, ⟨7, 696⟩, ⟨8, 733⟩, ⟨9, 750⟩, ⟨10, 750⟩, ⟨11, 750⟩, ⟨12, 768⟩, ⟨13, 775⟩, ⟨14, 775⟩, ⟨15, 775⟩, ⟨16, 775⟩]⟩
private theorem ear_17_1_13_ok : checkEarDual ⟨17, true, [2, 3], 1, false, 5⟩ ear_17_1_13 = true := by decide +kernel
def ear_17_1_14 : EarCert :=
  ⟨[3, 4, 14, (-3), (-2), 0, 34], [⟨4, 456⟩, ⟨5, 596⟩, ⟨6, 596⟩, ⟨7, 694⟩, ⟨8, 740⟩, ⟨9, 754⟩, ⟨10, 769⟩, ⟨11, 769⟩, ⟨12, 775⟩, ⟨13, 784⟩, ⟨14, 784⟩, ⟨15, 784⟩, ⟨16, 784⟩]⟩
private theorem ear_17_1_14_ok : checkEarDual ⟨17, true, [2, 3], 2, false, 5⟩ ear_17_1_14 = true := by decide +kernel
def ear_17_1_15 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨4, 456⟩, ⟨5, 596⟩, ⟨6, 596⟩, ⟨7, 696⟩, ⟨8, 726⟩, ⟨9, 751⟩, ⟨10, 751⟩, ⟨11, 751⟩, ⟨12, 771⟩, ⟨13, 776⟩, ⟨14, 776⟩, ⟨15, 776⟩, ⟨16, 776⟩]⟩
private theorem ear_17_1_15_ok : checkEarDual ⟨17, true, [2, 3], 3, false, 5⟩ ear_17_1_15 = true := by decide +kernel
def ear_17_1_16 : EarCert :=
  ⟨[(-1), 0, 0, (-114), (-108), 0, 0], [⟨2, 1424⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1163⟩, ⟨6, 1246⟩, ⟨7, 1471⟩, ⟨8, 1702⟩, ⟨9, 1702⟩, ⟨10, 1702⟩, ⟨11, 1702⟩, ⟨12, 1838⟩, ⟨13, 1838⟩, ⟨14, 1838⟩, ⟨15, 1838⟩, ⟨16, 1838⟩]⟩
private theorem ear_17_1_16_ok : checkEarDual ⟨17, true, [], 0, true, 5⟩ ear_17_1_16 = true := by decide +kernel
def ear_17_1_17 : EarCert :=
  ⟨[(-5), 0, 0, 7, (-23), 0, 156], [⟨2, 1212⟩, ⟨3, 910⟩, ⟨4, 910⟩, ⟨5, 1167⟩, ⟨6, 1246⟩, ⟨7, 1475⟩, ⟨8, 1706⟩, ⟨9, 1706⟩, ⟨10, 1832⟩, ⟨11, 1832⟩, ⟨12, 1923⟩, ⟨13, 1923⟩, ⟨14, 1923⟩, ⟨15, 1923⟩, ⟨16, 1923⟩]⟩
private theorem ear_17_1_17_ok : checkEarDual ⟨17, true, [], 1, true, 5⟩ ear_17_1_17 = true := by decide +kernel
def ear_17_1_18 : EarCert :=
  ⟨[0, 0, 0, 0, 0, 0, 0], [⟨2, 1035⟩, ⟨4, 657⟩, ⟨5, 825⟩, ⟨6, 881⟩, ⟨7, 1021⟩, ⟨8, 1156⟩, ⟨9, 1156⟩, ⟨10, 1156⟩, ⟨11, 1156⟩, ⟨12, 1231⟩, ⟨13, 1236⟩, ⟨14, 1236⟩, ⟨15, 1236⟩, ⟨16, 1236⟩]⟩
private theorem ear_17_1_18_ok : checkEarDual ⟨17, true, [3], 0, true, 5⟩ ear_17_1_18 = true := by decide +kernel
def ear_17_1_19 : EarCert :=
  ⟨[0, (-9), 0, 3, (-6), 0, 47], [⟨2, 828⟩, ⟨4, 657⟩, ⟨5, 825⟩, ⟨6, 881⟩, ⟨7, 1021⟩, ⟨8, 1152⟩, ⟨9, 1156⟩, ⟨10, 1173⟩, ⟨11, 1173⟩, ⟨12, 1222⟩, ⟨13, 1253⟩, ⟨14, 1253⟩, ⟨15, 1253⟩, ⟨16, 1253⟩]⟩
private theorem ear_17_1_19_ok : checkEarDual ⟨17, true, [3], 1, true, 5⟩ ear_17_1_19 = true := by decide +kernel

theorem caseII_17 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hII : CaseIICore G) (hcard : (counts G).card = 17) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  rcases hII.shape with hpl | ⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩
  · rcases caseII_pivot_cases G hII with ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_0_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_1_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_2_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_3_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_4_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_5_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_6_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_7_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inl ⟨hpl, other_17_0_8_ok⟩)
  · rcases caseII_pivot_cases G hII with ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩ | ⟨hI, hadj⟩
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, other_17_1_0_ok⟩)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, other_17_1_1_ok⟩)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exact other_dual_caseII G hII hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ (by simp [hadj]) (Or.inr ⟨⟨s, hsC, w, hwC, hsw, hcn2, hts1, hext, hrest⟩, other_17_1_2_ok⟩)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)
    · exfalso
      have h1I : (1 : ℕ) ∈ (pivots G).image G.numTrianglesAtVertex := by rw [hI]; simp
      obtain ⟨p, hp, htp1⟩ := mem_image.mp h1I
      have heq := hII.inj_counts hsC ((mem_pivots G).mp hp).1 (hts1.trans htp1.symm)
      have hpv := (mem_pivots G).mp hp
      rw [heq, hpv.2.2, card_neighborFinset_eq_degree, hpv.2.1] at hcn2
      exact absurd hcn2 (by decide)

theorem petal_17 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hP : PetalCore G) (hcard : (counts G).card = 17) (hpiv : (pivots G).Nonempty) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  rcases petal_pivot_cases G hP hpiv with hI | hI | hI
  · exact other_dual_petal G hP hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ other_17_2_0_ok
  · exact other_dual_petal G hP hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ other_17_2_1_ok
  · exact other_dual_petal G hP hcard ⟨8, by decide⟩ ⟨by decide, by simpa using hI.symm⟩ other_17_2_2_ok

theorem ear_17 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hE : EarCore G) (hcard : (counts G).card = 17) :
    ∃ S : Finset α, Feasible G S ∧ (17 + 1) / 2 ≤ S.card := by
  obtain ⟨many, pivs, q, low, e₁, x, y, hmany, hpivs, hq3, hlow_imp, hnd, hmem1, hmem2, he₁, hx, hy, he₁x, he₁y, hxy, hNe₁, hq, hlow⟩ := ear_strata_cases G hE
  have hU_card : (core G \ pivots G).card = 15 - pivs.length := by
    have hpiv_sub : pivots G ⊆ core G := fun p hp => ((mem_pivots G).mp hp).1
    have hpiv_c : (pivots G).card = pivs.length := by
      have h1 : ((pivots G).image G.numTrianglesAtVertex).card = (pivots G).card := card_image_of_injOn (hE.inj_counts.mono fun v hv => hpiv_sub hv)
      have h2 : (pivots G).image G.numTrianglesAtVertex = pivs.toFinset := by ext t; simp only [List.mem_toFinset]; exact ⟨hmem2 t, hmem1 t⟩
      rw [← h1, h2, List.toFinset_card_of_nodup hnd]
    rw [card_sdiff_of_subset hpiv_sub, ← hpiv_c]; have := hE.card_eq; omega
  cases many
  · have h1 : (lowTri G).card = 1 := by
      have := hE.ears_nonempty.card_pos; have := hmany; simp at this; omega
    obtain ⟨e, he⟩ := card_eq_one.mp h1
    exact JointEar.odd_17_one hE he hcard
  · cases low
    · rcases hpivs with rfl | rfl | rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_0_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_1_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_2_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_3_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_4_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_5_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_6_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_7_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_8_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_9_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_10_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_11_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_12_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_13_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_14_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_15_ok
    · obtain ⟨hp_no2, hq1⟩ := hlow_imp rfl
      rcases hp_no2 with rfl | rfl <;> interval_cases q
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_16_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_17_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_18_ok
      · exact ear_dual_sound G hE hcard ⟨8, by decide⟩ (by rw [hU_card]; decide) ⟨hnd, hmem1, hmem2⟩ hmany he₁ hx hy he₁x he₁y hxy hNe₁ hq hlow ear_17_1_19_ok

/-- All odd cores at `h = 17`. -/
theorem odd_17 {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hh : (counts G).card = 17) :
    ∃ S : Finset α, Feasible G S ∧ (counts G).card ≤ 2 * S.card := by
  by_contra hbad; push Not at hbad
  rcases odd_case_reduction G hconn (by omega) with ⟨S, hS, hSc⟩ | ⟨H, inst, hrefl, hcnt, hshape⟩
  · exact (Nat.not_le_of_lt (hbad S hS)) hSc
  have hcard_eq : (counts H).card = (counts G).card := congrArg Finset.card hcnt
  have hbadH : ∀ S, Feasible H S → 2 * S.card < (counts H).card := fun S hS => by
    rw [hcard_eq]; exact hbad S (hrefl S hS)
  have hHc : (counts H).card = 17 := hcard_eq.trans hh
  have hgo : (∃ S, Feasible H S ∧ (17 + 1) / 2 ≤ S.card) → False := by
    rintro ⟨S, hS, hSc⟩; have := hbadH S hS; omega
  rcases hshape with hII | hP | hE
  · exact hgo (caseII_17 H hII hHc)
  · have hpiv : (pivots H).Nonempty := Finset.card_pos.mp (by have := UniformCert.petal_pivot_budget H hP (by omega) hbadH; omega)
    exact hgo (petal_17 H hP hHc hpiv)
  · exact hgo (ear_17 H hE hHc)

end WrittenOnTheWallII.GraphConjecture384b.Certs17
