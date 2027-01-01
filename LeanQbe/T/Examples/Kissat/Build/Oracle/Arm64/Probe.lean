module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS70

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 0 .w64), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_probe_delta_ticks : armIsa.Hints := _decH #[
  "B2000010000120302020402200120010114201000262300022003166646XW001080eW00zd/F0001000"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : armIsa.Hints :=
  let h := _decH #[
  "gF351201120112100316220222070202070738120900290A0B1C0D19020140110E0F020003120102010212",
  "011902160203020200040201020202010203000216192916161602010201021201190G1E00160202000301",
  "00000H020102020201020300021619291616160G02090904220E04031E040E0E010H0210001G0G0G001G0G",
  "1202020G0I1201190201090202090009030026190J0G01060K0302110E044011090E0203160K0319191919",
  "19190202010200010022011918160D03020210040202010200000202020100020309020016031226191929",
  "12000202000016020201020001002201191D2710020909160K0202030100000H0202010200000202020100",
  "02030902001603022619192926191009020204290G040322040202010H121000190909001909120202090I",
  "2201190202010209080809020902000003002619191206120612011201161902382829XH00120010000000",
  "0034L755M0300003754L5M03000434L755M030001B4LX4875X07XGDXDBXBNXFCXCAX8O5M1KB0100C4L75X4",
  "8XHKX8O5MX07XDBXCAXBNXGDXFC1FC0100D4LX48XI975X07XGDXDBXBNXFCXCAXHKX8O5M2F2D0202D4L75X4",
  "8XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0000D4L75X48XHKY1FX8OX07XDBXCAXBNXGDXFC5M0D0000D4L75X4",
  "8XHKY1FX8O5MX07XDBXCAXBNXGDXFC0D0005D4L75X48XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0000D4L75X4",
  "8XHKY1FX8O5MX07XDBXCAXBNXGDXFC0D0002D4L75X48XHKY1FX8O5MX07XDBXCAXBNXGDXFC0D0001D4L75X4",
  "8XHKY1FX8O5MX07XDBXCAXBNXGDXFC0D0005D4L75X48XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0000D4L75X4",
  "8XHKY1FX8O5MX07XGDXDBXCAXBNXFC0D0000D4L75X48XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0005D4L75X4",
  "8XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0000D4L75X48XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0003D4L75X4",
  "8XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0001D4L75X48XHKY1FX8O5MX07XGDXDBXBNXFCXCA0D0005E4L75XH",
  "KY1F5MX48X07XGDXDBXBNXFCXCAX8OaRG12E0100F4LX4875aRGaU9XHKY1FX8O5MX07XGDXDBXBNXFCXCA22E",
  "F0203D4LXHKY1F755MX48X07XGDXDBXBNXFCXCAX8O0D0005D4L75XHKY1F5MX48X07XGDXDBXBNXFCXCAX8O0",
  "D0002D4L755MX48X07XGDXDBXBNXFCXCAX8OXHKY1F1ED0100F4LXHKY1FcKGcJJ755MX48X07XGDXDBXBNXFC",
  "XCAX8O22EF020744L75LF5M184010044L75LF5M04000044L75LF5M04000564L75LF5Me78eAD06000064L75",
  "LF5Me78eAD06000264L75LF5Me78eAD06000164L75LF5Me78eAD06000544L75LF5M184010054L75fG8LF5M",
  "0500005fG84L75LF5M05000574L75LF5MfG8gA7gIK07000074L75LF5MfG8gA7gIK07000374L75LF5MfG8gA",
  "7gIK07000174L75LF5MfG8gA7gIK07000444L75LF5M04000254L75LF5MhU0195010064L75hU0i12LF5M29G",
  "6020844L755MLF04000234L755M03000234L755M03000324L7502000B04012030R2040Q4305312XC232032",
  "252YL43263372226222273ZV23200220202201XSU65616460656061606C5116F6L6O51X66U6N51X36A54XD",
  "6060606K6I511666X366646N6666636266625126X1616466646X46466636266625126XI6B54X8666160606",
  "06XS6aaaWeWYaaaeeWWWWWmeWfXbWWmWWaeWaYYWmWWWWWWWWWWYrYXWWWWWYXXWgWWWWWWWXWWnWmWWWeeeee",
  "eWWXiXWWWeWWWWeWWfXaWWWWWWWaYWWWWWWWWWYYWWWWWWeaWWWWWWWWXWWWWWXiWaitWueWWga90XWWXXWWWW",
  "WWWWWWmWWWfWYeWWXYWWWWWWWWWWWWWWWWWWeWeWWWWWWWWWWWWWWWWWWWaWaWWWWWWWWeYWWWXWWWWWWWWWWW",
  "WWWWfWWWWWWWWWWWWWWWWWWWmWWWWWWWWWWWWWWWWeWaWWWWWWWWWeWWW00memmmWWmWWXWXWeWWWamXaYWWmW",
  "WWaXeWWeWWmmoYWWWaWaXYWWWWYWgWWYWWaaXaWYWYWmWWWWWWanWWeWomWmWWeWmeWWWfWamefaWWaWWmWemo",
  "YWWaWeaoeWWeWXWWnWoWYWaYYWWeWWWWWWaXWn00XaWWWWZWiWWaWWWWWWWWWWWWYWWWWWiWWWWWWWWWWkWWWW",
  "WWWmWWWWWeWWWWWWWWWWWWWWWbaXWWWWWamWWWZWiWWeWWWWWWWWYWWWWiWWWWWWWWWWWWWaWWWWaWWWWWWWba",
  "WWWWkWWWWWW00d////+/k++//+z//z/z/d///spztx/+////tzlv/l/+++xx///t/tzx////x/h+lx//ttzt/x",
  "/x+///////oyp/h+g/+z//l+/d///jds/ljt//tv+//k+xx//t/lsxl//lpz/+z+x/x/txup/l//////tz+zV0",
  "eWWWWWWWWWWWWWWmWWWWWWWWWWWWWWWWWeWWWWWWWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWXWWWWWW005B3894ABCDEF100"]
  { h with crossData := CrossOracleS70.cd_arm_kissat_probe }
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1040),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_congruence", [i64, i64], [i64]), 1056),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 960),
   (("kissat_substitute", [i64], [i64]), 1184),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1040),
   (("kissat_vivify", [i64], [i64]), 1088),
   (("kissat_sweep", [i64, i64, i64], [i64]), 944),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1024),
   (("kissat_factor", [i64, i64], [i64]), 720),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1040),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_congruence", [i64, i64], [i64]), 1056),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 960),
   (("kissat_substitute", [i64], [i64]), 1184),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1040),
   (("kissat_vivify", [i64], [i64]), 1088),
   (("kissat_sweep", [i64, i64, i64], [i64]), 944),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1024),
   (("kissat_factor", [i64, i64], [i64]), 720),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe
