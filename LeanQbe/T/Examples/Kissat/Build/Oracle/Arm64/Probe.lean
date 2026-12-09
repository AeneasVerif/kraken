module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS74

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 0 .w64), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_probe_delta_ticks : armIsa.Hints := _decH #[
  "B20000100001203020204022001200101145010001020013166646XW00G080eW00zd/F00001000"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : armIsa.Hints :=
  let h := _decH #[
  "gF361001100110120317200020080000080839100A022A0B0C1D0E1A000142110F0G000203100100010010",
  "011A001700030000020400010000000100030200171A2A171717000100010010011A0H1F02170000020301",
  "02020I00010000000100030200171A2A1717170H000A0A04200F04031F040F0F010I0012021H0H0H021H0H",
  "1000000H0J10011A00010A00000A020A0302271A0K0H01070L0300110F0442110A0F0003170L031A1A1A1A",
  "1A1A0000010002010220011A19170E0300001204000001000202000000010200030A0002170310271A1A2A",
  "100200000202170000010002010220011A1E2812000A0A170L0000030102020I0000010002020000000102",
  "00030A0002170300271A1A2A271A120A0000042A0H040320040000010I1012021A0A0A021A0A1000000A0J",
  "20011A000001000A09090A000A0002020302271A1A1007100710011001171A0039292AXH00100010000000",
  "00345765M030000376455M030004345765M030001B45X4976X08XGEXDCXBNXFDXCBX8O5M1LB0100C4576X4",
  "9XHLX8O5MX08XDCXCBXBNXGEXFD1GC0100D45X49XIA76X08XGEXDCXBNXFDXCBXHLX8O5M2G0D0202D4576X4",
  "9XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0000D4576X49XHLY1GX8OX08XDCXCBXBNXGEXFD5M0D0000D4576X4",
  "9XHLY1GX8O5MX08XDCXCBXBNXGEXFD0D0005D4576X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0000D4576X4",
  "9XHLY1GX8O5MX08XDCXCBXBNXGEXFD0D0002D4576X49XHLY1GX8O5MX08XDCXCBXBNXGEXFD0D0001D4576X4",
  "9XHLY1GX8O5MX08XDCXCBXBNXGEXFD0D0005D4576X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0000D4576X4",
  "9XHLY1GX8O5MX08XGEXDCXCBXBNXFD0D0000D4576X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0005D4576X4",
  "9XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0000D4576X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0003D4576X4",
  "9XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0001D4576X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0005E4576XH",
  "LY1G5MX49X08XGEXDCXBNXFDXCBX8OaRH10E0100F45X4976aRHaUAXHLY1GX8O5MX08XGEXDCXBNXFDXCB20F",
  "F0203D45XHLY1G765MX49X08XGEXDCXBNXFDXCBX8O0D0005D4576XHLY1G5MX49X08XGEXDCXBNXFDXCBX8O0",
  "D0002D45765MX49X08XGEXDCXBNXFDXCBX8OXHLY1G1FD0100F45XHLY1GcKHcJK765MX49X08XGEXDCXBNXFD",
  "XCBX8O20FF020744576LG5M194010044576LG5M04000044576LG5M04000564576LG5Me79eAE06000064576",
  "LG5Me79eAE06000264576LG5Me79eAE06000164576LG5Me79eAE06000544576LG5M194010054576fG9LG5M",
  "0500005fG94576LG5M05000574576LG5MfG9gA8gIL07000074576LG5MfG9gA8gIL07000374576LG5MfG9gA",
  "8gIL07000174576LG5MfG9gA8gIL07000444576LG5M04000254576LG5MhU21A5010064576hU2i10LG5M2AH",
  "60208445765MLG040002345765M030002345765M0300032457602000B04023001R2041Q4305313XC232132",
  "252YL43263372226222273ZV23210221202211XSU65616460656061606C5116F6L6O51X66U6N51X36A54XD",
  "6060606K6I511666X366646N6666636266625126X1616466646X46466636266625126XI6B54X8666160606",
  "06XS6aaaWeWYaaaeeWWWWWmeWfXbWWmWWaeWaYYWmWWWWWWWWWWYrYXWWWWWYXXWgWWWWWWWXWWnWmWWWeeeee",
  "eWWXiXWWWeWWWWeWWfXaWWWWWWWaYWWWWWWWWWYYWWWWWWeaWWWWWWWWXWWWWWXiWaitWueWWga90XWWXXWWWW",
  "WWWWWWmWWWfWYeWWXYWWWWWWWWWWWWWWWWWWeWeYWWWWWWWWWWWWWWWWWWaWaXWWWWWWWeYWWWXWWWWWWWWWWW",
  "WWWWfWWWWWWWWWWWWWWWWWWWmWWWWWWWWWWWWWWWWeWaWWWWWWWWWeWWW00memmmWWmWWXWXWeWWWamXaYWWmW",
  "WWaXeWWeWWmmoYWWWaWaXYWWWWYWgWWYWWaaXaWYWYWmWWWWWWanWWeWomWmWWeWmeWWWfWamefaWWaWWmWemo",
  "YWWaWeaoeWWeWXWWnWoWYWaYYWWeWWWWWWaXWn00XaWWWWZWiWWaWWWWWWWWWWWWYWWWWWiWWWWWWWWWWkWWWW",
  "WWWmWWWWWeWWWWWWWWWWWWWWWbaXWWWWWamWWWZWiWWeWWWWWWWWYWWWWiWWWWWWWWWWWWWaWWWWaWWWWWWWba",
  "WWWWkWWWWWW00d////+/k++//+z//z/z/d///spztx/+////tzlv/l/+++xx///t/tzx////x/h+lx//ttzt/x",
  "/x+///////oyp/h+g/+z//l+/d///jds/ljt//tv+//k+xx//t/lsxl//lpz/+z+x/x/txup/l//////tz+zV0",
  "eWWWWWWWWWWWWWWmWWWWWWWWWWWWWWWWWeWWWWWWWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWXWWWWWW005B0894ABCDEF200"]
  { h with crossData := CrossOracleS74.cd_arm_kissat_probe }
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
