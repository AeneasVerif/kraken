module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS73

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
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X20))),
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
  "gF300110011012031620001720080000080839100A022A0B0C1D0E1A000142110F0G000203100100010010",
  "011A001600030000020400010000000100030200161A2A161616000100010010011A0H1F02160000020301",
  "02020I00010000000100030200161A2A1616160H000A0A04200F04031F040F0F010I0012021H0H0H021H0H",
  "1000000H0J10011A00010A00000A020A0302261A0K0H01060L0300110F0442110A0F0003160L031A1A1A1A",
  "1A1A0000010002010220011A19160E0300001204000001000202000000010200030A0002160310261A1A2A",
  "100200000202160000010002010220011A1E2812000A0A160L0000030102020I0000010002020000000102",
  "00030A0002160300261A1A2A261A120A0000042A0H040320040000010I1012021A0A0A021A0A1000000A0J",
  "20011A000001000A09090A000A0002020302261A1A1006100610011001161A0039292AXH00100010000000",
  "002455M0200002455M020004345O75M030001B45X49O7X08XGEXDCXBNXFDXCBX8O5M1LB0100C45O7X49XHL",
  "X8O5MX08XDCXCBXBNXGEXFD1GC0100D45X49XIAO7X08XGEXDCXBNXFDXCBXHLX8O5M2G0D0202D45O7X49XHL",
  "Y1GX8O5MX08XGEXDCXBNXFDXCB0D0000D45O7X49XHLY1GX8OX08XDCXCBXBNXGEXFD5M0D0000D45O7X49XHL",
  "Y1GX8O5MX08XDCXCBXBNXGEXFD0D0005D45O7X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0000D45O7X49XHL",
  "Y1GX8O5MX08XDCXCBXBNXGEXFD0D0002D45O7X49XHLY1GX8O5MX08XDCXCBXBNXGEXFD0D0001D45O7X49XHL",
  "Y1GX8O5MX08XDCXCBXBNXGEXFD0D0005D45O7X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0000D45O7X49XHL",
  "Y1GX8O5MX08XGEXDCXCBXBNXFD0D0000D45O7X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0005D45O7X49XHL",
  "Y1GX8O5MX08XGEXDCXBNXFDXCB0D0000D45O7X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0003D45O7X49XHL",
  "Y1GX8O5MX08XGEXDCXBNXFDXCB0D0001D45O7X49XHLY1GX8O5MX08XGEXDCXBNXFDXCB0D0005E45O7XHLY1G",
  "5MX49X08XGEXDCXBNXFDXCBX8OaRH10E0100F45X49O7aRHaUAXHLY1GX8O5MX08XGEXDCXBNXFDXCB20FF020",
  "3D45XHLY1GO75MX49X08XGEXDCXBNXFDXCBX8O0D0005D45O7XHLY1G5MX49X08XGEXDCXBNXFDXCBX8O0D000",
  "2D45O75MX49X08XGEXDCXBNXFDXCBX8OXHLY1G1FD0100F45XHLY1GcKHcJKO75MX49X08XGEXDCXBNXFDXCBX",
  "8O20FF0207445O7JG5M1940100445O7JG5M040000445O7JG5M040005645O7JG5Me79eAE060000645O7JG5M",
  "e79eAE060002645O7JG5Me79eAE060001645O7JG5Me79eAE060005445O7JG5M1940100545O7fG9JG5M0500",
  "005fG945O7JG5M050005745O7JG5MfG9gA8gIL070000745O7JG5MfG9gA8gIL070003745O7JG5MfG9gA8gIL",
  "070001745O7JG5MfG9gA8gIL070004445O7JG5M040002545O7JG5MhU21A50100645O7hU2i10JG5M2AH6020",
  "8445O75MJG040002345O75M030002345O75M030003245O702000B04023001N2041T4305313XC232132252Y",
  "L43263372226222273ZV23210221202211XSQ68616460656061606C5116F6L6O51X66U6N51X36A54XD6060",
  "606K6I511666X366646N6666636266625126X1616466646X46466636266625126XI6B54X866616060606XS",
  "6YYYWaWXYYYaaWWWWWeaWamomWeWWYaWYXXWeWWWWWWWWWWXgnWmWWWWXWmmbWWWWWWWWmWemeWWWaaaaaaWWW",
  "sWmWWaWWWWaWWamoWWWWWWWYXWWWWWWWWWXXWWWWWWaYWWWWWWWWWmWWWWWsWYchmiemWXeH0mWWmmWWWWWWWW",
  "WeWWWamXaWWWnWWWWWWWWWWWWWWWWWWaWaXWWWWWWWWWWWWWWWWWWYWYWmWWWWWWaXWWWWmWWWWWWWWWWWWWWa",
  "mWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWaWYWWWWWWWWWWWWW00eaeeeWWeWWWmWmaWWWYeWoXWWeWWWYWq",
  "WWaWWeefXWWWYWYWnWWWWXWbWWXWWYYWoWXWXWeWWWWWWYemWaWfeWeWWaWeaWWWamYeaaoWWYWWeWaefXWWYW",
  "aYfaWWaWWmWemfWXWYXXWWaWWWWWWWmaY40oWWWWXmcWWYWWWWWWWWWWWWXWWWWWcWWWWWWWWWWdWWWWWWWeWW",
  "WWWaWWWWWWWWWWWWWWWYoWmWWWWYeWWWXmcWWaWWWWWWWWXWWWWcWWWWWWWWWWWWWYWWWWYWWWWWWWYoWWWWdW",
  "WWWWW00Z/////ltlll//k//+/+/p///xf+xz//l///x+ty/t//lljz///x/x+z////z/r/dz//xx+x/z/z/l//",
  "////vkf/r/bl/k//t/lp///spxltsx//xy/l/tljz//x/txjt//tv+//k/j/z/xzyf/t//////+/txN0aWWWWW",
  "WWWWWWWWWeWWWWWWWWWWWWWWWWWaWWWWWWWWmWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "XWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWmWWWWW005B0894ABCDEF200"]
  { h with crossData := CrossOracleS73.cd_arm_kissat_probe }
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
