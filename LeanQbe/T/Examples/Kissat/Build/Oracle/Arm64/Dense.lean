module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS31
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS32

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.ge),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X13)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : armIsa.Hints := _decH #[
  "Q40310101101202031002042516050105030741160105050804074001800100000000000000033N269M025",
  "8302008563676851052C5105216hWWsXXeT0aWWWWWmWW00YmWYmWeeW00YfWaoWWeO0X/we/wn/dl/V000000", "0"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : armIsa.Hints :=
  let h := _decH #[
  "YO450615061506161A1B1C0C45062D021E130F090505072G4808072G0507090100480808071H0H032H0H05",
  "070205050E050506050D0I0J08682H070K09050K0804110011010804160K07210618072106170K0K0K0K0K",
  "1K0504I0015001000000000000000034L5E6H03000424L5E02000244LJAOCLB1K401015JAOCLB4LVK05000",
  "28JA4LVKX4EX1DX22OCLB08X800074LVKX4EJAOCLBX1D0740009JA4LVKX4EX1DX22OCLBX89159X8112AJA4",
  "LVKX4EX1DX22OCX89LBXF50An80038JAOCLB4LVKX4EX1DX2208b0000BXR9JAXS1XT04LVKX4EX1DX22OCLB1",
  "5Bg0110CXR9JAXS1XT04LVKX4EX1DX22OCLBXU50CYg000494LVKX4EYPIYQJYODJAOCLB1H9S1134JAOCLB4L",
  "1K401135JAOCLB4LZ9518501006JAOCLB4LZ95Z89186010106001023045HXC6A6P666B6A67616562606H68",
  "63646H6B51XmWuXWoWWWdWWWWWWZWmdWWZWycWWgeZvgWWYa10eWWeaWYWWWWYXWXWXWWeWeaWWeWeWWmfWWWW",
  "WeWWW80aWWaYYXYeWmXWWWWWmWaWaYWWaaaWeeamWeWWWYem40aWmWeXYYWWWZWWWXWWXWmZWWWWiWWWeeWWWW",
  "WWW00d/t/ptvxzxWoly////+//p/tx//ptt/lls//l///xk/N0000A4206789ABC00"]
  { h with crossData := CrossOracleS31.cd_arm_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_flush_large_watches_dedup", [i64], []), 144),
   (("kissat_flush_binary_watches_impl", [i64], []), 192),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 448)]

@[expose] def hint_kissat_enter_dense_mode_extended : armIsa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1040)]

@[expose] def hint_kissat_enter_dense_mode_cong : armIsa.Hints := _decH #[
  "00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode_cong : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1040)]

@[expose] def hint_kissat_enter_dense_mode : armIsa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1040)]

@[expose] def hint_kissat_resume_sparse_nosort : armIsa.Hints := _decH #[
  "H3506150605062305061503150616050305400150010000000000000000000000202045X120350eeXWY50m",
  "WW00XXYeeeG000l/uzzxllkV00001400"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 128),
   (("kissat_watch_large_clauses", [i64], []), 272),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_flush_trail", [i64], [i64]), 944)]

@[expose] def hint_kissat_resume_sparse_mode : armIsa.Hints := _decH #[
  "H3506150605062305061503150616050305400150010000000000000000000000202045X220350mmYWY50X",
  "WWW00YYammeG000//nxxs+/kV00001400"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 128),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_watch_large_clauses", [i64], []), 272),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_flush_trail", [i64], [i64]), 944)]

@[expose] def hint_kissat_dense_propagate_literal : armIsa.Hints :=
  let h := _decH #[
  "YV2C1H0H0C0M1E2N181I1J250505181A0A0A57290816080M1O0D0O0508071P0Q1116040105070269090715",
  "0G03000F28071605060505060513020O4808080504100503200009070Q0505010723032503073D08080M2G",
  "0R010505090425130757G00150010000000000000002000000074LACDE9HMJX1AKI1D7010074LACDE9HMJX",
  "1AKI1D70107CDE4LXIDAC9HMJX1AKIXV1XOPXPQXR10CZW00009XJO4LXIDACDE9HMJX1AKI20990230EDE4LX",
  "OPXIDAC9HMJX1AKIXV1XPQXJOY22XR130S8EfW0370FDE4LXOPXIDAC9HMJX1AKIXV1XPQXJOY22XR1Y5820SF",
  "vW0235CDE4LXIDAC9HMJX1AKIXV1XOPXPQXR10CZW0003BXID4LACDE9HMJX1AKIXV1XOPXPQ0BXW0001EZ02D",
  "E4LZ1OXIDAC9HMJX1AKIXV1XOPXPQXR119EiW0110FZ02DE4LZ1OXIDAC9HMJX1AKIXV1XOPXPQXR1Z290FyW0",
  "0058XID4LACDE9HMJX1AKI0800068a6D4LACDE9HMJX1AKI080001040A3045LL63636A6464616469626G656",
  "B66676C6A67606X2606XgmWsWWuWXgWXmWWWWuaWyXWWWeWWXWyWYoWeam/Ynrfq20YWWYWWWWWWWWeWWYWYWY",
  "XWWaXWeXWXWeWWWWWWWWWWWWWW00XWWXXWebYWWWaaYnWXWXWmWYWmammeqaWeqWmYeXWWWWYX00oXWWWWWWWm",
  "WaWWeaWiXWWWeWWWWiaYYWXamWenmWW00/z//zz/lnu///ttwz/y/z+//x+/s+lcdt/ct+dvlz////xzV00008",
  "4206789A00"]
  { h with crossData := CrossOracleS32.cd_arm_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_dense_propagate : armIsa.Hints := _decH #[
  "J2E350804050308030338051508040503080303200150010024L6E1520101020451L6uWWT0XWmmWWW00meW",
  "Wea00eWW00uxl/yjtV000024200"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 144)]

@[expose] def hint_kissat_dense_flush_units : armIsa.Hints :=
  let h := _decH #[
  "ZC2E150F1H140503050303380515090405030903032I1C151H101T1S0A0J473O0E0O0F280U0U1D1P0P0P03",
  "07310916090M190V2X00X1131609060909060912130Q064806080807110103210109070X108080208070V2",
  "X2071607080F010F28790F0739070808080P08071715031503I001500100000000126E4L132010036E4LBH",
  "153010614L010000AX5CXHJX3I4LXGAX75X9HXB0XDTXFS1EA0100AX5CXHJX3I4LXGAX75X9HXB0XDTXFS1EA",
  "0103EXREX5CXHJX3I4LXGAY8PY4DY2UX75X9HXB0XDTXFS1X2E0100FY8PX754LX9HXREX5CXHJX3IXGAY4DY2",
  "UXB0XDTXFSXQO2VX2FmW0203HYMVYCX2Y8PX754LX9HXREX5CXHJX3IXGAY4DY2UXB0XDTXFSXQO0HYWW0001J",
  "XB0XDTXFSXQOYMVYCX2Y8PX754LX9HYPX0YQX1XREX5CXHJX3IXGAY4DY2U0JYW8003KYMVYCX2Y8PX754LX9H",
  "XREX5CXHJX3IXGAY4DY2UXB0XDTXFSXQOZ62YPX0YQX10KsWW0001LXB0XDTXFSXQOZ9QYMVYCX2Y8PX754LX9",
  "HZ62YPX0YQX1XREX5CXHJX3IXGAY4DY2U19LgW8111MXB0XDTXFSXQOZ9QYMVYCX2Y8PX754LX9HZ62YPX0YQX",
  "1XREX5CXHJX3IXGAY4DY2UZB90MYWgW8006BXREX5CXHJX3I4LXGAX75X9HXB0XDTXFS0B0001FXREX5CXHJX3",
  "I4LXGAX75X9HXB0XDTXFSY8Pa9X2Y4DY2U0F0000FXREX5CXHJX3I4LXGAY8Pa9X2Y4DY2UX75X9HXB0XDTXFS",
  "19F0102HXREX5CXHJX3I4LXGAY8Pa9X2Y4DY2UX75aE1X9HXB0XDTXFS2Y0l///////////VV19H010102045R",
  "N6XE656363676464626C66686H6A676167636A63656F6A646062606XYWWWWZWXgrfWWWWiWWWWiYWZmXeWWY",
  "avWoWYnmidngreWWWZWWg50eaWXWYmWWWWeoaWaWXWXWmmWaWeYWmWWWWWWeWWWWWYaYYWWWW00aYWWmXeWWWY",
  "afYWYWWmWmeeXYWaXaeWfWbWWaWeWWWWYXWWXWmG0aeXWWWWXWYWWaWaWWaYYXmXWWWYauaoWenmaWWWWWWWWX",
  "WWW00Xtltx/+lyd///xpjulx/+l+/llzx/tztl/b/q//t/l///zZj//ns+V000084206789A00"]
  { h with crossData := CrossOracleS32.cd_arm_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_mark_removed_clause : armIsa.Hints := _decH #[
  "L3O2O081610111P120O0645050507190903290908073000000015H1JPL2MOF0185G1116H1JPL2MOF0O806X",
  "G000446C6E6A6iYWyXgoD0XWXWmWWWW00mWmeWeWa00aYWiWWYC0+l+/l/l/tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_flush_units, hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 160),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_flush_large_watches_dedup", [i64], []), 144),
   (("kissat_flush_binary_watches_impl", [i64], []), 192),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 448),
   (("kissat_factor_flush_large", [i64], []), 128),
   (("kissat_watch_large_clauses", [i64], []), 272),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
