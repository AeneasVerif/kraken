module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS33
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS34

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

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
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.ge),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : armIsa.Hints := _decH #[
  "Q40310101101202031002042516050105030741160105050804074001800100000000000000033N269M025",
  "8302008563676851052C5105216hWWsXXeT0aWWWWWmWW00YmWYmWeeW00YfWaoWWuO0X/we/wn/dl/V000000", "0"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_opts : armIsa.Hints :=
  let h := _decH #[
  "YU450615061506161A1B1C0C450621021D130E0F0505072G48080705072G0507000F0H4808080705071909",
  "030507290905070205050D050506050H0I0J08682F070K09050K0804110011010804160K07210618072106",
  "170K0K0K0K0K1K0504G0015001000000000000000034L5D6F03000424L5D02000244LJAOCLB1K401015JAO",
  "CLB4LVK05000284LVKX4DX11X22JAOCLB08K00074LVKX4DJAOCLBX1107400094LVKX4DX11X22JAOCLBX8F1",
  "59K1168JAOCLB4LVKX4DX11X2208b0000B4LVKX4DX11X22XT0JAXUFXVHOCLB15BK11694LVKX4DYVIZ0JYUH",
  "JAOCLB1F9S1134JAOCLB4L1K401135JAOCLB4LZF518501006JAOCLB4LZF5ZE9186010106001023045KXC6A",
  "6I68676965636967616562606H6863646H6B51XmWuXWoWWWdWWWWWWcWYWXuWXmWycWWgeZvgWWYa10eWWeaW",
  "YWWWWYXWXWXWWeWeWeWWXWYWWWmfWWWWWeWWW80aWWaYYXYeWmXWWWWWmWaWamamWWoXaWeeamWeWWWYem40aW",
  "mWeXYYWWWZWWWXWWYWYWauWWWWiWWWeeWWWWWWW00d/t/ptvxzxWoly////+//p/o/o//+hyt/lls//l///xk/",
  "N0000A4206789ABC00"]
  { h with crossData := CrossOracleS33.cd_arm_kissat_enter_dense_mode_opts }
@[expose] def ext_kissat_enter_dense_mode_opts : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_flush_large_watches_dedup", [i64], []), 128),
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
  "F3506150605062305061503150613064001500100000000000000050000001020450eeXWY50mWW00YnXYee",
  "eG000X//uzzxllkV00001400"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 128),
   (("kissat_watch_large_clauses", [i64], []), 272),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_flush_trail", [i64], [i64]), 944)]

@[expose] def hint_kissat_resume_sparse_mode : armIsa.Hints := _decH #[
  "F3506150605062305061503150613064001500100000000000000050000001020450mmYWY50XWWW00bYYam",
  "meG000Z//nxxs+/kV00001400"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_factor_flush_large", [i64], []), 128),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_watch_large_clauses", [i64], []), 272),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_flush_trail", [i64], [i64]), 944)]

@[expose] def hint_kissat_dense_propagate_literal : armIsa.Hints :=
  let h := _decH #[
  "ZB2A1F0F0A0M1D2N181J1C250505181H0H0H57290816080M1O0I0O0508071P0Q1116040105070068080709",
  "07150G030907020E090716050605050605130O00480808050409071205030907250509070Q050501072303",
  "07250307073I08080M2G0R0105050904072513070757C00150010000000000000002000000074LAAX1HDD9",
  "FMCKJ1I7010074LAAX1HDD9FMCKJ1I70107CXII4LAAX1HDD9FMCKJXV1XOPXPQXR10CZW00009XJO4LXIIAAX",
  "1HDD9FMCKJ22S90230EXII4LAAX1HDD9FMCKJXV1XOPXPQXR1XJOY2032S9EZW0377CXII4LAAX1HDD9FMCKJX",
  "V1XOPXPQXR10CZW0003BXII4LAAX1HDD9FMCKJXV1XOPXPQ0BXW0001EXII4LAAX1HDD9FMCKJXV1XOPXPQXR1",
  "Z2OZ3019EZW0111040A3045PL63636A646461646962686A64626D66676A65636967606X7606reWYuWWiWWr",
  "WWcWWWWWuWeWZmaWWXWWWWmWyWYoWeam/Ynrfq20XWWWXWXWWWWWWWaWeXWXWXWXWWWmaXWXWaWYWWWWWWWWWW",
  "WWWWW00mWWmqWqYnWWWYYmbemWmWoWoWWeYWoWoYgXaWeqWmYeXWWWWYX00YeWmWWWWWWYWWYWWeWeWfmaWWXW",
  "WWWWWiaYYWXamWfnmWW00l+//++t+tuyl//xw/qk/+l+h+h//lx+x+fvZyt/ct+dvlz////xzV000084206789",
  "A00"]
  { h with crossData := CrossOracleS34.cd_arm_kissat_dense_propagate_literal }
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

@[expose] def hint_kissat_dense_propagate : armIsa.Hints := _decH #[
  "J2D350804050308030338051508040503080303200150010024L6D1520101020451L6uWWT0XWmmWWW00meW",
  "Wea00eWW00uxl/yjtV000024200"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 144)]

@[expose] def hint_kissat_dense_flush_units : armIsa.Hints :=
  let h := _decH #[
  "ZK2I150E1D140503050303380515090405030903032J1A151F1T1D1U0H0C47320V020E280X00X01I100000",
  "0307310916090M190X12S0O13071608060808060811130P064906080709090708071X20X20308072X20X20",
  "8070O08080108070X12Q07160707080E010E28790E0739070808080008071715031503F001500100000000",
  "126I4L132010036I4LBD153010614L010000AX5AXHCX3J4LXGHX75X9FXBTXDDXFU1VA0100AX5AXHCX3J4LX",
  "GHX75X9FXBTXDDXFU1VA0103EXRVX5AXHCX3J4LXGHY80Y4IY2X0X75X9FXBTXDDXFU1QE0100FY80XRVX5AXH",
  "CX3J4LXGHX75X9FY4IY2X0XBTXDDXFUXQ22X1QFmW0205JYMX1YCQY80XRVX5AXHCX3J4LXGHX75X9FYPSYQOX",
  "BTXDDXFUXQ2Y4IY2X00JYaW0003KYMX1YCQY80XRVX5AXHCX3J4LXGHX75X9FY4IY2X0XBTXDDXFUXQ2Z71YPS",
  "YQO0KsWW0001LYMX1YCQY80XRVX5AXHCX3J4LXGHX75X9FZ71YPSYQOXBTXDDXFUXQ2ZAPY4IY2X018LagW011",
  "CFXRVX5AXHCX3J4LXGHX75X9FXBTXDDXFUY80aGQY4IY2X00F0000FXRVX5AXHCX3J4LXGHY80aGQY4IY2X0X7",
  "5X9FXBTXDDXFU19F0102HXRVX5AXHCX3J4LXGHY80aGQY4IY2X0X75aM1X9FXBTXDDXFU2Y0l///////////VX",
  "219H010102045UN6XE656363676464626F66686A68656369676166636D63656F6A646062606XYWWWWcWYrg",
  "oWWWWZWWWWiWaWWWyWgWWWmavWoWYnmidngreWWWZWWg50eaWYWbWWWWWnYXWXWWmWmWmXWWXWYWmYWWWWWWWe",
  "WWWWWYaYYWWWW00aYWXWYmWWWaenemWmWeWfWfWoWemXWfXeWfWbWWaWeWWWWYXWWXWmG0emYWWWWYWaWWXWYW",
  "WaWaWeWiWeWWWmauaoWenmaWWWWWWWWXWWW00Xtltx/y/ul///tczkZ+//d/b/b+h/k/z/jzl/b/q//t/l///z",
  "Zj//ns+V000084206789A00"]
  { h with crossData := CrossOracleS34.cd_arm_kissat_dense_flush_units }
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_mark_removed_clause : armIsa.Hints := _decH #[
  "P30200816191P1Q1100064505050708071202030807220208072000000015F9HPJQL1M01851110646C6C65",
  "63696ZWXWWyXgoD0aWaWaWWWWW00YWYeYeWeWa00XWXWYiWWYC0Zv/vlvl/l/tV0000000"]
@[expose] def ext_kissat_forward_mark_removed_clause : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_opts, hint_kissat_enter_dense_mode_extended,
    hint_kissat_enter_dense_mode_cong, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_flush_units, hint_kissat_forward_mark_removed_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 192),
   (("kissat_flush_trail", [i64], [i64]), 944),
   (("kissat_flush_large_watches_dedup", [i64], []), 128),
   (("kissat_flush_binary_watches_impl", [i64], []), 192),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 448),
   (("kissat_factor_flush_large", [i64], []), 128),
   (("kissat_watch_large_clauses", [i64], []), 272),
   (("kissat_search_propagate", [i64], [i64]), 928),
   (("kissat_flush_elim_large_clauses", [i64], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
