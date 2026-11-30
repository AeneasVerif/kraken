module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X9))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.slot 0 .w64), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.slot 4 .w64), (.slot 5 .w64)]

@[expose] def _d64 (c : Char) : Nat :=
  let n := c.toNat
  if n >= 97 then n - 61
  else if n >= 65 then n - 55
  else if n >= 48 then n - 48
  else if n == 43 then 62 else 63

@[expose] def _rNatAux (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    let v := _d64 c; let acc' := acc * 32 + v % 32
    if v >= 32 then _rNatAux acc' cs else (acc', cs)

@[expose] def _rNat (cs : List Char) : Nat × List Char := _rNatAux 0 cs

@[expose] def _rList {α : Type} (f : List Char → α × List Char) :
    Nat → List Char → List α × List Char
  | 0, cs => ([], cs)
  | n + 1, cs =>
    let (x, cs1) := f cs; let (xs, cs2) := _rList f n cs1; (x :: xs, cs2)

@[expose] def _rDeltas {α : Type} (f : List Char → α × List Char) :
    Nat → Bool → Nat → List Char → List (Nat × α) × List Char
  | 0, _, _, cs => ([], cs)
  | n + 1, isF, prev, cs =>
    let (d, cs1) := _rNat cs
    let k := if isF then d else prev + 1 + d
    let (v, cs2) := f cs1
    let (rest, cs3) := _rDeltas f n false k cs2
    ((k, v) :: rest, cs3)

@[expose] def _rTrie {α : Type} (f : List Char → α × List Char)
    (cs : List Char) : Trie α × List Char :=
  let (n, cs1) := _rNat cs
  let (ps, cs2) := _rDeltas f n true 0 cs1
  (ps.foldl (fun t (k, v) => t.insert k v) .empty, cs2)

@[expose] def _rTrieOpt {α : Type} (f : List Char → Option α × List Char)
    (cs : List Char) : Trie α × List Char :=
  let (n, cs1) := _rNat cs
  let (ps, cs2) := _rDeltas f n true 0 cs1
  (ps.foldl (fun t (k, vo) => match vo with | some v => t.insert k v | none => t) .empty,
    cs2)

@[expose] def _mkBTGo (i t f : Nat) (acc : Trie Bool) : Trie Bool :=
  if h : t = 0 ∧ f = 0 then acc
  else
    let acc' := if t % 2 == 1 then acc.insert i true
      else if f % 2 == 1 then acc.insert i false else acc
    _mkBTGo (i + 1) (t / 2) (f / 2) acc'
termination_by t + f

@[expose] def _rBTrie (cs : List Char) : Trie Bool × List Char :=
  let (tm, cs1) := _rNat cs; let (fm, cs2) := _rNat cs1
  (_mkBTGo 0 tm fm .empty, cs2)

@[expose] def _rBoolsAux : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, m => (m % 2 == 1) :: _rBoolsAux n (m / 2)

@[expose] def _rBools (cs : List Char) : List Bool × List Char :=
  let (n, cs1) := _rNat cs; let (m, cs2) := _rNat cs1
  (_rBoolsAux n m, cs2)

@[expose] def _sw : Nat → SlotWidth
  | 0 => .w64 | 1 => .w128 | 2 => .w256 | _ => .w512

@[expose] def _rSymArg (cs : List Char) : SymArg × List Char :=
  let (t, cs1) := _rNat cs
  match t with
  | 0 => (.immBool false, cs1)
  | 1 => (.immBool true, cs1)
  | 2 => let (w, c2) := _rNat cs1; let (c, c3) := _rNat c2
    (.immBits w (BitVec.ofNat 64 c), c3)
  | 3 => let (w, c2) := _rNat cs1; let (c, c3) := _rNat c2
    (.immVec (_sw w) (BitVec.ofNat 512 c), c3)
  | k + 4 => (.var k, cs1)

@[expose] def _rLoc (cs : List Char) : Option (Loc armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
  let (t, cs1) := _rNat cs
  match t with
  | 0 => let (d, c2) := _rNat cs1; let (s, c3) := _rNat c2
    ((_regs[d]?.bind fun dr => _regs[s]?.map (.mov dr ·)), c3)
  | 1 => let (d, c2) := _rNat cs1; let (c, c3) := _rNat c2
    (_regs[d]?.map (.movi · (BitVec.ofNat 64 c)), c3)
  | 2 => let (d, c2) := _rNat cs1; let (i, c3) := _rNat c2
    (_regs[d]?.map (.ld · i), c3)
  | 3 => let (i, c2) := _rNat cs1; let (s, c3) := _rNat c2
    (_regs[s]?.map (.st i ·), c3)
  | 4 => let (d, c2) := _rNat cs1; let (c, c3) := _rNat c2
    ((_regs[d]?.bind fun dr => _conds[c]?.map (.setcc dr ·)), c3)
  | 5 => let (w, c2) := _rNat cs1; let (d, c3) := _rNat c2; let (s, c4) := _rNat c3
    ((_vregs[d]?.bind fun dv => _vregs[s]?.map (.vmov (_sw w) dv ·)), c4)
  | 6 => let (w, c2) := _rNat cs1; let (d, c3) := _rNat c2; let (c, c4) := _rNat c3
    (_vregs[d]?.map (.vmovi (_sw w) · (BitVec.ofNat 512 c)), c4)
  | 7 => let (w, c2) := _rNat cs1; let (d, c3) := _rNat c2; let (i, c4) := _rNat c3
    (_vregs[d]?.map (.vld (_sw w) · i), c4)
  | _ => let (w, c2) := _rNat cs1; let (i, c3) := _rNat c2; let (s, c4) := _rNat c3
    (_vregs[s]?.map (.vst (_sw w) i ·), c4)

@[expose] def _rEntry (cs : List Char) : Entry armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  let cs := (chunks.foldl (· ++ ·) "").toList
  let (dt, c1) := _rTrieOpt _rLoc cs
  let (et, c2) := _rTrie _rEntry c1
  let (pt, c3) := _rTrie _rPre c2
  let (vt, c4) := _rTrie _rVar c3
  let (el, c5) := _rBTrie c4; let (ij, c6) := _rBTrie c5
  let (dj, c7) := _rBTrie c6; let (dl, c8) := _rBTrie c7
  let (df, c9) := _rBTrie c8; let (mh, c10) := _rBTrie c9
  let (ns, c11) := _rNat c10; let (sn, c12) := _rNat c11
  let (sv, _) := _rList (fun s => let (i, s1) := _rNat s; (_regs[i]?, s1)) sn c12
  { dest := dt, entry := et, pre := pt, variant := vt, elide := el, invertJnz := ij
    deferJnz := dj, deferLea := dl, deadFlags := df, mulHiIps := mh
    nslots := ns, saved := sv.filterMap id }

@[expose] def hint_kissat_collect_lit_rank : armIsa.Hints := _decH #[
  "B500102033000033000000010010001000dXu3000X80XZmy10///yF00000"]
@[expose] def ext_kissat_collect_lit_rank : List (SigEntry × Nat) := []

@[expose] def hint_kissat_flush_binary_watches_range : armIsa.Hints := _decH #[
  "ZS34041516171819131A0B0C0D0C1303730A0D0E330E2C1303030F0F3G0G01032301220H1G0I0E4A1C0J0E",
  "030E2K0C030E0K0E030E5L030E0J0J0E0M3M01220H1J0E2M010N030E0A0C030E0A030E0J0E4L030E0J0N03",
  "0E0A0C030E0A030E130A0D1303730J0D0E330E0303030G030O0E0O0E160D0613030D060613030DH094084A",
  "5NBC6E7G85PI9090000984I940A5NBC6E7G85P1390100984I940A5NBC6E7G85P1A9010614001000094084A",
  "5NBC6E7G85PI91O90102CXMFA5NBC684G85P40XHOI9E7XRG1QC0104C4084A5NBC6E7XHOY7GXMFG85PI91LC",
  "0100EA5NBC684Y7GG85P40XHOY8II9Y6QE7XMF23LEm0209IYBLA5NBC684Y7GG85P40XHOY8II9Y6QE7XMFYA",
  "3Z7JYEA1MIcXW0105HYBLA5NBC684Y7GG85P40XHOY8II9Y6QE7XMFYA3Z7J0HYXW0002IA5NBC684Y7GG85P4",
  "0XHOY8II9Y6QE7XMFYA3YBLYEAZ7J0IcWm0007HA5NBC684Y7GG85P40XHOY8II9Y6QE7XMFYA3YBLYEA0HYWm",
  "0007D4084A5NBC6E7G85PI9XHOY7GaPLXMF0D0000D4084A5NBC6E7XHOY7GaPLXMFG85PI913D0100D4084A5",
  "NBC6E7XHOY7GaPLXMFG85PI91AD01080000000140010001020010XWXXWWWWZWWrgqWWWWWWWWZcWWWWWXmWW",
  "idWWZsWWWuWbmWWicXuWiXmWgrgWWXgr90mWWWaaWXWYWWWWWXYWmYWYWWmmaWmeaWYXWaYWWeXWXWWWWYXWWW",
  "WWmXWWWWWWmWW00eWeaYYWWmXeWWWWeXWfXaXWWeeYefaYWemmYXWWamoWoeXWemmeWWmeWqWWWWgeWW00aeXW",
  "aWWWmaWWWWYWXYWWWWWWmWWWZmWXoWeWeWWmWWWZWumWWmYWWWeWWWW00ll/ltvv/+lyd////dy/byty//ldvl",
  "btx/a+/xy//och+Xlz/a+/l/+/d+Z////Xl//V000042340"]
@[expose] def ext_kissat_flush_binary_watches_range : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_rewatch_clauses_range : armIsa.Hints := _decH #[
  "bI4R1B1P100S6E470D3O200102003J0J003000000J1909096824010208380808360606081N000J0G0E1C36",
  "3O200102003J0J003000000J7824010208380808360606081N000J0G0E1C363T2U3V030X00U00000D000J0",
  "C1N060A0N06060A0N140G0A040406063808060C0J0D5600040D2401340108000D00010J0D58062U0V00000",
  "D000J0C1N06030N0606030N140G0A040406063808060C0J0D5600070A0E030D2301330108000D00010J0D5",
  "806070A0E270A0EO00100010064KCPAB8RFS6X11A6010184KCPAB8RFS6X1R7NA08Y00029CPABX0O8RNAR74",
  "KFS6X11J9X4102ACPABXN94KNA8RR7FS6X1X0O10Ao0110ACPABXN9X0O8RNAR74KFS6X130JGAY8300DCPABX",
  "N9X0O8RNAR74KFS6X1XQGXPJXO018DY81039CPABXN94KNA8RR7FS6X109Y0001ACPABXN94KNA8RZ1OR7FS6X",
  "11JAc0102A4KCPAB8RFS6X1R7NAZ1OXN910Ag0110ACPABXN94KNA8RZ1OR7FS6X13G0JAc0300DCPABXN94KN",
  "A8RZ1OR7FS6X1ZMGZOJZN018Dc0104B4KCPAB8RFS6X1aVTR7b8X0b6Vb2U0BXy000014K010001C4KCPAB8RF",
  "S6X1aVTR7b8X0b6Vb2Ub730CZy0002F4KCPAB8RFS6X1aVTR7b8X0b6Vb2Ub9Ub73bEJbD00Fby0000F4KCPAB",
  "8RFS6X1aVTR7b8X0b6Vb2Ub9Ub73bEJbD00Fby0006J4KCPAB8RFS6X1aVTR7b8X0b6Vb2Uc66bRGb9Uc48bSA",
  "b73bEJbD00JYny000784K8RCPABFS6X1aVTR708a000014K010001BCPAB8RFS6X1aVTR74Kb6VdCUb8X00BXw",
  "0002ECPAB8RFS6X1aVTR74KdDVb8X0dCUdH0b6VdIJ0Ebo0000ECPAB8RFS6X1aVTR74KdDVb8X0dCUdH0b6Vd",
  "IJ0Ebo0007ICPAB8RFS6X1aVTR74KeA6dVGdDVe88b8X0e0AdCUb6VdIJdH00IXsY0001060560710380YeWmW",
  "WkuWWWXuiWWXxWXuWWWWWWWXWWzmWWWZmuWZsWZmWWWWWWWZskXuWWXukWxmZmyXtXuWWXukWxmWkZmcyZm/oL",
  "0XWYaWWYaYWeYXXWWWeWWWaWWeqWWaWWaeaWmaYWWWmWWWeWWnWWWWWWYaWWWWWWWWWWWWWYaWWWWWWWWWWWWX",
  "WWWW00mWYWWXYXWaXWmmWWamWWWmaaYaWWWWYaYWeYXWWWfWWWXWeeaeWWWWXYWWWWgWWWWWqWWXYWWWWgWWWW",
  "WYmWmXWW00aWWmcemWWWuaeaWvYaumWWWWWYWWWinWWWXmemXoafnWWWWWWaXocWuWWeydWfmnukWpWuWWeydW",
  "fpYdXuYiXmWW00/+l/v//yxz/tz+kl//ol//+/ttxt////vtx/lxy///a///z/lltl////zvd///Z////+d//z",
  "vd///Z/////u/+/z//V0000B23409ABCD5E"]
@[expose] def ext_kissat_rewatch_clauses_range : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_rewatch_arena_impl : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_rewatch_arena_impl : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_kissat_flush_binary_watches_impl : armIsa.Hints := _decH #[
  "ZG28081I1M1B1J1416130K0C0D0C160676030D0E360E2C1707070Q0Q3A0A01062601221626012H150P0A0E",
  "4G1C060E03030E0L3L0122130E0L3L012H11030E2L01030N060E030C060E03060E030E4O060E16030D1606",
  "760G0D0E360E010606060A06090E090E160D0613030D060613030DK0840789IBMDBMKFJH4080000878H440",
  "9IBMDBMKFJ1680100878H4409IBMDBMKFJ1380106140010000840789IBMDBMKFJH41980102CXLQH4789IBM",
  "MKFJDBXG9XJ740XQA16C0102CXLQH4789IBMMKFJDBXG9XJ740XQA1FC0104CDBXG9XJ7XLQYGAFJ40789IBMM",
  "KH41OC0100FYE5H478YFPYDF9IBMMKYGAFJDBXG9XJ7XLQ4026OF9203JYJO9IBM78MKYGAFJDBXG9XJ7XLQYI",
  "640YR3YMGYE5H4YFPYDF1LJbuW0103JYJO9IBM78MKYGAFJDBXG9XJ7XLQYI640YR3YMGYE5H4YFPYDF1LJbuW",
  "0105IYJOYE5H478YFPYDF9IBMMKYGAFJDBXG9XJ7XLQ40YI6YR30IaWWI000JYE5H478YFPYDF9IBMMKYGAFJD",
  "BXG9XJ7XLQ40YI6YJOYMGYR30JiWW900AIYE5H478YFPYDF9IBMMKYGAFJDBXG9XJ7XLQ40YI6YJOYMG0IaWW9",
  "002D40789IBMDBMKFJH4XG9YGAaFOXJ7XLQ0D0000DDBXG9XJ7aFOXLQYGAFJ40789IBMMKH416D0100DDBXG9",
  "XJ7aFOXLQYGAFJ40789IBMMKH413D0106B40789IBMDBMKFJH4XG9YGAaFO0B000300000001400100000XWXX",
  "WWWWWWuWbgrWWWWvmWWWWWWiWWidWWcZmWXiWWuiWicXuWiXmWgrgWWXgr90mWWWaYWWWeWmWWWWWemWaaXWaW",
  "WXWWXWaeWmYXWWWWYWmXWWWWWmXWWWWWWmWW00eWeaYXWWYaWgWWWWYWeWYYWoYeXWoWmmYWeeXWoWeXXWWmme",
  "WWmeWqWWWWgeWW00YWeWeXWWWaXWWemWWWWaWaWWWZmWWXuWWaWWWcWWZWumWWmYWWWeWWWW00ll/ltvy//xp/",
  "X////v/d/xv+hvlz+Z++/x/llz+h/lzz/++/l/+/d+Z////Xl//V000042340"]
@[expose] def ext_kissat_flush_binary_watches_impl : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_flush_binary_watches : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_flush_binary_watches : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_impl", [i64], []), 96)]

@[expose] def hint_kissat_sparse_sweep_clause : armIsa.Hints := _decH #[
  "d86F151Q1M140303030606060C0A0D5G0G4J0G4J0G4J000G0D1E0A5G000E0A060O061I0O1L0L0L0C5G0808",
  "0E2911080E2801280C02060E3J060E1101010A263403030J0J080A0A0D1A1L0C1N0G090N1G0G090N15191O",
  "05050G0G3M0M0G0C0L0C230A050D25010M130C03010L0C2M0G2603030D1A190C1N030G0N13030G0N1L1318",
  "0L0L0G0G3O0O0G0C090C2G0A16060L0D2L010O160C0601090C2O0G160626060406060D191306060608083J",
  "0J01061A0E0608080E030D1303730G0D0E330E06160673260H0106060A0D1A1G0D0A1G0C1J0814191O0G0L",
  "4A1C1A0C0A1A012C0A0A4A0A1A0A2A062606Q001A0010137AL3O6103110037AL3O6103110037AL3O610311",
  "05440C5AF631J40100BEQY7II4Y8O40C5AF637AGMYCL2J6Be0201FYEJEQY7II4Y8O40C5AF637AGMYF6YJGY",
  "CLYK80Fqm0003EEQY7II4Y8O40C5AF637AGMYF6YEJYJGYCL0Eae0009640ZMX2ZUJZUX3ZQ4ZQX406XU00014",
  "X5010001740ZQ4ZQX4ZUJZUX3ZMX2ZS307ZU002A40ZQ4ZQX4ZUJZUX3ZV8ZS3a4AZMX2a6L0AgU000B40ZQ4Z",
  "QX4ZUJZUX3ZV8ZS3a4AZM6ZMX2a6L0BwU006E40ZQ4ZQX4ZUJZUX3b1GaL9ZV8aVMZS3aNOZMX2a6La4A0EYuU",
  "006140010000240ZMX2022001640ZMX2ZQ4ZQX4ZUJZUX306XU002940bT6ZUJZUX3c2AZMX2ZQ4ZQX4c4909d",
  "C000940bT6ZUJZUX3c2AZMX2ZQ4ZQX4c4909dC006D40cVGcJ3bT6cTOZUJZUX3cL8ZMX2ZQ4ZQX4c49c2A0DX",
  "xG009440e89e34eQ6040000640e89e34eQ6eKJeS81360100640e89e34eQ6eKJeS81A601070000003940fU3",
  "gN9gPOg56gQGgL4gJ8gIJ092002840fU3gN9gPOg56gQGgL4gJ808200QaT233F3232G323116230802068162",
  "802G22F3F230802068162802G22F3Y3230802068162802G22F3E2308020680228002280F23080206802280",
  "02280YB230802068022800228062211YP22800iiermiaWnjmraegWWxaofYWcWXgreWWXWyXeWeWecWWYWiWe",
  "ZWXubWWeWWYmYWXmWWmZWWiWdWqWXWWWgWXxWWWyWWuiWhWZmYeWZuWW+dnylWWWgL0YWaWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWeaYXWWgWWWWYWWnWWWWWWWWWW00mYYWWWXXWmgW",
  "WWWWXWYmWWWYaaaWWYWWWWWemeXWmWWamWWWaWmmeaWWWYaYWeaWWoWWWWmYYXWmWWYqeWaoXWmmXWXWWXWWem",
  "WWWWWYaWW00aWWWWWWWWamWWWWYWXWWWWWYWeWWXXXWWieXWWWWYaWWWaeWXYaumWWWWWWYWWWnWWWXYWaepYW",
  "WWWWWWeWvWWWiWWeaWXWXmiXWWeWeZWucXWXsW00X//////++/xx///zz+/Z/////y/ul///vtnt//x/////c/",
  "lz+l//ol///t++/lt///vtx/lp/+f///+/xxz+///udd/ohz++/z/z//y//kl/////vt//V00040"]
@[expose] def ext_kissat_sparse_sweep_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_rewatch_arena : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_rewatch_arena : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_kissat_move_redundant_pass2 : armIsa.Hints := _decH #[
  "XB601K170A0A0C1I0L0Q3909090F0M0M0C0D0C1804080O2O2O280J080D0E480J0E1C3J0J0E2F0I0Q150E0N",
  "066034B567X50300009CKE78GA0564B7X563GA1590101EA0568G4B7X563I5R9LQGAJICKSFE70Ee0000GCKS",
  "FE78GI5LQR9UMKLA0564B7X563GAJI1JGX0100GCKSFE78GI5LQR9UMKLA0564B7X563GAJI1JGX0106DCKE78",
  "GA0564B7X563I5R9LQGAJI0DXW00030204852307YQ22700mXWiZnWdWWivmWWWdWWL0mWXWaaWYWWWWWXWWWW",
  "00eWWmYYWXeWWWWqmWWe00aXmWWWaWWWWWapWY00Ztd/+/xv/yd///+Y///lV00013234"]
@[expose] def ext_kissat_move_redundant_pass2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_buffered : armIsa.Hints := _decH #[
  "aD5F1Q17150E39090I3M0M081C0C0L0L0C0D0C1J040J0O2O2O2J0G0J0D0E4J0G0E1C0C5J04040E0G0E320G",
  "0E2J0J010G0E0G2I00060E0L0L0C0D0C1J040J0O2O2O2J0G0J0D0E4J0G0E1C03060E0C5J04040E0G0E320G",
  "0E2J0J010G0E33060E0I03060E260B070F0F0C150O0I3404040Q0L0L0C0D0C1J080J0929292J0G0J0D0E4J",
  "0G0E1C3G0G0E2Q050I1M0E0E00I037A4P6K2033020077A9F4P6KD7BQF5360370302CJ37A9F4P6KD7BQF5H6",
  "S8I0MI0CYW0001EJ37A9F4P6KH6S8I0MID7QMBQF5X1L0EXe0000FJ37A9F4P6KH6S8I0MIQMX1LL9D7BQF51G",
  "Fu0100FJ37A9F4P6KH6S8I0MIQMX1LL9D7BQF51GFu0107EJ37A9F4P6KH6S8I0MID7QMBQF5X1L1GEXe0108F",
  "I07A9F4P6KH6S8J3Z1LMIQMD7BQF5L90FXm0000FQMI07A9F4P6KH6S8J3MIZ1LL9D7BQF51GFm1100FQMI07A",
  "9F4P6KH6S8J3MIZ1LL9D7BQF51GFm1108DI07A9F4P6KD7BQF5H6S8J3Z1LMI0DaW0000FI07A9F4P6KH6S8J3",
  "Z1LMIQMD7BQF5L91GFXm010934Pb606K0300009b9BbA77Ab86b604P6Kb73bCF1M90101Eb86b607A4P6Kb73",
  "bEMbN4bHIbCFbF5b9BbOQbA70Ee0000Gb9BbOQbA77AbEMbHIbN4bQLbGOb86b604P6Kb73bCFbF51GGX0100G",
  "b9BbOQbA77AbEMbHIbN4bQLbGOb86b604P6Kb73bCFbF51GGX0106Db9BbA77Ab86b604P6Kb73bEMbN4bHIbC",
  "FbF50DXW0001060360080810YWaXmkaWyWXpcWWWWyWWWWWyWcWkWXyWWmZmWciuWWWWcWWiWyWZuXWdWWivmW",
  "WWYdWYL0YWWaWmmWeWWWWWaWWWWaWmWmWeWeWWXWYWXWWWWWWmeWXWWmWmWWaaWYWWWWWXXWWWW00XWWYWeeWb",
  "WWWWYoWWXWYWeWfWamamWenXWWqWWWWgeaWWoWfWfWWoYWXeWWWWqmqWWe00mcWWWWmWWWWWoiWeWWWiWoWYWW",
  "yWWWWWYWWWWWYWYWXaWaWfuWWWWaWWWWWaWpaW00ky//x/ld/m////uh//z/v/d/b/o/o//kjy/+Z////Xlp/+",
  "h/b/b/+xv/yd///+Y+t//lV000042340"]
@[expose] def ext_kissat_move_redundant_buffered : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_clauses_to_end : armIsa.Hints := _decH #[
  "S4A0E583J0J0J1C080G060E11160X60G160X60E5G2J0J060G060E160A1A40000000044054638A1G4010044",
  "054638A26G4020545440638A1640101020F11J6nWaWjumeeWakuH0YWWWWWWeWWW00XWWWbXYaWWW40YWeauW",
  "WWWnce00d//y///qihol//N00000"]
@[expose] def ext_kissat_move_redundant_clauses_to_end : List (SigEntry × Nat) :=
  [(("kissat_move_redundant_buffered", [i64, i64, i64, i64], []), 48)]

@[expose] def hint_kissat_sparse_collect_impl : armIsa.Hints := _decH #[
  "aS2B1M151P1R100G1001160C0E230N2A301C0N00000N0J0E2103101C0300000E333A1C03000A000E2E790N",
  "2X03A0J04080J000N2O3J0J0J0N1C081E200C0J0E08080808081O1C0N0A090N11010101000I09097C040C4",
  "J08080E0A0E320A0E2J0J010A0E030C1C0I0I1C0C0S0T010U0X14K000K0E7E5E4026060U000U0E43100070",
  "060D0N300N70010E1E4023030U000U0E4G1A0A7A000D0N3A0N100C1000T001000100A4V6BHGHX7ERA5AX48",
  "M8X3CP26TA0204B6BM6ER4VHGHX7A5AX48M8X3CP20TB0200A4V6BHGHX7ERA5AX48M8X3CP0A0000B4V6BHGH",
  "X7ERA5AX48M8X3CPM620JB0206C6BM6XDTER4VHGHX7A5AX48M8X3CP10C0100D6BM6XDTER4VHGHX7A5AX48M",
  "8X3CPXH00DaW0002E6BM6XDTER4VHGHX7A5AX48M8X3CPXVAXO00EaW000244V6BHGHX74KUTX14040044VY7X",
  "86BHX76KUTX1SP40600B4VY7X86BHGHX7ERA5AX48M8X3CP77KUTX1SLB0700B4VY7X86BHGHX7ERA5AX48M8X",
  "3CP77KUTX1SLB0702LYBKYCUYDTYEX1YFSYGL4VHGHX76BERY7X8YLX0A5AX4YA78M8X3CPYPAYH918LmaW011",
  "3NYR4YS8YBKYCUYDTYEX1YFSYGL4VYLX06BYA7YPAHGHX7ERYH9A5AX48M8X3CPY7X81JNam0100NYBKYCUYDT",
  "YEX1YFSYGL4VHGHX76BERY7X8YLX0A5AX4YA78M8X3CPYPAYH9ZDJYS80NmaW0009KYDTYFSZROYGL4VY7X86B",
  "HGHX7ERA5AX48M8X3CPa70YBKYEX1YCUYLX00KnWW0001OYDTYFSZROYGL4VY7X86BHGHX7ERA5AX48M8X3CPa",
  "70YBKYEX1YCUYLX0aA9a8IYA7aJ41AOYnWW010AFZROYGL4VY7X86BHGHX7ERA5AX48M8X3CPa70YBK4UTX1SF",
  "eW040344VcDX1cCTcAK04000084VcDX1cCTcAKcBU6BHGHX708000254VcDX1cCTcAK6B1U501011d13101010",
  "01d1316101036dQP4VY7X8dLKdOX1dNT0600009dQP4VY7X8dLKdOX1dNTdMU6BHX709000574VdOX1dNTdLK6",
  "BdQPY7X81U701014dQP4VY7X8dLK0400005dQP4VY7X8dLKeIG1A501005dQP4VY7X8dLKeIG105010H020C83",
  "232H1233I6234JYK235102215262J42I32H2Y0431K30LOA2L02K12J42I32H23A2L02K12J42I32H20A2L02K",
  "12J42I32H2Y4A2L02K12J42I32H2082L02J42I32H2022K1022J4YR22J4Y620181aL51aXmWgrgXgmWZkWmWa",
  "XmWgrgXgmWZkWmWWWWWeWaWWcWkWXuWtkWWWWeWWZWYXxWZsWWWWbxWWbWWWWhsWWmngL0mXWWWWWWWmWWeXbW",
  "mXWWWWWWWmWWeXWWeWWWWmWmWeWeWWYWWWWWWWWWmeWWWWWWWWeWmWaWmaWmWWWXaaWW00meWqWWWWWWeWWaWm",
  "meWqWWWWWWeWWaWmWaWWmWfWfWamamWnWWWrfYmWWeaamWeWWmmaWeWYWeYWfYmWmoYWW00mYWWWeWWYXcWWWW",
  "WmYWWWeWWYXcWWWWXWWWWWWWoWYWauWZceWWuWWmXWWavWXoWWXWWvWmWWWWeXoWWWWW00Z+/d+Z//////d//t",
  "++/d+Z//////d//t+//tzw//j/b/o/o/+z//+Wiw/+lltsXxd/+k/p/l/v/lx/Ww/+khx//V0006B23409ABCD",
  "5E"]
@[expose] def ext_kissat_sparse_collect_impl : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_range", [i64, i64], []), 96),
   (("kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64]), 192),
   (("kissat_move_redundant_clauses_to_end", [i64, i64, i64], []), 64),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_kissat_mark_reason_clauses_impl : armIsa.Hints := _decH #[
  "V3301141O1L1J13191M1A0A130N3303030E2G0C130N030G0D2G080G0G0A030N3000000018GJ56MMELCOK9A",
  "4401A801019GJ56MMELCOK9A440TA0900000cWYZWiYgrgH0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW",
  "00Zu//dllt/l///N00000"]
@[expose] def ext_kissat_mark_reason_clauses_impl : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sparse_collect : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_sparse_collect : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 384)]

@[expose] def hint_kissat_mark_reason_clauses : armIsa.Hints := _decH #[
  "V3301141O1L1J13191M1A0A130N3303030E2G0C130N030G0D2G080G0G0A030N3000000018GJ56MMELCOK9A",
  "4401A801019GJ56MMELCOK9A440TA0900000cWYZWiYgrgH0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW",
  "00Zu//dllt/l///N00000"]
@[expose] def ext_kissat_mark_reason_clauses : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_collect_lit_rank,
    hint_kissat_flush_binary_watches_range, hint_kissat_rewatch_clauses_range,
    hint_kissat_rewatch_arena_impl, hint_kissat_flush_binary_watches_impl,
    hint_kissat_flush_binary_watches, hint_kissat_sparse_sweep_clause,
    hint_kissat_rewatch_arena, hint_kissat_move_redundant_pass2,
    hint_kissat_move_redundant_buffered, hint_kissat_move_redundant_clauses_to_end,
    hint_kissat_sparse_collect_impl, hint_kissat_mark_reason_clauses_impl,
    hint_kissat_sparse_collect, hint_kissat_mark_reason_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect
