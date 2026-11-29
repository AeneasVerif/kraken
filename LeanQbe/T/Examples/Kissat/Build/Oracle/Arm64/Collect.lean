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
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X13)),
  (XRegOrSp.reg (XReg.X12))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.slot 0 .w64), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.slot 5 .w64)]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_full_lit_rank_m6 : armIsa.Hints := _decH #[
  "B500102033000033000000010010001000kXu3000X80YdWy10///yFZG0000"]
@[expose] def ext_full_lit_rank_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_sweep_bins_range_m6 : armIsa.Hints := _decH #[
  "ZD34041516171819131A0B0C0D0C1303730A0D0E330E2C1303030F0F3G0G02032302210H1G0I0E4J1C0K0E",
  "030E2L0C0L0E5A130E0K0K0E0M3M02210H1K0E2M020N0J0C0J0K0E4A0K0N0J0C0J130E1E030D0E1303730J",
  "0D0E330E0303030G030O0E0O0E160D0613030D060613030DJ094084A5NBC6E7G85PI9090000984I940A5NB",
  "C6E7G85P1390100984I940A5NBC6E7G85P1A9010614001000094084A5NBC6E7G85PI91O90102CXMF40XHOI",
  "984A5NBC6G85PE7XRG1QCYW1104C4084A5NBC6E7XHOY7GXMFG85PI91AC0100E40XHOY8II984Y6QA5NBC6G8",
  "5PY7GE7XMF23AE4202F40XHOY8II984Y6QA5NBC6G85PY7GE7XMFYA31AF4105IYBA40XHOY8II984Y6QA5NBC",
  "6G85PY7GE7XMFYA3Z4KYEJ1MIcWW8105F40XHOY8II984Y6QA5NBC6G85PY7GE7XMFYA31AF4100HYBA40XHOY",
  "8II984Y6QA5NBC6G85PY7GE7XMFYA3Z4K0HYWW8002I40XHOY8II984Y6QA5NBC6G85PY7GE7XMFYA3YBAYEJZ",
  "4K0IcWW4004H40XHOY8II984Y6QA5NBC6G85PY7GE7XMFYA3YBAYEJ0HYWW4004D4084A5NBC6E7G85PI9XHOY",
  "7GaBAXMF0D0000D4084A5NBC6E7XHOY7GaBAXMFG85PI913D0100D4084A5NBC6E7XHOY7GaBAXMFG85PI91KD",
  "01080000000140010001020010YWYYWWWWcWXgreWWWWWWciWWWiWWZXuWWkuWuWbmWWicXuWiXmWgrgWWXgr9",
  "0XWWWWeeWYWaWWWWWXYWnWWXWeoXWWmeXWmWYaXWWWWYXWWWWWmXWWWWWWmWW00mWmeaaWXWYmWWWXenWemWWm",
  "afWmYaaWmeWXYWoeXWemmeWWmeWqWWWWgeWW00emYWeWWXWaWWWeYaWWWaWWWWyWWcemeWWmWWWZWumWWmYWWW",
  "eWWWW00+/+/lpp/y/ul///ycy/k//+/tj+/vdt+/d/yh+Xlz/a+/l/+/d+Z////Xl//VXWXWmiiWZWdmWWWZvZ",
  "WnWWXWeoXWcueXWuWZqX+mYWxXWmWXWuXyWWWW+mWW000042340"]
@[expose] def ext_full_sweep_bins_range_m6 : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 48)]

@[expose] def hint_full_rewatch_range_m6 : armIsa.Hints := _decH #[
  "bK4R1L1P100S6E470D30260102003J0J003000000J1909096824010208380808360606081N000J0G0E1C06",
  "3330260102003J0J003000000J7824010208380808360606081N000J0G0E1C06333T2U3V030X00U00000D0",
  "00J0C1N060A0N06060A0N140G0A040406063808060C0J0D5600040D2402340208000D00020J0D58062U0V0",
  "0000D000J0C1N06030N0606030N140G0A040406063808060C0J0D5600070A0E030D2302330208000D00020",
  "J0D5806070A0E270A0EO00100010064BCPAL8RFS6X11A6010184BCPAL8RFS6X1R7NA08Y00028CPAL8RNAR7",
  "4BFS6X11J8G1029CPALXN94BNA8RR7FS6X1109Y01109CPALXN98RNAR74BFS6X130JG9X0300CCPALXN98RNA",
  "R74BFS6X1XQGXPJXO018CX01039CPALXN94BNA8RR7FS6X109Y00019CPALXN94BNA8RR7FS6X11J9Y010294B",
  "CPAL8RFS6X1R7NAXN9109Y01109CPALXN94BNA8RR7FS6X13G0J9Y0300CCPALXN94BNA8RR7FS6X1ZNGZPJZO",
  "018CY0104B4BCPAL8RFS6X1b1TR7bAX0b8Vb4U0BXy000014B010001C4BCPAL8RFS6X1b1TR7bAX0b8Vb4Ub9",
  "30CZy0002F4BCPAL8RFS6X1b1TR7bAX0b8Vb4UbBUb93bGJbF00Fdy0000F4BCPAL8RFS6X1b1TR7bAX0b8Vb4",
  "UbBUb93bGJbF00Fdy0006J4BCPAL8RFS6X1b1TR7bAX0b8Vb4Uc86bTGbBUc68bUAb93bGJbF00JYvy000784B",
  "8RCPALFS6X1b1TR708a000014B010001BCPAL8RFS6X1b1TR74Bb8VdEUbAX00BXw0002ECPAL8RFS6X1b1TR7",
  "4BdFVbAX0dEUdJ0b8VdKJ0Ebw0000ECPAL8RFS6X1b1TR74BdFVbAX0dEUdJ0b8VdKJ0Ebw0007ICPAL8RFS6X",
  "1b1TR74BeC6e1GdFVeA8bAX0e2AdEUb8VdKJdJ00IXtY0001060560710380fWYWWXxWWWWdXmWWdiWdWWWWWW",
  "WWaWZsWWWWkZWWkuWkWWWWWWWWkvudWWWdWyXtWkXuZkZmWWZmkWxmWyZmcyZm/oL0aWemWWemeXWeaaWWXWWW",
  "WmWXYmWWmWWnWmYWmeWWYWWWXWWYaWWWWWWaeWWWWWWWWWWWWWYaWWWWWWWWWWWWXWWWW00YWWeWWaeaWmaYYW",
  "WWoWWWYWmmemWWWWemeXWeaWWXaWWWaXXWnWWWWWYaWWWWqWWWWXeWWXYWWWWgWWWWWYmWmXWW00mWYWvYWWWZ",
  "WnWmZaepYWWWWWWeWWXoaWWWcXYWcencaWWWWWWmceuZWWXZmkWpYdWyXcXmWWnudWfpakXuYiXmWW00Z/v//d",
  "//plt+/tvv//+f///x++/k/////c/lz/lp//yp///tzz+z/////xol//+d////yl//zvd///Z/////u/+/z//V",
  "cWWuWWimeXWeccWWXsWWWaXXWnWWWWWvWmYWmiWWZiWWWeYYXYWWWWWajmWWXuWWWWZmWWYcuWWWyWWWWWdWXW",
  "YWW0000B23409ABCD5E"]
@[expose] def ext_full_rewatch_range_m6 : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_full_rewatch_arena_m6 : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_rewatch_arena_m6 : List (SigEntry × Nat) :=
  [(("full_rewatch_range_m6", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_full_sweep_bins_m6cf : armIsa.Hints := _decH #[
  "ZD28081I1M1L1J1416130B0C0D0C160676030D0E360E2C1707070Q0Q3A0A02062602211626022H150P0A0E",
  "4G1C060E03030E0O3O0221130E0O3O022H12030E2O02030N030C03160E030E49060E1E060D0E1606760G0D",
  "0E360E020606060A060K0E0K0E160D0613030D060613030DL0840789IBMDLMBFJH4080000878H4409IBMDL",
  "MBFJ1680100878H4409IBMDLMBFJ1380106140010000840789IBMDLMBFJH41K80102CXLQH4789IBMMBFJDL",
  "XGKXJ740XQA16CYW1102CXLQH4789IBMMBFJDLXGKXJ740XQA1FCYW1104CDLXGKXJ7XLQYGAFJ40789IBMMBH",
  "419C0100FYE5H478YFPYDF9IBMMBYGAFJDLXGKXJ7XLQ40269F9203JYJ99IBM78MBYGAFJDLXGKXJ7XLQYI64",
  "0YR3YMGYE5H4YFPYDF1OJbuW0103JYJ99IBM78MBYGAFJDLXGKXJ7XLQYI640YR3YMGYE5H4YFPYDF1OJbuW01",
  "05IYJ9YE5H478YFPYDF9IBMMBYGAFJDLXGKXJ7XLQ40YI6YR30IaWWI000JYE5H478YFPYDF9IBMMBYGAFJDLX",
  "GKXJ7XLQ40YI6YJ9YMGYR30JiWW9005GYE5H478YFPYDF9IBMMBYGAFJDLXGKXJ7XLQ40YI619G9103IYE5H47",
  "8YFPYDF9IBMMBYGAFJDLXGKXJ7XLQ40YI6YJ9YMG0IaWW9002D40789IBMDLMBFJH4XGKYGAaC9XJ7XLQ0D000",
  "0DDLXGKXJ7aC9XLQYGAFJ40789IBMMBH416D0100DDLXGKXJ7aC9XLQYGAFJ40789IBMMBH413D0106B40789I",
  "BMDLMBFJH4XGKYGAaC90B000300000001400100000mWmmWWWWWiWYrgmWWWciWWWWWiWWidWWcZmWXiWWuiWi",
  "cXuWiXmWgrgWWXgr90eWWWYXWWWaWeWWWWWYaWXXWemWXWWXWaeWmYXWWWWYWmXWWWWWmXWWWWWWmWW00aWaYX",
  "WmWXYWbWWWWYnYWWmmaeXWoWmmYWeeXWoWeXXWWmmeWWmeWqWWWWgeWW00XWaWaWmWWYWeWYaWWWaWaWWWZmWW",
  "XuWWaWWWcWWZWumWWmYWWWeWWWW00dt/txy+l/zv/m////ujv/++ltlz+Z++/x/llz+h/lzz/++/l/+/d+Z///",
  "/Xl//VeWeaZXmWYcWlWWWWdocWXXmemYXyXXWaWmmYXqWmYYWXXWmWXWuXyWWWW+mWW000042340"]
@[expose] def ext_full_sweep_bins_m6cf : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 48)]

@[expose] def hint_full_sweep_bins : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_sweep_bins : List (SigEntry × Nat) :=
  [(("full_sweep_bins_m6cf", [i64], []), 96)]

@[expose] def hint_full_sweep_copy : armIsa.Hints := _decH #[
  "d76F1I1Q1M140303030606060C0A0D5G0G4J0G4J0G4J000G0D1E0A5G000E0A060K06150K1O0O0O0C5G0808",
  "0E2912080E2802280C01361J0E1202020A263403030J0J080A0A0D1A1O0C1N0G090N1G0G090N15191K0505",
  "0G0G3M0M0G0C0O0C230A050D25020M130C03020O0C2M0G2603030D1A190C1N030G0N13030G0N1O13180O0O",
  "0G0G3K0K0G0C090C2G0A16060O0D2O020K160C0602090C2K0G160626060406060D191306060608083J0J02",
  "061A0E0608080E030D0E1303730G0D0E330E06160673260H0206060A0D1A1G0D0A1G0C1J0814191K0G0O4A",
  "1C1A0C0A1A022C0A0A4A0A1A0A2A062606R001A0010137AL3O6103110037AL3O6103110037AL3O61031105",
  "440CIAF631640100BEQY75I4Y8K40CIAF637AYCOGM26JBe0201FYE6EQY75I4Y8K40CIAF637AYFJYJGYCOGM",
  "YK80Fom0003CEQY75I4Y8K40CIAF637AYCOGMYFJ16Ce0100ECIGMI4EQY75Y8K40AF637AYFJYE6YJGYCO0Ea",
  "m0008640ZLX2ZTJZTX3ZP4ZPX406XU00014X5010001740ZP4ZPX4ZTJZTX3ZLX2ZR307ZU002A40ZP4ZPX4ZT",
  "JZTX3ZU8ZR3a3AZLX2a5O0AhU000B40ZP4ZPX4ZTJZTX3ZU8ZR3a3AZL6ZLX2a5O0BxU006E40ZP4ZPX4ZTJZT",
  "X3b0GaK9ZU8aUMZR3aMKZLX2a5Oa3A0EYyU006140010000240ZLX2022001640ZLX2ZP4ZPX4ZTJZTX306XU0",
  "02940bS6ZTJZTX3c1AZLX2ZP4ZPX4c3909dE000940bS6ZTJZTX3c1AZLX2ZP4ZPX4c3909dE006D40cUGcI3b",
  "S6cSKZTJZTX3cK8ZLX2ZP4ZPX4c39c1A0DXxO009440e79e24eP6040000640e79e24eP6eJJeR81360100640",
  "e79e24eP6eJJeR81A601080000003940fU3gN9gPKg56gQGgL4gJ8gIJ09I002840fU3gN9gPKg56gQGgL4gJ8",
  "08I00QaQ233F3232G323116230802068162802G22F3F230802068162802G22F3Y3230802068162802G22F3",
  "E2308020680228002280F2308020680228002280YB230802068022800228062211YS22800iiermiaWnjmra",
  "egWWxaofYWcWXgreWWWaZmbWXWXWuWWeXmXWiWdWqWXWWWgWeWcWWYWiWXmWyYmWaWWXeWdiWWXuWuiWhWZmYe",
  "WZuWW+dnylWWWgL0YWaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWYWWaYX",
  "WWgWWWWYWWnWWWWWWWWWW00mYYWWWXXWmgWWWWWXWYmWWWXemmmWWeWWWWXYXWaYWWWoWWWWmYYXWmWWWemeXW",
  "mWYeWWWYWeeaYWWWgnWWoXWmmXWXWWXWWemWWWWWYaWW00aWWWWWWWWamWWWWYWXWWWWWYWeWWXWaaWXnWaWWW",
  "WemWWWnWWaepYWWWWWWWeWWYaWWWaeWnYieWWWWWWXWZaWWWuWeaWXWXmiXWWeWeZWucXWXsW00X//////++/x",
  "x///zz+/Z/////y/ul///yc+c///l////yxz/tv//+f///+/xxz+////c/lz+l/vd///x/lltx///Wy/+hz++/",
  "z/z//y//kl/////vt//VXXWaaWWWYYXWyWWWWWZWdmWWWZvXvWWWmWWWWZaYWecWWXsWWWXWaaYXWWWWvWmYXm",
  "WcuWWWaWmmeaWWW/ZWXqYXXWYWYWWZWWnmWWWWWceWW00040"]
@[expose] def ext_full_sweep_copy : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_full_rewatch_arena : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_rewatch_arena : List (SigEntry × Nat) :=
  [(("full_rewatch_range_m6", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_full_move_red_pass2_m6 : armIsa.Hints := _decH #[
  "XB601B170A0A0C1I0O0Q3909090F0M0M0C0D0C1804080K2K2K280J080D0E480J0E1C3J0J0E2F0I0Q150E0N",
  "066034L567X50300009CBE78GA0564L7X563GA1590101EA0568G4L7X563I5R9LQGAJICBSFE70Ee0000GCBS",
  "FE78GI5LQR9UMKOA0564L7X563GAJI1JGX0100GCBSFE78GI5LQR9UMKOA0564L7X563GAJI1JGX0106DCBE78",
  "GA0564L7X563I5R9LQGAJI0DXW00030204852307YQ22700mXWiZnWdWWivmWWWdWWL0mWXWaaWYWWWWWXWWWW",
  "00eWWmYYWXeWWWWqmWWe00aXmWWWaWWWWWapWY00Ztd/+/xv/yd///+Y///lVeuWXWacWZuWWWXzWWWm000132",
  "34"]
@[expose] def ext_full_move_red_pass2_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_move_red_end_buf_m6 : armIsa.Hints := _decH #[
  "ZV571F151Q0E3909033M0M081C0C0O0O0C0D0C1J040J0K2K2K2J0G0J0D0E4J0G0E1C0C540G0G0E31240402",
  "0J0J0E230I0O0O0C0D0C1J040J0K2K2K2J0G0J0D0E4J0G0E1C000C035J04040E312J0J023G0E0300260E23",
  "0L070F0F0C150K0I3404040Q0O0O0C0D0C1J080J0929292J0G0J0D0E4J0G0E1C3G0G0E2Q050I1M0E0E06L0",
  "37A4P6B2603020077A974P6BD5BFFQ36I07030197A974P6BD5BFFQH6S82I090201CJ07A974P6BD5BFFQH6S",
  "8IIM30CYW0001EJ07A974P6BH6S8IIM3D5BFFQX1OQM0Eee0000FJ07A974P6BH6S8IIM3QMX1OL9D5BFFQ1GF",
  "u0100FJ07A974P6BH6S8IIM3QMX1OL9D5BFFQ1GFu0107EJ07A974P6BH6S8IIM3D5BFFQX1OQM1JEee0101FJ",
  "07A974P6BH6S8IIM3D5BFFQX1OQMY1J0Fee0004FII7A974P6BH6S8J0D5BFFQL9YROM3QM0FuW0000FYROM3Q",
  "MII7A974P6BH6S8J0L9D5BFFQ1GF6100FYROM3QMII7A974P6BH6S8J0L9D5BFFQ1GF6106BII7A974P6BD5BF",
  "FQH6S8J00B0001FII7A974P6BH6S8J0D5BFFQL9YROM3QM1GFuW0101GII7A974P6BH6S8J0D5BFFQL9YROM3Q",
  "MZTG0GuW000534PaQ66B0300009aTLaU77AaS3aQ64P6BaR0b0F1M90101EaS3aQ67A4P6BaR0b2MbB4b5Ib0F",
  "b35aTLbCQaU70Ee0000GaTLbCQaU77Ab2Mb5IbB4bEOb4KaS3aQ64P6BaR0b0Fb351GGX0100GaTLbCQaU77Ab",
  "2Mb5IbB4bEOb4KaS3aQ64P6BaR0b0Fb351GGX0106DaTLaU77AaS3aQ64P6BaR0b2MbB4b5Ib0Fb350DXW0001",
  "040360080aWeZWyeXuWZciWWWXuWWWWWyZZmdmWeXuWZciWWWXmWXnuZuXWdWWivmWWWYdWYL0aWWeXXWWmWWW",
  "WWeWWWWeWmXWeaWWWXWWmWWWWWeWYWmaYWWaaWYWWWWWXXWWWW00YWWaWmmWgWWWWbaWWYWaWeWmaYWWemmWgW",
  "WWWbaWXWeYXWWoYWXeWWWWqmqWWe00XWiWWWXWWWWWXauWmWWWifWmZmWWWWXWWWWWXWmWameXuWWWWaWWWWWa",
  "WpaW00zv//t++l/X////mt//x/p/d+/tx//k+l/X////mt/y/lxz/+xv/yd///+Y+t//lVYcWWeXXmW+WWWWle",
  "WWaWiWuXWeaWWnXmW+WWWWleWZWmaYWXacWZuWWWXzXeWWm000042340"]
@[expose] def ext_full_move_red_end_buf_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_move_red_end_m6 : armIsa.Hints := _decH #[
  "S4A0E583J0J0J1C080G060E12160X60G160X60E5G2J0J060G060E160A1A40000000044054638A1G4010044",
  "054638A26G4020545440638A1640101020F10nWaWjumeeWakuH0YWWWWWWeWWW00XWWWbXYaWWW40YWeauWWW",
  "Wnce00d//y///qihol//NZWWWhpqjmWW80000"]
@[expose] def ext_full_move_red_end_m6 : List (SigEntry × Nat) :=
  [(("full_move_red_end_buf_m6", [i64, i64, i64, i64], []), 48)]

@[expose] def hint_full_arena_sweep_m6 : armIsa.Hints := _decH #[
  "a82X01T1P1U1V100X110021B0C0E0C260N23301C0N00000N0A0E2206101C0600000E36331C060003000E2E",
  "740N2R3A0J0G080J000N293J0J0J0N1C081E200C0J0E0808080808151C0N0A040N12020202000G09097C04",
  "0C480A0A0E312808020J0C1C0G0G0J0E1C0C0M0K020L0O4B000B0E7E80020E1E4023030L000L0E4G1A0A7A",
  "000D0N3A0N100C1000O00100010074S6X0HX1EVAP8TCU2BR7020486X0MBEV4SHX1AP8TCU20R8020074S6X0",
  "HX1EVAP8TCU07000084S6X0HX1EVAP8TCUMB20A8020796X0MBXEREV4SHX1AP8TCU1090100A6X0MBXEREV4S",
  "HX1AP8TCUXI00Am0002B6X0MBXEREV4SHX1AP8TCUY03XP00Bm000244SY8X76X0HX17BLRUMPV4070084SY8X",
  "76X0HX1EVAP8TCU77BLKOMI8070084SY8X76X0HX1EVAP8TCU77BLKOMI80702IYCBYDLYEKYFOYGMYHI4SHX1",
  "6X0EVY8X7YMRAPYB78TCUYQAYI418IYYW0113KYSGYT8YCBYDLYEKYFOYGMYHI4SYMR6X0YB7YQAHX1EVYI4AP",
  "8TCUY8X71JKam0100KYCBYDLYEKYFOYGMYHI4SHX16X0EVY8X7YMRAPYB78TCUYQAYI4ZEJYT80KYYW0009HYE",
  "KYGMZS5YHI4SY8X76X0HX1EVAP8TCUa80YCBYFOYDLYMR0HYaW0001LYEKYGMZS5YHI4SY8X76X0HX1EVAP8TC",
  "Ua80YCBYFOYDLYMRaB9a9GYB7aK41JLgaW0101MYEKYGMZS5YHI4SY8X76X0HX1EVAP8TCUa80YCBYFOYDLYMR",
  "aB9a9GYB7aK4aMJ0MgaW0007CZS5YHI4SY8X76X0HX1EVAP8TCUa80YCB4LKOMCXW04037cDV4SY8X7c7BcCPc",
  "AUc9R070000AcDV4SY8X7c7BcCPcAUc9Rc8L6X0HX10A000684ScAUc9Rc7B6X0cDVY8X7cCP1L801015cDV4S",
  "Y8X7c7BcCP0500006cDV4SY8X7c7BcCPd5G1A601006cDV4SY8X7c7BcCPd5G106010B020E8Z42353Y4A30H3",
  "1I32J34K33LOA2H02J22L32K42I13A2H02J22L32K42I10A2H02J22L32K42I1XTA2L32H02I12J22K4082L32",
  "H02I12J2082H02I12J22K4082H02I12J22K4Z020180aWuWbgrWreWXtWeWXWWWWWWmWWeWcdWkWbxmWWWYWWW",
  "uWmkuWzmWWWXkuWXeWWWYzmWWmngL0eWmWWWWWWeWWaWfeYWWmWWYWXWYWmeWWmWWWWWWWWaYWWWWWWWWYWaWX",
  "WaXWaWWWWXaaWW00maWgWWWWWWaWWYWaaXWWeWXXWWoXWeaWaeWWbgeqWWYXXaWYWWaaXWYWWmYWmYeqWaaoYW",
  "W00eXWWWaWWXWpWWWWWWWYWWWWWWWoXWcWWvoWWcWWaWeWXceWimWWeWceaWWWWYWimWWWWW00d+/p/X//////",
  "p//x/ttz//lxry/+xz/lt/tl//mZct/pxzzmkv//pty/x/+lx+/uct/pshx//VXWiW+WWWWWWiWWaWeeYWWmag",
  "ZWXaYWmeWemWWlyveWiaYYlncWWieZWaWXmaXWdveWifqaWW0006B23409ABCD5E"]
@[expose] def ext_full_arena_sweep_m6 : List (SigEntry × Nat) :=
  [(("full_sweep_bins_range_m6", [i64, i64], []), 96),
   (("full_sweep_copy", [i64, i64, i64, i32, .bool], [i64]), 192),
   (("full_move_red_end_m6", [i64, i64, i64], []), 64),
   (("full_rewatch_range_m6", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_full_mark_reasons_m6 : armIsa.Hints := _decH #[
  "V3302141K1O1J13191M1A0A130N3303030E2G0C130N030G0D2G080G0G0A030N3000000018GJ56MMEOCKK9A",
  "4401A801019GJ56MMEOCKK9A440TA0900000cWYZWiYgrgH0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW",
  "00Zu//dllt/l///NdWWummeWmWWW80000"]
@[expose] def ext_full_mark_reasons_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_arena_sweep : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_arena_sweep : List (SigEntry × Nat) :=
  [(("full_arena_sweep_m6", [i64], [i64]), 384)]

@[expose] def hint_full_mark_reasons : armIsa.Hints := _decH #[
  "V3302141K1O1J13191M1A0A130N3303030E2G0C130N030G0D2G080G0G0A030N3000000018GJ56MMEOCKK9A",
  "4401A801019GJ56MMEOCKK9A440TA0900000cWYZWiYgrgH0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW",
  "00Zu//dllt/l///NdWWummeWmWWW80000"]
@[expose] def ext_full_mark_reasons : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_full_lit_rank_m6,
    hint_full_sweep_bins_range_m6, hint_full_rewatch_range_m6, hint_full_rewatch_arena_m6,
    hint_full_sweep_bins_m6cf, hint_full_sweep_bins, hint_full_sweep_copy,
    hint_full_rewatch_arena, hint_full_move_red_pass2_m6, hint_full_move_red_end_buf_m6,
    hint_full_move_red_end_m6, hint_full_arena_sweep_m6, hint_full_mark_reasons_m6,
    hint_full_arena_sweep, hint_full_mark_reasons]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 48),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect
