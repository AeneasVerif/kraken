module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 0 .w64), (.slot 1 .w64)]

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

@[expose] def hint_kissat_transitive_reduce_literal : armIsa.Hints := _decH #[
  "cB40011203141516170708080809093A0A0B020A5C5D2E032F1B0F0F0G0H1C030E0I2C0J036K0L0K0K0M0M",
  "0M0N0N3M0M0M0E0D4C0B1B0B0B020D020O130P0P0B0E0C0B0C0D0D1O0Q0B0D0O0P0J0D0O2O2C0C0D020C13",
  "0O0O0B0E0D020D5M0J033E0J1M2E2E2E0J02020H0O0E0P0P0P0N0N320R0B0M0D3K02130D0N0N0D0K0B0D1D",
  "0C0H4C0C0N3N3N3N020C0H0D6N020D3R0R0202021C0C0F3C0C0S02021T0D0T0D0T0D0T0D0T0D230D4U0B13",
  "0E0D7U020T0D220T0D0T0D1D0U0H1U0U7U020H0D3U0D0A0A0A1U0U1U0G0U1U0UO001V001027Q9X2AG54V51",
  "O8E42X0C7G200EQ9X2AG54V51O8E46UX1X1I68091L7X8X22STEeeG206JXPF4VXFSY0I80I6Q9X2A6UX1X191",
  "51L7G5XGTXOFX8X2E4O83X0ENJZYm0300JY0I4V6UXGT51G5XPFXFS80I6E4L7XOFQ9X2AX1X191X8X2O84X0E",
  "CRJbaWG402KXPF4VXFSY0I80I6Q9X2A6UX1X19151L7G5XGTXOFX8X2E4O8YDL3CEMKZYm0300KXPF4VXFSY0I",
  "80I6Q9X2A6UX1X19151L7G5XGTXOFX8X2E4O8YDL2CEKZYm0200PY6X0Y9RY0I4VYQMYKN6UXGT51YEKG5XPFX",
  "FS80I6YDLE4L7XOFQ9X2AX1X191X8X2O82E2PgeWu0203SY6X0XPF4VXFSY0I80I6Q9X2A6UX1X19151L7G5XG",
  "TXOFX8X2E4O8Y9RYDLYQMYKNYEKZ1CYTEYU20SXmcbW000JKQ9X2AG54V51O8E46UX1X1I68091L7aRX0XGTXF",
  "SXOFX8X2XPFaTN0KcWeG000LXPF4VXFSaTNY0I80I6Q9X2A6UX1X19151L7G5aRX0XGTXOFX8X2E4O81ELibW0",
  "102GQ9X2AG54V51O8E46UX1X1I68091L7X8X2aRX0XGT1SGeeG101IQ9X2AG54V51O8E46UX1X1I68091L7aRX",
  "0XGTXFSXOFX8X20IcWeG002OQ9X2A6U4VX1X1I6809151L7G5aRX0XGTXFSXOFX8X2bJPbFOXPFbQRbGEbSME4",
  "O812OXmeG100OQ9X2A6U4VX1X1I6809151L7G5aRX0XGTXFSXOFX8X2bJPbFOXPFbQRbGEbSME4O81NOXmeG10",
  "5OQ9X2AG54V51O8E46UX1X1I68091L7aRX0XGTXFSXOFX8X2bJPbFOXPFbQRbGEbSM0OcWeG000OQ9X2A6U4VX",
  "1X1I6809151L7G5aRX0XGTXFSXOFX8X2bJPbFOXPFbQRbGEbSME4O812OXmeG100OQ9X2A6U4VX1X1I6809151",
  "L7G5aRX0XGTXFSXOFX8X2bJPbFOXPFbQRbGEbSME4O812OXmeG10C34V51eFX003200194V51eFX0eGCO8E4X2",
  "AQ9G512921009X2AG54V51eFX0eGCO8E4Q92T29820784V51eFX0eGCO8E4X2AQ908200094V51eFX0eGCO8E4",
  "X2AQ9G51U9210094V51eFX0eGCO8E4X2AQ9G51292103XC4310301M2210eK22213ZU5l///////////VXM5l/",
  "//////////VYI52eWemWiWYrgmWWWXmX+uYcWWWWWWWWXueWZmZyWXvvukWWWWXcWZmWWWvsWWWWWWWmWXpWWW",
  "XWWWmWWeuWyWcWXmYWbmX+/WkWgq90YYWWaWeWWWWWnXWYWWYWWXXWmmmaWWWWWWYWWeWWWWWWmmaWWWWWWYeW",
  "WWWoWaYWWYWWXWaWaWWWnaWWWWWWXWWWWWaWWWWWWWW00XWWYWbWWWWaemmXWWXamammeeeYWWWWWWXWWbWWWW",
  "WaegYYWamWXWaWWXWfWYXWWXWWWqYqYoWWeooWmWWWamWeqeYYWWYWWWX00ZWaWmWWYYWWWmWseWYWWWWWWWWW",
  "yWWfmXiWmuuusYWWWmYWXnWmWeoWWWWWWYeWWnWWWWWWYeWWWeYigYWWmWWWmWYaWcaWW00Z//z//v/m////pk",
  "klyX+ys/s+ldddv//////y//m/////plfuh/s//z/t//z/j/vzf/z//+twdwXf/cwx+////s//kXlxx//x///z",
  "V0002A3456789ABC"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_transitive_sort_candidates : armIsa.Hints := _decH #[
  "X52J151K1O1V0M0U0V0V0H1E0E0D131V0T0D3N3A0A3A1G1C2U3202321J0B0H1G3P0D0V0E0E03B000000015",
  "AKCOFM85511E501006IV5185AKCOFM1E601025AKCOFM85511E501016AKCOFM8551QE0600007AKCOFMSTQE8",
  "5511P701019UPAKCOFMSTQE8551X1N1A9e01019AKCOFMSTQE8551UPX1N1V9e0100AAKCOFM8551QEUPX1NXB",
  "AST1VAa0101DXDVAKCOFM8551QEUPX1NXECSTXHUXBA12DYe0102DXECAKCOFM8551QEUPX1NXBASTXHUXDV0D",
  "Ye00000XmaWXuyuXuyuWWWWgK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuieaWWWW00+",
  "/d+/jl///l//+/kll/T0aWWWWWWWWWWWWWWWYW0000"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : armIsa.Hints := _decH #[
  "YF3V031R1V1V0B0B0B2X01I1S034C0C0B020D0V0V0V0B020D2V06020D1H331203020B0203210L221302020",
  "20B042B0B0V0B0V030V0B042B0B0V030R0D0V0B0R0D0V030R0D0V0V0R0D32020R0D2V0V110D8001X000100",
  "2475L0200047CX147KX0I9MIOS5L1670100847AROSMIKX05LCX1I9262802068CX147XF6KX0I9MIOS5L0800",
  "012CX1471X0201007CX147XF6KX0I9MIOS1R701049CX147XF6KX0I9MIOSXLRXU109e00050406D03EB230E8",
  "20BEb622E0222E00oWdWWWWWWWWWWWWWWWsiWWXqWWiWWWcXgWYq10eWWXWaWmYWWmWWYaYWXYaWWemWmWmWWW",
  "WWW80YWaWWWmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/x/p/",
  "/+lvlbysdzsu/xz/+zxx/td/b/a/t/rl/N000193456789AB"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 0),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 288),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
