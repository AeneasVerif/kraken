module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X12))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 4 .w64),
  (.slot 3 .w64), (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 11 .w64), (.slot 9 .w64),
  (.slot 12 .w64), (.slot 10 .w64), (.slot 8 .w64)]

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

@[expose] def hint_full_analyze_lit : armIsa.Hints := _decH #[
  "X040111213240505160726080911010A1B081B00092B0B1B0B081B05072C0C1C0C3001D00103000000254D",
  "5CC2H4P605Q0000mcYXWuaYWmiewL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWWaWW00l//++//z/llnz//VXXW",
  "WYWmmkYWW00000"]
@[expose] def ext_full_analyze_lit : List (SigEntry × Nat) := []

@[expose] def hint_full_analyze_rsn_m6_hdr : armIsa.Hints := _decH #[
  "b9381A150C06140E0F0F0G33090C060E1A0H0H071I1C16120J6505050E25050A010K211801200K140E1A07",
  "0A3431013431013431013431010504070E343101050E0A0E0G0C0G3C080C0C0A1C0A0C0700080500250905",
  "3509050C090G0G0FF402000I0J110C0C060726080900000A050E1008050E0002092C0C0C0C080C06072C0C",
  "050E0C0C050E050E0C14101312210505160726080910000A1B081B04092B0B1B0B081B05072C0C1C0CG001",
  "D001054N34D6BIF0450014IF4DN36B2G04C21184DIFJGVHX4CX66N36B108c4100B4DIFJGVHX4CX66N36BX2",
  "IX82X9J204Bc4200C4DIFJGVHX4CX66N36BX2IX82X9JXC410Cc41067Y80IF4DN36BJGVH07XO0009Y804DIF",
  "JGVHX4CX66N36B159i81009Y804DIFJGVHX4CX66N36B159i81085N34D6BIFa4G05L0016N34D6BIFa4Ga500",
  "6L0016N34D6BIFa4GaFC06L0034N34D6Bb4F15451079N34D6Bb4FbG5bK4bNIbQ1c1609j500601D0010554D",
  "d7CdD3dI1dQ605Q002bLC3103013223333443550C2012102222332442550XWiaYXmeaXWunrgWWWWWZWWXmW",
  "WmWWiXWz//WWWkWiWeWYWWWZsWWkykykykuWWWZWsWZWkorWYWkWn40eaWeWWWWaXWYWWWWWWWWWeYWYWWWmmW",
  "oaWWaWWWWWWWWWWnWWYWnWeWWWeeWWWW00XXWWYWmmgYWWWWaYWaWemWYWoXabXWWWWWWaXWXWWWeeWfYWWYmW",
  "WWWWWWWgemmXWemaWWWaanWYW90aWWWmWWWWeWWWWWWWWXWWWmWWWWWaWWiWWWYWcWcWWWWWWWXoWecicicice",
  "WWWXWYWXXcWWWWiceW00X///zz//x++/Zx////pv/p/k//x+hytnz//////tz/z+r/ll/bv//ul////////Xkk",
  "lz/Y/t///tsj/u/DYYWWaXXWyaWWWWicWiWnWWaXqZekYWWWWWWeYWYXgWmmWwcWWdmWWWWWWWW+nnmYWzWeWW",
  "WefoWdWI0060"]
@[expose] def ext_full_analyze_rsn_m6_hdr : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0)]

@[expose] def hint_full_clear_ana : armIsa.Hints := _decH #[
  "G2415161C0A0C0C0E1C073B0B0E1C0B09400000001464A6854D040001464A6854D1C40101564A6854DKC05",
  "00000ecWaWYL0mYWWXWm00eXWYWme00YWWWW00lZz/x+/lVyYWaXWm00000"]
@[expose] def ext_full_clear_ana : List (SigEntry × Nat) := []

@[expose] def hint_full_otfs_large : armIsa.Hints := _decH #[
  "bM4L1M0N3O3D080A4P0D0D0D073C0C3C0A04075000300A0407160E190Q0Q0R076C003009040B060E2D1C0D",
  "091D0A0D0C0D09150D1C0C071C100A1906040916060409121114020206063303060A00075B0C0207220832",
  "08031D070D0800075306277306360A39020001340E2D4A160S3B0B0A070A40003303003000330300300033",
  "0300300033030400070E40003303040E0B0K0D010D280D0P0P3A0D3B051B1D180O0C0C0C0C0C3B0B07060C",
  "0K4408060404060K351D0DP001D0010066S4TAM8LBN5N1O6XH11286S4TQPAM5NMO8LBN148XL11096S4TQPA",
  "M5NMO8LBNTD2469XL212A6S4TQPAM5NMO8LBNTDXC614AXL114A4TY0RAMXVQ6S8LBNQP5NMO1BAyG110A4TQP",
  "AMY0R5NMO6S8LBNXVQ364BAZI342B4TY0RAMXVQ6S8LBNQP5NMOYJB0BXyG001B4TY0RAMXVQ6S8LBNQP5NMOY",
  "JB0BXyG002AY0RAMXVQ6S4T8LBNQP5NMO0Ay800014T010001CY0RAMXVQ6S4T8LBNQP5NMOYJBZ250CZy8002",
  "FY0RAMXVQ6S4T8LBNQP5NMOZ3DZ25YJBZB0Z9C0Fdy8000FY0RAMXVQ6S4T8LBNQP5NMOZ3DZ25YJBZB0Z9C0F",
  "dy8006JY0RAMXVQ6S4T8LBNQP5NMOa66ZQ1Z3Da43ZS4Z25YJBZB0Z9C0JZiy80079MO5N4T8LBNY0RQPXVQ6S",
  "2129g3200AY0RAMXVQ6S4T8LBNQPMO5N44120Ay8401BY0RAMXVQ6S4T8LBNQPMO5NbE43120By83029MO5N4T",
  "8LBNY0Rc92QPXVQ1D9a3111CcAD8LBNQPXVQc81cH6Y0Rc92MO5N4T14CXm9100CcAD8LBNQPXVQc81cH6Y0Rc",
  "92MO5N4T14CXm91077MO5N4T8LBNY0Rc920730015MO5N4T8LBN05300114T01000254TfGDfC5g0C5N165K10",
  "306062078091Z92302022200eeyWXuWZmWrWyXuXWWWddWWddXvukkZpmWXvbuWWyddWXWWzmWWmXuiWXxWXub",
  "WWeWWYmmmWYXeWkkWWWWddWddWdWZt50mWWXWWYWWWmWaWeeWWYWWWWWWWWWWWXWWWWeWXWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWeWaWmmXWWWWWmXWWWWWeWWWW00eaWmmWXWWWeWYWaaWWXeWWWWWWWWWWqmWeWaWWmWYWWWWYaYW",
  "aXWmWWamWWWaWmmeaWYWeeWmWWaaeemWYWWaWXeW00iZWuWXneWWiW+WYWWZpWaZpmyyddXvmWWyWuWWiZpWWW",
  "WinWWWWuaeWvYaumWWWWWWYWXWWaWWdcWmWWZpWZpXpWXo00d///dt++//z///l/x/pp//yd/////////+Y//l",
  "/pm+//x////vtx/tz+l//ol///t++/lt/v/ld+f//ttdc//w//t/yl/VueXXWWYWWWmWaWiiWWZuWWWWWWWWWX",
  "zWWmWilXWWaWWWWceaWeYXmWWjmWWWeXXWmeWcWmuXsWWeeuvWWbWWeWZmW00019ABC97D6EF"]
@[expose] def ext_full_otfs_large : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 48),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("full_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_full_otfs_bin : armIsa.Hints := _decH #[
  "bJ4M110P340000000A5C0A06360A08150E28081D140T0B3B0N05350K0B010B05050505053606060E3D1A05",
  "0E0D08050E2D1B0D091D0A0D0B0D0915050B0B1D0D071D140A190601091606010911030J0J06061202060A",
  "040A250D0J072J08021D0A0D08040A22063D0D071D160A19050409150504091400030305051101050A060A",
  "2C0D1D0D03072308011D0A0D08060A21051D0D3D0D5C3C041D0C2C150505091A0D1E260A050E0D0D0D0D0D",
  "1D0D2C0C1C0D5D0DO001D001004BP4R5P8M20C4420084RA16BI0F4BP5P8M2D58YK20194RA16BI0F4BP5P8M",
  "L51D9YK106A4RXJNXDT8MBP5PX6CXKUX50XEV1DAX0100D4RXJNXDT8MBP5PX6CXKUX50XEVY76XR1XC415DYX",
  "010564RXJNXDT8MBP5P06X0001A4RBP5P8MXJNX6CXKUXDTX50XEV0A4001A4RBP5P8MXJNX6CXKUXDTX50XEV",
  "0A400294RXJNXDT8MBP5PZ7BX6CXKU09Z000014R010001B4RXJNXDT8MBP5PZ7BX6CXKUX50Z550BXZ0002E4",
  "RBP5P8MXJNZ7BX6CXKUXDTZ55X50ZF4ZDDXEV0En4000E4RBP5P8MXJNZ7BX6CXKUXDTZ55X50ZF4ZDDXEV0En",
  "4006H4RBP5P8MXJNZ7BX6CXKUa56ZS1XDTa32Z55ZT3X50ZF4ZDD0HcX400664RXJNXDT8MBP5P06X000014R0",
  "1000184RXJNXDT8MBP5PX6CZ7B08b0002B4RXJNXDT8MBP5PZ7BX6Cb86b6DXKU0BZ0000B4RXJNXDT8MBP5PZ",
  "7BX6Cb86b6DXKU0BZ0006E4RXJNXDT8MBP5PbU5bL4bS1Z7BbM0X6Cb86b6D0Ev000654RXJNXDT8MBP1D5011",
  "37dD4dFD4RXJNXDT8MBP157010074RXJNXDT8MBPdS5dFD07000D040B80A1XK23325234GXL4318305042812",
  "50O432231824222281F432231824222281322H3XQ432231824222281X822G40grYcWWWiWebnZpnaamXWuWW",
  "eXmXWiWaWWXWWWgYeWcWWYWiWXmWmWWaWWXeeYWWebWWWbmZmWkdYmWWZmkWd50YXXWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWXWWWWWWWWWWWWWWWWWWWWaWWmYYWXWaWWWWWWWWWaamYWWW00XWmoWaWWWWWWWWXYXWaYWWWoWWWmY",
  "YXWmWWWemeXWmWYeWWYWeeaYWWeXXWWoYeXWWWWWWbYYeXWaW00YmYWaWWmmXnWWWWWWemWWWnWWaemeWWWWWW",
  "eWWYaWWWaeWnYXWWWWWWXWWaWWmWWWWmfneYXWWWWXucXn00X//////vz++ubt////////yxz/tv//+f//+/xx",
  "z+////c/lz+l/vd//x/lltx//dzy/+fvlz//v///rvxlz/t/VcYXXdweWWWWWWWWZaYWecWWXsWWXWaaYXWWWW",
  "vWmYXmWcuWWaWmmeaWWuYZWXscmYWWcWWWgcamYWeW00055ABC97"]
@[expose] def ext_full_otfs_bin : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 48),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("full_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_full_otfs_subsume : armIsa.Hints := _decH #[
  "X15A081B241A0010003505001A150A05351A051C0A0C1C0C150A053D1A05040E0D04500000003000000144",
  "DCB5C8604400314D0100014CB5CF4860460000hmXWmYXkWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWX",
  "W50XmWWWWWcWWYiWY00Z/+c//t//lx/+z//z/LXvWWeWWmaWXYWWYWA0000"]
@[expose] def ext_full_otfs_subsume : List (SigEntry × Nat) := []

@[expose] def hint_full_deduce_1uip_m6_hdr : armIsa.Hints := _decH #[
  "q97C081C051B0K0C081A150C060E0R0R0F31090C060E1A0I0I071J1C1513026B0B0B0E2B0B0A000K201800",
  "240K160E1A070A3630003630003630003630000B06070E3630000B0E0A0E0F0P0P3C080C0C0A1C0A0C070M",
  "080B0M2B090B3B090B0C090P0P0FA603040J02100C0C050725080904040A0B0E14080B0E0403092C0C0C0C",
  "080C05072C0C0B0E0C0C0B0E0B0E0C15101113260B0B14072408090A10080500092B0B0B0B080B05072C0C",
  "0C0C2B10161113240C0C15072508090A16080600092C0C0C0C080C05072C0C0C0C2B10161113240C0C1507",
  "25080906060A16080600092C0C0C0C080C05072C0C0C0C1C04081G1N1B1I151H2L1C66680J2B02050K160A",
  "0A2C080A04081R0O081A0C0R05060E0S0S043F090C050E1A0P0P070T05040C0M5000000E20000A030K2318",
  "03210K160E1A070A3033033033033033033033030600070E303303060E0A0E0M0C0M2C080C0A0C0A0C070P",
  "08050P2509053509050C090M0M0S400X0010T0M13060604072408090C0C0A050E1C08050E0C01092C0C0C0",
  "C080C06072C0C050E0C0C050E050E0004010F03160C0C05072508090A11080401092C0C0C0C080C05072C0",
  "C0C0C0P0C0A0C15070A090A180A0T0M081A0R080C0E0A080C2B1A0515053606051A1B0A0B2B1A0B1C0A0C1",
  "C0C150A05251A060B0E050B0C0405060A0C0C0E1C073B0B0E1C0B091A0C3B1A1B0A0B1B0A0B080B0E0A082",
  "B1A0515053C0C051A1C0A0C1C0A0C0C0405060A0C0C0E1C073B0B0E1C0B090405060C0A0C0C0E1C073B0B0",
  "E1C0B090B0405060C0A0C0C0E1C073B0B0E1C0B090405060C0A0C0C0E1C073B0B0E1C0B09180C0415060A0",
  "C0C0E1C073B0B0E1C0B090415060C0A0C0C0E1C073B0B0E1C0B091415160C0A0D080D0C0C0E1C073B0B0E1",
  "C0B090D080DY6001D0010014D101010734DX21TR0320013TR4DX212PM3421174DTRUFXAIXFCXH5X21147Y4",
  "100A4DTRUFXAIXFCXH5XDJXJ3XK2X21246Am4200B4DTRUFXAIXFCXH5XDJXJ3XK2X21XN614Bm41066YJ4TR4",
  "DX21UFXAI06O0008YJ44DTRUFXAIXFCXH5X211B8a81008YJ44DTRUFXAIXFCXH5X211B8a810844DX21TRaFP",
  "04A00154DX21TRaFPaGM05A00154DX21TRaFPaQC05A00334DX21bFF1B3210784DX21bFFbMBbQ6bTJc00c75",
  "08cI00B54DdDCdJ1dO6e0405Q00314D01000554DeSBf21f74fF505Q00854DgBBgH1gM4gU505Q00324DhQ00",
  "2000224Di7X11B20100A4Di7X1i3X2iCLi1NhVGi9Hi5IhRX3iLX434C0A8307E4DhRX3jHOjGRiTJi7X1iLX4",
  "i3X2iCLi1NhVGi9Hi5Ij0B0Eee800014D010005H4Dk0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX",
  "3iLX4jRS0HeeE001H4Dk0Fj12jRSiLX4jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX32MPHXXX6211L4Di",
  "LX4jRSjSX5k8PkB5kC4k0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX311Lmmy8100O4DiLX4jRSjS",
  "X5k8PkB5kC4k0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX3kATkDCkEM216Ommy8200P4DiLX4jRS",
  "jSX5k8PkB5kC4k0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX3kATkDCkEMkG611Pmmy8106KlC14D",
  "k0Fj12jRSiLX4jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX3jSX5k8P0KgYYC000MlC14DiLX4jRSjSX5k",
  "8PkB5kC4k0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX316MXXXuG100MlC14DiLX4jRSjSX5k8PkB",
  "5kC4k0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX316MXXXuG108I4Dk0Fj12jGRiTJjHOi7X1i3X2",
  "iCLi1NhVGi9Hi5Ij0BhRX3iLX4jRSn8M0IaeeE001J4Dk0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0Bh",
  "RX3iLX4jRSn8Mn9P0JaeeE001J4Dk0Fj12jGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX3iLX4jRSn8MnGC",
  "0JaeeE003H4Dk0Fj12o5SjGRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX3iLX415HmmM107M4Dk0Fj12o5Sj",
  "GRiTJjHOi7X1i3X2iCLi1NhVGi9Hi5Ij0BhRX3iLX4o65oA0oDToG3oN40MZemmM00BI4DhRX3jHOjGRiTJi7X",
  "1iLX4i3X2iCLi1NhVGi9Hi5Ij0BpT0q0Fq36qA50Icue8003F4DhRX3jHOjGRr4PiTJi7X1iLX4i3X2iCLi1Nh",
  "VGi9Hi5Ij0B1CFmm810A14D01000634DrSCrMR03400214D01000144DrSCrMRrVB04C0034tE4tG6tF54D1C4",
  "01014tE4tG6tF54D0400025tE4tG6tF54DtOC05000464Du4CrIMrHThRX3jHO06000314D0100084vI4vK6vJ",
  "54D1C401014vI4vK6vJ54D0400025vI4vK6vJ54DvSC0500024w64w86w754D1C401014w64w86w754D040002",
  "5w64w86w754DwHC0500024wS4wU6wT54D1C401014wS4wU6wT54D0400025wS4wU6wT54Dx7C0500024xH4xJ6",
  "xI54D1C401014xH4xJ6xI54D0400025xH4xJ6xI54DxSC0500034y94yC6yB54D1C401014y94yC6yB54D0400",
  "025y94yC6yB54DyKC0500024yU4z16z054D1C401014yU4z16z054D0400025yU4z16z054DzAC05000224DhQ",
  "00200005zL4zP6zN54DhQ01C501025zL4zP6zN54DhQ00500026zL4zP6zN54DhQ0+5C06000NcA430131I042",
  "102I1h723C8U63AH3BG392X02289L238JaB22888228A3G30134331K33L37436M35N3220G2102342K12L324",
  "72M62N5222d4A30133L37436M35N02081222100A2L32102472M62N5022106222CZTA30133L37436M35N020",
  "81222100A2L32102472M62N502210R22GCcF228B0aZWaWWXgWXWuWmWYWXWuWmWaWWYXmXWWWWaZWYWWWWYXm",
  "XWWWWaZWYWWWWYWfXvXiWWWeXbuWWYXmXWWWWWXiWmmYXiWoZoYuWWWWWYWWWWWWXmWWuWaWcWmWWWWWXmWWuW",
  "WeWWcWmkWWWkWiWWWWWWWzmWZtZtZtZsWWWWubmWuZmWWmZmWaYWWuXWuk/rrgqWWWcWWZWWmWcajgsWWcWWZW",
  "WmWunrguWWiWWcWXWXnZgqWWWWWcWWZWWXWWWuYXx+WWWyWuWmWaWWWdiWWzuzuzuzmWWWcXiWcWzbgWaWyWfW",
  "angL0aeXWaXWYWWYWeWmaWWYWeWmaWWWaWmXWeWWeXWYWmWWaWmXWeWWeXWYWWWWWWWWWWWWWWWWWWWWaWmXWW",
  "WWWWWWWWWWWWWWWWWWWWWWXWeaWeWWWWWWYXXWWWWWaYWaWWWWYWmXWWWWWWWeYWYWWXYWanWWXWWWWWWWWWWa",
  "eWWmaeYWWYYWWWWWWWmXWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmeWmWWWWeYW",
  "aWWWWWWWWmaWaWWXXWWaeWWeWWWWWWWWWXYWWaXYWmWWWmmWWWWXWWW00aWmYWmWeWXWaWeYXWXWaWeYXWYYWe",
  "WmaYWaWmXWeaWYWeWmaYWaWmXWeaWWeXYWWYXfYXWaWWeYWeWmaYWWYYWYWWeYWYaWWaXfYWnWqbYmaWWWaeWX",
  "WmommWWYXWYWaeWXWfWoYmmWWWaXWXWWWnWYemWWqWWWWWWWWYoaaWeYaXWWXXaeWmfWmgWqeXWWWWWXWWWWnW",
  "WaYYYmmWWWWWWnWWaYYgYWWWWWWXYWWeaaqaWWWWeaWeWnWWaXaYegYWWWWWeYWYWWWmmWoaWWbWWWWWWWWWqn",
  "XWYWnWeWWWefYWaYemaW00XWWWWWWWWWeWWWWWWWeWWWWWWWWmWWWWWWXWWWWWWWWmWWWWWWXWWWWWWWWWauWa",
  "WWWWWWuWWWWmWWWWWWWaWWWWWaWWfmWeWWWWWWWWWWWWWmWWeWWWYWWWWWWWWmWWeWWWWWYWWcWYWcWcWWWWWW",
  "WimYXpXpXpXoWWWWeWmWefmWWZXoWWWWWWWWeWWWWWWWWWYWWXWWWWYWWWWWWYWWXWWWWeWWWWWWaWWYWWWWmW",
  "WWWWWWWYWWXWWWWWWeWWuWWaWiWiWWWWWWWZaWmiuiuiuimWWWYWaWYYiWWWWuimWWWWW00j/n+/x++/l/ylt/",
  "lxz/ylt/lxz/xu/l+/tx/n+/z/lt/u/l+/tx/n+/z/lt//lzx//xzjxz/tl/lu/l+/tx//ux/x//lx/xt//tzj",
  "x+z+tqw/t///tl/z++u+///vy/v/tl/z/b+hu+////tz/z+r+z/vkl/+Z////////uhpp/lutz//zzpl+dj+dh",
  "+tlz/////z///+z//txxu+//////+z//txxZx//////zx//ltsdt////dp/d+z//tytvlZx/////lx/xzh++/+",
  "hp//m////////+Yyy/x+b/l///lix/pxkdt/VYWkXWaXXWmWZmeWmaYWZmeWmaYWadWmXWeaWkXWYWmeWdWmXW",
  "eaWkXWYWmeWWmYaWWaYoaYWemWmdWmXWeaWWdaWaWWmaWaeWWeYoaXYXehbWeWWWemWYXXdXWWWcZWcWemWYWw",
  "XqdXWWWWeYWYXgXYWcnmWXyWWWWWWWWdqiiWmdeYWWYYimXuoXuqXemYWWWWWYWWWXYWWeaadXWWWWWWXYWWea",
  "ayaWWWWWWYaWWmefueWWWWuiWuXYWWeZecmyaWWWWWmaWaYqXXWXqiWWlWWWWWWWWXzZZWaXwWmWWWmpaWianu",
  "eW000D8ABC97D6E"]
@[expose] def ext_full_deduce_1uip_m6_hdr : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0),
   (("full_otfs_large", [i64, i32, i32], [.bool]), 240),
   (("full_otfs_bin", [i64, i32, i32], [.bool]), 240)]

@[expose] def hints : List armIsa.Hints := [hint_full_analyze_lit, hint_full_analyze_rsn_m6_hdr,
    hint_full_clear_ana, hint_full_otfs_large, hint_full_otfs_bin, hint_full_otfs_subsume,
    hint_full_deduce_1uip_m6_hdr]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0),
   (("full_wstack_defrag_m6", [i64], []), 48),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("full_unwatch_large", [i64, i32, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce
