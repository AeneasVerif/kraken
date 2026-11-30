module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X14)),
  (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29))]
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
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 3 .w64),
  (.slot 4 .w64), (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 12 .w64), (.slot 9 .w64), (.slot 13 .w64),
  (.slot 10 .w64), (.slot 11 .w64), (.slot 14 .w64)]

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

@[expose] def hint_kissat_analyze_literal : armIsa.Hints := _decH #[
  "X040111213240505160726080911010A1B081B00092B0B1B0B081B05072C0C1C0C3001D00103000000254D",
  "5CC2H4P605Q0000mcYXWuaYWmiewL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWWaWW00l//++//z/llnz//V000",
  "00"]
@[expose] def ext_kissat_analyze_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_analyze_reason : armIsa.Hints := _decH #[
  "bC381A1B0C05160E02020F33090C050E1A0G0G071H1C16110I6404040E050E24040A050E0J0K050E2B1805",
  "0E0B200K050E1A073431013431013431013431010504070E343101050E0A0E0F0L0L3C080C0C0A1C0A0C07",
  "00080B002B090B3B090B0C090L0L1M1I1C1B112L101F1H1G1J02940C0C0K260A050E09000A050E1B08050E",
  "0E2H1F080K2J050E0G050E5C16141113200B0B150725080914040A14081604092B0B1B0B081B05072C0C1C",
  "0CG001D0010544DN36NI20460014I24DN36N2L04C21184DI2JFVGX4CX66N36N108c4100B4DI2JFVGX4CX66",
  "N36NX2HX81X9I205Bc420A7YF0I24DN36NJFVG07XO0009YF04DI2JFVGX4CX66N36N159i81009YF04DI2JFV",
  "GX4CX66N36N159i810754DN36NI2aAL05M00164DN36NI2aALaB006M00164DN36NI2aALaLC06M00314D50FH",
  "GJ10500A4DbHObJ1bBMN36NbMLbDIc12bFP60FHGJ5AZG608HcM0c6J4DbHObJ1bBMN36NbMLbDIc12c75c5Gc",
  "B4bFPcH6c3F1HHXek010501D0010554DdKCdQ1dV0e7505Q00602001c0830231332433508220231242253XS",
  "4331346XB2213922640mcYXWuaYWmiewrWWWWWWWWiWiWWmWWXmkbgsrgWWXuXmXWWeWWWkuWXxnxnxnxWWWcW",
  "YuWWXmWkorWYWkWn40XWWeWWXXWYWYWWWWWWWWXWeWeWWYYWYemWWmWWWWWWWWWmmWYWXWaWYWWWWeeWWWW00m",
  "mWXWeebXWWWWWWWWmWaXeWmoXanaaWWWWWWWmaWaWWXXWXaeWWgWWWWWWWWYefWXaWoYeXaWWWaanWYW90YWWW",
  "eWWWWaWWWWWWWWWWWaWaWWWWWWmcWWWWWWeWuWuWWWWWWWceXWvmvmvmvWWWYWWeWWWmXcWWWWiceW00///++/",
  "/z/llnz///////+l/pzl++hysitt//////+/t/twtzz/ytd//X////////vla/yt+evlyt///tsj/u/D000527", "0"]
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : armIsa.Hints := _decH #[
  "G2415161C0A0C0C0E1C073B0B0E1C0B09400000001464A6854D040001464A6854D1C40101564A6854DKC05",
  "00000ecWaWYL0mYWWXWm00eXWYWme00YWWWW00lZz/x+/lV00000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : armIsa.Hints := _decH #[
  "bP4Q1R0S3T3D080A4N050505073D0D3D0A0D075404340A060E0D07060E190U0U0L076C003009040B060E2D",
  "1C0D091D0A0D0C0D09150D1C0C071C100A1906040916060409121114020206063303060A00075B0C020722",
  "083208031D070D0800075306277004340A060E390D0301060E254A160V3C0C0A0740003303003000330300",
  "3000330300300033030400070E40003303040E0C0K05010528050N0N3A0C3B051B1D180T0C0C0C0C0C3B0B",
  "07060C0K4408060404060K351D0DN001D0010066V4X0AR8QBS5S1T6X111286V4X0QNAR5SMT8QBS1D8XL110",
  "96V4X0QNAR5SMT8QBST52D69XL217A4X0Y0U6V8QBSQNY1LAR5SMT1BAv4110A4X0QNARY1L5SMT6V8QBSY0U3",
  "64BAZI342B4X0Y0U6V8QBSQNY1LAR5SMTYKB0BXv4001B4X0Y0U6V8QBSQNY1LAR5SMTYKB0BXv4002AY0U6V4",
  "X08QBSQNY1LAR5SMT0Av200014X0010001CY0U6V4X08QBSQNY1LAR5SMTYKBZ350CZv2002FY0U6V4X08QBSQ",
  "NY1LAR5SMTZ4DZ35YKBZC0ZAC0Fcv2000FY0U6V4X08QBSQNY1LAR5SMTZ4DZ35YKBZC0ZAC0Fcv2006JY0U6V",
  "4X08QBSQNY1LAR5SMTa76ZR1Z4Da53ZT4Z35YKBZC0ZAC0JZev20079MT5S4X08QBSY1LQNY0U6V21D9g3200A",
  "Y0U6V4X08QBSQNY1LARMT5S461D3Av24049MT5S4X08QBSY1Lc9DQNY0U159a3111CcA58QBSQNY0Uc81cH6Y1",
  "Lc9DMT5S4X014CXm9100CcA58QBSQNY0Uc81cH6Y1Lc9DMT5S4X014CXm91067MT5S4X08QBSY1Lc9D0730015",
  "MT5S4X08QBS05300114X001000254X0fFDfB5fVC5S165K103060810960A2ZC2301022100YYdWWkWWyWbedW",
  "kWeWWXvuWXvukkZpmyyWZohmWZmXvuWeWdiWWaWkZWWkuWkXeWYWWWqaaWWmgWZpmWWWWddWddWdWZt50aWWWe",
  "WWmWWaWXWYYWWWmWWWWWWWWWWYWWWWmWYWWWWWWWWWWWWWWWWWWWWWWWWWWWYWXWaaWeWWWWYWeWWWWWeWWWW0",
  "0YXWaaWWeWWYWWmXXWWWgWWWWWWWWWWfWWmWeWXaWWmWWWWnWmXWeaWWXaWWWXWaaYXWWmYYWaWWXXXaamWYWW",
  "aWXeW00ZWucWWigWWZWdmWmWWyuXWyyddXvukiWXuXmWXmWyuWWWZaeWWWcXYWcencaWWWWWWWmWeWXWWXvmaW",
  "WWZpWZpXpWXo00X///vz/tt//l//x/+/yy///X//////////b/+//cZyt/+////+j+/z/lp//yp///z/ttxz/+",
  "lxv/ol/zzypo//w//t/yl/V0001970BA9C8DE"]
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : armIsa.Hints := _decH #[
  "bN4R110N3D0606060A5C0A050E04340A050E08050E28081D140X00B3B0S05350K0B010B050505050536060",
  "60E3D1A050E0D08050E2D1B0D091D0A0D0B0D0915050B0B1D0D071D140A190601091606010911030I0I060",
  "61202060A040A250D0I072I08021D0A0D08040A22063D0D071D160A1905040915050409140003030505110",
  "1050A060A2C0D1D0D03072308011D0A0D08060A21051D0D3D0D5C3C041D0C2C150505091A0D1E260A050E0",
  "D0D0D0D0D1D0D2C0C1C0D5D0DN001D001004BN4L5N8R20C4420084LFDA16BI6BN5N8R2058YA209A4LXMSXG",
  "X08RBN5NX9CXNPX80XHO1DAX0100D4LXMSXGX08RBN5NX9CXNPX80XHOYA6XU1XF415DYX010564LXMSXGX08R",
  "BN5N06X0001A4LBN5N8RXMSX9CXNPXGX0X80XHO0A4001A4LBN5N8RXMSX9CXNPXGX0X80XHO0A400294LXMSX",
  "GX08RBN5NZABX9CXNP09Z000014L010001B4LXMSXGX08RBN5NZABX9CXNPX80Z850BXZ0002E4LBN5N8RXMSZ",
  "ABX9CXNPXGX0Z85X80ZI4ZGDXHO0En4000E4LBN5N8RXMSZABX9CXNPXGX0Z85X80ZI4ZGDXHO0En4006H4LBN",
  "5N8RXMSZABX9CXNPa86ZV1XGX0a62Z85a03X80ZI4ZGD0HcX400664LXMSXGX08RBN5N06X000014L01000184",
  "LXMSXGX08RBN5NX9CZAB08b0002B4LXMSXGX08RBN5NZABX9CbB6b9DXNP0BZ0000B4LXMSXGX08RBN5NZABX9",
  "CbB6b9DXNP0BZ0006E4LXMSXGX08RBN5Nc15bO4bV1ZABbP0X9CbB6b9D0Ev000654LXMSXGX08RBN1D501137",
  "dG4dID4LXMSXGX08RBN157010074LXMSXGX08RBNdV5dID07000D04006072XR23315234FXL4316305042612",
  "50O432131624212261F432131624212261322G3XQ432131624212261X822F41iJ51XgqeuWWXmXWsakkamoW",
  "aZWWXWcWaXmWmWWaWWXefWWuWWeXmWcWYWWWmWWbXWeWXWqWWWsWkWXuygWWWXuWkWd50eaaWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWWWmWYWeeWaWmWWWWWWWWWnYWWmWWW00aYYeWmWWWWWWWWaeaWmeWW",
  "YeWWYWeeaYWWWXYXWaYWWfWWWeXXWmeWXWaaWYefWaWWWWWWqenaWfWaW00gWeWmWYYWcaWWWWWXYWWWYaWWnY",
  "XWWWWWWXWWWemWWWnWYaeaWWWWWWaWWmWYWWWWYXcbWeaWWWWWyWcXn00d//////dtxxWs/////////plt+/d/",
  "/vd//x/lltx///yxz/tv//a///lzz+/l/y/tp/vdb/t//d//+tcyt/b/t/V0005570BA9"]
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_on_the_fly_subsume : armIsa.Hints := _decH #[
  "X15A081B241A0010003505001A150A05351A051C0A0C1C0C150A053D1A05040E0D04500000003000000144",
  "DCB5C8604400314D0100014CB5CF4860460000hmXWmYXkWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWX",
  "W50XmWWWWWcWWYiWY00Z/+c//t//lx/+z//z/L00000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : armIsa.Hints := _decH #[
  "qG7C081C051B0K0C081A150C060E0N0N0331090C060E1A0J0J071I1C1514026606060E0B0E26060A0B0E0H",
  "0K0B0E2H180B0E0H200K0B0E1A073634043634043634043634040B06070E3634040B0E0A0E030L0L3C080C",
  "0C0A1C0A0C070R080B0R2B090B3B090B0C090L0L1M121X01R102L040J0I0F0H03960C0C0K250A0B0E09040",
  "A0B0E1G080B0E0E2I1J080K2H0B0E0F0B0E5C15101113260B0B14072408090A10080500092B0B0B0B080B0",
  "5072C0C0C0C2B10161113240C0C15072508090A16080600092C0C0C0C080C05072C0C0C0C2B10161113240",
  "C0C150725080906060A16080600092C0C0C0C080C05072C0C0C0C1C04081G1V1B1J151F2T1C66680I2B020",
  "50K160A0A2C080A04081C0X1081A050L06040E0L0L0S3H0905060E1A0Q0Q070R0504030N5000000E060E20",
  "000A060E010K060E2118060E012X00K060E1A073033033033033033033033030600070E303303060E0A0E0",
  "S050S2508050A050A05070N08060N26090636090605090S0S0M0N0506031X2010Q0R0U0S0L9006060K240A",
  "050E090X00A050E1108050E0E2R1Q080K2S050E0U050E5100030L0H14050506072608090A1308000309250",
  "5050508050607250505050L050A0516070A090A180A0R0N081A05080C0E0A080B2C1A0616063404061A1C0",
  "A0C2C1A0C1C0A0C1C0C160A06261A040C0E060C0C0405060A0C0C0E1C073B0B0E1C0B091A0B3C1A1C0A0C1",
  "C0A0C080C0E0A082C1A0515053B0B051A1C0A0C1C0A0C0C0405060A0C0C0E1C073B0B0E1C0B090405060C0",
  "A0C0C0E1C073B0B0E1C0B090B0405060C0A0C0C0E1C073B0B0E1C0B090405060C0A0C0C0E1C073B0B0E1C0",
  "B09180C0415060A0C0C0E1C073B0B0E1C0B090415060C0A0C0C0E1C073B0B0E1C0B091415160C0A0D080D0",
  "B0B0E071C073B0B0E1C0B090D080DY5001D0010014D101010734DX21TN0320013TN4DX212LR3421174DTNU",
  "3XAJXFCXH5X21107Y4100A4DTNU3XAJXFCXH5X21XDIXJ4XK220BAY420A6YQ0TN4DX21U3XAJ06O0008YQ04D",
  "TNU3XAJXFCXH5X211B8a81008YQ04DTNU3XAJXFCXH5X211B8a810744DX21TNaLL04A00154DX21TNaLLaMR0",
  "5A00154DX21TNaLLb0C05A00314D54JIFH1050094DbSRbU0bMMX21c1LbO2c73bQX064JIFHB9XG608GcS4cC",
  "H4DbSRbU0bMMX21c1LbO2c73cDBcBFcH6bQX0cN5c9J1IGqc010A54DdQCe01e56eD405Q00314D01000554Df",
  "9BfF1fK4fS505Q00854DgOBgU1h34hB505Q00324Di7002000224DiKX31B20100A4DiKX3iGX4iPTiEViCGiM",
  "FiIJi8X5j2X634C0A8307E4Di8X5jUX1jTCjAIiKX3j2X6iGX4iPTiEViCGiMFiIJjDB0Eee800014D010005H",
  "4DkDHjE2jTCjAIjUX1iKX3iGX4iPTiEViCGiMFiIJjDBi8X5j2X6k8L0HeeE001H4DkDHjE2k8Lj2X6jTCjAIj",
  "UX1iKX3iGX4iPTiEViCGiMFiIJjDBi8X52SNHXXX6211L4Dj2X6k8Lk9SkLQkO5kP4kDHjE2jTCjAIjUX1iKX3",
  "iGX4iPTiEViCGiMFiIJjDBi8X511Lmmy8100O4Dj2X6k8Lk9SkLQkO5kP4kDHjE2jTCjAIjUX1iKX3iGX4iPTi",
  "EViCGiMFiIJjDBi8X5kNRkQ3kRN2X06Ommy820AKm014DkDHjE2k8Lj2X6jTCjAIjUX1iKX3iGX4iPTiEViCGi",
  "MFiIJjDBi8X5k9SkLQ0KgYYC000Mm014Dj2X6k8Lk9SkLQkO5kP4kDHjE2jTCjAIjUX1iKX3iGX4iPTiEViCGi",
  "MFiIJjDBi8X516MXXXuG100Mm014Dj2X6k8Lk9SkLQkO5kP4kDHjE2jTCjAIjUX1iKX3iGX4iPTiEViCGiMFiI",
  "JjDBi8X516MXXXuG107I4DkDHjE2jTCjAIjUX1iKX3iGX4iPTiEViCGiMFiIJjDBi8X5j2X6k8LnRS0IaeeE00",
  "1J4DkDHjE2jTCjAIjUX1iKX3iGX4iPTiEViCGiMFiIJjDBi8X5j2X6k8LnRSnSN0JaeeE001J4DkDHjE2jTCjA",
  "IjUX1iKX3iGX4iPTiEViCGiMFiIJjDBi8X5j2X6k8LnRSo350JaeeE003E4Di8X5jUX1jTCjAIiKX3j2X6iGX4",
  "iPTiEViCGiMFiIJjDB51QRUSEee8500N4DoRX7oS3oOMkDHjE2oUX2oPNp4LoQX8jTCjAIjUX1iKX3iGX4iPTi",
  "EViCGiMFiIJjDBi8X5j2X661QRUS5NXXXZG608UpPX0p9S4DoRX7oS3oOMkDHjE2oUX2oPNp4LoQX8jTCjAIjU",
  "X1iKX3iGX4iPTiEViCGiMFiIJjDBi8X5j2X6pA5p8UpE0pK4p6Q1RUiaaak010AI4Di8X5jUX1jTCjAIiKX3j2",
  "X6iGX4iPTiEViCGiMFiIJjDBqN1qQLqT4r460Icue8003F4Di8X5jUX1jTCrULjAIiKX3j2X6iGX4iPTiEViCG",
  "iMFiIJjDB15Fmm810A14D01000634DsMBsG503000214D01000144DsMBsG5sPC0480034u84uA6u954D1C401",
  "014u84uA6u954D0400025u84uA6u954DuIC05000464DuUBsCNsBRi8X5jUX106000314D0100084wC4wE6wD5",
  "4D1C401014wC4wE6wD54D0400025wC4wE6wD54DwMC0500024x04x26x154D1C401014x04x26x154D0400025",
  "x04x26x154DxBC0500024xM4xO6xN54D1C401014xM4xO6xN54D0400025xM4xO6xN54Dy1C0500024yB4yD6y",
  "C54D1C401014yB4yD6yC54D0400025yB4yD6yC54DyMC0500034z34z66z554D1C401014z34z66z554D04000",
  "25z34z66z554DzEC0500024zO4zR6zQ54D1C401014zO4zR6zQ54D0400025zO4zR6zQ54D+4C05000224Di70",
  "0200005+F4+J6+H54Di701C501056+F4+J6+H54Di70/0C06000QcM430231H042202H1hJ23D6U63AG3CF391",
  "X02269bM22FA3I30234I31438633J37K36L35M3210I2202I42412682J32K72L62M5212XG43BG3EFXB22HB9",
  "22GEa9C30238633J37K36L35M02012222200A2J32202K72L62M502220022685221DZTC30238633J37K36L3",
  "5M02012222200A2J32202K72L62M50222032268N22FDcF226C0aZWeWWWgmWecWaWWmWecWaWXWWWmiWeWWWX",
  "WuWmWWWWmiWeWWWXWuWmWWWWmYekehWWWYWfkWWWmiWeWWWWWhWaaWmhWamymsWWWWWWmWWWWWWiWWcWXWXmaW",
  "WWWWWWWZWZWWaWWWiZmXWWWWyWuWWWWWWXxWWdkdkdkdiWWWuWhWWWcWXuWWeXuWYXWWiWmidlwwrgWWWZWWXm",
  "WeWZYcrhWWZWWXmWeWiewriWWcWWZWWmWunrgWWWWWWWWuWuWXWWWZWyWjgqWWZmZWYWWmWWWzmWZtZtZtZsWW",
  "WiWbmWWZWWzbgWaWyWfWangL0aeXWWWWWmWWmYWaXWWWmYWaXWWWXWaWeYWWYWeWmaWWXWaWeYWWYWeWmWWWWW",
  "WWWWWWWWWWWWWWXWaWeWWWWWWWWWWWWWWWWWWWWWWWWeYXWYWWWWWWWmeeWWWWWWWWeWYWWWeeWmWmWWWWWWma",
  "WaWWYaWfYWWYWWWWWWWWWYYWWeWaWmWeWWXXWWWWWWWeWmWWWWWWWWaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWYWWmWWYYWaWaWWWWWWWYWmWmWWaaWWnWWXWWWWWWWWWXXWWaWYWeWaWWWWmmWWWWXWWW0",
  "0aWmYWqWYWWeXWYWmeWeXWYWmeWmmYWaXWmXWaWeYXWWmYWaXWmXWaWeYXWWYWemWWmgemeXWWYWmYWaXWmWWm",
  "mWmWYWmWnWWXWgemaebXeqXWWWXYWWeaaqaWWWWWWaWXWgWaamfafXWWWWWeYWYWWXYWanWWXeWWWWWWWWfXaW",
  "amYefWamWWmoaWeamebWgaWmWWWWWmWWWemWYXXXeeWWWWWWemWYXXbXWWWWWWWnWWaYYgYWWWWWWWXWWeYmXX",
  "aYfYeeWWWWWXWeWeWWYYWYemWWqWWWWWWWWamoWYeXaamYeWWWefYWaYemaW00XWWWWWWWWWYWWWWWWWYWWWWW",
  "WWWaWWWWWWWeWWWWWWWaWWWWWWWeWWWWWWWWXcWXWWWWWWcWWWWaWWWWWWWXWWWWWXWWYiWYWWWWWWWWWWWWWa",
  "WWYWWWWmWWWWWWWWWXWXWWWWWWaXmWWWaWiWiWWWWWWWvWaZcZcZcZaWWWeWXWWWYWauWWXmvWWWWWWWWaWWWW",
  "WWWWWXWWWmWWWXWWWWWWXWWWmWWWaWWWWWWYWWXWWWWeWWWWWWWWWWWeWeWWWWWXWiWWWWWmXmXmWWWWWWWimY",
  "XpXpXpXoWWWaWWmWWXWYiWWWWuimWWWWW00j/n+/x+ttx//Zz/x+/l/Zz/x+/l++dx/tz+/ylt/lxz/+dx/tz+",
  "/ylt/lxz//x/k//+/hk/lzx/x+dx/tz+//+c/+//x+/+z//z/hk/tlrzctz///zx//ltsdt//////p/y/h/to/",
  "bpbz/////lx/xzhzx/oy//yd////////byp/o/vZb/o//++vt/Zs/Zr/ht+/////+////k//xzzyll//////k/",
  "/xzznz//////+z//txxZx///////y//dw/zytvivll/////z/l/lrlxx/vkl/+Z////////o+f/vlyno/vl///",
  "lix/pxkdt/V000FB70BA9C8DENO"]
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 240),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 240)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce
