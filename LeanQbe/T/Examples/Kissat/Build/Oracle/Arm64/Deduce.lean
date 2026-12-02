module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X14)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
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
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 3 .w64),
  (.slot 4 .w64), (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 11 .w64), (.slot 9 .w64), (.slot 12 .w64),
  (.slot 14 .w64), (.slot 10 .w64), (.slot 13 .w64)]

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
  "bE381A1B0C05160E0F0F0G32090C050E1A0H0H071I1C14100J6606060E050E26060A050E0K0L050E2B1805",
  "0E0B210L050E1A0716060033033033033033033630000506070E363000050E0A0E0G0M0M3C080C0C0A1C0A",
  "0C0701080B012B090B3B090B0C090M0M1H1J1C1B112M101C1I1G1K03940C0C0L260A050E09000A050E1B08",
  "050E0E2I1F080L2K050E0G050E5C16141113200B0B150725080914040A14081604092B0B1B0B081B05072C",
  "0C1C0CG001D0010544DN26NIF0460014IF4DN26N2M14C21184DIFJGVHX4CX64N26N118c4100B4DIFJGVHX4",
  "CX64N26NX2IX80X9J215Bc420A7YF1IF4DN26NJGVH07XO0009YF14DIFJGVHX4CX64N26N159i81009YF14DI",
  "FJGVHX4CX64N26N159i810754DN26NIFaAM05M00164DN26NIFaAMaB106M00164DN26NIFaAMaLC06M00314D",
  "50FIGK10500A4DbHObJ1bBHN26NbMMbDJc13bFP60FIGK5AZG608HcM0c6K4DbHObJ1bBHN26NbMMbDJc13c75",
  "c5GcB4bFPcH6c3F1IHXek010501D0010554DdKCdQ1dV0e7505Q00702001c08302313324335082202312422",
  "53XK234672331XB2213922640mcYXWuaYWmiewrWWWWWWWWiWiWWmWWXmkbgsrgWWXuXmXWWeWWWkuWXxnxnxn",
  "uWWWcWYuWWXmWkorWYWkWn40XWWeWWXXWYWYWWWWWWWWXWeWeWWYYWYemWWmWWWWWWWWWmmWYWXWaWYWWWWeeW",
  "WWW00mmWXWeebXWWWWWWWWmWaXeWmoXanaaWWWWWWWmaWaWWXXWXaeWWgWWWWWWWWYefWXaWoYeXaWWWaanWYW",
  "90YWWWeWWWWaWWWWWWWWWWWaWaWWWWWWmcWWWWWWeWuWuWWWWWWWceXWvmvmvmvWWWYWWeWWWmXcWWWWiceW00",
  "///++//z/llnz///////+l/pzl++hysitt//////+/t/twtzz/ytd//X////////vla/yt+evlyt///tsj/u/D",
  "0005270"]
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : armIsa.Hints := _decH #[
  "G2415161C0A0C0C0E1C073B0B0E1C0B09400000001464A6854D040001464A6854D1C40101564A6854DKC05",
  "00000ecWaWYL0mYWWXWm00eXWYWme00YWWWW00lZz/x+/lV00000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : armIsa.Hints := _decH #[
  "bR4Q1R0S3T3D080A4N050505073D0D3D0A0D075404340A060E0D07060E190U0U0M076C003009040B060E2D",
  "1C0D091D0A0D0C0D09150D1C0C071C110A1906040916060409101314000006063J0J060A01075B0C020702",
  "020I083I080J1D070D0801075J06277004340A060E39050D01060E2D4A160V3C0C0A074000330300300033",
  "03003000330300300033030400070E40003303040E0C0L0D010D280D0N0N3A0D3C051B1D180T0C0C0C0C0C",
  "3B0B07060C0L4408060404060L351D0DN001D0010066V4X0AR8QBS5S1T6X111286V4X0QNAR5SMT8QBS1D8X",
  "L11096V4X0QNAR5SMT8QBST52D69XL217A4X0Y0U6V8QBSQNY1MAR5SMT1BAv4110A4X0QNARY1M5SMT6V8QBS",
  "Y0U364BAZI342B4X0Y0U6V8QBSQNY1MAR5SMTYKB0BXv4001B4X0Y0U6V8QBSQNY1MAR5SMTYKB0BXv4002AY0",
  "U6V4X08QBSQNY1MAR5SMT0Av200014X0010001CY0U6V4X08QBSQNY1MAR5SMTYKBZ350CZv2002FY0U6V4X08",
  "QBSQNY1MAR5SMTZ4DZ35YKBZC1ZAC0Fcv2000FY0U6V4X08QBSQNY1MAR5SMTZ4DZ35YKBZC1ZAC0Fcv2006KY",
  "0U6V4X08QBSQNY1MAR5SMTa76ZV0ZR3Z4Da5JZT4Z35YKBZC1ZAC0Kcmv20079MT5S4X08QBSY1MQNY0U6V215",
  "9g3200AY0U6V4X08QBSQNY1MARMT5S4615DAv24049MT5S4X08QBSY1Mc95QNY0U1D9a3111CcAD8QBSQNY0Uc",
  "81cH6Y1Mc95MT5S4X014CXm9100CcAD8QBSQNY0Uc81cH6Y1Mc95MT5S4X014CXm91067MT5S4X08QBSY1Mc95",
  "0730015MT5S4X08QBS05300114X001000254X0fFDfB5fVC5S165K103060810960A2ZC2301022100YYdWWkW",
  "WyWbedWkWeWWXvuWXvukkZpmyyWZohmWZmXvuWeWdiWWaWkWWWkuWkXeWYWWWqaaWWmgWZpmWWWWddWddWdWZt",
  "50aWWWeWWmWWaWXWYYWWWmWWWWWWWWWWYWWWWmWYWWWWWWWWWWWWWWWWWWWWWWWWWWWYWXWaaWeWWWWYWeWWWW",
  "WeWWWW00YXWaaWWeWWYWWmXXWWWgWWWWWWWWWWfWWmWeWXaWWmWWWWnWmXWeaWWXaWWWXWaaYXWWmYYWaWWXXX",
  "aamWYWWaWXeW00ZWucWWigWWZWdmWmWWyuXWyyddXvukiWXuXmWXmWyuWWWZaeWWWcXYWcencaWWWWWWWmWeWX",
  "WWXvmaWWWZpWZpXpWXo00X///vz/tt//l//x/+/yy///X//////////b/+//cZyt/+////+j+/z/lp//yp///z",
  "/ttxz/+lxv/ol/zzypo//w//t/yl/V0001970BA9C8DE"]
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : armIsa.Hints := _decH #[
  "bQ4R110N3D0606060A5C0A050E04340A050E08050E28081D140X00B3B0S05350L0B010B050505050536060",
  "60E3D1A050E0D08050E2D1B0D091D0A0D0B0D0915050B0B1D0D071D110A190604091606040913020404060",
  "61J0J060A010A250D0I072I080J1D0A0D08010A2J063D0D071D140A1905060915050609100106060505130",
  "3050A040A2C0D1D0D02072208031D0A0D08040A23051D0D3D0D5C3C00140D2D150505091A040E2D0A150E2",
  "D0A1E040404040414042D0D1D045D0DN001D001004BN4M5N8R20C4420084MFDA16BI6BN5N8R2058YA209A4",
  "MXMSXGX08RBN5NX9CXNPX80XHO1DAX0100D4MXMSXGX08RBN5NX9CXNPX80XHOYA6XU1XF415DYX010564MXMS",
  "XGX08RBN5N06X0001A4MBN5N8RXMSX9CXNPXGX0X80XHO0A4001A4MBN5N8RXMSX9CXNPXGX0X80XHO0A40029",
  "4MXMSXGX08RBN5NZABX9CXNP09Z000014M010001B4MXMSXGX08RBN5NZABX9CXNPX80Z850BXZ0002E4MBN5N",
  "8RXMSZABX9CXNPXGX0Z85X80ZI1ZGDXHO0En4000E4MBN5N8RXMSZABX9CXNPXGX0Z85X80ZI1ZGDXHO0En400",
  "6I4MBN5N8RXMSZABX9CXNPa86a24ZV3XGX0a6JZ85a02X80ZI1ZGD0IiX400664MXMSXGX08RBN5N06X000014",
  "M01000184MXMSXGX08RBN5NX9CZAB08b0002B4MXMSXGX08RBN5NZABX9CbB4b9DXNP0BZ0000B4MXMSXGX08R",
  "BN5NZABX9CbB4b9DXNP0BZ0006F4MXMSXGX08RBN5Nc15bR6bO0bV3ZABbP1X9CbB4b9D0FXn000654MXMSXGX",
  "08RBN145011364MXMSXGX08RBNdI4156010074MXMSXGX08RBNdI4dG0167010D04006072XR23315234FXL43",
  "1630G042612G0O432131624212261F432131624212261322H3XQ432131624212261X822F41iS51rgaiWWXm",
  "WuXWsakkamoWaZWWXWcWaXmWmWWaWWXefWWuWWeXmWcWYWWWmWWbXWeWXWqWWWsWkWXuygWWWXuWkWd50eaWYa",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWWWmWYWeeWaWmWWWWWWWWWnYWWmWWW00aYYXYeWm",
  "WWWWWWWWaeaWmeWWYeWWYWeeaYWWWXYXWaYWWfWWWeXXWmeWXWaaWYefWaWWWWWWqenaWfWaW00bWaWmWeWYYW",
  "caWWWWWXYWWWYaWWnYXWWWWWWXWWWemWWWnWYaeaWWWWWWaWWmWYWWWWYXcbWeaWWWWWyWcXn00Z//////ptvx",
  "zxWs/////////plt+/d//vd//x/lltx///yxz/tv//a///lzz+/l/y/tp/vdb/t//d//+tcyt/b/t/V0005570",
  "BA9"]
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
  "qK7C081C051B0L0C081A150C060E0N0N0I33090C060E1A0K0K07121C1614006505050E0B0E25050A0B0E0J",
  "0L0B0E2J180B0E0J210L0B0E1A0715050430003430003430003534040B05070E3534040B0E0A0E0I0M0M3C",
  "080C0C0A1C0A0C070R080B0R2B090B3B090B0C090M0M1H121X01R102M040K0J0F0I01960C0C0L250A0B0E0",
  "9040A0B0E1G080B0E0E2J1K080L2I0B0E0F0B0E5C15101113260B0B14072408090A10080500092B0B0B0B0",
  "80B05072C0C0C0C2B10161113240C0C15072508090A16080600092C0C0C0C080C05072C0C0C0C2B1016111",
  "3240C0C150725080906060A16080600092C0C0C0C080C05072C0C0C0C1C04081H1V1B1F151G2T1C66680I2",
  "B0J050L160A0A2C080A04081C0X1081A050M06040E0M0M0S3K0905060E1A050Q070R0500010N5404040E06",
  "0E24040A060E030L060E2318060E032X00L060E1A0714040132023132023132023431010604070E3431010",
  "60E0A0E0S050S2508050A050A05070Q08060Q26090636090605090S0S020N0506031X2010Q0R0U0S0M9006",
  "060L240A050E090X00A050E1108050E0E2R1Q080L2S050E0U050E5100030M0214050506072608090A13080",
  "003092505050508050607250505050M050A0516070A090A180A0R0N081A05080C0E0A080B2C1A061606340",
  "4061A1C0A0C2C1A0C1C0A0C1C0C160A06261A040C0E060C0C0405060A0C0C0E1C073B0B0E1C0B091A0B3C1",
  "A1C0A0C1C0A0C080C0E0A082C1A0515053B0B051A1C0A0C1C0A0C0C0405060A0C0C0E1C073B0B0E1C0B090",
  "405060C0A0C0C0E1C073B0B0E1C0B090B0405060C0A0C0C0E1C073C0C0E1B0C090405060C0A0C0C0E1C073",
  "C0C0E1B0C09180C0415060A0C0C0E1C073B0B0E1C0B090415060C0A0C0C0E1C073B0B0E1C0B091415160C0",
  "A0D080D0B0B0E071C073B0B0E1C0B090D080DY5001D0010014D101010734DX23TN0320013TN4DX232MR342",
  "1174DTNUIXAKXFCXH6X23117Y4100A4DTNUIXAKXFCXH6X23XD2XJ4XK021BAY420A6YQ1TN4DX23UIXAK06O0",
  "008YQ14DTNUIXAKXFCXH6X231B8a81008YQ14DTNUIXAKXFCXH6X231B8a810744DX23TNaLM04A00154DX23T",
  "NaLMaMR05A00154DX23TNaLMb0C05A00314D54KJFI1050094DbSRbU0bMHX23c1MbO2c71bQX064KJFIB9XG6",
  "08GcS4cCI4DbSRbU0bMHX23c1MbO2c71cDBcBFcH6bQX0cN5c9K1JGqc010A54DdQCe01e56eD405Q00314D01",
  "000554Df9BfF1fK4fS505Q00854DgOBgU1h34hB505Q00324Di7002000224DiKX31B20100A4DiKX3iGX4iPT",
  "iEViCHiMGiIFi8X5j2X634C0A8307E4Di8X5jUX1jTCjAIiKX3j2X6iGX4iPTiEViCHiMGiIFjDB0Eee800014",
  "D010005H4DkDKjEJjTCjAIjUX1iKX3iGX4iPTiEViCHiMGiIFjDBi8X5j2X6k8M0HeeE001H4DkDKjEJk8Mj2X",
  "6jTCjAIjUX1iKX3iGX4iPTiEViCHiMGiIFjDBi8X52SQHXXX6211L4Dj2X6k8Mk9SkLQkO5kP0kDKjEJjTCjAI",
  "jUX1iKX3iGX4iPTiEViCHiMGiIFjDBi8X513Lmmy8100O4Dj2X6k8Mk9SkLQkO5kP0kDKjEJjTCjAIjUX1iKX3",
  "iGX4iPTiEViCHiMGiIFjDBi8X5kNRkQ1kRN2X06Ommy820AKm034DkDKjEJk8Mj2X6jTCjAIjUX1iKX3iGX4iP",
  "TiEViCHiMGiIFjDBi8X5k9SkLQ0KgYYC000Mm034Dj2X6k8Mk9SkLQkO5kP0kDKjEJjTCjAIjUX1iKX3iGX4iP",
  "TiEViCHiMGiIFjDBi8X516MXXXuG100Mm034Dj2X6k8Mk9SkLQkO5kP0kDKjEJjTCjAIjUX1iKX3iGX4iPTiEV",
  "iCHiMGiIFjDBi8X516MXXXuG107I4DkDKjEJjTCjAIjUX1iKX3iGX4iPTiEViCHiMGiIFjDBi8X5j2X6k8MnRS",
  "0IaeeE001J4DkDKjEJjTCjAIjUX1iKX3iGX4iPTiEViCHiMGiIFjDBi8X5j2X6k8MnRSnSQ0JaeeE001J4DkDK",
  "jEJjTCjAIjUX1iKX3iGX4iPTiEViCHiMGiIFjDBi8X5j2X6k8MnRSo350JaeeE003E4Di8X5jUX1jTCjAIiKX3",
  "j2X6iGX4iPTiEViCHiMGiIFjDB51QRUSEee8500N4DoRX7oS3oO2kDKjEJoUX2oPNp4MoQX8jTCjAIjUX1iKX3",
  "iGX4iPTiEViCHiMGiIFjDBi8X5j2X661QRUS5NXXXZG608UpPX0p9S4DoRX7oS3oO2kDKjEJoUX2oPNp4MoQX8",
  "jTCjAIjUX1iKX3iGX4iPTiEViCHiMGiIFjDBi8X5j2X6pA5p8UpE0pK4p6Q1RUiaaak010AI4Di8X5jUX1jTCj",
  "AIiKX3j2X6iGX4iPTiEViCHiMGiIFjDBqN1qQMqT4r460Icue8003F4Di8X5jUX1jTCrUMjAIiKX3j2X6iGX4i",
  "PTiEViCHiMGiIFjDB15Fmm810A14D01000634DsMBsG503000214D01000144DsMBsG5sPC0480034u84uA6u9",
  "54D1C401014u84uA6u954D0400025u84uA6u954DuIC05000464DuUBsCNsBRi8X5jUX106000314D0100084w",
  "C4wE6wD54D1C401014wC4wE6wD54D0400025wC4wE6wD54DwMC0500024x04x26x154D1C401014x04x26x154",
  "D0400025x04x26x154DxBC0500024xM4xO6xN54D1B401014xM4xO6xN54D0400025xM4xO6xN54Dy1B050002",
  "4yB4yD6yC54D1B401014yB4yD6yC54D0400025yB4yD6yC54DyMB0500034z34z66z554D1C401014z34z66z5",
  "54D0400025z34z66z554DzEC0500024zO4zR6zQ54D1C401014zO4zR6zQ54D0400025zO4zR6zQ54D+4C0500",
  "0224Di700200005+F4+J6+H54Di701C501056+F4+J6+H54Di70/0C06000QcM430231I042202I1i723C6A63",
  "EH3BF391X022H9bM22HE3I30234J31K38633L37M36N3543210I2202J42K12682L32M72N6245212XG43AH3D",
  "FXB225A922HDa9C30238633L37M36N35402012222200A2L32202M72N624502220022685221CZTC30238633",
  "L37M36N35402012222200A2L32202M72N62450222032268N22FCcF226B0aZWeWWWgmWecWaWWmWecWaWXWWW",
  "miWeWWWXWuWmWWWWmiWeWWWXWuWmWWWWmYekehWWWYWfkWWWmiWeWWWWWhWaaWmhWamymsWWWWWWmWWWWWWiWW",
  "cWXWXmaWWWWWWWWZWZWWaWWWiZmXWWWWyWuWWWWWWXxWWdkdkdkdWWWWuWhWWWcWXuWWeXuWYXWWiWmidlwwrg",
  "WWWZWWXmWeWZYcrhWWZWWXmWeWiewriWWcWWZWWmWunrgWWWWWWWWuWuWXWWWZWyWjgqWWZmZWYWWmWWWzmWZt",
  "ZtZtZmWWWiWbmWWZWWzbgWaWyWfWangL0aeXWWWWWmWWmYWaXWWWmYWaXWWWXWaWeYWWYWeWmaWWXWaWeWWWYW",
  "eWmWWWWWWWWWWWWWWWWWWWXWaWeWWWWWWWWWWWWWWWWWWWWWWWWeYXWYWWWWWWWmeeWWWWWWWWeWYWWWeeWmWm",
  "WWWWWWmWWWWWWWWfYWWYWWWWWWWWWYYWWeWaWmWeWWXXWWWWWWWeWmWWWWWWWWaWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWYWWmWWYYWaWaWWWWWWWYWmWmWWaaWWnWWXWWWWWWWWWXXWWaWYWeWaWWWWmmW",
  "WWWXWWW00aWmYWqWYWWeXWYWmeWeXWYWmeWmmYWaXWmXWaWeYXWWmYWaXWmXWaWeYXWWYWemWWmgemeXWWYWmY",
  "WaXWmWWmmWmWYWmWnWWXWgemaebXeqXWWWXYWWeaaqaWWWWWWaWXWgWaamfafXWWWWWeYWYWWXYWanWWXeWWWW",
  "WWWWfXaWamYefWamWWmoaWeamebWgaWmWWWWWmWWWemWYXXXeeWWWWWWemWYXXbXWWWWWWWnWWaYYgYWWWWWWW",
  "XWWeYmXXaYfYeeWWWWWXWeWeWWYYWYemWWqWWWWWWWWamoWYeXaamYeWWWefYWaYemaW00XWWWWWWWWWYWWWWW",
  "WWYWWWWWWWWaWWWWWWWeWWWWWWWaWWWWWWWeWWWWWWWWXcWXWWWWWWcWWWWaWWWWWWWXWWWWWXWWYiWYWWWWWW",
  "WWWWWWWaWWYWWWWmWWWWWWWWWXWXWWWWWWaXmWWWaWiWiWWWWWWWvWaZcZcZcZaWWWeWXWWWYWauWWXmvWWWWW",
  "WWWaWWWWWWWWWXWWWmWWWXWWWWWWXWWWmWWWaWWWWWWYWWXWWWWeWWWWWWWWWWWeWeWWWWWXWiWWWWWmXmXmWW",
  "WWWWWimYXpXpXpXoWWWaWWmWWXWYiWWWWuimWWWWW00j/n+/x+ttx//Zz/x+/l/Zz/x+/l++dx/tz+/ylt/lxz",
  "/+dx/tz+/ylt/lxz//x/k//+/hk/lzx/x+dx/tz+//+c/+//x+/+z//z/hk/tlrzctz///zx//ltsdt//////p",
  "/y/h/to/bpbz/////lx/xzhzx/oy//yd////////byp/o/vZb/o//++vt/Zs/Zr/ht+/////+////k//xzzyll",
  "//////k//xzznz//////+z//txxZx///////y//dw/zytvivll/////z/l/lrlxx/vkl/+Z////////o+f/vly",
  "no/vl///lix/pxkdt/V000FB70BA9C8DEOP"]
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
