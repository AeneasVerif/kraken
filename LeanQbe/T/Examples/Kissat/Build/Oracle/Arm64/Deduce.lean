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
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X10)),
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
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X29))),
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
  "bD381A1B0C05160E1F0G32090C050E1A0H0H071I1C14100J6606060E050E26060A050E0K0L050E2B18050E",
  "0B210L050E1A0716060033033033033033033630000506070E363000050E0A0E0G0M0M3C080C0C0A1C0A0C",
  "0701080B012B090B3B090B0C090M0M1H1J1C1B112M101C1I1G1K03940C0C0L260A050E09000A050E1B0805",
  "0E0E2I1F080L2K050E0G050E5C16141113200B0B150725080914040A14081604092B0B1B0B081B05072C0C",
  "1C0CG001D0010544DN26NIF0460014IF4DN26N2M14C21184DIFJGVHX4CX64N26N118c4100B4DIFJGVHX4CX",
  "64N26NX2IX80X9J215Bc422A7YF1IF4DN26NJGVH07XO0009YF14DIFJGVHX4CX64N26N159i81009YF14DIFJ",
  "GVHX4CX64N26N159i810754DN26NIFaAM05M00164DN26NIFaAMaB106M00164DN26NIFaAMaLC06M00314D50",
  "FIGK10500A4DbHObJ1bBHN26NbMMbDJc13bFP60FIGK5AZG6X08HcM0c6K4DbHObJ1bBHN26NbMMbDJc13c75c",
  "5GcB4bFPcH6c3F1IHXgk010501D0010554DdKCdQ1dV0e7505Q00702001c083023133243350822023124225",
  "3XK234672331XB2213922640mcYXWuaYWmiewrWWWWWWWWiWiWWmWWXmkbgsrgWWXuXmXWWeWWWkuWXxnxnxnu",
  "WWWcWYuWWXmWkorWYWken40XWWeWWXXWYWYWWWWWWWWXWeWeWWYYWYemWWmWWWWWWWWWmmWYWXWaWYWWWWeeWW",
  "WW00mmWXWeebXWWWWWWWWmWaXeWmoXanaaWWWWWWWmaWaWWXXWXaeWWgWWWWWWWWYefWXaWoYeXaWWWaanWYW9",
  "0YWWWeWWWWaWWWWWWWWWWWaWaWWWWWWmcWWWWWWeWuWuWWWWWWWceXWvmvmvmvWWWYWWeWWWmXcWWWWiceW00/",
  "//++//z/llnz///////+l/pzl++hysitt//////+/t/twtzz/ytd//X////////vla/yt+evlyt///tsj/u/D0",
  "005270"]
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : armIsa.Hints := _decH #[
  "G2415161C0A0C0C0E1C073B0B0E1C0B09400000001464A6854D040001464A6854D1C40101564A6854DKC05",
  "00000ecWaWYL0mYWWXWm00eXWYWme00YWWWW00lZz/x+/lV00000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : armIsa.Hints := _decH #[
  "bK4Q1R0S3T3D080A4N1404073D0D3D0A0D075505350A060E0D07060E191U0M076C043409050B060E2D1C0D",
  "091D0A0D0C0D09150D1C0C071C110A190604091606040933141006063J0J060A01075C0C020702020I083I",
  "080J1D070D0801075J06277504340A060E39000D01060E2D4A160V3C0C0A07400033030030003303003000",
  "330300300033030400070E40003C0C040E0C0L0D010D280D0N0N3A0D3C051B1D183C0C0C3B0B07060C0L44",
  "08060404060L351D0DN001D0010066V4X0AR5S8QBS1T6911286V4X0QNAR5SMT8QBS1D8XL11096V4X0QNAR5",
  "SMT8QBST42D69XL237A4X0Y0U6V8Q5SQNY1MARBSMT1BAnK110A4X0QNARY1M5SMT6V8QY0UBS365BAZI372B4",
  "X0Y0U6V8Q5SQNY1MARBSMTYKB0BXnK001B4X0Y0U6V8Q5SQNY1MARBSMTYKB0BXnK002AY0U6V4X08Q5SQNY1M",
  "ARBSMT0AnI00014X0010001CY0U6V4X08Q5SQNY1MARBSMTYKBZ350CZnI002FY0U6V4X08Q5SQNY1MARBSMTZ",
  "4DZ35YKBZC1ZAC0FcnI000FY0U6V4X08Q5SQNY1MARBSMTZ4DZ35YKBZC1ZAC0FcnI006KY0U6V4X08Q5SQNY1",
  "MARBSMTa76ZV0ZR3Z4Da5JZT4Z35YKBZC1ZAC0KcmnI0079MT5S4X08QY1MBSQNY0U6V21B9g3230AY0U6V4X0",
  "8Q5SQNY1MARBSMT4610DAnI4F49MT5S4X08QY1Mc9BBSQNY0U1D9b3111CcAD8QBSQNY0Uc81cH6Y1Mc9B5SMT",
  "4X014CXv9110CcAD8QBSQNY0Uc81cH6Y1Mc9B5SMT4X014CXv91166MT5S4X08QY1Mc9B06X30014MT5S4X08Q",
  "04300114X001000254X0fFDfB5fVC5S165K103060810960A2ZC2301022101bP6YYdWWkWWykbedWkWeWWXvu",
  "WXvukkZpmyyWZohmWZmXvuWeWdiWWaWkWWWkuWkbiWYWWWqaaWWmgWZpmaWWWddWddWtWZt50aWWWeWWmWWaWX",
  "WYYWWWmWWWWWWWWWWYWWWWmWYWWWWWWWWWWWWWWWWWWWWWWWWWWWYWXWaaWeWWWWYWeWWWWWeWWWW00YXWaaWW",
  "eWWYWWmXXWWWgWWWWWWWWWWfWWmWeWXaWWmWWWWnWmXWeaWWXaWWWXWaaYXWWmYYWaWWXXXaamWYWWaWXeW00Z",
  "WucWWigWWZWdmWmWWyuXWyyddXvukiWXuXmWXmWyuWWWZaeWWWcXYWcencaWWWWWWWmWeWXWWXvmaWWWZpWZpX",
  "pWXo00X///vz/tt//l//x/+/yy///X//////////b/+//cZyt/+////+j+/z/lp//yp///z/ttxz/+lxv/ol/z",
  "zypo//w//t/yl/V0001970B9AC8DE"]
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : armIsa.Hints := _decH #[
  "bI4R110N3D16060A5C0A050E04340A050E08050E28081D140S4B0X0450L0B013505053606060E3D1A050E0",
  "D08050E2D1B0D091D0A0D0B0D0915050B0B1D0D071D110A190604091606040913021406061J0J060A010A2",
  "D0D0I072I080J1D0A0D08010A2J063D0D071D140A190506091505060910011605051303050A040A2D0D1D0",
  "D02072208031D0A0D08040A23051D0D3D0D5C3C00140D2D150505091A040E2D0A150E2D0A1E04040404041",
  "4042D0D1D045D0DN001D001004BN4M5N8R20C4423084MFDA16BI6BN5N8R2058YA23984MXMX0XGS8RBN5NX9",
  "CX801D8d0100B4MXMX0XGS8RBN5NX9CX80YA6XU1XF415Bt010564MXMX0XGS8RBN5N06X000184MBN5N8RXMX",
  "0X9CXGSX8008b400184MBN5N8RXMX0X9CXGSX8008b400284MXMX0XGS8RBN5NZABX9C08d000014M010001A4",
  "MXMX0XGS8RBN5NZABX9CX80Z850A/0002C4MBN5N8RXMX0ZABX9CXGSZ85X80ZI1ZGD0Cx4000C4MBN5N8RXMX",
  "0ZABX9CXGSZ85X80ZI1ZGD0Cx4006H4MBN5N8RXMX0ZABX9Ca86a24ZV3XGSa6JZ85a02X80ZI1ZGD0HsZ4006",
  "64MXMX0XGS8RBN5N06X000014M01000184MXMX0XGS8RBN5NX9CZAB08d0002A4MXMX0XGS8RBN5NZABX9CbB4",
  "b9D0Ad0000A4MXMX0XGS8RBN5NZABX9CbB4b9D0Ad0006F4MXMX0XGS8RBN5Nc15bR6bO0bV3ZABbP1X9CbB4b",
  "9D0Fbn000654MXMX0XGS8RBN145011364MXMX0XGS8RBNdI4156010074MXMX0XGS8RBNdI4dG016701090400",
  "6072ZN431630F042612F0O432131624212261F432131624212261XU4321316242122613bT6Z66ZN51rgaiW",
  "WXmWuXWsakkamoWaZWWXWcWaXmWnWWaWWXefWWuWWeXmWcWYaWWmWWbXWeWXWqWWWsWkdXy+gWWWXuWkWt50ea",
  "WYaWWWWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWWWmWYWeeWaWmWWWWWWWWWnYWWmWWW00aYYXY",
  "eWmWWWWWWWWaeaWmeWWYeWWYWeeaYWWWXYXWaYWWfWWWeXXWmeWXWaaWYefWaWWWWWWqenaWfWaW00bWaWmWeW",
  "YYWcaWWWWWXYWWWYaWWnYXWWWWWWXWWWemWWWnWYaeaWWWWWWaWWmWYWWWWYXcbWeaWWWWWyWcXn00Z//////p",
  "tvxzxWs/////////plt+/d//vd//x/lltx///yxz/tv//a///lzz+/l/y/tp/vdb/t//d//+tcyt/b/t/V0003",
  "570B9A"]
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
  "qK7C081C051B0L0C081A150C060E1N0I33090C060E1A0K0K07121C1614006505050E0B0E25050A0B0E0J0L",
  "0B0E2J180B0E0J210L0B0E1A0715050430003430003430003534040B05070E3534040B0E0A0E0I0M0M3C08",
  "0C0C0A1C0A0C070R080B0R2B090B3B090B0C090M0M1H121S1R102F040K0J0M0I010A960C0C0L250A0B0E09",
  "040A0B0E1G080B0E0E2J1K080L2I0B0E0M0B0E5C15101113260B0B14072408090A10080500092B0B0B0B08",
  "0B05072C0C0C0C2B10161113240C0C15072508090A16080600092C0C0C0C080C05072C0C0C0C2B10161113",
  "240C0C150725080906060A16080600092C0C0C0C080C05072C0C0C0C1C04081H1X01B1F151G2Q1C66680I2",
  "B0J050L160A0A2C080A04081C0X1081A050606040E1M0V3K0905060E1A050T070R0500010N5404040E060E",
  "24040A060E030L060E2318060E032S0L060E1A0714040132023132023132023431010604070E343101060E",
  "0A0E0V050V2508050A050A05070T08060T26090636090605090V0V020N0506011U030T0R0X20V0M0A90060",
  "60L240A050E090S0A050E1308050E0E2R1T080L2V050E0X2050E5100030M0214050506072608090A130800",
  "03092505050508050607250505050M050A0516070A090A180A0R0N081A05080C0E0A080B2C1A0616063404",
  "061A1C0A0C2C1A0C1C0A0C1C0C160A06261A040C0E060C0C0405060A0C0C0E1C073B0B0E1C0B091A0B3C1A",
  "1C0A0C1C0A0C080C0E0A082C1A0515053B0B051A1C0A0C1C0A0C0C0405060A0C0C0E1C073B0B0E1C0B0904",
  "05060C0A0C0C0E1C073B0B0E1C0B090B0405060C0A0C0C0E1C073C0C0E1B0C090405060C0A0C0C0E1C073C",
  "0C0E1B0C09180C0415060A0C0C0E1C073B0B0E1C0B090415060C0A0C0C0E1C073B0B0E1C0B091415160C0A",
  "0D080D0B0B0E071C073B0B0E1C0B090D080DY5001D0010014D10101073X23TN4D03100134DX23TN2MR3221",
  "174DTNUIXAKXFCXH6X23117Y4100A4DTNUIXAKXFCXH6X23XD2XJ4XK021BAY422A6YQ14DX23TNUIXAK06K00",
  "08YQ14DTNUIXAKXFCXH6X231B8a81008YQ14DTNUIXAKXFCXH6X231B8a81074X23TN4DaLM0490015X23TN4D",
  "aLMaMR0590015X23TN4DaLMb0C05900314D54KJMI1050094DbSRbU0bMHX23c1FbO2c71bQS64KJMIB9XG6X0",
  "9GcT4cDI4DbSRbU0bMHX23c1FbO2c71cEBcCMcI6bQScO5cAK1JGrc010A54DdRCe11e66eE405Q00314D0100",
  "0554DfABfG1fL4fT505Q00854DgPBgV1h44hC505Q00324Di8002000224DiLX31B20110A4DiLX3iHX4iQQiF",
  "X0iDHiNGiJFi9X5j3X634C0A8307E4Di9X5jVX1jUCjBIiLX3j3X6iHX4iQQiFX0iDHiNGiJFjEB0Eee800014",
  "D010005H4DkEKjFJjUCjBIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X5j3X6k9M0HeeE001H4DkEKjFJk9Mj3",
  "X6jUCjBIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X52VTHXXX6211L4Dj3X6k9MkAVkMTkP5kQ0kEKjFJjUCj",
  "BIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X513Lmmy8100O4Dj3X6k9MkAVkMTkP5kQ0kEKjFJjUCjBIjVX1i",
  "LX3iHX4iQQiFX0iDHiNGiJFjEBi9X5kORkR1kSN2S6Ommy822AKm134DkEKjFJk9Mj3X6jUCjBIjVX1iLX3iHX",
  "4iQQiFX0iDHiNGiJFjEBi9X5kAVkMT0KgYYC000Mm134Dj3X6k9MkAVkMTkP5kQ0kEKjFJjUCjBIjVX1iLX3iH",
  "X4iQQiFX0iDHiNGiJFjEBi9X516MXXXuG100Mm134Dj3X6k9MkAVkMTkP5kQ0kEKjFJjUCjBIjVX1iLX3iHX4i",
  "QQiFX0iDHiNGiJFjEBi9X516MXXXuG107I4DkEKjFJjUCjBIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X5j3X",
  "6k9MnSV0IaeeE001J4DkEKjFJjUCjBIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X5j3X6k9MnSVnTT0JaeeE0",
  "01J4DkEKjFJjUCjBIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X5j3X6k9MnSVo450JaeeE003E4Di9X5jVX1j",
  "UCjBIiLX3j3X6iHX4iQQiFX0iDHiNGiJFjEB53TRX2VEee8500N4DoSX7oT1oP2kEKjFJoVUoQNp5MoRX8jUCj",
  "BIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X5j3X663TRX2V5NXXXZG6X09UpRSpBV4DoSX7oT1oP2kEKjFJoV",
  "UoQNp5MoRX8jUCjBIjVX1iLX3iHX4iQQiFX0iDHiNGiJFjEBi9X5j3X6pC5pAX2pG0pM4p8T1RUjaaak010AI4",
  "Di9X5jVX1jUCjBIiLX3j3X6iHX4iQQiFX0iDHiNGiJFjEBqP1qSMqV4r660Icue8003F4Di9X5jVX1jUCs0MjB",
  "IiLX3j3X6iHX4iQQiFX0iDHiNGiJFjEB15Fmm810A14D01000634DsOBsI503000214D01000144DsOBsI5sRC",
  "0480034uA4uC6uB54D1C401014uA4uC6uB54D0400025uA4uC6uB54DuKC05000464Dv0BsENsDRi9X5jVX106",
  "000314D0100084wE4wG6wF54D1C401014wE4wG6wF54D0400025wE4wG6wF54DwOC0500024x24x46x354D1C4",
  "01014x24x46x354D0400025x24x46x354DxDC0500024xO4xQ6xP54D1B401014xO4xQ6xP54D0400025xO4xQ",
  "6xP54Dy3B0500024yD4yF6yE54D1B401014yD4yF6yE54D0400025yD4yF6yE54DyOB0500034z54z86z754D1",
  "C401014z54z86z754D0400025z54z86z754DzGC0500024zQ4zT6zS54D1C401014zQ4zT6zS54D0400025zQ4",
  "zT6zS54D+6C05000224Di800200005+H4+L6+J54Di801C501056+H4+L6+J54Di80/2C06000QcM431G30204",
  "2G1220iA23C6A63EH3BI391X022H9bM22HE3I30234J31K37633L38M36N3543210I2202J42K12672L32M82N",
  "6245212XJ43AH3DIXB22GA922HDa9C30237633L38M36N35402012222200A2L32202M82N624502220022675",
  "221CZTC30237633L38M36N35402012222200A2L32202M82N62450222032267N22ICcF226B0ecWmWWWrWWmi",
  "WeWXWWmiWeWYWWXWuWmWWWYXmXWWWWXWuWmWWWYXmXWWWWXWamymsWWWaWoyWWXWuWmWWWWWsWeeXWsWfXvXiW",
  "WWWWXWWWWWWWuWWiWYWZWeWWWWWWWWcWcWWeWWWudWWeWWWdWcWWWWWWWkuWXxnxnxnuWWWcWYuWWXmWkWWYWk",
  "eWmeWZWaZXx+srgmWWWuWWiWYWWunrguWWuWWiWYWZYcrhWWXmWWuWaWcajgmWWWWWWWcWcWWeWWWudWWjgqWW",
  "ZmZWYWWmWWWzmWZtZtZtZmWWWiWbmWWZWWzbgWaWymfWangL0emYWWWWXWWXWaWeYWWXWaWeYWWWYWeWmaWWaW",
  "mXWeWWYWeWmWWWaWmXWWWWWWWWWWWWWWWWWWWWYWeWmWWWWWWWWWWWWWWWWWWWWWWWWmaYWaWWWWWWXWmmWWWW",
  "WWWWmWaWWWmmXWXWWWWWWWaWWWWWWWWYemWWmWWWWWWWWWmmWYWXWaWYWWWeeWWWWWWYWaWWWWWWWWXWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWaWWWmmXWXWWWWWWWWYWmWmWWaaWWnWWXWWWWWWWWWX",
  "XWWaWYWeWaWWWWmmWWWWXWWW00eXWaXeWaWWmYWaXWmWmYWaXWmXXWaWeYXWYWeWmaYWXWaWeYXWYWeWmaYWWa",
  "WnWWXWqnWmYWWaXWaWeYXWWXXWXWWaXWXYWWYWqnWemgYneYWWWYaWWmefeeWWWWWWeWYWqWefWoeoYWYWWWYW",
  "mWmWWemXaeWWgWWWWWWWWYefWXaWoYeXaWWaanWYXaYXeYnWaWWWWWaWWWYaWWmeegYWWWWWWYaWWmefeeWWWW",
  "WWaeWXWmommWWWWWWWeWYWqWefWoeoYWYWWWWXWeWeWWYYWYemWWqWWWWWWWWamoWYeXaamYeWWWefYWaYemaW",
  "00YWWWWWWWWWaWWWWWWWaWWWWWWWWeWWWWWWWmWWWWWWWeWWWWWWWmWWWWWWWWYiWYWWWWWWiWWWWeWWWWWWWY",
  "WWWWWYWWauWaWWWWWWWWWWWWWeWWaWWWXWWWWWWWWWWYWYWWWWWWeZWWWWXWZWZWWWWWWWceXWvmvmvmvWWWYW",
  "WeWWWmXcWWWiceWWWWWWWXWWWWWWWWWWeWWaWWWWeWWWWWWeWWaWWWXWWWWWWWmWWeWWWYWWWWWWWWWWWYWYWW",
  "WWWWeZWWWWWWmXmXmWWWWWWWimYXpXpXpXoWWWaWWmWWXWYiWWWWuimWWWWW00x/Zz/tzllt/+dx/tz+/+dx/t",
  "z+/zylt/lxz/u/l+/tx/ylt/lxz/u/l+/tx//t+z//z+sz+/xt/tylt/lxz//yj/z//tz/zx//x+sz/k/hwjlx",
  "///xt/+/lill//////d/v+t/lb+hchx/x///x+/+/g/k/ytd//X////////vla/yt+evlyt//tsj/uztuzlwz/",
  "t/////t///xt/+/llZx//////xt/+/lill//////tl/z++u+////////d/v+t/lb+hchx/x////z/l/lrlxx/v",
  "kl/+Z////////o+f/vlyno/vl///lix/pxkdt/V000FB70B9AC8DEOP"]
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 240),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 224)]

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
