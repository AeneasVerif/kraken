module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X8))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.slot 2 .w64), (.slot 6 .w64), (.slot 3 .w64),
  (.slot 0 .w64), (.slot 1 .w64), (.slot 5 .w64), (.slot 4 .w64), (.slot 12 .w64),
  (.slot 13 .w64), (.slot 16 .w64), (.slot 14 .w64)]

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

@[expose] def hint_kissat_minimize_mark : armIsa.Hints := _decH #[
  "I400102131404051607140820200009090505200000002391C3G50340000coaYb10XWW00mqW80YWWWW00Z/",
  "//++t/F00000"]
@[expose] def ext_kissat_minimize_mark : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_deduced_clause : armIsa.Hints := _decH #[
  "cF2A1B0C08131D0C10191909255111012108050C0409082405040E0F070G09020H0H060G190979010G0839",
  "080B0B090G1505040404243B0B340404243B0B340404243B0B35050525340401050G083505052534040108",
  "06440B040501080G150504040E2E3B0B0H0H54040E2E3B0B0H0H54040E2E3B0B0H0H550504243E0E0B0B21",
  "050G18350504243E0E0B0B2108180I180B080B04080438082H0H0J2K2J0J0L2L022K0L0H01050E086H010E",
  "08186E0501080C010G1501050E4E4E4509010G084109083B0B09241G00210105250C4E08S000000035H08B",
  "6AEDC3254502305H08B6AEDC33549503325H0EDC36AXIF0500029XHE6AEDH0XIFXOHC38BXF50900009XIFH",
  "08BXF5XHEXOH6AEDC319901009XIFH08BXF5XHEXOH6AEDC311901058XIFXHEXOH6AC3YG9EDH00800008XHE",
  "6AYG9EDH0XIFXOHC311801008XHE6AYG9EDH0XIFXOHC3118010466AC3YG9EDH0XIF0600008XIFXHEXOH6AC",
  "3YG9EDH02158020256AC3YG9EDH0115010056AC3YG9EDH0115010056AC3YG9EDH011501045H0EDC36AXIF1",
  "M501017H0EDC36AeDIeBMXIF1970101AH0EDC3eL4eIBeE96AeDIeBMXIF315EA0300DeM1eOEeN5eL4eIBH0C",
  "3eE96AeDIeBMXIFED0D0002AeN5eE9eL46AeDIeBMXIFH0C3ED1EA0100BeN5eL4eIBH0C3eE96AeDIeBMXIFE",
  "D21EB02029eE9eL46AeDIeBMXIFC3H0ED0900009eE9eL46AeDIeBMXIFH0C3ED251902028eL46AeDIeBMXIF",
  "C3H0ED19801008eL46AeDIeBMXIFC3H0ED19801053C3ED6A1E301006C3hL4ED6AhDEhGB196X21006EDC36A",
  "hDEhGBhM906G0002hI51051ZcZZWiiWdWWldpuWWWZuWXyWWvnscWWWWWcXxZWWiZsdiZsdiZsdiZsWWWZWWdi",
  "iWWznuznuznuzmWWXmWgrgWWWWWWWusigne50XWWmWaWWWWWWWWWWWWaWWYWWWWWWWWoWYYYWWWWaeWWWWWWWW",
  "WWWWWWWWWmWWeWWWeWWWWWWWWWWWWWWmXWWWWWaaeWaWWWWWWW00mWeWYWWYWXeWWWWWnYWWnWWeWWWWWfWXXX",
  "WWWWYaWWWWWWWWWWWWWWWWaeWYaWWWbWWWWWWWWWWWWXWeWqWWWWoYbWYWWWWWaYG0XYXvWdaWWWaXWmeWeWXe",
  "WWqWWeypoWWWWWYevvWYanppanppanppanpoWXXWWZdaWmiyuiyuiyuiymiWmYWWWeWnWaWWkWdWWW00X+l/l/",
  "x//v/yd////+ju/+yl/kWd///jmbzy////xp////////////////td/xp///m////////////z/d+Z///+hxql",
  "vZ////neV000010"]
@[expose] def ext_kissat_sort_deduced_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_minimize_literal : armIsa.Hints := _decH #[
  "a35N01010219071O2907191D1P1Q10190908150C290C191R151S0S0S263T050505003U040002210716010E",
  "0C310C01090C09070709090C07160909060V0F080U090U040E210101022907071000161610070908082907",
  "0V020902680707160909060V0F080U0101010229070710001616100709080829070902683816110G190909",
  "010U0G9001900103C4X0TQVX19N7X2HONX3PDPX4RPEX5A10CYW000524X0TQ1F20100F4X0TQVX1XGX69N7X2",
  "HONX3PDPX4XKSXERRPXCX7EX53FV1F0300F4X0TQVX1XGX69N7X2HONX3PDPX4XKSXERRPXCX7EX53FV1F0307",
  "OXOF4X0TQXPVXRTVX1XGX69N7X2HONX3PDPX4XKSXERRPXU5XCX7EX5XV0YEEY44Y3UYJ10OkmWW000BKXOF4X",
  "0TQXRTVX1XGX69N7X2HONX3PDPX4XKSXERRPXU5ZF1XCX7EX5XPV0KYWW000GKXOF4X0TQXPVXRTVX1XGX69N7",
  "X2HONX3PDPX4XKSXERRPXCX7EX5XU5aV10KmWW00073c5F4X0TQ1U3010J02012D2312623036233204324365",
  "X24356342XV2230M2253B224652275422825222122254X82230G2253B22465227542282522542ZO5l/////",
  "//////VYV5l///////////VYWWWWkyWiWWofWuWWWmWWWZtWWiWWofWucWWWeWWWWyXZWyWcYgmiaWbgqjY10X",
  "WWWnWWWWWWWWWWWqWWaWWWWWWWWWWWWWWqWWWYWWWamWWWWWWWWWWWXXYmWWWW00mWmemWXWXXWoYamgYWYWYm",
  "WWeWfXWoYamgYWWXWXeYfYXYeeWWeWWXWmmWWXWeG0uWWWWWceWaWWWWWWWWYWWWWXoWWaWWWWWWZoWXWWWWui",
  "WXWimWuWWaWWWWWWW00Z+l+/k//z/yz+hxs/ex/xfw///l/az+hxs/ex//zqzlxixyxll//l//z+c///z/kV00",
  "07B09ABCDE1FGH"]
@[expose] def ext_kissat_minimize_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_lower_literal : armIsa.Hints := _decH #[
  "543230316161001900102C4302316020I20oD000Xa0040Z/ztV00020"]
@[expose] def ext_kissat_shrink_lower_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 160),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_block : armIsa.Hints := _decH #[
  "aI6D1F191N1H1U1I11130K0849092E0E0E0E2401089B0G3L0E2E0E1607000G37070M0930071T00090C3B0C",
  "0B090C090709092A00000L0L480K0K3119060V09080V20060V1K0K170V08070801012J0E103V0K0K060637",
  "0C0G08130371030G083108240601290909090G31290909090T08060G110105230303033523030303352303",
  "0303312505050509010G1831250505050908K001900100GRKRX88M5S4QCFKUAD65Q3MIGNIHOX97XAEXB1JG",
  "mW0100FRX88M65KUCFAD4Q5SQ3MIGNIHOX97XAEXB241FeW020275S4QCFKUAD65RX83V9470300E5S4QCFKUA",
  "D65RX8Q3MIGNIHOX97XAEXB5KJA4MEaW05008XJJ5S4QCFKUAD65RX81480100GXJJ5S4QCFKUAD65RX8XIKQ3",
  "MIGNIHOX97XAEXB240GmW0210JXJJ5S4QCFKUAD65RX8XIKQ3MIGNIHOX97XAEXBXKAXL4XNB10JmW0108KXIK",
  "XJJY845S4QCFKUAD65RX8YCMQ3MIGNIHOX97XAYKTEXBYH02GBKoWW4205KY845S4QCFKUAD65RX8YCMQ3MIGN",
  "IHZ6AOX97XAZALYKTZ5BEXB4EJ0VKXeW1403NZBEZCJY845S65RX8YCM4QZ6AZALYKTZ5BZEVKUCFOX97XAADQ",
  "3MIGNIHEXB11NYWe4111LY845S4QCFKUAD65RX8YCMQ3MIGNIHZ6AOX97XAZALYKTZ5BEXBZEV3EJ0LXeW1308",
  "3aRVCFKU0300027aRV4QCFKUAD5SaT40700008aRV4QCFKUAD5SaT46511801008aRV4QCFKUAD5SaT4651180",
  "1064aRV4QCFKU1T401034aRVCFKU2Y0dN019401004aRVCFKU2Y0dN019401005aRVCFKU2Y0dN02Y0dN41950",
  "10F060J40EI0B2G23G5263CK3DI3E2YM13131R224D522KEC43FK2KG422ID2224F8O32834L35731330637J3",
  "9538M33N3BO3AP36Q020420O2822L42752312602J72592M82N32OB2PA2Q6I22KC3ZK62605CjmWWjucyZkXm",
  "WWWXsWXmcWuWbgrWWWWWWWuWWamiWWkWWWWWWZmakWWWXciXuXmiuYrgL0YWWYaWWWWWWWWWXWmWWWWYWeWmWW",
  "WWWeWWWWWWWWWWWWWmWWWYWWWWWWWWWWWWXWWWWWWW00XWWXYWWWWWWWWWameWWaWXWaWgWWWWbbWWWWWaqeXW",
  "eeWWaWWXaeaXWbWYgWWeWmWWWmWW00amXWauYiXcWoWWWWoWWmYWeXWWWaWWWWmWeWWWWaWWcWmyWWZXmWdWWW",
  "WZaWWWmaeWWW00y//zv/////////o/d//t/z/p/X////rrn////sdlz/ll//qX/zplpz/r/vh//l+l//+///V0",
  "00H709ABCDE"]
@[expose] def ext_kissat_shrink_block : List (SigEntry × Nat) :=
  [(("kissat_shrink_lower_literal", [i64, i32, i32], [.bool]), 192),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_and_minimize_impl : armIsa.Hints := _decH #[
  "ZT2V1T190719090C0C1F1Q1N51010U0859093310000U282505340715050C000U090G081808311X008080X0",
  "0808010909090808050808290908410609082E09082309061509060101080G190G31010819010C060G0615",
  "71050G0821080G010G452309010C18290909200118230303230701030C402405030C190T09190E190TO000",
  "0000034S6V8T03000124S8T0200026MNKQIF8T4S6V06000068T4SIFMNKQ6V1U6010156V4S8TIFKQ0500006",
  "MNKQIF8T4S6V1X0601008MNXA3KQIF8T4S6VX2X020U82200AXGUMNKQIF8T4S6VX2X0XA3XF00Ae00057XGUM",
  "NKQIF8T4S6V1X07010C54S6VIF8TKQ1E5010056V4S8TIFKQ2E9502035IFKQ4SZDE8T0500018ZF36VZJ5ZDE",
  "4SIF8TKQ19801049ZF36VZJ5ZDE4SIF8TKQZT90900027ZDE4S6VZF3IF8TKQ11701007ZDE4S6VZF3IF8TKQ1",
  "17010634SZDE8T0300015KQIF4SZDE8T0500005IFKQ4SZDE8T291502025KQIF4SZDE8T15501017bI0KQIFZ",
  "DEb954S8T11711007b95bK1KQIF4SZDE8T0700026bK1KQIF4SZDE8T25360201020E20aXXWXsWWuuZZWWZiW",
  "WWmWgrgWWWXWuYWWaaWuWuWiWWWWWWWuWWWXXvmYyxWZbgmWmL0aWYWWeeWWXWeXWWWWWXYWeWWWYWWmXWWmWm",
  "aWYWaWWmYWWeWaWWWaWWWWWa00YWWaYWXWWaaWWemaWqWWWWqnWaWmbXXWeWoWeWgYmXeYmWgXeWaWYWWWYWWW",
  "YmY00aWWoWWkeXvWWXaWWWWYWWWWWWWWeWWWWWWeWeWaWWeWWWWeWWaWWimWceWXWWWWW00d///u//tx/z//tn",
  "//k/p+Z///+Yylt+/rzz/d+h/l/ew/ydul/Zzdlt/x///v///u/xV0000809ABCDE1"]
@[expose] def ext_kissat_shrink_and_minimize_impl : List (SigEntry × Nat) :=
  [(("kissat_sort_deduced_clause", [i64], []), 16),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0),
   (("kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool]), 400),
   (("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 160)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_minimize_mark,
    hint_kissat_sort_deduced_clause, hint_kissat_minimize_literal,
    hint_kissat_shrink_lower_literal, hint_kissat_shrink_block,
    hint_kissat_shrink_and_minimize_impl]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize
