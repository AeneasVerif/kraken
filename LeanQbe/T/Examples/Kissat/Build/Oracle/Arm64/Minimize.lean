module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X13)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X15)),
  (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X10))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.slot 5 .w64), (.slot 2 .w64), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 6 .w64), (.slot 4 .w64), (.slot 3 .w64), (.slot 12 .w64),
  (.slot 13 .w64)]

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
  "cB2A1B0C08111D0C15191909205919092908000C040308240004040E070F09020G0G060F06190979030F08",
  "39080B0B090F0F300000203B0B300000203B0B300000203B0B300000203B0B03000F08300000203B0B0308",
  "064B0H0B0003080F300004243B0B0G0G500004243B0B0G0G500004243B0B0G0G500004243B0B0G0G23000F",
  "18300004243B0B0G0G2308180I180G080G03080338082B0B0J2K2J0J0L2L022K0L0B000H04086B00040818",
  "6B0004080C000F084040404009000F084009083B0B092G1F04250500200C4308S0000000356AH58BEDC120",
  "4502305H58B6AEDC13043503325H5EDC16AXIE0500029XH46AEDH5XIEXOGC18BXF009000096AXIEH58BXF0",
  "XH4XOGEDC1199010096AXIEH58BXF0XH4XOGEDC113901068XIEXH4XOG6AC1YH9EDH50800008XH46AYH9EDH",
  "5XIEXOGC113801008XH46AYH9EDH5XIEXOGC1138010566AC1YH9EDH5XIE0600008XIEXH4XOG6AC1YH9EDH5",
  "2308020256AC1YH9EDH5135010056AC1YH9EDH5135010056AC1YH9EDH513501045H5EDC16AXIE1M501017H",
  "5EDC16AeFIeDMXIE1970101AH5EDC1eN3eKGeG96AeFIeDMXIE30H4A0300DeO0eQ4ePHeN3eKGH5C1eG96AeF",
  "IeDMXIEED0D0002AePHeG9eN36AeFIeDMXIEH5C1ED14A0100BePHeN3eKGH5C1eG96AeFIeDMXIEED204B020",
  "29eG9eN36AeFIeDMXIEC1H5ED0900009eG9eN36AeFIeDMXIEH5C1ED204902028eN36AeFIeDMXIEC1H5ED19",
  "801008eN36AeFIeDMXIEC1H5ED19801063C1ED6A13301006C1hOGED6AhG3hJB196X21006EDC16AhG3hJBhP",
  "906G0002hO51051XpXnmccWZmWdpvyyWWWdmWZuWXpZiiWWWWWiZscWWudikudikudikudiiWWcWWkuuWXxZnx",
  "ZnxZnxZWWWiWYrgmWWWWWWWusigne50mWeWYWWWWWWWWWWWWaeWWaWWWWWWWXaWaaaWWWWemWWWWWWWWWWWWWW",
  "WWXWWWmWWWmWWWWWWWWWWWWWWaWeWWWWWaaeWaWWWWWWW00eWaWXWWXWWqWWWWWbYaWXYWWmWWWWWoWYYYWWWW",
  "aeWWWWWWWWWWWWWWWWemWaeWWWgWWWWWWWWWWWWXeYWbWWWWYoYbWYWWWWWaYG0nWymZoWWWYWmeaWWmWYmWXe",
  "WWnvdaWWWWWanpoWafZdcfZdcfZdcfZdaWYYWWckeXWvvmvvmvvmvvWZWaWmWWYWWnWaWWkWdWWW00/d/t/z//",
  "y/+Z/////mxn/zu/+yWl//+xWhxv////td////////////////kl/td///X////////////zlv/m////uhxqlv",
  "Z////neV000010"]
@[expose] def ext_kissat_sort_deduced_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_minimize_literal : armIsa.Hints := _decH #[
  "a35N01010219071O2907191B1P1Q10190908150C290C191R151S0S0S263T050505053U0005022107160104",
  "0C310C01090C09070709090C07160909060V0E080U090U0004210101022907071505161615070908082907",
  "0V020902680707160909060V0E080U0101010229070715051616150709080829070902683816110F190909",
  "010V0F9001900103C4X0TQVX19N7X2HONX3PBPX4RPEX5A10CYW000524X0TQ1E20100F4X0TQVX1XGX69N7X2",
  "HONX3PBPX4XKSXERRPXCX7EX53EV1F0300F4X0TQVX1XGX69N7X2HONX3PBPX4XKSXERRPXCX7EX53EV1F0307",
  "NXOE4X0TQXPVXRTVX1XGX69N7X2HONX3PBPX4XKSXERRPXCX7EX5XV5YE4Y40Y3UYJ10NdeWW000BJXOE4X0TQ",
  "XRTVX1XGX69N7X2HONX3PBPX4XKSXERRPZF1XCX7EX5XPV0JXWW000GJXOE4X0TQXPVXRTVX1XGX69N7X2HONX",
  "3PBPX4XKSXERRPXCX7EX5aV10JeWW00073c5E4X0TQ1V3010K020124232332362B23046231202355X243463",
  "32XV2240M2261B223252264422555222622263X82240G2261B22325226442255522632ZO5l///////////V",
  "YV5l///////////VYWWWWkyWiWWofWuWWWmWWWZtWWiWWofWucWWWeWWWWyXZWyWcYgmiaWbgqjY10XWWWnWWY",
  "WWWXaeWWWWWaWWWWWmWWWXaeWWWWWWYWWWamWWWWWWWWWWWXXYmWWWW00mWmemWXWXXWoYamgYWYWYmWWeWfXW",
  "oYamgYWWXWXeYfYXYeeWWeWWXWmmWWXWeG0uWWWWWceWaWWWWWWWWYWWWWXoWWaWWWWWWZoWXWWWWuiWXWimWu",
  "WWaWWWWWWW00Z+l+/k//z/yz+hxs/ex/xfw///l/az+hxs/ex//zqzlxixyxll//l//z+c///z/kV0007B0789",
  "ABC1DEF"]
@[expose] def ext_kissat_minimize_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_lower_literal : armIsa.Hints := _decH #[
  "543230316161001900102C4302316020G20oD000Xa0040Z/ztV00020"]
@[expose] def ext_kissat_shrink_lower_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 160),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_block : armIsa.Hints := _decH #[
  "aG6H1E1X01S1Q1V1M131I0G0849092B0B0B0B2401089D0F3J0B2B0B1607000F37070A0930071L00090C3J0",
  "C0J090C090709092N00000T0T480B0G3119060B09080B20060B1R0R170B0807080R0R2K0G103B090G06063",
  "70C0F08130371030F083108240601290909090F31290909090T08060F31250505053125050505312505050",
  "5312505050509010F1831250505050908K001900100GRGRX88A5O4UCEKVAH65QIMMGSIQO37X9EX01KGmW01",
  "00FRX88A65KVCEAH4U5OQIMMGSIQO37X9EX0241FeW020275O4UCEKVAH65RX83Q9470300E5O4UCEKVAH65RX",
  "8QIMMGSIQO37X9EX05GKL4AEaW05008XJK5O4UCEKVAH65RX81480100GXJK5O4UCEKVAH65RX8XIGQIMMGSIQ",
  "O37X9EX0240GmW0210JXJK5O4UCEKVAH65RX8XIGQIMMGSIQO37X9EX0XKLXL4XND10JmW0108KXIGXJKY845O",
  "4UCEKVAH65RX8YCAQIMMGSIQO37X9YKLEX0YH02FJKoWW4205KY845O4UCEKVAH65RX8YCAQIMMGSIQZ6NO37X",
  "9ZATYKLZ5JEX04GK0BKXeW1403NZBGZCKY845O65RX8YCA4UZ6NZATYKLZ5JZEBKVCEO37X9AHQIMMGSIQEX01",
  "1NYWe4111LY845O4UCEKVAH65RX8YCAQIMMGSIQZ6NO37X9ZATYKLZ5JEX0ZEB3GK0LXeW13083aRQCEKV0300",
  "027aRQ4UCEKVAH5OaT40700008aRQ4UCEKVAH5OaT46511801008aRQ4UCEKVAH5OaT46511801064aRQ4UCEK",
  "V1T401034aRQCEKV2Y0dN319401004aRQCEKV2Y0dN319401005aRQCEKV2Y0dN32Y0dN0195010B060H50DG0",
  "92E23D3423CIYM13131XE22JDGO32I34K35L33M30637H3AN39O3B338P36Q314020520O2I22K42L52M32602",
  "H72NA2O923B2P82Q6241I22IC3ZK62605CjmWWjucyZkXsWWWXsWXmcWuWbgrWWWWWWWuWWamiWWkWWWWWWZma",
  "kWWWXciXuXmiuYrgL0YWWYaWWWWWWWWWXWmWWWWYWeWmWWWWWeWWWWWWWWWWWWWWWWWYWWWWWWWWWWWWXWWWWW",
  "WW00XWWXYWWWWWWWWWameWWaWXWaWgWWWWbbWWWWWaqeXWeeWWaWWXaeaXWbWYgWWeWmWWWmWW00amXWauYiXc",
  "WoWWWWoWWmYWeXWWWaWWWWmWeWWWWaWWcWmyWWZXmWdWWWWZaWWWmaeWWW00y//zv/////////o/d//t/z/p/X",
  "////rrn////sdlz/ll//qX/zplpz/r/vh//l+l//+///V000EA0789ABC1DE"]
@[expose] def ext_kissat_shrink_block : List (SigEntry × Nat) :=
  [(("kissat_shrink_lower_literal", [i64, i32, i32], [.bool]), 192),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_and_minimize_impl : armIsa.Hints := _decH #[
  "ZT2N1U190719090C0C1E1S1X051010V0859093310000V282909310719090C000V090F081808311Q08080Q0",
  "808010909090808050808290908410609082B09082509061309060101080F190F31010819010C060F06117",
  "9010F0829080F010F452309010C18290909250418290909290704050C432001050C190U09190B190UO0000",
  "000034T6N8U03000124T8U0200026MX0KSIE8U4T6N06000068U4TIEMX0KS6N1V6010156N4T8UIEKS050000",
  "6MX0KSIE8U4T6N1Q601008MX0XA3KSIE8U4T6NX2Q20V82200AXGVMX0KSIE8U4T6NX2QXA3XF00Ae00057XGV",
  "MX0KSIE8U4T6N1Q7010C54T6NIE8UKS1B5010056N4T8UIEKS2B9502035IEKS4TZDB8U0500018ZF56NZJ3ZD",
  "B4TIE8UKS19801049ZF56NZJ3ZDB4TIE8UKSZT90900027ZDB4T6NZF5IE8UKS19701007ZDB4T6NZF5IE8UKS",
  "197010634TZDB8U0300015KSIE4TZDB8U0500005IEKS4TZDB8U291502025KSIE4TZDB8U11501017bI5KSIE",
  "ZDBb914T8U14711007b91bK4KSIE4TZDB8U0700026bK4KSIE4TZDB8U21560201020A20aXXWXsWWuuZZWWZi",
  "WWWmWgrgWWWXWuYWWaaWuWuWiWWWWWWWuWWWXXvmYyxWZbgmWmL0aWYWWeeWWXWeXWWWWWXYWeWWWYWWmXWWmW",
  "maWYWaWWmYWWeWaWWWaWWWWWa00YWWaYWXWWaaWWemaWqWWWWqnWaWmbXXWeWoWeWgYmXeYmWgXeWaWYWWWYWW",
  "WYmY00aWWoWWkeXvWWXaWWWWYWWWWWWWWeWWWWWWeWeWaWWeWWWWeWWaWWimWceWXWWWWW00d///u//tx/z//t",
  "n//k/p+Z///+Yylt+/rzz/d+h/l/ew/ydul/Zzdlt/x///v///u/xV000080789ABC1"]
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
