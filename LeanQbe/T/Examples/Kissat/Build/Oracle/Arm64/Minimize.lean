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
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X10))]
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
  (.slot 15 .w64), (.slot 13 .w64)]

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
  "I400102131404051607140820200009090505200000002391C3G50340001X46coaYb10XWW00mqW80YWWWW0",
  "0Z///++t/F00000"]
@[expose] def ext_kissat_minimize_mark : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_deduced_clause : armIsa.Hints := _decH #[
  "cO2A1B0C08131D0C10191909255111012108050C0409082405040E0F070G09020H0H060G190979010G0839",
  "080B0B090G1505040404243B0B340404243B0B340404243B0B35050525340401050G083505052534040108",
  "064405040501080G150504040E2E3B0B0H0H54040E2E3B0B0H0H54040E2E3B0B0H0H550504243E0E0B0B21",
  "050G18350504243E0E0B0B2108180I180B080B04080408085H0H0J2K2J0J0L2L022K0L0H01050E0808386H",
  "010E08186E0105080C010G1501050E4E4E4509010G084109083H0H092E0G09210105250C5G04210100200C",
  "3B08S000000035H08B6AEDC3254502305H08B6AEDC33549503325H0EDC36AXIF0500029XHE6AEDH0XIFXOH",
  "C38BXF50900009XIFH08BXF5XHEXOH6AEDC319901009XIFH08BXF5XHEXOH6AEDC311901058XIFXHEXOH6AC",
  "3YG9EDH00800008XHE6AYG9EDH0XIFXOHC311801008XHE6AYG9EDH0XIFXOHC3118010466AC3YG9EDH0XIF0",
  "600008XIFXHEXOH6AC3YG9EDH02158020256AC3YG9EDH0115010056AC3YG9EDH0115010056AC3YG9EDH011",
  "501045H0EDC36AXIF1M501017H0EDC36AeDIeBMXIF1970101AeL4eIBH0C3eE96AeDIeBMXIFED315EA0300A",
  "eIBeL4H0EDC3eE96AeDIeBMXIF315EA0304AfN5eE9eL46AeDIeBMXIFH0C3ED1EA0100BfN5eL4eIBH0C3eE9",
  "6AeDIeBMXIFED21EB02029eE9eL46AeDIeBMXIFC3H0ED0900009eE9eL46AeDIeBMXIFH0C3ED215902028eL",
  "46AeDIeBMXIFC3H0ED19801008eL46AeDIeBMXIFC3H0ED19801053EDC36A1B301005EDC36AhIBhLH195G10",
  "06EDC36AhIBhLHhQE39156XG3208cB6Q6J6J6J6S6XI51051cXnmiZZWuuWkWW+ldmWWWdmWZuWWWvnscWWWWW",
  "cXxZWWiZsdiZsdiZsdiZsWWWZWWdiiWWznuznuznuzmWWXmWgrgWWWWWWWusigne50YWeWYWWWaWWWWWWWWWWW",
  "WeWWaWWYeWWWWWXWYYYWWWWaeWWWWWWWWWWWWWWWWWmWWeWWWeWWWWWWWWWWWWWWmXWWWWWaaeWaWWWWWWW00X",
  "WaWXWeWYWWaWYmWWWWXYaWXYWWnaWWWWWamXXXWWWWYaWWWWWWWWWWWWWWWWaeWYaWWWbWWWWWWWWWWWWXWeWq",
  "WWWWoYbWYWWWWWaYG0YWymaXvWkeWWWeYXWmWmWYmWXeWWWeypoWWWWWYevvWYanppanppanppanpoWXXWWZda",
  "WmiyuiyuiyuiymiWmYWWWeWnWaWWkWdWWW00Zy/t/z/l/x//p/ul////yxn/zu/+zsWd///ombzy////xp////",
  "////////////td/xp///m////////////z/d+Z///+hxqlvZ////neV000010"]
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
  "aB6H1F191S1J1U1I1X01N0B0849092E0E0E0E2401089D0G340E2E0E1607000G37070M0430071K000E0C340",
  "C040E0C0E070E0E2T2A0A06711L060L08290613031708070809092E0B1D090D30083B1606370C0G1303710",
  "30G083108200601290909090G31290909090T08060G1101052303030335230303033523030303312505050",
  "509010G1831250505050908M001900100GRBRX88M5O4QCFKUAH65OX07X9EXAQNMIGSIJ19GXW0100FRX88M6",
  "5KUCFAH4Q5OQNMIGSIJOX07X9EXA241FeW020275O4QCFKUAH65RX83N3070340E5O4QCFKUAH65RX8OX07X9E",
  "XAQNMIGSIJ5B9KVMEe05808XJ95O4QCFKUAH65RX81V80110GXJ95O4QCFKUAH65RX8XIBOX07X9EXAQNMIGSI",
  "J2V0GXW0210JXJ95O4QCFKUAH65RX8XIBOX07X9EXAQNMIGSIJXKKXLVXND10JaXW0108KXJ9Y8V5O4QCFKUAH",
  "65RX8XIBOX07X9EXAYKKYCMQNMIGSIJYH02D4KmYW2225GY8V5O4QCFKUAH65RX8YCMOX07X9EXAQNMIGSIJ3B",
  "9DGXW13008Y8V5O4QCFKUAH65RX81E81100KZ6TY8V5O4QCFKUAH65RX8OX07X9EXAZAAYKKYCMQNMIGSIJZ54",
  "4BED0KmXW3482OZCBZDEY8V5O4QCFKUAH65RX8Z6TOX07X9EXAZAAYKKYCMQNMIGSIJZ54ZF0ZED11OcWbW411",
  "1LY8V5O4QCFKUAH65RX8Z6TOX07X9EXAZAAYKKYCMQNMIGSIJZ54ZF03BEDLXmXe130A3aRNCFKU0300027aRN",
  "4QCFKUAH5OaT007Y00008aRN4QCFKUAH5OaT065118Y01008aRN4QCFKUAH5OaT065118Y01054aRN4QCFKU1T",
  "401034aRNCFKU2Y0dN019401004aRNCFKU2Y0dN019401005aRNCFKU2Y0dN02Y0dN41950109060J40FI0B2J",
  "63CK3D23F5ZR225DA43E525F7222E8O33K32835L31639M38N3AJ3BO36P377304343022342M2K32822L5261",
  "2M92N82JA2OB2P6277240N22KC9X06a36YM6E6O6A6A6A6J6XsWWXtWxmjucWWWWcuWcWuZWWrgqWWWWWWWcWW",
  "YeiWXuWiWWWZmakWWWXciXuXmiuYrgL0eWWemWWWWWWWWWaYWWWWWeXWYWWWWWeWWWmWWWWWWWWWWaWWYWWWWW",
  "WWWWWWWXWWWWWWW00aWWaeWWWWWWWWWoXWWWmWaWmXeWWWXbWWWeWWXbaXWnWWYWWXaeaXWbWYgWWeWmWWWmWW",
  "00oWaWpWfmauYeWWWYeWYWeXWaWWWmWWWWWWYWWWWaWWuWyWWZXmWdWWWWZaWWWmaeWWW00Zp//td////////+",
  "hy//+//t+lyd///zrn//d//zntz+z//x//zplpz/r/vh//l+l//+///V000G909ABCDE1F"]
@[expose] def ext_kissat_shrink_block : List (SigEntry × Nat) :=
  [(("kissat_shrink_lower_literal", [i64, i32, i32], [.bool]), 192),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_and_minimize_impl : armIsa.Hints := _decH #[
  "aC2U1Q190719090C0C1F1V1N51010T0859093310000T082909090D110744040C0001082404040D1E07290G",
  "081808311S08080S0808010909090808050808290908410609082E09082309061509060101080G190G3101",
  "0819010C060G061571050G0821080G010G452309010C18290909200308290909290713082505052507150C",
  "402401050C190Q09190E190QO0000000034X06U8Q03000124X08Q0200026KVIF8QMN4X06U06000068Q4X0I",
  "FKVMN6U1T6010156U4X08QIFKV0500006KVIF8QMN4X06U1S601008KVIF8QMN4X06UX2SXA320T8a02008KVI",
  "F8QMN4X06UX2SXA33D058a03077YDTKVIF8QMN4X06U1S7010C54X06UIF8QKV1E5010056U4X08QIFKV2E950",
  "2035IFKVZQE4X08Q0500018ZS36Ua05ZQE4X0IF8QKV19801049ZS36Ua05ZQE4X0IF8QKVaA90900027ZQE4X",
  "06UZS3IF8QKV11701007ZQE4X06UZS3IF8QKV117010634X0ZQE8Q0300015KVIFZQE4X08Q0500005IFKVZQE",
  "4X08Q291502025KVIFZQE4X08Q11501016bM1KVIFZQE4X08Q13601007bM1KVIFZQE4X08QbV0157Y01046cN",
  "3KVIFZQE4X08Q21560201020120XWeeWjmWiiWccXnmWXsWWWeWbgrWWWWmiXWWYYWiWiWcWWWWWWWiWWWXXmX",
  "WmuYyxWZbgmWmL0YWXWWWmWaaWWWmaWmWWWWWnWaWWWXWWeWmWeWeYWXWYWWeXWeWaWWWYWWWaWWWWWa00mWXX",
  "WWmmWeWYYWWaeYWgWWWWgemYWeYmmmaWfWaWbXeWqXeWbWqaWYWYWXWWWYWWWYmY00XWWamWdaWZoWymWWoWWW",
  "WXWWWWWWWWaWWWWWWaWaWYWWaWWWWaWWYWimWWceWceWXWWWWW00X///+d/zz/+k//l/xu//tlv/X////Xkdx/",
  "lw++/p/b/t/qjl+Zyd/n+pt/vlx/z///v///u/xV0000809ABCDE1"]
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
