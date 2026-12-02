module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X2))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.flag LeanQbe.T.Arm64.ArmCond.le), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.slot 3 .w64), (.slot 1 .w64), (.slot 0 .w64),
  (.slot 2 .w64)]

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

@[expose] def hint_kissat_analyze_failed_literal : armIsa.Hints := _decH #[
  "g1201102031111040504061718193A210211021B1C1D1E1F21032101041G0H3I0I040H010J0J0251030101",
  "062G02040H1G03040H0G0H0K040H21010K040H000G0J010201010H110L31010H14010M2124030301040106",
  "04062G021G030G2101310211030121010K31730J2G04040611022303010H2N3431031201040J0H3I0M0I04",
  "0H010O0O5402010H030404062P02010H1J03010H0J0H0K010H24040K010H010301010624021403040H0K21",
  "010K530K200G0J010201010H110L34040H11040M162Q100G0J010234040H11040M723G240R03010H04040J",
  "0L0J000L0J1002080B0C0I0O00054J120J020J0J03220J0J4J0J0J0J2J042404010H010H010H010H010311",
  "031103140214020414021G1J03040J03040G0J0J030J0G040G0L04000L0J04030J040G100H0B0C01020J04",
  "0111011101100G0J010201010H110L34040H11040MX1001S00106B4SK7X9DG560XDFX5BM8XBEO9X7C2K4B8",
  "203D4SK7X9DG560XDFX5BM8XBEO9X7CXTIY3J2K4DYW820A4Z60Z8JZ7G4S14401014Z60Z8JZ7G4S0400025Z",
  "60Z8JZ7G4SZH4050006D4SK7X9DG560XDFX5BM8XBEO9X7Ca44a741KDYW810454SK7X9DG5602NT5820014S0",
  "1000054SK7X9DG5601N58100B4SK7X9DG560X5BX7CXDFM8XBEO95KNU1VB8501F4SK7X9DG560bAUX5BX7Cb8",
  "KXDFM8XBEO9b9NbCV2QGF8220F4SK7X9DG560bAUX5BX7Cb8KXDFM8XBEO9b9NbCV11F8104F4SK7X9DG560bA",
  "UbPQX5BX7Cb8KXDFM8bQGXBEO93NVTFaW8303Ec2N4SK7X9DG560bPQc3VXDFX5BM8XBEO9X7C3K4TEG300E4S",
  "c2NbPQc3VK7X9DG560X5BX7CXDFM8XBEO92KTEY0204Jc2Nc4T4SK7X9DG560bAUbPQc3VXDFX5BM8XBEO9X7C",
  "cKIbQGcRO2K1JcWX020K4eT0eVJeUG4S11401014eT0eVJeUG4S0400025eT0eVJeUG4Sf8105000344SfMQK7",
  "X9D0400007fO0fQJfPGfMQ4SK7X9D11701018fO0fQJfPGfMQ4SK7X9DfT108000214S01000044SfMQK7X9D1",
  "140107D4SfMQK7X9DgF1gIGh8Ih9OgR4hA0h7Ch6Bh580DX0002C4SfMQK7X9DgF1gIGh8Ih9OgR4hA0h7Ch6B",
  "0CX000514S01000114S01000324SiR10200024kJ0kLJkKG4S11401014kJ0kLJkKG4S0400025kJ0kLJkKG4S",
  "kU1050007kC230002200O23009220002200bN2300122001q851ecWaWWYaaWWWaWWWWbYWenYWWWWWZZWgucW",
  "WYxWWeWWWculyWYXmWfmWaZWYWWWWWWWuWacWWWWiWWWeWuWWkWWyWnuiWWXWuXeWcWmucWmuWWxWWaZWYWWWW",
  "cWWWaWiWyWWyeurgqevwqXe50mYWaXWWWWWWWWWWWWWWWWWWWWeeeeWWWWWWmaeWWWWWXWWWWWaWmWWWeeXWYW",
  "mWWWWWWWXXWWWYWWmWmXWWWmWWWWWWWXYWWWWWWWWWWWWWWWWWWWeXWYWmWXWWeWeWmWWWWWWWWWWWWWWWWW00",
  "eXWYWmeWWWWWWWWWWWWeXYaeeaaaaWWWWWWeYaWWXXYWomWmWYWeXWWaaWmXWeaWWaWWWmmmnWXWWemfWoYafW",
  "XYXXaWWneaeXWWWWYYWWYYYegWWaWmXWeaWmWaeamfXYWeeXWYWWXYYWXWYG0YWWWWWWWWWWWWWXWWWWWWWWWW",
  "WWXWWWWWWWWfWWWWeWWeWWWWWmWWmWWXWWWWWWWWWeWWYWWWWaWWWWWeWWciuiWWyaWWWYeWWWYWWeYWWeWWWW",
  "WWXWWWWWWYWWWWWaWiZciWWWWWWWeWWW00//Zz/x+/l////yW+XaZa/lzxtllpppp/////llxt//zzx+e/+//u",
  "/lz//tn+/z/lt//t//++++y/y//c/b+hxpb/yxyjt/+zltlz////xx//xxulZ//n+/z/lt+l/plo/bzx/lWylx",
  "//zxx/z/wV0001812345678"]
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_update_smooth", [i64, i64], []), 80)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : armIsa.Hints := _decH #[
  "XV34021J1B0M0B1C101O18024G0G0H040H1503040H2I040H2B0L024G0G0G0H040H2I02040H1I03040H0H04",
  "0H25040H22000G0J010201010H110L34040H11040M90000000174S51I0GCAJM8KO1I701008AJ4SEBI0GC51",
  "M8KO2I48020624S51152010184S51XDBI0GCAJM8KO2548020A00000014YG0YIJYHG4S11401014YG0YIJYHG",
  "4S0400025YG0YIJYHG4SYR1050002ZI2300022000miWeWWWmZWWWeWuWcWaWuWeWiYrYH0XWaWeYWWaYWYWmX",
  "WXWWXWmWmXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeWYWWWeWWWaWWW00Z+dx/tz+/",
  "xy/ytb+h+h/s/d/b+h/l/lN00010"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176)]

@[expose] def hint_kissat_analyze_reason_side_literals : armIsa.Hints := _decH #[
  "bK2S021Q140M041V1U19171X01F0241010H0S0H1G030S0H2E0S0H240L024101010H0S0H2G020S0H1G030S0",
  "H0H0S0H2E0S0H230S0S020S0102010S0S020S0S0S031S02013S31020M131M0J0I0M0I22010L4S0S0S0H2S1",
  "2120S0S0S0H240214030H012S0S020S0104063G0L0G010601010S0000140L3S0S0S0H010H2B02010H1B030",
  "10H0H010H042S0S010H0C0H010L0S0M0S0S020S01010S0M112S0S0H0M1S0M0S0S02010S0M040S010S020S0",
  "S0H1S0L31010H1S010MN0000000184DHUFV9QL7J9NX0PF1E8010099Q4DD4HUFVL7J9NX0PF2ES902068FV9Q",
  "HU4DNX0J9L7PF1E8010194DXG4HUFV9QL7J9NX0PF2ES9020B4FV9QHU4D0400009NX09QJ9YGE4DHUFVL7PF0",
  "900009FV9QHU4DNX0J9YGEL7PF0900029NX09QJ9YGE4DHUFVL7PF0900009NX09QJ9YGE4DHUFVL7PF090006",
  "64DYGEFV9QHUZJJ060000BNX09QJ9YGE4DZJJZMIHUFVL7PF21CB0202DNX09QJ9YGE4DZJJZMIZTCHUFVZS1L",
  "7PF1SD0101CNX09QJ9YGE4DZJJZMIHUFVL7PFZTC0C0000DNX09QJ9YGE4DZJJZMIZTCHUFVL7PFa7S0D000AE",
  "NX09QJ9YGE4DZJJZMIZTCb4GHUFVL7bD0PF11Ee010D4FV9QHU4D0400014FV9QHU4D04000054DYGEFV9QHU1",
  "S501044FV9QHU4D0400014FV9QHU4D1S401014FV9QHU4D0400025FV9QHU4DdPS05000302010b1230002090",
  "1hP51aZWaWWWWWXWZWWWWWWWWiWWWmXmWkWWWXuWWiWacWYXmcWcWWWWzumWWWWWeXmWWaWiWZWYWiWaWcXgrY",
  "H0eXWaXXWWXWmaWWWWemnXWWaXWYWYWWmWeeYXWWfXWmemaWWmWWWWWWWXWaXWXWXWeWmWmWWmeWeWmWWWWW00",
  "aWmYWmmWWmeYmWmWaeemmWYeoXaXaWeWaaXWmWammeaeYWaeWYegWWaWmYWnWmWoamfWfWYeaWamfWaWWW40XW",
  "WWWaWWWWXWWWWWWWWaWWWWWmWcWuZWuWWaWWYWWWmYWWWWWWiuYWWWWWWWmWWWWaWXWWWaWWWYWWWW00ln+/x+",
  "+/p+/lw/+//tlkkl/vkhytyt/l/ptyk//s+/ltlx/tk/xlh/xt+/x+z+l+ho/b/b/xlp/o/b/t//lN00019123",
  "45678A"]
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_analyze_core : armIsa.Hints := _decH #[
  "a82U1V1S170731046G021Q1303030S031303030S030S031S0311021102011102141G03010G0301040G0G03",
  "0G0401040L010J0L0G01030G01041J0H000B0S020G010S000L5G0G3G020J01040S0M1S031S031S0203101G",
  "0J0S020S0S0H110L34040H11040M0S030S0S0S020S010M0S02010S0M010103010S010S020S03030S010M01",
  "0L3S1S0H1S030S0SG001S0010084D8VAX1HX2D7IX3PX46U1Q8010834D6U8V03000444D6U8VXCS04000214D",
  "1Q1010044DYT06U8V314S4030224DZGQ0200011ZJQ0100022ZJQ4D0200015ZR0ZUJZTGZJQ4D11501015ZR0",
  "ZUJZTGZJQ4D0500026ZR0ZUJZTGZJQ4Da710600029SQ4D8VAX1HX2D7IX3PX46U0900019SQ4DIX3PX4HX2D7",
  "8VAX16U0900019SQ4DIX3PX4HX2D78VAX16U0900019SQ4D8VAX1HX2D7IX3PX46U09000902010L832B30C31",
  "9330ZS2020XU229152290822925220222200O22932YL51XE51ekWWWWWWWWWWWWaZWYWWgWYWWWWyuWWWWmWW",
  "WWqeXYaWWWWWW/poL0YWYWWWWXWeWWWWWWWeXWYWWWWWWWWaWWWWWWWWWWWWWWWWWWaWWWWWWW00XWXWWWemqa",
  "WWWeYWmaWmXWeaWYeeYYWWWmWWWWWWWWXWaenXYqoqYWWW00caWWWWaWWWWWWWXWWWWWWWWWWakeWWWWWWWaWW",
  "WWWWWWWWWWWWW00lz/z///c+dt+ptlx+/n+/z/lt/xllxvZ/+//mZuamipz/tkzzucudx///V0004512345"]
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 272),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 464),
   (("kissat_shrink_and_minimize_impl", [i64], []), 480),
   (("kissat_analyze_reason_side_literals", [i64], []), 112),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_learn_clause", [i64, i64], [i64]), 1072),
   (("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 192),
   (("kissat_analyze_failed_literal", [i64], [i64]), 256)]

@[expose] def hint_kissat_analyze : armIsa.Hints := _decH #[
  "4210311031001S00101A23000H000Y4000/xN00010"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1152),
   (("kissat_decision_rate_update", [i64], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 176),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_update_smooth", [i64, i64], []), 80),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 272),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 464),
   (("kissat_shrink_and_minimize_impl", [i64], []), 480),
   (("kissat_learn_clause", [i64, i64], [i64]), 1072),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_decision_rate_update", [i64], []), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
