module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rdi, Reg64.r13, Reg64.rax, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r15,
  Reg64.rsi, Reg64.rdx, Reg64.r8, Reg64.rcx, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbp), (.gpr Reg64.r12), (.flag CondCode.nz), (.gpr Reg64.rdx), (.flag CondCode.c),
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.r15), (.gpr Reg64.rdi), (.flag CondCode.nc),
  (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r13), (.gpr Reg64.rsi), (.flag CondCode.z),
  (.gpr Reg64.r9), (.gpr Reg64.r8), (.slot 0 .w64), (.slot 2 .w64), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 1 .w64), (.slot 3 .w64)]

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

@[expose] def _rLoc (cs : List Char) : Option (Loc x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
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

@[expose] def _rEntry (cs : List Char) : Entry x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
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

@[expose] def hint_kissat_rescale_scores_impl : x64Isa.Hints := _decH #[
  "H2011024304050604270405121819481A0440000000034B8160153010034B81602563020254BL7OC81601A",
  "5010202001M20230iWWWeWu50mWWWWXWW00eWYWeWmWG0aWWWWWe00/d/x/j+h+V00006456207"]
@[expose] def ext_kissat_rescale_scores_impl : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_rescale_scores : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_rescale_scores : List (SigEntry × Nat) :=
  [(("kissat_rescale_scores_impl", [i64], []), 96)]

@[expose] def hint_kissat_bump_variable : x64Isa.Hints := _decH #[
  "Y92C29102D1509080D05060E0903090808080D0D0D06061302060606030D080D08060503060D0609060309",
  "060306050603060B5205091F1008260629043211021G0G330319390642162950000000146C5C4AB01B4210",
  "324AY1B02000564AY1BYA06C5CY8F166G11084AY1BYA06C5CY8FYB8YP1168G11304028041XV2003120030c",
  "WcuypmYkZcgWuWWWWWWaWWWXj60YWWXWWWWWWWWWWYWWWWWWWWWWWWW00XWWWmXXWWemqWWnWWWWWWWWWaqWW8",
  "0ZWYiaXqWYWYWWWWWWeWWZWWWWW00Zz//+/zz//k+d/+z//zol/s//otd/F0000545620"]
@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

@[expose] def hint_kissat_bump_score_increment : x64Isa.Hints := _decH #[
  "225191000000022230102210010X00G000+V00010"]
@[expose] def ext_kissat_bump_score_increment : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

@[expose] def hint_kissat_reassign_queue_stamps : x64Isa.Hints := _decH #[
  "F261F1G1534040335050D032504250530000000048FAG6648335D40300448AG66D30400000YibWsWYL0XWW",
  "WfW00mWWam00aWWWWW00/+///o/V00000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : x64Isa.Hints := _decH #[
  "XL350A092E16131110322E2G0G041D0D042D0D3D0D3G1F0G092F1F092G1G0G0945090515060D0F15340403",
  "35050G03150425054E2505800000002848I18AK05AG375E608G004A48I18AK05AG375E6XHGXJF0AuG00184",
  "8I18AK05AG375E608G001448I18AK0040001448I18AK00400017YDDYEFYC648I18AK0335G70300748I18AK",
  "0YEFYC6YH3070001020480onvcYWsWYWmfcWmiYcWsfncWmuuzgp10aWWmWWfWWYWWWWWWWWWWWWeWYYWWW00Y",
  "WWeWWamWXWWmWXWWmWWWWaaXXWWa80eYWWWWWWWWYWWaWYWWWmYWWWWaWW00//x//l//o//z/+//z/+/////mt",
  "zz//pF00003456"]
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : x64Isa.Hints := _decH #[
  "P580F09550504251604280804281406054F0F04281925080F096000000004406A5D8G38F3403017406A5DE",
  "3DFC88G15701015406A5D8GE3265502018406A5D8GE3N5O6DF18801018X66406A5D8GXAFE3X75188X01010",
  "40490510XmucWucWuc00YWWYWmYW00YWaXWWXWeXW40meYWeYWeY00Zv/tz/dz/dz/J0000245"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : x64Isa.Hints := _decH #[
  "dD2415041D1G161F04290102110F0009025606042613042F0F04281403064303042F19260F000902020A02",
  "1623045606042316042F0F042F1406034808042F1923000809010240000421110C2100010304250B033403",
  "0302A30D090433043D0D0D7D0D0D7D0D0D7D0D0D430D09043D0D0D4304030303230302084D030004310303",
  "2C0D6103032C0D6103032C0D6103032C0D300309043103032C0D3004286363636305030914630504090238",
  "08042F3F0F080F3808042F3F0F080F3808042F3F0F080F3808042F3F0F080F030809043808042F3F0F080F",
  "0304310F12002308044D04096363636305030914630504XH000000044DGBD855A04000045ADGBD85114010",
  "15P15ABD85DG3F0C503028P15ABD85DGX0CV0UF16801016P15ABD85DGX0C286602019P15ABD85DGX0CX96X",
  "A3V018901019P15AXO8BD85DGXS3X0CXP61F9Y01053DGBD8511301014DGBD85YE10400004BD85DGYE1308A",
  "403017BD85DGYMAYL8YK0YE113701015DGYE1BD85YMA263502018DGYE1BD85YMAYV3Z06YL81F801018DGYE",
  "1ZE6BD85ZI8YMAZF31F8X01045F6HF5ADG4817501007BD85DGF6HF5A482C370200ABD85DGF6HF5A48a33a6",
  "0a2C11Ae01026aQHaPBaO5aM75ADG36F86030045ADGaR6aPB0400029aR6aSFaM7aT85AaO5aQHaPBDG09000",
  "09aQHaPBaO5aR6aSFaM7aT85ADG13901009aQHaPBaO5aR6aSFaM7aT85ADG13901039aSFaR6aM7aT8aQHaPB",
  "aO55ADG0900009aR6aSFaM7aT85AaO5aQHaPBDG13901009aR6aSFaM7aT85AaO5aQHaPBDG13901057aQHaPB",
  "aO5aM75ADGaT826F702019aSFaR6aM7aT85AaO5aQHaPBDG0900009aSFaR6aM7aT8aQHaPBaO55ADG2039020",
  "19aSFaR6aM7aT85AaO5aQHaPBDG10901009aSFaR6aM7aT85AaO5aQHaPBDG109010535ADGaR6153010035AD",
  "GaR6153010035ADGaR615301043F65ADG0300005BD85DG5AF613501005BD85DG5AF613501027BD85DG5AhK",
  "3F6hN81F7Y01017BD85DG5AhK3F6i781F7Y01017BD85DG5AhK3F6iN81F7Y01017BD85DG5AhK3F6j781F7Y0",
  "1037BD85DG5AjO3F6jR81F7Y010235ADGF60300003F65ADG1D301006F6kEF5AkADkD1DG15601006F65ADGk",
  "ADkD1kF506000335ADGF6153010035ADGF6153010035ADGF6153010202048c723090X+WWlv/dy/WWvmiWuW",
  "ZcXmWWvmkXpWyZcXuciZWWX+WWlv/dy/WWkccWXuuzuuzuuzuuuWWuXmW+cWXyk+dlZtnmWcWXgrhWWYWZXmiW",
  "WXmucWucWucWiWWWWuiZWiZWiZWWWcbg40XWWemWWWWWWWeWaWmWmWWmXWWWaWWWeWWWmWWXWWXWWemWWWWWWW",
  "aWWWaWWWWWWWWWWWWWXWWWWeWWaWWWWWWWWWWYWaWWWWaaWeWWaWeWWWYWWYWmYWWWWeoWWXWWXWeXWamWWWW0",
  "0mWaeWWWWWWYaWYWeWeWWeWqWWYWWWaWWWeWWWmXemWaeWWWWWWWYWWWYmWWWWWWWWWWWWWmWeWaWWYmWWWWWW",
  "WWWXWYmWWWYYWaWWYWaYWaXWWXWeXWaWaafWYWmWWmaWmYeYemWH0gWaYmgXebWWemaWeWrYWmYbemagnWerYW",
  "ngaXWWWgWaYmgXebWWcYYWeueiueiueiueeWWeamWYYWeacYZXXmmmWYWeWWXWmWWfWmaWWWmeYWeYWeYWaWWW",
  "WeaXWaXWaXWWWWWW00X+l/td//////xp/x/l/d//l+Z//x///t///l//+/ykl/td///////v///ul/////////",
  "///+l/l/p//ul/////////y/ul///xxlp//x/pv/tz/dz/dz/t/tti/x+/p+/p+/xdxkbg500016456207"]
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : x64Isa.Hints := _decH #[
  "e342111G151613181B101C221502052215050E2205373D02041E1403150405340609250505042512120505",
  "0504322E0406420506193D090D0609250829063606060405043205042E05040405040F4504070504221505",
  "14162505040415042215040605172E523C0C040B04420B0419062D0509080D03050E090G090808080D0D0D",
  "05051G020505050D080G080G05030D05080509050D09050D0503050D05054203090D060F16061904321302",
  "1G0G33031939064216290B040B040B0408190992350504060442060403091E0D080G0B321E1G0G041G0G04",
  "2G0G2G0G1C1G0C092G0G092C1G0G09230903130D0F0C0334040833030G08030423033E0604150506040604",
  "0604X00000000144AO0KIA1040001BEJO0GK4AA1MBCGCHILQCKI0B0000B4AO0KIA1EJGKMBCGCHILQC0B000",
  "2A4AA1MBO0CHEJGKQCILKI0A0000AEJO0GK4AA1MBCHILQCKI0A0006E4AA1MBO0CGCHEJGKQCXR3XV5XVMILK",
  "I17E010074AQCMBO0A1KIXR3070002F4AA1MBO0CGCHEJGKQCXR3XVMILKIY27Y4615F0101E4AA1MBO0CGCHE",
  "JGKQCXR3XVMILKIY270E0000FEJO0GKXR34AXVMY27A1MBCGCHQCILKIYF50F000AGEJO0GKXR34AXVMY27ZCD",
  "A1MBCGCHZK8QCILKI15Ga010B44AO0KIA104000144AO0KIA104000064AQCMBO0A1KI156010444AO0KIA104",
  "0001000000114A01000054AbM7KIO0A11B5010694AbM7KIO0A1c0Bc4Cc3CcH6159a010374AbM7KIO0A1c0B",
  "e65070005C4AbM7KIO0A1c0Be6MeC8eCHc4Cc3CeBD16CXW0110F4AbM7KIO0A1c0Be6MeC8eCHc4Cc3CeBDeD",
  "FeP5ePL16FXW01195bM74AKIO0A10500015bM74AKIO0A11650107D4AbM7KIO0A1g86gTHgC5gUBgB5gS8gN3",
  "gRD0Dm0004F4AbM7KIO0A1g86gTHgC5gUBgB5gS8gN3gRDhMChOG0Fum0001D4AbM7KIO0A1g86gTHgC5gUBgB",
  "5gS8gN3gRD0Dm000194AbM7KIO0A1g86gTHgC5gUB0900019bM74AKIO0A1g86gTHgC5gUB090001CiFFiGCiE",
  "DbM74AKIO0A1g86gTHgC5gUB383GC0300CbM74AKIO0A1g86gTHgC5gUBiGCiEDiI80C000M020417230AD832",
  "131934B353722A0XN43332A09228472215XH2281aU2232Y1230B022B00230B022B0323338230BE2319Z322",
  "92K230AJ22C0622C0XH2280XD22901eM51eWycWXiWWYWZWecWcWqcXmaaeyXWW+WZX/yWWWWWWWiWjnvdWaya",
  "mWmWWWWWWeWWWXnWdmWulpYXWuYWcWaecWWxWWWiWyWZmmuWkaWxWZZmWmiXmXnWWWZtcYXmYXngrgJ0mmmWmW",
  "WmWWoWWWWWWWWWWWWWYWXYWWWmWeWWWWeeYYXWWWYWWWWWWWWWYWWWWWWWWWWWWWaWYWWWWWWYXWeWWWWmWeWX",
  "WeWmWmWYWYYWmeWYeeaYaXWaeWWWWWWWWaWmaaWWW00eeeWfWWeWWfWWaWeWWmWmWWWXXWnWYefWamYWWaaXXW",
  "oWWXWYYWWnXeWnWWWWWWWWWfeWYYeXaWmaWWXWmbWXWWemaWWoamfWfWXWXXWeaWXaaYXYWmYaWWfXeWWmYWeY",
  "WWWW40aYWWWWWWWXWWYWYWWYWmWWWaWWWWWXWWWWWWWWWWcWaueZeWaWWWWWWWmWWcWWWWWWWWWeWWWeWWWWYW",
  "WWWWWXWWWWWaWXuYWucWWXWWWmWWaWmWWWWWXpWWWWWWWWWW00/ddd/b//l//b//t/l/+/+////yb+z/vlb/o/",
  "x//ttyy+h//z/xx/+zyl+z//xa//j//bklxvlyt+/t/dz+/r/z//k/p/+ho/b/b/z/yz/dt/zttxzx+/xtt/jz",
  "l/k/x/lx////N00076456207"]
@[expose] def ext_kissat_bump_analyzed : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 96),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_sort_bump_queue", [i64, i64], []), 56)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_rescale_scores_impl,
    hint_kissat_rescale_scores, hint_kissat_bump_variable, hint_kissat_bump_score_increment,
    hint_kissat_reassign_queue_stamps, hint_kissat_move_to_front, hint_kissat_bump_queue_sift,
    hint_kissat_sort_bump_queue, hint_kissat_bump_analyzed]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump
