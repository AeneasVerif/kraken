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
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r15), (.gpr Reg64.rdi), (.flag CondCode.nc),
  (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r13), (.gpr Reg64.rsi), (.flag CondCode.z),
  (.gpr Reg64.r9), (.gpr Reg64.r8), (.slot 2 .w64), (.slot 5 .w64), (.slot 4 .w64),
  (.slot 1 .w64), (.slot 0 .w64), (.slot 3 .w64)]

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
  "Y92C29102D1609080D05060E0906090808080D03030D0D1602030606030D080D08060503060D0609060309",
  "060306050603060B5206091F1008250529043211021G0G330319390542152950000000146C5C4AB01B4210",
  "324AY1B02000564AY1BYA06C5CY8F156G11084AY1BYA06C5CY8FYB8YP1158G11304028041XV2003120030c",
  "WcuypmYkZcgWuWWWWWWaWWWXj60YWWXWWWWWWWWWWYWWWWWWWWWWWWW00XWWWmXXWWemqWWnWWWWWWWWWaqWW8",
  "0ZWYiaXqWYWYWWWWWWeWWZWWWWW00Zz//+/zz//k+d/+z//zol/s//otd/F0000545620"]
@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

@[expose] def hint_kissat_bump_score_increment : x64Isa.Hints := _decH #[
  "226191000000022230102210010X00G000+V00010"]
@[expose] def ext_kissat_bump_score_increment : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

@[expose] def hint_kissat_reassign_queue_stamps : x64Isa.Hints := _decH #[
  "F2D1F1G16340403360605032604260630000000048FAG6D48336540300448AG6DD30400000YibWsWYL0XWW",
  "WfW00mWWam00aWWWWW00/+///o/V00000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : x64Isa.Hints := _decH #[
  "XL360D092E15131110322E2G0G041G0G042G0G3G0G3A1G0A092G1G092A1G0G09460906160G0F0A16340403",
  "36060503160426064E2606800000002848I18DK05DG376E508G004A48I18DK05DG376E5XHAXJG0AuG00184",
  "8I18DK05DG376E508G001448I18DK0040001448I18DK00400017YDFYEAYCG48I18DK0336570300748I18DK",
  "0YEAYCGYH30700000onvcYWsWYWmfcWmiYcWsfncWmuuzgp10aWWmWWfWWYWWWWWWWWWWWWeWYYWWW00YWWeWW",
  "amWXWWmWXWWmWWWWaaXXWWa80eYWWWWWWWWYWWaWYWWWmYWWWWaWW00//x//l//o//z/+//z/+/////mtzz//p",
  "F00003456"]
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : x64Isa.Hints := _decH #[
  "P5306095505042015042303042314050046060423192303060960000000044A685D8G336F4030174A685DE",
  "FD6C38G107010154A685D8GEF2505020184A685D8GEFN0O5D613801018X654A685D8GXA6EFX70138X01010",
  "40410190XmucWucWuc00YWWYWmYW00YWaXWWXWeXW40meYWeYWeY00Zv/tz/dz/dz/J0000245"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : x64Isa.Hints := _decH #[
  "dA2416041G1A131F0429010211080009025505042F13042808042814030F45050428192808000902020D02",
  "15230455050420150428080428140500430304281928080309010240000421110C21000105042634050502",
  "A50G090435043G0G0G7G0G0G7G0G0G7G0G0G450G09043G0G0G4504050505250502084G0500043105052C0G",
  "6105052C0G6105052C0G6105052C0G300509043105052C0G3004286565656506050914650604093808042F",
  "3F0F080F3808042F3F0F080F3808042F3F0F080F3808042F3F0F080F050809043808042F3F0F080F050431",
  "0F120G2508044004096565656506050914650604XH000000044DABG865D04000045DDABG8611401015P15D",
  "BG86DA380C503028P15DBG86DAX0CV0U81F801016P15DBG86DAX0C23F602019P15DBG86DAX0CX9FXA3V018",
  "901019P15DXO3BG86DAXS5X0CXPF189Y01053DABG8611301014DABG86YE10400004BG86DAYE1383D403017",
  "BG86DAYMDYL3YK8YE110701015DAYE1BG86YMD250502018DAYE1BG86YMDYV0Z05YL318801018DAYE1ZE5BG",
  "86ZI3YMDZF0188X01045F3HF5DDA481B501007BG86DAF3HF485D2C570200ABG86DAF3HF485Da35a60a2C11",
  "Ae01024aO6aMB5DDA33F84030035DDAaP30300027aP3aQFaMBaR85DaO6DA0700007aO6aP3aQFaMBaR85DDA",
  "15701007aO6aP3aQFaMBaR85DDA15701037aO6aQFaP3aMBaR85DDA0700007aP3aQFaMBaR85DaO6DA157010",
  "07aP3aQFaMBaR85DaO6DA15701035aO6aMB5DDAaR823F502017aQFaP3aMBaR85DaO6DA0700007aO6aQFaP3",
  "aMBaR85DDA205702017aQFaP3aMBaR85DaO6DA10701007aQFaP3aMBaR85DaO6DA107010335DDAaP3163010",
  "035DDAaP3163010035DDAaP316301033F35DDA0300005BG86DA5DF315501005BG86DA5DF315501017BG86D",
  "A5DhH5F3hK81F7Y01017BG86DA5DhH5F3i481F7Y01017BG86DA5DhH5F3iK81F7Y01017BG86DA5DhH5F3j48",
  "1F7Y01037BG86DA5DjL5F3jO81F7Y010235DDAF30300003F35DDA10301006F3kBF5Dk70kA1DA16601006F3",
  "5DDAk70kA1kC606000335DDAF3163010035DDAF3163010035DDAF316301000X+WWlv/dy/WWvmiWuWZcXmWW",
  "vmkXpWyZcXuciZWWlmWZ+lv/duWkccWXuuzuuzuuzuuuWiWuWlZWW+dlZtnxuuXmWgrguWYWZXmiWWXmucWucW",
  "ucWiWWWWuiZWiZWiZWWWcbg40XWWemWWWWWWWeWaWmWmWWmXWWWaWWWeWWWmWWXWWeWYaWWWWWWWaWWWaWWWWW",
  "WWWWWWWWmWWWaWWYWWWWWWWWWWmXWWWWXXWeWWaWeWWWYWWYWmYWWWWeoWWXWWXWeXWamWWWW00mWaeWWWWWWY",
  "aWYWeWeWWeWqWWYWWWaWWWeWWWmYaWXYWWWWWWWYWWWYmWWWWWWWWWWWWeWaWYWWXeWWWWWWWWWeWqWWWWmmaW",
  "WYWaYWaXWWXWeXWaWaafWYWmWWmaWmYeYemWH0gWaYmgXebWWemaWeWrYWmYbemagnWerYWngaXWWYmXWqYmgX",
  "eWcYYWeueiueiueiueeWaYeWXXWaYZXXmmueeWmYWWWeaWWfWmaWWWmeYWeYWeYWaWWWWeaXWaXWaXWWWWWW00",
  "X+l/td//////xp/x/l/d//l+Z//x///t///l//+/xp/zv///////v///ul////////////d/t/v//yd///////",
  "//d+Z///++/p//x/pv/tz/dz/dz/t/tti/x+/p+/p+/xdxkbg50000545620"]
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : x64Isa.Hints := _decH #[
  "e3421C1B1615131817101G221602062216060E2206313D02041E140D160406340509260606042612120606",
  "0604322E0405420605193309030509260829053505050406043206042E06040406040F4604010604221606",
  "14152606040416042216040506172E523101040B04420B0419052D0609080D03060E0906090808080D0D0D",
  "0G0G16020D06060D080G080G06030D06080609060D09060D0603060D06064203090D050F15051904321302",
  "1G0G33031939054215290B040B040B0408190992360604050442050403091E0D080G0B321E1G0G041G0G04",
  "2G0G2G0G111G01092G0G09211G0G09230903130G0F010334040833030D08030423033E0504160605040504",
  "0504X00000000144AO0KHAC040001BEIO0GJ4AACM7CBIKQGQLKH0B0000B4AO0KHACEIGJM7CBIKQGQL0B000",
  "2A4AACM7O0CBEIGJQLIKKH0A0000AEIO0GJ4AACM7CBIKQLKH0A0006E4AACM7O0CBEIGJQGQLXRDXV6XVMIKK",
  "H11E010084AQGQLM7O0ACKHXRD080002F4AACM7O0CBEIGJQGQLXRDXVMIKKHY21Y4516F0101E4AACM7O0CBE",
  "IGJQGQLXRDXVMIKKHY210E0000FEIO0GJXRD4AXVMY21ACM7CBQGQLIKKHYF60F000AGEIO0GJXRD4AXVMY21Z",
  "C3ACM7CBZK8QGQLIKKH16Ga010B44AO0KHAC04000144AO0KHAC04000074AQGQLM7O0ACKH167010444AO0KH",
  "AC040001000000114A01000054AbM7KHO0AC1B5010694AbM7KHO0ACc0Bc41c31cH5169a010374AbM7KHO0A",
  "Cc0Be66070005C4AbM7KHO0ACc0Be6MeC8eCLc41c31eBD15CXW0110F4AbM7KHO0ACc0Be6MeC8eCLc41c31e",
  "BDeDFeP6ePK15FXW01195bM74AKHO0AC0500015bM74AKHO0AC1550107D4AbM7KHO0ACg85gTLgC6gUBgB6gS",
  "8gN3gRD0Dm0004F4AbM7KHO0ACg85gTLgC6gUBgB6gS8gN3gRDhM1hOG0Fum0001D4AbM7KHO0ACg85gTLgC6g",
  "UBgB6gS8gN3gRD0Dm000194AbM7KHO0ACg85gTLgC6gUB0900019bM74AKHO0ACg85gTLgC6gUB090001CiFFi",
  "G1iEGbM74AKHO0ACg85gTLgC6gUB383DC0300CbM74AKHO0ACg85gTLgC6gUBiG1iEGiI80C000M02041L4321",
  "30A4631934B353222A0XG22A0623339229472215XH2211aU2232Y1230B022B00230B022B0C230BE4319333",
  "Z32292K230AJ22C0622C0XH2280XD22901eM51eWycWXiWWYWZWecWcWqcXmaaeyXWW+WZX/yWWWWWWWiWjnvd",
  "WayamWmWWWWWWeWWWXnWdmWulpYXWuYWcWaecWWxWWWiWyWZmmuWkaWxWZZmWmiXmXnWWWZtcYXmYXngrgJ0mm",
  "mWmWWmWWoWWWWWWWWWWWWWYWXYWWWmWeWWWWeeYYXWWWYWWWWWWWWWYWWWWWWWWWWWWWaWYWWWWWWYXWeWWWWn",
  "WeWXWeWmWmWYWYYWmeWYeeaYaXWaeWWWWWWWWaWmaaWWW00eeeWfWWeWWfWWaWeWWmWmWWWXXWnWYefWamYWWa",
  "aXXWoWWXWYYWWnXeWnWWWWWWWWWfeWYYeXaWmaWWXWmbWXWWemaWWoamfWfWXWXXWeaWXaaYXYWmYaWWfXeWWm",
  "YWeYWWWW40aYWWWWWWWXWWYWYWWYWmWWWaWWWWWXWWWWWWWWWWcWaueZeWaWWWWWWWmWWcWWWWWWWWWeWWWeWW",
  "WWYWWWWWWXWWWWWaWXuYWucWWXWWWmWWaWmWWWWWXpWWWWWWWWWW00/ddd/b//l//b//t/l/+/+////yb+z/vl",
  "b/o/x//ttyy+h//z/xx/+zyl+z//xa//j//bklxvlyt+/t/dz+/r/z//k/p/+ho/b/b/z/yz/dt/zttxzx+/xt",
  "t/jzl/k/x/lx////N00076456207"]
@[expose] def ext_kissat_bump_analyzed : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 96),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_sort_bump_queue", [i64, i64], []), 40)]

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
