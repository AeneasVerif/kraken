module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rdi, Reg64.r13, Reg64.rax, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r15,
  Reg64.rsi, Reg64.rdx, Reg64.rcx, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbp), (.gpr Reg64.r12), (.flag CondCode.nz), (.gpr Reg64.rdx), (.flag CondCode.c),
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r15), (.gpr Reg64.rdi), (.flag CondCode.nc),
  (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r13), (.gpr Reg64.rsi), (.flag CondCode.z),
  (.gpr Reg64.r9), (.gpr Reg64.r8), (.slot 0 .w64), (.slot 3 .w64), (.slot 4 .w64),
  (.slot 2 .w64), (.slot 1 .w64)]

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
  "G2D1F1G16043536060304041526042606300000000348AG6D1530110448AG6D8F3563403100pXeWYuYL0eW",
  "oWWW00aWfWWe00XWWWWWW00d/t/b//lV00000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : x64Isa.Hints := _decH #[
  "XM360D092E15131110322E2G0G041G0G042G0G3G0G3A1G0A092G1G092A1G0G09460906160G0F0A16043536",
  "0603040415160426064E2606800000002848I18DK05DG376E508G004A48I18DK05DG376E5XHAXJG0AuG001",
  "848I18DK05DG376E508G001448I18DK0040001448I18DK0040001648I18DK0YEAYCG1560110748I18DK0YE",
  "AYCGYDF3563703101Z96aqkfmmWYuYWmfcWmiYcWsfncWmuuzgp10XWWaWoWWWWYWWWWWWWWWWWWeWYYWWW00m",
  "WYWfWWeWXWWmWXWWmWWWWaaXXWWa80YWmWWWWWWWWYWWaWYWWWmYWWWWaWW00d/+//x/b//l/z/+//z/+/////",
  "mtzz//pF00003456"]
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : x64Isa.Hints := _decH #[
  "P5306095505042015042303042314050046060423192303060960000000044A685D8G336F4030174A685DE",
  "FD6C38G107011154A685D8GEF2505022184A685D8GEFN0O5D6138X01118X654A685D8GXA6EFX70138b0111",
  "040410190XmucWucWuc00YWWYWmYW00YWaXWWXWeXW40meYWeYWeY00Zv/tz/dz/dz/J0000245"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : x64Isa.Hints := _decH #[
  "dF2416041G1C131D04290002100D0F09025505042813042D0D042D1403084505042D192D0D0F0902020A02",
  "1523045505042A15042808042814050A43030428192808030900024F0F04201001200F0005042602D50G09",
  "0435043G0G0G7G0G0G7G0G0G7G0G0G450G09043G0G0G45040505052505024F0G0504300G0G210F600G0G21",
  "0F600G0G210F600G0G210F350G0904300G0G210F350428040505027565656506050914650604093D0D0428",
  "38080D083D0D042838080D083D0D042838080D083D0D042838080D08050D09043D0D042838080D08050431",
  "0F0206250D04520G2508043004096565656506050914650604XH000000044DCBG865A04000045ADCBG8610",
  "401015P05ABG86DC3DF1503028P05ABG86DCX01VFUD18801116P05ABG86DCX01238602219P05ABG86DCX01",
  "X98XA3VF1D9Y01119P05AXO3BG86DCXS5X01XP81D9g01153DCBG8610301014DCBG86YE00400004BG86DCYE",
  "0383D403017BG86DCYMDYL3YK8YE01A701115DCYE0BG86YMD25A502218DCYE0BG86YMDYVAZ05YL3188X011",
  "18DCYE0ZE5BG86ZI3YMDZFA188b01145F3HH5ADC481B501007BG86DCF3HH485A21570200ABG86DCF3HH485",
  "Aa35a6Fa2110Ae011225ADC1D201004aO65AaMBDC33D8403017aQ3aRD5AaO6aS8aMBDC0700007aO6aQ3aRD",
  "5AaS8aMBDC15701007aO6aQ3aRD5AaS8aMBDC15701037aO6aRDaQ3aMBaS85ADC0700007aQ3aRD5AaO6aS8a",
  "MBDC15701007aQ3aRD5AaO6aS8aMBDC15701035aO65ADCaMBaS82D3502017aRDaQ3aMBaS85AaO6DC070000",
  "7aO6aRDaQ3aMBaS85ADC25G702217aRDaQ3aMBaS85AaO6DC15701007aRDaQ3aMBaS85AaO6DC157010535AD",
  "Cg6D163010035ADCg6D163010035ADCg6D16301033F35ADC0300005BG86DC5AF315501005BG86DC5AF3155",
  "01017BG86DC5AhI5F3hLD187Y01117BG86DC5AhI5F3i5D187Y01117BG86DC5AhI5F3iLD187Y01117BG86DC",
  "5AhI5F3j5D187Y01137BG86DC5AjM5F3jPD187Y011235ADCF30300003F35ADC10301005F35ADCk80kB1165",
  "01006F35Ak80kB1kCFDC365D6030535ADCF3163010035ADCF3163010035ADCF3163010202048bA23080lmW",
  "Z+lv/duWcWucWuZWWiucWWZcXuciZmiudWvmiWX+WWlv/dy/WWWdZZWWyikyikyikyiiWcWuWlZWW+dlZtnxuu",
  "XmWgrguYWZXmiWWXmucWucWucWiWWWWuiZWiZWiZWWWcbg40eWYaWWWWWWWYWeXWWXWYWWYWaWWWmWWXWWWYWW",
  "WaWXWWemWWWWWWYYYWWWYWWWWWWWWWWWWWeWeWaWWYWWWWWWWWWWmXWWWWWWeWWaWeWWWYWWYWmYWWWWeoWWXW",
  "WXWeXWamWWWW00aWXYWWWWWWWnWaWmaWmXWWXWYmWWeWWWmWWXWWWYWemWaeWWWWWWXXXWWWXeWWWWWWWWWWWW",
  "aWaWYWWXeWWWWWWWWWeWqWWWWeaWWYWaYWaXWWXWeXWaWaafWYWmWWmaWmYeYemWH0YmXWqYmgXeWYWeYWeXWY",
  "qeYWerYWngaXYqeYbemaWWgWaYmgXebWeWZXXWaiaciaciaciaaWYYeWXXWaYZXXmmueeWmYWWWeWWfWmaWWWm",
  "eYWeYWeYWaWWWWeaXWaXWaXWWWWWW00lp/zv//////+y/t+/t+/y//z/ul//l//+///z///x/kl/td//////zy",
  "y///yd////////////p/t/v//yd/////////d+Z////lp//x/pv/tz/dz/dz/t/tti/x+/p+/p+/xdxkbg5000",
  "1545620"]
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : x64Isa.Hints := _decH #[
  "e542111C161517131B1018221602062216060E2206383D02041E140D160406220509460606042612120606",
  "0604322E040546051933090305093829053505050406043206042E06040406040F46040G04050906042216",
  "0614152606040416042216040506172E523C0C040B04420B0419052D0609080D03060E0906090808080D0D",
  "0D0G0G16020D06060D080G080G06030D06080609060D09060D0603060D06064203090D050F150519043213",
  "021G0G33031939054215290B040B040B0408190992360604050442050403091E0D080G0B321E1G0G041G0G",
  "042G0G2G0G1C1G0C092G0G092C1G0G09230903130G0F0C03043D33030804041D030423033E050416060504",
  "05040504X00000000144AO0KIA1040001AEJO0GKQH4AA1MBCCI7KI0A0000A4AO0KIA1EJGKQHMBCCI70A000",
  "2AEJO0GKQH4AA1MBCCI7KI0A0000AEJO0GKQH4AA1MBCCI7KI0A000674AQHMBO0A1KIXRD070000CEJO0GKQH",
  "4AXRDXVLA1MBCCI7KI25GC0202EEJO0GKQH4AXRDXVLA1MBCCI7KIY6GY5516E0111DEJO0GKQH4AXRDXVLA1M",
  "BCCI7KIY6G0D0000EEJO0GKQH4AXRDXVLY6GA1MBCCI7KIYG60EeW0009FEJO0GKQH4AXRDXVLY6GZC3A1MBCC",
  "ZK8I7KI16Fe011D44AO0KIA104000144AO0KIA104000074AQ3QHMBO0A1KI167010444AO0KIA10400010000",
  "00114A01000054AbP7KIO0A11B5010694AbP7KIO0A1c3Bc7Cc6CcK5169a010374AbP7KIO0A1c3Be9607000",
  "5C4AbP7KIO0A1c3Be9KeF8eFHc7Cc6CeED15CXW0110F4AbP7KIO0A1c3Be9KeF8eFHc7Cc6CeEDeGFeS6eSL1",
  "5FXW01195bP74AKIO0A10500015bP74AKIO0A11550107DbP74AKIO0A1gB5h0HgF6h1BgE6gV8gQ3gUD0Dm00",
  "04FbP74AKIO0A1gB5h0HgF6h1BgE6gV8gQ3gUDhPChRG0Fum0001DbP74AKIO0A1gB5h0HgF6h1BgE6gV8gQ3g",
  "UD0Dm00019bP74AKIO0A1gB5h0HgF6h1B0900019bP74AKIO0A1gB5h0HgF6h1B090001BbP74AKIO0A1gB5h0",
  "HgF6h1BiJCiHG1DB0110CbP74AKIO0A1gB5h0HgF6h1BiJCiHGiIF3D38C031K02041L23394630132A343X92",
  "311L23134229272214cK2233Y1230A022A00230A022A0C230AE4319323Z32293K230BJ22C0622C0XH2280X",
  "G22902eQ51g86XWZmuWWYuWXWXmaZWZWgZWuYYakWmWlWXm/+WWWWWWWcWcuypmYkYeWeWWWWWWaWWWWumZuWi",
  "dvnWmiXWZWYaZWWWZiWWXmZmWkYhWXumxWZZmWmiXmXnWWWZtcYXmYXngrgJ0YYYWYWWYWoWWWWWWWWWWWWWWW",
  "XWWnWWWeWaWWWWaaXXWmWWXWWWWWWWWWXWWWWWWWWWWWWWYWXWWWWWWXWmaWWWWemnXWWaXWYWYWWeWeeYWWYe",
  "eaYaXWWaWWWWWWWWaWmaaWWW00XXXWXaWXWfWWeWYWaWWeWeWWWWmmemXaamYeXWWYYWmmfWWWmXXWWemqWemW",
  "WWWWWWWaqWXXaWoWeYWWWmeYmWmWaeemmWYeoXaXaWaWaaXWWXaaYXYWmXYWWfXeWWmYWeYWWWW40meWWWWWWW",
  "WmWXWXWWXWeWWWYWWWWWWmWWWWWWWWWZWYiaXqWYWWWWWWWeWWZWWWWWWWWWaWWWaWWWWXWWWWWWWWaWWWWWmW",
  "dWeZWuWXWWWmWWaWmWWWWWXpWWWWWWWWWW00Zyyy/yt/z/b//l/x/t//l/l///+Y/k/yto/vlz//xx+klb//+/",
  "zz//k+d/k//zol/s//otdzyt+h/lx/p+/lw/+//tlkkl/vkhytyt/t/pty//zttxzx+/zxt/jzl/k/x/lx////",
  "N00066456207"]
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
