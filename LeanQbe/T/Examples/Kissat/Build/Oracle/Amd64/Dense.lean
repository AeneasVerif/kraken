module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rdi, Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rax, Reg64.rcx, Reg64.rdx,
  Reg64.r14, Reg64.rbp, Reg64.r13, Reg64.r15, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.z),
  (.gpr Reg64.r8), (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rdx), (.gpr Reg64.rbp),
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.slot 2 .w64), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 0 .w64), (.flag CondCode.ge), (.flag CondCode.l),
  (.slot 5 .w64), (.slot 6 .w64), (.flag CondCode.le), (.slot 7 .w64)]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_full_dense_occ_cnt_fid : x64Isa.Hints := _decH #[
  "M400132023303041503064700020004264701000002062001200103368M5N320230201020014Q51052C510",
  "52lWW+XXvP0eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/VXtWfkWumW00000"]
@[expose] def ext_full_dense_occ_cnt_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_enter_dense_ex_fid : x64Isa.Hints := _decH #[
  "ZU472727292727173206140717371414272717320614071752101202971A0A013B140C3202062D10380806",
  "2D02060102020B020207020E0F12310102020C0200071608030608080306250G230338080307000C500209",
  "06080C344402020C0204000C5203090629061108000102066303020617021637020600000000001016O001",
  "20010024H5B02000334H5BH9123010134H5BH903000234H5BH903000524H5B02000424H5B02000224H5B02",
  "000554HY3IY8JY50Y5K12501015Y3IY8JY5K4HYJ20500028Y3IY8JY5K4HYJLYQBYLAYM108b000074HYLAYJ",
  "LYQBY3IY8JY5K078000AY35Y3IY83Y8JY5K4HYJLYQBYLAYM112Aq0102BY35Y3IY83Y8JY5K4HYJLYQBYLAYM",
  "1Z720Bq000494HZSEZTFYLAYJLYQBY3IY8JY5K199X0100A4HZSEZTFYLAYJLYQBY3IY8JY5KZU90AX000014H",
  "010001B4HZSEZTFYLAYJLYQBY3IY8JY5KZU9a310BXX0002E4HZSEZTFYLAYJLYQBY3IY8JY5KZU9a41a31a90",
  "a820EYX0000E4HZSEZTFYLAYJLYQBY3IY8JY5KZU9a41a31a90a820EYX0007I4HZSEZTFYLAYJLYQBY3IY8JY",
  "5KZU9b13aM5a41aVMaNGa31a90a820IXeX00094Y3IY8JY5K4H10401036cF8cG0Y3IY8JY5K4H12601006Y3I",
  "Y8JY5K4Hd12cG006000704023041ZV2325E431534692335E2272X62283XH23071i051eWWdWYX/WWWWWWdiW",
  "WWXykWWXxWXvoWWWWWWdWWWWWcXucXuYyWl/beYebWYWZoXpWWXeWmWymixci30XWWWmeWWWWWaWnWWXYXWaXW",
  "mmWWeWWWaWWeqWWWYWWmWmWWmYeWWWWWXWWWWWWWWWWYaWWWWaWXWWWW80mWWeaamWeWYWWmWWnWmYWmeeWWam",
  "WWWmaaYaWWXWWeeeWeeXaWWmWWWWWWWaqeaYafXWWXbYXWnWem40mXWWavWWWWWWZaeWWWiYaWWvYaumWWWWWY",
  "ZmWYWWWWyWWmWimWWWWWWWWWWWWWWWWWWWWWWWWWWW00d+/+lltsX/d/v/+l/+j+/x+/dd//ol//+/ttxt//z/",
  "/dll/llzt/+////////sdltxtjz//znxz+z/k/NXWXmmef+WuWcWXmWXoXWaXWuuWWjmWWXWeeaeWWYWWummWm",
  "mYeWXWWWWWWWWfumeaeoYWWYkaYXYWnW80056492A8B"]
@[expose] def ext_full_enter_dense_ex_fid : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 168),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 696),
   (("full_arena_sweep_m6", [i64], [i64]), 504),
   (("full_sweep_bins_m6cf", [i64], []), 264),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_full_enter_dense : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_enter_dense : List (SigEntry × Nat) :=
  [(("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 792)]

@[expose] def hint_full_rebuild_watches_nosort_fid : x64Isa.Hints := _decH #[
  "5440404140430012001001490100022497H02000202091420450XYWWW50XW00bWr0000l/r+nVgXk0000249"]
@[expose] def ext_full_rebuild_watches_nosort_fid : List (SigEntry × Nat) :=
  [(("full_arena_sweep_m6", [i64], [i64]), 504),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 696)]

@[expose] def hint_full_rebuild_watches : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_rebuild_watches : List (SigEntry × Nat) :=
  [(("full_rebuild_watches_nosort_fid", [i64], [i64]), 728)]

@[expose] def hint_full_m6_dense_prop_lit : x64Isa.Hints := _decH #[
  "ZN211G0G010C112N10131832023E0E0ED63008170C2F0A0F02160H0H08391706090206323202062D04080C",
  "2006020202090624040600240608081C130C0327050H090F050500005700070014270000A000460606063H",
  "020C2D0O09091C150C0F27050A0505050502025702070214270202A2024606060656C00120010200000008",
  "4BAPX1ED19GMIK3KM128010084BAPX1ED19GMIK3KM1280107BXRA4BAPX1ED19GMIKMYA9Y1HY2J0BXW00009",
  "XSF4BXRAAPX1ED19GMIKM28290200DXRA4BAPX1ED19GMIKMYA9Y1HY2JXSFY693850DbW0300EXRA4BAPX1ED",
  "19GMIKMYA9Y1HY2JXSFY69YF0285EbW020EGXRA4BAPX1ED19GMIKMZ72ZUFZVJZH8a05ZT9ZSHZRL0G0002FX",
  "RA4BAPX1ED19GMIKMZ72ZUFZVJZH8a05ZT9ZSH0F000BIXK84BAPX1ED19GMIK3KMbAHbVLc0KbI9c15bUJbTA",
  "bSQXJ00IaWW0002GXK84BAPX1ED19GMIK3KMbAHbVLc0KbI9c15bUJbTA0G000V02021723532225552301922",
  "05I2327J226272317XB22107221082210I233002310S2213G2211A22103221032210322107221002210022",
  "10S2360023100233002340S226652251A226432263O22350bgWWWjnsziZYWXzWWiamcWWrWWWcuxksXnWW+m",
  "WcYeWuWWWWWWcXuWbuacYid//Zprfq20eWWenYWWWWWWeYaWWWWWWWWWWaenWWWWWWaXYWWWWWWeWmYWYWYWmW",
  "WWWWWWWWWWWWWWW00aWWaenWWWWWWaXYWWWmnXemWWYaemWWWWWYWnWWWeembWgnWXWneeWneWeWqWeWWWWWYX",
  "00mWWWWWWWamWWWWWWWWWWWWeWWWWWWWYeWWWWWWWWaWWWWWyeWvWYWaWWWfnWWW00/t//tkz/////ttzx//++",
  "zykd//xtk/////xx+z///lk/r/ez/y+ill+jl/d+t/l/////xzVeWWenYWWWWWeeYaWWXXYZnuWWaenWWWWWaa",
  "XYWWWmnWgWtYWZXpmmXomWuXeWmWWWWWaY00076492A8B"]
@[expose] def ext_full_m6_dense_prop_lit : List (SigEntry × Nat) := []

@[expose] def hint_full_m6_dense_prop : x64Isa.Hints := _decH #[
  "82932161414142102200120010024H69020001020410XofaT0XWXWm00me00mWW00l/sxlVfam0000249"]
@[expose] def ext_full_m6_dense_prop : List (SigEntry × Nat) :=
  [(("full_m6_dense_prop_lit", [i64, i32], [.bool]), 104)]

@[expose] def hint_full_dense_prop_unit_m7 : x64Isa.Hints := _decH #[
  "Z232021H000C2R12191E010132023F0F0F16310A170C200A00050502173G073030002D04080C2206020202",
  "0G02062404060202020G021611012O04162638083505051642170C220802010103173G170622022D0C0610",
  "30002D0206060302020G020616D0012001027AHLEJ94BH8HIB007000074BHIBJX2FAHLEJ9127010074BHIB",
  "JX2FAHLEJ91270104BXGA4BHIBJX2FAHLEJ9XQGXJ5XKM0BXe0000B4BXGAHIBJX2FAHLEJ9XQGXJ5XKM281BX",
  "e0200BXGA4BHIBJX2FAHLEJ9XQGXJ5XKM3812BXe0302CXGA4BHIBJX2FAHLEJ9XQGXJ5XKMXU2281CXe020E0",
  "0000005ZN5AHLEJ94B18501005ZN5AHLEJ94B18501049a58ZN5AHLEJ94BaFGa81a9309g00009a58ZN5AHLE",
  "J94BaFGa81a93129g010602021M23254227262316J2305Z522520vuWZcWtaXmtXZpmaWWuYWWWWWWWWWZdWk",
  "eZXcYddYqu90YWmWYWWWaWWeWWWWWWWWYWoeWWfWWmYWWmXWWWWWWWWWWWWWW00XWeWXfWWYqWbWeWbWYWWXWe",
  "bWWaWWgnWWeeqWXWmWgWaWWWXY00XWWWayWWoWZWmmXWfnWWWWaWWYWWWaWWWWpmcXXWYWpYmWW00dz/l/zb//",
  "wt/r/l/r/x//z/ln//t//ez//dct/z+//h/t///zxVYWmWYwWWbeWgWmWgWaWWYWmkWWeWWtYWWuveWYXWWqWe",
  "WWWYa00036492A8B"]
@[expose] def ext_full_dense_prop_unit_m7 : List (SigEntry × Nat) :=
  [(("full_add_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_full_dense_flush_units_m7 : x64Isa.Hints := _decH #[
  "A2B1246142109100C0214300120010024H6B122010024HB2020001020410aWZYbL0XWem00ae00XWW00Xk//",
  "tlVnWWem00003492"]
@[expose] def ext_full_dense_flush_units_m7 : List (SigEntry × Nat) :=
  [(("full_dense_prop_unit_m7", [i64, i32], [.bool]), 312)]

@[expose] def hint_full_watch_large_clauses_fid : x64Isa.Hints := _decH #[
  "c62F1H1E2288060505023G0A0001020663030206170216370206000202020212140C020G020C22022D0402",
  "0228080202220202024131012D040101210101012101010116030802061702033032022D04020228080202",
  "220202024131012D04010121010101210101011603080206170203305133080200000C00050716050G0605",
  "050G06250G25053G0G0507050C58000G0C344400020C0204000C5005210200000C00080716080506080805",
  "06250828083G0G0807080C58000G0C344400020C0204000C50084CR000000005AE8H6FDS491B50101B496F",
  "LBVAAE8HP5DSM8UGQM12BXm0103CX00M8AE8H6FLBDSUGQM49VAP512Ci0100C496FLBVAAE8HP5DSM8UGQMXH",
  "20CXm00027XV2AE8H6FDS49LB070003849XVI6FLBVAAE8HDS080001AAE8HP56FLBUG49VAXVIDS18AX0102A",
  "AE8HP549VA6FLBUGXVIDS13Aa0100AAE8HP56FLBUG49VAXVIDS3382AX0300DAE8HP56FLBUG49VAXVIDSZ02",
  "YV8YU311DX0103AAE8HP549VA6FLBUGXVIDS0Aa0001AAE8HP549VA6FLBUGXVIDS18Aa0102949XVI6FLBVAA",
  "E8HDSP51390100AAE8HP549VA6FLBUGXVIDS3238Aa0300DAE8HP549VA6FLBUGXVIDSaV2b18b0311Da0104C",
  "49XVI6FLBVAcH3cHJAE8HDScD1cDM0CZZ0000149010001D49XVI6FLBVAcH3cHJAE8HDScD1cDMcI80DZZ000",
  "2G49XVI6FLBVAcH3cHJAE8HDScD1cDMcJ2cI8cOPcN00GZZ0000G49XVI6FLBVAcH3cHJAE8HDScD1cDMcJ2cI",
  "8cOPcN00GZZ0006L49XVI6FLBVAcH3cHJAE8HDScD1cDMdG5d5LcJ2dEQd6Gd6KcI8cOPcN00LXZZ000714901",
  "0001BXVIAE8H6FDS49LBcH3cHJeM1VA0Bi0002EXVIAE8H6FDS49LBeN2VAeM1cH3cHJeSLeR00EZW0000EXVI",
  "AE8H6FDS49LBeN2VAeM1cH3cHJeSLeR00EZW0006JXVIAE8H6FDS49LBfK8f95eN2fIKVAfAGfAMeM1cH3cHJe",
  "SLeR00JZXW000U02091F2375E2305X9226002325bE230332311C421123012350F4211230623304434C2C30",
  "236C322055220452203B22C4C2273A22C5522645227364211230I2337M23075234C3227352270H22C0N22C",
  "3522601XV51oeWdiWWWXykWWzmWyvWWWWWWWmWkuWWWZuyWXxWXvoWWWWWWZsyZmWWXmcWvuXmcWvukWWWcWuZ",
  "dWcWuZcWWaWWZmXW/mZmX/sL0XWWXYXWaXWmWWaWWWYWWaeWWYWWYaYWeYXWWWeWWWaWWemWWWWWXYWWWWWWWW",
  "WWWWWWaeWWWWWWWWWWWWeamWWeaWWWWWWmWW00aWWWWWnWmYWmeWWYeWWWeYYXYWWWWXYXWaXWmWWamWWWmaaY",
  "aWWWWWnWWWWbWWWWWbWWWYaWWWWqWWWWWqWaYeWWaYYeWaWWeWW00ZaeWWWiYaWinYieWWWWWXWWWcemWWWuae",
  "WvYaumWWWWWYXoiXuWWeuZWayeuZWaudWWXZWiWpnZWiWoZWWWeWmWYimXoWWW00Zt////+j+/x+/d//vd///l",
  "xxzx////yxz/tz+l//ol//+/ttxt////+yp///n/////n///xol//+d////+d/pxl/dtxxW/p//l//VeWWWWXo",
  "XWaXWuWWcuWWWmaaYaWWWWZaYWeYXmWWjmWWXWeeaeWWWWXZiWWWkWWWWWkWWWajmWWXuWWWWXuWiamWueaa/W",
  "iWWmWW00086492A8B"]
@[expose] def ext_full_watch_large_clauses_fid : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hints : List x64Isa.Hints := [hint_full_dense_occ_cnt_fid,
    hint_full_enter_dense_ex_fid, hint_full_enter_dense, hint_full_rebuild_watches_nosort_fid,
    hint_full_rebuild_watches, hint_full_m6_dense_prop_lit, hint_full_m6_dense_prop,
    hint_full_dense_prop_unit_m7, hint_full_dense_flush_units_m7,
    hint_full_watch_large_clauses_fid]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 168),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 696),
   (("full_arena_sweep_m6", [i64], [i64]), 504),
   (("full_sweep_bins_m6cf", [i64], []), 264),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("full_add_unit", [i64, i32], [.bool]), 232)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
