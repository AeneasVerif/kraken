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
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.z), (.gpr Reg64.r8),
  (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rbp),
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

@[expose] def hint_kissat_count_occurrences : x64Isa.Hints := _decH #[
  "L4041013202031402054600010003254607000001052001100103368M4N220130201020014Q51052C51052",
  "lWW+XXvT0eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/V00000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_extended : x64Isa.Hints := _decH #[
  "ZU462626292626163105130616361313262616310513061651101101961A0A073B130C3101052D10380805",
  "2D01050701010B010106010E0F11370701010C0100061508020508080205240G220238080206000C500109",
  "05080C334301010C0103000C5102090529051708000701056202010516011536010500000000001015O001",
  "10010024H5B02000334H5BH9113010134H5BH903000234H5BH903000524H5B02000424H5B02000224H5B02",
  "000554HY3IY8JY50Y5K11501015Y3IY8JY5K4HYJ10500028Y3IY8JY5K4HYJLYQBYLAYM708b000074HYLAYJ",
  "LYQBY3IY8JY5K078000AY34Y3IY82Y8JY5K4HYJLYQBYLAYM711Aq0102BY34Y3IY82Y8JY5K4HYJLYQBYLAYM",
  "7Z710Bq000494HZSEZTFYLAYJLYQBY3IY8JY5K199X2100A4HZSEZTFYLAYJLYQBY3IY8JY5KZU90AX200014H",
  "010001B4HZSEZTFYLAYJLYQBY3IY8JY5KZU9a370BXX2002E4HZSEZTFYLAYJLYQBY3IY8JY5KZU9a47a37a90",
  "a810EYX2000E4HZSEZTFYLAYJLYQBY3IY8JY5KZU9a47a37a90a810EYX2007I4HZSEZTFYLAYJLYQBY3IY8JY",
  "5KZU9b12aM4a47aVMaNGa37a90a810IXeX20094Y3IY8JY5K4H10401036cF8cG0Y3IY8JY5K4H11601006Y3I",
  "Y8JY5K4Hd11cG006000704023041ZV2325E431534692335E2272X62283XH23071i051eWWdWYX/WWWWWWdiW",
  "WWXykWWXxWXvoWWWWWWdWWWWWcXucXuYyWl/beYebWYWZoXpWWXeWmWymixci30XWWWmeWWWWWaWnWWXYXWaXW",
  "mmWWeWWWaWWeqWWWYWWmWmWWmYeWWWWWXWWWWWWWWWWYaWWWWaWXWWWW80mWWeaamWeWYWWmWWnWmYWmeeWWam",
  "WWWmaaYaWWXWWeeeWeeXaWWmWWWWWWWaqeaYafXWWXbYXWnWem40mXWWavWWWWWWZaeWWWiYaWWvYaumWWWWWY",
  "ZmWYWWWWyWWmWimWWWWWWWWWWWWWWWWWWWWWWWWWWW00d+/+lltsX/d/v/+l/+j+/x+/dd//ol//+/ttxt//z/",
  "/dll/llzt/+////////sdltxtjz//znxz+z/k/N00056492A8B"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 248),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 808)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "5430303130330011001001490100022497H02000202091420450XYWWW50XW00bWr0000l/r+nV0000249"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_resume_sparse_nosort", [i64], [i64]), 744)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints := _decH #[
  "ZL271G0G070C172N10121831013E0E0ED53008160C2F0A0F01150H0H08391605090105313101052D03080C",
  "2005010101090523030500230508081C120C0226040H090F0404006600060013260000A000450505053H01",
  "0C2D0O09091C140C0F26040A04040404016601060113260101A1014505050555C001100102000000084BAP",
  "X1ED79GMIK2KM118010084BAPX1ED79GMIK2KM1180107BXRA4BAPX1ED79GMIKMYA9Y1HY2J0BXW00009XSF4",
  "BXRAAPX1ED79GMIKM28190200DXRA4BAPX1ED79GMIKMYA9Y1HY2JXSFY693840DbW0300EXRA4BAPX1ED79GM",
  "IKMYA9Y1HY2JXSFY69YF0284EbW020EGXRA4BAPX1ED79GMIKMZ71ZUFZVJZH8a04ZT9ZSHZRL0G0002FXRA4B",
  "APX1ED79GMIKMZ71ZUFZVJZH8a04ZT9ZSH0F000BIXK84BAPX1ED79GMIK2KMbAHbVLc0KbI9c14bUJbTAbSQX",
  "J00IaWm0002GXK84BAPX1ED79GMIK2KMbAHbVLc0KbI9c14bUJbTA0Gm000V0202172353222555230192205I",
  "2327J226272317XB22107221082210I233002310S2213G2211A2210322103221032210722100221002210S",
  "2360023100233002340S226652251A226432263O22350bgWWWjnsziZYWXzmWiamcWWrWWWcuxksXnWW+uWcY",
  "eWuWWWWWWcXuWbuacYid//Zprfq20eWWenYWWWWWWeYaWWWWWWWWWWaenWWWWWWaXYWWWWWWeWmYWYWYWmWWWW",
  "WWWWWWWWWWWW00aWWaenWWWWWWaXYWWWmnXemWWYaemWWWWWYWnWWWeembWgnWXWneeWneWeWqWeWWWWWYX00m",
  "WWWWWWWamWWWWWWWWWWWWeWWWWWWWYeWWWWWWWWaWWWWWyeWvWYWaWWWfnWWW00/t//tkz/////ttzx//++zyk",
  "d//xtk/////xx+z///lk/r/ez/y+ill+jl/d+t/l/////xzV00076492A8B"]
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "82931151313132701200110010024H69020001020410XofaT0XWXWm00me00mWW00l/sxlV0000249"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 104)]

@[expose] def hint_kissat_dense_propagate_unit : x64Isa.Hints := _decH #[
  "YT31011H000C2R11191E0741013F0F0F15370A160C200A000G0G0116320638373D03000C21050101010201",
  "05230305010101020115173O03152538083404041541160C210801070702163G1605213D0C0510303D0105",
  "050201010G010515D0011001027AHLEJ94BH8HIB007000074BHIBJX2FAHLEJ9117010074BHIBJX2FAHLEJ9",
  "1170104BXGA4BHIBJX2FAHLEJ9XQ2XJGXKM0BXe0000B4BXGAHIBJX2FAHLEJ9XQ2XJGXKM204BXe0200BXGA4",
  "BHIBJX2FAHLEJ9XQ2XJGXKM3041BXe0302CXGA4BHIBJX2FAHLEJ9XQ2XJGXKMXU1204CXe020E00000005ZN4",
  "AHLEJ94B18501005ZN4AHLEJ94B18501049a58ZN4AHLEJ94BaFGa87a9209g00009a58ZN4AHLEJ94BaFGa87",
  "a92119g010602021M23254227262316J2305Z522520zuWZsWtaXmtXZpmaWWyYWWWWWWWWWZtWkeZXcYddoqu",
  "90YWmWYWWWaWWeWWWWWWWWYWoeWWfWWmYWWmXWWWWWWWWWWWWWW00XWeWXfWWYqWbWeWbWYWWXWebWWaWWgnWW",
  "eeqWXWmWgWaWWWXY00XWWWayWWoWZWmmXWfnWWWWaWWYWWWaWWWWpmcXXWYWpYmWW00dz/l/zb//wt/r/l/r/x",
  "//z/ln//t//ez//dct/z+//h/t///zxV00036492A8B"]
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints := _decH #[
  "A2B1145132709100C0113300110010024H6B112010024HB1020001020410aWZYbL0XWem00ae00XWW00Xk//",
  "tlV00003492"]
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312)]

@[expose] def hint_kissat_watch_large_clauses : x64Isa.Hints := _decH #[
  "bQ2F1H1E2188050404013G0A0007010562020105160115360105000101010111130C010G010C213D030137",
  "07013101010148383D030838080838080808150207010516010230313D03013707013101010148383D0308",
  "380808380808081502070105160102305732080100000C00040615040G0504040G05240G24043G0G040604",
  "0C58000G0C334300010C0103000C5004270100000C0008061508040508080405240828083G0G0806080C58",
  "000G0C334300010C0103000C50084CR000000005AE8H6FDS491B50101B496FLBVAAE8HP4DSM8UGQM11BXm0",
  "103CX00M8AE8H6FLBDSUGQM49VAP411Ci0100C496FLBVAAE8HP4DSM8UGQMXH10CXm00027XV1AE8H6FDS49L",
  "B070003849XVI6FLBVAAE8HDS080001AAE8HP46FLBUG49VAXVIDS17AX0102AAE8HP449VA6FLBUGXVIDS12A",
  "a0100AAE8HP46FLBUG49VAXVIDS3271AX0300DAE8HP46FLBUG49VAXVIDSZ01YV7YU218DX0103AAE8HP449V",
  "A6FLBUGXVIDS0Aa0001AAE8HP449VA6FLBUGXVIDS17Aa0102949XVI6FLBVAAE8HDSP41290100AAE8HP449V",
  "A6FLBUGXVIDS3127Aa0300DAE8HP449VA6FLBUGXVIDSaV1b17b0218Da0104C49XVI6FLBVAcH2cHJAE8HDSc",
  "D7cDM0CZZ0000149010001D49XVI6FLBVAcH2cHJAE8HDScD7cDMcI80DdZ0002G49XVI6FLBVAcH2cHJAE8HD",
  "ScD7cDMcJ1cI8cOPcN00GhZ0000G49XVI6FLBVAcH2cHJAE8HDScD7cDMcJ1cI8cOPcN00GhZ0006L49XVI6FL",
  "BVAcH2cHJAE8HDScD7cDMdG4d5LcJ1dEQd6Gd6KcI8cOPcN00LfZZ0007149010001BXVIAE8H6FDS49LBcH2c",
  "HJeM7VA0By0002EXVIAE8H6FDS49LBeN1VAeM7cH2cHJeSLeR00EZm0000EXVIAE8H6FDS49LBeN1VAeM7cH2c",
  "HJeSLeR00EZm0006JXVIAE8H6FDS49LBfK8f94eN1fIKVAfAGfAMeM7cH2cHJeSLeR00JZnW000U02091F2375",
  "E2305X9226002325bE230332311C421123012350F4211230623304434C2C30236C322055220452203B22C4",
  "C2273A22C5522645227364211230I2337M23075234C3227352270H22C0N22C3522601XV51oeWdiWWWXykWW",
  "zmWyvWWWWWWWmWkuWWWZuyWXxWXvoWWWWWWZsyZmWWXudWzuXudWzukWWWdWyZtWdWyZsWWaWWZmXW/mZmX/sL",
  "0XWWXYXWaXWmWWaWWWYWWaeWWYWWYaYWeYXWWWeWWWaWWemWWWWWXYWWWWWWWWWWWWWWaeWWWWWWWWWWWWeamW",
  "WeaWWWWWWmWW00aWWWWWnWmYWmeWWYeWWWeYYXYWWWWXYXWaXWmWWamWWWmaaYaWWWWWnWWWWbWWWWWbWWWYaW",
  "WWWqWWWWWqWaYeWWaYYeWaWWeWW00ZaeWWWiYaWinYieWWWWWXWWWcemWWWuaeWvYaumWWWWWYXoiXuWWeuZWa",
  "yeuZWaudWWXZWiWpnZWiWoZWWWeWmWYimXoWWW00Zt////+j+/x+/d//vd///lxxzx////yxz/tz+l//ol//+/",
  "ttxt////+yp///n/////n///xol//+d////+d/pxl/dtxxW/p//l//V00096492A8B"]
@[expose] def ext_kissat_watch_large_clauses : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_extended, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_propagate_unit, hint_kissat_dense_flush_units,
    hint_kissat_watch_large_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 248),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_assign_unit", [i64, i32], [.bool]), 232)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
