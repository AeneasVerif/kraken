module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rdi, Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rax, Reg64.rcx, Reg64.rdx,
  Reg64.r9, Reg64.rbp, Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.z), (.gpr Reg64.r8),
  (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rbp),
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.slot 3 .w64), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 2 .w64), (.slot 0 .w64), (.flag CondCode.ge), (.flag CondCode.l),
  (.slot 6 .w64), (.slot 5 .w64), (.slot 7 .w64), (.flag CondCode.le)]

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
  "aA462626292626163105130616361313262616310513061651101101961A0A073B130C3101052D10380805",
  "01052D01050701010B010106010E0F11370701010C010406190505000805000008051905100822023G0G02",
  "06040C510109050G0C334301010C090501090503040C510209051905280701080005620200051600053618",
  "05361501010101011115M00110010024H5B02000334H5BH9113010134H5BH903000234H5BH903000524H5B",
  "02000424H5B02000224H5B02000554HY3IY8JY50Y5K11501015Y3IY8JY5K4HYJ10500028Y3IY8JY5K4HYJL",
  "YQBYLAYM708b000074HYJLYQBYLAY3IY8JY5K074000AY34Y3IY82Y8JY5K4HYJLYQBYLAYM711Aq011794HYJ",
  "LYQBZUEZVFYLAY3IY8JY5K199C11014H010001B4HYJLYQBZUEZVFYLAY3IY8JY5Ka09a570BXmC003E4HYJLY",
  "QBZUEZVFYLAY3IY8JY5Ka09a67a57aB4aA10EYmC000E4HYJLYQBZUEZVFYLAY3IY8JY5Ka09a67a57aB4aA10",
  "EYmC008I4HYJLYQBZUEZVFYLAY3IY8JY5Ka09b72aS0a67b5MaT8a57aB4aA10IXemC00B4Y3IY8JY5K4H1140",
  "1035Y3IY8JY5K4HcQ118501006Y3IY8JY5K4HcQ1cP7106010704023041ZV2335E4315346H232562273X922",
  "52XP23082eR6ZV51XWWXuWyWmluWWWWWZsWWWWWZuyWWZsWZpaWWWWWWWXuWWWWZWXucXuYyWl/beYebWYWZoX",
  "pWWXeWmWymixci30aWWaYWXWWWWWWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWmWYWaWWWmYeWWWWWXWWWWWWWWW",
  "WYaWWWWaWXWWWW80YWWYXXWnaWYWWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWeWXaYeWeeXaWWmWWWWWWWaqeaY",
  "afXWWXbYXWnWem40YWeWaWXceWWWWWXoaWWWWWuaeWXoafnWWWWWWWWmyWWmWWWWyWWmWimWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWW00/x/vxyz+zmlv//v/d//cy/b/tz+kl//a///px++y+z///l/ytvl/llzt/+////////sdltxt",
  "jz//znxz+z/k/N00056492ABC"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1096)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "5430303130330011001001490100022497H02000202091420450XYWWW50XW00bWr0000l/r+nV0000249"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_search_propagate", [i64], [i64]), 1000)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_resume_sparse_nosort", [i64], [i64]), 1032)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints := _decH #[
  "ZO271202070C1G2N10171F3101390909D53008160C2E0A0E011517003416050401053830000501052D0301",
  "050B0C0105010101040523030501230500001C180C0826070B0E070404016601060113260101A101450505",
  "053B010C2D0O0E0E1C140C0A26040404040404016601060113260101A1014505050555B001100102000000",
  "094HAPX19DG92MFMLK7KM119010094HAPX19DG92MFMLK7KM1190107BXRA4HAPX19DG92MLKMYA4Y17Y2J0BX",
  "W00009XSE4HXRAAPX19DG92MLKM2BF90230DXRA4HAPX19DG92MLKMYA4Y17Y2JXSEY643BF1DbW037GGXRA4H",
  "APX19DG92MLKMZ9Fa07a1JZJ0a24ZVEZUBZTI0Ge0002FXRA4HAPX19DG92MLKMZ9Fa07a1JZJ0a24ZVEZUB0F",
  "e000BJXK84HAPX19DG92MFMLK7KMbCBc1Kc2QbKEc34c0IbVJbURXJ00JeXW0002HXK84HAPX19DG92MFMLK7K",
  "MbCBc1Kc2QbKEc34c0IbVJ0HXW000V02041F2363023031232B22276XP2316XC42B2230742B2230842B2230",
  "H233312310S2273G2271A42B2230342B2230342B2230342B2230742B2230042B223002230R237002310023",
  "300234002350S22673225112253A226532264O22362bU6ZE6reWWXscxrmieWdsWXmoWuWYqWWWxZjwucaWZx",
  "WWufWZWWWWWWWZWXuWbvacYid//Zprfq20XWWXYaeWWWWWXWemWWWWWWWWWWnYaWWWWWWmaeWWWWWXWYWeWYWe",
  "WaWWWWWWWWWWWWWWWWW00mWWnYaWWWWWWmaeWWYYabYWWWenYWWWWWWeYaWWXXYWqXgaWXaaqYeWneWeWqWeWW",
  "WWWYX00YWWWWWWWWoWWWWWWWWWWWWXWWWWWWWWfWWWWWWWWWmWWWWWWyeWvWYWaWWWfnWWW00Z+//+zxt////+",
  "+/tl//xxtnu///kzx/////llxt//zzx+tzZt/ypodvl+jl/d+t/l/////xzV00086492ABC"]
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "82931151313032701200110010024H69020001020410ufaT0mXWm00me00eWW00d/uxlV0000249"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 120)]

@[expose] def hint_kissat_dense_propagate_unit : x64Isa.Hints := _decH #[
  "YT31011H000C2S11191B0741013F0F0F15370A160C200A00180116340630373D0301050G0C010501010104",
  "0105230305010101040115173O03152538083404041541160C2108011702163G1605213D0C0510303D0105",
  "050201010G010515C0011001027AHLBJ94EH8HLB007000074EHLBJX2FAHLBJ9117010074EHLBJX2FAHLBJ9",
  "1170104BXGA4EHLBJX2FAHLBJ9XQ4XJ8XKM0BXe0000B4EXGAHLBJX2FAHLBJ9XQ4XJ8XKM2G2BXe0230BXGA4",
  "EHLBJX2FAHLBJ9XQ4XJ8XKM3G21BXe037H00000005ZN4AHLBJ94E18501005ZN4AHLBJ94E18501049a58ZN4",
  "AHLBJ94EaFGa87a9209g00009a58ZN4AHLBJ94EaFGa87a92119g0116020A1M23254227262316P2305Z2225",
  "20dkWWzmbvaibueyyXWWdWmWWWWWWWWWZtWkfZXcYddoqu90maWWmWWXWWYWWWWWWWWWmamWWYeWaWmWYWeWWW",
  "WWWWWWWWWWW00eYWWgeWWrWXeYWXeWmWWeYXeWXWWYqeWXaaqWXWmWgWaWWWXY00eWWXdWWamWuaaWeYieWWWX",
  "WWWmWWXWWWWWpmcXXWYWpYmWW00X/lx//fl/+r/zlx/zl+///lxyl/z//wdl/ypod/z+//h/t///zxV0003649",
  "2ABC"]
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints := _decH #[
  "A2B1145132709100C0113300110010024H6B112010024HB1020001020410aWZYbL0XWem00ae00XWW00Xk//",
  "tlV00003492"]
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360)]

@[expose] def hint_kissat_watch_large_clauses : x64Isa.Hints := _decH #[
  "bV2F1H1B81050707003G0A02080005640400051600053618053615000000000010130C000G000C20330D01",
  "340401310101014838330D083808083808080815020401051602310130313O31330D013404013101010148",
  "383N330D08380808380808081502040105163001383730080201010C01040615040G0504040G05240G2404",
  "3G0G0406040C51010G0C334301010C0103010C5104270201010C0108061508040508080405240828083G0G",
  "0806080C51010G0C334301010C0103010C51084CT000000004AB8H6F4E1940101AAB8HM76FI9RG4ESAJ1NM",
  "10An0103AAB8HM76FI9RG4ESAJ1NM18An0100BAB8H6FI9J1RGNMT24EM7SA10BZ01046Y20AB8H6F4EI90600",
  "03AAB8HM7YC06FI9RG4ESAY2L14AY8102A4EY2L6FI9SAM78HRGABYC012Aq0110AAB8HM7YC06FI9RG4ESAY2",
  "L3241AY8350DAB8HM7YC06FI9RG4ESAY2LZ31Z24Z1218DbY810394EY2L6FI9SAM78HRGAB09a000184EY2L6",
  "FI9SAAB8HM71180110A4EY2L6FI9SAM78HaD0RGAB0Ae0002A4EY2L6FI9SAM78HaD0RGAB14Ae0102A4EY2L6",
  "FI9SAM78HaD0RGAB3124Ae0330E4EY2L6FI9SAM78HaD0RGABbE1bG4bF2bL80Eje0002D4EY2L6FI9SAM78Ha",
  "D0RGABbE1bG4bF218Dbe010374EY2L6FI9SAAB8H070001B4EY2L6FI9SAd50d5JAB8Hd17d1M0BXp000014E0",
  "10001C4EY2L6FI9SAd50d5JAB8Hd17d1Md680CZp0002F4EY2L6FI9SAd50d5JAB8Hd17d1Md72d68dCQdB10F",
  "bp0000F4EY2L6FI9SAd50d5JAB8Hd17d1Md72d68dCQdB10Fbp0006K4EY2L6FI9SAd50d5JAB8Hd17d1Me44d",
  "PId72e2PdQGdQKd68dCQdB10Kanp000714E010001AY2LAB8H6F4EI9d50d5JfA7SA0Ak0002DY2LAB8H6F4EI",
  "9fB2SAfA7d50d5JfGIfF10DXu0000DY2LAB8H6F4EI9fB2SAfA7d50d5JfGIfF10DXu0006IY2LAB8H6F4EI9g",
  "88fT4fB2g6KSAfUGfUMfA7d50d5JfGIfF10IXum000T020A1R2306XI227052326c2230332316C4261230123",
  "50F4261230623304434828302368322055220452273B2284C2273A2285522545227364261230I2337M2307",
  "523483227352260H2280N2283522503Y551eH6ZM6XamWkuWWWZuyWXxWXvoWWWWWWXWWzmWWWdnuWZsWZpaWW",
  "WWWWddXvuWWXukXukdWZmyZtXxnudWWWZmyZtWZmyZsWWeWWkWdWaZ+WkWd+L0YWWYaYWeYXWWWeWWWbWWemWW",
  "aWWaeaWmaYWWWmWWWgWWnWWWWWWYaWWWWWWWmWWWWWWWWaWWaeWWWWWWWWWWWWmfWWXWmWeWWWWWYWW00eWWWW",
  "XYXWaXWmWWamWWWmaaYaWWWWYaYWeYXWWWfWWWXWeeaeWWWWXYWWWWgWmWWWWWqWYWWWWYaWWWWqWWWWWqWeam",
  "WWmeeafWWmWXWW00cemWWWuaeWvYaumWWWWWYWWWinWWWXmemXoafnWWWWWWaZZWyuWWeucWeYZmnmiWpWfmeZ",
  "mWWnmiWpmnmiWocWWWmYWXWWfoWceWW00dl////yxz/tz+l//ol//+/ttxt////vtx/lxy///a///z/lltl///",
  "/zvd///Z+/////+d/x////xol//+d////+d/ds/+k/dltiZ+l/z//V00086492ABC"]
@[expose] def ext_kissat_watch_large_clauses : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_extended, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_propagate_unit, hint_kissat_dense_flush_units,
    hint_kissat_watch_large_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
