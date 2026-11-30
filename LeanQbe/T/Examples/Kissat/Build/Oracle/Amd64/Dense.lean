module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rdi, Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rax, Reg64.rcx, Reg64.rdx,
  Reg64.r14, Reg64.r9, Reg64.rbp, Reg64.r13, Reg64.r15]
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
  "a8462626292626163105130616361313262616310513061651101101961A0A073B130C3101052D10380805",
  "01052D01050701010B010106010E0F11370701010C010406190505000805000008051905100822023G0G02",
  "06040C580109050G0C334301010C090501090503040C510209051905270800070105620201051601153601",
  "0500000000001015M00110010024H5B02000334H5BH9113010134H5BH903000234H5BH903000524H5B0200",
  "0424H5B02000224H5B02000554HY3IY8JY50Y5K11501015Y3IY8JY5K4HYJ10500028Y3IY8JY5K4HYJLYQBY",
  "LAYM708b000074HYJLYQBYLAY3IY8JY5K074000AY34Y3IY82Y8JY5K4HYJLYQBYLAYM711Aq010794HYJLYQB",
  "ZUEZVFYLAY3IY8JY5K199C10014H010001B4HYJLYQBZUEZVFYLAY3IY8JY5Ka09a570BXWC003E4HYJLYQBZU",
  "EZVFYLAY3IY8JY5Ka09a67a57aB4aA10EYWC000E4HYJLYQBZUEZVFYLAY3IY8JY5Ka09a67a57aB4aA10EYWC",
  "008I4HYJLYQBZUEZVFYLAY3IY8JY5Ka09b72aS0a67b5MaT8a57aB4aA10IXeWC00B4Y3IY8JY5K4H10401036",
  "cP8cQ0Y3IY8JY5K4H11601006Y3IY8JY5K4HdB1cQ006000704023041ZV2335E431534692325E2273X92282",
  "XP23091iI51YWWXuWmluWWWWWZsWWWWWZuyWWZsWZpaWWWWWWWXuWWWWZWXucXuYyWl/beYebWYWZoXpWWXeWm",
  "Wymixci30eWWaYWWWWWWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWmWYWaWWWmYeWWWWWXWWWWWWWWWWYaWWWWaW",
  "XWWWW80aWWYXXaWYWWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWeWXaYeWeeXaWWmWWWWWWWaqeaYafXWWXbYXWn",
  "Wem40aWeWXceWWWWWXoaWWWWWuaeWXoafnWWWWWWWWmyWWmWWWWyWWmWimWWWWWWWWWWWWWWWWWWWWWWWWWWW0",
  "0X/t/pxzzmlv//v/d//cy/b/tz+kl//a///px++y+z///l/ytvl/llzt/+////////sdltxtjz//znxz+z/k/N",
  "000564A2B8C"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1144)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "5430303130330011001001490100022497H020002020A1420450XYWWW50XW00bWr0000l/r+nV000024A"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_search_propagate", [i64], [i64]), 1048)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_resume_sparse_nosort", [i64], [i64]), 1080)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints := _decH #[
  "ZP271202070C1G2N10171F3101390909D53008160C2E0A0E01150707003416050401053830000501052D03",
  "01050B0C0105010101040523030501230500001C180C0826070B0E070404016601060113260101A1014505",
  "05053B010C2D0O0E0E1C140C0A26040404040404016601060113260101A1014505050555B0011001020000",
  "00094HAPX19DG92MFMLK7KM119010094HAPX19DG92MFMLK7KM1190107BXRA4HAPX19DG92MLKMYA4Y17Y2J0",
  "BXW00009XSE4HXRAAPX19DG92MLKM2BF90200DXRA4HAPX19DG92MLKMYA4Y17Y2JXSEY643BF1DbW030GGXRA",
  "4HAPX19DG92MLKMZ9Fa07a1JZJ0a24ZVEZUBZTI0G0002FXRA4HAPX19DG92MLKMZ9Fa07a1JZJ0a24ZVEZUB0",
  "F000BJXK84HAPX19DG92MFMLK7KMbCBc1Kc2QbKEc34c0IbVJbURXJ00JeXW0002HXK84HAPX19DG92MFMLK7K",
  "MbCBc1Kc2QbKEc34c0IbVJ0HXW000X002041F236302303123282225642276XE2316XI42822307428223084",
  "282230H233312310S2273G2271A4282230342822303428223034282230742822300428223002230R237002",
  "310023300234002350S22673225112253A226532264O22360reWWXscxrmieWdsWXmoWuWYqWWWxZjwucaWZx",
  "WWufWZWWWWWWWZWXuWbuacYid//Zprfq20XWWXYaeWWWWWXWemWWWWWWWWWWnYaWWWWWWmaeWWWWWXWYWeWYWe",
  "WaWWWWWWWWWWWWWWWWW00mWWnYaWWWWWWmaeWWYYabYWWWenYWWWWWWeYaWWXXYWqXgaWXaaqYeWneWeWqWeWW",
  "WWWYX00YWWWWWWWWoWWWWWWWWWWWWXWWWWWWWWfWWWWWWWWWmWWWWWWyeWvWYWaWWWfnWWW00Z+//+zxt////+",
  "+/tl//xxtnu///kzx/////llxt//zzx+tzZt/ypodvl+jl/d+t/l/////xzV000864A2B8C"]
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "82931151313032701200110010024H69020001020410ufaT0mXWm00me00eWW00d/uxlV000024A"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 120)]

@[expose] def hint_kissat_dense_propagate_unit : x64Isa.Hints := _decH #[
  "YV31011H000C2S11191E0741013F0F0F15370A160C200A0008080116340630373D0301050G0C0105010101",
  "040105230305010101040115173O03152538083404041541160C210801070702163G1605213D0C0510303D",
  "0105050201010G010515C0011001027AHLEJ94BH8HLB007000074BHLBJX2FAHLEJ9117010074BHLBJX2FAH",
  "LEJ91170104BXGA4BHLBJX2FAHLEJ9XQ4XJ8XKM0BXe0000B4BXGAHLBJX2FAHLEJ9XQ4XJ8XKM2G2BXe0200B",
  "XGA4BHLBJX2FAHLEJ9XQ4XJ8XKM3G21BXe030H00000005ZN4AHLEJ94B18501005ZN4AHLEJ94B18501049a5",
  "8ZN4AHLEJ94BaFGa87a9209g00009a58ZN4AHLEJ94BaFGa87a92119g010602021M23254227262316J2305Z",
  "822520dkWWzmbvWibueyyXWWdWmWWWWWWWWWZtWkeZXcYddoqu90maWWmWWXWWYWWWWWWWWWmaoWWYeWaWmWYW",
  "eWWWWWWWWWWWWWW00eYWWgeWWrWXeYWXeWmWWeYXeWXWWYqeWXaaqWXWmWgWaWWWXY00eWWXdWWamWuaaWeYie",
  "WWWXWWWmWWXWWWWWpmcXXWYWpYmWW00X/lx//fl/+r/zlx/zl+///lxyl/z//wdl/ypod/z+//h/t///zxV000",
  "364A2B8C"]
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints := _decH #[
  "A2B1145132709100C0113300110010024H6B112010024HB1020001020410aWZYbL0XWem00ae00XWW00Xk//",
  "tlV000034A2"]
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360)]

@[expose] def hint_kissat_watch_large_clauses : x64Isa.Hints := _decH #[
  "bT2F1H1B88050404013G0A0007010562020105160115360105000101010111130C010G010C20330D013707",
  "01310101014838330D083808083808080815020701051602310130313O31330D013707013101010148383N",
  "330D08380808380808081502070105163001383732080100000C00040615040G0504040G05240G24043G0G",
  "0406040C58000G0C334300010C0103000C5004270100000C0008061508040508080405240828083G0G0806",
  "080C58000G0C334300010C0103000C50084CT000000004AB8H6F4E1940101AAB8HM46FI9RG4ESAJ8NM11An",
  "0103BT0J8AB8H6FI9RGNM4EM4SA11Bc0100BAB8HM46FI9RG4ESAJ8NMXE10Bn00026XS1AB8H6F4EI9060003",
  "AAB8HM4Y606FI9RG4ESAXSL17AY8102A4EXSL6FI9SAM48HRGABY6012Aq0100AAB8HM4Y606FI9RG4ESAXSL3",
  "271AY8300DAB8HM4Y606FI9RG4ESAXSLYT1YS7YR218DY810394EXSL6FI9SAM48HRGAB09a000184EXSL6FI9",
  "SAAB8HM41180100A4EXSL6FI9SAM48Ha70RGAB0Ae0002A4EXSL6FI9SAM48Ha70RGAB17Ae0102A4EXSL6FI9",
  "SAM48Ha70RGAB3127Ae0300E4EXSL6FI9SAM48Ha70RGABb81bA7b92bF80Eee0002D4EXSL6FI9SAM48Ha70R",
  "GABb81bA7b9218De010374EXSL6FI9SAAB8H070001B4EXSL6FI9SAcV2cVJAB8HcR7cRM0BXp000014E01000",
  "1C4EXSL6FI9SAcV2cVJAB8HcR7cRMd080CZp0002F4EXSL6FI9SAcV2cVJAB8HcR7cRMd11d08d6Qd500Fbp00",
  "00F4EXSL6FI9SAcV2cVJAB8HcR7cRMd11d08d6Qd500Fbp0006K4EXSL6FI9SAcV2cVJAB8HcR7cRMdU4dJId1",
  "1dSPdKGdKKd08d6Qd500Kanp000714E010001AXSLAB8H6F4EI9cV2cVJf47SA0Ak0002DXSLAB8H6F4EI9f51",
  "SAf47cV2cVJfAIf900DXu0000DXSLAB8H6F4EI9f51SAf47cV2cVJfAIf900DXu0006IXSLAB8H6F4EI9g28fN",
  "4f51g0KSAfOGfOMf47cV2cVJfAIf900IXum000T020B1R2305X9226002325c7230332311C421123012350F4",
  "211230623304434929302369322055220452203B2294C2273A2295522645227364211230I2337M23075234",
  "93227352270H2290N2293522601XS51YfWWzmWWWdnuWZsWZpaWWWWWWYWXxWWWWlZmWdiWdceWWWWWWkkZpmW",
  "WZmyZmykWdXudkZtZmkWWWdXudkWdXudiWWmWWkWaZ+WkWd+L0aWWaeaWmaYWWWmWWWeWWnWWWeWWemeXWeaWW",
  "XWWWWmWXYWWWWWWaeWWWWWWXWWWWWWWWWeWWemWWWWWWWWWWWXWoWWXWmWWWWWYWW00mWWWWYaYWeYXWWWfWWW",
  "XWeeaeWWWWaeaWmaYWWWoWWWYWmmemWWWWYaWWWWqXWWWWWXeWaWWWWaeWWWXeWWWWXeWmfWWWmefWWmWXWW00",
  "inWWWXmemXoafnWWWWWWaWWWvYWWWZWnWZaepYWWWWWWeccXvmWWnmiWmadXZWuXcWpWmdWWXZWuXdXZWuXaiW",
  "WXWYWWfoWceWW00k/////vtx/lxy///a///z/lltl////plt+/tv//+f///x++/k/////xol//+dz/////yl/t",
  "////ta///yl////yl+lj/y+/liZ+l/z//V000864A2B8C"]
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
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
