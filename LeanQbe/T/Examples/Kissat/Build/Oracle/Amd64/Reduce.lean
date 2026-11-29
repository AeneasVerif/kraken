module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rcx, Reg64.rbx, Reg64.rbp, Reg64.rsi, Reg64.r8, Reg64.rax, Reg64.r13,
  Reg64.r14, Reg64.rdi, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx),
  (.flag CondCode.c), (.gpr Reg64.r8), (.flag CondCode.nc), (.gpr Reg64.rbp), (.gpr Reg64.r9),
  (.gpr Reg64.rdi), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r13), (.gpr Reg64.r14),
  (.flag CondCode.z), (.slot 0 .w64), (.gpr Reg64.r15), (.slot 4 .w64), (.slot 2 .w64),
  (.slot 3 .w64), (.slot 1 .w64)]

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

@[expose] def hint_kissat_reducible_less : x64Isa.Hints := _decH #[
  "A6000310102034430050510015001000Xxud7000XW00yyZ30d/ydV00000"]
@[expose] def ext_kissat_reducible_less : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reducible_sift : x64Isa.Hints := _decH #[
  "X24006073405202839093101020048310504050430263909310102014939050510060740000000034A537B",
  "306C3030144A537BDC14401027XF44A537BXI0XL6DC157XG101020010XxuddjmZtmkkxW00YWWWWWWWWWWWW",
  "We00aWWWXWWWWWWYWWWa40yyZZamXvuccfW00Zpyd/yd//vl/ul//pJ00003230"]
@[expose] def ext_kissat_reducible_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_reducibles : x64Isa.Hints := _decH #[
  "eG251D11050600270C021C040307023005242A3606390902044A3A0500050034233A0A3606020A46360505",
  "12040307020B021024053005242C3606390902044C36050005003423360639090206493905051403070B02",
  "14000E0E0600000702393C0C392C0C0C09090C190C293808392808080909081C0C29380839280808090908",
  "1C0C293808392808080909081C03090705393C0C392C0C0C09090C190305D1030705310551310101450905",
  "08030522490301050702393808082379380808237938080823793808082341030705333808082941052C05",
  "1F0A0702413141314131413100010705413100050741414141000107154100053830000000003404040402",
  "13293A0A0A0A0A3606060A07223C05X30000000338DA15B03000035B8DA11C301014KC5BA18D3438403025",
  "KC5BA18DR810501028KC5BXT0A18DY04Y33R8158Z010528DA11B2010138DA1Z3B0300003A18DZ3B343A303",
  "0148DZ3BA1ZBA104010278DZ3BaD0A1aG4aJ3ZBA157XG1047bLEbM6bMGbO05BbI48D0700007bLEbMG5BbI4",
  "A18DbO013701007bLEbMG5BbI4A18DbO0137010545B8DbMGbLE16401006bO05BbI4bMGbLE8D3A6C603009f",
  "KAfL65BbO0fMCbI4bMGbLE8D0900009bO0fKAfL65BfMCbI4bMGbLE8D11901009bO0fKAfL65BfMCbI4bMGbL",
  "E8D11901039fL6fKA5BbMGbLEfMCbO0bI48D298902009fKAfL65BbO0fMCbI4bMGbLE8D3398903017bO05Bb",
  "I48DbMGbLEfMC26A702019fL6fKA5BbMGbLEfMCbO0bI48D0900009fL6fKA5BbMGbLEfMCbO0bI48D2139020",
  "19fL6fKA5BbMGbLEfMCbO0bI48D11901009fL6fKA5BbMGbLEfMCbO0bI48D119010635B8DkEA03000045BkE",
  "A8DkC6104010045BkEA8DkC6104010535B8DkEA103010035B8DkEA103010035B8DkEA10301043A18D5B1C3",
  "01005A18D5Bn5Cn88105G1006A18D5Bn5Cn88nN4106G10302004cV2305gG22600ZWiXudiWdWzmXuWXy+ldW",
  "WkyWXxvxvxvxmWWWjsdiWZjnxsxZtjsdkxikuWWcWWZuzmZWWrgrmWmZkkuWYWjvxYWjvxYWjvxYWjvxWWXWWW",
  "WzyZpsuXxuddjmWcWWWWWk+XvxiWzyZpsuWWWZWK0XWYWWWWWWWWWXWXYWWWWWWeWWeWWWWWWWWWWaaWWWWeWW",
  "WWWWWWWWWWWWWWWeWemWWWXWYWWWWWmWWWWWmWWWWWWWWWWWWWWWWWWWWWWWaWXWWWWWWWWWWWWWaWWWamYWWW",
  "WWWWWWWWWWYYeWWW00mXXWWWWaWWWWmWnWWWWWYaWWbWWWWWWWWWqYYWWWWbWWWWWWWWWWWWWWWWgaWaeWWWWm",
  "XeWWWWeWWWWWgWWWWWWWWWWWWWWWWWWWWXeWYYWWWWmWWWWWXWWWYYWYYeXWWWeWWWWWWmWWXXaXaY10XWaewY",
  "aXZeemWWWmaYXWWWcWWmueueueuWWWWWoZaWmamvmfXpWoZcXaceWWYWWWeimXWaWWWmWZjcaWXWjqumWjqumW",
  "jqumWjqumWYeWWWWkkXnoeWyyZZamWYWWWWWddWuvaWkkXnoeWWWWW00+lzy////t///+l+y/////xp//m////",
  "////+bvv////m////////////////Zp/taZ//+lyd////d/////X////////////////////yl/vv+Z/+Z//yt",
  "/yd//vx/xxdzX//X//+h/+Z//yzpzpuL0001523078"]
@[expose] def ext_kissat_sort_reducibles : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reduce : x64Isa.Hints := _decH #[
  "f6310118010505100512040A0A0400020F043A060A0409000401020F041832221F021F2F22100511070101",
  "0532032F1A191B1E10161D110125300000053210050004074115181E1H1011100F02051501056412050401",
  "05254F0A04010A00056606000512000A153200050100000A010A010A050025440D06010B00056909000512",
  "00153200050101010101221F0002060909061F04040702070715231A05120A070A0A1500340101040A0609",
  "01040A060901040A060901040A060901040701010405060A0606060909050F120A060901040A240A0A0101",
  "040104210504070000040A0A01000A221521341F04040431010400052F222F2F13161B0D101A0911012530",
  "00000532100500040741152F0F0F1F021F12080F081B222B12202107000107221014000012XC0018001003",
  "4C5IA8143010144CA85IB1104010044CA8B15I104010234CA85I30413030324C5I182010124C5I02000314",
  "C181010134C5IXLJ1K3010644CY6K5IXLJ040001AYLEYRDYJBYH9YP6YFA4CY6K5IXLJ11A0101BYLEYRDYJB",
  "YH9YP6YFA4CY6K5IXLJZ210B000594CZR8ZVHY6K5Ia1GXLJZTEa3L1A90104A4CZR8ZVHY6K5Ia1GXLJZTEa3",
  "La501AA010594CZR8ZVHY6K5Ia1GXLJZTEa3L1A90100AaRA4CZR8Y6K5IZVHZTEa3La1GXLJ0A0005Bb34b41",
  "4CZR8ZVHY6K5Ia1GXLJZTEa3L10B0100B4CZR8ZVHY6K5Ia1GXLJZTEa3LbM0b410B000264CZR8ZTEY6K5IXL",
  "J1B6010094CZR8ZVHa1GY6K5IXLJZTEa3L23A90201DcB34CZR8ZVHa1GY6K5IXLJcGDZTEa3LcF4cCA11DYW0",
  "103FcH6cI1ZR8cCAcF4cB34CZVHa1GY6K5IcGDZTEa3LXLJ10FG100FcB34CZR8ZVHa1GY6K5IXLJcGDZTEa3L",
  "cF4cCAd30cI10FYW0002A4CZR8Y6K5IZVHZTEa3La1GXLJdG113A0102EcB34CZR8ZVHa1GY6K5IXLJdG1cGDZ",
  "TEdL0a3LcF40EgW0002C4CZR8Y6K5IZVHZTEa3La1GXLJdG1cB3cGD0C0000EcB34CZR8ZVHa1GY6K5IXLJdG1",
  "cGDZTEdL0a3LdU40EYW00064XLJ4CY6K5I04000184CZR8ZTEY6K5IeBBXLJeM01A8010184CZR8ZTEY6K5IeB",
  "BXLJeM024A80200B4CZR8ZTEY6K5IeBBXLJeM0fI4fH1fLA0B000374CZR8ZTEY6K5IeBBXLJ1A7010284CZR8",
  "ZTEY6K5IeBBgTAXLJ108010294CZR8ZTEY6K5IeBBgTAXLJh0009000224CY6K182010034CY6KXLJ0300023X",
  "LJ4CY6K0300049i8DiD9i7Bi56iCAi33XLJ4CY6K1190101Bi8DiD9i7Bi56iCAi33XL8XLJ4CY6KiK10B0005",
  "34CY6KXLJ0300073jR84CjSB0300013jR84Ck2B0300012jR84C11201023jR84CkF1103010B0202972344XV",
  "232364160336G41603360416133604160336041603360416033604160336YF43113064eE51XQ51Y159X051",
  "fWfWWwmgmiWWWWWWmYdmWnuZXoggpWvnmWZmYzmYWWWWWWWXWWWWWWWWWWWWXnWWWXWWYaWWdWYX/WZXeWWWkW",
  "YX/WW+WWWY/mWWargXZuWeyXmvgrgiiWWepZWWWZZeWWWWWWWWH0aWXWXWWgWWWWWeWaaaYWWWWWWWWaWmWWeW",
  "aWWWWWWWWWeWWWWWWWWWXYWaWmaaWaemWWmeWWWWWWWWWXWmWWWWYWmWWWWWnaWWWaWYYYXWWWWWWWWWWWWeaW",
  "WeeWYWWWWnWW00YWYYYWWmWmWXWYoqWaWYYYXWYWWWaXYYWeWWaWYaWWfWWWWYbWYWWWWWWWWnWYYeoYWYaeWW",
  "eaamWeWYWWWWmeamWeXWeWeqWaeomWWYWXXXWmXWWWWmWWnYaaYXeaaWXWWYWemq00nWWWXWWWWWWWWWWfmWem",
  "WXeWWaWmWWhWeWWWWWXWWWmWWWWZWWWWmXWWavWXWWWXWYWWavWWYWWYWimWWWWWWWemWWWmWWWWWWWaWWWWWW",
  "WWWWWWWaWWW00dx/xxx/+/+/Zz/uud/p/vxxz/x///tzxx/d//t/xt/+b///xxn/xd/////i+z/xxkxx/xtl+l",
  "ltsX/d/xx/y+/lsX/dz/l/ct/nke///v/yzz+/z///++/+yhttxyltt/r/thzk+tV0005623078A"]
@[expose] def ext_kissat_reduce : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 88),
   (("kissat_sort_reducibles", [i64, i64], []), 56),
   (("f64u_log10_u64", [i64], [i64]), 8),
   (("f64u_div", [i64, i64], [i64]), 24),
   (("f64u_sub", [i64, i64], [i64]), 8),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 776),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_purge : x64Isa.Hints := _decH #[
  "Y432221F022F1316181B101A1911012530000005321005000407411518310523060A060005690900051200",
  "153200050A000000001A07121F03010133030100072F0F0F1F02D00100010014C01000114C01000314C010",
  "0017OBU9M8K6SAI34C11701018OBU9M8K6SAI34CX5108000514C01000024CXU8142010154CXU8Y14Y63Y21",
  "10581036Y8AY214CXU8Y14Y63106X010064CXU8Y14Y63Y21YP006800244CXU8Y14Z6004000414C01000102",
  "0291a451mWkWemWWXuWmluXmjWnyWakWuirgrcWWZ30XYaWWaYWWWWWaWYWXXXWmWWWWWWWWe80YoqXWWWnYWW",
  "YXXaWYWYWXWWmmmeWmWWWeXea40XcWWXWaWeWXceWmWWWaeWWWeWWWWWWWW00X/uudz//+zv/pxzzmlv/x/y/+",
  "k+/l+////lyltN00003230"]
@[expose] def ext_kissat_reduce_purge : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_reducible_less,
    hint_kissat_reducible_sift, hint_kissat_sort_reducibles, hint_kissat_reduce,
    hint_kissat_reduce_purge]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 88),
   (("f64u_log10_u64", [i64], [i64]), 8),
   (("f64u_div", [i64, i64], [i64]), 24),
   (("f64u_sub", [i64, i64], [i64]), 8),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 776),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce
