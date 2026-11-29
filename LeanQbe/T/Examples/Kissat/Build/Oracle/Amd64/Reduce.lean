module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rcx, Reg64.rbx, Reg64.rbp, Reg64.rsi, Reg64.r8, Reg64.rax, Reg64.r13,
  Reg64.r14, Reg64.r15, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx),
  (.flag CondCode.c), (.gpr Reg64.r8), (.flag CondCode.nc), (.gpr Reg64.rbp), (.gpr Reg64.r9),
  (.gpr Reg64.rdi), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r13),
  (.gpr Reg64.r15), (.flag CondCode.z), (.slot 1 .w64), (.slot 0 .w64), (.slot 4 .w64),
  (.slot 2 .w64), (.slot 3 .w64)]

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
  "eM251811050600270C021C040307023005242A3606390902044A3A0500050034233A0A3606020A46360505",
  "12040307020B021024053005242C3606390902044C36050005003423360639090206493905051403070B02",
  "1A000D0D0600000702333909332909090303091309233E0E332E0E0E03030E1909233E0E332E0E0E03030E",
  "1909233E0E332E0E0E03030E1904030705333909332909090303091304050F01D109070531055131010145",
  "09050E0305220405490301050405333E0E0E29733E0E0E29733E0E0E29733E0E0E29410307050405333E0E",
  "0E29410504051G0D0702413141314131413100010705413100050741414141000107154100053E30000000",
  "00340404040213293A0A0A0A0A3606060A07223C05X200000003388A15B03000035B88A11C301014KC5BA1",
  "88343E403025KC5BA188RE10501028KC5BXT0A188Y04Y33RE158Z0105288A11B20101388A1Z3B0300003A1",
  "88Z3B343A30301488Z3BA1ZBA1040102788Z3BaD0A1aG4aJ3ZBA157XG1047bLDbM6bMHbO05BbIA88070000",
  "7bLDbMH5BbIAA188bO014701007bLDbMH5BbIAA188bO0147010545B88bMHbLD16401008bO05BbMHbLDbIAf",
  "LIfKF883C6480300BfMCfN65BbMHbLDfO4bO0bIAfLIfKF880B0000BbO0fMCfN65BbMHbLDfO4bIAfLIfKF88",
  "11B0100BbO0fMCfN65BbMHbLDfO4bIAfLIfKF8811B0103BfN6fMC5BbMHbLDfO4fLIfKFbO0bIA8829EB0200",
  "BfMCfN65BbMHbLDfO4bO0bIAfLIfKF88339EB0303BfN6fMC5BbMHbLDfO4bO0bIA88fLIfKF0B0000BfN6fMC",
  "5BbMHbLDfO4fLIfKFbO0bIA88213B0201BfN6fMC5BbMHbLDfO4bO0bIA88fLIfKF11B0100BfN6fMC5BbMHbL",
  "DfO4bO0bIA88fLIfKF11B010835B88kID03000045BkID88kG6104010045BkID88kG6104010535B88kID103",
  "010035B88kID103010035B88kID10301043A1885B1C301005A1885Bn9CnCE105G1006A1885Bn9CnCEnR410",
  "6G10402004cV2315aG2301cA22610cWuZmkuWkXxWZmWZvy+kWWzuWZtptptptWWWXsuzmWWxikzsuzxjnxsxZ",
  "sWWWiWWWlZsWiWYrgsWWmZkkuWYWjvxYWjvxYWjvxYWjvxWWXWWWWzyZpsuXxuddjmWcWWWWWk+XvxiWzyZpsu",
  "WWWZWK0YWaWWWWWWWWWYWYaWWWWWWmWWmWWWWWWWWWWaWWWWWmWWWWWWWWWWWWWWWWYWmWeYWWWWaWeWWWWWmW",
  "WWWWmWWWWWWWWWWWWWWWWWWWWWWWaWXWWWWWWWWWWWWWaWWWamYWWWWWWWWWWWWWYYeWWW00XWYYWWWWeWWWXW",
  "XYWWWWWaeWWgWWWWWWWWXeYeWWWWfeWWWWWWWWWWWWWWWXWeWanWWWWYWbWWWWWeWWWWWgWWWWWWWWWWWWWWWW",
  "WWWWXeWYYWWWWmWWWWWXWWWYYWYYeXWWWeWWWWWWmWWXXaXaY10YWenqaeYcmnWWWXWeaYWWWiWXXmnmnmnmWW",
  "WWYeimWaXaciYeiuamvmfXoWWWaWWWXXoWaWmWWYWWZjcaWXWjqumWjqumWjqumWjqumWYeWWWWkkXnoeWyyZZ",
  "amWYWWWWWddWuvaWkkXnoeWWWWW00Xy/xv////l///y/zv/////td//X////////yhvd////ad////////////",
  "///y/d/oyml//v/m////td/////X////////////////////yl/vv+Z/+Z//yt/yd//vx/xxdzX//X//+h/+Z/",
  "/yzpzpuL00026230789"]
@[expose] def ext_kissat_sort_reducibles : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reduce : x64Isa.Hints := _decH #[
  "fJ310118010505100512040A0A0400020G043A060A0409000401020G041832221G021G2G22100511070101",
  "0532032G1A191B1D10161E110125300000053210050004074115181D1E1011100G02051501056A12050A01",
  "05254G040A010400056606000512000415320005010000040104010405006A0B0601090005630300051200",
  "1532000501010101012204051G04050002060909061G04050A0A07020405070704051504052F0405120A07",
  "0A0A1500340101040A060901040A060901040A060901040A060901040701010405060A0606060909050G12",
  "0A060901040A240A0A0101040104210504070000040A0A01000A221521341G000504040431010400052G22",
  "2G2G13161B0E101A091101253000000532100500040741152G0G0G1G021G12080G081B222B122021070001",
  "07221014000012XA00180010034C5JA8143010144CA85JB1104010044CA8B15J104010234CA85J30413030",
  "324C5J182010124C5J02000314C181010134C5JXLI1H3010644CY6H5JXLI040001AYLDYREYJBYH9YP6YFA4",
  "CY6H5JXLI11A0101BYLDYREYJBYH9YP6YFA4CY6H5JXLIZ210B000594CZR8ZVEY6H5Ja1KXLIZTDa3L149010",
  "4A4CZR8ZVEY6H5Ja1KXLIZTDa3La5014A010594CZR8ZVEY6H5Ja1KXLIZTDa3L1490100AaR4ZR84CZVEY6H5",
  "JZTDa3La1KXLI0A0005Bb3Ab414CZR8ZVEY6H5Ja1KXLIZTDa3L10B0100B4CZR8ZVEY6H5Ja1KXLIZTDa3LbM",
  "0b410B000264CY6H5JZR8ZTDXLI1F601009ZR84CZVEY6H5JZTDa3La1KXLI2F490201DcAFZR84CZVEY6H5Jc",
  "FBZTDa3La1KcEAcB4XLI11DXW0103FcG6cH1ZR8cB4cEAcAF4CZVEa1KY6H5JcFBZTDa3LXLI10FG100FcAFZR",
  "84CZVEY6H5JcFBZTDa3La1KcEAcB4XLId20cH10FXW0006EcAF4CZR8ZVEa1KY6H5JXLIdF1cFBZTDdO0a3LcE",
  "A0EgW0003CZR84CZVEY6H5JZTDa3La1KXLIdF1cAFcFB0C0000EcAF4CZR8ZVEa1KY6H5JXLIdF1cFBZTDdO0a",
  "3Le3A0EYW00094XLI4CY6H5J04000184CY6H5JZR8ZTDeLFXLIf001A8010184CY6H5JZR8ZTDeLFXLIf0024A",
  "80200B4CY6H5JZR8ZTDeLFXLIf00fS4fR1fVA0B000374CY6H5JZR8ZTDeLFXLI1A7010284CY6H5Jh7AZR8ZT",
  "DeLFXLI108010524CY6H182010034CY6HXLI0300023XLI4CY6H0300049iKEiP9iJBiH6iOAiF3XLI4CY6H11",
  "90101BiKEiP9iJBiH6iOAiF3XL8XLI4CY6Hj010B000534CY6HXLI0300073k784Ck8B0300013k784CkEB030",
  "0012k784C11201023k784CkR1103010B0202A72344XV230364160316G41603160416131604160316041603",
  "160416031604160316YF43313264eE51XP51YO59X051fWfWWwmgmiWWWWWWmYdmWnuZXoggpWvnmWdWWhsWeW",
  "WWWWWWaWWWWWWWWWWWWiWmWWWWWaWWWmYWWZmXW/mXneWWWkWYX/WW+WWWY/mWWargXZuWeyXmvgrgiiWWepZW",
  "WWZZeWWWWWWWWH0aWXWXWWgWWWWWeWaaaYWWWWWWWWaWmWWeWWmWWWWWWWWXWWWWWWWWWWaeWmYanYeaWWmmYW",
  "WWeaWWWWWWWWWXWmWWWWYWmWWWWWnaWWWaWYYYXWWWWWWWWWWWWeaWWeeWYWWWWnWW00YWYYYWWmWmWXWYoqWa",
  "WYYYXWYWWWaXYYWeWWamWemWXaWWWWeqWeWWWWWWWYaWfXYenaYeWefXaWWaYYeWaWWWWWWmeamWeXWeWeqWae",
  "omWWYWXXXWmXWWWWmWWnYaaYXeaaWXWWYWemq00nWWWXWWWWWWWWWWpWWXYWWbWWWmYWWXiXWWWWWWaWWaWWWW",
  "WWWWiWWWWWeWmWYimWmWWXWYWWavWWYWWYWimWWWWWWWemWWWmWWWWWWWaWWWWWWWWWWWWWaWWW00dx/xxx/+/",
  "+/Zz/uud/p/vxxz/x///tzxx/d//o//k//ut///lkd/i/////zpxt/jzxkztxl/ljzt/dtxxW/p/yZ/y+/lsX/",
  "dz/l/ct/nke///v/yzz+/z///++/+yhttxyltt/r/thzk+tV00056230789"]
@[expose] def ext_kissat_reduce : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("kissat_sort_reducibles", [i64, i64], []), 72),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_sparse_collect_impl", [i64], [i64]), 536),
   (("kissat_compact", [i64], [i64]), 1112),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_purge : x64Isa.Hints := _decH #[
  "YA32221G022G1316181B101A19110125300000053210050004074115183105260A030A0005690900051200",
  "153200050300000000130700071200071G000706010133030100072G0G0G1G02C00100010014C01000114C",
  "01000314C0100017OBU9M8K6SAI34C11701018OBU9M8K6SAI34CX5108000514C01000024CXU8142010154C",
  "XU8Y14Y66Y2110581036Y83Y214CXU8Y14Y66106X010064CXU8Y14Y66Y21YP006800914C0100010202A1a4",
  "51XWXuWYWeWWWXuWmluXmjWnyWakWuirgrcWWZ30aYWWWWWaWYWXXXWmWWWWWWWWe80bbeYWWXaamoWWYXXaWY",
  "WYWXWWmmmeWmWWWeXea40auWWWWXWaWeWXceWmWWWaeWWWeWWWWWWWW00Z/nmlx//zts+v/pxzzmlv/x/y/+k+",
  "/l+////lyltN00003230"]
@[expose] def ext_kissat_reduce_purge : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_sparse_collect_impl", [i64], [i64]), 536)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_reducible_less,
    hint_kissat_reducible_sift, hint_kissat_sort_reducibles, hint_kissat_reduce,
    hint_kissat_reduce_purge]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_sparse_collect_impl", [i64], [i64]), 536),
   (("kissat_compact", [i64], [i64]), 1112),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce
