module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rdi, Reg64.r8, Reg64.rcx, Reg64.rbp, Reg64.rbx, Reg64.rsi, Reg64.r13,
  Reg64.r12]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdi), (.gpr Reg64.rdx), (.gpr Reg64.rsi),
  (.flag CondCode.nc), (.flag CondCode.z), (.flag CondCode.c), (.gpr Reg64.r8), (.gpr Reg64.r9),
  (.flag CondCode.nz), (.slot 0 .w64), (.gpr Reg64.rbp), (.gpr Reg64.rbx), (.gpr Reg64.r13),
  (.gpr Reg64.r12)]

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

@[expose] def hint_f64u_msb64 : x64Isa.Hints := _decH #[
  "R100102000103040200010304020001030402000103040300050100001P51000000XWWWW00a////V00000"]
@[expose] def ext_f64u_msb64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_round_pack : x64Isa.Hints := _decH #[
  "YR260507050301010302080901030208090103020809010302080901030501010103070104000103020103",
  "020809010302080901030208090103050202020101130A0404022607000405061A040615000405061A0405",
  "04020522040070010001010224002032YB2YC4020002010001001YG40100050224002002YB2YQ402000102",
  "0012X351T51YWWWXWWWXWWWWWWWWWWWWW00mWmWWWeYeWWWWWWWWWWWWWf00eeagaaYbXaWWWWWWWWWWWWWaL0",
  "vWWWWWXWWWWWW00l/ddtZtpxnztty////+a/////s500000"]
@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := []

@[expose] def hint_f64u_add_slow : x64Isa.Hints := _decH #[
  "S2606070004020503010801010804040201050A0000110A040414150020010001043L2D3I814301000aWWW",
  "W00eWWW00aWWbWWe50ZWWmW00d/pk/q/+i500000"]
@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_add : x64Isa.Hints := _decH #[
  "XD2502040100060500050202020403030404100A0300000304020402000103000400050003050003000100",
  "0300001001000101020010XWWW0000Xb00YWWWuWW00X//ip/zt/yrP00000"]
@[expose] def ext_f64u_add : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16)]

@[expose] def hint_f64u_sub : x64Isa.Hints := _decH #[
  "U2506000905030108010108010408040408000901050A0404120A0808141020010001043N0B3GB1830102G",
  "2302J22300XWWWWW00aWYWWWW00XeWWY50uWeaW00Z//tzd//pH00010"]
@[expose] def ext_f64u_sub : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_mul : x64Isa.Hints := _decH #[
  "ZF260600010505030208020804090400010003000003090101000309010100030901010003090101000305",
  "00000002050123000008030910090308100803091009030810080500000004050120020304080204000203",
  "021A040003001A040400030203020204070210050101100A040430010001042J4G8221202021XM22411020",
  "EO2300423130432323102232223130432323102232223130432323102232223130432323102232722302XG",
  "51X351YWWWXWmWWWXXXXWWWWWWWWWWWW00aWWWWWWYWWW00aYWWWWWWeWWWWWWaWWWWWWWWg50XmWeWWWWWWmW",
  "WWWWWeWWWWWWWW00l/lpx/hz///kl/////td///////hL00030"]
@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_div : x64Isa.Hints := _decH #[
  "ZE2606010C0002030203040808010C0400000C040D090D0C0004090D0C0004090D0C000409040C05000000",
  "02090400040C31000001030D090001030D090001030D090001030D09000105000001080127000A0D030D0C",
  "3D0C330409020300000107200103050D1C0C050000140A000460010001023JBH8E3324C303013JBXOCXM22",
  "81302012YN8JB30DC203012Z4CZ3D230202003Z4CZ3DYN8330130301G23044XB51X451A5l///////////V0",
  "51XWWWWWWWWWWWWWWWWWWWWWWWW00eWWWaWWWWWWeWWWWWWYWW00YWmaWWWYWWWWWWWWWWWWWWWW50umWWWWWW",
  "XWWWWWWWeWWWWWWW00X/tv+/p//Xxy///////d///////L0001254"]
@[expose] def ext_f64u_div : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_inv_u64 : x64Isa.Hints := _decH #[
  "YQ16060100000103040800010304080001030408000103040800010500000116050301030302030307061A",
  "010302040002300701080003070A3500030409030808010A20040413040203080400010414000402000001",
  "0411000000500100010303024003012X10X710200051XQB283102002XQBXO2318320302Y42300X523001T5",
  "1XWWWaWWWWW00YWWWWWWWeWYWWWWWW00XWWbWmWYbWXeWWWWW50cWnWeWWaWWWWmWWhWYmWWWW00d/+////y/x",
  "r+/xxn/zkl////100010"]
@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_f64u_from_u64 : x64Isa.Hints := _decH #[
  "XM1601000001030408000103040800010304080001030408000105000001070403040402040407061A0304",
  "02000103210300000201020030010001020213002003X11X00X430300001R51mWWWWWWW00aWWWWWWW00XYm",
  "XWWWWW10YWeWWbmaWWWW00l//zzu/zp////P00000"]
@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_to_u64 : x64Isa.Hints := _decH #[
  "C100701050202010303000200100100010000000I0Ym00d/yB00000"]
@[expose] def ext_f64u_to_u64 : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : x64Isa.Hints := _decH #[
  "M20020104030001020804080408030403000201020802000000000mW00d///V00000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_f64u_log10_u64 : x64Isa.Hints := _decH #[
  "b317010000010304080001030408000103040800010304080001050D0D0001010302003100030100090409",
  "04030903010000040000030002040301000208071D020D000D0100030D0402040204010201000003000400",
  "06070403030402080903040208090304020809030402080903040503030300040404010206030000030402",
  "080003040208000304020800030402080003050000000304060402300A0100040A000440010001011X0D12",
  "101001X0D30281030103412003003R51YS51X45100eWWWWWmWWWWWWWWWWW00XWWWWWWWbWWWWWeWWWWWWWWW",
  "WW10XaWWWWWWnWWWWWWWaWWWWWaoeWbaWWWW00ltltp////v/y////+n/////d//////p////P000015"]
@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_nlogpown : x64Isa.Hints := _decH #[
  "XS2502021A3107160100000103040800010304080001030408000103040800010500000107040304040E04",
  "0407061A030408000100210001100E010E01500100010014E121010034E5C9F22D302041G2210102004G2X",
  "D1XC0XG30400030404607132080420102159X751eWWWWWWWWWW00YWWWWWWWWYW00neWmWWWWWnWG0YWaWWYu",
  "YWWWWWWW20X///++yl+v////yy+P000045487"]
@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_get_watermark4 : x64Isa.Hints := _decH #[
  "23A1010010001000J0004000lN00000"]
@[expose] def ext_kissat_get_watermark4 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_set_watermark4 : x64Isa.Hints := _decH #[
  "14A1000000000J0004000lN00000"]
@[expose] def ext_kissat_set_watermark4 : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_f64u_msb64, hint_f64u_round_pack,
    hint_f64u_add_slow, hint_f64u_add, hint_f64u_sub, hint_f64u_mul, hint_f64u_div,
    hint_f64u_inv_u64, hint_f64u_from_u64, hint_f64u_to_u64, hint_u64_mul128,
    hint_f64u_log10_u64, hint_kissat_nlogpown, hint_kissat_get_watermark4,
    hint_kissat_set_watermark4]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64
