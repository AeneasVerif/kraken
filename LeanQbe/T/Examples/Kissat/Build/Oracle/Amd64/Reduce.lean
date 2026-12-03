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
  (.gpr Reg64.rdi), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r14), (.gpr Reg64.r13),
  (.flag CondCode.z), (.slot 0 .w64), (.gpr Reg64.r15), (.slot 4 .w64), (.slot 1 .w64),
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
  "eD251811050600270C021C040307023005242A3606390902044A3A0500050034233A0A3606020A46360505",
  "12040307020B021024053005242C3606390902044C36050005003423360639090206493905051403070B02",
  "1A000D0D060000333909332909090303091409233E0E332E0E0E03030E1909233E0E332E0E0E03030E1909",
  "233E0E332E0E0E03030E190403070533390933290909030309140405D10907053105513101014509050E03",
  "0522040549030105333E0E0E29733E0E0E29733E0E0E29733E0E0E29410307050405333E0E0E2941050405",
  "1F0D4131413141314131000107054131000541414141000107154100053E3000000000340404040213293A",
  "0A0A0A0A3606060A07223C05X200000003388A15B03000035B88A11C301014KC5BA188343E403025KC5BA1",
  "88RE10501028KC5BXT0A188Y04Y33RE158Z0105288A11B20101388A1Z3B0300003A188Z3B343A30301488Z",
  "3BA1ZBA1040102788Z3BaD0A1aG4aJ3ZBA157XG1046bLDbMGbO05BbIA880600007bLDbMG5BbIAA188bO014",
  "701007bLDbMG5BbIAA188bO0147010345B88bMGbLD16401006bO0bMGbLD5BbIA883C64603009fICfJ6bMGb",
  "LDfK45BbO0bIA880900009bO0fICfJ6bMGbLDfK45BbIA8811901009bO0fICfJ6bMGbLDfK45BbIA88119010",
  "39bO0fJ6fICbMGbLDfK45BbIA8829E902009fICfJ6bMGbLDfK45BbO0bIA88339E903039fJ6fICbMGbLDfK4",
  "5BbO0bIA880900009bO0fJ6fICbMGbLDfK45BbIA88213902019fJ6fICbMGbLDfK45BbO0bIA8811901009fJ",
  "6fICbMGbLDfK45BbO0bIA88119010535B88kCD03000045BkCD88kA6104010045BkCD88kA6104010335B88k",
  "CD103010035B88kCD103010035B88kCD10301033A1885B1C301005A1885Bn0Cn3E105G1006A1885Bn0Cn3E",
  "nI4106G10302004cU2305gC22605dM6O6O6O6X06cWuZmkuWkXxWZmWZvy+kWdkWWzyzyzyzuWWxikuWWjsdkx",
  "ikzsuzxjnxWXmWWXykuXmWgrguWeXtdiWXWcyznWcyznWcyznWcyzmXWWWWzyZpsuXxuddjmWcWWWWWk+XvxiW",
  "zyZpsuWWWZWK0YWaWWWWWWWWWYWYaWWWWWaWWaWWWWWWWWWYWWWWWeWWWWWWWWWWWWWWWWYWXWeWWWWmXWWWWW",
  "eWWWWWeWWWWWWWWWWWWWWWWWWWWWWaWXWWWWWWWWWWWWWaWWWamYWWWWWWWWWWWWWYYeWWW00XWYYWWWWeWWWX",
  "WXYWWWWWYWWYmWWWWWWWWXaWWWWaqWWWWWWWWWWWWWWWXWWoaWWWWeWqWWWWaWWWWWbWWWWWWWWWWWWWWWWWWW",
  "WWWYYWWWWmWWWWWXWWWYYWYYeXWWWeWWWWWWmWWXXaXaY10YWenqaeYcmnWWWXWeaYWWZWWeiaiaiaiWWWXace",
  "WYWoZcXaciYeiuamvWWmWWWaceWmYWWWeWXspYWWmcwieWcwieWcwieWcwieYeWWWWkkXnoeWyyZZamWYWWWWW",
  "ddWuvaWkkXnoeWWWWW00Xy/xv////l///y/zv/////v//ul///////zyp////oZ///////////////y/+hoX//",
  "/d+Z////p/////m//////////////////////vv+Z/+Z//yt/yd//vx/xxdzX//X//+h/+Z//yzpzpuL000152",
  "3078"]
@[expose] def ext_kissat_sort_reducibles : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reduce : x64Isa.Hints := _decH #[
  "fJ310118010505100512040A010400020F043A060A0409010400020F041832221F021F2F22100511070101",
  "0532032F1A19181E10161B110125300000053210050004074115181D141011110F0205150A05661205060A",
  "0516054F110100056A0A000512000532110532150A010110054F1501690E03000B01056A0A010512010532",
  "1A05321500000000002206051F060501020A0B0B0A1F0605090907020605070706051506052H0605120A07",
  "0A0A1500340101040A060901040A060901040A060901040A060901040701010405060A0606060909050F12",
  "0A060901040A240A0A0101040104210504070000040A0A01000A221521341F000504040431010400052F22",
  "2F2F1316180B101A091101253000000532100500040741152F0F0F1F021F12080F081B222B122021070001",
  "07221014000012XB00180010034C5IA8143010144CA85IB1104010044CA8B15I104010234CA85I31403030",
  "324C5I182010124C5I02000314C181010134C5IXLG1J3010644CY6J5IXLG040001AYLEYRBYJ8YH9YP6YFA4",
  "CY6J5IXLG11A0101BYLEYRBYJ8YH9YP6YFA4CY6J5IXLGZ210B00059ZR8ZV44CY6J5Ia1KXLGZTDa3L109010",
  "4AZR8ZV44CY6J5Ia1KXLGZTDa3La5110A01059ZR84CZV4Y6J5IZTDa3La1KXLG1090100AaR6ZR8ZV44CY6J5",
  "Ia1KXLGZTDa3L10A0102AaR6ZR8ZV44CY6J5Ia1KXLGZTDa3L10A0103AaR6ZR8ZV44CY6J5Ia1KXLGZTDa3L1",
  "1A0100AaR6ZR8ZV44CY6J5Ia1KXLGZTDa3L10A010664CY6J5IZR8ZTDXLG1H601009ZR84CZV4Y6J5IZTDa3L",
  "a1KXLG2H690201DcIHZR84CZV4Y6J5IcNEZTDa3La1KcM9cJ6XLG10DXW0103EcIHZR84CZV4Y6J5IcNEZTDa3",
  "La1KcM9cJ6XLGcP01AEXW0100FZR8cJ6cM9cIH4CZV4cP0cO3a1KY6J5IcNEZTDa3LXLG11F4108EcIH4CZR8Z",
  "V4a1KY6J5IXLGdT0cNEZTDe61a3LcM90EgW0003CZR84CZV4Y6J5IZTDa3La1KXLGdT0cIHcNE0C0000EcIH4C",
  "ZR8ZV4a1KY6J5IXLGdT0cNEZTDe61a3LeH90EYW00094XLG4CY6J5I04000184CY6J5IZR8ZTDf3HXLGfE01A8",
  "010184CY6J5IZR8ZTDf3HXLGfE024A80200B4CY6J5IZR8ZTDf3HXLGfE0gA4g91gDA0B000374CY6J5IZR8ZT",
  "Df3HXLG1A7010284CY6J5IhLAZR8ZTDf3HXLG108010524CY6J1G2010034CXLGY6J0300023XLG4CY6J03000",
  "49j2Bj79j18iV6j6AiT3XLG4CY6J1190101Bj2Bj79j18iV6j6AiT3XLEXLG4CY6JjE10B000544CXL8XLGY6J",
  "0400073kL84CkMB0300013kL84CkSB0300012kL84C11201023kL84Cl91103010C0202972344Y1230344160",
  "316G41603160416131604160316041603160416031604160316YF4331326lI22104eL51Y951YO59X051YeY",
  "eWcqYqZWWWWWWaWnyWakWuiooquciiWXuWYzmYWWWWWWWXWWWWWWWWWWWWZWaWWWWWXWWWaWmWXuWyWmluWuqX",
  "yWWZmXuXW/mW+WWWY/mWWargXZuWeyXmvgrgiiWWepZWWWZZeWWWWWWWWH0XWWeWeWYmWWWWYWXXXWmWWWWWWW",
  "XWaWWYWWaWWWWWWWWWeWWWWWWWWWXYWaWnaeoXWWaaWmWWaYWXWWWWWWWaXWWeaWYWWWWWWmWWWWWnaWWWaWYY",
  "YXWWWWWWWWWWWWeaWWeeWYWWWWnWW00mWmmmWaWaWWeWqrWXWWmmmeWmWWXWemmYWWXaWYaWWfWWWWYbWYWWWW",
  "WWWWnWYeeoafWoWYYefWWYXXWnaWYWWWYWmWaYYXYeWaXWeWeqWaeomWWYWXXXWmXWWWWmWWnYaaYXeaaWXWWY",
  "Wemq00aeWWWeWWWWWWWWWauWWemWXeWWaWmWWhWeWWWWWXWWXWWWWWWWWZWWWWWYWeWaWXceWeWWaWaWmWeWYi",
  "mWYWWYWimWWWWWWWemWWWmWWWWWWWaWWWWWWWWWWWWWaWWW00X+/+++//t/tu/l+cX/y/+k+/l+///z/k+/v//",
  "yt/xt/+b///xxn/xd/////i+z/xlkxtj+x/xxlj/vxyz+zmlv/+Xx+/ptvxzxW/pz/l/ct/nke///v/yzz+/z/",
  "//++/+yhttxyltt/r/thzk+tV0005623078A"]
@[expose] def ext_kissat_reduce : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("kissat_sort_reducibles", [i64, i64], []), 56),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 1064),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_purge : x64Isa.Hints := _decH #[
  "YC32221F022F1316181B101A1911012530000005321005000407411518300526030A030405690904051204",
  "0532130532150404040404130704071204071F040706000033030004072F0F0F1F02C00100010014C01000",
  "114C01000314C0100017OBU9M8K6SAI34C11701018OBU9M8K6SAI34CX5108000514C01000024CXU8112010",
  "154CXU8Y11Y66Y20145810354CXU8Y11Y66Y20135810064CXU8Y11Y66Y20Y8A146810B14C010001020291a",
  "D51mWyWXWaWWWXuWyWmluXmjWnyWakWuirgrcWWZ30aYWXWWWWWaWYWXXXWmWWWWWWWWe80YoqXWWWoYefWWYX",
  "XWnaWYWYWXWWmmmeWmWWWeXea40YiWWWWWmYWeWaWXceWmWWWaeWWWeWWWWWWWW00X/uudz//+xxli/vxyz+zm",
  "lv/x/y/+k+/l+////lyltN00003230"]
@[expose] def ext_kissat_reduce_purge : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_reducible_less,
    hint_kissat_reducible_sift, hint_kissat_sort_reducibles, hint_kissat_reduce,
    hint_kissat_reduce_purge]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_compact", [i64], [i64]), 1064),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce
