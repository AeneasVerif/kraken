module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.r8, Reg64.rdx, Reg64.rax, Reg64.r9, Reg64.rbp, Reg64.r12, Reg64.r13,
  Reg64.r14, Reg64.r15, Reg64.rdi, Reg64.rsi, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r9), (.gpr Reg64.rax), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.rbx),
  (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.gpr Reg64.rcx), (.gpr Reg64.r8),
  (.gpr Reg64.r14), (.gpr Reg64.r15), (.flag CondCode.nz), (.gpr Reg64.rbp), (.gpr Reg64.r12),
  (.gpr Reg64.r13), (.slot 0 .w64), (.slot 1 .w64), (.flag CondCode.z), (.slot 2 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.flag CondCode.g)]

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

@[expose] def hint_kissat_vector_sift : x64Isa.Hints := _decH #[
  "I40010253440305204005030041522000010230000000034657783019303014465778D9230402200ZdxW+u",
  "ds00YWW00aWeWWWXWW40XXvWkeZo00dp/l/p/y//J000010"]
@[expose] def ext_kissat_vector_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_vector_radix_sort : x64Isa.Hints := _decH #[
  "ZG6A0B01110CA10D020531053D4D0D0D0D7D4D0D0D0D7D4D0D0D0D7D4D0D0D0D410D02053D4D0D0D0D4105",
  "4E0E01010D053E410101012F0F00005E410101012F0F00005E410101012F0F00005E410101012F0F00002D",
  "0102053E410101012F0F00002D054D4D4D4D010D02054D01050305G00000000ACGBBAA7884465769909H13",
  "A0101B8478D34657CGBBAA69909H0B0000BCGBBAA7884D3465769909H11B0100BCGBBAA7884D3465769909",
  "H11B0103BCGBBAA788469D34657909H0B0000B8478D34657CGBBAA69909H11B0100B8478D34657CGBBAA69",
  "909H11B0106BCGBBAA846978D34657909H0B0000BCGBBAA788469D34657909H2D1B0201B909HD3845769CG",
  "BBAA78460B0000BCGBBAA846978D34657909H1DB0100BCGBBAA846978D34657909H1DB0106BCGBBAA78844",
  "65769909HD30B0000B909HD3845769CGBBAA784611B0100B909HD3845769CGBBAA784611B0102040010122",
  "43033146aO6U6L6L6L6T6XuWZvy+kWWcXm+uWcXm+zmidtiZXzxWuliWWWuXydsWXydtlXzxulk+ZxWWZWWrgr",
  "m00XXWWmWWWWWWoWWWWWmWWWWWWWWWWWWWWWWWWXaWWmWWWaWWWWWWWWWWWWWWWfWYWWWWY00mmWgWWWWWWXWW",
  "WWWgWWWWWWWWWWWWWWWWWWWYWWeWWWYmWWWWWWWWWWWWWWWmXeWWWX00XWeaYWWWYeokeXYeokioappanayvaf",
  "daWWWeWapoWeappXayufdcYfvWWXWaWWWm00kkl/X//////y/////X///////////////////v//d///ul////",
  "//////////+lyd///zP00026056789"]
@[expose] def ext_kissat_vector_radix_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_defrag_vectors_impl : x64Isa.Hints := _decH #[
  "ZO351404161A190C98084I0502030500210E010501053I0208011303021103010802040C140708020C5343",
  "010527470501034852230708020C0C010C182305010C574708052040050807435227000302010C010C0303",
  "0808030308080C4D410137070C0808130C040240202020010002150440010504040F05H0000000144BEAC6",
  "G93E034030054BEAC6G9A45E1073505055C6EAG94BXFE0500045XFEG9C6EA4B0500005XFEG9C6EA4B14501",
  "016Y34XFEG9C6EA4B378D603027Y34XFEG9C6EA4BYAD213702255XFEG9C6EA4B11501016XFEG9C6EA4BZL1",
  "3034603027XFEG9C6EA4BZL1ZV42877022514B14101005C6EAG94BXFE24F502018C6EAG94BXFEbKFbJ4c27",
  "080001BC6EAG94BXFEbKFbJ4c27bNDc58c7311Be0100BC6EAG94BXFEbKFbJ4c27bNDc58c7311Be0100BC6E",
  "AG94BXFEbKFbJ4c27bNDc58c7311Be01050209AcO431A301042A12104431A301042A12104X76cM6X06B6fX",
  "WWWkWWZciyWWmZpxWWWWWWWv+udsXzmWcWWWWi/iZxW+uWWWYYWWWWiW+kaYqJ0YWeWYaWWWWWWXWWWWWWXXYW",
  "WWWWWmWYaWWafWWWWWWeWXaWWWWaXWmWWWWWWW00XWaWXYWWWWeWWmWWYWWWmnWYWWWWeWXYWYYamXWWWWaWWo",
  "WoWmYemeWXWWWeW40XWWWWWWqXnfWYneWWWekeZoWymWYWWWWadaXvWkeWWXWeWWWWaWcaWWW00Z//y/p/zv//",
  "//dp+///x//+ki/x/y//d/yx/xxslz/+l/p/+v+u+/xkldzb///l/N00026056789"]
@[expose] def ext_kissat_defrag_vectors_impl : List (SigEntry × Nat) :=
  [(("kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], []), 72)]

@[expose] def hint_kissat_push_watch_slow : x64Isa.Hints := _decH #[
  "ZH5E1101020C0C2I2I1121020116060211011606022A1F1B390933030D0I0I21052C110B052I310D01170I",
  "07022I33030D07223I0I4I0I330311020101070706050721052C010103033B080607054B000008080C020C",
  "4929292901090205460105012I3D050102A108020531050B0D210117M00110010157J8D6G449E05700257J",
  "8D6G449E175710257J8D6G449E175710067J8D6G449EO7067003D44XPDXAA9EXO37JXCF8D6GXJ9XEBXN3X8",
  "70DYj0002944XPD8DXAA9E7JXCF6GXEB09b4003644XPDY418DXAA9E068001C7JXCF8D6G44XPDXEBXAA9EXJ",
  "9XO3XN30CYWD001D7JXCFYF18D6G44XPDXEBXAA9EXJ9XO3XN30DaWP002644XPDYF1XAA9EXO3060003A44XP",
  "DXAA9EXO37JXCFYF18D6G0Av0002544XPDXAA9EXO305000287JXCF8D6GXPD44XAA9E38378D301A7JXCF8D6",
  "GXPD44XAA9EZR7XEB213AD202C44aH7aJBaG3XAA9EaL0XPD7JXCF8D6G0CZe0000D7JXCF8D6GaG3aJBaN8aL",
  "0aH7XPD44XAA9E11DD100D7JXCF8D6GaG3aJBaN8aL0aH7XPD44XAA9E11DD106844aH7aJBaG3XAA9EaL0XPD",
  "080001744aH7aJBaG3bRDXAA9E070000844aH7aJBaG3bRDXAA9EaL01180100844aH7aJBaG3bRDXAA9EaL01",
  "18010C0605106B00A6432C302YN2220622C2M22C0622C2U22C0622C2T231B422B1Y522C0622C25Z86U6X56",
  "aP616XcWXmWgrguWZmuWkWWiiikWWXWYWZXmWXWyWdmkcWZmuWmWZmuecZWXvwqWoWeeauuW20mXWWWWWYWaWm",
  "WaWWWWWWaWWWWeeWWeWXWWXWmWWaYaYWWaWWmmfWWWWeWWWWWYWa00eWqWWWWnWYWeWYmWWWWYoWYWWaaWWaWW",
  "meameWWYXYWWWYYWeeamWWWaWYXWXXWoG0uWWmYWWWeeXmeWWWeWWWWWWqWmWWYWmWaiWXmYWWnmemWWXmfWWa",
  "WWumWWWWWWWWWW80Z///d+Z///+j/x/d/ul////uh/ud/tpp/t/+/ls/d//xyx///xv/lds////t/xz/zz+gV0",
  "0036056789"]
@[expose] def ext_kissat_push_watch_slow : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_push_watch_impl : x64Isa.Hints := _decH #[
  "XF571101020C0C0911100C1500080510000805381020003800000C00022I310908023I0I4I0I311102010I",
  "01022I3109A001100101689786346579706N00254657637G8905U001989I1G97G634657KJ9709YP000A89I",
  "1G9787G634657KJ970AbP005646G9I189X3H97068001D46G9XF0X3H9789XDK7GX5L6357KJI10DXt0002B46",
  "G9X3H9789XDK7GX58X5LXF0630BXZG002646G9X3H9789XDK06XG004746G9XF0X3H9789XDK07Z000GN43243",
  "0CN23344231C02354322C2522C362220222C14234C622C3K2230222C1B22C252233622C0222C11Y86kZWWX",
  "XuWlWyWWycWZphWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYWWWuWZWa",
  "eWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00060"]
@[expose] def ext_kissat_push_watch_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_defrag_vectors : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_defrag_vectors : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_push_watch : x64Isa.Hints := _decH #[
  "XF571101020C0C0911100C1500080510000805381020003800000C00022I310908023I0I4I0I311102010I",
  "01022I3109A001100101689786346579706N00254657637G8905U001989I1G97G634657KJ9709YP000A89I",
  "1G9787G634657KJ970AbP005646G9I189X3H97068001D46G9XF0X3H9789XDK7GX5L6357KJI10DXt0002B46",
  "G9X3H9789XDK7GX58X5LXF0630BXZG002646G9X3H9789XDK06XG004746G9XF0X3H9789XDK07Z000GN43243",
  "0CN23344231C02354322C2522C362220222C14234C622C3K2230222C1B22C252233622C0222C11Y86kZWWX",
  "XuWlWyWWycWZphWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYWWWuWZWa",
  "eWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00060"]
@[expose] def ext_kissat_push_watch : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_pop_watch : x64Isa.Hints := _decH #[
  "R371808021318300039090D0I0501250418050102A1000205310504400000004546QDD377X14050000746Q",
  "DD377X14P9X381170100746QDD377X14P9X381170101020321YB6yWiWYrgsWYcWddg20aWeWWWWWmWWWWW00",
  "YWbWWWWaeegWWWG0aWmWWYYYWWZYW80Z//v/m////pldZ//+V0000205"]
@[expose] def ext_kissat_pop_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unwatch_large : x64Isa.Hints := _decH #[
  "XQ361101021C1D113707380E05001C0702490I0809090802080307054I08050729090I080512031C054307",
  "03270279131809022302470825436E0E9000000036H1T044FD76RE18601018H1T044FD76REX0763188a010",
  "37H1T044FD76REXE3187Y01066H1T044FD76RE28360202644FD76REH1T0287602006H1T044FD76RE378360",
  "302644FD76REH1T028360201644FD76REH1T00600010400A0AB1aM6ydkdmZuWYhuWdmaWWiWkWWWZmYXvwo2",
  "0aWYYWWWWWamXWWeWWXWWWWWWWW00YWXXWWWmWYemoWamaWmeXaeWWaG0pcYmXeWWXeWYmWWWaWYWWaXmWWumW",
  "80Z/////x/yy//+l/xk+f/o/t+llztl//sV00003056"]
@[expose] def ext_kissat_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_binary : x64Isa.Hints := _decH #[
  "T4808030201020I080I18199702070307310136060605381C01080I011530011001043X13K9XD611311013",
  "X13K9XD611311010403202B0XiWyyZ/wmW10aWWWWWWWWWWW00YYYWeWWWWWaqG0aYigXvuWW00/xvx/l/+l//",
  "mWV00000"]
@[expose] def ext_kissat_has_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_remove_binary_watch : x64Isa.Hints := _decH #[
  "X6371101021D183101330E0I090530031C050101000I1515030263333333010302056301053E0E70000000",
  "2644DD77PEF8R91160100744DD77PEF8R966117Y0101744DD77PEF8R966117Y0103644DD77PEF8R9060000",
  "644DD77PEF8R91160100644DD77PEF8R911601010400A0A22X352Y36dXuX+WWyyy/WWWWYiWddg20XWWaWWW",
  "WWWemWWWWWWW00mWYmWWWWYaemaWfWWWG0auWsWeiiihXWWXWaWZYW80d//+l/ul////vtkit/j//+V0000305", "6"]
@[expose] def ext_kissat_remove_binary_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_delete_binary : x64Isa.Hints := _decH #[
  "YU3411010217183101330E0I090533001C05010105030I0515030260303030010002056001053E0E3D1101",
  "0213183101370E0I090537001C05010105070I0515070260303030010002056001053E0E410833031C0703",
  "0833031C0703110C01D000000003466D540360028466DD774PEF8R954118a21008466DD774PEF8R954118a",
  "21058466D54D774PEF8R90860008466DD774PEF8R954118a21008466DD774PEF8R954118a21053466D5403",
  "60028466D54YT3YNDZ9EYV8ZB911861008466D54YT3YNDZ9EYV8ZB911861058466D54YT3YNDZ9EYV8ZB908",
  "60008466D54YT3YNDZ9EYV8ZB911861008466D54YT3YNDZ9EYV8ZB911861010405200B4X352Y56XB52Y56a",
  "ayYkekZmZyWXvvv+WWWWXcWZprXWydWduWZpppyWWWWYiWddg20XWWWWWWWWYWWeWWWWWWmmaWWWWWWWWWWaWW",
  "mWWWWWXXWeWWWWWW00mWWWWWWWXWWbWWWWWaegYYWamWWeWWWYWWgWWWWWemqaaWfWWWG0iWcWWfmXiWmuuusY",
  "WWWmYWXnWaWWpWYuXXnnniaWWXWaWZYW80X+/l/t////y//m/////plfuh/s///l///v//X/////c+pmt/j//+",
  "V00003056"]
@[expose] def ext_kissat_delete_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_prioritize_binaries : x64Isa.Hints := _decH #[
  "XB2A0A1F19181B0C500037070205070553061C0526015405200520000C020C46464646010602054601051E",
  "0570011001005FB9F7AB9D82DE502016FB9F7AB9D8IE11601027HDFB9F7AIED8B9207702008HDFB9F7AIEB",
  "9V7D83104803069HDFB9F7AIEXR7XT0D8B911901009HDFB9F7AIEXR7XT0D8B911901000dWWldpvuWWWuZsi",
  "WpWWddWr90eaWYWWWWWWWmeXWWWmWWYWWWW00aYWXeWWWWWgeaWmWWXWYfWWYW00aaYXWWWYWeXoaWXWWZYWW0",
  "0Zpv/yd/////Xlt+Zslb/xb//x/V00006056789"]
@[expose] def ext_kissat_prioritize_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_binary_watches : x64Isa.Hints := _decH #["000000000000100000"]
@[expose] def ext_kissat_sort_binary_watches : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_ternary : x64Isa.Hints := _decH #[
  "Y5593C130311480A052C400507082B052C430507082I03000C00031014073101080815381C022601066E1C",
  "05060E0E0551063M0I0500020I080307080301010I0D050D052I0I60011001017I1466A7B5F99G32787S23",
  "267B6A5F99I14627867233AXV4XT3XTHY78Y7GXRL7B6A5F9911Ak0105BYKJXV4XT3XTHY78Y7GXRL7B6A5F9",
  "920DBy0230CYKJXV4XT3XTHY78Y7GZ2EXRL7B6A5F9930D6CXu03330609C08207BY7630C314332X123230Xv",
  "mWb/ZXkWdbWWZvmWlcXzaT0aXWmWWYWWWWWWWWWmWWWWWWaWWWmWW00oWmfWXXgWXXeWWgWeWWWeWYYWWeeWX0",
  "0emeWvXWYXZmWWXuWWdWWyW00/+x+/j+qzZ/zzl//h/l//nklxxv/ll/zV00046056789"]
@[expose] def ext_kissat_has_ternary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_factor_unwatch_large : x64Isa.Hints := _decH #[
  "X0371101020I14183101390D0I0915300I15010263333333010302056301053D0D600000003646E477QDG8",
  "S91060100746E477QDG8S963117Y0102646E477QDG8S9060000646E477QDG8S91160100646E477QDG8S911",
  "601001YT6dXuX+WWyyy/WWZmWyze20XWWaWWWWWWeWaWWWW00mWYmWWWWYaeYaWWYG0auWsWeiiihXWWmWieW8",
  "0l//+l/ul////vtlxt//wV0000205"]
@[expose] def ext_kissat_factor_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_kissat_factor_flush_large : x64Isa.Hints := _decH #[
  "X52D0D14181C460633030C0005030547011C052905150102A1070205310501011310050101258000000001",
  "4E0100004B84E7D94104010374E7D94E0S3J6B819701007S3B84E7D94E0J6219702048B84E7D94E0S3XB9J",
  "608000084E7D94E0S3XB9J6B8118010084E7D94E0S3XB9J6B811801010206A1Z06XmXeWiWYrgsWWZWfmWWy",
  "yb90aWmWaWeWWWWWnWaWWYWWWW00YWeWYWbWWWWaemYmXXaWWe00nWaWmWWYYWXWWmWWieW00Zx/d/v/m////p",
  "k/w/zyt//lV00003056"]
@[expose] def ext_kissat_factor_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_vector_sift,
    hint_kissat_vector_radix_sort, hint_kissat_defrag_vectors_impl, hint_kissat_push_watch_slow,
    hint_kissat_push_watch_impl, hint_kissat_defrag_vectors, hint_kissat_push_watch,
    hint_kissat_pop_watch, hint_kissat_unwatch_large, hint_kissat_has_binary,
    hint_kissat_remove_binary_watch, hint_kissat_delete_binary, hint_kissat_prioritize_binaries,
    hint_kissat_sort_binary_watches, hint_kissat_has_ternary, hint_kissat_factor_unwatch_large,
    hint_kissat_factor_flush_large]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch
