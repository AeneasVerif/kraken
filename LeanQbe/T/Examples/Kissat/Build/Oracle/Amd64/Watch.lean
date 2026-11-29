module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.r15, Reg64.r9, Reg64.r8, Reg64.rdx, Reg64.rbp, Reg64.r12, Reg64.r13,
  Reg64.r14, Reg64.rdi, Reg64.rsi, Reg64.rcx, Reg64.rax]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r9), (.gpr Reg64.rax), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.rbx),
  (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.gpr Reg64.rcx), (.gpr Reg64.r8),
  (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.rbp), (.gpr Reg64.r12), (.gpr Reg64.r13),
  (.gpr Reg64.r15), (.flag CondCode.z), (.slot 2 .w64), (.slot 1 .w64), (.slot 0 .w64),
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
  "I40010253440305204005030441522000010230000000034657783019303014465778D9234402000ZdxW+u",
  "ds00YWW00aWeWWWXWW40XXvWkeZo00dp/l/p/y//J000010"]
@[expose] def ext_kissat_vector_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_vector_radix_sort : x64Isa.Hints := _decH #[
  "ZK6A110BA10C02053105020B3C4C0C0C0C7C4C0C0C0C7C4C0C0C0C7C4C0C0C0C410C02053C4C0C0C0C4105",
  "4D0D0E010C05020B3D410101012E0E00005D410101012E0E00005D410101012E0E00005D410101012E0E00",
  "002C0102053D410101012E0E00002C05020B4C4C4C4C010C02054C01050305G00000000784AA784657699F",
  "137010188478B34657AA699F080000884AA78B34657699F1180100884AA78B34657699F1180103884AA786",
  "9B346579F08000088478B34657AA699F118010088478B34657AA699F1180106884AA6978B346579F080000",
  "884AA7869B346579F2C18020189FB3845769AA7846080000884AA6978B346579F1C80100884AA6978B3465",
  "79F1C80106884AA784657699FB308000089FB3845769AA7846118010089FB3845769AA7846118010106012",
  "0030340yWXy+ldWWWucZxWWucZxsXm+zmidtiZXzmWWWuXydsWXydtlXzxulk+ZxWWWuWbgri00mmWeWWWWWWY",
  "eWWWWYWWWWWWWWWWWWWWWWWWWXaWWmWWWaWWWWWWWWWWWWWWWYeWmWWWWG0eeWbWWWWWXeaWWWWXeWWWWWWWWW",
  "WWWWWWWWWqYWWeWWWYmWWWWWWWWWWWWWXeaWgWWWW80maYXWWWWfYfvWafYfvoeokioappanaymWWWeWapoWea",
  "ppXayufdcYfvWWWeXWWWa00ddd/m/////ylp////yd/////////////////+dv//d///ul/////////////ylp",
  "/X////F00006056781"]
@[expose] def ext_kissat_vector_radix_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_defrag_vectors_impl : x64Isa.Hints := _decH #[
  "ZK351404161A190B98084G0502030500270D41053G0208011303021103010802040B140307020B51410805",
  "23430508014352210307020B0B000B112805514401052747050104485227070802000B0303080803030808",
  "0B4C430337070B080803030B0B010240202020010002150140010501040E05J0000000144FEAC6G93D0340",
  "3005C6G94FEAA45D1073505016C6G94FEAA4K14D073604035C6EAG94FXHD0500045G9C6EA4FXHD0500005X",
  "HDG9C6EA4F14501016Y54XHDG9C6EA4F337C603027Y54XHDG9C6EA4FYCC281702055G9XHDC6EA4F1050101",
  "6G9XHDC6EA4FZN00600006G9XHDC6EA4FZN03783603017G9XHDC6EA4FZN0ZV32147020414F14101005C6EA",
  "G94FXHD24E502018C6EAG94FXHDbIEbH4c07080001BC6EAG94FXHDbIEbH4c07bLCc38c5311Be0100BC6EAG",
  "94FXHDbIEbH4c07bLCc38c5311Be0100BC6EAG94FXHDbIEbH4c07bLCc38c5311Be010502019cE431930304",
  "29123044319303042912300oYWWWyWWcivuWWWZpxWWWWWWclsXzmliWuWWWXpzmliZxWWWWeeWWWiW+kaYqJ0",
  "aWmWaeWWWWWWXWWWWWWXWWWWWWWaWWWWWnaWWWWWXWWamWWWWmaWWWWWWWW00YWeWYaWWWWmgWmWWYWWWmeWmW",
  "WWYWWeWeeoWaWWWWmWYeYeYWfYWWXWWWeW40YWWWWWWqXnfWYneWWYZoWymdaWeWWWWmymdaXvWWWaXWWWWaWc",
  "aWWW00d//v/d/xp///+lZ+///x//+ld+//d/v//l/lkv/t/v/+l/xdxZx/jv/zb///l/N00026056781"]
@[expose] def ext_kissat_defrag_vectors_impl : List (SigEntry × Nat) :=
  [(("kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], []), 56)]

@[expose] def hint_kissat_push_watch_slow : x64Isa.Hints := _decH #[
  "ZI5D1101020B0B2G2G1121020116060211011606022A1E1F360633030C0G0G21052B110F052G380C01170G",
  "07022G33030C07223G0G4G0G330311020101070701050721052B010103033F080907054F000008080B020B",
  "4929292901090205460105012G3C05010205A108020531050101210117M00110010157H8C6I449D0570025",
  "7H8C6I449D175710257H8C6I449D175710067H8C6I449DO7067003D44XPCXAA9DXO37HXCE8C6IXJ6XEFXN3",
  "X870DYj0002944XPC8CXAA9D7HXCE6IXEF09b4003644XPCY418CXAA9D068001C7HXCE8C6I44XPCXEFXAA9D",
  "XJ6XO3XN30CYWD001D7HXCEYF18C6I44XPCXEFXAA9DXJ6XO3XN30DaWP002644XPCYF1XAA9DXO3060003A44",
  "XPCXAA9DXO37HXCEYF18C6I0Av0002544XPCXAA9DXO305000287HXCE8C6IXPC44XAA9D38378D301A7HXCE8",
  "C6IXPC44XAA9DZR7XEF213AD202C44aH7aJFaG3XAA9DaL0XPC7HXCE8C6I0CZe0000D7HXCE8C6IaG3aJFaN8",
  "aL0aH7XPC44XAA9D11DD100D7HXCE8C6IaG3aJFaN8aL0aH7XPC44XAA9D11DD106844aH7aJFaG3XAA9DaL0X",
  "PC080001744aH7aJFaG3bRCXAA9D070000844aH7aJFaG3bRCXAA9DaL01180100844aH7aJFaG3bRCXAA9DaL",
  "0118010C0605306A0094432B314YP2241622B2M22B1622B2U22B1622B2T230A422A0Y522B1622B20fmWiWY",
  "rgsWWZmuWkWWiiikWWXWYWZXmWXWyWdmkcWZmuWmWZmuecZWXvwqWoWeeauuW20aWeWWWWWYWaWmWaWWWWWWaW",
  "WWWeeWWeWXWWXWmWWaYaYWWaWWmmfWWWWeWWWWWYWa00YWbWWWWYnWYWeWYmWWWWYoWYWWaaWWaWWmeameWWYX",
  "YWWWYYWeeamWWWaWYXWXXWoG0cWWaWmWWYWeXmeWWWeWWWWWWqWmWWYWmWaiWXmYWWnmemWWXmfWWaWWumWWWW",
  "WWWWWW80///v/m////uj/x/d/ul////uh/ud/tpp/t/+/ls/d//xyx///xv/lds////t/xz/zz+gV000360567",
  "81"]
@[expose] def ext_kissat_push_watch_slow : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 136)]

@[expose] def hint_kissat_push_watch_impl : x64Isa.Hints := _decH #[
  "XF571101020B0B0911100B1500080510000805381020003800000B00022G380908023G0G4G0G311102010G",
  "01022G3109A001100101789787J6346579707XF00254657637J8905U001989I1G97J634657KH9709YP000A",
  "89I1G9787J634657KH970AbP005646G9I189X3I97068001D46G9XF0X3I9789XDK7JX5L6357KHI10DXt0002",
  "B46G9X3I9789XDK7JX58X5LXF0630BXZG002646G9X3I9789XDK06XG004746G9XF0X3I9789XDK07Z000H523",
  "0BD2322R23324231B023522234B022B2522B36224022241B22B3K22C0222B1B22B2522C3622B0222B10kZW",
  "WXXuWlWyWWycWZphWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYWWWuWZ",
  "WaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00060"]
@[expose] def ext_kissat_push_watch_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_defrag_vectors : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_defrag_vectors : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 136)]

@[expose] def hint_kissat_push_watch : x64Isa.Hints := _decH #[
  "XF571101020B0B0911100B1500080510000805381020003800000B00022G380908023G0G4G0G311102010G",
  "01022G3109A001100101789787J6346579707XF00254657637J8905U001989I1G97J634657KH9709YP000A",
  "89I1G9787J634657KH970AbP005646G9I189X3I97068001D46G9XF0X3I9789XDK7JX5L6357KHI10DXt0002",
  "B46G9X3I9789XDK7JX58X5LXF0630BXZG002646G9X3I9789XDK06XG004746G9XF0X3I9789XDK07Z000H523",
  "0BD2322R23324231B023522234B022B2522B36224022241B22B3K22C0222B1B22B2522C3622B0222B10kZW",
  "WXXuWlWyWWycWZphWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYWWWuWZ",
  "WaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00060"]
@[expose] def ext_kissat_push_watch : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_pop_watch : x64Isa.Hints := _decH #[
  "S3711010214580839090C0G05012503080805010205A1000205310503400000004546QCD477X1305000074",
  "6QCD477X13P9X381170100746QCD477X13P9X3811701000dWZWWrgrmWWcWddw20XWYWWWWWWmWWWWW00mXeW",
  "WWWqeegWWWG0XWaWWWmYYWWZYW80//+lyd///+ZldZ//+V0000205"]
@[expose] def ext_kissat_pop_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unwatch_large : x64Isa.Hints := _decH #[
  "XO361101021B1C113707380D05001B0702490G0809090802080307054G0729090G080512031B0548080729",
  "0279131809022302470825436D0DA000000036H1T044FC76RD17601018H1T044FC76RDX0763188a01037H1",
  "T044FC76RDXE3187Y01018H1T044FC76RDXE3XH808Y00046H1T044FC76RD28760202644FC76RDH1T028760",
  "2006H1T044FC76RD378360302644FC76RDH1T028360201644FC76RDH1T00600010400909A0Zmzu+WlWWflW",
  "W+WmWWukWWWZmYXvwo20mWeeWWWWWoWeWXWWXWWWWWWWW00eWaaWWYWWfYaaWmaWmeXaeWWaG0YiugWbWWWbWW",
  "gWWWWeYWWaXmWWumW80l/////l/pp//v//jxpp+/t+llztl//sV00003056"]
@[expose] def ext_kissat_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_binary : x64Isa.Hints := _decH #[
  "T4808030201020G080G18199702070307310136060605381B01080G011530011001043X13K9XD611301013",
  "X13K9XD61130101040C404A0XiWyyZ/wmW10aWWWWWWWWWWW00YYYWeWWWWWaqG0aYigXvuWW00/xvx/l/+l//",
  "mWV00000"]
@[expose] def ext_kissat_has_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_remove_binary_watch : x64Isa.Hints := _decH #[
  "X7371101021C183101330D0G090530031B050101000G151501020563333333010302056301053D0D700000",
  "002644DC77PDF8R91360100744DC77PDF8R966117Y0101744DC77PDF8R966117Y0103644DC77PDF8R90600",
  "00644DC77PDF8R91160100644DC77PDF8R91160101040090941X352XukWlmWdddduWWWWYiWddg20eWXWWWW",
  "WWWemWWWWWWW00aWWqWWWWWgaemaWfWWWG0XcWbmYZZZYuXWWXWaWZYW80X///p/+Z/////Xtkit/j//+V0000",
  "3056"]
@[expose] def ext_kissat_remove_binary_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_delete_binary : x64Isa.Hints := _decH #[
  "Z03411010217183101330D0G090533001B05010105030G051501020560303030010002056001053D0D3C11",
  "010213183101370D0G090537001B05010105070G051501020560303030010002056001053D0D410833031B",
  "07030833031B0703110B01D000000003466C540360028466CD774PDF8R954108a21008466CD774PDF8R954",
  "118a21058466C54D774PDF8R90860008466CD774PDF8R954118a21008466CD774PDF8R954118a21063466C",
  "540360028466C54YU3YOCZADZ08ZC910861008466C54YU3YOCZADZ08ZC911861058466C54YU3YOCZADZ08Z",
  "C90860008466C54YU3YOCZADZ08ZC911861008466C54YU3YOCZADZ08ZC911861010405400A2X352ZK52efu",
  "aymydWduWZpppyWWWWWfmWyzeedXuX+WWyyy/WWWWWYiWddg20YWWWWWWWWaWWmWWWWWWaaXWWWWWWWWWWXWWa",
  "WWWWWWXXWeWWWWWW00XWWWWWWWWYWWgWWWWWbYYmmmXaWWYWWWWmWYmWWWWXemqaaWfWWWG0uWiWWpWYuXXnnn",
  "iWmWWaWmWieXWWauWsWeiiihWaWWXWaWZYW80Zz+//l////v//X/////mxwkY/zt//x///+l/ul////yc+pmt/",
  "j//+V00003056"]
@[expose] def ext_kissat_delete_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_prioritize_binaries : x64Isa.Hints := _decH #[
  "XC2A0A1E19181F0B500037070205070556031B050523015405200520000B020B4646464601060205460105",
  "1D0570011001005FF9E7AB9D82CD502016FF9E7AB9D8ID11601027HCFF9E7AIDD8B9207702008HCFF9E7AI",
  "DB9V7D83104803069HCFF9E7AIDXS7XU0D8B911901009HCFF9E7AIDXS7XU0D8B911901000kWW+ldpmWWXmd",
  "iuWpWWddWr90meWaWWWWWWXWmYWWXWWWYWWWW00eaWYmWWWWWqmeXWWWrWYfWWYW00eeaYWWWaWmZaeWXWWZYW",
  "W00ddp/ul////+Y/lydi+b/xb//x/V00006056781"]
@[expose] def ext_kissat_prioritize_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_binary_watches : x64Isa.Hints := _decH #["000000000000100000"]
@[expose] def ext_kissat_sort_binary_watches : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_ternary : x64Isa.Hints := _decH #[
  "Y5593B130311480A052B470500082F052B430507082G03000B00031014073101080815381B022601066D1B",
  "05060D0D0551063M0G0500020G080307080307080G0C050C052G0G60011001017I1466A7F5E99G32087S20",
  "267F6A5E99I14627867203AXV4XT3XTIY78Y7JXRL7F6A5E9911Ak0105BYKHXV4XT3XTIY78Y7JXRL7F6A5E9",
  "920CBy0200CYKHXV4XT3XTIY78Y7JZ2DXRL7F6A5E9930C6CXu03030601B08407AY7630B312334Q232C0Xvm",
  "Wb/ZXkWdbWWZvmWlcXzaT0aXWmWWYWWWWWWWWWmWWWWWWaWWWmWW00oWmfWXXgWXXeWWgWeWWWeWYYWWeeWX00",
  "emeWvXWYXZmWWXuWWdWWyW00/+x+/j+qzZ/zzl//h/l//nklxxv/ll/zV00046056781"]
@[expose] def ext_kissat_has_ternary : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_vector_sift,
    hint_kissat_vector_radix_sort, hint_kissat_defrag_vectors_impl, hint_kissat_push_watch_slow,
    hint_kissat_push_watch_impl, hint_kissat_defrag_vectors, hint_kissat_push_watch,
    hint_kissat_pop_watch, hint_kissat_unwatch_large, hint_kissat_has_binary,
    hint_kissat_remove_binary_watch, hint_kissat_delete_binary, hint_kissat_prioritize_binaries,
    hint_kissat_sort_binary_watches, hint_kissat_has_ternary]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch
