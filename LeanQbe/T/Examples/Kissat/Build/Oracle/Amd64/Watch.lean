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

@[expose] def hint_full_wsort_sift : x64Isa.Hints := _decH #[
  "L40010253033403052000300503044101422000010230000000034657783019303014465778D9234402000",
  "ZdpWyudc00YWW00aWeWWWXWW40XXvWkeZo00dp/l/p/y//JiWmWiWZWWC00010"]
@[expose] def ext_full_wsort_sift : List (SigEntry × Nat) := []

@[expose] def hint_full_wstack_radix_sort_m6 : x64Isa.Hints := _decH #[
  "ZU6A110BA10C02053105020B3C0C3C0C0C0C7C0C3C0C0C0C7C0C3C0C0C0C7C0C3C0C0C0C410C02053C0C3C",
  "0C0C0C41054D0D0E010C05020B3D0D310101012E0E00005D0D310101012E0E00005D0D310101012E0E0000",
  "5D0D310101012E0E00002C0102053D0D310101012E0E00002C05020B4C4C4C4C010C02054C01050305G000",
  "00000784AA784657699F137010188478B34657AA699F080000884AA78B34657699F1180100884AA78B3465",
  "7699F1180103884AA7869B346579F08000088478B34657AA699F118010088478B34657AA699F1180106884",
  "AA6978B346579F080000884AA7869B346579F2C18020189FB3845769AA7846080000884AA6978B346579F1",
  "C80100884AA6978B346579F1C80106884AA784657699FB308000089FB3845769AA7846118010089FB38457",
  "69AA78461180101060120030340yWXy+ldWWWucZpWWucZpsXmyzmiddiZXvmWWWuXydcWXyddlXvxukk+ZpWW",
  "WuWbgri00mmWeWWWWWWYeWWWWYWWWWWWWWWWWWWWWWWWWXaWWmWWWaWWWWWWWWWWWWWWWYeWmWWWWG0eeWbWWW",
  "WWXeaWWWWXeWWWWWWWWWWWWWWWWWWqYWWeWWWYmWWWWWWWWWWWWWXeaWgWWWW80maYXWWWWfYfvWafYfvoeoki",
  "oappanaymWWWeWapoWeappXayufdcYfvWWWeXWWWa00ddd/m/////ylp////yd/////////////////+dv//d/",
  "//ul/////////////ylp/X////FuuWlWWWWWZmiWWWWZuWWWWWWWWWWWWWWWWWXucWWuWWWdmWWWWWWWWWWWWW",
  "ZmiW+WWWWG0006056781"]
@[expose] def ext_full_wstack_radix_sort_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_wstack_defrag_m6 : x64Isa.Hints := _decH #[
  "ZR351404161A190B98084G0502030500270D41053G0208011303021103010802040B140307020B51013108",
  "05230333050801430342210307020B0B0C0B1128055101340105270737050104480842270708020C0B0303",
  "0808030308080B4C0C330337070B080803030B0B010240202020010002150140010501040E05J000000014",
  "4FEAC6G93D03403005C6G94FEAA45D1073505016C6G94FEAA4K14D073604035C6EAG94FXHD0500045G9C6E",
  "A4FXHD0500005XHDG9C6EA4F14501016Y54XHDG9C6EA4F337C603027Y54XHDG9C6EA4FYCC281702055G9XH",
  "DC6EA4F1C501016G9XHDC6EA4FZNC0600006G9XHDC6EA4FZNC3783603017G9XHDC6EA4FZNCZV3214702041",
  "4F14101005C6EAG94FXHD24E502018C6EAG94FXHDbIEbH4c07080001BC6EAG94FXHDbIEbH4c07bMCc38c53",
  "11B0100BC6EAG94FXHDbIEbH4c07bMCc38c5311B0100BC6EAG94FXHDbIEbH4c07bMCc38c5311B010502019",
  "cE43193030429123044319303042912300oYWWWyWWcivuWWWZppWWWWWWclcXvmkiWuWWWXpvmkiZpWWWWeeW",
  "WWiW+kaYqJ0aWmWaeWWWWWWXWWWWWWXWWWWWWWaWWWWWnaWWWWWXWWamWWWWmaWWWWWWWW00YWeWYaWWWWmgWm",
  "WWYWWWmeWmWWWYWWeWeeoWaWWWWmWYeYeYWfYWWXWWWeW40YWWWWWWqXnfWYneWWYZoWymdaWeWWWWmymdaXvW",
  "WWaXWWWWaWcaWWW00d//v/d/xp///+lZ+///x//+ld+//d/v//l/lkv/t/v/+l/xdxZx/jv/zb///l/NcWuWai",
  "WWWXmyXWWWaWWXmuXWWuWcWWmWmncWeWcWXmWauayaWocWYwWWWmW80026056781"]
@[expose] def ext_full_wstack_defrag_m6 : List (SigEntry × Nat) :=
  [(("full_wstack_radix_sort_m6", [i64, i64, i64, i64, i64, i64], []), 56)]

@[expose] def hint_full_watch_push_slow_m6 : x64Isa.Hints := _decH #[
  "ZL5D1101020B0B2G2G1121020116060211011606022A1E1F360633030C0G0G1101052B110F052G380C0117",
  "0G07022G33030C07223G0G4G0G33031102010107070105071101052B01010303210F010907054F00000808",
  "0B020B4929292901090205460105012G3C05010205A108020531050101210117M00110010157H8C6I449D0",
  "5700257H8C6I449D175710257H8C6I449D175710067H8C6I449DO7067003D44XPCXAA9DXO37HXCE8C6IXJ6",
  "XEFXN3X870DYj0002944XPC8CXAA9D7HXCE6IXEF09b4003644XPCY418CXAA9D068001C7HXCE8C6I44XPCXE",
  "FXAA9DXJ6XO3XN30CYWD001D7HXCEYF18C6I44XPCXEFXAA9DXJ6XO3XN30DaWP002644XPCYF1XAA9DXO3060",
  "003A44XPCXAA9DXO37HXCEYF18C6I0Av0002544XPCXAA9DXO305000287HXCE8C6IXPC44XAA9D38378D301A",
  "7HXCE8C6IXPC44XAA9DZR7XEF283AD202C44aH7aJFaG3XAA9DaL0XPC7HXCE8C6I0CZe0000D7HXCE8C6IaG3",
  "aJFaN8aL0aH7XPC44XAA9D11DD100D7HXCE8C6IaG3aJFaN8aL0aH7XPC44XAA9D11DD106844aH7aJFaG3XAA",
  "9DaL0XPC080001744aH7aJFaG3bRCXAA9D070000844aH7aJFaG3bRCXAA9DaL01180100844aH7aJFaG3bRCX",
  "AA9DaL0118010C0605306A0094432B314YP2241622B2M22B1622B2U22B1622B2T230A422A0Y522B1622B20",
  "fmWiWYrgsWWZmuWkWWiiikWWXWWWZWmWXWyWdmkcWZmuWmWZmuecXWXvwqWoWeeauuW20aWeWWWWWYWaWmWaWW",
  "WWWWaWWWWeeWWeWXWWXWmWWaYaYWWaWWmmfWWWWeWWWWWYWa00YWbWWWWYnWYWeWYmWWWWYoWYWWaaWWaWWmea",
  "meWWYXYWWWYYWeeamWWWaWYXWXXWoG0cWWaWmWWYWeXmeWWWeWWWWWWqWmWWYWmWaiWXmYWWnmemWWXmfWWaWW",
  "umWWWWWWWWWW80///v/m////uj/x/d/ul////uh/ud/tpp/t/+/ls/d//xyx///xv/lds////t/xz/zz+gVcWl",
  "WWWWdoWaWuWdmWWWWdqWduWeiiWeWXWmfWuWWaZaWWWacWmufWWWWeWaYWYYXr00036056781"]
@[expose] def ext_full_watch_push_slow_m6 : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 136)]

@[expose] def hint_full_watch_push_m6 : x64Isa.Hints := _decH #[
  "XF571101020B0B0911100B1500080510000805381020003800000B00022G380908023G0G4G0G311102010G",
  "01022G3109A001100101789787J6346579707XF00254657637J8905U001989I1G97J634657KH9709YP000A",
  "89I1G9787J634657KH970AbP005646G9I189X3I97068001D46G9XF0X3I9789XDK7JX5L6357KHI10DXt0002",
  "B46G9X3I9789XDK7JX58X5LXF0630BXZG002646G9X3I9789XDK06XG004746G9XF0X3I9789XDK07Z000H523",
  "0BD2322R23324231B023522234B022B2522B36224022241B22B3K22C0222B1B22B2522C3622B0222B10kZW",
  "WXXuWlWyWWycWZphWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYWWWuWZ",
  "WaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gVmimeWYXWoXmWXWxWWWYWeemXr00060"]
@[expose] def ext_full_watch_push_m6 : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_full_wstack_defrag : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_wstack_defrag : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 136)]

@[expose] def hint_full_watch_push : x64Isa.Hints := _decH #[
  "XF571101020B0B0911100B1500080510000805381020003800000B00022G380908023G0G4G0G311102010G",
  "01022G3109A001100101789787J6346579707XF00254657637J8905U001989I1G97J634657KH9709YP000A",
  "89I1G9787J634657KH970AbP005646G9I189X3I97068001D46G9XF0X3I9789XDK7JX5L6357KHI10DXt0002",
  "B46G9X3I9789XDK7JX58X5LXF0630BXZG002646G9X3I9789XDK06XG004746G9XF0X3I9789XDK07Z000H523",
  "0BD2322R23324231B023522234B022B2522B36224022241B22B3K22C0222B1B22B2522C3622B0222B10kZW",
  "WXXuWlWyWWycWZphWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYWWWuWZ",
  "WaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gVmimeWYXWoXmWXWxWWWYWeemXr00060"]
@[expose] def ext_full_watch_push : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_full_watch_pop_c0 : x64Isa.Hints := _decH #[
  "T371101021411380839090C0G05032503080805010205A1000205310503400000004546QCD477X13050000",
  "746QCD477X13P9X381170100746QCD477X13P9X3811701000dWZWWrgrmWWcWddg20XWYWWWWWWmWWWWW00mX",
  "eWWWWqeegWWWG0XWaWWWmYYWWZYW80//+lyd///+ZldZ//+VXmZuWWWXymuyWWX0000205"]
@[expose] def ext_full_watch_pop_c0 : List (SigEntry × Nat) := []

@[expose] def hint_full_unwatch_large : x64Isa.Hints := _decH #[
  "XB361101021B1C1130003D0D05070002490G0809090802091B05430903200279131809022302490825436D",
  "0D7000000038H1T744FC76RDU063188a01036H1T744FC76RD23960202644FC76RDH1T7208602006H1T744F",
  "C76RD303860302644FC76RDH1T723860201644FC76RDH1T70600010400909A0kZtZuXyWXbyWZuYWWkWXvwo",
  "20YWXXWWWWWYeaWWWWWWW00XWWmmWWeWXaYXWaeWWaG0fpXeWqWWWqWXeWWmcWWumW80/////z/+kl//d/ztvz",
  "/tl//sVYWXnmWWuWYecYWemWWf00003056"]
@[expose] def ext_full_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_full_has_bin : x64Isa.Hints := _decH #[
  "T4808030201020G080G18199702070307310136060605381B01080G011530011001043X13K9XD611301013",
  "X13K9XD61130101040C404A0XiWyyZ/wmW10aWWWWWWWWWWW00YYYWeWWWWWaqG0aYigXvuWW00/xvx/l/+l//",
  "mWVacaWmWXmWWl/00000"]
@[expose] def ext_full_has_bin : List (SigEntry × Nat) := []

@[expose] def hint_full_delete_bin_side : x64Isa.Hints := _decH #[
  "X7371101021C183101330D0G090530031B050101000G151501020563333333010302056301053D0D700000",
  "002644DC77PDF8R91360100744DC77PDF8R966117Y0101744DC77PDF8R966117Y0103644DC77PDF8R90600",
  "00644DC77PDF8R91160100644DC77PDF8R91160101040090941X352XukWlmWdddduWWWWYiWddg20eWXWWWW",
  "WWWemWWWWWWW00aWWqWWWWWgaemaWfWWWG0XcWbmYZZZYuXWWXWaWZYW80X///p/+Z/////Xtkit/j//+ViWXy",
  "WWWWW+enpeWoWWX00003056"]
@[expose] def ext_full_delete_bin_side : List (SigEntry × Nat) := []

@[expose] def hint_full_delete_binary : x64Isa.Hints := _decH #[
  "Z23411010217183101330D0G090533001B05010105030G051501020560303030010002056001053D0D3C11",
  "010213183101370D0G090537001B05010105070G051501020560303030010002056001053D0D4108082303",
  "1B0703080823031B0703110B01D000000003466C540360028466CD774PDF8R954108a21008466CD774PDF8",
  "R954118a21058466C54D774PDF8R90860008466CD774PDF8R954118a21008466CD774PDF8R954118a21063",
  "466C540360028466C54YU3YOCZADZ08ZC910861008466C54YU3YOCZADZ08ZC911861058466C54YU3YOCZAD",
  "Z08ZC90860008466C54YU3YOCZADZ08ZC911861008466C54YU3YOCZADZ08ZC911861010405400A2X352ZK5",
  "2efmaumydWduWZpppyWWWWWfmWyzeedXuX+WWyyy/WWWWWYiWddg20YWWWWWWWWaWWmWWWWWWaaXWWWWWWWWWW",
  "XWWaWWWWWWXXWeWWWWWW00XWWWWWWWWYWWgWWWWWbYYmmmXaWWYWWWWmWYmWWWWXemqaaWfWWWG0uWiWWpWYuX",
  "XnnniWmWWaWmWieXWWauWsWeiiihWaWWXWaWZYW80Zz+//l////v//X/////mxwkY/zt//x///+l/ul////yc+",
  "pmt/j//+VYXWWmWWWWcWW+WWWWWlabnzWYeWWaWWWXmWdmWWWWZvXileWoWWX00003056"]
@[expose] def ext_full_delete_binary : List (SigEntry × Nat) := []

@[expose] def hint_full_prioritize_binaries_m6 : x64Isa.Hints := _decH #[
  "XC2A0A1E19181F0B500037070205070556031B050523015405200520000B020B4646464601060205460105",
  "1D0570011001005FF9E7AB9D82CD502016FF9E7AB9D8ID11601027HCFF9E7AIDD8B9207702008HCFF9E7AI",
  "DB9V7D83104803069HCFF9E7AIDXS7XU0D8B911901009HCFF9E7AIDXS7XU0D8B911901000kWW+ldpmWWXmd",
  "iuWpWWddWr90meWaWWWWWWXWmYWWXWWWYWWWW00eaWYmWWWWWqmeXWWWrWYfWWYW00eeaYWWWaWmZaeWXWWZYW",
  "W00ddp/ul////+Y/lydi+b/xb//x/VuiWdmWWWWXzWmZupXwWawWWaW00006056781"]
@[expose] def ext_full_prioritize_binaries_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_sort_bin_watches_fid : x64Isa.Hints := _decH #["000000000000100000"]
@[expose] def ext_full_sort_bin_watches_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_has_ternary : x64Isa.Hints := _decH #[
  "Y7590E2B130311480A052B470500082F052B430507082G03000B00031014073101080815381B022601066D",
  "1B05060D0D055106012M0G0500020G080307080307080G0C050C052G0G60011001017I1466A7F5E99G3208",
  "7S20267F6A5E99I14627867203AXV4XT3XTIY78Y7JXRL7F6A5E9911Ak0105BYKHXV4XT3XTIY78Y7JXRL7F6",
  "A5E9920CBy0200CYKHXV4XT3XTIY78Y7JZ2DXRL7F6A5E9930C6CXu03030601B08407AY7630B312334Q232C",
  "0XnmWb/ZXkWdbWWZvmWlcXzaP0aXWmWWYWWWWWWWWWmWWWWWWaWWWmWW00oWmfWXXgWXXeWWgWeWWWeWYYWWee",
  "WX00emeWvXWYXZmWWXuWWdWWyW00/+x+/j+qzZ/zzl//h/l//nklxxv/ll/zVXaXWoXhYyWYYmWWqWmWWknmaa",
  "cWmmWY00046056781"]
@[expose] def ext_full_has_ternary : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_full_wsort_sift,
    hint_full_wstack_radix_sort_m6, hint_full_wstack_defrag_m6, hint_full_watch_push_slow_m6,
    hint_full_watch_push_m6, hint_full_wstack_defrag, hint_full_watch_push,
    hint_full_watch_pop_c0, hint_full_unwatch_large, hint_full_has_bin,
    hint_full_delete_bin_side, hint_full_delete_binary, hint_full_prioritize_binaries_m6,
    hint_full_sort_bin_watches_fid, hint_full_has_ternary]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch
