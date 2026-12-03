module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rdi, Reg64.rax, Reg64.rsi, Reg64.rbx, Reg64.r9, Reg64.rcx, Reg64.rdx,
  Reg64.rbp, Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.r8), (.gpr Reg64.rcx),
  (.gpr Reg64.r13), (.flag CondCode.z), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.flag CondCode.c),
  (.flag CondCode.nc), (.gpr Reg64.rdi), (.gpr Reg64.rbp), (.gpr Reg64.rdx), (.gpr Reg64.r15),
  (.gpr Reg64.rsi), (.flag CondCode.l), (.slot 13 .w64), (.gpr Reg64.r12), (.slot 1 .w64),
  (.slot 9 .w64), (.slot 2 .w64), (.slot 11 .w64), (.slot 8 .w64), (.slot 4 .w64),
  (.slot 12 .w64), (.slot 0 .w64), (.slot 7 .w64), (.slot 10 .w64), (.slot 6 .w64),
  (.slot 3 .w64), (.slot 5 .w64)]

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

@[expose] def hint_kissat_transitive_reduce_literal : x64Isa.Hints := _decH #[
  "b9403112131412023202350506070558595401221602020A0A2104072209016B070B4C0C3D0D0D0E094406",
  "1606060209020E110F0F060E04060409092G06091F09090F2F490204110E0E0607090209690134091B2424",
  "240902020A0D043B0B32070607093C0211090B0B090C0609190B0A6D3D3D3D020D0A096B02093202223B5F",
  "3809080908090809080921094206110D0972040809240809080919020AA2040A093209050505420A02P001",
  "2001026QHX25G34I5JEK2EF6G200CQHX25G34I5JEK6LX1MIN80LOX8P32F8CYaG300CQHX25G34I5JEK6LX1M",
  "IN80LOX8P2F8CYaG207HXSQ4IXIRY3S80INQHX25XJ8G3XRQX8P5J6LX1MLOEK3E7CHtW0300IY3S4I6LXJ85J",
  "G3XSQXIR80ICINEKLOXRQQHX25X8PX1M42E74IceWG402IXSQ4IXIRY3S80INQHX25XJ8G3XRQX8P5J6LX1MLO",
  "YGTEK3274ItW0300IXSQ4IXIRY3S80INQHX25XJ8G3XRQX8P5J6LX1MLOYGTEK22EItW0200NY9UYCVY3S4IYT",
  "DYNC6LXJ85JYHBG3XSQXIR80INYGTEKLOXRQQHX25X8PX1M272NceWu0203QY9UXSQ4IXIRY3S80INQHX25XJ8",
  "G3XRQX8P5J6LX1MLOYCVYGTEKYTDYNCYHBZ44Z07Z120QiXkW000JIaUEQHX25G34I5JEK6LX1MIN80LOXJ8XI",
  "FXRQX8PXSQb0C0IXmf0000LXSQ4IXIFb0CY3DY3S80I2INaUEQHX25XJ8G3XRQX8P5J6LX1MLOEK14LhmW0102",
  "EaUEQHX25G34I5JEK6LX1MIN80LOX8PXJ81FEaf0101GaUEQHX25G34I5JEK6LX1MIN80LOXJ8XIFXRQX8P0GX",
  "mf0002LaUEQHX25XJ84IXIFG3XRQX8PbIDXSQbTVbJ4bV75J6LX1MIN80LOEK12LYmi0100LaUEQHX25XJ84IX",
  "IFG3XRQX8PbIDXSQbTVbJ4bV75J6LX1MIN80LOEK1BLYmi0105LaUEQHX25G34I5JEK6LX1MIN80LOXJ8XIFXR",
  "QX8PbIDXSQbTVbJ4bV70LXmf0000LaUEQHX25XJ84IXIFG3XRQX8PbIUXSQbTVbJ4bV75J6LX1MIN80LOEK12L",
  "Ymi0100LaUEQHX25XJ84IXIFG3XRQX8PbIUXSQbTVbJ4bV75J6LX1MIN80LOEK12LYmi010B44I545JeIE0460",
  "0184I5JeIEeJFEKX25QHG314821008X25G34I5JeIEeJFEKQH2848820774I5JeIEeJFEKX25QH07200084I5J",
  "eIEeJFEKX25QHG3128210084I5JeIEeJFEKX25QHG3128210V02001D239244342219M43D2313183C43B5386",
  "327P227B022112228802302223A50237322373023739227996365356332Y12258X12256B223702237S2220",
  "82355X0233702337S2273C22735222512260A226C02270XA224DYQ42292615a15l///////////VXM5l////",
  "///////VYI52Y56aH6ZmWtWWuWbgriWWWZWZzmaiWWWWWWXn+kXmyW/WWkkklmWWWWfmWyyWWcjmWWaWWWaWZi",
  "uWeWuWWaWWYcWddnmWiXmXiWX+/WkkgqT0aaWWeWmWWWWXYYWaWWaWWYYXXXXWWWWWWWmWYWWWWWWaaXWWWWWW",
  "WoWWWWamXWmWWmWWeXWXWWWafWWWWWWWeWWWWXWWWWWWWWW00YWWaWgWWWWenXWYWWYfWfXWmmmmWWWWWWeWXe",
  "WWWWXYYmmmXaWWeXWWWeYeWmeWWeWWbWrWqmWYaqmaWWWXaWYbYWmYWWYWWWX00cWeXWWWaaWWXWXimWaWWWWW",
  "WWWcWWYiWhWacccbmmWWaWmWieaWYamWWWWWWoWWaeWWWWWWoWWWYWpYmmWaWWWaWWYaWcaWW00d//x//p/X//",
  "//cyy/uZzvj/jy+kkkl//////d/yd////yxwkY/zt//lz///lxl+lgl/l//r+n+mglvss/t///zt/xmh+/x//x",
  "///zV000E64809AB"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_transitive_sort_candidates : x64Isa.Hints := _decH #[
  "X4291F1510280402020A13030911120I093C3707371A1B243D0D3D19060A1A3E0902030301B000000015A5",
  "C0F88F5Q13501006I25Q8FA5C0F813601025A5C0F88F5Q13501016A5C0F88F5QQ30600007A5C0F8SIQ38F5",
  "Q1E701019UEA5C0F8SIQ38F5QX1C179e01019A5C0F8SIQ38F5QUEX1C129e0100AA5C0F88F5QQ3UEX1CXB7S",
  "I12Aa0101DXD2A5C0F88F5QQ3UEX1CXEBSIXH4XB71DDYe0102DXEBA5C0F88F5QQ3UEX1CXB7SIXH4XD20DYe",
  "000232303722700XmaWXuyuXuyuWWWWwK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuie",
  "aWWWW00+/d+/jl///l//+/kll/T000264809AB"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : x64Isa.Hints := _decH #[
  "XN411C12260606251410014B0B060409360409240E04091A312116112C5136002606161116002606110I09",
  "160I09110I092I095I092202298001C001002485I0200048CU48K5ILMQO0OJ5I1E80100A48ACO0OJM2MQK5",
  "5ICUIL2E4A02069CU48XFEK5ILMQO0OJ5I0900012CU481C201008CU48XFEK5ILMQO0OJ1I80104ACU48XFEK",
  "5ILMQO0OJXLIXUC0Am000C04003041J23326231A04306322Y82220122A1X222A1722A1722A1722A1P22232",
  "22231XM6XoW/WWZWaWmYWWoeWXu/ienXqWWiWyWcXgWcq30eWWXWaWmYWWmWWYaYWXYaWWemWmWmWWWWWW80YW",
  "aWWWmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/x/p//+lvlby",
  "sdzsu/xz/+zxx/td/b/a/t/rl/N000464809AB"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 72),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 456),
   (("kissat_search_propagate", [i64], [i64]), 1016),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_search_propagate", [i64], [i64]), 1016),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive
