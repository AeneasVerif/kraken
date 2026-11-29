module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rsi, Reg64.rax, Reg64.rdx, Reg64.r8, Reg64.rcx, Reg64.rbx, Reg64.r9, Reg64.rbp,
  Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nz), (.gpr Reg64.rcx), (.gpr Reg64.rdx), (.gpr Reg64.r12),
  (.gpr Reg64.rax), (.gpr Reg64.r14), (.flag CondCode.z), (.gpr Reg64.r9), (.gpr Reg64.rbx),
  (.flag CondCode.c), (.gpr Reg64.r8), (.flag CondCode.nc), (.gpr Reg64.rbp), (.gpr Reg64.r15),
  (.gpr Reg64.r13), (.flag CondCode.l), (.slot 11 .w64), (.gpr Reg64.rdi), (.slot 0 .w64),
  (.slot 8 .w64), (.slot 6 .w64), (.slot 10 .w64), (.slot 7 .w64), (.slot 9 .w64),
  (.slot 5 .w64), (.slot 4 .w64), (.slot 2 .w64), (.slot 1 .w64), (.slot 3 .w64)]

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
  "b64031121314150535053606070806595A29012B170B0B0C0C21090D2B5A012B0E0B45053F0F0F090A4207",
  "170707050A050B11080807090207020A0A2G070A1B0A0A0B2B4A0502110B0B07090A050A050A122525250A",
  "05050C0D0235053B0E070B0A3809110A05050A08070A1A050C0A6838383805080C0A68050A3E0E253B5235",
  "0A0B0A0B0A210A4B0711020A0A7208050A28050A050A1A050C0AA5020C0A350A060606450C05N001500102",
  "6QHX26G34I5JEK2F96G200CQHX26G34I5JEK6LX1MI480LNX8O2P5CYaG203EXFPQHX26G34I5JEK6LX1MI480",
  "LNX8OXG50Eaf0003HXPQ4IXFPY0D80I4QHX266LX1M5JLNG3XGRXOQX8OEK4F95BHXnm0400KXPQ4IXFPY7BY0",
  "D80I4QHX266LX1M5JLNG3Y4FXGRXOQX8OEKY590KcZW0004LYEEEKI44IYRFYLS6LXGR5JYFTG3Y0D80LNXOQX",
  "PQXFPQHX26X1MX8O295LXmmu0203OYEEXPQ4IXFPY0D80I4QHX266LX1M5JLNG3XGRXOQX8OEKYRFYLSYFTZ22",
  "YU9YV50OZZZW000FIQHX26G34I5J6LX1MI480LNEKY4FXGRXFPXOQX8OXPQY7B0IXmYG000JXPQ4IXFPY7BY0D",
  "80I4QHX266LX1M5JLNG3Y4FXGRXOQX8OEK15JcZW0102FQHX26G34I5JEK6LX1MI480LNX8OY4FXG5XGR12FYa",
  "G101GQHX26G34I5J6LX1MI480LNEKY4FXGRXFPXOQX8O0GXmYG002LQHX266L4IX1MI4805JLNG3Y4FXGRXFPX",
  "OQX8Ob5DXPQbGEb62bIBEK19LuaG100LQHX266L4IX1MI4805JLNG3Y4FXGRXFPXOQX8Ob5DXPQbGEb62bIBEK",
  "15LuaG105LQHX26G34I5J6LX1MI480LNEKY4FXGRXFPXOQX8Ob5DXPQbGEb62bIB0LXmYG000LQHX266L4IX1M",
  "I4805JLNG3Y4FXGRXFPXOQX8Ob5DXPQbGEb62bIBEK15LuaG100LQHX266L4IX1MI4805JLNG3Y4FXGRXFPXOQ",
  "X8Ob5DXPQbGEb62bIBEK15LuaG10B44I505Je2F04600184I5Je2Fe39EKX26QHG318821008X26G34I5Je2Fe",
  "39EKQH2588820874I5Je2Fe39EKX26QH07200084I5Je2Fe39EKX26QHG3158210084I5Je2Fe39EKX26QHG31",
  "58210O12300322104236284371230743B1384G83953A6170357D43433218224A02260O2218422486431133",
  "382230B2231XM2241XK221442234YQ2214A22490223462212A2354J226BZ042182003a15l///////////VX",
  "M5l///////////VY752yWbuWcWXgrhWWWWZWZzmWnmWWWWWcdvucZmZyWXvvv+WWWWWauWkkWWZcuWWWWaWZiu",
  "WeWuWWaWWYcWddnmaXmcWbmX+/WkkgqT0XXWWYWaWWWWWXYYWaWWYWWWeeaWaWWWWWWYWWeWWWWWWYYWmWWWWW",
  "WfWWWWWWWWWWWWWWWWWWWWfWWWWWWamWWWWWaWWWWWWWW00mWXWYmWWWXenXWYWWXfaXaaYWYWWWWWWXWWbWWW",
  "WWYnXeeeWoWWaWmWWaWmeWWeWWbWrWqmWYaqmaWWWYeWWeqeYYWWYWWWX00XmYWeWWXWaWWXWXimWWmWWWWWWW",
  "uWWfmXiWmuuusWeWWYWeWcaYWXYeWWWWoWWaeWWWWWWoWWWYWpYmmWWmWWWmWYaWcaWW00X//+//y/ul///ycy",
  "y/uZzybtztpv/v//////y//m/////ujzdXl+x//t+///t+lgl/l//r+n+mglvss/t///xl//kdlxx//x///zV0",
  "00C65789AB"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_transitive_sort_candidates : x64Isa.Hints := _decH #[
  "X42A101F16290205050C1B0B0A1115040A3D3808381C1I223303331A070C1C3E0A050B0B01B000000015AF",
  "C6F9805J1B501006I55J80AFC6F91B601025AFC6F9805J1B501016AFC6F9805JQB0600007AFC6F9S4QB805",
  "J1E701019UEAFC6F9S4QB805JX1D189e01019AFC6F9S4QB805JUEX1D159e0100AAFC6F9805JQBUEX1DXB8S",
  "415Aa0101DXD5AFC6F9805JQBUEX1DXEIS4XH2XB813DYe0102DXEIAFC6F9805JQBUEX1DXB8S4XH2XD50DYe",
  "000212300922100XmaWXuyuXuyuWWWWwK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuie",
  "aWWWW00+/d+/jl///l//+/kll/T000265789AB"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : x64Isa.Hints := _decH #[
  "XB411D1527070724161E014I0I07372I00120A1C312117112D51370027071711170027071117117F0A2505",
  "2AA001D001002495F0200047CT49K4IRM6OE5F10701008OEM6K449AD5FCTIR202802019OEM6K449AD5FCTI",
  "RR210901039CT49K4IRM6OEXC0XCS5F0900012CT491D201007CT49K4IRM6OEXCS1F701048CT49K4IRM6OEX",
  "CSXIF0800009CT49K4IRM6OEXCSXIFXRD09e00070409005CJ233172321R2310X92300Y32213222130imZyW",
  "caemWaoWWkdxYaejWWXnucXgWcq30YWWWWnYWaWWWnWmWenWWYaWaYWWWWWW80mXWWWWenbWfaqWmeWaemmXYW",
  "YXWaWbeW40iWWWWWWWWWWYWnWWWWWWWmeYWWWWW00/+/y////kzn/jsd+/l/tk+/zv/xy/t/rl/N000465789A", "B"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 72),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 392),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_defrag_vectors_impl", [i64], []), 136)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232),
   (("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_defrag_vectors_impl", [i64], []), 136)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive
