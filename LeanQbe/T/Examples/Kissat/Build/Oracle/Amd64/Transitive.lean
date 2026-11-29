module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rsi, Reg64.rax, Reg64.rcx, Reg64.r9, Reg64.rdx, Reg64.r12, Reg64.rbp, Reg64.r14,
  Reg64.rbx, Reg64.r13, Reg64.r15, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbx), (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.r8), (.gpr Reg64.r13),
  (.gpr Reg64.rsi), (.flag CondCode.z), (.gpr Reg64.rbp), (.gpr Reg64.r12), (.flag CondCode.c),
  (.flag CondCode.nc), (.gpr Reg64.r9), (.gpr Reg64.r15), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.l), (.gpr Reg64.r14), (.slot 10 .w64), (.gpr Reg64.rdi), (.slot 0 .w64),
  (.slot 8 .w64), (.slot 5 .w64), (.slot 6 .w64), (.slot 11 .w64), (.slot 7 .w64),
  (.slot 9 .w64), (.slot 3 .w64), (.slot 1 .w64), (.slot 2 .w64), (.slot 4 .w64)]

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
  "b7403112131412023202350506070558592701221602020A0A2107082259012B020B4B0B3C0C0C07094D06",
  "1606060209020B110E0E06070D060D09092F06091B09090B2B49020D110B0B060709020902091D22222209",
  "02020A080D32023B07060B093E0711090202090E0609120E0A6E3E3E3E020E0A096702093202223B523G09",
  "0G090G090G090G0921094206110E09720D0G092D0G090G09120E0AA20D0A093209050505420A02M0012001",
  "026QHX25G34I5JEK2CL6G200CQHX25G34I5JEK6MX1NI480LOX8P2LGCYaG206HXPQ4IXFLY0880I4QHX256MX",
  "1N5JLOG3XGGXOQX8PEK4C72BHXnm0400KXPQ4IXFLY7BY0880I4QHX256MX1N5JLOG3Y4CXGGXOQX8PEKY570K",
  "cZW0004LYEREKI44IYRCYLS6MXGG5JYFTG3Y0880LOXOQXPQXFLQHX25X1NX8P272LXmmu0203OYERXPQ4IXFL",
  "Y0880I4QHX256MX1N5JLOG3XGGXOQX8PEKYRCYLSYFTZ2DYU7YV20OZZZW000FIQHX25G34I5J6MX1NI480LOE",
  "KY4CXGGXFLXOQX8PXPQY7B0IXmYG000JXPQ4IXFLY7BY0880I4QHX256MX1N5JLOG3Y4CXGGXOQX8PEK12JcZW",
  "0102EQHX25G34I5JEK6MX1NI480LOX8PY4CXGG1LEYaG101GQHX25G34I5J6MX1NI480LOEKY4CXGGXFLXOQX8",
  "P0GXmYG002LQHX256M4IX1NI4805JLOG3Y4CXGGXFLXOQX8Pb58XPQbGRb6DbIBEK17LuaG100LQHX256M4IX1",
  "NI4805JLOG3Y4CXGGXFLXOQX8Pb58XPQbGRb6DbIBEK12LuaG105LQHX25G34I5J6MX1NI480LOEKY4CXGGXFL",
  "XOQX8Pb58XPQbGRb6DbIB0LXmYG000LQHX256M4IX1NI4805JLOG3Y4CXGGXFLXOQX8Pb58XPQbGRb6DbIBEK1",
  "2LuaG100LQHX256M4IX1NI4805JLOG3Y4CXGGXFLXOQX8Pb58XPQbGRb6DbIBEK12LuaG10D44I5E5Je5C0460",
  "0184I5Je5Ce6LEKX25QHG31D821008X25G34I5Je5Ce6LEKQH2GD8820874I5Je5Ce6LEKX25QH07200084I5J",
  "e5Ce6LEKX25QHG3128210084I5Je5Ce6LEKX25QHG3128210X5623007238144371228723A102230E4140354",
  "0A3953B6364170357J23312222B02240O43432284224464323311822408221122242E22119221172211F22",
  "11122110221122222822111221132211X522134224352316YH223112223A222902243B2351X0227AYS2215",
  "142282403a15l///////////VXM5l///////////VY752kWYyWZWWrgrmWWWZWZzmXZWWWWWWWZZyyZXuX+WWy",
  "yy/WWWWWauWkkWWZcuWWWWaWZiuWeWuWWaWWYcWddnmaXmcWbmX+/WkkgqT0mmWXWYWWWWWXYYWaWWYWWWmmee",
  "eYWWWWWWXWWaWWWWWWYYWmWWWWWWfWWWWWWWWWWWWWWWWWWWWfWWWWWWamWWWWWaWWWWWWWW00eWWmXeWWWWeX",
  "XWYWWWYeYeeaaaXWWWWWWWmWYmWWWWWmXeeeWoWWaWmWWaWmeWWeWWbWrWqmWYaqmaWWWYeWWeqeYYWWYWWWX0",
  "0uXWaWWWmaWWXWXimWXWWWWWWWWWiWWauWsWeiiihWeWWYWeWcaYWXYeWWWWoWWaeWWWWWWoWWWYWpYmmWWmWW",
  "WmWYaWcaWW00///l/+lyd////dyy/uZzyhlxldpppy//////+l/ul////+lzdXl+x//t+///t+lgl/l//r+n+m",
  "glvss/t///xl//kXlxx//x///zV000C686597A"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_transitive_sort_candidates : x64Isa.Hints := _decH #[
  "X42915141G200D02020A13030911120809373B0B3B1A1I2D3E0E3E19060A1A3C0902030301B000000015A4",
  "CGF0855J13501006I25J85A4CGF013601025A4CGF0855J13501016A4CGF0855JQ30600007A4CGF0S8Q3855",
  "J1C701019UCA4CGF0S8Q3855JX171B9e01019A4CGF0S8Q3855JUCX17129e0100AA4CGF0855JQ3UCX17XBBS",
  "812Aa0101DXD2A4CGF0855JQ3UCX17XEIS8XHDXBB1EDYe0102DXEIA4CGF0855JQ3UCX17XBBS8XHDXD20DYe",
  "000212300922100XmaWXuyuXuyuWWWWwK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuie",
  "aWWWW00+/d+/jl///l//+/kll/T0002686597A"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : x64Isa.Hints := _decH #[
  "XN411712260606241D1G014I0I060D09360D09220C0D091A312116112751360G26061611160G2606110809",
  "160809110809280958092202298001700100240580200048CQ40K4ISMJOGOR581C80100A40A7OGORMEMJK4",
  "58CQIS2CDA02069CQ40XFCK4ISMJOGOR580900012CQ4017201008CQ40XFCK4ISMJOGOR1880104ACQ40XFCK",
  "4ISMJOGORXL8XU70Am000C0405008BJ23316231704302321Y8221012271X22271722717227172271P22132",
  "22130XoW/WWZWaWmYWWoeWXu/ienXqWWiWyWcXgWcq30eWWXWaWmYWWmWWYaYWXYaWWemWmWmWWWWWW80YWaWW",
  "WmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/x/p//+lvlbysdz",
  "su/xz/+zxx/td/b/a/t/rl/N0004686597A"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 72),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 440),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive
