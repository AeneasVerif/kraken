module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rsi, Reg64.rax, Reg64.rdx, Reg64.r8, Reg64.rcx, Reg64.r9, Reg64.rbx, Reg64.rbp,
  Reg64.r13, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.gpr Reg64.rax), (.flag CondCode.nz), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.gpr Reg64.r12), (.gpr Reg64.r14), (.flag CondCode.z), (.gpr Reg64.rbx), (.flag CondCode.c),
  (.gpr Reg64.r8), (.flag CondCode.nc), (.gpr Reg64.rbp), (.gpr Reg64.r15), (.gpr Reg64.r13),
  (.gpr Reg64.r9), (.flag CondCode.l), (.slot 10 .w64), (.gpr Reg64.rdi), (.slot 0 .w64),
  (.slot 8 .w64), (.slot 6 .w64), (.slot 11 .w64), (.slot 7 .w64), (.slot 9 .w64),
  (.slot 5 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 1 .w64), (.slot 4 .w64)]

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

@[expose] def hint_kissat_transitive_reduce_literal : x64Isa.Hints := _decH #[
  "bE4001221314151101310136060708062821014928022A170A0A0B0B22080C2A59022A0D0A0A31013E0E0E",
  "080943071707070109010A120F0F070803070309092G07091A09090A0A1A490103120A0A07080901090109",
  "1321011101110901010B0C0331013A0D070A093F0812090101090F070919010B096F3F3F3F010F0B096F01",
  "093D0D213A0A4331090A090A0922094A0712030909730F01092F0109010919010B09A1030B093109060606",
  "410B01N0011001027QHX26G44I5JEK9J2E87G200EQHX26G44I5JEK9J6LX1MI580X5MLNX9O2P1EG203GXFPQ",
  "HX26G44I5JEK9J6LX1MI580X5MLNX9OXG10GX0003JXPQ4IXFPY0C80I5QHX266LX1M9JX5M5JLNG4XGRXOQX9",
  "OEK4E81AJaW0400MXPQ4IXFPY7AY0C80I5QHX266LX1M9JX5M5JLNG4Y4EXGRXOQX9OEKY580MeW0004NYEDEK",
  "I54IYREYLS6LXGR5JYFTG4Y0C80LNXOQXPQXFPQHX26X1M9JX5MX9O281Ne0203QYEDXPQ4IXFPY0C80I5QHX2",
  "66LX1M9JX5M5JLNG4XGRXOQX9OEKYREYLSYFTZ23YU8YV10QeWeW000FKQHX26G44I5J6LX1MI5809JX5MLNEK",
  "Y4EXGRXFPXOQX9OXPQY7A0KG000LXPQ4IXFPY7AY0C80I5QHX266LX1M9JX5M5JLNG4Y4EXGRXOQX9OEK11LeW",
  "0102HQHX26G44I5JEK9J6LX1MI580X5MLNX9OY4EXG1XGR13HG101IQHX26G44I5J6LX1MI5809JX5MLNEKY4E",
  "XGRXFPXOQX9O0IG002NQHX266L4IX1MI5809JX5M5JLNG4Y4EXGRXFPXOQX9Ob5CXPQbGDb63bIAEK18Nm0100",
  "NQHX266L4IX1MI5809JX5M5JLNG4Y4EXGRXFPXOQX9Ob5CXPQbGDb63bIAEK11Nm0105NQHX26G44I5J6LX1MI",
  "5809JX5MLNEKY4EXGRXFPXOQX9Ob5CXPQbGDb63bIA0NG000NQHX266L4IX1MI5809JX5M5JLNG4Y4EXGRXFPX",
  "OQX9Ob5CXPQbGDb63bIAEK11Nm0100NQHX266L4IX1MI5809JX5M5JLNG4Y4EXGRXFPXOQX9Ob5CXPQbGDb63b",
  "IAEK11Nm010B34I5Je2E03200194I5Je2Ee38EK9JX26QHG41F921009X26G44I5Je2Ee38EK9JQH21F982088",
  "4I5Je2Ee38EK9JX26QH08200094I5Je2Ee38EK9JX26QHG4119210094I5Je2Ee38EK9JX26QHG4119210S123",
  "0002210323013236284371230743A138402250F83913B6170357D43333218224B022502228BH2343322184",
  "22486231182230B2231XM2241XK221342233YQ2213A22490223362212A2354J225AZ042182403a15l/////",
  "//////VXM5l///////////VY752yWbuWcWXgrhWWWWZWZzmWnmWWWWWcdnucZmZyWXvvv+WWWWWauWkkWWYauW",
  "WWWaWZimWeWuWWaWWYcWddXmaXmcWbmXyxWkkgqP0XXWWYWaWWWWWXYYWaWWYWWWeeaWaWWWWWWYWWeWWWWWWY",
  "YWmWWWWWWfWWWWWWWWWWWWWWWWWWWWfWWWWWWamWWWWWaWWWWWWWW00mWXWYmWWWXenXWYWWXfaXaaYWYWWWWW",
  "WXWWbWWWWWYnXeeeWoWWaWmWWaWmeWWeWWbWrWqmWYaqmaWWWYeWWeqeYYWWYWWWX00XmYWeWWXWaWWXWXimWW",
  "mWWWWWWWuWWfmXiWmuuusWeWWYWeWcaYWXYeWWWWoWWaeWWWWWWoWWWYWpYmmWWmWWWmWWWWcaWW00X//+//y/",
  "ul///ycyy/uZzybtztpv/v//////y//m/////ujzdXl+x//t+///t+lgl/l//r+n+mglvss/t///xl//kdlxx/",
  "/x///zV000C66798AB"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_transitive_sort_candidates : x64Isa.Hints := _decH #[
  "X8291816102C0301010B1A0A0912110E0935052F0F052F1B1I23032404032419070B1B3D09010A0A02B000",
  "000015A6C0FC885J1A501006I15J88A6C0FC1A601025A6C0FC885J1A501016A6C0FC885JQA0600007A6C0F",
  "CSEQA885J1D701019UDA6C0FCSEQA885JX151F9e01019A6C0FCSEQA885JUDX15119e0100AA6C0FC885JQAU",
  "DX15XBFSE11Aa0101DXD1A6C0FC885JQAUDX15XEISEXH3XBF14DYe0102DXEIA6C0FC885JQAUDX15XBFSEXH",
  "3XD10DYe000212300922100XmaWXmuuXmuuWWWWwK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWW",
  "WuiWWuieaWWWW00+/d+/jl///l//+/kll/T000266798AB"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : x64Isa.Hints := _decH #[
  "XD4215112707072C161D024I0I07372I0013091B32221712200E4237002707171217002707121712204509",
  "210129A001C001002485E0200047CQ48KCIRM6OD5E10701008ODM6KC48A55ECQIR203802019ODM6KC48A55",
  "ECQIRR310901039CQ48KCIRM6ODXC0XCS5E0900012CQ481C201007CQ48KCIRM6ODXCS15701048CQ48KCIRM",
  "6ODXCSXI50800009CQ48KCIRM6ODXCSXI5XR009e00070408006CJ233172321R2310X92300Y32213222130i",
  "mZuWcaemWaoWWkdpYaejWWXnucXgWcq30YWWWWnYWaWWWnWmWenWWYaWaYWWWWWW80mXWWWWenbWfaqWmeWaem",
  "mXYWYXWaWbeW40iWWWWWWWWWWYWnWWWWWWWmeYWWWWW00/+/y////kzn/jsd+/l/tk+/zv/xy/t/rl/N000466",
  "798AB"]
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
