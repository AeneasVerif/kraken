module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.slot 4 .w64), (.slot 0 .w64), (.slot 1 .w64),
  (.slot 3 .w64)]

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

@[expose] def _rLoc (cs : List Char) : Option (Loc armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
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

@[expose] def _rEntry (cs : List Char) : Entry armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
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

@[expose] def hint_full_probe_dticks_m6_hdr : armIsa.Hints := _decH #[
  "B2000010000120302020402200120010114201000262300022000XW00G080eW00zd/FYuWG0010"]
@[expose] def ext_full_probe_dticks_m6_hdr : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0)]

@[expose] def hint_full_probe_m6 : armIsa.Hints := _decH #[
  "j6420215220602020606270809020A42090B1C0D1E02014F110F020C0F03120102010212011G02010H0H0I",
  "1J020302020C0402010202020102030C021J1G02010H0H2G02010H0H02011J1G02010H0H02011J1G02010H",
  "0H1J020102010212011G02010H0H0I1C001J02020F03010F0F0K02010202020102030C021J1G02010H0H2G",
  "02010H0H02011J1G02010H0H02011J1G02010H0H02011J1G02010H0H02020F0F2403020C0C040C0C0F010K",
  "22011G02010H0H02010I0I020103002J1G02010H0H0L02010J0G030C110F044E110E0F0C031J0G031G0201",
  "0H0H0202010209010922011G0202010H0H1G1J0M0302021904020201020909020202010902030C02091J03",
  "12011J1G0202010H0H1G0202010H0H2G0202010H0H22010200020200001J1G0202010H0H02020102090109",
  "22011G0202010H0H1M27100209091J080202030109090K020201020909020202010902030C02091J031201",
  "1J1G0202010H0H1G0202010H0H2G0202010H0H22011J1G0202010H0H12020F0F2403090C1C040C0C0F010K",
  "32011G0202010H0H0G02010M0707020103020000002J1M02010H0H023G2G2G0202010H0HXK00120010034H",
  "B55N030001C4HM7B5X4DJ6X3OX1BX0PVQN85NQA1GC0100D4HM7B5N85NX5GQAX4DJ6X1BX0PVQX3O1MD0100E",
  "4HM7X6EB5X4DJ6X3OX1BX0PVQN85NX5GQA22CE0202E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0000E4H",
  "M7B5J6X1BX0PVQX4DX3ON85NX5GXLMQA0E0000E4HM7B5N85NX5GXLMQAX4DJ6X1BX0PVQX3O0E0006E4HM7B5",
  "N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0000E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0002E4HM7B5N85N",
  "X5GXLMQAX4DJ6X3OX1BX0PVQ0E0001E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0004E4HM7B5N85NX5GX",
  "LMQAX4DJ6X3OX1BX0PVQ0E0003E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0004E4HM7B5N85NX5GXLMQA",
  "X4DJ6X3OX1BX0PVQ0E0000E4HM7B5N85NX5GXLMQAX4DJ6X1BX0PVQX3O0E0000E4HM7B5N85NX5GXLMQAX4DJ",
  "6X3OX1BX0PVQ0E0006E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0000E4HM7B5N85NX5GXLMQAX4DJ6X3O",
  "X1BX0PVQ0E0003E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0001E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX",
  "0PVQ0E0004E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0003E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ",
  "0E0003E4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ0E0003FcIF4HM7B5N85NX5GXLMQAX4DJ6X3OX1BX0PVQ2",
  "2CF0200F4HM7B55NX5GXLMX4DJ6X3OQAN8X1BX0PVQcJ20F0002E4H5NX5GXLMB5M7X4DJ6X3OX1BX0PVQN8QA",
  "0E0006E4HM7B55NX5GXLMX4DJ6X3OX1BX0PVQQAN80E0001F4HM7B55NX5GXLMX4DJ6X3OX1BX0PVQQAdDIN80",
  "F0003E4HB55NM7X4DJ6X3OX1BX0PVQN8QAX5GXLM1FE0100G4H5NX5GXLMdS2dRLB5M7X4DJ6X3OX1BX0PVQN8",
  "QA2CFG020844HB55N6I1G4010044HB56I5N04000044HB55N6I04000664HB55N6IfEGfHM06000064HB55N6I",
  "fEGfHM06000264HB55N6IfEGfHM06000164HB55N6IfEGfHM0600085h6G4HB55N6I05000344HB55N6I1G401",
  "0054HB5h6G6I5N0500005h6G4HB55N6I05000674HB55N6Ih6GiF7iN807000074HB55N6Ih6GiF7iN8070003",
  "74HB55N6Ih6GiF7iN807000174HB55N6Ih6GiF7iN807000844HB55N6I0400045kUF4HB55N6I29C5020054H",
  "B55N6IkV905000854HlPGB55N6I05000174HlPGB55N6IlU7lSM07000324HB502000F043410200203062214",
  "N6304315330Y72200122108220032210ZL232452242G2201122118220132211qQ22140YYYWWWmWWWWWWWme",
  "WWYWWaWWmWmWWmWWmWXWXWWWWWWWWWWWgqWWmeWWWWWeWWeWXWWWmWXWXWWWWWWWWeWaWWmeWWWWWmWWYuYWWW",
  "WYWWWWWWYWWWWWWWWXWWWWmWWWeWWWaWWeWWWWWWWWWeWXWWWWWWXWWWWmWWWeWWeWWWWWWWWWWaWWWWWbmWny",
  "cXn20YWWmXWWWYWoeWYeWWWYaaWWWWWWWWWWWWWWWWWWWWWWWWWYWYWmWWXWYWWWWWWWWWWWWWWWWWWWWWWWWY",
  "WYWmWWWmaWWWYWWWWWWeXWWWWaoWXaWWWWeWWWaWWWYWWWWWWWWaWYaamWWWWWWeaWWWWeWWWaWWWWWWWWYWXY",
  "XWWWWWXWmmWWWWWWWW00XWWWWWaXWWeWmWeXWXaWXaWWeXYWWeWWeWWmYabWWXWWYYYeeWWWeXWXWeWaWmXWWm",
  "WWeWWmYabWWWmWXXWfWWeXWXWeWaWfYWWmXbWWmaWaWmWmaWfWWoWWeYaWaXYWYWnWXWWYWmWYWXYYeeWWeYWa",
  "YeWeYaWaXYWYWWYWmWXWWnWoWXWeWmeeWXWWWWWW00YWWWWWWWWWWmWWWWWWWWWWWWWWWWWWWWeWWWWWmWWWWW",
  "WWWWWWWWWZmWWWWWWWWWWWWWaWWWWWYWWWWWWWWWWWWWWeeWWWWWWWWWWWWWWWWaWWWWWWWWWWWWWWWWWWWWWW",
  "eWWWWmWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWaWWWWWWWWWmmWWWWyW00/z/////tzu/l+//lz/zslzt//lzx//",
  "l//l/+/xtr/dz//xxxll///lz/z/l/t+/z/+///l/+/xtr/p+//zz/j//lz/z/l/t/bvd+tyr/+/tlt+/+/t/j",
  "p+x//lxt/tzx/x+z/z//x+/dx/zxxll//lx/txl/lxt/tzx/x//x+/pz/+z+x/z/l+/lYlz//////VYWWWWWeY",
  "dWmXWWmYWYfmYeWWmYaWWmWWmWXWaegWuYWWaaammWWWmYWYWmWeXWYWXWWWmWXWaegWiXWWYYWoWWmYWYWmWe",
  "WwcuXeZgWXWemeXWXWeWoiXaWWmaeWeYaWaXYWYWWaXWuaWYaammWWmaWeamWmaeWeYaWaWWaXWiYWXYXaWYWm",
  "XWmzmYWWWWWW0XWWWWWWWWWWWWWmWWWWWWWWWWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWXWYW005B267839ABCDE"]
@[expose] def ext_full_probe_m6 : List (SigEntry × Nat) :=
  [(("full_probe_dticks_m6_hdr", [i64, .bool], [i64]), 16),
   (("m6_hdr_init", [i64], []), 0),
   (("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 656),
   (("full_congruence_dense", [i64, i64], [i64]), 720),
   (("full_dense_bin_roundtrip_fid", [i64], []), 208),
   (("full_rebuild_watches_nosort_fid", [i64], [i64]), 592),
   (("full_substitute", [i64], [i64]), 656),
   (("full_backbone_m6", [i64, i64], [i64]), 656),
   (("full_vivify_m6_hdr", [i64], [i64]), 976),
   (("full_sweep_dense_m6", [i64, i64, i64], [i64]), 688),
   (("full_transitive_m6", [i64, i64], [i64]), 656),
   (("full_has_factor_cands_fid", [i64], [.bool]), 0),
   (("full_factor", [i64, i64], [i64]), 688),
   (("full_update_classify_fid", [i64], []), 0),
   (("f64u_nlogpown", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("full_scale_delta_m5", [i64, i64], [i64]), 16)]

@[expose] def hints : List armIsa.Hints := [hint_full_probe_dticks_m6_hdr, hint_full_probe_m6]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0),
   (("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 656),
   (("full_congruence_dense", [i64, i64], [i64]), 720),
   (("full_dense_bin_roundtrip_fid", [i64], []), 208),
   (("full_rebuild_watches_nosort_fid", [i64], [i64]), 592),
   (("full_substitute", [i64], [i64]), 656),
   (("full_backbone_m6", [i64, i64], [i64]), 656),
   (("full_vivify_m6_hdr", [i64], [i64]), 976),
   (("full_sweep_dense_m6", [i64, i64, i64], [i64]), 688),
   (("full_transitive_m6", [i64, i64], [i64]), 656),
   (("full_has_factor_cands_fid", [i64], [.bool]), 0),
   (("full_factor", [i64, i64], [i64]), 688),
   (("full_update_classify_fid", [i64], []), 0),
   (("f64u_nlogpown", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("full_scale_delta_m5", [i64, i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe
