module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rdx), (Reg64.rax), (Reg64.rdi), (Reg64.r13), (Reg64.rsi), (Reg64.rbp), (Reg64.rbx),
  (Reg64.r12), (Reg64.r14), (Reg64.r8), (Reg64.r9), (Reg64.r15), (Reg64.rcx), (Reg64.r10)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rsi)),
  (.flag (CondCode.c)), (.gpr (Reg64.r14)), (.gpr (Reg64.rbx)), (.flag (CondCode.nz)),
  (.flag (CondCode.nc)), (.gpr (Reg64.r13)), (.gpr (Reg64.rbp)), (.gpr (Reg64.r12)),
  (.flag (CondCode.z)), (.gpr (Reg64.r9)), (.gpr (Reg64.r8)), (.gpr (Reg64.rdi)),
  (.gpr (Reg64.r15)), (.slot 0 .w64), (.slot 1 .w64), (.slot 3 .w64), (.slot 4 .w64),
  (.slot 2 .w64), (.slot 5 .w64), (.slot 6 .w64)]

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

@[expose] def hint_cec_rd32 : x64Isa.Hints := _decH #[
  "E1000110112021303010002000300000f400000XgW00d//V00000"]
@[expose] def ext_cec_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_cec_rd32_at : x64Isa.Hints := _decH #[
  "32403041002020020162001000009040/500000"]
@[expose] def ext_cec_rd32_at : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_next_u32 : x64Isa.Hints := _decH #[
  "220131002020020242302422200i50X000000Z/V00010"]
@[expose] def ext_cec_next_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_hint_u32 : x64Isa.Hints := _decH #[
  "220131002020020242302422200i50X000000Z/V00010"]
@[expose] def ext_cec_hint_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_subst_lit : x64Isa.Hints := _decH #["3214303000U0000060dV00000"]
@[expose] def ext_cec_subst_lit : List (SigEntry × Nat) := []

@[expose] def hint_cec_read_cone : x64Isa.Hints := _decH #[
  "C4415160728180848180026042001000105359A54A2B631221040340520umWYWYJ0eWXWWam00aXaXame40i",
  "WWWWW00Z/pytzo/YN0000565738"]
@[expose] def ext_cec_read_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_mk_and : x64Isa.Hints := _decH #[
  "X7302800080C0C0C0C0C000C04000200020D0D1E13160A101721200C14144C000101020400283200300100",
  "01186SE4FQDU3X06X1A2126XG2328SE4FQDU3X06X72X1AX6108dG002X3831930232A334582912202A22430",
  "yuWW+aeuabeWWWW60mWWnWWWWWWWWW00XWeXWeoWeWWWorg80iWXWcWWiWWZWWWW00X///z/dz/cx/l//mWrhF",
  "0004265"]
@[expose] def ext_cec_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_cec_aig_xor : x64Isa.Hints := _decH #[
  "64C03021C0002100100010606062320314222410220202301020011221000000Y2000/xR000316"]
@[expose] def ext_cec_aig_xor : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_aig_or : x64Isa.Hints := _decH #["5330211000000000000000ZV00000"]
@[expose] def ext_cec_aig_or : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_strash_step : x64Isa.Hints := _decH #[
  "F360424101A041623000003093C2004200100010255G4BFAD0DH1651113040B4072E2301920810XmWiXfH0",
  "XWWWWWW00maWWaY40mWaWW00Z+dt//tvN0001665738B"]
@[expose] def ext_cec_strash_step : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_map_local : x64Isa.Hints := _decH #[
  "932113E0C11312003001015321011231020100XwXQ0e00a00uWO0d//tV00000"]
@[expose] def ext_cec_map_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_clear_local : x64Isa.Hints := _decH #[
  "N311207003800081F2F3F3F3F3F3F3F300F08141F2F3004400000001353719210311103537192103111035",
  "3719210311100ZsWWkyzvxpsWXu50XWWaeWWWWWWWWeX00mWYaWWWWWWWYaWG0XpWYckiyvvpXWu00kl/xp///",
  "////vt+V00000"]
@[expose] def ext_cec_clear_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_assign_cone_vars : x64Isa.Hints := _decH #[
  "U5B19072023300F0F000004040F080008032A0417202033000003054A0438500202002006466H5I7GB99B1",
  "26E1006467GB99B6H5I22A6XI2263466H5I12361006466H5I7GB99B22A6E222040BC062443003140XxWWWW",
  "WWWzm50XXWWWWWWmWWWWW00mmWWXWWefbWWWG0vmWWWWWWiu00++l//z//djr//+V0002665738B"]
@[expose] def ext_cec_assign_cone_vars : List (SigEntry × Nat) :=
  [(("cec_map_local", [i64, i32, i32], [i32, i32]), 0),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_init_kitten : x64Isa.Hints := _decH #[
  "B212104109003021C111C111001000106V230242311020C12421122072220422201X96qqqqmmYrgraD0eWW",
  "WWY00aaWWWWX0000d////tt////yV00020"]
@[expose] def ext_cec_init_kitten : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kitten_max_vars", [i64], [i64]), 0)]

@[expose] def hint_cec_fill_gate_lits : x64Isa.Hints := _decH #[
  "I700F0F000022020E3E0E0F0E0F3303000302000bWkXuu700000cWue20//////V00000"]
@[expose] def ext_cec_fill_gate_lits : List (SigEntry × Nat) := []

@[expose] def hint_cec_cone_refute_kitten : x64Isa.Hints := _decH #[
  "X37C0C24081A1026101F1G271022050B450B1904003B0B000B0400390900091B092C0B2C30010001045IAN",
  "66JTG5K05K000AIAN66JTG5K7LRFRIP0PH19AXK11602072H632C330344D4312301322C0P2244722030XuXu",
  "WWiWXmjgoqc30eXWeWWWWnWXYWWWWWWW00XWWeWWWWWmWWXeK0uWuWWWWWuWWWWW00dx/l///z//d////+///y",
  "cN0005665738B"]
@[expose] def ext_cec_cone_refute_kitten : List (SigEntry × Nat) :=
  [(("kitten_init", [i64, i32], []), 88),
   (("cec_fill_gate_lits", [i64, i64, i32, i64], []), 0),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 56),
   (("kitten_solve", [i64, i64], [i64]), 392)]

@[expose] def hint_cec_cone_dimacs_bytes : x64Isa.Hints := _decH #[
  "Y25F000D0F0A1B1B1011160720203E0F0F0E0E2B0B0039090F090035050E050G1D10001G1G0G1G091G051G",
  "0D0A04103B0B000B00360600061A1A0A0B1A0610000B1000300100010046MN6BK5N1A4910096MN6BK5N7IL",
  "1LJJ0JL2DA9P22A020624834A31C350364A433C32152202T230A022A00230A22301I2246822050kWyWWWWW",
  "ZmkcXxWgm00eWWWWWWWWWWWWW00aWWWWWWWWWWXWW00eeYWcWiWmXXWXmcYWnmWW80Z///////p//////////z",
  "//V0007665738B"]
@[expose] def ext_cec_cone_dimacs_bytes : List (SigEntry × Nat) :=
  [(("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16)]

@[expose] def hint_cec_write_cone_dimacs : x64Isa.Hints := _decH #[
  "XH52000F02021F20111607202E3D03030D0D2B0B00390903090035050D050G79152A04103B0B000B003606",
  "00063B16300B30300100010054A6MM6BK5N1F5I100A4J6MM6BK5N7HK1KLI0II2FAAXI22B04350052523420",
  "430C364020216432C3111233532201X920212225312246822050meWXuZmWWWXudZWzmbf00XWWWWWWWWWWWW",
  "00mWWWWWWWWWmW00uXmWWWWuZXWeuWW80d//////+l////////+//V0007665738B"]
@[expose] def ext_cec_write_cone_dimacs : List (SigEntry × Nat) :=
  [(("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_cec_cone_refute_kissat : x64Isa.Hints := _decH #[
  "A7F0F04173F1211011E2C10010001040A06231432033C3495230104041210F23010Xbgm2000aG080k///sV",
  "000516"]
@[expose] def ext_cec_cone_refute_kissat : List (SigEntry × Nat) :=
  [(("cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64]), 128),
   (("cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64]), 160),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768),
   (("cec_init_kitten", [i64], [.bool]), 232)]

@[expose] def hint_cec_cone_refute : x64Isa.Hints := _decH #[
  "C4C000C04060A040028080008200100010454BC6DA717I05U0030631C054072N4300090420610cW00mYWW0",
  "0nee9000d//+zle100023657"]
@[expose] def ext_cec_cone_refute : List (SigEntry × Nat) :=
  [(("cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32]), 80),
   (("cec_cone_refute_kitten", [i64, i32, i32, i32, i32], [.bool]), 488),
   (("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]), 1832),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_check_equiv_sat : x64Isa.Hints := _decH #[
  "A78281A0C0C000810285320010001024GA564F8E1B4A10402064H430231906071220291843023190kWiWWf",
  "J0YWmWWgW00mYbY40cWWWWW00d//+/xnvN00023657"]
@[expose] def ext_cec_check_equiv_sat : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32], [.bool]), 1880)]

@[expose] def hint_cec_fold_miter_xor : x64Isa.Hints := _decH #[
  "D201B272123010103093C1C0A1420010001004468B606H2GA402240206262301B2081020010aWWcXL0mWWW",
  "W00eoWWY00ZW00/cx//xV0001665738B"]
@[expose] def ext_cec_fold_miter_xor : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_aig_xor", [i64, i32, i32], [i32]), 112),
   (("cec_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_cec_check_output_sat : x64Isa.Hints := _decH #[
  "5500727271C100100010402062D231422301020010Zc70YeWW00XaeG000//ztkV000216"]
@[expose] def ext_cec_check_output_sat : List (SigEntry × Nat) :=
  [(("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32], [.bool]), 1880)]

@[expose] def hint_cec_compute_layout : x64Isa.Hints := _decH #[
  "XT2301081800042202010E1303060D03030A0000000B19091D0D0D0D000D1304000D04121D1A1B10121E02",
  "1E0212000101080103080E0304010104081112300100010024F63102211034F637110361102YN5l///////",
  "/mWW0A6aoWWWaeofaoWeYeWYXWW10YW00qWWWWWWWWnWWWWWWXa80aYXWWWWWeWzZsWWWW00//+Ypd/////+b/",
  "/////ztF000046573"]
@[expose] def ext_cec_compute_layout : List (SigEntry × Nat) := []

@[expose] def hint_cec_init_tables : x64Isa.Hints := _decH #[
  "P2127122300183412201412271120141227000058112014000090000000024F61102011024F61102011214",
  "F01000024F61102011214F01000024FU2102011214F01000024FXA210201100XgmauagqcmpWwYiZXZWP0mW",
  "WWWWYWWWeWWaWW00eWeWWeXWXWaWaYWX00iWWWWWXmWWcWWXm00l//d/l//ly/z/p/tv/zV00000"]
@[expose] def ext_cec_init_tables : List (SigEntry × Nat) := []

@[expose] def hint_cec_parse_gates : x64Isa.Hints := _decH #[
  "F2916062450080008062B02020B0614200100010024A69162011202052B20700aXmWWZ50mWWXaW00eWYeWa",
  "00iuWWW00/d/xl/tV000046573"]
@[expose] def ext_cec_parse_gates : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_outs : x64Isa.Hints := _decH #[
  "F293750180008002A02020A0B14300C3001000100146010000246691B2011202062920500XuYWuYWWT0eWW",
  "WfW00aWXaWX00ciWWW00t/p/zt/zV000046573"]
@[expose] def ext_cec_parse_outs : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_problem : x64Isa.Hints := _decH #[
  "D37272820082C08220321030303100100010802062A2300420401220022314020C062200122410aYneWWWW",
  "00nWWWWaYYY20Ymmee80XuaWWeWW00//////u+lllF000216"]
@[expose] def ext_cec_parse_problem : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32),
   (("cec_compute_layout", [i64], [.bool]), 40),
   (("cec_init_tables", [i64], []), 0),
   (("cec_parse_gates", [i64], [.bool]), 80),
   (("cec_parse_outs", [i64], [.bool]), 80)]

@[expose] def hint_cec_eval_orig_cex : x64Isa.Hints := _decH #[
  "XG4116271D000400101D00001D2E183412230E0E03032D4E0E0D43030E00141E1D071222030302020F4303",
  "0F4202070004700100010034F81A61E3011056M534F81A61E5211166M534F81A6EE106X21122814F020000",
  "34F81A610301123Y4D81Y2E103111582350922050A34432230C31933A022A3282442222C02910+dmcWqaZu",
  "+ucXmpWaWZ50YWWWWWWWmWWWWWWYWWWWW00XaWWWWYWeWWWWWYXWWWea00cXmZWWWWuceYWWXmcWW00Xyp////",
  "x/d/////xy///ltV000616"]
@[expose] def ext_cec_eval_orig_cex : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_check_cex_pi : x64Isa.Hints := _decH #[
  "D240117210703011210040004011001000104040C40625230C02040122C00eWYmW80YWWWa00YeXWH0XWaW0",
  "0Z//vlz+T000116"]
@[expose] def ext_cec_check_cex_pi : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_eval_orig_cex", [i64, i32, i64], [.bool]), 64)]

@[expose] def hint_cec_exec_hint_op : x64Isa.Hints := _decH #[
  "H37274C0C0C0C1403172307140317800717200100010K0100010C02062A23000204012200G230422240D23",
  "0402310223202233022090122400XWWWeWWWXJ0YWWWWWWWWWWWam00eYWWYaXWnXgmY4000Z//lx//xtz+zyW",
  "/xN000416"]
@[expose] def ext_cec_exec_hint_op : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_check_cex_pi", [i64, i32], [.bool]), 96),
   (("cec_check_output_sat", [i64, i32], [.bool]), 1912),
   (("cec_check_equiv_sat", [i64, i32, i32, i32, i32], [.bool]), 1928),
   (("cec_strash_step", [i64, i32], [.bool]), 128)]

@[expose] def hint_cec_check_empty_hints : x64Isa.Hints := _decH #[
  "X5232C1F11120201072802081E2D0D0D0E3D0D0D0E3D0D0D0E3D0D0D020E08041E2D0D0D02044001000104",
  "34680H103400044680H1BF124411044680H1BF1244111020620eWXmWWyZmkXmWYWbe10YaWWmWWWWWWWYWqW",
  "W80YWWgWWWWWWWnWYWY00auXYifncaueWWWW00d/v//X//////+j/v/xV000016"]
@[expose] def ext_cec_check_empty_hints : List (SigEntry × Nat) :=
  [(("cec_strash_step", [i64, i32], [.bool]), 128),
   (("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_cone_refute", [i64, i32, i32, i32], [.bool]), 1880)]

@[expose] def hint_cec_init_ctx : x64Isa.Hints := _decH #[
  "D6C0C0417030104049C0C0D04572001000106146010001020620bgXWXgWbgrgWY00YWWWWWWXWWWWWW00XWW",
  "omWWWgaL000Z/////z/+Y////WsL000016"]
@[expose] def ext_cec_init_ctx : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_parse_problem", [i64], [.bool]), 112),
   (("cec_init_kitten", [i64], [.bool]), 232)]

@[expose] def hint_cec_run_ctx : x64Isa.Hints := _decH #[
  "B400C27201420072727001030010001011460100001461A10111020620ZccYWc70eeW00emaWeG000X/tk/p",
  "/kV0000265"]
@[expose] def ext_cec_run_ctx : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op", [i64], [.bool]), 1976),
   (("cec_check_empty_hints", [i64], [.bool]), 1896)]

@[expose] def hint_cec_check_bytes : x64Isa.Hints := _decH #[
  "17C10010001010G0D404A0AC0CD0D202909000D000002000ZR00000"]
@[expose] def ext_cec_check_bytes : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248),
   (("cec_run_ctx", [i64], [i64]), 2008)]

@[expose] def hints : List x64Isa.Hints := [hint_cec_rd32, hint_cec_rd32_at, hint_cec_next_u32,
    hint_cec_hint_u32, hint_cec_subst_lit, hint_cec_read_cone, hint_cec_mk_and,
    hint_cec_aig_xor, hint_cec_aig_or, hint_cec_strash_step, hint_cec_map_local,
    hint_cec_clear_local, hint_cec_assign_cone_vars, hint_cec_init_kitten,
    hint_cec_fill_gate_lits, hint_cec_cone_refute_kitten, hint_cec_cone_dimacs_bytes,
    hint_cec_write_cone_dimacs, hint_cec_cone_refute_kissat, hint_cec_cone_refute,
    hint_cec_check_equiv_sat, hint_cec_fold_miter_xor, hint_cec_check_output_sat,
    hint_cec_compute_layout, hint_cec_init_tables, hint_cec_parse_gates, hint_cec_parse_outs,
    hint_cec_parse_problem, hint_cec_eval_orig_cex, hint_cec_check_cex_pi,
    hint_cec_exec_hint_op, hint_cec_check_empty_hints, hint_cec_init_ctx, hint_cec_run_ctx,
    hint_cec_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kitten_max_vars", [i64], [i64]), 0),
   (("kitten_init", [i64, i32], []), 88),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 56),
   (("kitten_solve", [i64, i64], [i64]), 392),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1768)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core
