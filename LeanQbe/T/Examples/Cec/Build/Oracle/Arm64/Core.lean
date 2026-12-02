module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X2))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X16))), ((XRegOrSp.reg (XReg.X27))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X29))),
  ((XRegOrSp.reg (XReg.X4)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X9)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.gpr ((XRegOrSp.reg (XReg.X28)))), (.slot 2 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X11)))), (.slot 6 .w64)]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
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

@[expose] def hint_cec_rd32 : armIsa.Hints := _decH #[
  "E1000110112021303010002000303000f400000XgW00d//V00000"]
@[expose] def ext_cec_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_cec_rd32_at : armIsa.Hints := _decH #[
  "32400051002300020162001000009040/500000"]
@[expose] def ext_cec_rd32_at : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_next_u32 : armIsa.Hints := _decH #[
  "42110210110023000203423010202112210050X000000Z/V00010"]
@[expose] def ext_cec_next_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_hint_u32 : armIsa.Hints := _decH #[
  "42110210110023000203423010202112210050X000000Z/V00010"]
@[expose] def ext_cec_hint_u32 : List (SigEntry × Nat) :=
  [(("cec_rd32_at", [i64, i64], [.bool, i32]), 16)]

@[expose] def hint_cec_subst_lit : armIsa.Hints := _decH #["421330003000E0000070dV00000"]
@[expose] def ext_cec_subst_lit : List (SigEntry × Nat) := []

@[expose] def hint_cec_read_cone : armIsa.Hints := _decH #[
  "E3304161708290309094903093704200130010535AA64B2C73120204030041B20500yWWWWYH0eWXWWam00a",
  "XaXame40iWWWWW00Z/pydzm/YN0000564537"]
@[expose] def ext_cec_read_cone : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_mk_and : armIsa.Hints := _decH #[
  "XB3D13090D090E0E0E0E0E030E04030003000F0F1G1H1I0J1018530E0D040D053D0E030000010403110931",
  "0330013001086SG42QFUHX0IX1J2016XG2128SG42QFUHX0IX71X1JX6008cG00502081X2C31930834A35B32",
  "C33D040012D3122C2282912802A42B50yeWWkWWyabeWWWW20mWWnWWWWWWWWW00XWeXWeoWeWWWorg80iWXWc",
  "WWiWWZWWWX00X///z/dz/Yx/l//mWrhF00060"]
@[expose] def ext_cec_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_cec_aig_xor : armIsa.Hints := _decH #[
  "64E00011E0301100130010608311081332320222020222302301020211221000000Y2000/xR00040"]
@[expose] def ext_cec_aig_xor : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_aig_or : armIsa.Hints := _decH #["530011E030300000000000YF00000"]
@[expose] def ext_cec_aig_or : List (SigEntry × Nat) :=
  [(("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_strash_step : armIsa.Hints := _decH #[
  "F370513041K1B04400303000A3E2704200130010245L4CFBDK1741112040E0051O20710XmWkXeH0XWWWWWW",
  "00maWWaY40maaWW00Z+dt//tuN0000764537EF"]
@[expose] def ext_cec_strash_step : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_cec_map_local : armIsa.Hints := _decH #[
  "9321D3G0E10302103031015320111231060G101000G0XwXQ0e00a00uWO0d//tV00000"]
@[expose] def ext_cec_map_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_clear_local : armIsa.Hints := _decH #[
  "L311208033903094D3D3D3D3D3D3D330D09144D33044000000013507192133110035071921331100350719",
  "213311000ZtWWkyzvxptWXu50XWWaeWWWWWWWWeX00mWYaWWWWWWWYaWG0XpWYckiyvvpXWu00kl/xp///////",
  "vt+V00000"]
@[expose] def ext_cec_clear_local : List (SigEntry × Nat) := []

@[expose] def hint_cec_assign_cone_vars : armIsa.Hints := _decH #[
  "S5C1A0850330D0D030305050D0M030M002B04185330030300064B0439500230002006476N5O7LBA9C116E1",
  "006477LBA9C6N5O21B6XI2063476N5O11361006476N5O7LBA9C21B6E206040E806144302310Q2020T20200",
  "2020522200XxmWWWWWWzu50XXWWWWWWmWWWWW00mmWWXWWefbWWWG0mvmWWWameiu00++l//z//djr//+V0002",
  "664537E"]
@[expose] def ext_cec_assign_cone_vars : List (SigEntry × Nat) :=
  [(("cec_map_local", [i64, i32, i32], [i32, i32]), 0),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_init_kitten : armIsa.Hints := _decH #[
  "C22100205109D00011E111E111001300107V23010200132310020212420121072210422100qqqqmmYrgra5",
  "0eWWWWY00aaWWWWX0000d////tt////yV00020"]
@[expose] def ext_cec_init_kitten : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kitten_max_vars", [i64], [i64]), 0)]

@[expose] def hint_cec_fill_gate_lits : armIsa.Hints := _decH #[
  "I730D0D030321010G3G0G0D0G0D3000030001000bWkXuu700000dWyg20//////V00000"]
@[expose] def ext_cec_fill_gate_lits : List (SigEntry × Nat) := []

@[expose] def hint_cec_cone_refute_kitten : armIsa.Hints := _decH #[
  "X6630E0E1304091B13271K1P1L2841060C2D0D060C1A04033C0C030C05033A0A030A1C0A2E0C2E30013001",
  "045IBN76NTL5O05K0008IBN76NTL5O7QRPPK1A8XK104040H8051H4302310XB2201722200XuXuWWWWXujgoq",
  "Y10eXWeWWWWnWXYWWWWWWW00XWWeWWWWWmWWXeK0yWyWWWWWuWWWWW00dx/l///z//d////+///yYN00029645",
  "37EFIH"]
@[expose] def ext_cec_cone_refute_kitten : List (SigEntry × Nat) :=
  [(("kitten_init", [i64, i32], []), 16),
   (("cec_fill_gate_lits", [i64, i64, i32, i64], []), 0),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 0),
   (("kitten_solve", [i64, i64], [i64]), 240)]

@[expose] def hint_cec_cone_dimacs_bytes : armIsa.Hints := _decH #[
  "Y153020R030B1K1K1Q1S17085D3G03030G0G2C0C0D3A0A030A0D36060G060L1K1K0K1K1K0K1K0A1K061K0K",
  "0B04133B0B030B03370703071K1K0K0B1K0713030B1303300130010046NN7BR5O1K4910076NN7BR5O7PLSJ",
  "Q2KB7P205040I806144302310Y6220182220K22200kWyWWWWWZmkcXxmgm00eWWWWWWWWWWWWW00aWWWWWWWW",
  "WWXWW00eeYWdWkWmXXWXudYmnmWW80Z///////p//////////z//V0002B64537EFIHJK"]
@[expose] def ext_cec_cone_dimacs_bytes : List (SigEntry × Nat) :=
  [(("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16)]

@[expose] def hint_cec_write_cone_dimacs : armIsa.Hints := _decH #[
  "XI51030R0101132P1Q17085D3G00000G0G2C0C0D3A0A000A0D36060G060L7A162B04123B0B000B00370700",
  "073B1720030B2003300130010054S6NM7BR5O135I10084S6NM7BR5O7KKQIP23B8XI206063020F80J112280",
  "42310XS220182220I22200XuZmWWWXudZWzubf00XWWWWWWWWWWWW00mWWWWWWWWWmW00yXuWWWWyZneeuWW80",
  "d//////+l////////+//V0002B64537EFIHJK"]
@[expose] def ext_cec_write_cone_dimacs : List (SigEntry × Nat) :=
  [(("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_cec_cone_refute_kissat : armIsa.Hints := _decH #[
  "A7G0G0418331112021D2E10013001050A06131032233834L5230104001210F2301022100Xbgm2000aG080k",
  "///sV000516"]
@[expose] def ext_cec_cone_refute_kissat : List (SigEntry × Nat) :=
  [(("cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64]), 128),
   (("cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64]), 160),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1520),
   (("cec_init_kitten", [i64], [.bool]), 96)]

@[expose] def hint_cec_cone_refute : armIsa.Hints := _decH #[
  "D4E030E05070B05001309090009200130010454CC7DB727O05U00306318040051N2300420610YW00mYWW00",
  "nee90eWW00d//+zle100023645"]
@[expose] def ext_cec_cone_refute : List (SigEntry × Nat) :=
  [(("cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32]), 80),
   (("cec_cone_refute_kitten", [i64, i32, i32, i32, i32], [.bool]), 336),
   (("cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool]), 1584),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_check_equiv_sat : armIsa.Hints := _decH #[
  "D6G0M1G09100E0E0009121G095020013001024GO57438D1T4A10A02060E23102430133L080012102L33205",
  "2310023221430133L0209142211342222110kWaWWeH0YWmWWgW00mYbY40cWWXWW00d//+/xnuN000416"]
@[expose] def ext_cec_check_equiv_sat : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32], [.bool]), 1632)]

@[expose] def hint_cec_fold_miter_xor : armIsa.Hints := _decH #[
  "E2K1C1308500101000A3E1E0B000520013001003478C6K2LB3020302061I2071020210dWL0mWWWW00eoWWY",
  "00YZW00/Yx//xV0000764537EF"]
@[expose] def ext_cec_fold_miter_xor : List (SigEntry × Nat) :=
  [(("cec_subst_lit", [i64, i32], [i32]), 0),
   (("cec_aig_xor", [i64, i32, i32], [i32]), 112),
   (("cec_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_cec_check_output_sat : armIsa.Hints := _decH #[
  "8331108130813081E100130010402061D231022301020210XY50YeWW00XaeG000//ztkV000216"]
@[expose] def ext_cec_check_output_sat : List (SigEntry × Nat) :=
  [(("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_cone_refute", [i64, i32, i32, i32], [.bool]), 1632)]

@[expose] def hint_cec_compute_layout : armIsa.Hints := _decH #[
  "XU2D010919000421010D021G0G0I0J0G0G0F000000001H0H0H0G0G0G0G0U0U1G040V0U05111J1F101H1111",
  "0I1202120G0D0D090D01090001040101050M101230013001002436D10221003436D7110361001YN5l/////",
  "///mWW0aoWWWaeofaoWeWeWYXWW10YW00qWWWWWWWWnWWWWWWXa80aYXWWWWWeWzZsWWWW00//+Ypd/////+b/",
  "/////ztF00000"]
@[expose] def ext_cec_compute_layout : List (SigEntry × Nat) := []

@[expose] def hint_cec_init_tables : armIsa.Hints := _decH #[
  "U2110084200020M22054002051210084001051210080000400940010500009000000002436110201002436",
  "11020102143010000243611020102143010000243U21020102143010000243XA210201000XgmWyWgqYmZmg",
  "WkXWZm90mWWWWWYWWWeWWaWW00eWeWWeXWXWaWaYWX00iWWWWWXmWWcWWXm00l//Z/l//lylz/n/tu/zV00000"]
@[expose] def ext_cec_init_tables : List (SigEntry × Nat) := []

@[expose] def hint_cec_parse_gates : armIsa.Hints := _decH #[
  "G2A17071305530M030M3C00000C070305200130010024B6A172011202041B20500XuWWX50mWWXaW00eWYeW",
  "a00ivaWW00/Z/xl/tV000046453"]
@[expose] def ext_cec_parse_gates : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_outs : armIsa.Hints := _decH #[
  "I2A230851030901093B00000B0C030513100E30013001001470100002476A1C2010202061920400XeWWyWW",
  "WD0eWWWfW00aWXaWX00cimWW00t/n/zt/zV000046453"]
@[expose] def ext_cec_parse_outs : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_parse_problem : armIsa.Hints := _decH #[
  "D38282923092E09200221020202100130010802061A23004208012200223180202062200122810aYneWWWW",
  "00nWWWWaYYY20Ymmee80XuaWWeWW00//////u+lllF000216"]
@[expose] def ext_cec_parse_problem : List (SigEntry × Nat) :=
  [(("cec_next_u32", [i64], [.bool, i32]), 32),
   (("cec_compute_layout", [i64], [.bool]), 0),
   (("cec_init_tables", [i64], []), 0),
   (("cec_parse_gates", [i64], [.bool]), 80),
   (("cec_parse_outs", [i64], [.bool]), 80)]

@[expose] def hint_cec_eval_orig_cex : armIsa.Hints := _decH #[
  "XM421J1D081G0I040I0I0I1G0I0G4D0G0M2005410D0D01012G3G0D0G0D3D010D0G0001051G1I0840010100",
  "000D3D010D01310001080305700130010034382AJ1D3010056X0504382AJ1D5210166X0504382AJED1G621",
  "022824302000034382AJ10301023Y4I82Y2G133110582362922260C35032130834D31L339040C12932A205",
  "2122802D42L10kZmdWqWXukudWmZmWWX50YWWWWWWWmWWWWWWYWWWWW00XaWWWWYWeWWWWWYXWWWea00dXwZWW",
  "WWydgYWWXocWW00Xyp////x/Z/////xyl//ltV00070"]
@[expose] def ext_cec_eval_orig_cex : List (SigEntry × Nat) := [(("cec_rd32", [i64], [i32]), 0)]

@[expose] def hint_cec_check_cex_pi : armIsa.Hints := _decH #[
  "D2501182108000211130403040210013001030402006152302222200eWYmW80YWWWa00YeXWH0XWam00Z//v",
  "lz+T000116"]
@[expose] def ext_cec_check_cex_pi : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_eval_orig_cex", [i64, i32, i64], [.bool]), 64)]

@[expose] def hint_cec_exec_hint_op : armIsa.Hints := _decH #[
  "J230813084E0E0E0E1501182108150118830818200130010K0130010C02061A23000202012200G23022222",
  "0D2302023102232022330220L0122200XWWWeWWWWH0YWWWWWWWWWWWam00eYWWYaXWnXgmY40XWWWWWmWWWWW",
  "00Z//lx//xtz+zyW/xN000416"]
@[expose] def ext_cec_exec_hint_op : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_check_cex_pi", [i64, i32], [.bool]), 96),
   (("cec_check_output_sat", [i64, i32], [.bool]), 1664),
   (("cec_check_equiv_sat", [i64, i32, i32, i32, i32], [.bool]), 1680),
   (("cec_strash_step", [i64, i32], [.bool]), 128)]

@[expose] def hint_cec_check_empty_hints : armIsa.Hints := _decH #[
  "X4202E1D1210000208290009094G0G0G0G3I0I0I0G3I0I0I0G3I0I0I010G09044G0G0G0104400130010434",
  "783H203400044783H2BD114410044783H2BD1144101020610YWWkWWdWyZmkWWYWbe10nWWaWWWWWWWWYWqWW",
  "80mWYmWWWWWWYnWYWY00XcWepYifncWeWWWW00X/+l/ul//////uj/v/xV000016"]
@[expose] def ext_cec_check_empty_hints : List (SigEntry × Nat) :=
  [(("cec_strash_step", [i64, i32], [.bool]), 128),
   (("cec_fold_miter_xor", [i64], [i32]), 176),
   (("cec_cone_refute", [i64, i32, i32, i32], [.bool]), 1632)]

@[expose] def hint_cec_init_ctx : armIsa.Hints := _decH #[
  "D6E0E0518000204049E0E0G04582001700106147010001020610bgXWXgWbgrgWY00YWWWWWWXWWWWWW00XWW",
  "omWWWgaL000Z/////z/+Y////WsL000016"]
@[expose] def ext_cec_init_ctx : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_parse_problem", [i64], [.bool]), 112),
   (("cec_init_kitten", [i64], [.bool]), 96)]

@[expose] def hint_cec_run_ctx : armIsa.Hints := _decH #[
  "H23100E130820030513000813081308031330013001011470100001471B10101020610XYYWWY50eeW00ema",
  "WeG000X/tk/n/kV0000264"]
@[expose] def ext_cec_run_ctx : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op", [i64], [.bool]), 1728),
   (("cec_check_empty_hints", [i64], [.bool]), 1648)]

@[expose] def hint_cec_check_bytes : armIsa.Hints := _decH #["17E1001300100000002000ZR00000"]
@[expose] def ext_cec_check_bytes : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 128),
   (("cec_run_ctx", [i64], [i64]), 1760)]

@[expose] def hints : List armIsa.Hints := [hint_cec_rd32, hint_cec_rd32_at, hint_cec_next_u32,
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
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kitten_max_vars", [i64], [i64]), 0),
   (("kitten_init", [i64, i32], []), 16),
   (("kitten_add_clause", [i64, i64, i32], [.bool]), 0),
   (("kitten_solve", [i64, i64], [i64]), 240),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1520)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Core
