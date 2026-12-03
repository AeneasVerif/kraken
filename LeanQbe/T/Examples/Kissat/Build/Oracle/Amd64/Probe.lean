module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rsi, Reg64.rbx, Reg64.rbp, Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r12,
  Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.gpr Reg64.rdi), (.gpr Reg64.r15), (.gpr Reg64.r8), (.flag CondCode.c),
  (.gpr Reg64.rbp), (.gpr Reg64.r13), (.flag CondCode.z), (.gpr Reg64.r14), (.gpr Reg64.rsi),
  (.gpr Reg64.r9), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.slot 2 .w64), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 3 .w64)]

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

@[expose] def hint_kissat_probe_delta_ticks : x64Isa.Hints := _decH #[
  "84011120302010401200110010114501000262300022000Xe60G080eW00z//F00010"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : x64Isa.Hints := _decH #[
  "e9762201020201014201024167106005020118200100012019102A1B010801011410010110010802011B19",
  "104910301B1910301B19103B100100012019102A1C0D1B010102080002020410010110010802011B191049",
  "10301B1910301B1910301B1910270105050421020408120402020004301910300A0A10080D2B19102E0700",
  "0B0F0820020460050201081B0F081910401100013019203F1B0A0801012420110130110802012B08201B19",
  "203920492050010D01010D0D1B1920401100013019203A2C1D0103031B0101010800020204201101301108",
  "02012B08201B192039204920501B1920310205050422030408230403030004401920401F0F1001020D0D0D",
  "2B19102539292920XK00110010034GB65H03000164GB6JIVJ5HQK1F6010074GB65HX5FQKJIVJ197010084G",
  "X67B6JIVJ5HX5FQK2218020284GB65HX5FXL9QKJIVJ08000084GB6VJJI5HX5FXL9QK08000084GB65HX5FXL",
  "9QKJIVJ08000684GB65HX5FXL9QKJIVJ08000084GB65HX5FXL9QKJIVJ08000284GB65HX5FXL9QKJIVJ0800",
  "0184GB65HX5FXL9QKJIVJ08000484GB65HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000484GB65HX5",
  "FXL9QKJIVJ08000084GB6JIVJ5HX5FXL9QK08000084GB65HX5FXL9QKJIVJ08000684GB65HX5FXL9QKJIVJ0",
  "8000084GB65HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000184GB65HX5FXL9QKJIVJ08000484GB65",
  "HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000394GB65HX5FXL9JIQK",
  "VJcF71190100A4GB6cF7cI55HX5FXL9QKJIVJ212A020384G5HX5FXL9B6JIVJQK08000684GB65HX5FXL9JIV",
  "JQK08000194GB65HX5FXL9JIVJQKdEA09000384GB65HJIVJQKX5FXL91280100A4G5HX5FXL9dT7dSEB6JIVJ",
  "QK212A020844GB65H691F4010044GB6695H04000044GB65H6904000664GB65H69fFFfIA06000064GB65H69",
  "fFFfIA06000264GB65H69fFFfIA06000164GB65H69fFFfIA0600085h7F4GB65H6905000344GB65H691F401",
  "0054GB6h7F695H0500005h7F4GB65H6905000674GB65H69h7FiGCiOJ07000074GB65H69h7FiGCiOJ070003",
  "74GB65H69h7FiGCiOJ07000174GB65H69h7FiGCiOJ07000844GB65H6904000454GB65H69kS1125010064GB",
  "65HkS1kV5692236020944GB65H6904000154GB65H69m0F05000324GB60200070432102002034I2314B4304",
  "335iJ2243f32304722608XC51Y851aR51ZK54YP51Z751bK51ZC54XYjXXWafeWWYecepeiWWYWWWoawWcYawY",
  "awafqWiWeaZaecWWWXgoawZWXWvYjWWZafqYawafqWiWaYXoaZZWWoawZWXWvYgWWWlWiWWafeWWeXafeeWWWW",
  "WWnbWYeomXafeWoaqafeWWXWWmWWWenbXWWXWnbWYeomXafeafeWWWmWemWYaqaWWaadmpzy+XnE0XWfaWfWWW",
  "WWemmWWWWWWWWWWWWWWWWWWWWWWWWWeWeYWWWaWeWWWWWWWWWWWWWWWWWWWWWWWWeWeYWWWYWmWWWeWWWWWWWW",
  "WWWWWWXaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWWmWWWWWWWW00m",
  "WWWWYWmWaWeWaWmWoWameWXWaeWXWWXWWYWemqWWaWWeefXWWWXWaWaXWWmYWaWYWWXWWYWemqWWYWWaaXaWXW",
  "aWaXWWmXaeWYWaqWYWmWmYWYWmXaWoXWWeYaWaXYWYWnWXWWYWmWYWXYYeeWWeYWaYeWeYaWaXYWYWWYWmWXWW",
  "nWoWXWeWmeeWXWWWWWW00mWWWWWWWWWWWWWWWWWWWWXWWWWWYWWWWWWWWWWWWWWWgWWWWWWWWWWWWWWmWWWWWe",
  "WWWWWWWWWWWWWXXWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWWWWWeWWWWmWWWWWWWWWWWWWWWWWWWWWWWWW",
  "aWWWWaWWWWWWWWWmmWWWWqW00l+/////x+//t/l/t+/+wls/l/z/tl/z//z//x/k+ty/t//lljz///z/t/tz/+",
  "/x/t/x//z//x/k+t+lx//ttzt/z/t/tz/+/yta/w/ot/x+z+/x/x+/zq+xz//lxt/tzx/x+z/z//x+/dx/zxxl",
  "l//lx/txl/lxt/tzx/x//x+/pz/+z+x/z/l+/lclz//////V0004623789A"]
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1096),
   (("kissat_congruence", [i64, i64], [i64]), 1048),
   (("kissat_forward_dense_roundtrip", [i64], []), 392),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1032),
   (("kissat_substitute", [i64], [i64]), 1128),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1096),
   (("kissat_vivify", [i64], [i64]), 1176),
   (("kissat_sweep", [i64, i64, i64], [i64]), 920),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1096),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 904),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1096),
   (("kissat_congruence", [i64, i64], [i64]), 1048),
   (("kissat_forward_dense_roundtrip", [i64], []), 392),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1032),
   (("kissat_substitute", [i64], [i64]), 1128),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1096),
   (("kissat_vivify", [i64], [i64]), 1176),
   (("kissat_sweep", [i64, i64, i64], [i64]), 920),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1096),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 904),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
