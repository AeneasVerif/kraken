module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rsi, Reg64.rbx, Reg64.r12, Reg64.rax, Reg64.rcx, Reg64.rbp, Reg64.r13,
  Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.gpr Reg64.rdi), (.gpr Reg64.r15), (.gpr Reg64.r14), (.gpr Reg64.r8),
  (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.r13), (.flag CondCode.z), (.gpr Reg64.rsi),
  (.gpr Reg64.r9), (.gpr Reg64.rbx), (.slot 0 .w64), (.slot 3 .w64), (.slot 2 .w64),
  (.gpr Reg64.r12)]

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

@[expose] def hint_full_probe_dticks_m6_hdr : x64Isa.Hints := _decH #[
  "84011120302020401200110010114501000262300022000Xe60G080eW00z//FYWWG0010"]
@[expose] def ext_full_probe_dticks_m6_hdr : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0)]

@[expose] def hint_full_probe_m6 : x64Isa.Hints := _decH #[
  "e771210601010606420107416810600501021920010001201A102B1C010901011410010110010902011C1A",
  "104A10301C1A10301C1A103C10010001201A102B120D1C010105090005050410010110010902011C1A104A",
  "10301C1A10301C1A10301C1A102101050524090102020402021004301A10300B0B10090D2C1A102E05000C",
  "0A0920020460080201091C0A091A1040110001301A203A1C0B0901012420110130110902012C09201C1A20",
  "3A204A2050010D01010D0D1C1A2040110001301A203B271D0103031C060101090002020420110130110902",
  "012C09201C1A203A204A20501C1A203101050524090203130403031004401A20401A0A1001020D0D0D2C1A",
  "10253A2A2A20XK00110010034FBG5H03000164FBGJ6VI5HQ71A6010074FBG5HX5AQ7J6VI1J7010084FX68B",
  "GJ6VI5HX5AQ72128020284FBG5HX5AXLJQ7J6VI08000084FBGVIJ65HX5AXLJQ708000084FBG5HX5AXLJQ7J",
  "6VI08000684FBG5HX5AXLJQ7J6VI08000084FBG5HX5AXLJQ7J6VI08000284FBG5HX5AXLJQ7J6VI08000184",
  "FBG5HX5AXLJQ7J6VI08000484FBG5HX5AXLJQ7J6VI08000384FBG5HX5AXLJQ7J6VI08000484FBG5HX5AXLJ",
  "Q7J6VI08000084FBGJ6VI5HX5AXLJQ708000084FBG5HX5AXLJQ7J6VI08000684FBG5HX5AXLJQ7J6VI08000",
  "084FBG5HX5AXLJQ7J6VI08000384FBG5HX5AXLJQ7J6VI08000184FBG5HX5AXLJQ7J6VI08000484FBG5HX5A",
  "XLJQ7J6VI08000384FBG5HX5AXLJQ7J6VI08000384FBG5HX5AXLJQ7J6VI0800039cI54FBG5HX5AXLJQ7J6V",
  "I2129020094FBG5HX5AXLJJ6Q7VIcJ109000284F5HX5AXLJBGJ6VIQ708000684FBG5HX5AXLJJ6VIQ708000",
  "194FBG5HX5AXLJJ6VIQ7dDB09000384FBG5HJ6VIQ7X5AXLJ1280100A4F5HX5AXLJdS5dREBGJ6VIQ7212A02",
  "0844FBG5H6J1A4010044FBG6J5H04000044FBG5H6J04000664FBG5H6JfEAfHB06000064FBG5H6JfEAfHB06",
  "000264FBG5H6JfEAfHB06000164FBG5H6JfEAfHB0600085h6A4FBG5H6J05000344FBG5H6J1A4010054FBGh",
  "6A6J5H0500005h6A4FBG5H6J05000674FBG5H6Jh6AiF7iN607000074FBG5H6Jh6AiF7iN607000374FBG5H6",
  "Jh6AiF7iN607000174FBG5H6Jh6AiF7iN607000844FBG5H6J0400045kU54FBG5H6J2235020054FBG5H6JkV",
  "205000844FBG5H6J04000154FBG5H6JlUA05000324FBG02000X1043310200203462304N2324X62240XN224",
  "0E2240K2240K2240X22240H231552251X62240D2240K2240K2240K2240XD2240X22240XK2240X22240YB22",
  "40D2240F2240R2240X32240YL2240D2240E2240O2240XH2240X72240Q22408XC51Y851aR51ZH54YQ51Z751",
  "bK51Z954YawYYWeomWWamincmuWYYWWancmXmncmncnYjWZWYXWvYXmWWWgqncmuWecepeWWvYjWncnYjWZWXW",
  "minWuuWancmuWeceomWWZuZWWXYgWWYWfYgYWWmWWWnbWYeomXafeWoaqafeWWXWWmWWWenbXWWXWnbWYeomXa",
  "feafeWWWmWemWYaqaWWaadmpzy+XnE0YWWmXWWWYWoeWYeWWWYaaWWWWWWWWWWWWWWWWWWWWWWWWWYWYWmWWXW",
  "YWWWWWWWWWWWWWWWWWWWWWWWWYWYWmWWWmaWWWYWWWWWWeXWWWWaoWXaWWWWeWWWaWWWYWWWWWWWWaWYaamWWW",
  "WWWeaWWWWeWWWaWWWWWWWWYWXYXWWWWWXWmmWWWWWWWW00XWWWWWaXWWeWmWeXWXaWXaWWeXYWWeWWeWWmYabW",
  "WXWWYYYeeWWWeXWXWeWaWmXWWmWWeWWmYabWWWmWXXWfWWeXWXWeWaWfYWWmXbWWmaWaWmWmaWfWWoWWeYaWaX",
  "YWYWnWXWWYWmWYWXYYeeWWeYWaYeWeYaWaXYWYWWYWmWXWWnWoWXWeWmeeWXWWWWWW00mWWWWWWWWWWWWWWWWW",
  "WWWeWWWWWmWWWWWWWWWWWWWWYmWWWWWWWWWWWWWaWWWWWYWWWWWWWWWWWWWWeeWWWWWWWWWWWWWWWWaWWWWWWW",
  "WWWWWWWWWWWWWWWeWWWWmWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWaWWWWWWWWWmmWWWWqW00/z/////tz//l+//",
  "lz/zslzt//lzx//l//l/+/xtr/dz//xxxll///lz/z/l/t+/z/+///l/+/xtr/p+//zz/j//lz/z/l/t/bvd+t",
  "yr/+/tlt+/+/t/jp+x//lxt/tzx/x+z/z//x+/dx/zxxll//lx/txl/lxt/tzx/x//x+/pz/+z+x/z/l+/lclz",
  "//////VYWWWWWeYWWmXWWmYWYfmYeWWmYaWWmWWmWXWaegWuYWWaaammWWWmYWYWmWeXWYWXWWWmWXWaegWiXW",
  "WYYWoWWmYWYWmWeWwcuXeZgWXWemeXWXWeWoiXaWWmaeWeYaWaXYWYWWaXWuaWYaammWWmaWeamWmaeWeYaWaW",
  "WaXWiYWXYXaWYWmXWmvmYWWWWWW00046263789"]
@[expose] def ext_full_probe_m6 : List (SigEntry × Nat) :=
  [(("full_probe_dticks_m6_hdr", [i64, .bool], [i64]), 16),
   (("m6_hdr_init", [i64], []), 0),
   (("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 792),
   (("full_congruence_dense", [i64, i64], [i64]), 840),
   (("full_dense_bin_roundtrip_fid", [i64], []), 376),
   (("full_rebuild_watches_nosort_fid", [i64], [i64]), 728),
   (("full_substitute", [i64], [i64]), 808),
   (("full_backbone_m6", [i64, i64], [i64]), 792),
   (("full_vivify_m6_hdr", [i64], [i64]), 1160),
   (("full_sweep_dense_m6", [i64, i64, i64], [i64]), 904),
   (("full_transitive_m6", [i64, i64], [i64]), 792),
   (("full_has_factor_cands_fid", [i64], [.bool]), 0),
   (("full_factor", [i64, i64], [i64]), 888),
   (("full_update_classify_fid", [i64], []), 0),
   (("f64u_nlogpown", [i64, i64], [i64]), 72),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("full_scale_delta_m5", [i64, i64], [i64]), 40)]

@[expose] def hints : List x64Isa.Hints := [hint_full_probe_dticks_m6_hdr, hint_full_probe_m6]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0),
   (("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 792),
   (("full_congruence_dense", [i64, i64], [i64]), 840),
   (("full_dense_bin_roundtrip_fid", [i64], []), 376),
   (("full_rebuild_watches_nosort_fid", [i64], [i64]), 728),
   (("full_substitute", [i64], [i64]), 808),
   (("full_backbone_m6", [i64, i64], [i64]), 792),
   (("full_vivify_m6_hdr", [i64], [i64]), 1160),
   (("full_sweep_dense_m6", [i64, i64, i64], [i64]), 904),
   (("full_transitive_m6", [i64, i64], [i64]), 792),
   (("full_has_factor_cands_fid", [i64], [.bool]), 0),
   (("full_factor", [i64, i64], [i64]), 888),
   (("full_update_classify_fid", [i64], []), 0),
   (("f64u_nlogpown", [i64, i64], [i64]), 72),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("full_scale_delta_m5", [i64, i64], [i64]), 40)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
