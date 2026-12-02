module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r12), (Reg64.rdx), (Reg64.r13), (Reg64.rsi), (Reg64.rbp), (Reg64.rdi), (Reg64.rbx),
  (Reg64.r14), (Reg64.r15), (Reg64.rax), (Reg64.rcx), (Reg64.r8), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.flag (CondCode.nc)), (.gpr (Reg64.r12)), (.flag (CondCode.nz)),
  (.gpr (Reg64.rax)), (.gpr (Reg64.rbx)), (.flag (CondCode.c)), (.gpr (Reg64.r13)),
  (.gpr (Reg64.rbp)), (.gpr (Reg64.r15)), (.gpr (Reg64.rdx)), (.gpr (Reg64.r14)),
  (.gpr (Reg64.r8)), (.gpr (Reg64.r9)), (.gpr (Reg64.rdi)), (.gpr (Reg64.rcx)), (.slot 1 .w64),
  (.gpr (Reg64.rsi)), (.slot 0 .w64)]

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

@[expose] def hint_cec_art_read_pairs : x64Isa.Hints := _decH #[
  "C3001020324210134110425062002420022539257481531111060010230450XnWWiW00mWaWWo00eYWamX50",
  "uWWWW00Z/dx/s/zH000046402"]
@[expose] def ext_cec_art_read_pairs : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_map_cut : x64Isa.Hints := _decH #[
  "C4112190340110A3304250406200245002214485BC9A225742231040730450cZnWWYJ0aWWWXWW00YWaYeXW",
  "40ZWuWWW00d/v/tvlz/N00006640278"]
@[expose] def ext_cec_art_map_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_build_cone : x64Isa.Hints := _decH #[
  "XF5404060301031C940C01061C2406171B1C14032424432D0E0E05050D380D320000080E080205020F2802",
  "02082F0A0650024F0022157F4E4G695H05900047F694G5H144311047F694G5H144311684G69XBEXBIX9C5H",
  "X7BX572FA822340208152315XL2309XI22500XmcWWkkWvzmbgWuWYrgsWW10XWWWWWWWWWWWWWeWeWWWWWY00",
  "mWWWbWWWYWWmWaWbWWWWXf80noWWccWeeuWWWiWmWWZWW40Z/+l///r///x/+//p/m////yb700026640278"]
@[expose] def ext_cec_art_build_cone : List (SigEntry × Nat) :=
  [(("cec_clear_local", [i64, i32], []), 0)]

@[expose] def hint_cec_art_map_olit : x64Isa.Hints := _decH #[
  "L5A0F03040E3E000E040E011E2C0D3D001D0C0D040620014001024AF659A5H1441111020610eyuWXu10XWW",
  "WWWWWG0mYWWeaW80iaWWu00X+lx//lt/F000016"]
@[expose] def ext_cec_art_map_olit : List (SigEntry × Nat) := []

@[expose] def hint_cec_art_read_targets : x64Isa.Hints := _decH #[
  "A522341110A342E031806200140010057769925B4518511110802A0810730650ajuoWD0YWWWWm00XXWXaWG",
  "0YiWW00dyz/yt+V00006640278"]
@[expose] def ext_cec_art_read_targets : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32)]

@[expose] def hint_cec_art_commit : x64Isa.Hints := _decH #[
  "X15E03046C0104011C2C3D3D0C3D3C3C0C3D3C3C0C3D3C3C040C01161C2C3D3D040640000000147F9E5H6A",
  "144111047F9E5H6A144111047F9E5H6A14411100dkuWWzxnxtZtkdkuWZ+10aWWWnWWWWWWWWWWWWXWW80YWW",
  "WemWWWWWWWWWWWemW40ZsiWekvmzpXxcZsiaXs00Xv///kl///////////c//N00000"]
@[expose] def ext_cec_art_commit : List (SigEntry × Nat) := []

@[expose] def hint_cec_check_equiv_art_cut : x64Isa.Hints := _decH #[
  "XC3020600108040A040H0404040F03041F0F010404040A0H0H0F0F0F0H1F0F061F0H0F0F0A04A4341A1F1C",
  "1D13100140010G02065543313230204142301843112A012251322B3Q234A3837936135A333523814238122",
  "399542972541221504210231D22320YqoqmWWWWYYWWYWWWWWC0amWWWWWWWWfa00mWWWWWWWWWmWWmeWbWWH0",
  "ezoebmWWW00Z/+/////////+Z/+ZZ/n/+T000A264"]
@[expose] def ext_cec_check_equiv_art_cut : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_art_read_pairs", [i64, i64, i32], [.bool, i32]), 80),
   (("cec_art_map_cut", [i64, i32], [.bool, i32]), 96),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_art_build_cone", [i64, i64, i32, i32], [.bool, i32]), 80),
   (("cec_art_map_olit", [i64, i64, i64, i32], [.bool]), 8),
   (("cec_art_read_targets", [i64, i64, i64, i32], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_art_commit", [i64, i64, i64, i32], []), 0)]

@[expose] def hint_cec_exec_hint_op_hybrid : x64Isa.Hints := _decH #[
  "643231440141F1001400107020659431932322301822110432A309022A0022A20XeWfJ0oW00YWY4000Z//x",
  "/xN000316"]
@[expose] def ext_cec_exec_hint_op_hybrid : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_exec_hint_op", [i64], [.bool]), 1976),
   (("cec_check_equiv_art_cut", [i64, i64, i32], [.bool]), 30992)]

@[expose] def hint_cec_run_ctx_hybrid : x64Isa.Hints := _decH #[
  "A540023241624032323043001400101145010000245521820111040030650ZccYWc70eeW00emaWeG000/tk",
  "/p/kV00003640"]
@[expose] def ext_cec_run_ctx_hybrid : List (SigEntry × Nat) :=
  [(("cec_exec_hint_op_hybrid", [i64, i64], [.bool]), 31040),
   (("cec_run_ctx", [i64], [i64]), 2008)]

@[expose] def hint_cec_check_bytes_hybrid : x64Isa.Hints := _decH #[
  "5600E1H102F10014001040831B0B10930154230C322B1122C00be8000Y1000l/xT00020"]
@[expose] def ext_cec_check_bytes_hybrid : List (SigEntry × Nat) :=
  [(("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248),
   (("cec_run_ctx_hybrid", [i64, i64], [i64]), 31072)]

@[expose] def hints : List x64Isa.Hints := [hint_cec_art_read_pairs, hint_cec_art_map_cut,
    hint_cec_art_build_cone, hint_cec_art_map_olit, hint_cec_art_read_targets,
    hint_cec_art_commit, hint_cec_check_equiv_art_cut, hint_cec_exec_hint_op_hybrid,
    hint_cec_run_ctx_hybrid, hint_cec_check_bytes_hybrid]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("cec_hint_u32", [i64], [.bool, i32]), 32),
   (("cec_clear_local", [i64, i32], []), 0),
   (("cec_read_cone", [i64, i32], [.bool]), 80),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880),
   (("cec_exec_hint_op", [i64], [.bool]), 1976),
   (("cec_run_ctx", [i64], [i64]), 2008),
   (("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]), 248)]

end LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Art
