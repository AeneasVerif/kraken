module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rax), (Reg64.rdi), (Reg64.r8), (Reg64.r9), (Reg64.r12), (Reg64.rbx), (Reg64.rcx),
  (Reg64.rbp), (Reg64.rdx), (Reg64.rsi)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.z)), (.flag (CondCode.nc)), (.gpr (Reg64.r8)), (.flag (CondCode.c)),
  (.gpr (Reg64.rbx)), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)), (.gpr (Reg64.rbp)),
  (.gpr (Reg64.r12)), (.gpr (Reg64.rax)), (.flag (CondCode.nz)), (.gpr (Reg64.rcx)),
  (.gpr (Reg64.rdx)), (.gpr (Reg64.rsi)), (.slot 3 .w64), (.slot 14 .w64), (.slot 7 .w64),
  (.slot 6 .w64), (.slot 5 .w64), (.slot 8 .w64), (.slot 13 .w64), (.slot 12 .w64),
  (.slot 11 .w64), (.slot 4 .w64), (.slot 10 .w64), (.slot 9 .w64), (.slot 2 .w64)]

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

@[expose] def hint_arisca_full_solve_and_check_aig : x64Isa.Hints := _decH #[
  "b76000000102030202020403050602161714181801090409070A001A030001031A09010000070908090404",
  "03041B1B0003010C03030C09090903090309090109032D592A010A4D4D4D4D090D01034D09030D0A010A1C",
  "3B0C4B0C4B0C4B090C01031C3B09030B0939030A030C0309030D091A1B790B0103290319196A010A1B341B",
  "341B341B34090B01031B3409030A190117023B02074B02074B02074B090201131917023B090319H0019001",
  "08EX18N26C6E7FP6L5VBVGTHRIMJ5DX670EXy100JJYLKXS4YALYHMY0N6E7FX18P6XL7L5VGTHRIXQOXMPMJN",
  "2Y7C0Jka0000JX18XS4Y7CXL7N2YLKYALYHMY0N6E7FP6L5VGTHRIXQOXMPMJ19JXuW1100JX18XS4Y7CXL7N2",
  "YLKYALYHMY0N6E7FP6L5VGTHRIXQOXMPMJ19JXuW1106IXL7X18L5VGTHRIXQOXMPMJN2P6YLKXS4YALYHMY0N",
  "6E7F0IXQ000JYLKXS4YALYHMY0N6E7FX18a0DP6XL7L5VGTHRIXQOXMPMJN219Jya0100JYLKXS4YALYHMY0N6",
  "E7FX18a0DP6XL7L5VGTHRIXQOXMPMJN219Jya010CDX18L5bLDbHCXL7N2P6VGTHRIXQOXMPMJ0Dy1000DXL7X",
  "18L5VGTHRIXQOXMPMJbLDbHCN2P619DXQ100DXL7X18L5VGTHRIXQOXMPMJbLDbHCN2P619DXQ1035L5bLDbHC",
  "X18P60580007X18L5bLDbHCXL7N2P619711007X18L5bLDbHCXL7N2P619711065L5bLDbHCX18P619581005L",
  "5bLDbHCX18P619581005L5bLDbHCX18P6195810V04001012K238372374363653E6267123575220642338B2",
  "338E239002259223A5423B61234692289423C00226B723B06226612207B23D9ZC229C0220B063013123230",
  "4090283E43493382A210294283221232X222087220A1220512206122070yWWXydm+ZmWWXuWXwkpqyWWrgoe",
  "XWWrgqWWWWWXuWXylZuyWWWdWWldpvuWbbgomWWWWYmWWWYWWXWWgrWWW00mWXYWWWWWWWWXWWeWWWWWWWWWWW",
  "WmYWWWWWWWWXWWeWWWWWWWWaWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00eWWnWWWWWWWeemWbWWWWWWYoWW",
  "WWeXeWWWaaoqWmWbWWWWWWYoYWXeWWWWWgeWWWaYebbeYWgXambggXWWXWoL0YWWmaWmYWeWWWWWmWWWWWWWWW",
  "WWWWaWWWWYWWWWaWmcXmiYWWWWWaXWmeWWWWWWWWZWmWWqWWWWWWWeWWWqe00//////d/+y///////dkl/m///",
  "///uh////dyd///tmYt+l/m//////uhv/yd/////Xl///qvWWXlv/hzs/nheX//yygL000F3574"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656)]

@[expose] def hint_arisca_full_solve_and_check_bytes : x64Isa.Hints := _decH #[
  "XA500000090309090906030B020D1C190001090316790601032903390909030503051616262626261B0902",
  "40019001087PQ5E6NK2JBLDNC0700007PQ5E6NK2JBLDNC19701007PQ5E6NK2JBLDNC197010534348339J23",
  "20XB431230622260222210XgrgqmWXeXWWrgqWXeWW00eWmYWWWWWWWWW00YeWWeXeWWWaqWeaL0eWWWWXYWWW",
  "WaWWWYWWbY00d///////vd//dyd///ot/dYL00050"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List x64Isa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 656),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104)]

end LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmFull
