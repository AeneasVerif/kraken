module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.rbx), (Reg64.rdi), (Reg64.rbp), (Reg64.rax), (Reg64.r12), (Reg64.rsi), (Reg64.rdx),
  (Reg64.r13), (Reg64.r14), (Reg64.r8), (Reg64.rcx), (Reg64.r9), (Reg64.r15)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rbp)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.rsi)), (.flag (CondCode.nz)), (.flag (CondCode.c)), (.flag (CondCode.nc)),
  (.gpr (Reg64.r14)), (.gpr (Reg64.r9)), (.gpr (Reg64.r8)), (.gpr (Reg64.rbx)),
  (.gpr (Reg64.r13)), (.flag (CondCode.z)), (.gpr (Reg64.r15)), (.gpr (Reg64.rcx)),
  (.slot 2 .w64), (.slot 4 .w64), (.slot 1 .w64), (.slot 6 .w64), (.slot 5 .w64),
  (.slot 3 .w64), (.slot 0 .w64), (.gpr (Reg64.rdi))]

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

@[expose] def hint_bv_write_u32_le : x64Isa.Hints := _decH #[
  "A50001000001000001101000XXX30000010///V00000"]
@[expose] def ext_bv_write_u32_le : List (SigEntry × Nat) := []

@[expose] def hint_bv_check_miter_root : x64Isa.Hints := _decH #[
  "L4202020302000004150410000415041000020210061001600109020010202302043823052225042305222",
  "50910100000XWaW00omYWgO0i/z/t/VpWYWeW00013024"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : x64Isa.Hints := _decH #[
  "G37020807297A0907062A062700020207600120010045B4C639812401015B263985B4C0500005B25B4C639",
  "81A501005B25B4C63981A5010355B4C6398B2050001060460050710eWbgrW00eWYaWmWWWW00aaWYWgWWWW8",
  "0XWWWWXWWWW00dtd/v/X////DeuWcW+WWWWI000502478"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576)]

@[expose] def hint_bv_bitblast_to_amit : x64Isa.Hints := _decH #[
  "YS6D0D00060006050006000C0C000623081D100000001C0C0C100000000010000804181E0404042B1F0E06",
  "0F0F0F0F080F0F0F0D0610051F0F230C0C0401010C03030B061F1C2E01200F050E210F210713040F0F2103",
  "0F0F210B06000050010001046829G4B7863540600098Y7HXP882Y3IY48XKJXLKQ3080000CY7HXP882Y3IY4",
  "8XKJXLKQLY0MYB0YBGXUE1BC01028Y7HXP882Z0CZ7MZ8GZ3EY3I1B8YG10H0802908A0460018232BXE20C35",
  "435C363020837230A3231A6234A6232312334I22437223502236B432A3030223092251722300iZWWuuZcqW",
  "WXmYWWWXeWWWnXWWWWWW00eWWWWWXWWWmWWWWWWWWWWWWWWWfWWYW00aWWWaWWmWWeWWWeXeWeWWWWWWeWaWnf",
  "50dXuWiiXoWWWayWWZcWXWYgaiWWYmeaG0d//p///t/+///d///lzl/d//////l/p+jaLiWWWeWXWWWuWWWmYm",
  "WuWWWWWWmWiXoxA007602478C"]
@[expose] def ext_bv_bitblast_to_amit : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 48),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 624),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_write_u32_le", [i64, i64, i32], []), 0)]

@[expose] def hint_bv_solve_bytes_art : x64Isa.Hints := _decH #[
  "aF6D0D0D0006000600060003030006220301061D1F1F0F3D110101011404010F0F0F1000040F141F040404",
  "2F110406010F0104070N0N0703060N19790B070629064F142F14042D19220F230510071B0F2404240B0F0F",
  "2404240B0F0B2404240F04042B0B2B0B0F0B2404240F04042B0B2B0B0F0B2404240F04042B0B2B0A0B0716",
  "101B0F2404240B0F0F2404240A0610700100010GBY10YIN6C78X1LXSKXTHQ2Y3FY81YG30Be0000BY10YIN6",
  "C78X1LXSKXTHQ2Y3FY81YG319Be0100BY10YIN6C78X1LXSKXTHQ2Y3FY81YG31BBe01047YIN6C78Y10ZL9ZS",
  "3ZO21A7Z01007YIN6C78Y10ZL9ZS3ZO21A7Z01007YIN6C78Y10ZL9ZS3ZO21A7Z010H0802908A076001K230",
  "B622B09233A42263D4306323423150225102343022A43434A353YB4301313020A302210642332A4022A532",
  "2310XpWvmWWciZcXpWvmiuciZcXpWWcjYYqorWaWYrgmWWWbWWWXXdbWWWWWW00XWWWWWaeWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWYWeWWWWWWWWWWWWWWWWXaWWW00mWWWWYaWWWWWWWWWWWWWWWWWWmmWeWWWWXWbWWWWfYXWWWWWW",
  "eWfWWmfaL0zukuWYZtXxWzukudkZsXxmzmWZaWeWWWWWWmWWWWfmWaWfaiXWWWWgao00X///+l////xp//////",
  "///////////+k//l////y/m////avy//////l/j/+kaoLXmWWWWaiWWWWWWWWWWWWWWWWWXnWWmWWWWZWlWWWW",
  "xcZWWWWWWmWoWXnxjA006502478"]
@[expose] def ext_bv_solve_bytes_art : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 48),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 624),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 640)]

@[expose] def hint_arisca_check_amit_bytes : x64Isa.Hints := _decH #[
  "YB6D0D0D0615000600060006153D070C0E0F070F0F000F0F0F050F0F0F0N060B08197A0907062A064F101F",
  "0F0F2404043D0D0C051C0C041C1N0A0A2800000802061510022710180C24121610700100010E9XDB6G7L43",
  "X2MPEOCQ0XE80900009PEOCXDBQ0XE86G7L43X2M1A901009PEOCXDBQ0XE86G7L43X2M1A901055XDB6G7L43",
  "X2M0500007XDB6G7L43X2MPEYLI12701025XDB6G7L43X2M12501090808B009025041J433A32632073020C3",
  "C230AYF231762083222A1X122500YZWYWaWZWWWYmeaorWaWYrgmWWWWWWWWe00eWWWWWmWWWWWWWWWWYWeWWW",
  "WWWWWWWWWW00aWWaWeeWWWaqWWWWWXWbWWWWaYWegYfaoL0XWWWWWvuYWWYXmWWWWWmWWWYnzaWWaoW00////p",
  "//t/ld///st/////y/m////px/dZxaowLiWWeWmuWWWfeWWWWWZWlWWWWiaWuyaxjbA004602478C"]
@[expose] def ext_arisca_check_amit_bytes : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 640)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_write_u32_le, hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_bitblast_to_amit, hint_bv_solve_bytes_art,
    hint_arisca_check_amit_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 640)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Art
