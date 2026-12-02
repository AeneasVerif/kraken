module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.r9, Reg64.rcx, Reg64.rbx, Reg64.rsi, Reg64.r12, Reg64.rax, Reg64.r13,
  Reg64.r14, Reg64.rbp, Reg64.r8, Reg64.r15, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.flag CondCode.nc), (.gpr Reg64.r8), (.flag CondCode.nz), (.gpr Reg64.r9),
  (.gpr Reg64.rdx), (.flag CondCode.z), (.gpr Reg64.rcx), (.gpr Reg64.rdi), (.gpr Reg64.rsi),
  (.slot 2 .w64), (.slot 3 .w64), (.slot 1 .w64), (.slot 5 .w64), (.slot 0 .w64),
  (.slot 4 .w64), (.gpr Reg64.rbx), (.flag CondCode.c), (.gpr Reg64.r12), (.gpr Reg64.rbp),
  (.gpr Reg64.r13), (.gpr Reg64.r15), (.gpr Reg64.r14), (.slot 7 .w64), (.slot 14 .w64),
  (.slot 15 .w64), (.slot 12 .w64), (.slot 10 .w64), (.slot 6 .w64), (.slot 13 .w64),
  (.slot 11 .w64), (.slot 9 .w64), (.slot 8 .w64)]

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

@[expose] def hint_kissat_assign_at_level : x64Isa.Hints := _decH #[
  "P4000213201123314151515151405631203022623020226A700400000003B4859VAX1B90X34TC6D77REPF0",
  "Bi2002A4859VAX1B90X34TC6D77RE0Ai200154859VAX1B9005200CM23501230012310123201234112330S2",
  "204322003420522122221C2203322221XS6ZiizweuccWe+urgpqkC0mYYWWWWWWW00YWWeXXWWWWaXWG0aWWW",
  "WWWWWWYeWWWmW00d/////x/llzz////tz+V00060"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_assign : x64Isa.Hints := _decH #[
  "Q520000213701173314151515151405631703072623070726A700400000003B4859X1AX3BB0X54VC6D92TE",
  "RF0Ba2002A4859X1AX3BB0X54VC6D92TE0Aa200154859X1AX3BB005200CP23501230012310123201234112",
  "330S2204322203420522122221C2203322221XV6xZdkocXnmYdsbgqzZp30aWmmWWWWWWW00mWYWeeWWWXWea",
  "00XWWWWWWWWWWoWWWaWW00X/////+/xx/ll///z/ltV00060"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) := []

@[expose] def hint_kissat_update_target_and_best_phases : x64Isa.Hints := _decH #[
  "XM33261719121510040G0G2H03010334034403440344031004010H3403000H100H2H030103390349034903",
  "49031009010H3903000H100HF000000025G2C7I5NG480500016I5NG48E9C7G210601006E9C7I5NG48G2106",
  "01037E9C7I5NG48G2U00700017E9C7I5NG48G2U00700017E9C7I5NG48G2U00700017E9C7I5NG48G2U00700",
  "0600000013I5G2C710301003G2C7I510301034G2C7I5YA00400014G2C7I5YA00400014G2C7I5YA00400014",
  "G2C7I5YA00400000YWcWWmymymymuWWiXWZWWekekekeiWWcYrfJ0XWeWaWaWaWaWaWWnWmaWYWYWYWYWYWWem",
  "WWW00mamYmYWYWYWYWgemeYeXeXWXWXWXWbaeWWY40YWeWeWeWeWeWWWWWXWaWaWaWaWaWWWmWW00Z+lo/ulx/",
  "x/x/x/Xk/dvlydz/z/z/z/mtl//xN000013"]
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : x64Isa.Hints := _decH #[
  "YB411519101I171214101G1J1K1K1L30000H00400H700G0G0H2202013J0J0G2083000710000H0K0L050104",
  "0223000105000025010I00021000110H3325031505370711310043106M0H762H2H90000000145N48X9OUP4",
  "KL7J40400IIQGIGD5NC9CFQGQR48UPSSKTXEUMVEX0A5AAX9O5KL7JMI0501IIQGIGD5NC9CFQR48UPSSKTXEU",
  "MVEX0A5AAX9OXKM4KL7JI0400OXGKXHLXJJIQGIGD5NC9CFQR48UPSSKTXEUMVEX0A5AAX9OXKMXOGXI7XN00O",
  "gWWW000AOXGKXHLYJ7XJJIQGD5NCFQR48UPSSKTXEUMVEX0AAX9OXKMZB4ZBEY5GXOGZAI10OaWWW0110QXGKX",
  "HLYJBXJJIQGD5NCFQR48UPSSKTXEUMVEX0AAX9OXKMZB4ZBEY5GXOGZAIZC2ZPC10QaWWW011545N48aSJX9O0",
  "4000135N48aSJ03000X06232002374023443235562386723F752287723E60228E0C3B63693A33913DA3C2M",
  "226CE2268322A94221DX02306F231012332D2241A222312223022235625524420206255244202062552442",
  "020625524420206255244202062552442020625524420206255244202I226E82247222472Y16K51cXmXuWW",
  "cWcuypmZdXaWiWcWWmzjpWsXmcXydgrgrgJ0aWeXWWWXWWWWWWWWWWWWWWWWWWWWWmaWWWWWWWWW00eYWaWmWW",
  "WmXXWWeegWaWYeaWWWWWWWeYWaWWWWWWW40ZWYiaXqXXWWWcWWWWYWWnWYaWYWWZWWWWW00Z/lx/t+l//+/zz/",
  "/llZ/t/xltdv/////lx/tz//////N000G639578B"]
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack : x64Isa.Hints := _decH #[
  "XO4123261712141510090G0G2H03010339034903490349031009010H3903000H100H2H0301033203420342",
  "0342031002010H3203000H100H1GF00000001248590200026K4G7485CM5RG0600017485CM5RGI2G7K41070",
  "1007I2G7485CM5RGK410701038I2G7485CM5RGK4X200800018I2G7485CM5RGK4X200800018I2G7485CM5RG",
  "K4X200800018I2G7485CM5RGK4X200800075485CM5K4G710501005K4G7485CM510501036K4G7485CM5YE00",
  "600016K4G7485CM5YE00600016K4G7485CM5YE00600016K4G7485CM5YE0060003M2314b9230C022C00mXWZ",
  "WWekekekeiWWcWmXmWadadadacWWZXgqvJ0maWYWYWYWYWYWWemeYWXWXWXWXWXWWaeWWWW00eYeXeXWXWXWXW",
  "baeaXaWqWmWmWmWmYoaWWXY40XWaWaWaWaWaWWWWWWmYWYWYWYWYWWWeWWW00Z//dvlydz/z/z/z/mtlpyt+Z+",
  "/+/+/+/uht//zxN000213"]
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 184)]

@[expose] def hint_kissat_backtrack_after_conflict : x64Isa.Hints := _decH #[
  "ZD38012623082H17121415100908082H030139034903490349031009010H3903000H100H2H030132034203",
  "420342031002010H3203000H100H1617121415100900002H030139034903490349031009010H3903000H10",
  "0H2H030132034203420342031002010H3203000H100H0H10T0000000124G5J0200036O4K74G5JQ5V806000",
  "17Q54G5JV8M2K7O410701007M2K7Q54G5JV8O410701028M2K7Q54G5JV8O4X500800018M2K7Q54G5JV8O4X5",
  "00800018M2K7Q54G5JV8O4X500800018M2K7Q54G5JV8O4X5008000754G5JQ5O4K710501005O4K74G5JQ510",
  "501026O4K74G5JQ5YG00600016O4K74G5JQ5YG00600016O4K74G5JQ5YG00600016O4K74G5JQ5YG00600063",
  "4G5JF80300017ZT4ZP74G5JF8ZV5a400700018ZV54G5JF8a4CZR2ZP7ZT410801008ZR2ZP7ZV54G5JF8a4CZ",
  "T410801029ZR2ZP7ZV54G5JF8a4CZT4aA00900019ZR2ZP7ZV54G5JF8a4CZT4aA00900019ZR2ZP7ZV54G5JF",
  "8a4CZT4aA00900019ZR2ZP7ZV54G5JF8a4CZT4aA009000764G5JF8ZV5ZT4ZP710601006ZT4ZP74G5JF8ZV5",
  "10601027ZT4ZP74G5JF8ZV5bL00700017ZT4ZP74G5JF8ZV5bL00700017ZT4ZP74G5JF8ZV5bL00700017ZT4",
  "ZP74G5JF8ZV5bL007000A0409403CbS230CL22C022316022C0222C0022C0aF22C0A2306022600YWWYWcWWm",
  "ymymymuWZWeWuWYZoZoZoZWWibgoWYWcWWmymymymuWZWeWuWYZoZoZoZWWibgpXnH0XXWeWaWaWaWaWaWWWaX",
  "WWmWmWmWmWmWWWWWWXWeWaWaWaWaWaWaeaXWWmWmWmWmWmWnWWWWaa00mmamYmYWYWYWYWoaYWoWgWeWeWeWeY",
  "emWWaWmamYmYWYWYWYWoaYWoWgWeWeWeWeYemWWaYY40YWeWeWeWeWeWWWWWeXWXWXWXWXWWXWWWWWWYWeWeWe",
  "WeWeWWWWWeXWXWXWXWXWWXWWWWW00l/++lo/ulx/x/x/x+htv+h/X/l/l/l/lvk///t+lo/ulx/x/x/x+htv+h",
  "/X/l/l/l/lvk///pxxN0002239"]
@[expose] def ext_kissat_backtrack_after_conflict : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 184)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_assign_at_level, hint_kissat_assign,
    hint_kissat_update_target_and_best_phases, hint_kissat_backtrack_without_updating_phases,
    hint_kissat_backtrack, hint_kissat_backtrack_after_conflict]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack
