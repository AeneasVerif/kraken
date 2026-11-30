module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.r9, Reg64.rcx, Reg64.rbx, Reg64.rsi, Reg64.r13, Reg64.rax, Reg64.r14,
  Reg64.r12, Reg64.rbp, Reg64.r8, Reg64.r15, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.flag CondCode.nc), (.gpr Reg64.r8), (.flag CondCode.nz), (.gpr Reg64.r9),
  (.gpr Reg64.rdx), (.flag CondCode.z), (.gpr Reg64.rcx), (.gpr Reg64.rdi), (.gpr Reg64.rsi),
  (.slot 2 .w64), (.slot 3 .w64), (.slot 1 .w64), (.slot 5 .w64), (.slot 0 .w64),
  (.slot 4 .w64), (.gpr Reg64.rbx), (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.r12),
  (.gpr Reg64.r13), (.gpr Reg64.r15), (.gpr Reg64.r14), (.slot 8 .w64), (.slot 14 .w64),
  (.slot 15 .w64), (.slot 12 .w64), (.slot 7 .w64), (.slot 13 .w64), (.slot 11 .w64),
  (.slot 10 .w64), (.slot 9 .w64), (.slot 6 .w64)]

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
  "Bi2002A4859VAX1B90X34TC6D77RE0Ai200154859VAX1B9005200C52350I230012310123201234112330S2",
  "204322003420522122221C2203322220ZiizweuccWe+urgpqkC0mYYWWWWWWW00YWWeXXWWWWaXWG0aWWWWWW",
  "WWWYeWWWmW00d/////x/llzz////tz+V00060"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_assign : x64Isa.Hints := _decH #[
  "Q520000213701173314151515151405631703072623070726A700400000003B4859X1AX3BB0X54VC6D92TE",
  "RF0Ba2002A4859X1AX3BB0X54VC6D92TE0Aa200154859X1AX3BB005200C82350I230012310123201234112",
  "330S2204322203420522122221C2203322220xZdkocXnmYdsbgqzZp30aWmmWWWWWWW00mWYWeeWWWXWea00X",
  "WWWWWWWWWWoWWWaWW00X/////+/xx/ll///z/ltV00060"]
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
  "YC41191G1017151214171I1J1K1K1L30000H00470H7700000H220201370I000H2783070517070H0K000201",
  "0J042307010G070724010J07021707110H3329031G0G350511310743176M0H762H2H90000000145N48X9OU",
  "P4K05I40400GIQGB5NCGCDQC48UPSRKSXETMUEVA9AFX9O5KL5IMG0501HIQGB5NCGCDQC48UPSRKSXETMUEVA",
  "9AFX9OXKM4K05IH0400NXGKXHLXJIIQGB5NCGCDQC48UPSRKSXETMUEVA9AFX9OXKMXO0XI5XN70NbWWW000BO",
  "XGKXHLYK5XJIIQGB5NCDQC48UPSRKSXETMUEVAFX9OXKMZC4ZCEY50XO0ZBJ17OaWWW0110QXGKXHLYKX0XJII",
  "QGB5NCDQC48UPSRKSXETMUEVAFX9OXKMZC4ZCEY50XO0ZBJZD2ZQA17QaWWW011545N48aTIX9O04000135N48",
  "aTI03000V323842234412353A2332723F5543962789E3B23E63783193A13DA3C042263E22A32221CH22293",
  "22AA4222DX02302F232412360D2242A2206122060220654235244042352440423524404235244042352440",
  "42352440423524404235244I226E82248222481YP51XmiWkWWXmXsdayWvufWZWXmWadhiuWsXmcXydgrgrgJ",
  "0XWYWeWWWeWWWWWWWWWWWWWWWWWWYWWmaWWWWWWWWW00YWmXWaWWWaWeeWYYYmXWWoXWWWWWXWWeYWaWWWWWWW",
  "40uWpXWjWeeWWXmWWWWmWaeWYaWYWWZWWWWW00/x+/z/p///t/ll/xxu/z/+xzv+l//z//lx/tz//////N000G",
  "639857B"]
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack : x64Isa.Hints := _decH #[
  "XO4123261712141510090G0G2H03010339034903490349031009010H3903000H100H2H0301033203420342",
  "0342031002010H3203000H100H1GF00000001248590200026K4G7485CM5RG0600017485CM5RGI2G7K41070",
  "1007I2G7485CM5RGK410701038I2G7485CM5RGK4X200800018I2G7485CM5RGK4X200800018I2G7485CM5RG",
  "K4X200800018I2G7485CM5RGK4X200800075485CM5K4G710501005K4G7485CM510501036K4G7485CM5YE00",
  "600016K4G7485CM5YE00600016K4G7485CM5YE00600016K4G7485CM5YE006000332314bS230C022C00mXWZ",
  "WWekekekeiWWcWmXmWadadadacWWZXgqvJ0maWYWYWYWYWYWWemeYWXWXWXWXWXWWaeWWWW00eYeXeXWXWXWXW",
  "baeaXaWqWmWmWmWmYoaWWXY40XWaWaWaWaWaWWWWWWmYWYWYWYWYWWWeWWW00Z//dvlydz/z/z/z/mtlpyt+Z+",
  "/+/+/+/uht//zxN000213"]
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 184)]

@[expose] def hint_kissat_backtrack_after_conflict : x64Isa.Hints := _decH #[
  "ZH38012623082H17121415100908082H03010339034903490349031009010H3903000H100H2H0301033203",
  "4203420342031002010H3203000H100H1617121415100900002H03010339034903490349031009010H3903",
  "000H100H2H03010332034203420342031002010H3203000H100H0H10T0000000124G5I0200036O4K74G5IQ",
  "5V806000174G5IQ5V8M2K7O410701007M2K74G5IQ5V8O410701038M2K74G5IQ5V8O4X600800018M2K74G5I",
  "Q5V8O4X600800018M2K74G5IQ5V8O4X600800018M2K74G5IQ5V8O4X6008000754G5IQ5O4K710501005O4K7",
  "4G5IQ510501036O4K74G5IQ5YI00600016O4K74G5IQ5YI00600016O4K74G5IQ5YI00600016O4K74G5IQ5YI",
  "006000634G5IF80300017ZV4ZR74G5IF8a15a6007000184G5IF8a15a6CZT2ZR7ZV410801008ZT2ZR74G5IF",
  "8a15a6CZV410801039ZT2ZR74G5IF8a15a6CZV4aD00900019ZT2ZR74G5IF8a15a6CZV4aD00900019ZT2ZR7",
  "4G5IF8a15a6CZV4aD00900019ZT2ZR74G5IF8a15a6CZV4aD009000764G5IF8a15ZV4ZR710601006ZV4ZR74",
  "G5IF8a1510601037ZV4ZR74G5IF8a15bP00700017ZV4ZR74G5IF8a15bP00700017ZV4ZR74G5IF8a15bP007",
  "00017ZV4ZR74G5IF8a15bP007000B0409403Cc2230CK2316022C0322C0422C0022C0022C0aI22C0A230602",
  "2600eWWeWuWYZoZoZoZWWXmaWiWXXvXvXvXmWWugraWaWiWXXvXvXvXmWWuYWcWWmymymymuWWibgpXnH0aaXW",
  "WmWmWmWmWmWWWYWmWeWeWeWeWeWWWWWWWYWmWeWeWeWeWeWXYXWeWaWaWaWaWaWWnWWWWaa00YYWoWgWeWeWeW",
  "eXfYXWfWbWaWaWaWaWqnWWWeXWfWbWaWaWaWaWqnWmamYmYWYWYWYWgemWWaYY40eXWXWXWXWXWWWWWWaWmWmW",
  "mWmWmWWYWWWWWWaWmWmWmWmWmWWWWWYWeWeWeWeWeWWXWWWWW00X//xv+h/X/l/l/l/lybxy/b/m/t/t/t/t+Y",
  "z///ly/b/m/t/t/t/t+Yz+lo/ulx/x/x/x/Xk///pxxN0002239"]
@[expose] def ext_kissat_backtrack_after_conflict : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 184)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_assign_at_level, hint_kissat_assign,
    hint_kissat_update_target_and_best_phases, hint_kissat_backtrack_without_updating_phases,
    hint_kissat_backtrack, hint_kissat_backtrack_after_conflict]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack
