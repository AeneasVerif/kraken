module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rcx, Reg64.rax, Reg64.rbp, Reg64.rdx, Reg64.r8, Reg64.r9,
  Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.flag CondCode.c), (.flag CondCode.z), (.gpr Reg64.rbp), (.flag CondCode.nc),
  (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.rdi), (.gpr Reg64.r12), (.gpr Reg64.r15),
  (.gpr Reg64.r13), (.slot 3 .w64), (.slot 1 .w64), (.gpr Reg64.rbx), (.slot 6 .w64),
  (.slot 2 .w64), (.slot 4 .w64), (.gpr Reg64.r14), (.slot 0 .w64), (.slot 5 .w64)]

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

@[expose] def hint_kissat_next_decision_variable : x64Isa.Hints := _decH #[
  "Z3201112231410056336111101300001050510052543361111013000010517102318000008433601000605",
  "04090A0B200A052300052C080001041D0E0D0805332A0901086404082A0B0527070529050104093824240B",
  "0901081120030323160853360005H00100010036F8GA203000154H6F8GA2F405000074H696F8B8GA2F4201",
  "7020194H696F8B8GA2K1F4J009000474H696F8B8GA2F42017020294H696F8B8GA2XF1F4XE009000376F818",
  "GA24HY77Y7I107010366F8GA2Y77Y7I4H06000266F8GA2Y77Y7I4H060002B6F8GA2Y77Y7I4HZ50Z09YV4YR",
  "1Z2B0BY0007B6F8GA2Y77Y7I4HZIJZBBZBKZ5KZH01LBm0100E6F8GA2Y7I4HZIJZBKZ5KZH0ZJ4ZJMZFCZMEa",
  "0N4D91LEa0402Fa7L6F8GA2Y7I4HZIJZBKZ5KZH0ZJMZFCZMEa4Da0N3149Fe03255646F818GA21050101564",
  "6F818GA20500036646F818GA2bP006000J0200184312333YK2364O2253X723433221492264523221435730",
  "5A2210D2260D22127224602246022463225402232I2231322230Xu+WaiWWWiWWvmXmiZXmZdWaWuWcXmWWkd",
  "mWcqWvanu+WaWZaodZubcL0aWYWeXXXWWWWWWWWaXWWWWWWWWXYWmWWWWmWeWWmWWWYWmWoWWWWeWWW00YYXWa",
  "emmmWWXWWaWYWmeXWegWaWnWeWbWmeaaeWeWWYXWemfWWWeaWme00eYWWWWWWcWWimWmaXWmXXWWWWWYWmWWYW",
  "mWWWWeWWeWWWWXWWXWWWW00Xvxz/tk++///y//sdx+/ly/lZ/mwz/l/n+/lmtl/l//xz/k/b///lt+/lV00076",
  "0489AB"]
@[expose] def ext_kissat_next_decision_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_random_decision_level : x64Isa.Hints := _decH #[
  "Z9370623231011011404040114041B0B0B041B050B0401010104040004101000162500110114040401251B",
  "0B1101010B01010404080B0B210504080000040B0B0100041504110502080000020B0B0100001112140410",
  "011010001B120004040413100000000043360105700100010334H5M7711301012774H0200033774HYIM143",
  "01023774HZ2G10301025a0Ba22774Ha6411501016a0Ba22774Ha64a9106000602001B230CXF22C0X040C33",
  "0CJ2315J2251AX86264636V62625AXE65636Xu+WXWqXanaWWWWWWWWWWfcYeuXaWWYYefevH0aWYWWWWWWWWW",
  "WWWWWWWWWWWWWWYWWWWmWWWWW00YYXWWYWWWWWWWWfWWWfWWWWeWXXWWWWeWWWXY40eYWWiWWWWWXeWWXeWXWZ",
  "WWuWWWWWeWuZWWW00lvxz//x///////+bx/+by///d/zz///xl///zxN0002204"]
@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_next_random_decision : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80)]

@[expose] def hint_kissat_decide_core : x64Isa.Hints := _decH #[
  "XP26261419121B26110101060A0601162319030116111100000400110425491401012812081200230B191A",
  "1B1B1B0A631203022623020226A401900100010014H101010264HHBF280B4D9116010154HHBF280B411501",
  "0244HHBF28011401020000003A4HXF0YHGYJJXU1YLBYFMXS4YD9YBF0A200294HXF0YHGYJJXU1YLBYFMXS4Y",
  "D909200154HXF0YHGYJJXU105200A02001YT2331123111232112307S22737225022250C22C2322511a06xZ",
  "dkocXnmYdsbgnoaua+imYWeuWYcre00aWmmWWWWWWWWWWWWmYYWWmWW40mWYWeeWWWYWnWWWmWWeXXWWeWY20X",
  "WWWWWWWWWWoWWWeWWWWWXWWWWWWWWW00l/////+/xx/ll///x+z//+l//jzzm/l/xR000410"]
@[expose] def ext_kissat_decide_core : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104)]

@[expose] def hint_kissat_decide : x64Isa.Hints := _decH #[
  "YB26261419121B26110101060A0601162319030116111100000400110425491401012812081200230B191A",
  "1B1B1B0A631203022623020226A401562013010613000103100000007100050001C00100010014H1010100",
  "14H101010264HHBF280B4D9116010154HHBF280B4115010244HHBF2801140105A4HXF0YHGYJJXU1YLBYFMX",
  "S4YD9YBF0A200294HXF0YHGYJJXU1YLBYFMXS4YD909200154HXF0YHGYJJXU105200214H101010014H01000",
  "214H01000A02001YT2331123111232112307S22737225022250C22C2322511a06bgqYWYWbmWxZdkocXnmYd",
  "sbgnoaua+imYWeuWYcre00mWWWWWeWWWWWWWWWWWaWmmWWWWWWWWWWWWmYYWWmWW40eWWWWmaYeaWWWWWWmWYW",
  "eeWWWYWnWWWmWWeXXWWeWY20YWWWWmWWWWWWXWWWWWWWWWWoWWWeWWWWWXWWWWWWWWW00Z/d///+/txlt/////",
  "+/xx/ll///x+z//+l//jzzm/l/xR000410"]
@[expose] def ext_kissat_decide : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 80),
   (("kissat_next_decision_variable", [i64], [i64]), 104),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_next_decision_variable,
    hint_kissat_next_random_decision_level, hint_kissat_next_random_decision,
    hint_kissat_decide_core, hint_kissat_decide]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
