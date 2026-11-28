module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X8))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X20)))]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_full_assign_lvl : armIsa.Hints := _decH #[
  "X4400011021113021123041516171819130A4114110401110B2401012B3C0C1C0C2C0C2D0D400000003B4E",
  "5DV8X1990X33T76C7FR6P50BiI002A4E5DV8X1990X33T76C7FR60AiI00154E5DV8X199005I0000iiageucY",
  "Wesurgnqg40mYYWWWWWWW00YWWeXXWWWWaXWG0aWWWWWWWWWYeWWWmW10d/////x/llzz////tz+VaWmmYYWWW",
  "WeYX00000"]
@[expose] def ext_full_assign_lvl : List (SigEntry × Nat) := []

@[expose] def hint_full_assign : armIsa.Hints := _decH #[
  "X5510F0F10021013021023041516171819130A4014100400100B2400002B3C0C1C0C2C0C2D0D400000003B",
  "4E5DX18X39BFX53V76C91T6R50BiI002A4E5DX18X39BFX53V76C91T60AiI00154E5DX18X39BF05I0000ZZX",
  "YocXmmYbsbgqjYn30aWmmWWWWWWW00mWYWeeWWWXWea00XWWWWWWWWWWoWWWaWW80X/////+/xx/ll///z/ltV",
  "XWaaWmmWWWYWme00000"]
@[expose] def ext_full_assign : List (SigEntry × Nat) := []

@[expose] def hint_full_save_target_best : armIsa.Hints := _decH #[
  "XU2D041D0B1C10111F1D0G06061D0G040204130303044304430443041D03020G130303041D0G1D0G040204",
  "1D0D0D044D044D044D041E0D020G1D0D0D041E0GH000000025G1CCIFN64E0500016E0CCIFN64EG11D60100",
  "6E0CCIFN64EG11D601037E0CCIFN64EG1UD0700017E0CCIFN64EG1UD0700017E0CCIFN64EG1UD0700017E0",
  "CCIFN64EG1UD0700037E0CCIFN64EG1XQD07000200000013G1CCIF1E301003G1CCIF1E301034G1CCIFY8E0",
  "400014G1CCIFY8E0400014G1CCIFY8E0400014G1CCIFY8E0400034G1CCIFZ4E0400000mWWYZoZoZoWWWWmY",
  "WWWekekekeWWWYYreH0maWmWmWmWmWmWYaYWmYWYWYWYWYWWemWWW00eYWgWeWeWeWeXfYXWeXeXWXWXWXWbae",
  "WWY40eXWXWXWXWXWWWWWXWaWaWaWaWaWWWmWW00X/dx/X/l/l/l/lybxy/lydz/z/z/z/mtkl/xNuaW+WmWmWm",
  "WmZwaZWmZuYWYWYWYWlenmWa80000"]
@[expose] def ext_full_save_target_best : List (SigEntry × Nat) := []

@[expose] def hint_full_backtrack_raw_m5 : armIsa.Hints := _decH #[
  "aG3D021D041D0B1F1113101D0G0D0D1C0G040204160606044604460446041C06020G160606041C0G1C0G04",
  "0204110101044104410441041C01020G110101041C0G1H1I1J1K1L1M1N1D153O0O1D0G0O8D0P4F0C0C0G20",
  "00023F030C0G2F6F140F0F0F041D0D0F0G0D0D0002010D1F040F02000F3D0206090A1F0F00020G2D042Q04",
  "110130000702270R54580C0P2D0P1D0PP0000000124E5S0200026K3GF4E5SM0RD0600017I1GF4E5SM0RDK3",
  "1C701007I1GF4E5SM0RDK31C701038I1GF4E5SM0RDK3X2C0800018I1GF4E5SM0RDK3X2C0800018I1GF4E5S",
  "M0RDK3X2C0800018I1GF4E5SM0RDK3X2C0800038I1GF4E5SM0RDK3XUC0800035K3GF4E5SM01C501005K3GF",
  "4E5SM01C501036K3GF4E5SM0YCC0600016K3GF4E5SM0YCC0600016K3GF4E5SM0YCC0600016K3GF4E5SM0YC",
  "C0600036K3GF4E5SM0Z8C06000235S4EaAO1330100BZPLZNK5SZJIa15aAO4EZTNZLJZHHZRM238B0201CZPL",
  "ZNK5SZJIa15aAO4EZTNZLJZHHZRMaM813C0100FaL3ZPLZNK5SZJIa15aAO4EaM8aQCZRMZTNZLJZHHaPF0Fmm",
  "0003FaL3ZPLZNK5SZJIa15aAO4EZTNZLJZHHaM8b7CaQCZRM0FiW000AHaL3ZPLZNK5SZJIa15aAO4EZTNZLJZ",
  "HHZRMaM8cH9b7CaQCcG61FHXWW0110JaL3ZPLZNK5SZJIa15aAO4EZTNZLJZHHZRMaM8cH9b7CaQCcG6cVQcIA",
  "1FJXWW011535S4EdT3030001020010eYWWWkWjuudWccWeWyWaWWXWWrjpWYucWud/YkrgreWeWWXXvXvXvWWW",
  "WeXWWWadadadaWWWXXgqeH0maWWWYWWWWWWWWWWWWWWXWWYWWWeWYWmWWWWWWWWWeYWeWeWeWeWeWXYXWeXWXW",
  "XWXWXWWaeWWWW00XWeYWWWXWYYWWmmqWeWameWmeXWWWaWXWeWmWWWWWWWaXWbWaWaWaWaWqnWmaWqWmWmWmWm",
  "YoaWWXY40cWaueZeYYWWWiWWWWWWWWWnWWemWeWWWcWWWWWWaWmWmWmWmWmWWWWWmYWYWYWYWYWWWeWWW00lz/",
  "lu///z/xx/+++d/l/s/l+/lz///t/z/l+//l/////pz/m/t/t/t/t+Yz+lt+Z+/+/+/+/uhtd/zxNYWmdWWWYW",
  "aaWXXXuWmWfWmXWmYWWWeWYWmXWWmWWWWWiYWlWeWeWeWeXzYXmeXyXWXWXWXWdqeuWYa800072034567"]
@[expose] def ext_full_backtrack_raw_m5 : List (SigEntry × Nat) := []

@[expose] def hint_full_backtrack : armIsa.Hints := _decH #[
  "Y13C021C041C0B1F1113101C0G07071C0G040204160606044604460446041C06020G160606041C0G1C0G04",
  "0204110101044104410441041C01020G110101041C0G1CH0000000124E5D0200026K3GF4E5DM0R70600017",
  "I1GF4E5DM0R7K31C701007I1GF4E5DM0R7K31C701038I1GF4E5DM0R7K3X2C0800018I1GF4E5DM0R7K3X2C0",
  "800018I1GF4E5DM0R7K3X2C0800018I1GF4E5DM0R7K3X2C0800038I1GF4E5DM0R7K3XUC0800035K3GF4E5D",
  "M01C501005K3GF4E5DM01C501036K3GF4E5DM0YCC0600016K3GF4E5DM0YCC0600016K3GF4E5DM0YCC06000",
  "16K3GF4E5DM0YCC0600036K3GF4E5DM0Z8C060002bQ4318309042902110eWeWWXXvXvXvWWWWeXWWWadadad",
  "aWWWXXgqeH0eYWeWeWeWeWeWXYXWeXWXWXWXWXWWaeWWWW00aXWbWaWaWaWaWqnWmaWqWmWmWmWmYoaWWXY40a",
  "WmWmWmWmWmWWWWWmYWYWYWYWYWWWeWWW00X//pz/m/t/t/t/t+Yz+lt+Z+/+/+/+/uhtd/zxNiYWlWeWeWeWeX",
  "zYXmeXyXWXWXWXWdqeuWYa80020"]
@[expose] def ext_full_backtrack : List (SigEntry × Nat) :=
  [(("full_backtrack_raw_m5", [i64, i64], []), 64)]

@[expose] def hint_full_backtrack_ac_fid : armIsa.Hints := _decH #[
  "a13D021E0B1E040D1E0P1F1113101E0G0E0E1D0G040204160606044604460446041C06020G160606041C0G",
  "1D0G040204110101044104410441041C01020G110101041C0G0E0B1F1113101E0G0E0E1C0G040204160606",
  "044604460446041C06020G160606041C0G1C0G040204110101044104410441041C01020G110101041C0G0P",
  "1EX10000000124I570200036O3KF4I57Q0VE0600017M1KF4I57Q0VEO31C701007M1KF4I57Q0VEO31C70103",
  "8M1KF4I57Q0VEO3X6C0800018M1KF4I57Q0VEO3X6C0800018M1KF4I57Q0VEO3X6C0800018M1KF4I57Q0VEO",
  "3X6C0800038M1KF4I57Q0VEO3Y2C0800035O3KF4I57Q01C501005O3KF4I57Q01C501036O3KF4I57Q0YGC06",
  "00016O3KF4I57Q0YGC0600016O3KF4I57Q0YGC0600016O3KF4I57Q0YGC0600036O3KF4I57Q0ZCC06000234",
  "I57FD0300017ZR3ZNF4I57FDZT0a2E0700018ZP1ZNF4I57FDZT0a2EZR31C801008ZP1ZNF4I57FDZT0a2EZR",
  "31C801039ZP1ZNF4I57FDZT0a2EZR3a9C0900019ZP1ZNF4I57FDZT0a2EZR3a9C0900019ZP1ZNF4I57FDZT0",
  "a2EZR3a9C0900019ZP1ZNF4I57FDZT0a2EZR3a9C0900039ZP1ZNF4I57FDZT0a2EZR3b5C0900036ZR3ZNF4I",
  "57FDZT01C601006ZR3ZNF4I57FDZT01C601037ZR3ZNF4I57FDZT0bJC0700017ZR3ZNF4I57FDZT0bJC07000",
  "17ZR3ZNF4I57FDZT0bJC0700017ZR3ZNF4I57FDZT0bJC0700037ZR3ZNF4I57FDZT0cFC07000A040A1029bS",
  "430A311L42A0211342A0211442A0211042A0211042A0211aC42A0211A2319022910YWWXWWWadadadaWWWXW",
  "aWWWmymymymWWWabgmWXWWWadadadaWWWXWaWWWmymymymWWWabgnWmH0XXWeXWXWXWXWXWWWWaXWaWaWaWaWa",
  "WWWWWWWXWeXWXWXWXWXWWaeaXWaWaWaWaWaWWnWWWWaa00mmaWqWmWmWmWmYoaYWmYmYWYWYWYWgemWWaWmaWq",
  "WmWmWmWmYoaYWmYmYWYWYWYWgemWWaYY40mYWYWYWYWYWWWWWYWeWeWeWeWeWWXWWWWWWmYWYWYWYWYWWWWWYW",
  "eWeWeWeWeWWXWWWWW00l/++lt+Z+/+/+/+/uhtv+/ulx/x/x/x/Xky//t+lt+Z+/+/+/+/uhtv+/ulx/x/x/x/",
  "Xky//nxxNXXmeXyXWXWXWXWdqecXWdmaWaWaWaW+nZWWeXmeXyXWXWXWXWdqecXWdmaWaWaWaW+nZWWkaa8002",
  "12"]
@[expose] def ext_full_backtrack_ac_fid : List (SigEntry × Nat) :=
  [(("full_backtrack_raw_m5", [i64, i64], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_full_assign_lvl, hint_full_assign,
    hint_full_save_target_best, hint_full_backtrack_raw_m5, hint_full_backtrack,
    hint_full_backtrack_ac_fid]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack
