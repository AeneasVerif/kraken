module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X9))]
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
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 1 .w64), (.slot 0 .w64)]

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

@[expose] def hint_kissat_assign_at_level : armIsa.Hints := _decH #[
  "X4400011021113021123041516171819130A4114110401110B2401012B3C0C1C0C2C0C2D0D400000003B4E",
  "5DV8X1990X33T76C7FR6P50Bi2002A4E5DV8X1990X33T76C7FR60Ai200154E5DV8X19900520000iiageucY",
  "Wesurgnqg40mYYWWWWWWW00YWWeXXWWWWaXWG0aWWWWWWWWWYeWWWmW10d/////x/llzz////tz+V00000"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_assign : armIsa.Hints := _decH #[
  "X5510F0F10021013021023041516171819130A4014100400100B2400002B3C0C1C0C2C0C2D0D400000003B",
  "4E5DX18X39BFX53V76C91T6R50Bi2002A4E5DX18X39BFX53V76C91T60Ai200154E5DX18X39BF0520000ZZX",
  "YocXmmYbsbgqjYn30aWmmWWWWWWW00mWYWeeWWWXWea00XWWWWWWWWWWoWWWaWW80X/////+/xx/ll///z/ltV",
  "00000"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) := []

@[expose] def hint_kissat_update_target_and_best_phases : armIsa.Hints := _decH #[
  "Y22D041D0B1C1113101D0G07071D0G0402041F0F0604460446044F041D0F020G1F0F0F040D0G1D0G1D0G04",
  "02041D0D0F044F044F044D041E0D020G1D0D0D040E0G1E0GF000000025G3CCI0N74E0500016I0N74EE1CCG",
  "31D601006E1CCI0N74EG31D601038E1CCI0N74EG3UDX0F0800018E1CCI0N74EG3UDX0F0800018E1CCI0N74",
  "EG3UDX0F0800017E1CCI0N74EG3UD07000600000013I0G3CC1E301003G3CCI01E301035G3CCI0YAEYCD050",
  "0015G3CCI0YAEYCD0500015G3CCI0YAEYCD0500014G3CCI0YAE0400001J6YWWWWmymymymWWWaXWWWWekeke",
  "keWWWYYreH0XWeWaWaWaWaWaWWnWmaWYWYWYWYWYWWemWWW00mamYmYWYWYWYWgemeYeXeXWXWXWXWbaeWWY40",
  "YWeWeWeWeWeWWWWWXWaWaWaWaWaWWWmWW00Z+lo/ulx/x/x/x/Xk/dvlydz/z/z/z/mtkl/xN00000"]
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : armIsa.Hints := _decH #[
  "YK3D021H1I1J1K1L1M1N1D1O1P1C191A3D0D0Q0D4R0G7F0C0C0G2101023F030C0G2F6F140F0S1D0D0Q090A",
  "0002010D1F040F02000F3D0206050T1F0F00020G20042U04110130000702270V54880G5F000B1C0Q1D0Q90",
  "000000145X04EX9DUC49A0340400EILGK5X0CIQO4EUX1SPKMXERMNEJAHX9X259A038E0501FILGK5X0CIQO4",
  "EUX1SPKMXERMNEJAHX9X2XK849A03F0400LXG9XHAXJ3ILGK5X0CIQO4EUX1SPKMXERMNEJAHX9X2XK8XOCXI0",
  "XNF0LXeWW000BNXG9XHAYKSXJ3ILGK5X0CIQO4EUX1SPKMXERMNEJAHX9X2XK8ZC5Y5CXOCZB61FNYWWW0110P",
  "XG9XHAYKSXJ3ILGK5X0CIQO4EUX1SPKMXERMNEJAHX9X2XK8ZC5Y5CXOCZB6ZQUZDT1FPYWWW011545X04EaT3",
  "X9D04000135X04EaT303000402001XA231212301aF22101YP51maWYWWXuXtZWyWuuXWZmWmWabhiuWsXmcXy",
  "dgrgrgH0XWYWeWWWeWWWWWWWWWWWWWWWWWWYWWmaWWWWWWWWW00YWmXWaWWWaWeeWYYYmXWWoXWWWWWXWWeYWa",
  "WWWWWWW40uWpXWjWeeWWXmWWWWmWaeWYaWYWWZWWWWW00/x+/z/p///t/ll/xxu/z/+xzv+l//z//lx/tz////",
  "//N0002B34567089ABC"]
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack : armIsa.Hints := _decH #[
  "Y53C021C041C0B1F1316111C0G08081C0G040204100007044704470440041C00020G100000040C0G1C0G1C",
  "0G040204100003044304430440041C00020G100000040C0G1C0G1CF0000000124E5D0200026K6GF4E5DM1R",
  "806000174E5DM1R8I3GFK61C701007I3GF4E5DM1R8K61C701039I3GF4E5DM1R8K6X2CX400900019I3GF4E5",
  "DM1R8K6X2CX400900019I3GF4E5DM1R8K6X2CX400900018I3GF4E5DM1R8K6X2C08000754E5DM1K6GF1C501",
  "005K6GF4E5DM11C501037K6GF4E5DM1YECYG00700017K6GF4E5DM1YECYG00700017K6GF4E5DM1YECYG0070",
  "0016K6GF4E5DM1YEC060002c0431230D042D02111N6mXWWWWekekekeWWWYWmWWWadadadaWWWXXgqeH0maWY",
  "WYWYWYWYWWemeYWXWXWXWXWXWWaeWWWW00eYeXeXWXWXWXWbaeaXaWqWmWmWmWmYoaWWXY40XWaWaWaWaWaWWW",
  "WWWmYWYWYWYWYWWWeWWW00Z//dvlydz/z/z/z/mtlpyt+Z+/+/+/+/uhtd/zxN00020"]
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 112)]

@[expose] def hint_kissat_backtrack_after_conflict : armIsa.Hints := _decH #[
  "a53D021E0B1E040D1E0Q1F1316111E0G0E0E1D0G0402100007044704470440041C00020G100000040C0G1C",
  "0G1D0G0402100003044304430440041C00020G100000040C0G1C0G0E0B1F1316111E0G0E0E1C0G04021000",
  "07044704470440041C00020G100000040C0G1C0G1C0G0402100003044304430440041C00020G100000040C",
  "0G1C0G0Q1ET0000000124K580200036O6KF4K58Q1VE0600017Q14K58VEM3KFO61C701007M3KFQ14K58VEO6",
  "1C701029M3KFQ14K58VEO6X5CX700900019M3KFQ14K58VEO6X5CX700900019M3KFQ14K58VEO6X5CX700900",
  "018M3KFQ14K58VEO6X5C08000754K58Q1O6KF1C501005O6KF4K58Q11C501027O6KF4K58Q1YGCYI00700017",
  "O6KF4K58Q1YGCYI00700017O6KF4K58Q1YGCYI00700016O6KF4K58Q1YGC06000634K58FD0300017ZT6ZPF4",
  "K58FDZV1a4E0700018ZV14K58FDa4EZR3ZPFZT61C801008ZR3ZPFZV14K58FDa4EZT61C80102AZR3ZPFZV14",
  "K58FDa4EZT6aACaC00A0001AZR3ZPFZV14K58FDa4EZT6aACaC00A0001AZR3ZPFZV14K58FDa4EZT6aACaC00",
  "A00019ZR3ZPFZV14K58FDa4EZT6aAC09000764K58FDZV1ZT6ZPF1C601006ZT6ZPF4K58FDZV11C601028ZT6",
  "ZPF4K58FDZV1bLCbN00800018ZT6ZPF4K58FDZV1bLCbN00800018ZT6ZPF4K58FDZV1bLCbN00800017ZT6ZP",
  "F4K58FDZV1bLC070009040E103DbS430E311L42E0211342E0211242E0211042E0211aF42E0211A231D022D",
  "12U6bE6YWWYWWWWmymymymWWXWeWWWYZoZoZoWWWabgmWYWWWWmymymymWWXWeWWWYZoZoZoWWWabgnWmH0XXW",
  "eWaWaWaWaWaWWWaXWWmWmWmWmWmWWWWWWXWeWaWaWaWaWaWaeaXWWmWmWmWmWmWnWWWWaa00mmamYmYWYWYWYW",
  "oaYWoWgWeWeWeWeYemWWaWmamYmYWYWYWYWoaYWoWgWeWeWeWeYemWWaYY40YWeWeWeWeWeWWWWWeXWXWXWXWX",
  "WWXWWWWWWYWeWeWeWeWeWWWWWeXWXWXWXWXWWXWWWWW00l/++lo/ulx/x/x/x+htv+h/X/l/l/l/lvky//t+lo",
  "/ulx/x/x/x+htv+h/X/l/l/l/lvky//nxxN000213"]
@[expose] def ext_kissat_backtrack_after_conflict : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 112)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_assign_at_level, hint_kissat_assign,
    hint_kissat_update_target_and_best_phases, hint_kissat_backtrack_without_updating_phases,
    hint_kissat_backtrack, hint_kissat_backtrack_after_conflict]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack
