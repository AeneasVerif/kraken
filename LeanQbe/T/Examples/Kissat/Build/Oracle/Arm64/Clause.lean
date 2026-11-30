module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X4))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 0 .w64), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.slot 4 .w64)]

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

@[expose] def hint_kissat_new_clause : armIsa.Hints := _decH #[
  "g0500102030415160507041408092A097114090404080B55054C054C054C090508075509070319090A0314",
  "0408141D0B12050C0215050C021E1F1C0E0E05053G0G050B0D0859040E082E013E010G130803010D085G05",
  "23090903140408141D0B12050C0215050C021E1F1C0E0E05053G0G050B0D0859040E082E013E010G130803",
  "010D085G052303130313010A0A1303081H190303030C0C3505020314070F0C0C0309081303730408073307",
  "0F1303690909030A0A0316060816140B12050C0215050C021D151F0D0D0C0C3H0H0C0B040B29060D082D01",
  "0H160B0601040B2H0C130316060816190B12040502140405021F141H0F0F05053C0C050B090B29060F082F",
  "010C160B0601090B2C052603090A0A34041B03043303091B0903160606061303081C190303030505340401",
  "031A070H05050309081303730A080733070H1606X500160010244I90537H16441024X364I907H0400006X3",
  "64I9053X947H19681006X364I9053X947H19681055X364I907HYKA05G0002X3J4I0200017X364I907HYKAY",
  "G3YJ907ZG002AX364I907HYKAYL3YJ9YG3YTDYR40AcG000AX364I907HYKAYL3YJ9YG3YTDYR40AcG006EX36",
  "4I907HYKAZO5ZCFYL3ZMGZECYJ9YG3YTDYR40EZeG0073X364I7H0300003X364I900300017X364I7H90aV3b",
  "19YKA07ZG002AX364I7Hb23YKAb19b8490aV3bAD0AfG000AX364I7Hb23YKAb19b8490aV3bAD0AfG006EX36",
  "4I7Hc55bPFb23c3GYKAbRCb1990aV3bADb840EYs00071X360100055X364IdRHdLAeDF0500007X364IdRHdL",
  "AeDFe75eFC13701007X364IdRHdLAeDFe75eFC197010644IfLAfLJ90046000000000164IfLAfLJ90fJ3fI9",
  "06XM00294IfLAfLJ90fM3fI9fS6fJ3fU409b600094IfLAfLJ90fM3fI9fS6fJ3fU409b6006D4IfLAfLJ90gP",
  "CgD5fM3gNHfI9gFFfJ3fU4fS60DXi600624I9002000024I9002000154I90hK3fLAfLJ05S00284I90hL3fLA",
  "fLJhR6hK3hT908YO00084I90hL3fLAfLJhR6hK3hT908YO006C4I90iO5iC4hL3iMCfLAfLJiEHhK3hT9hR60C",
  "t0006000000344IkMCkG6l8H04000064IkMCkG6l8Hl24lA5136010064IkMCkG6l8Hl24lA5196010R040010",
  "23ZH63033203110204316230202211F63033203110204316230202211YJ63033203110204316230202211I",
  "4303320020430223004230202F4303320020430223004230202YJ4303320020430223004230202ZH2230A2",
  "301E2210I2210Y622100XWZWWrgqWWWaZmbXWeeyayYWWuWWeXmWcWZmgWWmWWbXWWZWWXWcWWuWkXeWYWWWqa",
  "WmofaeWuWbgrWWWXWyXeeWemmWZsWWYWdXmWdiWdWqWXWWWgYWmWkuWWeWycWWzmWyYmWaWWXeeeW+WW+dnylW",
  "WedkcaXe10XWYWWWWWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWeWmWW",
  "WWWeWWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWaWWmWaWWWWWWWWWWWWWWW00m",
  "XeWWWWeWmmWWeWWWWWWWWWXYXWaYWWfWWWWeXXWmeWWWaeaWmeWXaWWWXWaaYXWWWWWWWaWgWWWWYWaaWWYWXW",
  "WWWWWemeWmaYWWWoWWWWmYYXWmWWWWXYXWYWmeWWYeWWWYWeeaYWWeWYmWWWWWXeYWWWWeWK0XWaWWWmaaWXnW",
  "aWWWiWiWWWemWWWnWYafnWWWWWWWaWWXYWWWYaWencaWWWWWWWmWWWWWWWeXWWWaXXWWieXWWWWWWXoaWWWZWn",
  "WZaepYWWWWWWWeWWWcemWWWiYaWinYieWWWWWWXWWWYWeZWucXWZWZcYWaY00X//+lyd////d+c///l/+//l//",
  "//yxz/tv//a////lzz+/l///plt+/d/yp///z/ttxz///////p/X////v/nt//x/z//////c/l+/tv//+f///+",
  "/xxz+/////yxz/x+/d//vd///x/lltx//d/ul/////ylx//+/Xk70003252"]
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_new_binary_clause_impl : armIsa.Hints := _decH #[
  "cF450A0D0K0F0K0H011A140L1C0L0M0M1M010M14154A4C0K0C0H0C0A0A0A0A0A3C0C0C07341B0A0704010A",
  "0704040A0A1A1H0B12050C0215050C021N151E0N0N0C0C3G0G0C0B0H0B240A0N082N010G140B04010H0B2G",
  "0C140408141D0B12050C0215050C021E1C1H0E0E05053G0G050B0D0B2A040E082E010G1A0B0A010D0B2G05",
  "3A04053C0C1B030C33031B09031303290908151C080B151C1H1F1G140D4A1B1A0B0A1A012B0A0A4A0A1A0A",
  "2A092303030308141508040B1E151C1D1G144A1B1A0B0A1A012B0A0A4A0A1A0A2A032303N001600105A46H",
  "AEHCF856953ADJ4MC0Ax4002646HAEHCF856906X400354669CFAD5305I0008465369XQCXEHX15CFAD1A8M1",
  "055466953CFYBO05M00014J01000064669YBOCF53Y9406XM00294669YBOCFADY94YDA53YFH09b600094669",
  "YBOCFADY94YDA53YFH09b6006D4669YBOCFZACYU5ADZ8GY94Z0E53YFHYDA0DXi6006346695303600014J01",
  "00014466953YBO04E0027466953CFYBOa94aBD07M0007466953CFYBOa94aBD07M006B466953b65aQCCFb4G",
  "YBOaSHaBDa940Bc6006000000394653dDFdFGcU9dH4dBHd9Cd7509200284653dDFdFGcU9dH4dBHd9C08200",
  "1000000394669f8DfAGeO3fC4f6Cf45f2E09200284669f8DfAGeO3fC4f6Cf4508200OYV234148303316324",
  "3370208318230261242273F83033163243370208318230261242273Y383033163243370208318230261242",
  "273A63033163240201316230261242F63033163240201316230261242O2214G2214J221456303316324020",
  "1316230261242X12230222300iiermiaWnjorgWqWWZZYbiZXWahigrebWfXXdXdYeWcWWYWiWXmWyYmWaWWXe",
  "WWiWWaWuWZWXubWWeWWYmWWWhWdWW++qWeWeqW10XWaaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWaWWWWWWWWWWWWWWWWWXWWWYWeWWWWWWWWWYeWWW00mYYWWWWoXWWWWWWWWaWmmWWWYmeWWWWWWWWW",
  "WemeXWmWYeWWWYWeeaYWWWnWmYXWWamWWWaWmmeWXaamYWWWWWXgXbYXaG0aWWWWWWWWamWWWWeWXWWWWWWWWX",
  "aWWWWYWWWZWZWWWYaWWWaeWnYieWWWWWWXWWaeWWWemXYaumWWWWWWWWWWXWpYmkkWWWWWWW00l//////++/xx",
  "///+xz///////tt++////w/l//x/x/////c/lz+l/vd///x/lltx//+j+/xy//ol///t++/l/ypo/x//p//zhz",
  "rxyWV00050"]
@[expose] def ext_kissat_new_binary_clause_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_new_binary_clause : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_new_binary_clause : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192)]

@[expose] def hint_kissat_assign_unit : armIsa.Hints := _decH #[
  "X7390B09091A08142A0L0M151C081B1G151C1H1F1A0D441B140B0414012B040444041A0A2A092303500160",
  "010024653022004000000294653X3HX5FA9X7AX1CV5TG09200284653X3HX5FA9X7AX1CV508200254303314",
  "042302410eWuunhWueXYxYrgeqZem10YWeeWWWWWWWWW80XWaaWWWWoXeYW40eWWWWWWWWfWWWWWWWa00l////",
  "//zz/tt///+xylx/N00020"]
@[expose] def ext_kissat_assign_unit : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_new_clause,
    hint_kissat_new_binary_clause_impl, hint_kissat_new_binary_clause, hint_kissat_assign_unit]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_backtrack", [i64, i64], []), 144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause
