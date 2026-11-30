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
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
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
  "fV500102030415160507041408092A0971140904040855054B054B054B090508075509070319090A031404",
  "08141C0D12050B0215050B021E1F1B0E0E05053G0G050D0C0859040E082E013E010G130803010C085G0523",
  "090903140408141C0D12050B0215050B021E1F1B0E0E05053G0G050D0C0859040E082E013E010G13080301",
  "0C085G052303130313010A0A1303081H190303030B0B3505020314070F0B0907030813037304080733070F",
  "1303690909030A0A0316060816140D12050B0215050B021C151F0C0C0B0B3H0H0B0D040D29060C082C010H",
  "160D0601040D2H0B130316060816190D12040502140405021F141H0F0F05053B0B050D090D29060F082F01",
  "0B160D0601090D2B052603090A0A34041D03043303091D0903160606061303081B19030303050534040103",
  "1A070H05090703081303730A080733070H1606X500160010244I90537H16441024X364I907H0400006X364",
  "I9053X947H19681006X364I9053X947H19681045X364I907HYJA05G0002X3J4I0200017X364I907HYJAYF3",
  "YI907ZG002AX364I907HYJAYK3YI9YF3YSCYQ40AcG000AX364I907HYJAYK3YI9YF3YSCYQ40AcG006EX364I",
  "907HYJAZN5ZBFYK3ZLGZDBYI9YF3YSCYQ40EZeG0073X364I7H0300003X364I900300017X364I7H90aU3b09",
  "YJA07ZG002AX364I7Hb13YJAb09b7490aU3b9C0AfG000AX364I7Hb13YJAb09b7490aU3b9C0AfG006EX364I",
  "7Hc45bOFb13c2GYJAbQBb0990aU3b9Cb740EYs00071X360100055X364IdQHdKAeCF0500007X364IdQHdKAe",
  "CFe65eE913701007X364IdQHdKAeCFe65eE91B7010544IfKAfKJ90046000000000164IfKAfKJ90fI3fH906",
  "XM00294IfKAfKJ90fL3fH9fR6fI3fT409b600094IfKAfKJ90fL3fH9fR6fI3fT409b6006D4IfKAfKJ90gOBg",
  "C5fL3gMHfH9gEFfI3fT4fR60DXi600624I9002000024I9002000154I90hJ3fKAfKJ05S00284I90hK3fKAfK",
  "JhQ6hJ3hS908YO00084I90hK3fKAfKJhQ6hJ3hS908YO006C4I90iN5iB4hK3iLBfKAfKJiDHhJ3hS9hQ60Ct0",
  "006000000344IkLBkF6l7H04000064IkLBkF6l7Hl14l99136010064IkLBkF6l7Hl14l99156010R04001023",
  "ZE63033203110204316230202211F63033203110204316230202211YJ63033203110204316230202211I43",
  "03320020430223004230202F4303320020430223004230202YJ4303320020430223004230202ZF2230A230",
  "1E2210I2210Y622100eWuWbgrWWWaZmbXWeeyayYWWuWWeXmWcWZmgWWmWWbXWWZWWXWcWWuWkXeWYWWWqaWmo",
  "faeWuWbgrWWWaZmbXWXYYWWkuWWeWycWWzmWyYmWaWWXeeYWXxWWXWZmuWZsWZmgWWmWWbXXWZuWZu+dnyWedk",
  "caXe10eWmWWWWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWeWmWWWWXWW",
  "WWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWYWWmWWWWWWWWWWWWWW00aWgWWWW",
  "emmmWWeWWWWWWWWWXYXWaYWWfWWWWeXXWmeWWWaeaWmeWXaWWWXWaaYXWWWWWWWaWgWWWWemmmWWeWaWWWWWXY",
  "XWYWmeWWYeWWWYWeeaYWWWWWaeaWeYXWWWfWWWWeXXWmeWXWWgWWWWWWeYWWWWeWK0eXWWWaaaWXnWaWWWiWiW",
  "WWemWWWnWYafnWWWWWWWaWWXYWWWYaWencaWWWWWWWmWWWWWWWeXWWWaaaWXnWaWWWWWWcemWWWiYaWinYieWW",
  "WWWWXWWWWvYWWWXmemXoafnWWWWWWWaWWWeXWiZWuaZWZcYWaY00l//p/X////c+c///l/+//l////yxz/tv//",
  "a////lzz+/l///plt+/d/yp///z/ttxz///////p/X////c+c///l/t/////yxz/x+/d//vd///x/lltx/////",
  "plt/lxy///a////lzz+/l/y//X//////lx//+/Xk70003252"]
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_new_binary_clause_impl : armIsa.Hints := _decH #[
  "cF450A0C0K0F0K0H011A140L1B0L0M0M1M010M14154A4B0K0B0H0B0A0A0A0A0A3B0B0B07341D0A0704010A",
  "0704040A0A1A1H0D12050B0215050B021N151E0N0N0B0B3G0G0B0D0H0D240A0N082N010G140D04010H0D2G",
  "0B140408141C0D12050B0215050B021E1B1H0E0E05053G0G050D0C0D2A040E082E010G1A0D0A010C0D2G05",
  "3A04053B0B1D030B33031D09031303290908151B080D151B1H1F1G140C4A1D1A0D0A1A012D0A0A4A0A1A0A",
  "2A092303030308141508040D1E151B1C1G144A1D1A0D0A1A012D0A0A4A0A1A0A2A032303N001600105A46H",
  "AEHCF856953ACJ4MB0Ax4002646HAEHCF856906X400354669CFAC5305I0008465369XQBXEHX15CFAC1A8M1",
  "055466953CFYBO05M00014J01000064669YBOCF53Y9406XM00294669YBOCFACY94YDA53YFH09b600094669",
  "YBOCFACY94YDA53YFH09b6006D4669YBOCFZABYU5ACZ8GY94Z0E53YFHYDA0DXi6006346695303600014J01",
  "00014466953YBO04E0027466953CFYBOa94aBC07M0007466953CFYBOa94aBC07M006B466953b65aQBCFb4G",
  "YBOaSHaBCa940Bc6006000000394653dDFdFGcU9dH4dBHd9Bd7509200284653dDFdFGcU9dH4dBHd9B08200",
  "1000000394669f8CfAGeO3fC4f6Bf45f2E09200284669f8CfAGeO3fC4f6Bf4508200OYV234148303316324",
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
  "X7390D09091A08142A0L0M151B081D1G151B1H1F1A0C441D140D0414012D040444041A0A2A092303500160",
  "010024653022004000000294653X3HX5FA9X7AX1BV5TG09200284653X3HX5FA9X7AX1BV508200254303314",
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
