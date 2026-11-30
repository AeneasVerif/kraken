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
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 0 .w64), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.lt), (.slot 4 .w64)]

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
  "g55001020304151605070414080905050A0971140904040855054B054B054B090508075509070319090A03",
  "140408141C0D12050B0215050B021E1F1B0E0E05053G0G050D0C0859040H080H0H0I013I010G130803010C",
  "085G0523090903140408141H0D12050B0215050B021B1E1F0B0B05053C0C050D0H0859040G080G0G0I013I",
  "010C130803010H085C052303130313010A0A1303081J130E0E0E0B0B3505020914070F0B0B070308130373",
  "04080733070F1303690909030A0A0316060816150D12040B0214040B02141B1F04040J0J3E0E0J0D050D29",
  "060H082H010E160D0601050D2E0J130316060816140D120905021909050219151E09090B0B3J0J0B0D040D",
  "2A060F082F010J160D0601040D2J0B2603090A0A34041D03043303091D0903160606061303081B130J0J0J",
  "0505340401091A070E05050703081303730A080733070E1606X500160010244K90537J16441024X364K907",
  "J0400006X364K9053X947J19681006X364K9053X947J19681045X364K907JYJA05G0002X3L4K0200017X36",
  "4K907JYJAYF3YI907ZG002AX364K907JYJAYK3YI9YF3YSCYQ40AcG000AX364K907JYJAYK3YI9YF3YSCYQ40",
  "AcG006FX364K907JYJAZN5ZFEZBFYK3ZLGZDBYI9YF3YSCYQ40FcmG0073X364K7J0300003X364K900300017",
  "X364K7J90aU3b09YJA07ZG002AX364K7Jb13YJAb09b7490aU3b9H0AfG000AX364K7Jb13YJAb09b7490aU3b",
  "9H0AfG006FX364K7Jc45bSBbOEb13c2CYJAbQFb0990aU3b9Hb740Fbi00071X360100056X364KdVEdQJdKAe",
  "CF0600008X364KdVEdQJdKAeCFe65eEB13801008X364KdVEdQJdKAeCFe65eEB198010544KfKAfKL9004600",
  "0000000164KfKAfKL90fI3fH906XM00294KfKAfKL90fL3fH9fR6fI3fT509b600094KfKAfKL90fL3fH9fR6f",
  "I3fT509b6006E4KfKAfKL90gOJgG4gCBfL3gMEfH9gEFfI3fT5fR60EYu600624K9002000024K9002000154K",
  "90hJ3fKAfKL05S00284K90hK3fKAfKLhQ6hJ3hS408YO00084K90hK3fKAfKLhQ6hJ3hS408YO006D4K90iNBi",
  "F9iB5hK3iLJfKAfKLiDEhJ3hS4hQ60DXk0006000000354KkQJkLBkF6l7E05000074KkQJkLBkF6l7El14l95",
  "137010074KkQJkLBkF6l7El14l95197010R04001023ZE63033203110204316230202211F63033203110204",
  "316230202211YJ63033203110204316230202211I4303320020430223004230202F4303320020430223004",
  "230202YJ4303320020430223004230202ZF2230A2301E2210I2210Y622100eWuWbgrWWWaZmbXWeeyayYWWu",
  "WWeXmWcWZmgWWmWWbXWWZWWXWcWWuWkXeWYWWWqaWmofaeWuWbgrWWWaZmbXWXYYWWkuWWeWyWWWzmWyYmWaWW",
  "XeeYWXxWWXWZmWWZsWZmgWWmWWbXXWZuWZu+dnyWedkWaXe10eWmWWWWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WYWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWeWmWWWWXWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWmWYWWmWWWWWWWWWWWWWW00aWgWWWWemmmWWeWWWWWWWWWXYXWaYWWfWWWWeXXWmeWWWaeaWm",
  "eWXaWWWXWaaYXWWWWWWWaWgWWWWemmmWWeWaWWWWWXYXWYWmeWWYeWWWYWeeaYWWWWWaeaWeYXWWWfWWWWeXXW",
  "meWXWWgWWWWWWeYWWWWeWK0eXWWWaaaWXnWaWWWiWiWWWemWWWnWYafnWWWWWWWaWWXYWWWYaWencaWWWWWWWm",
  "WWWWWWWeXWWWaaaWXnWaWWWWWWcemWWWiYaWinYieWWWWWWXWWWWvYWWWXmemXoafnWWWWWWWaWWWeXWiZWuaZ",
  "WZcYWaY00l//p/X////c+c///l/+//l////yxz/tv//a////lzz+/l///plt+/d/yp///z/ttxz///////p/X/",
  "///c+c///l/t/////yxz/x+/d//vd///x/lltx/////plt/lxy///a////lzz+/l/y//X//////lx//+/Xk700",
  "03252"]
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_new_binary_clause_impl : armIsa.Hints := _decH #[
  "cF450A0F0M0E0M0J011A140N1B0N0O0O1O010O14154A4B0M0B0J0B0A0A0A0A0A3B0B0B07341D0A0704010A",
  "0704040A0A1A1H0D12050B0215050B02151B1G05050J0J3C0C0J0D0H0D240A0I082I010C140D04010H0D2C",
  "0J140408141H0D12050B0215050B021B1J1F0B0B05053C0C050D0H0D2A040G082G010C1A0D0A010H0D2C05",
  "3A04053B0B1D030B33031D09031303290908151B080D151B1J1E1H140F4A1D1A0D0A1A012D0A0A4A0A1A0A",
  "2A092303030308141508040D1C151B1F1H144A1D1A0D0A1A012D0A0A4A0A1A0A2A032303N001600105A46H",
  "AEJCE856953AFJ4MB0Ax4002646HAEJCE856906X400354669CEAF5305I0008465369XQBXEJX15CEAF1A8M1",
  "055466953CEYBP05M00014L01000064669YBPCE53Y9406XM00294669YBPCEAFY94YDA53YFH09b600094669",
  "YBPCEAFY94YDA53YFH09b6006E4669YBPCEZAJZ25YUBAFZ8CY94Z0G53YFHYDA0EYu6006346695303600014",
  "L0100014466953YBP04E0027466953CEYBPa94aBH07M0007466953CEYBPa94aBH07M006C466953b65aUBaQ",
  "JCEb4CYBPaSFaBHa940Ci6006000000394653dDEdFHcU9dH4dBJd9Bd7509200284653dDEdFHcU9dH4dBJd9",
  "B082001000000394669f8FfAHeO3fC4f6Bf45f2C09200284669f8FfAHeO3fC4f6Bf4508200OYV234148303",
  "3163243370208318230261242273F83033163243370208318230261242273Y383033163243370208318230",
  "261242273A63033163240201316230261242F63033163240201316230261242O2214G2214J221456303316",
  "3240201316230261242X12230222300iiermiaWnjorgWqWWZZYbiZXWahigrebWfXXdXdYeWcWWYWiWXmWyYm",
  "WaWWXeWWiWWaWuWZWXubWWeWWYmWWWhWdWW++qWeWeqW10XWaaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWaWWWWWWWWWWWWWWWWWXWWWYWeWWWWWWWWWYeWWW00mYYWWWWoXWWWWWWWWaWmmWWWYmeWWW",
  "WWWWWWWemeXWmWYeWWWYWeeaYWWWnWmYXWWamWWWaWmmeWXaamYWWWWWXgXbYXaG0aWWWWWWWWamWWWWeWXWWW",
  "WWWWWXaWWWWYWWWZWZWWWYaWWWaeWnYieWWWWWWXWWaeWWWemXYaumWWWWWWWWWWXWpYmkkWWWWWWW00l/////",
  "/++/xx///+xz///////tt++////w/l//x/x/////c/lz+l/vd///x/lltx//+j+/xy//ol///t++/l/ypo/x//",
  "p//zhzrxyWV00050"]
@[expose] def ext_kissat_new_binary_clause_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_new_binary_clause : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_new_binary_clause : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192)]

@[expose] def hint_kissat_assign_unit : armIsa.Hints := _decH #[
  "X7390D09091A08142A0N0O151B081D1H151B1J1E1A0F441D140D0414012D040444041A0A2A092303500160",
  "010024653022004000000294653X3JX5EA9X7AX1BV5TH09200284653X3JX5EA9X7AX1BV508200254303314",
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
