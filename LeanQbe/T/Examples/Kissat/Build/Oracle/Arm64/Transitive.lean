module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X27))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X27)))]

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

@[expose] def hint_kissat_transitive_reduce_literal : armIsa.Hints := _decH #[
  "c7400112031415161707020202080839090A02095B5C2D032E1A0E0E0F0G12030D0H22420I032J0K0J0J02",
  "02020L0L3M0M0M0D0C4N0A1A0A0A0O0C0O0P1302020A0P0N0A0N0C0C120Q0A0C020D0I0C022222020C0O0N",
  "130P0P0A0D0C0O0C0O0I1N2O2O2O0I02020G0K0N0202020O0O32020A0D0C3M0H130C0O0O0C0M0A0C1M0J0G",
  "6H3H3H3H0O0H0G0C6H0O0C320202020O12020E32020R02021S0C0S0C0S0C0S0C0S0C230C420A130N0C720O",
  "0S0C2O0S0C0S0C120N0G1202720O0G0C320C0909091202120F021202M001T001026Q8X29G54T51E42LR6G2",
  "00DQ8X29G54T51E46UX1VI68091L7X8B2RSDaaG206IXPE4TXFRY0H80I6Q8X296UX1V9151L7G5XGSXOEX8BE",
  "44LDKMIZYm0400LXPE4TXFRY7MY0H80I6Q8X296UX1V9151L7G5Y4LXGSXOEX8BE4Y5D0LibW0004MYEKE4I64",
  "TYRMYLL6UXGS51YFJG5Y0H80L7XOEXPEXFRQ8X29X1V91X8B2DOMYmmu0203PYEKXPE4TXFRY0H80I6Q8X296U",
  "X1V9151L7G5XGSXOEX8BE4YRMYLLYFJZ2NYUDYVO0PccbW000FJQ8X29G54T516UX1VI68091L7E4Y4LXGSXFR",
  "XOEX8BXPEY7M0JZWYG000KXPE4TXFRY7MY0H80I6Q8X296UX1V9151L7G5Y4LXGSXOEX8BE41OKibW0102FQ8X",
  "29G54T51E46UX1VI68091L7X8BY4LXGS1RFaaG101HQ8X29G54T516UX1VI68091L7E4Y4LXGSXFRXOEX8B0HZ",
  "WYG002MQ8X296U4TX1VI6809151L7G5Y4LXGSXFRXOEX8Bb5KXPEbG2b6NbIDE41HMXmeG100MQ8X296U4TX1V",
  "I6809151L7G5Y4LXGSXFRXOEX8Bb5KXPEbG2b6NbIDE41OMXmeG105MQ8X29G54T516UX1VI68091L7E4Y4LXG",
  "SXFRXOEX8Bb5KXPEbG2b6NbID0MZWYG000MQ8X296U4TX1VI6809151L7G5Y4LXGSXFRXOEX8Bb5KXPEbG2b6N",
  "bIDE41OMXmeG100MQ8X296U4TX1VI6809151L7G5Y4LXGSXFRXOEX8Bb5KXPEbG2b6NbIDE41OMXmeG10D34T5",
  "1e5L03200184T51e5Le6RE4X29Q8G51O821008X29G54T51e5Le6RE4Q82SO8820874T51e5Le6RE4X29Q8072",
  "00084T51e5Le6RE4X29Q8G5128210084T51e5Le6RE4X29Q8G51O8210302001XB2301M22103a15l////////",
  "///VXM5l///////////VY752YWYaWZWWrgqWWWWZWZzmXZWWWWWWWWWyaWXuX+WWyyy/WWWWWauWkWWWZcuWWW",
  "WaWWiuWWWeWWaWWYcWdWXmWXmYWbmX+/WkWgq90mmWXWYWWWWWXYYWaWWYWWWmmeeeYWWWWWWXWWaWWWWWWYYW",
  "mWWWWWWfWWWWWWWWWWWWWWWWWWWWfWWWWWWamWWWWWaWWWWWWWW00eWWmXeWWWWeXXWYWWWYeYeeaaaXWWWWWW",
  "WmWYmWWWWWmXeeeWoWWaWmWWaWmeWWeWWbWrWqmWYaqmaWWWYeWWeqeYYWWYWWWX00uXWaWWWmaWWXWXimWXWW",
  "WWWWWWWkWWauWsWeiiihWeWWYWeWcaYWXYeWWWWoWWaeWWWWWWoWWWYWpYmmWWmWWWmWYaWcaWW00///l/+lyd",
  "////dyy/uZzyhlxldpppy//////+l/ul////+lzdXl+x//t+///t+lgl/l//r+n+mglvss/t///xl//kXlxx//",
  "x///zV0001823405678"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_transitive_sort_candidates : armIsa.Hints := _decH #[
  "X52I19161S1T05020T0T0G1D0D0C131T0M0C303H0H3H1F1N223O0O3O1I0A0G1F3L0C0T0D0D03B000000015",
  "A6CSF589511D501006IT5189A6CSF51D601025A6CSF589511D501016A6CSF58951QD0600007A6CSF5SMQD8",
  "9511L701019ULA6CSF5SMQD8951X101H9e01019A6CSF5SMQD8951ULX101T9e0100AA6CSF58951QDULX10XB",
  "HSM1TAa0101DXDTA6CSF58951QDULX10XENSMXH2XBH1ODYe0102DXENA6CSF58951QDULX10XBHSMXH2XDT0D",
  "Ye00000XmaWXuyuXuyuWWWWgK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuieaWWWW00+",
  "/d+/jl///l//+/kll/T0aWWWWWWWWWWWWWWWYW0000"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : armIsa.Hints := _decH #[
  "YF3T031R1T1T0A0A0A2P1B18034N0N0A0O0C0T0T0T0A0O0C2T040O0C1G331O030O0A0O03210U2O130O0O0O",
  "0A072A0A0T0A0T030T0A072A0A0T030R0C0T0A0R0C0T030R0C0T0T0R0C3O0O0R0C2T0T110C8001P0010024",
  "J5U0200047CV4JKPIX0MBO85U147010084JARO8MBKP5UCVIX024O802068CV4JXF4KPIX0MBO85U0800012CV",
  "4J1P201007CV4JXF4KPIX0MBO81R701049CV4JXF4KPIX0MBO8XLRXU109e00050400902AB230A820BAb622A",
  "0222A00oWdWWWWWWWWWWWWWWWsiWWXqWWiWWWcXgWYq10eWWXWaWmYWWmWWYaYWXYaWWemWmWmWWWWWW80YWaW",
  "WWmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/x/p//+lvlbysd",
  "zsu/xz/+zxx/td/b/a/t/rl/N0001923405678B"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 0),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 256),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
