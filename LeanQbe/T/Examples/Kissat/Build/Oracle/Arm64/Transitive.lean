module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X27))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X27)))]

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
  "c940011203141516170708080809093A0A0B020A5C5D2E032F1B0F0F0G0H12030E0I22420J032K0L0K0K02",
  "02020M0M3N0N0N0E0D4O0B1B0B0B0C0D0C0P1302020B0E0O0B0O0D0D120Q0B0D020P0J0D022222020D0C0O",
  "130P0P0B0E0D0C0D0E0J122E2E2E0J02020H0K0E0P0P0P02023C0I0B0N0D3O0C130D02020D0O0B0D1D020H",
  "4O0O0L3L3L3L0C0O0H0D620C0D3I0I0202021C0C0F3C0C0R02021S0D0S0D0S0D0S0D0S0D230D420B130E0D",
  "720C0S0D2C0S0D0S0D1D020H1202720C0H0D320D0A0A0A1202120G021202M001T001027Q9X2AG54T51O8E4",
  "2MO7G200EQ9X2AG54T51O8E46UX1VI68091L7X8X02RSEeeG206JXPF4TXFRY0I80I6Q9X2A6UX1V9151L7G5X",
  "GSXOFX8X0E4O84MELOJZYm0400MXPF4TXFRY7OY0I80I6Q9X2A6UX1V9151L7G5Y4MXGSXOFX8X0E4O8Y5E0Mi",
  "bW0004NYELE4I64TYRNYLM6UXGS51YFKG5Y0I80L7XOFXPFXFRQ9X2AX1V91X8X0O82ECNYmmu0203QYELXPF4",
  "TXFRY0I80I6Q9X2A6UX1V9151L7G5XGSXOFX8X0E4O8YRNYLMYFKZ2OYUEYVC0QicbW000FKQ9X2AG54T51O8E",
  "46UX1VI68091L7Y4MXGSXFRXOFX8X0XPFY7O0KcWeG000LXPF4TXFRY7OY0I80I6Q9X2A6UX1V9151L7G5Y4MX",
  "GSXOFX8X0E4O81ELibW0102GQ9X2AG54T51O8E46UX1VI68091L7X8X0Y4MXGS1RGeeG101IQ9X2AG54T51O8E",
  "46UX1VI68091L7Y4MXGSXFRXOFX8X00IcWeG002OQ9X2A6U4TX1VI6809151L7G5Y4MXGSXFRXOFX8X0b9Pb5K",
  "XPFbGIb6EbINE4O81COXmeG100OQ9X2A6U4TX1VI6809151L7G5Y4MXGSXFRXOFX8X0b9Pb5KXPFbGIb6EbINE",
  "4O812OXmeG105OQ9X2AG54T51O8E46UX1VI68091L7Y4MXGSXFRXOFX8X0b9Pb5KXPFbGIb6EbIN0OcWeG000O",
  "Q9X2A6U4TX1VI6809151L7G5Y4MXGSXFRXOFX8X0b9Pb5KXPFbGIb6EbINE4O81COXmeG100OQ9X2A6U4TX1VI",
  "6809151L7G5Y4MXGSXFRXOFX8X0b9Pb5KXPFbGIb6EbINE4O81COXmeG10C34T51e5M03200194T51e5Me6OO8",
  "E4X2AQ9G51C921009X2AG54T51e5Me6OO8E4Q92SC9820784T51e5Me6OO8E4X2AQ908200094T51e5Me6OO8E",
  "4X2AQ9G5129210094T51e5Me6OO8E4X2AQ9G51C9210402001XB4312301M2210eC22313a15l///////////V",
  "XM5l///////////VY752XWXYWXmWgrgWWWWcWdxWeuWWWWWWWWdXWWkWlmWdddXuWWWWauWkWWWZcuWWWWaWWi",
  "uWWWeWWaWWYcWdWXmWXmYWbmX+/WkWgq90eeWWmXWWWWWYaaWeWWeWWaaYYYWmWWWWWWeWXWWWWWWYYWmWWWWW",
  "WfWWWWWWWWWWWWWWWWWWWWfWWWWWWamWWWWWaWWWWWWWW00aWWeWqWWWWnYYWaWWaoWoYXXXWeWWWWWWaWWqWW",
  "WWWnXeeeWoWWaWmWWaWmeWWeWWbWrWqmWYaqmaWWWYeWWeqeYYWWYWWWX00iWmYWWWeeWWYWYvWWeWWWWWWWWZ",
  "mWXcWbmYZZZYueWWYWeWcaYWXYeWWWWoWWaeWWWWWWoWWWYWpYmmWWmWWWmWYaWcaWW00l//t//d+Z///+jvv/",
  "mdxox+xvyyy/d//////p/+Z////+jzdXl+x//t+///t+lgl/l//r+n+mglvss/t///xl//kXlxx//x///zV000",
  "280456789A"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_transitive_sort_candidates : armIsa.Hints := _decH #[
  "X52J151M101T0N020T0T0H1E0E0D131T0S0D3L3A0A3A1G1O223C0C3C1J0B0H1G3F0D0T0E0E03B000000015",
  "AMC0FN85511E501006IT5185AMC0FN1E601025AMC0FN85511E501016AMC0FN8551QE0600007AMC0FNSSQE8",
  "5511F701019UFAMC0FNSSQE8551X1L1A9e01019AMC0FNSSQE8551UFX1L1T9e0100AAMC0FN8551QEUFX1LXB",
  "ASS1TAa0101DXDTAMC0FN8551QEUFX1LXEOSSXH2XBA1CDYe0102DXEOAMC0FN8551QEUFX1LXBASSXH2XDT0D",
  "Ye00000XmaWXuyuXuyuWWWWgK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuieaWWWW00+",
  "/d+/jl///l//+/kll/T0aWWWWWWWWWWWWWWWYW0000"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : armIsa.Hints := _decH #[
  "YF3T03161T1T0B0B0B271918034O0O0B0C0D0T0T0T0B0C0D2T0R0C0D1H331C030C0B0C0321042C130C0C0C",
  "0B0I2B0B0T0B0T030T0B0I2B0B0T03060D0T0B060D0T03060D0T0T060D3C0C060D2T0T110D800170010024",
  "U540200047CV4UK7IX1M9O8541R7010084UA6O8M9K754CVIX12RC802068CV4UXFRK7IX1M9O8540800012CV",
  "4U17201007CV4UXFRK7IX1M9O816701049CV4UXFRK7IX1M9O8XL6XU109e00050406B00CB230C820DCb622C",
  "0222C00oWdWWWWWWWWWWWWWWWsiWWXqWWiWWWcXgWYq10eWWXWaWmYWWmWWYaYWXYaWWemWmWmWWWWWW80YWaW",
  "WWmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/x/p//+lvlbysd",
  "zsu/xz/+zxx/td/b/a/t/rl/N000190456789AD"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 0),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 272),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
