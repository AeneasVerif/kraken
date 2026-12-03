module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X1))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X21)))]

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
  "c340210213141516062107073808090A085B5C5D022E190E0E0F0G1H020D0I2H0J026K0L0K3H0M0M3N0N0N",
  "0D0C4H09190909010C010O120P0P090D0H090H0C0C1O0Q090C0O0P0J0C0O2O2H0H0C010H120O0O090D0C01",
  "0C5H0J023H0J1D2H2H2H0J0H0H0G0K0D2O0H0H3P0P090N0C3M01120C0H0H0C0M090C1C0H0G4H0H0M3M3M3M",
  "010H0G0C6H010C3P0P0H0H011H0H0E3H0H0R0H0H1S0C0S0C0S0C0S0C0S0C220C4T09120H0C7T010S0C210S",
  "0C0S0C1C0T0G1T0T7T010G0C3T0C0808081T0T1T0F0T1T0TP001U001027Q7X28G44U5VOX0E32X1R7G200DQ",
  "7X28G44U5VOX0E36TX1AI580L6X8B31RSDaeG300DQ7X28G44U5VOX0E36TX1AI580L6X8B2RSDaeG207IXSE4",
  "UXIRY3I80I5Q7X28XJSG4XREX8B5V6TX1AL6OX0E33X1DNItW0300IY3I4U6TXJS5VG4XSEXIR80I5E3L6XREQ",
  "7X28X8BX1AOX04X1D1X2IZaWG402JXSE4UXIRY3I80I5Q7X28XJSG4XREX8B5V6TX1AL6OX0E3YGL31DHJtW03",
  "00JXSE4UXIRY3I80I5Q7X28XJSG4XREX8B5V6TX1AL6OX0E3YGL21DJtW0200OY9X1YCX2Y3I4UYTNYNM6TXJS",
  "5VYHKG4XSEXIR80I5YGLE3L6XREQ7X28X8BX1AOX02D1OceWu0203RY9X1XSE4UXIRY3I80I5Q7X28XJSG4XRE",
  "X8B5V6TX1AL6OX0E3YCX2YGLYTNYNMYHKZ4HZ0DZ110RuXkW000JJaUX1Q7X28G44U5VOX0E36TX1AI580L6XJ",
  "SXIRXREX8BXSEb0N0JZWn0000KXSE4UXIRb0NY3I80I5aUX1Q7X28XJSG4XREX8B5V6TX1AL6OX0E31HKYyW01",
  "02FaUX1Q7X28G44U5VOX0E36TX1AI580L6X8BXJS1RFen0101HaUX1Q7X28G44U5VOX0E36TX1AI580L6XJSXI",
  "RXREX8B0HZWn0002NaUX1Q7X28XJS4UXIRG4XREX8BbMObIKXSEbTPbJDbVN5V6TX1AI580L6OX0E311NbWi01",
  "00NaUX1Q7X28XJS4UXIRG4XREX8BbMObIKXSEbTPbJDbVN5V6TX1AI580L6OX0E31HNbWi0105NaUX1Q7X28G4",
  "4U5VOX0E36TX1AI580L6XJSXIRXREX8BbMObIKXSEbTPbJDbVN0NZWn0000NaUX1Q7X28XJS4UXIRG4XREX8Bb",
  "MObIKXSEbTPbJDbVN5V6TX1AI580L6OX0E311NbWi0100NaUX1Q7X28XJS4UXIRG4XREX8BbMObIKXSEbTPbJD",
  "bVN5V6TX1AI580L6OX0E311NbWi010B34U5VeIX103200194U5VeIX1eJROX0E3X28Q7G411921009X28G44U5",
  "VeIX1eJROX0E3Q72S19820784U5VeIX1eJROX0E3X28Q708200094U5VeIX1eJROX0E3X28Q7G41T9210094U5",
  "VeIX1eJROX0E3X28Q7G41192102XA2300jP22105a15l///////////VXM5l///////////VYI52Y56aH6mWnW",
  "WuWbgrWWWWZWZzmaiWWWWWWWWkYWWyW/WWkkkZmWWWWfmWyiWWcjmWWWWWWaWWiuWWWeWWaWWYcWdZnmWiWmXi",
  "WX+/WkcgqD0aaWWeWmWWWWXYYWaWWaWWYYXXXXWWWWWWWmWYWWWWWWaaXWWWWWWWoWWWWamXWmWWmWWeXWXWWW",
  "afWWWWWWWeWWWWXWWWWWWWWW00YWWaWgWWWWenXWYWWYfWfXWmmmmWWWWWWeWXeWWWWXYYmmmXaWWeXWWWeYeW",
  "meWWeWWbWrWqmWYaqmaWWWXaWYbYWmYWWYWWWX00cWeXWWWaaWWXWXimWaWWWWWWWWdWWYiWhWacccbmmWWaWm",
  "WieaWYamWWWWWWoWWaeWWWWWWoWWWYWpYmmWaWWWaWWYaWcaWW00d//x//p/X////cyy/uZzvj/jy+kkkl////",
  "//d/yd////yxwkY/zt//lz///lxl+lgl/l//r+n+mglvss/t///zt/xmh+/x//x///zV0001B23456789ABC"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_transitive_sort_candidates : armIsa.Hints := _decH #[
  "X52J14181O1U0M0T0U0U0G1D0D0C121U0K0C3S3N0N3N1F1H2T3101311J090G1F3P0C0U0D0D02B000000015",
  "A8COFM845V1D501006IU5V84A8COFM1D601025A8COFM845V1D501016A8COFM845VQD0600007A8COFMSKQD8",
  "45V1P701019UPA8COFMSKQD845VX1S1N9e01019A8COFMSKQD845VUPX1S1U9e0100AA8COFM845VQDUPX1SXB",
  "NSK1UAa0101DXDUA8COFM845VQDUPX1SXEHSKXHTXBN11DYe0102DXEHA8COFM845VQDUPX1SXBNSKXHTXDU0D",
  "Ye00000XmaWXuyuXuyuWWWWgK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuieaWWWW00+",
  "/d+/jl///l//+/kll/T0aWWWWWWWWWWWWWWWYW0000"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : armIsa.Hints := _decH #[
  "YD3U02161U1U0909092X2131I024H0H09010C0U0U0U09010C2105010C1G321102010901022631121V0V090",
  "R29090U090U020U090R29090U020L0C0U090L0C0U020L0C0U0U0L0C31010L0C2U0U1V0C800160010024X15",
  "L0200047CX04X1KX2IAM3OI5L157010084X1A6OIM3KX25LCX0IA251802068CX04X1XF5KX2IAM3OI5L08000",
  "12CX04X116201007CX04X1XF5KX2IAM3OI1L701049CX04X1XF5KX2IAM3OIXLLXU609e00050405D02EB230E",
  "820AEb622E0222E01XM6oWdWWWWWWWWWWWWWWetiWWXqWWiWWWcXgWYq10eWWXWaWmYWWmWWYaYWXYaWWemWmW",
  "mWWWWWW80YWaWWWmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/",
  "x/p//+lvlbysdzsu/xz/+zxx/td/b/a/t/rl/N0001923456789A"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 0),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 288),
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
