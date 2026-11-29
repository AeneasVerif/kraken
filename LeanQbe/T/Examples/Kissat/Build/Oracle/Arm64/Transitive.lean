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
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 0 .w64)]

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
  "c6400112031415161707020202080839090A0B095C5D2E032F1A0F0F0G0H12030E0I22420J032K0L0K0K02",
  "02020M0M3N0N0N0E0D4O0A1A0A0A0P0D0P0Q1302020A0Q0O0A0O0D0D1E0R0A0D020E0J0D022222020D0P0O",
  "130Q0Q0A0E0D0P0D0P0J1O2P2P2P0J02020H0L0O0202020P0P3K0K0A0E0D3N0I130D0P0P0D0N0A0D1D020H",
  "0D6I3I3I3I0P0I0H0D6I0P0D3K0K02020P12020F32020P02021S0D0S0D0S0D230D420A130O0D0D720P0S0D",
  "2P0S0D0S0D1D020H0D1202720P0H0D320D0909091202120G021202N001T001026Q8X29G54T51E42MU6G200",
  "DQ8X29G54T51E46VX1BI68091L7X8C2USDaaG203FXFUQ8X29G54T51E46VX1BI68091L7X8CXGS0Fef0003IX",
  "PF4TXFUY0I80I6Q8X296VX1B9151L7G5XGSXOFX8CE44MELNIZYm0400LXPF4TXFUY7NY0I80I6Q8X296VX1B9",
  "151L7G5Y4MXGSXOFX8CE4Y5E0LibW0004MYELE4I64TYRNYLM6VXGS51YFKG5Y0I80L7XOFXPFXFUQ8X29X1B9",
  "1X8C2EPMYmmu0203PYELXPF4TXFUY0I80I6Q8X296VX1B9151L7G5XGSXOFX8CE4YRNYLMYFKZ2OYUEYVP0Pcc",
  "bW000FJQ8X29G54T516VX1BI68091L7E4Y4MXGSXFUXOFX8CXPFY7N0JZWYG000KXPF4TXFUY7NY0I80I6Q8X2",
  "96VX1B9151L7G5Y4MXGSXOFX8CE41PKibW0102FQ8X29G54T51E46VX1BI68091L7X8CY4MXGS1PFaaG101HQ8",
  "X29G54T516VX1BI68091L7E4Y4MXGSXFUXOFX8C0HZWYG002MQ8X296V4TX1BI6809151L7G5Y4MXGSXFUXOFX",
  "8Cb5LXPFbGKb6ObIEE41IMXmeG100MQ8X296V4TX1BI6809151L7G5Y4MXGSXFUXOFX8Cb5LXPFbGKb6ObIEE4",
  "1PMXmeG105MQ8X29G54T516VX1BI68091L7E4Y4MXGSXFUXOFX8Cb5LXPFbGKb6ObIE0MZWYG000MQ8X296V4T",
  "X1BI6809151L7G5Y4MXGSXFUXOFX8Cb5LXPFbGKb6ObIEE41PMXmeG100MQ8X296V4TX1BI6809151L7G5Y4MX",
  "GSXFUXOFX8Cb5LXPFbGKb6ObIEE41PMXmeG10B34T51e2M03200184T51e2Me3UE4X29Q8G51P821008X29G54",
  "T51e2Me3UE4Q82SP8820874T51e2Me3UE4X29Q807200084T51e2Me3UE4X29Q8G5128210084T51e2Me3UE4X",
  "29Q8G51P82101020013a15l///////////VXM5l///////////VY752aWaeWcWXgreWWWWZWZzmWnmWWWWWWXu",
  "eWZmZyWXvvv+WWWWWauWkWWWZcuWWWWaWWiuWWWeWWaWWYcWdWXmWXmYWbmX+/WkWgq90XXWWYWaWWWWWXYYWa",
  "WWYWWWeeaWaWWWWWWYWWeWWWWWWYYWmWWWWWWfWWWWWWWWWWWWWWWWWWWWfWWWWWWamWWWWWaWWWWWWWW00mWX",
  "WYmWWWXenXWYWWXfaXaaYWYWWWWWWXWWbWWWWWYnXeeeWoWWaWmWWaWmeWWeWWbWrWqmWYaqmaWWWYeWWeqeYY",
  "WWYWWWX00XmYWeWWXWaWWXWXimWWmWWWWWWWyWWfmXiWmuuusWeWWYWeWcaYWXYeWWWWoWWaeWWWWWWoWWWYWp",
  "YmmWWmWWWmWYaWcaWW00X//+//y/ul///ycyy/uZzybtztpv/v//////y//m/////ujzdXl+x//t+///t+lgl/",
  "l//r+n+mglvss/t///xl//kdlxx//x///zV00009234056789"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 128)]

@[expose] def hint_kissat_transitive_sort_candidates : armIsa.Hints := _decH #[
  "X52J10191M1T0N020T0T0H1E0E0D131T060D353I0I3I1G1O223P0P3P1J0A0H1G3L0D0T0E0E03B000000015",
  "A9CMFN80511E501006IT5180A9CMFN1E601025A9CMFN80511E501016A9CMFN8051QE0600007A9CMFNS6QE8",
  "0511L701019ULA9CMFNS6QE8051X151I9e01019A9CMFNS6QE8051ULX151T9e0100AA9CMFN8051QEULX15XB",
  "IS61TAa0101DXDTA9CMFN8051QEULX15XEOS6XH2XBI1PDYe0102DXEOA9CMFN8051QEULX15XBIS6XH2XDT0D",
  "Ye00000XmaWXuyuXuyuWWWWgK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuieaWWWW00+",
  "/d+/jl///l//+/kll/T0aWWWWWWWWWWWWWWWYW0000"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : armIsa.Hints := _decH #[
  "Y33T031U1T1T0A0A0A2Q1C17034O0O0A0O0O0O0A2O011P0D1H331P030P0A0P03210U2P130P0P0P0A042A0A",
  "0T0A0T030T0A042A0A0T030T0A0T030T0T3P0P0V0D2T0T110DA001Q0010024F5V0200047CX04FKQI8MCO75",
  "V1B701008O7MCKQ4FAU5VCX0I821P802019O7MCKQ4FAU5VCX0I8RP11901038CX04FKQI8MCO7XCB5V080001",
  "2CX04F1Q201007CX04FKQI8MCO7XCB1V701048CX04FKQI8MCO7XCBXIV0800009CX04FKQI8MCO7XCBXIVXR1",
  "09e00050400A02BB230B8209BaG22B0222B00amWyWWWWWWWWWWWbpWWWjWWXmWcXgWYq10YWWWWnYWaWWWnWm",
  "WenWWYaWaYWWWWWW80mXWWWWenbWfaqWmeWaemmXYWYXWaWbeW40iWWWWWWWWWWYWnWWWWWWWmeYWWWWW00/+/",
  "y////kzn/jsd+/l/tk+/zv/xy/t/rl/N00019234056789"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 96),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 0),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 208),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 128),
   (("kissat_backtrack", [i64, i64], []), 96),
   (("kissat_prioritize_binaries", [i64], [.bool]), 0),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("kissat_defrag_vectors_impl", [i64], []), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
