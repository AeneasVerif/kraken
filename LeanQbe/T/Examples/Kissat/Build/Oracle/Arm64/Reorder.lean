module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 0 .w64), (.slot 8 .w64), (.slot 7 .w64),
  (.slot 10 .w64), (.slot 9 .w64), (.slot 6 .w64), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.slot 5 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 4 .w64), (.slot 1 .w64)]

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

@[expose] def hint_kissat_reorder_sift : armIsa.Hints := _decH #[
  "XH300112031415160708095A322B2C3D2E0F0G0H0I0J000G0K0I0B0F0G0C0D0E0203283B270F0E07000E0C",
  "0F020C2027080940000000300000004H6F5D46L378M403016H6F5D46LQANM22C6G2200iWWczmWWWjxjxWbe",
  "G0aWWWWWWWWWW00aWmWWWYWWWWWWWYWY50aWWYemWWWananWWW00Z/p+ua//xWXX////v/uH0000201"]
@[expose] def ext_kissat_reorder_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reorder_impl : armIsa.Hints := _decH #[
  "xL2N0O1A1M1L121C1D141K1P1Q1R1I1S0T010F0A0M090A090A010A1L0M3L320L0113130A0F0D0D0M3U0U10",
  "0A09020T2A0A03011A0V000A014L0L030M031L0V000C0A0M0311010A0Q0Q0L0T3M0M030R103M090A0M0C02",
  "000102010A0A0A0M0M0M0D0D120T0M020A010M020M020A020M0A0C0A010A0M010A0M0A010A0M0A0A5M090A",
  "0M0C02000102010A0A0A0M0M0M0D0D120T0M020A010M020M020A020M0A0C0A010A0M010A0M0A010A0M0A0A",
  "2P030A0L0M0A020F2C3A0A020F1T02020113220T0A030M0A0A0A010M0M010M0M010T1L2A1T1A000A0A0A0P",
  "0P3U0U0T030A090U0A333Q100A0A0F030X03M1T1A00000M010A0M0C02000102010A0A0A0M0M0M0D0D120T0",
  "M020A010M020M020A020M0A0C0A010A0M010A0M0A010A0M0A0A2M010A0M0C02000102010A0A0A0M0M0M0D0",
  "D120T0M020A010M020M020A020M0A0C0A010A0M010A0M0A010A0M0A0A302M010A0M0C02000102010A0A0A0",
  "M0M0M0D0D120T0M020A010M020M020A020M0A0C0A010A0M010A0M0A010A0M0A0A4M010A0M0C02000102010",
  "A0A0A0M0M0M0D0D120T0M020A010M020M020A020M0A0C0A010A0M010A0M0A010A0M0A0A2P030A030P030R0",
  "30T3U1X001110L0A020M00010M010L0L0L0A0A0C0A0A1M0T0A0A0A010M0L0M0L0A0L0M0A020A010A0M010A",
  "0M0A010A0M0A0A310L0A020M00010M010L0L0L0A0A0C0A0A1M0T0A0A0A010M0L0M0L0A0L0M0A020A010A0M",
  "010A0M0A010A0M0A0A3O031A0T0T4L1T0M032L0A0M03110E0T1E090M030B05060G07090T5M3L24223C280F",
  "0H0I0S0J000O0I0S040F07020C0804032L3G2H0F080H0008020F0402202G07090T0T0T0T140L22000M030E",
  "05060F5M3L28223C2B0F0H0J0I0S000H0J0I080F07020C0B08032L3G2H0F0B0H000B020F0802202G070901",
  "01010T010F0M0L0902090M090C010C0M010M0M010M1L0M3M3L320L0113005L0L2T3D2D032D2M0D0D0D0D00",
  "020C032M0M4M0M290202D21S0T4M1T0A032M0L0A0311050T15070E090T5M3C182L32140F00030A0B060G00",
  "0A0B0C0G0F0E0L0C044B032238170F00030A0C000A0L0F0B0L20270E090T0T1B0M2L0F5M3D182L32140F00",
  "030A0E060G000A0E0D0G0F070L0D044E032238150F00030A0D000A0L0F0E0L2025070901013T1O2P0P2M1L",
  "010A0M020L00010L010A0A0A0M0M0M0C0C1L0T0M0L0A010M0L0M0L0A0L0M0A020A010A0M010A0M0A010A0M",
  "0A0A3L010A0D042M0M0201032L0T180T12023L0L0C012C095T4T32XN001N00100JX1SVI6N7ODX1HX29X3BX",
  "4JX5FX64X7LX8NKRQRX9PPPXATRTXB12J0100JX1SVI6N7ODX1HX29X3BX4JX5FX64X7LX8NKRQRX9PPPXATRT",
  "XB12J0108EBX4JX5DX1FX66N7OVIX1SLX84X7NKRX9PXATXB0E0000GBX4JX5DX1FX66N7OVIX1SLX84X7NKRX",
  "9PXATXBHX29X31X0G0102HBX4JX5DX1FX66N7OVIX1SLX84X7NKRX9PXATXBHX29X3XSX00H0002KVIX1S7ODX",
  "1HX29X3XSX04X7Y7UBX4JX5FX66NLX8NKRX9PXATXBY6UY1D1AKeWW0100MBX4JX5D4DX1FX66N7OVIX1SLX84",
  "X7NKRX9PXATXBHX29X3XSX0Y6UY1DY7UYC22AMMeWW020ALVIZGQX1S7OZHLZHXCDX1HX29X3XSX04X7Y7UBX4",
  "JX5FX66NLX8NKRX9PXATXB1PL0101MVIZGQX1S7OZHLZHXCDX1HX29X3XSX04X7Y7UBX4JX5FX66NLX8NKRX9P",
  "XATXBZJP0M000DJd7Ld8M7ODX1HX29X3XSX0BX4JX5FX66N4X7VIX1SLX8NKRX9PXATXB1AJ0100JBX4JX5DX1",
  "FX66N7OVIX1SLX84X7NKRX9PXATXBHX29X3XSX0dRAd8M0J0005DX1SVI6N4X7NKFX6RQRX9PPPXATRTXBDX10",
  "D0000EBX4JX5DX1FX66N7OVIX1SLX84X7NKRX9PXATXB1RE0101FBX4JX5DX1FX66N7OVIX1SLX84X7NKRX9PX",
  "ATXBeFR0F0005JBX4JX5DX1FX66N7OeFRf7UVIeGLeGXCX1Sf8X3LX84X7NKRX9PXATXB1PJ0102KBX4JX5DX1",
  "FX66N7OeFRf7UVIeGLeGXCX1Sf8X3LX84X7NKRX9PXATXBfDP0K0004MBX4JX5DX1FX66N7OeFRf7UVIeGLeGX",
  "CX1Sf8X3LX84X7NKRX9PXATXBfDPfNX0fGQ0MZWWW000IC6NNKFX6VI4X7RQRX9PPPXATRTXBDX10C0000DX1S",
  "VI6N4X7NKFX6RQRX9PPPXATRTXBDX11OD0101EX1SVI6N4X7NKFX6RQRX9PPPXATRTXBDX1mLO1AE0109A4X7R",
  "QRX9PPPXATRTXB6NNKDX11AA0100C6NNKF2FX64X7RQRX9PPPXATRTXBDX12AMC0204BTRTXBRQRX9PPPXA4X7",
  "qKA6NNKDX10B0001BqKATRTXBRQRX9PPPXA4X76NNKDX10B0000BqKA4X7RQRX9PPPXATRTXB6NNKDX11EB010",
  "3FqPEqKA4X7RQRX9PPPXATRTXB6NNKDX1qV6qU5qTB3G7DF0302HqPEqKA4X7RQRX9PPPXATRTXB6NNKDX1qV6",
  "qU5qTBr9Mr6D242HXWW0227BTRTXBRQRX9PPPXA4X7qKA6NNKDX11MB0102FtC4TRTXBRQRX9PPPXA4X7qKA6N",
  "NKDX1tM6tL5tKE3G7DF0301HtC4TRTXBRQRX9PPPXA4X7qKA6NNKDX1tM6tL5tKEtTMtQD282HXWW0226BTRTX",
  "BRQRX9PPPXA4X7qKA6NNKDX112B0100BTRTXBRQRX9PPPXA4X7qKA6NNKDX112B010C4qKANK6N4X722C40200",
  "BNKqKA6N4X7DX1TRTXBRQRX9PPPXA32CMB0300FNKqKA6N4X7x6CxBLx52DX1TRTXBx7MRQRX9PPPXA1DF0101",
  "GNKqKAPPPXA6N4X7x6CxBLx52D4DX1TRTXBx7MRQRX91DG01022qKA4X722C202014NKz3SVI4X71N4010076N",
  "NKF2FX6z3SVI4X72LA702045zKN4X7z3SVINK0500015zKN4X7z3SVINK0500005zKNNKz3SVI4X715501016z",
  "P5zKNNKz3SVI4X737ED603029zP5zKNNKz3SVI4X7+3M+0DzU74ELC49Y04228zP5zKNNKz3SVI4X7+3M+0D2B",
  "L8Y02275zKN4X7z3SVINK1A501006XW9BzKN4X7z3SVINK357C603019XW9BzKN4X7z3SVINKXWKMXWHCXWF54",
  "7LD49Y04228XW9BzKN4X7z3SVINKXWKMXWHC2EL8Y02275VIz3SNKzKN4X71A501018XYUOVIz3SNKzKNXZ2PX",
  "Z1P4X71A8Y01036XYUO4X7z3SVINKzKN060004AXYUO4X7z3SVINKzKNXaSDXZ2PXZ1PXaRA1MAe0110CXYUOV",
  "Iz3SNKzKNXaSDXZ2PXZ1PXaRAXbA8XaT44X71MCa011X302023K232412335123464E35739838936A30B3AC3",
  "73XG2237322C7222B8A22C7I2290X9231BY922B1222B1XR22B1222B1Y462532422642231B1223652230522",
  "C9A223AC237342235F22C6522C032237XO22B1222B1XO22B1222B1XU22B1222B1XQ22B1222B1H625324226",
  "4TaE51XU6151F6XC6151F6XP51ZT6151F6X96151F6XE6151F6XB6151F6Y76151F6X56151F6rM6151F6XiWX",
  "uXtZWyWnmZWWWWWWWWeWWWYvmkWWZWWWWtiWWWWWtjkuXmWWZWWWWtiWWWWWtjkuWWWWZWbmegvgqqWqzWWWnm",
  "nuvmWYqgngWWWWWWWWWWWXmWWxsWWWXtjtiWWZWWWWWuWWjxWWWWxsxsWWWWWWZWbmYWWWWWWWXWWWWWWWWWWW",
  "mWWWWsWWWWWWWWWWWWmWWWcWWWWWWWaWWWXoWWWWWWWaWWWWWWWWWWWaWWWWWnkWWsZmWWyWahWWWWWWZWWaZs",
  "WWWWWWWWWXWWWWkWWWWWWWaWWWXvWiWWWWaWcWXWZWWfuWWWgngWWWWWbgrgr90mWWeWWWWWWWWWWWWWWWWWWW",
  "WWWWWeoWWWWmWXWWWWmWWWWWWeoWWWWmWXWWWWmWWWXaWYaWaWWWWWWWWaWWXWWWaWYWXWWWWWWWWWXYaaoYaf",
  "WWWWWWmWWWWWWWWWWWnYamWWWWWeWWWWWWWfWWWYaWaWWWeWWWWWWWWWWWWWWWWWWWWWWWWWmnXWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWaaWfWWWXYeWXXWWWWWWWmeWWWWWYWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWaWWYYWWmWWWWWenWWXaWWWWWXYYfWWWWW00eWWaWeeWYabWXWWWWWWWWWfeWWWmafWaWWgWWmWWWgWW",
  "WWmWafWaWWgWWmWWWgWWWWoWnYWYeXWWWWWWYWWWmWWYWXWYnWWWWWWmmmnYYfXYamYWWWWeWWWWWWWefWWenY",
  "eXWWWWaWWWWWWWamamnYWYeXeaWWWWWWWWXbWWWWWWWWWWomYWaeemmWWWWWWWWWomWWWWWWWWWWaqWaWWWWWW",
  "WWWaqWWWWWWWWWWaqWoYWanWaWnaWWmmXXWmeWeaafWWmXWWWWWWWWWXbWWWWWWWWWWWaqWYYWeXXWmfWYaYma",
  "emWeoaWWWWmnXamWWWW00uWpXWjWWmXWWWWWmWWcWWWWWmWWWXWWWWXaWWWWWXaYeWmWWXWWWWXaWWWWWXaYeW",
  "WWWXWWmWWWWWWWWiWWeWmWuWmWmWWWWWWWWWWWWWWWWmWWfYWWWWoaoaWWXWWWWWeWWanWWWWfYfYWWWWWWXWW",
  "mWWWWWYWWWuWWWWWWXWWWiWWWWWWWWeWWWWXWWWiWWWYWWWWeWWZWWWWmWWWWeWWZWWWWWWWWeWWZWWWWWWaWW",
  "YWWeWieWXWWWWWmXWWWfoWWWWWWYWWWuWWWcWWWWeWWZWWWWuXaXWWaWWYWWWXWaWvWWYWWWWWWWWWWWWW00//",
  "l//t/ll/xtn/z/yZa+Wj//bkl/+/ta/tWpZ/++WYZZ///+//ti/tWpZ/++WYZZ///+v+zv/vlz//////x//+p/",
  "/v/z/wy//////llYivvbyxolxWp//iWad////lWZlcjxdzmf//sWYZ////slmkzv/vlzlp/mipuXt/yrv/ucfy",
  "Wx/+gyx/tdYkl/ucfyWx/+gy//+XolWc//otdt/+XolWc//otd/+XolWc//otcxx/oz/t+jt/++/zz+/klltti",
  "Zsly//mipuXt/yrv//+XolWc//otdxx/lbym/b/wdw/tc//Yxp////Yiyo/////V000BB01DE4F56G2H"]
@[expose] def ext_kissat_reorder_impl : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 80)]

@[expose] def hint_kissat_reorder : armIsa.Hints := _decH #["23M0T1001A00100010004000dN00000"]
@[expose] def ext_kissat_reorder : List (SigEntry × Nat) :=
  [(("kissat_reorder_impl", [i64], [i64]), 272)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_reorder_sift, hint_kissat_reorder_impl,
    hint_kissat_reorder]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder
