module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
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
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 8 .w64), (.slot 7 .w64), (.slot 10 .w64),
  (.slot 9 .w64), (.slot 6 .w64), (.gpr (XRegOrSp.reg (XReg.X27))), (.slot 5 .w64),
  (.slot 2 .w64), (.slot 1 .w64), (.slot 3 .w64), (.slot 4 .w64), (.slot 0 .w64)]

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

@[expose] def hint_full_reorder_sift_fid : armIsa.Hints := _decH #[
  "XH300112031415160708095A322B2C3D2E0F0G0H0I0J000G0K0I0B0F0G0C0D0E0203283B270F0E07000E0C",
  "0F020C2027080940000000300000004H6F5D46L378M403016H6F5D46LQANM22C6G2200iWWczmWWWjxjxWbe",
  "G0aWWWWWWWWWW00aWmWWWYWWWWWWWYWY50aWWYemWWWananWWW00Z/p+ua//xWXX////v/uHiXdxWWa/++WWWW",
  "cWdE000201"]
@[expose] def ext_full_reorder_sift_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_reorder_queue_m7 : armIsa.Hints := _decH #[
  "kQ2N0O1A1M1P1L121C1D1K1Q1R1S1I1T0U010F0A0M090A090A010A011L0M3L320L0113130A0F0D0D0M3S0S",
  "100A090C0U2A0A03011A0V0002014L0L031L0V000A021M031101020A0A0D0U3L0L030R103A4A1Q030A0L0M",
  "0A020F2C3A0A0A0F1U0M13220U0A030M0M0M0M0M1M010U1L2A1U1A000A0A0A0Q0Q3X00X00U030A090X00A3",
  "33R100A0A0F030M321U1A00000A1A202A3A1Q030A030Q030S030U3X01A015O031A0U0U4L1U2L0A1M03110E",
  "0U1E090M030B05060G07090U5M3L24223C280F0H0I0T0J000O0I0T040F07020C0804032L3G2H0F080H0008",
  "020F0402202G07090U0U0U0U1L022C000M030E05060F015M32282C3D2B0F0H0I0T0J000O0I0T080F070C0D",
  "0B0803223G2H0F0B0H000B0C0F080C202G0709010101010U010F0M0L0902090M090C010C0M010M0M010M01",
  "1L0M3M3L320L0113000U5L0L2U322203222M02020202000C0D032M0M4M0M290C0CD21T0U4L1U2L0M1A0311",
  "050U15070E090U5M3C182L32140F00030A0B060G000A0B0C0G0F0E0L0C044B032238170F00030A0C000A0L",
  "0F0B0L20270E090U0U1B0M2L0F015M3C182L32140F00030A0E060G000A0E0C0G0F070L0C044E032238150F",
  "00030A0C000A0L0F0E0L2025070901013U1O2Q0Q2A1M1L010A0D042M0M0201032L0U180U12023L0L0C012C",
  "095U4U32XQ001N00100JX1TVI6N7ODPHX19X2BX3JX4FX54X6LX7NKRRRX8PQPX9TSTXA12J0100JX1TVI6N7O",
  "DPHX19X2BX3JX4FX54X6LX7NKRRRX8PQPX9TSTXA12J0109EBX3JX4DPFX56N7OVIX1TLX74X6NKRX8PX9TXA0",
  "E0000GBX3JX4DPFX56N7OVIX1TLX74X6NKRX8PX9TXAHX19X21X0G0102HBX3JX4DPFX56N7OVIX1TLX74X6NK",
  "RX8PX9TXAHX19X2XTX00H0002KVIX1T7O4X6XTX0Y8SDPHX19X2BX3JX4FX56NLX7NKRX8PX9TXAY7SY2D12Ke",
  "WW0100LBX3JX4DPFX56N7OVIX1TLX74X6NKRX8PX9TXAHX19X2XTX0YDCY7SY2DY8S22MLeWW0205MBX3JX4DP",
  "FX56N7OVIX1TLX74X6NKRX8PX9TXAHX19X2XTX0YDCY7SY2DY8SYSM12MeWW0104LVIZGXBX1T7OZHDZHXC4X6",
  "XTX0Y8SDPHX19X2BX3JX4FX56NLX7NKRX8PX9TXA1QL0101MVIZGXBX1T7OZHDZHXC4X6XTX0Y8SDPHX19X2BX",
  "3JX4FX56NLX7NKRX8PX9TXAZJQ0M0003HBX3JX4DPFX56N7OVIX1TLX74X6NKRX8PX9TXAHX19X2XTX01MH011",
  "3Ja9LaAM7ODPHX19X2XTX0BX3JX4FX56N4X6VIX1TLX7NKRX8PX9TXA1AJ0100JBX3JX4DPFX56N7OVIX1TLX7",
  "4X6NKRX8PX9TXAHX19X2XTX0aRAaAM0J0003DX1TVI6N4X6NKFX5RRRX8PQPX9TSTXADP0D0000EBX3JX4DPFX",
  "56N7OVIX1TLX74X6NKRX8PX9TXA1SE0101FBX3JX4DPFX56N7OVIX1TLX74X6NKRX8PX9TXAbCS0F0005JBX3J",
  "X4DPFX56N7ObCSc4X0VIbDLbDXBX1Tc5X2LX74X6NKRX8PX9TXA1QJ0102KBX3JX4DPFX56N7ObCSc4X0VIbDL",
  "bDXBX1Tc5X2LX74X6NKRX8PX9TXAcAQ0K0004NBX3JX4DPFX56N7ObCSc4X0VIbDLbDXBX1Tc5X2LX74X6NKRX",
  "8PX9TXAcAQcKMcKXCcDR0NaWWW0006CNKFX56NVI4X6RRRX8PQPX9TSTXADP0C0000DX1TVI6N4X6NKFX5RRRX",
  "8PQPX9TSTXADP1OD0101EX1TVI6N4X6NKFX5RRRX8PQPX9TSTXADPdMO1AE0103A4X66NRRRX8PQPX9TSTXANK",
  "DP1AA0100CNKF2FX56N4X6RRRX8PQPX9TSTXADP2AMC0201DNKF2FX56N4X6RRRX8PQPX9TSTXADPe9M1AD010",
  "2BTSTXARRRX8PQPX94X6eMA6NNKDP0B0001BeMA6NRRRX8PQPX9TSTXA4X6NKDP0B0000BeMA4X66NRRRX8PQP",
  "X9TSTXANKDP1EB0103FeREeMA4X66NRRRX8PQPX9TSTXANKDPf16f05eVB3G7DF0302HeREeMA4X66NRRRX8PQ",
  "PX9TSTXANKDPf16f05eVBfBMf8D242HXWW0227B6NRRRX8PQPX9TSTXA4X6NKeMADP1MB0102FhEL6NRRRX8PQ",
  "PX9TSTXA4X6NKeMADPhO6hN5hME3G74F0302HhEL6NRRRX8PQPX9TSTXA4X6NKeMADPhO6hN5hMEi0MhT428CH",
  "XWW0227BTSTXARRRX8PQPX94X6eMA6NNKDP12B0100BTSTXARRRX8PQPX94X6eMA6NNKDP12B010D4eMANK6N4",
  "X62CD40200BNKeMA6N4X6DPTSTXARRRX8PQPX93CDMB0301FNKeMA6N4X6lCDlHLlBCDPTSTXAlDMRRRX8PQPX",
  "912FX0101FNKeMAPQPX96N4X6lCDlHLlBCDPTSTXAlDMRRRX812Fa01022eMA4X62CD202014NKn9TVI4X61N4",
  "01007NKF2FX56Nn9TVI4X62MA702018NKF2FX56Nn9TVI4X6nCA1M801025nPN4X6n9TVINK0500015nPNNK4X",
  "6n9TVI0500005nPNNKn9TVI4X615501016nU5nPNNKn9TVI4X637ED603029nU5nPNNKn9TVI4X6o8Mo5Do374",
  "ELC49Y04228nU5nPNNKn9TVI4X6o8Mo5D2BL8Y02275nPNNK4X6n9TVI1A501006qEBnPNNK4X6n9TVI357D60",
  "3029qEBnPNNK4X6n9TVIqQMqNDqL547LC49Y04228qEBnPNNK4X6n9TVIqQMqND2EL8Y022754X6n9TVINKnPN",
  "1A501016t4O4X6n9TVINKnPN060004At4O4X6n9TVINKnPNtIDt8Qt7QtHA1MAe0110Ct4O4X6n9TVINKnPNtI",
  "Dt8Qt7QtHAu08tJ41MCe011X202023K231412325123364C35739838936A3AB373XJ2237322B7222A8A22B7",
  "XP230702343J227062270XP62522412632234A12236B22B9A223AC237342235C230B2229692237322A4022",
  "B0222A4022B0722B0022A4422B0022A4H6252241263C2303020B30bmWdWcyiZmYcWiWbpWyWWcWWWXkuWWWW",
  "XkwzmWiWWWuWWWbxWWWWWbxhsWWWWWihWmrorfeXfwWWXZXZnpWWWrYqgmWWWWWWWWWWWWcWWZkuWWWczszmWW",
  "XmWWWWiWWczmWWWjxjxWWWWWWWusWeWWbmWWWWZXoWWYbuWYukWWZmWniWWWWXmXWzmWWdXvWiWWWWYXmWeWuW",
  "YkWWWYqgmWWWWWbgrgr90YWWXWWWWWWWWWWWWWWnaWWWXWWYWWWXWWWWYeWYamWWWaWWeWWWaWWWWfWWnWXWWW",
  "WWWWWeWWYWWWeWaWWeWWWWWWWWWXYaaoaenaWWWWWYWWWWWWWYeWWWenYeWWWWWaWWWWWWWamWWXYWYWWXWWWW",
  "aaeeWWWWWmmXaWWWafWWaaWWWWWeaWWWWWmWWWaWWYaWWmWWWWYaeWWfWWWWWXXYYfWWWWW00XWWWmXXWWemqW",
  "aWWXWeoWeWWqWXWWWWqWWWXaWXYeXWWYmWaWWWYmWWWamaemWmYWWWWWWaWWXWWWaWYWYqeWWWWWammmnYYfYa",
  "eoWeWWWXWWWWWWWXaamWaenaWmWWWYWWWWWWWYeYeenWXWbWmWmXYYaaWWaWYeeWoaWmYamWYYWaaWWaYYeWaW",
  "eWWYYWeXYWeeWnWqXYaWYanWWWWamnXamWWWW00ZWYiaXqWYWaWWXWWWWYWWWWYeWWWWWYeamWaWWWeWWWWfWW",
  "WWWWfWoWWWWWaXWWWWWWWWWuWWmXWXmXWWaWWWWWWWWWWWWWWWWWYWWXaeWWWYeoemWWWmWWWWaWWYemWWWana",
  "nWWWWWWWeYWWWWWWWWYWXWmWWWWqWWeWXWXnWWaWWWeWmWYimWWZWuXaXWWYWWmWWWeXWceWWmWWWWWWWWWWWW",
  "W00Z/z//+/zz//k+d/t//z/kf/kXcd/zyWacd///yt/zxdzuau//tmWmu////sltkl+/x//////t//zd//p/x/",
  "wtd/////tllYivvbvpkf/iYl/zmWm////ytmXtpczp+ua//xWXX////xdudky/z/r+l+/zvupp//t/xll+ht+/",
  "vs//xx/tt/dtxxWzp/d//xx/lbvull+n+tzvt/usy////tYiyo/////VYWWXWYYWWnXuWeWWYWnsWn+vuWYZ/x",
  "vuWWWZeWYauYdxdWWel/ldWWWWfmenmXWaWWWWWWeWWYuWWiWaWbeuWWWWWemmzpccwcinsWpzmWYl/lWWWWZe",
  "l+eivYiXdxWWa/++WWWWaudunZWYWgXmXWYcdiiWWeWammXqeXWcfWWaaWeeWueaa/YiWuWWaaWmwcdmmXkXeY",
  "ceWdfZWWWWezpZjWWWWW000BB01CD4E562FG"]
@[expose] def ext_full_reorder_queue_m7 : List (SigEntry × Nat) :=
  [(("f64u_add", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("full_rescale_m6", [i64], []), 64)]

@[expose] def hint_full_reorder_m6 : armIsa.Hints := _decH #["23M0U1001A00100010004000dN80000"]
@[expose] def ext_full_reorder_m6 : List (SigEntry × Nat) :=
  [(("full_reorder_queue_m7", [i64], [i64]), 256)]

@[expose] def hints : List armIsa.Hints := [hint_full_reorder_sift_fid,
    hint_full_reorder_queue_m7, hint_full_reorder_m6]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_add", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("full_rescale_m6", [i64], []), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder
