module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X12)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.slot 5 .w64), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.slot 9 .w64)]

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
  "XH30011203121415060708593A2B2C3D2E0F0G0H0I0J000G0K0I0B0F0G0C0D0B0A0326372E0F0B0E000B0C",
  "0F0A0C2026070840000000300000004H5F4D26L367M403016H5F4D26LQ9NM2AC6G2200iWWczmWWWjxjxWbe",
  "G0aWWWWWWWWWW00aWmWWWYWWWWWWWYWY50aWWYemWWWananWWW00Z/p+ua//xWXX////v/uH0000201"]
@[expose] def ext_kissat_reorder_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reorder_impl : armIsa.Hints := _decH #[
  "xO2N091O1B1P1415171C1I1Q1R1S1K1T0U010F0M0A080M080M010M1L0A3L320L0113130M0F06060A3V0V10",
  "0M08020U2M0M03011M0X0000L014M0M030A031M0X0000M0L0A0311010L0E0E060U3M0M0302103A080M0A0G",
  "0H00010H010M0M0M0A0A0A0J0J1H0U0A0H0M010A0H0A0H0M0G0A0M0H0M010M0A010M0A0M010M0A0M0M5A08",
  "0M0A0G0H00010H010M0M0M0A0A0A0J0J1H0U0A0H0M010A0H0A0H0M0G0A0M0H0M010M0A010M0A0M010M0A0M",
  "0M2L030A020M0A0L0F263A0A0L0F1U0L0L01032A0U1L032A0U130M0M0M0M010M0M010M0M010U1O2M1U1M00",
  "0M0M0M0V0V32020U030M080206333L100M0M0F03053A1U1M00000A010M0A0E0G00010G010M0M0M0A0A0A0H",
  "0H1G0U0A0G0M010A0G0A0G0M0E0A0M0G0M010M0A010M0A0M010M0A0M0M2A010M0A0E0G00010G010M0M0M0A",
  "0A0A0H0H1G0U0A0G0M010A0G0A0G0M0E0A0M0G0M010M0A010M0A0M010M0A0M0M302A010M0A0L0E00010E01",
  "0M0M0M0A0A0A0G0G1E0U0A0E0M010A0E0A0E0M0L0A0M0E0M010M0A010M0A0M010M0A0M0M4A010M0A0L0E00",
  "010E010M0M0M0A0A0A0G0G1E0U0A0E0M010A0E0A0E0M0L0A0M0E0M010M0A010M0A0M010M0A0M0M2V030M03",
  "0V030D030U3O1M01110L0M020A00010A010L0L0L0M0M090M0M1A0U0M0M0M010A0L0A0L0M0L0A0M020M010M",
  "0A010M0A0M010M0A0M0M310M0O0L0A00010A010M0M0M0O020209091A0U020A0M010A020A020M0L0A0M020M",
  "010M0A010M0A0M010M0A0M0M3V031M0U0U4A1U0M032A0T0M03110C0U1C080M030905070E0K080U523A242D",
  "3L2B0F0M0G0H0J000M0G0H040F0M0D0L0G0A03243B2E0F0E0G000M0D0F0A0D202E0K080U0U0U0U120A2L00",
  "0M030D05070F593A242C3L2B0F0G0H0J0K000G0H0J040F0G0C0L0H0A03243B2E0F0E0H000E0C0F0A0C202E",
  "0V080101010U010F0M0A080L080M080201020M010M0M010M1L0A3A3L320L0113005A0A2U3L2L032L2M0L0L",
  "0L0L000209032M0M4M0M280202D21V0U4A1U0M032A0L0M03110B0U1B0705080U5A391C2L32160F00030M04",
  "0E0G000M04090G0F050402064L032C39170F00030M02000M040F0L04202705080U0U140A2L0F5A3D1C2L39",
  "160F00030M070E0G000M070D0G0F050709064L032C3D1B0F00030M09000M070F0L07202B050801013U1Q2T",
  "0T2A1L010M0A020L00010L010M0M0M0A0A0A09091L0U0A0L0M010A0L0A0L0M0L0A0M020M010M0A010M0A0M",
  "010M0A0M0M3L010M0D0C2A0A0201032L0U160U12023L0L090129085U4U32XN001N00100HX1TVK6N79DPH59",
  "OBBJ7F4FX14X2LCNIRRPQTS12H0100HX1TVK6N79DPH59OBBJ7F4FX14X2LCNIRRPQTS12H0108FBBJ7DPF4FX",
  "16N79VKX1TLC4X2NIRRPQTS0F0000HBBJ7DPF4FX16N79VKX1TLC4X2NIRRPQTSH59O1DH0102IBBJ7DPF4FX1",
  "6N79VKX1TLC4X2NIRRPQTSH59OXSD0I0002LVKX1T79DPH59OXSD4X2Y7VBBJ7F4FX16NLCNIRRPQTSY6VY161",
  "LLmWW0100MBBJ7DPF4FX16N79VKX1TLC4X2NIRRPQTSH59OXSDY6VY16Y7VYC22LAMeWW020ALVKZGEX1T79ZH",
  "6DPH59OXSD4X2Y7VBBJ7F4FX16NLCNIRRPQTS1LL0101MVKZGEX1T79ZH6DPH59OXSD4X2Y7VBBJ7F4FX16NLC",
  "NIRRPQTSZJL0M000DJBBJ7DPF4FX16N79VKX1TLC4X2NIRRPQTSH59OXSDd8M1LJ0100K79DPH59OXSDd8Md72",
  "BBJ7F4FX16N4X2VKX1TLCNIRRPQTS1AK0107BX1TVK6N4X2NIF4FX1RRPQTSDP0B0000FBBJ7DPF4FX16N79VK",
  "X1TLC4X2NIRRPQTS1DF0101GBBJ7DPF4FX16N79VKX1TLC4X2NIRRPQTSeLD0G0005JBBJ7DPF4FX16N79eLDf",
  "D2VKeMOX1TfE6LC4X2NIRRPQTS1VJ0102KBBJ7DPF4FX16N79eLDfD2VKeMOX1TfE6LC4X2NIRRPQTSfJV0K00",
  "04MBBJ7DPF4FX16N79eLDfD2VKeMOX1TfE6LC4X2NIRRPQTSfJVfTX3fML0MZWWW000IA6NNIF4FX1VK4X2RRP",
  "QTSDP0A0000BX1TVK6N4X2NIF4FX1RRPQTSDP1VB0101CX1TVK6N4X2NIF4FX1RRPQTSDPmRV1MC010974X2RR",
  "PQTS6NNIDP1T7010096NNIF4FX14X2RRPQTSDP2TM902048TSRRPQ4X2qQT6NNIDP0800018qQTTSRRPQ4X26N",
  "NIDP0800008qQT4X2RRPQTS6NNIDP1C80103CqVCqQT4X2RRPQTS6NNIDPr57r45r393EK6C0302EqVCqQT4X2",
  "RRPQTS6NNIDPr57r45r39rF2rC62ADEaW02278TSRRPQ4X2qQT6NNIDP1M80102CtI2TSRRPQ4X2qQT6NNIDPt",
  "S7tR5tQD3EV6C0301EtI2TSRRPQ4X2qQT6NNIDPtS7tR5tQDu39u062ACEaW02268TSRRPQ4X2qQT6NNIDP128",
  "01008TSRRPQ4X2qQT6NNIDP128010C4qQTNI6N4X2229402008NIqQT6N4X2DPTSRRPQ329M80300CNIqQT6N4",
  "X2xC9xHAxB2DPTSxDMRRPQ1LC0101CNIqQTPQ6N4X2xC9xHAxB2DPTSxDMRR1LC01022qQT4X2229202014NIz",
  "9VVK4X21N4010076NNIF4FX1z9VVK4X22LM702045zQN4X2z9VVKNI0500015zQN4X2z9VVKNI0500005zQNNI",
  "z9VVK4X21B501016zVBzQNNIz9VVK4X2375D603029zVBzQNNIz9VVK4X2+9A+6D+47454269Y04228zVBzQNN",
  "Iz9VVK4X2+9A+6D2L48Y02275zQN4X2z9VVKNI1M501006XWF4zQN4X2z9VVKNI3B52603019XWF4zQN4X2z9V",
  "VKNIXWQAXWN2XWLB457969Y04228XWF4zQN4X2z9VVKNIXWQAXWN22L78Y02275VKz9VNIzQN4X21M501018XZ",
  "4QVKz9VNIzQNXZ8TXZ7T4X21M8Y01036XZ4Q4X2z9VVKNIzQN060004AXZ4Q4X2z9VVKNIzQNXb2DXZ8TXZ7TX",
  "b1M1AAe0110CXZ4QVKz9VNIzQNXb2DXZ8TXZ7TXb1MXbG6Xb3C4X21ACa011XH02023A2354cQK3A532638731",
  "830937A36B34C33D39E022E90K25A2622782812902A72B62452C42D30K3A532638731830937A36B34C33D3",
  "9E022E90K25A2622782812902A72B62452C42D3XPK3A532638731830937A36B34C33D39E022E90K25A2622",
  "782812902A72B62452C42D30K3A532638731830937A36B34C33D39E022E90K25A2622782812902A72B6245",
  "2C42D3a82398Y4G37A36B32633931E38734C30D1I2A72B62452622932E12782C42D00G37A36B32633931E3",
  "8734C30D1I2A72B62452622932E12782C42D0XMG37A36B32633931E38734C30D1I2A72B62452622932E127",
  "82C42D00G37A36B32633931E38734C30D1I2A72B62452622932E12782C42D052289XLE37A36B32633931E3",
  "8734C022890G2A72B62452622932E12782C40E37A36B32633931E38734C022890G2A72B62452622932E127",
  "82C422289XLE37A36B32633931E38734C022890G2A72B62452622932E12782C40E37A36B32633931E38734",
  "C022890G2A72B62452622932E12782C4U2303040F3230XG2245022451224512245120F3XG2245022451224",
  "512245iT2245TaE51XU6151F6XC6151F6Y251ZT6151F6X96151F6XE6151F6XB6151F6Y76151F6X56151F6r",
  "M6151F6sWWyWxnmkWeuXmWWWWWWWaWWWXiudWWXmWWWhsWWWWWhstiWuWWXmWWWhsWWWWWhstiWWWWXmYuabir",
  "ggWgkmWWeueyiuWXgberWWWWWWWWWWWWuWWjxWWWWxsxsWWXmWWWWiWWczmWWWjxjxWWWWWWXmYuXWWWWWWWWm",
  "WWWWWWWWWWeWWWWhWWWWWWWWWWWWeWWWZWWWWWWWYWWWWvWWWWWWWYWWWWWWWWWWWYWWWWWetWWhXuWWkWYbmW",
  "WWWWZWXmWaZsWWWWWWWWWXWWWWkWWWWWWWaWWWXvWiWWWWaWcWXWZWWfuWWWgngWWWWWbgrgr90eWWaWWWWWWW",
  "WWWWWWWWWWWWWWWWWafWWWWeWWmWWWeWWWWWWafWWWWeWWmWWWeWWWWoWWYWYWWWWWWWWWWWWmWWYWXWWmWWWW",
  "WWWWWWWWWXYamWWWWWeWWWWWWWWWWWenYeWWWWWaWWWWWWWamWWWYWYWWWaWWWWWWWWWWWWWWWWWWWWWWWWWee",
  "mmWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWWWnaWWmmWWWWWWmeWWWWWWWYWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWYYWWmWWWWWenWWXaWWWWWXYYfWWWWW00aWWYWaaWXYYmWmWWWWWWWWaqWWWeYa",
  "mYWWbWWeWWWbWWWWeWYamYWWbWWeWWWbWWWWfWenWXaWmWWWWWXWWWeWWXWWmXemWWWWWeeeenXamnYeXWWWWa",
  "WWWWWWWaamWaenaWmWWWYWWWWWWWYeYeenWXaWqYWWWWWWWWWomWWWWWWWWWfeXWYaaeeWWWWWWWWWfeWWWWWW",
  "WWWWYgWYWWWWWWWWWYgWWWWWWWWWWYgWfXWYemYWeoWWeeWmmeaWeaaYafWWmXWWWWWWWWWXbWWWWWWWWWWWaq",
  "WYYWeXXWmfWYaYmaemWeoaWWWWmnXamWWWW00iWfmmcmWeWmWWWWeWWZWWWWWeWWWWmWWWWoWWWWWWoXaWeWWW",
  "mWWWWoWWWWWWoXaWWWWWmWeWWWWWWWWcWWaWeWiWeWeWWWWWWWWWWWWWWWWeWWanWWWWfYfYWWWmWWWWaWWYem",
  "WWWananWWWWWWWmWeWWWWWXWWWiWWWWWWWmWWcWWWWWWWWaWWWWWmWWcWWWXWWWWaWWXmWWWeWWWWaWWXmWWWW",
  "WWWaWWXmWWWWWYWWXWWaWcaWWmWWWWeXWWmWWfoWWWWWWYWWWuWWWcWWWWeWWZWWWWuXaXWWaWWYWWWXWaWvWW",
  "YWWWWWWWWWWWWW00l/t//x/tt/zxu/+/+XolWc//otd//lxolxmfn//lWXXn////l/xslxmfn//lWXXn////i/",
  "ky/yt+//////z///f//y/+/zkl/////ttnciyo+jvdzmf//sWYZ////tmXtpczp+ua//xWXX////xdudky/yt+",
  "tv/ucfyWx/+gy/yZa+Wj//bkj/xpndd/yZa+Wj//bkl//WvdmZl/vhpx//WvdmZl/vhp//WvdmZl/vhpjz/vk/",
  "x/cx//ll++/ltdlptxtiZsly//mipuXt/yrv//+XolWc//otdxx/lbym/b/wdw/tc//Yxp////Yiyo/////V00",
  "0BB01GH2IJKLMN"]
@[expose] def ext_kissat_reorder_impl : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 80)]

@[expose] def hint_kissat_reorder : armIsa.Hints := _decH #["23A0U1001M00100010004000dN00000"]
@[expose] def ext_kissat_reorder : List (SigEntry × Nat) :=
  [(("kissat_reorder_impl", [i64], [i64]), 272)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_reorder_sift, hint_kissat_reorder_impl,
    hint_kissat_reorder]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder
