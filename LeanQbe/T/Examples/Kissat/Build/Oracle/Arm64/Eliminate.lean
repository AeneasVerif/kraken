module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X5))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[LeanQbe.T.Arm64.ArmCond.eq]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.flag LeanQbe.T.Arm64.ArmCond.cc), (.slot 0 .w64),
  (.slot 9 .w64), (.slot 13 .w64), (.slot 14 .w64), (.slot 15 .w64), (.slot 6 .w64),
  (.slot 17 .w64), (.slot 18 .w64), (.slot 11 .w64), (.slot 8 .w64), (.slot 7 .w64),
  (.slot 12 .w64), (.slot 5 .w64), (.slot 16 .w64), (.slot 1 .w64), (.slot 4 .w64),
  (.slot 10 .w64), (.slot 3 .w64), (.slot 2 .w64), (.gpr (XRegOrSp.reg (XReg.X15)))]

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

@[expose] def hint_kissat_bve_collect_occurrences : armIsa.Hints := _decH #[
  "X150111213040505050505360606074008190A20053819380B0A3407053C0A340727400140010001400100",
  "6R66D7EF3D2B1254642006R66D7EF3D2B1254642000XukWWyZoyufmZmYL0XWmWWWeWWWWWWWWWW00meYmWaX",
  "eaWYmXWWW00uYWWiXmeeWmfne00+/lw//tzlt/w/z///V00000"]
@[expose] def ext_kissat_bve_collect_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_generate_resolvent_pair : armIsa.Hints := _decH #[
  "YR5F1018120403190D3G0D0H0H095D090607210C0I2I090J0607110J06073K06070D240C0J490E3H0E0101",
  "0954090E07260C0G2G090J0E07160J0E073D0E070E240C0D2D090J140J3D290B094E2E3E2E3E2E3E240E0B",
  "074E24070D1670745B0D8F27EH39F2K47XG201A45B0D8F27EH39FOGG4RH2K6AjG20C345B0D82D630202745",
  "B0D8YCHF2H3YF12DE7X820E3a4645a3D0300005a4645a3DB0D814501005a4645a3DB0D814501000XWcyWZk",
  "jvtcyWWXuaXmuWdWXWWuiWkWdYXWiWZmWmWicWdWZnYL0YWWeWWWWWWWWeWWWWWWaWYWaWWWmWWWWWeWYWXWYW",
  "WWeWWWWW00XWWbWWWWWWWbaWWmqYWYWXaYgXWfWaWaWbWXWWoXbWmamYWYW00YiWndaypoiWWWuWWmWWZWWWWe",
  "WWcXpWWWWWXmWWWaWWZWvmW00ly//m///////mt/++tx/v/ytvhz/b/t/t/n/y/+hyr+/o/x/x/V00000"]
@[expose] def ext_kissat_generate_resolvent_pair : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_clauses : armIsa.Hints := _decH #[
  "X55L1M6N0N19153O19450505053404050O05050D040O0705350J2P1605080708070E56060Q074001500100",
  "74RBM5S9L6T7UJN1Q7ZK10184RBM5S9L6T7UJNMQ08ZK00294RBM5S9L6T7UMQXCOJN109jK10108001023045",
  "0670dcWWcZmWWkXubua/L0YWWWWWWWmYWWWWYWWWW00XWWWWfWeeXWWWWWeWeW00ZYaWWXuWXcWmWyWW00y///",
  "/b/llz/////l/l/V00009689A0B42C"]
@[expose] def ext_kissat_bve_weaken_clauses : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 0),
   (("kissat_delete_binary", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_bve_commit_resolvents : armIsa.Hints := _decH #[
  "bK4V1R1Q9710000M0X00J0J0J0M05040T04070505AJ0N050N0505000O0B094816060721011908010638160",
  "6072101190801063816060721011908010638160607210119080104080B074518080704072E0E19050E040",
  "70S0T09440405050B0506091L070X10E000X10E0E000X11L0702080E0202000031010009060B5E050L0702",
  "0B220J320J01050B0L07050L070J060B51000L071L07050515050M0515053O3L1J0J050405072E0E19000E",
  "05072404190E04241M0407J00150010054U8VARCQ6X2145010274U8VARCQ6X2RX0QM07Y000284UARCQQM8V",
  "6X2RX0P01T88102A4UQMXKN8VARCQ6X2RX0XOOXGT0A2000DQMXGTARCQXOOXN04U8V6X2RX0XKN2Y0X0D2Y0Y",
  "0214D1100FARCQXOOXN0QMXGT4U8V6X2RX0XKN2Y0X0D2Y0Y022Y0X052Y0Y0E14FG102GARCQXOOXN0QMXGT4",
  "U8V6X2RX0XKNXR42Y0X0D2Y0Y022Y0X052Y0Y0E0GG001GARCQXOOXN0QMXGT4U8V6X2RX0XKNXR42Y0X0D2Y0",
  "Y022Y0X052Y0Y0E0GG001GARCQXOOXN0QMXGT4U8V6X2RX0XKNXR42Y0X0D2Y0Y022Y0X052Y0Y0E0GG001GAR",
  "CQXOOXN0QMXGT4U8V6X2RX0XKNXR42Y0X0D2Y0Y022Y0X052Y0Y0E0GG00674U8VARCQ6X2RX0QM07Y0000B4U",
  "QMXKN8VARCQ6X2RX0aOSaPTXOO1LBu210134UQMXKN032001D4U8VARCQ6X2RX0QMaOSaPTXOOaRLXKNaV40Da",
  "k0003G4U8VARCQ6X2RX0QMaOSaPTXOOaRLb04b45XKNaV4b560Gmk0000G4U8VARCQ6X2RX0QMaOSaPTXOOaRL",
  "b04b45XKNaV4b560Gmk0008K4U8VARCQ6X2RX0QMaOSaPTXOOaRLc10bM8b04bV1bNEXKNaV4b56b450Kamk00",
  "0D94U8VARCQ6X2RX0QMe1Le6409k000302007F2303iL22300YWWuXcWYiWWzoWmeWWWXxWWWWWWycWWXxWXuW",
  "WWWWWWWWyWWYiWYyWWauYyXcWtWfmbuYiXkWWWYkzmWWWW/+L0eaWWWmWXWWWWWWWYaeWWenWeWaXWmmWWeWWW",
  "aeWWnYWWWWeWWmWWeWWYWWWWmWWWaWWWXWWWWWWWWWWWWWWW00aWWWWeWWmqWWWWWXWaWWaemamYWmeeWWamWW",
  "YXWeememWeaWWfWWbWWXWWWWeWWWYWWWWmWYmWmWWWmbeXWW00XWeWYWWaWWimWYWWWWWvYWWWWWiYaWWvYaum",
  "WWWWWWWeiWWWaWeaWmWeWcWYWXmWmWiWaWYWWaWcimemWmWW00/p//x/lt++d/////y/p//pklo/x+/dd//ol/",
  "/vz/lklk//lpt/b//m/lz//x/l/+/x//t+//u/+///+Xnlz//V0001B689A0B42CDE"]
@[expose] def ext_kissat_bve_commit_resolvents : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_bve_extend_need : armIsa.Hints := _decH #[
  "D48160925351945050000001E0730010001004A688546D20E4C2015A688546DDE105C1000+hm50mWWWW00e",
  "WWmWG0ckXu00dd/+/+V00000"]
@[expose] def ext_kissat_bve_extend_need : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_unit : armIsa.Hints := _decH #[
  "R4J15140B1U1Q19153D19350505053D0D050R070D0R0714052S0S05300150010224O5S02200064O5S7MHQF",
  "U6L1R6X6101080A10B30450870ZaWWXudbubeK0maWWWWWWW00eYWWWeWeY10XWWWauYWyWW00X///dv///l/l",
  "xT00007689A0B4"]
@[expose] def ext_kissat_bve_weaken_unit : List (SigEntry × Nat) :=
  [(("kissat_delete_binary", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eliminate_variable : armIsa.Hints := _decH #[
  "jC350X10G0M040V0R0L0D1O1E10181505161102031112050505050000360606074805190A25003819380B0",
  "A3E07003C0A3E07271M03030511120H0D0D0D0D0000360606074805190A25003819380B0A3E07003C0A3E0",
  "7271J0J0J0J0J0J0909050D050B090611051945050D0B0B501940000808050708050719061120301940000",
  "8080507080507150J0J0505090509052D100A000A1J0J092935050D000D100D15092509350X035051LI705",
  "053500051T3509500030080019000008090800090R070L0D053E1R07050J0J080B0X102020X1030300030H",
  "090R0750100746060606061106070R070S0S0S0505070R07100P0J0R070000080B08060B0816090I010203",
  "0H060G4819080908080J29080848080808280025050R070R070R070R075S450D0505080R0R1D0D07150507",
  "15090505070595051J0J1M1D340X1040J240R140A04040J05151D0B0J041K110405050505053F0F06373H0",
  "319072E0D301J070000003E0E00070H09070H0E0E0B0G0E0D0D0D08083I0I0J0007320D1907080807020J0",
  "718020B683838380D080B07680D073I0I0D0D0E09070E070X10D0B071D0D7D050B073D07050F1D05240405",
  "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",
  "AMb1UVX4YUXEdFXFlBRUDUX80DbO00244QFX6l1XG5N04800734QmAMm6O1D301003m6O4QmFD0300048nF54Q",
  "5Nn54nKFNX3nL6n9108C00094QnF5nL6n54n7Kn915NnKFNX31D9Y8109AnU34QnF5nL6n54n7Kn915NnKFNX3",
  "0AaG002FnU34QnF5nL6n54n7Kn91oUGoQHp9IoVEpB05NnKFNX31DFaWG100FnU34QnF5nL6n54n7Kn91oUGoQ",
  "Hp9IoVEpB05NnKFNX318FaWG105FnU34QnF5nL6n54n7Kn915NnKFNX3oUGoQHp9IoVEpB00FaG000FnU34QnF",
  "5nL6n54n7Kn91oUGoQHp9IoVEpB05NnKFNX31DFaWG100FnU34QnF5nL6n54n7Kn91oUGoQHp9IoVEpB05NnKF",
  "NX31DFaWG10954Q5Nn54nKFNX305600074Q5Nn54nKFNX3nL6n911D7610074Q5Nn54nKFNX3nL6n91157610X",
  "L040C5097223C7P23HF123DG043872HD3237I423IJ3A3EK39L3613F33B504170357X423511417Z/////V35",
  "70417Z/////V35712351F23511417Z/////V35732351A225EYF2215ZM2215023G7Q2215X5827F317170347",
  "023A3A427625DQA33723F313130343022157225BD23071232LF225012233R22522225A122311221CC231G0",
  "431G32LJ22I41234J7231G0431G32L722771225872236ZI427125F422343221I4223HI227GS2087XD425D2",
  "7E72239dA22791xU52aaXoWXmWgrgWWWWWWWkWlmWdddduWWWWXcWZmWWWWZmWhpWaukdWbWqWWWuWjeWeeeaa",
  "WWWmeeWWWWWWWWuuYsXmWWsuWYWWWXWWWWWWlWbmWWWWWWdWWWWnuXwdWW//wkkcaWaWmmXWWWWYmWWWWWlbua",
  "WWWdoyWXyoWWWWWWWWWkZmWdWytcYiWyWgWWWydWWkXvkiauXuXeqrgW10mXWWWWWWemeWWWeWXWWWWWWWmmaW",
  "WWWWWWmaWWaWWaWWWWWWWWWWeYaWYWWWWWWWWaaWWWmWYYYYWWWWWWaXYWWWWWWeWaWWYWWWemXWWWWWeWWeWY",
  "WWWWWXaWWWWWWWXWWWXWYWYWmWWWYXWWWWWnWmWWWWWWWeWfWWmaeaWWWYWWWWWWWWWWWWmeWWWaWWWWWWWWWW",
  "WWWWW00eWqWWWWgaebWWWaWWqWWWWWaWgYYWamWXWgYWWYmWWeWmWWWYWWWWXYWXeWWWWWWmYYYWWWWXXXXWWW",
  "WWWYWnWWWeemaqYeWXaWWaWWoWeqqaWWamWWWaWWWYWWWWWmmWWWWWmXXeaeWWbXWmWeWWWmeWaWemXWaearYe",
  "oaYWqWXWgXWWqWeWWWWeaXeWYWqYWXeWmWWWWWWW40mWWmYWWWeXWWWWXcWbmYZZZYuYWWWmYWXnWmWWfmWXXW",
  "WeWZYmWWWWWeWWWWWWWWWWaWXXZiWWWWWWWeWWWWWWWYeWWWYWWWWWWWddWWWWXYWWWZmWWWe+WvZuWWWWccYW",
  "WXWWWWWWWYWWWWWWZdWyWWWXpmiWayWWcWWWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqWWWWW00Z/////d",
  "+Z////Xtlr///p/+Z/////p/fuh/s//z/fx//w//vl+////h/xt/zx/yl//////dxuf////yyyy/////xx+z//",
  "/lk/odvl/yn//t/+h/cWdp//owb//t///x////++/////+/zzlplw/ry+l/l/Xkld/t/k/z/tdsrxkxtx+t/z/",
  "hz/+t/l////ltzl/x+tx/zl+////////7000JB689A0B42CDE"]
@[expose] def ext_kissat_eliminate_variable : List (SigEntry × Nat) :=
  [(("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool]), 64),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 576),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 784),
   (("kissat_generate_resolvent_pair", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool]), 80),
   (("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]), 304),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

@[expose] def hint_kissat_eliminate_variable_score : armIsa.Hints := _decH #[
  "YS221D0B041E040D0D0D0D0D38080J16080X12E190E0D0D272019000D0D0E0B1410040D0D0D0D0D36060J1",
  "1060X12419040D0D272819080D0D000B1B0E0B0004040E041D091525050515250X11D0X10E0B05050B0E0E",
  "0D0505051B05040405600150010136245A41E3410156245A4Q6R82DE5420336245XIE103010156245XIEY3",
  "1Y462D0502031Z341510105020G5ZV2305E22500225002250AX051052A51052X251052A51052XC5l//////",
  "///++D16wZemWWXiWhWmyWmWbmXiYZmY20aWWWWWWWXWWeWWWWWWaWXWWWW00fYWWYWWYWWmWaaWWWeWYWWmmW",
  "W80ZWZeWWefWXWWeaYXWWigWXWmeaWXne00X/lucbx//x/hvZ+u/tt///alxZ++///F00010"]
@[expose] def ext_kissat_eliminate_variable_score : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_elim_heap_up : armIsa.Hints := _decH #[
  "P46130D0A0710110H25050A220303091E0E24040A280A4509353000000033F0IH6D15341007F0IH6DS3Q2H",
  "18615741000ZWZiicWZXom50XWWWWWWWWW00mXXWXWeWb00XWXaaYmfWmW00//+/zz/z/XonV00000"]
@[expose] def ext_kissat_elim_heap_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_down : armIsa.Hints := _decH #[
  "X54H1K0D0A071E1G0F28080A2I0K0K01050A50000A220607210107230X10002063B5801050A38400000003",
  "3FEIF6D18341008FEIF6DHG8H54SKQI3158843029X28FEIF6DHG8H54SKQI3026983100iWZsWcXmicWZXom5",
  "0maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWmW00Z//v/+u/lxz/p/XonV00000"]
@[expose] def ext_kissat_elim_heap_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_push : armIsa.Hints := _decH #[
  "Z540180D0A07161233082202070B2005020G0B0706030I2E0E0A1H0G0G09180820000A210A4E093E070X10",
  "G0F0B07020I0XL28080A1K0F0F01000A5E0E0A2306072101072H0X10E03063B5801000A38020G0B0706030",
  "I2E0E0A1H0G0G09180820000A210A4E093EA0015001041X050100034X05X56X7I641E481008X05X56X7I64",
  "XGGXEHX63X121E88104155010005455YE2YGXL641848100855YE2YGXL64YFIYAGYPFYNK3108883029YV855",
  "YE2YGXL64YFIYAGYPFYNK3E369G317455aB6aDI641E48100855aB6aDI64aMGaKHaC3a721E8810G06017075",
  "053CG30734532331136J33I37L35G020F7142G5232122L7222J612270122I33225432211Y02211M2254022",
  "54XN2211K2254022540iWjnmuWeiWWXmWkuWucXmuWeiWWWWiWjnmuWeiWWiXnom50aWWWWWWWWWWWWWWWYWmW",
  "WWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWXeWWb00aWammgXWaWWWmW",
  "ceWeYWmeXWaWWWWaWammgXWaWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x/tt/tuiX/yl//nV00080"]
@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 32)]

@[expose] def hint_kissat_elim_heap_pop : armIsa.Hints := _decH #[
  "XM3K1E0J071D0F0F070022092XL0XL070E230I0B070D1H052E0E0A2G0I0I08050A54040A26000728080721",
  "0X10406003B5E08050A3E0F070560015001026EF7K45DD9E540610012EF7K0210055EF7KX2DX5X2OXL1E5H",
  "100AEF7KX2DX5X2OXLX4HU3K2XFIXDG385EAH302BXLEEF7KX2DX5X2OXLX4HU3K2XFIXDG3460BX2312XJ230",
  "7XT22700XmWkuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXeWmYWaYG0eWmWceWeYWmeXa",
  "YWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuV00010"]
@[expose] def ext_kissat_elim_heap_pop : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_collect_neighbors : armIsa.Hints := _decH #[
  "ZF321G1F1O1H1I1K1XL0Q0M2D0D0X10505050505300000074D0E190A2D0E0D01010519380109075505090D",
  "070705070D070723190D07070303030J0D0707130J0D0707070D0707260D07070D0D09070D070725190705",
  "05050J07150J0707072607271R0X1190B3D6D6D6D340D0B17353407A0016001002JKLXL1620100BDONMMQL",
  "XLJK72BF9G54HIFH26RBe4200CDONMMQLXLJK72BF9G54HIFHPR16Ce4101DDONMMQPRX70LXLJK72BF9G54HI",
  "FH265DXW4200DDONMMQPRX70LXLJK72BF9G54HIFH265DXW4204GXLEDONMMQPRX70LXLJK72BF9G54HIFHXV8",
  "Y0126DGoW820X53aK6JKLXL14301003aK6JKLXL14301003aK6JKLXL14301000XxWWkzxtkzmWWWZWWXWWWsW",
  "WWWWiWWWWmWWWXiWWWWkWZoWufmZmWWrgL0mWaeWWWWWWWemnWYXWaWeWeYWXWWaWaWXWWaWWeWaWWaWWWWWWW",
  "WaWWW00eWYaWWWWWWXaeemXeqYmbWbXeWqWYoYoWqmYoWbaYoWYmaWYmXWWYWWW00vWYcivpcimWWWXWWWWYWW",
  "WWWWWaWWWWWWYWWWWWWWcWXmeeWmfnWWWW00dd/xp//////ytdk/zktw/r/qjl+p/whwh+o/wh/qnwh/w/t/w/",
  "z//x///V00004689A"]
@[expose] def ext_kissat_elim_collect_neighbors : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate_variables : armIsa.Hints := _decH #[
  "eF3O1V1N1T101E1D090B09150575040B0735072509300NA40B0409040J040J090U1J040904090J1M05140X",
  "1040J240Q140A05050J0Q090B091505750D0B073507094D0D0J0M070D0D0D0J0M070D1M07192509050J050",
  "J050X10I0D0J07050Q0Q070E23092XL0XL070D2H0F0B070D0G0U28080A2K0F0F010E0A50000A2206072101",
  "07250X10002063B58010E0A380Q070Q1S0D0J050A2D0E090E0E0E090D0505151J04090J0U0D1E0X10E0J24",
  "0Q1E0A0D0D0J050X1090M09094D0D070Q070925190Q07090E0E0E0J0Q0709051Q0709295E0X1240X1040X1",
  "040X1040X1450J04050B0J150J1509150X10J05050B05090B093D0D3D0D3D0D3D0D050D0B073D0D0507090",
  "B093D0D3D0D3D0D3D0D050D0B073D0D0507150905X600150010074R7O5X09VDTBNF00700009BNF04RJDHE5",
  "X07O9VDT15901009BNF04RJDHE5X07O9VDT149010634R7O5X03DQM3030064R7O5X0XIN9VDT45QM46040474",
  "RXIN9V7O5X0XSXGDT1XK701048XIN4R9V7O5X0XSXGYEXKDT08000094RYFMXIN9V7O5X0XSXGYEXKDT159010",
  "09XIN4R9V7O5X0XSXGYEXKDTYH50900049Z0Q4R9V7O5X0XSXGYEXKDTXIN0900009Z0QXIN4R9V7O5X0XSXGY",
  "EXKDT15901009Z0QXIN4R9V7O5X0XSXGYEXKDT1D9010684R7O5X0XSXGYEXK9VDTXIN14801009Z0Q4R9V7O5",
  "X0XSXGYEXKDTXIN24M9020684R7O5X0XIN9VDTXSXGYEXK3D4M8030074R7O5X0XIN9VDTXSXG2DQ7020084R7",
  "O5X0XIN9VDTXSXGYEXK2DQ8020084R7O5X0XINXSXGYEXK9VDT24M8020084R7O5X0XINXSXGYEXK9VDT24M80",
  "205AaEM4R5X0XSXGYEXK7O9VXINDTaD41QA0102EaEM4R5X0XSXGYEXK7O9VXINDTaD4aSQaNIaR5aOD0EXW00",
  "01CaEM4R5X0XSXGYEXK7O9VXINDTaD4aSQaNI0CXW0005FaEM4R5X0XSXGYEXK7O9VXINDTaD4aSQaNIbGDbIU",
  "b6XL18FnW0100KaEM4R5X0XSXGYEXK7O9VXINDTaD4aSQaNIbGDbIUb6XLbHGbCHb23bSFbQK31E8KnW0302Lc",
  "28aEM4R5X0XSXGYEXK7O9VXINDTaD4aSQaNIbGDbIUb6XLbHGbCHb23bSFbQK3026LXYW031BCdES4R5X0dVL7",
  "O9VDTXSXGYEXKXINaEMe0X20C0000D4Re6UdES5X0dVLaEMe0X27O9VDTXSXGYEXKXIN1DD0100DdES4R5X0dV",
  "L7O9VDTXSXGYEXKXINaEMe0X2e8D0D0006A4R5X0dVL7O9VeQMDTXSXGYEXKXIN24QA020H9g6Q4R7O5X0XIN9",
  "VDTg5DXSXG09000914R01000134RgL47O03000034RgL47O03000734RgL47O153010034RgL47O153010634R",
  "gL47O153010034RgL47O153010F040E5067YB2315F225112327C4470327Z72057b720B702307X42250XP20",
  "57M2271A22722227162271622711Y46YWcWWkdZnmWWXmWZnuyiWWWYWeeWWeWWWWWWWWWWWWWWWWhWWcWWWWW",
  "XmWWWWWWiWWWZWWzmXmiZXmWuiWZWcWuWWWWWWWWWWWuWcWXgreWWWWWiWWWWWWWWW/pneZWWrgqWWbgL0eWaW",
  "WWWWWXYWXWWWWWWWeWmWYXaYWeYWmeXWaWWmWeWXWWYWWaXWeWmaeWWWWWWWWWWWWWWWaXWWWWWWWWaWmXWWXY",
  "aWeYWYWWYWaWWWWWYYWaXYWWWWfYaeWWWXWYWWWWWXWW00aWYmWWWWWqnWWqWWWWWbaWeXXWoXWaXWeaWmYWWg",
  "WbaWqmXfWYmqaWWYaYoWYYXaWWWWmWaWYWmeXWYWbWYWeWmqenYYaXaXaWnWYmWWWXfXWWWnWWoeanYaWWWWmX",
  "eWWWWqmW00YWecZXmmWWWmYXmuiaWWaWWWWWWWWWWWWWWWWWWWWWmWXWWYWWWWWWmWWWWWeaWWmXWWimWmaXWm",
  "YeaWXmYWiWWWWWWWWWmWeWYWeWWXWWWWWaWWWWWWWWWWaWWXWaWWWmWWW00Zlp/ul////+Yy/+Z/////msnlzz",
  "+xz/py/dt+lx//f/qt+o/zb/w+ttl/xtwx/xvydz//+l/sdx+/ly/uiWZh/l++dkzxxpytyp+y/ul///ybzx/+",
  "z/wxlszxsWWd+lyd///+Y//V0003B689A0B42CDE"]
@[expose] def ext_kissat_eliminate_variables : List (SigEntry × Nat) :=
  [(("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_elim_heap_push", [i64, i64, i32], [i64]), 112),
   (("kissat_elim_collect_neighbors", [i64, i32], [i64]), 48),
   (("kissat_eliminate_variable", [i64, i32], [i64]), 1040)]

@[expose] def hint_kissat_has_elim_candidates : armIsa.Hints := _decH #[
  "D2E10180934190D0D0D0J19050730015001003A8806E15301014A8806EC50400000eWhWL0XWYXWW00mnWmY",
  "00aXW00kkz+/xV00000"]
@[expose] def ext_kissat_has_elim_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate : armIsa.Hints := _decH #[
  "YU3O150705051514051405051B0515052D0X1040B05050B04040D050434052E101809053D190505050J190",
  "4070515150905150B05050Q0Q1J1810090B091D0D7D0E0B073D070J05441D0D0B040D0B14040904041E040",
  "40D0D090D0J0J150905D00150010034R7O5Q153010144R7OOX25Q04000144R7OOX25Q144010234R7OOX203",
  "000164R7OOX2XL8XJ0XHE146010174R7OOX2XL8XJ0XHEXO407000644R7OYJQYK504000064R7OYJQYK5YP0Y",
  "N81D6010064R7OYJQYK5YP0YN81E6010644RZK5ZJQ7O1D4010254RZK5ZJQ7OZUD145010144RZK5ZJQ7O040",
  "00704095067K230752057YB22500231732251XN2097356V5l/////////++D16mWWWWWWgYWcWXgreWWgWYYW",
  "WWmWsWgmoWWWWaWom50aWWYWaWWWWWYWWWWeYWaYWWWWWWWWWWWWa00bWeWaYYWWXWYmWWWXfWmWWWXXYXWXWW",
  "WWWamWWWW00YWeWWXWWWWWWWWWWeYWWWWXqWWWYWX00lxr/l/txx/+y/ul///yb+/ll/yzxz/z///yZY/+//yV",
  "0XWWWWWWWWWWWWWWWWWWWW0023689"]
@[expose] def ext_kissat_eliminate : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_scale_delta", [i64, i64], [i64]), 32),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 976),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_eliminate_variables", [i64, i64], [i64]), 1168),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 912)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_bve_collect_occurrences,
    hint_kissat_generate_resolvent_pair, hint_kissat_bve_weaken_clauses,
    hint_kissat_bve_commit_resolvents, hint_kissat_bve_extend_need, hint_kissat_bve_weaken_unit,
    hint_kissat_eliminate_variable, hint_kissat_eliminate_variable_score,
    hint_kissat_elim_heap_up, hint_kissat_elim_heap_down, hint_kissat_elim_heap_push,
    hint_kissat_elim_heap_pop, hint_kissat_elim_collect_neighbors,
    hint_kissat_eliminate_variables, hint_kissat_has_elim_candidates, hint_kissat_eliminate]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 0),
   (("kissat_delete_binary", [i64, i32, i32], []), 0),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 576),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 784),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("kissat_scale_delta", [i64, i64], [i64]), 32),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 976),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 912)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate
