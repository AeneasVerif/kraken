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
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X11)),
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
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 9 .w64), (.slot 13 .w64), (.slot 14 .w64),
  (.slot 15 .w64), (.slot 6 .w64), (.slot 11 .w64), (.slot 16 .w64), (.slot 18 .w64),
  (.slot 8 .w64), (.slot 7 .w64), (.slot 12 .w64), (.slot 5 .w64), (.slot 17 .w64),
  (.slot 1 .w64), (.slot 4 .w64), (.slot 10 .w64), (.slot 2 .w64), (.slot 3 .w64)]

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
  "bM4N1R1Q9710000M0V0J0J0J0M05040T0407050504048J0504050505000O0B481606072101190801063816",
  "06072101190801063816060721011908010638160607210119080104080B074518080704072E0E19050E04",
  "070S0T440405050B0501091L070X00E000X00E0E000X01L070E08060E0E000032020009010B5D050L070D0",
  "B03030D0J3D0J02050B0L07050L070J010B52000L071L07050515050M0515053O3L1J0J050405072D0D190",
  "E0D05072404190D04241M0407J00150010054U8NARCQ6X1145010274U8NARCQ6X1RVQM07Y000284UARCQQM",
  "8N6X1RVP01T88102A4UQMXKX28NARCQ6X1RVXOOXGT0A2000DXGTQMARCQXOOXN04U8N6X1RVXKX22Y0X0D2Y0",
  "Y0214D2100FARCQXOOXN0XGTQM4U8N6X1RVXKX22Y0X0D2Y0Y022Y0X052Y0Y0E14FX0101GARCQXOOXN0XGTQ",
  "M4U8N6X1RVXKX2XQ42Y0X0D2Y0Y022Y0X052Y0Y0E0GX0001GARCQXOOXN0XGTQM4U8N6X1RVXKX2XQ42Y0X0D",
  "2Y0Y022Y0X052Y0Y0E0GX0001GARCQXOOXN0XGTQM4U8N6X1RVXKX2XQ42Y0X0D2Y0Y022Y0X052Y0Y0E0GX00",
  "01GARCQXOOXN0XGTQM4U8N6X1RVXKX2XQ42Y0X0D2Y0Y022Y0X052Y0Y0E0GX000674U8NARCQ6X1RVQM07Y00",
  "00B4UQMXKX28NARCQ6X1RVaNSaOTXOO1LBu210034UQMXKX2032001D4U8NARCQ6X1RVQMaNSaOTXOOaPLXKX2",
  "aT40Dak0003G4U8NARCQ6X1RVQMaNSaOTXOOaPLaU4b25XKX2aT4b310Gmk0000G4U8NARCQ6X1RVQMaNSaOTX",
  "OOaPLaU4b25XKX2aT4b310Gmk0008L4U8NARCQ6X1RVQMaNSaOTXOOaPLbV0bNEbK8aU4bT2bL6XKX2aT4b31b",
  "250LfWk000D94U8NARCQ6X1RVQMdVLe4409k0004040D3007XQ230712250eQ22500XWWiWpWXcWWkvWeaWWWW",
  "zmWWWWWkWWWWzmWyWWWWWWWWWkWWfmWhmWWpWhmauYyXcWtWfmbuWWYkyWWWWW/+L0aYWWWeWWmWWWWWWXYaWW",
  "aemaWYWmeeWWaWWWYaWWenWWWXWWYWWXWWWeWWWYWWWWmWWWaWWWWWWWWWWWWWW00YWWWWaWWegWWWWWWmYWWY",
  "aeYeXWeaaWWYeWWXWmaaeaeWWmWXaWWqWWaWWWXWWWWeWWWYWWmWmWWWmbeXWW00maWXWWYWWceWXWWWWWinWW",
  "WWWcXYWWinYieWWWWWWWacWWWmXWmYWXWWuWeWcWYWXmWmWeWaWcimemWmWW00lv//z/tx/lZ/////+lv//vtd",
  "vlz/lpp//vd//y+/ttdtl/+k/yt/+Zz/t//lz//x/l/+/x/+/+///+Xnlz//V0001B689A0B42CED"]
@[expose] def ext_kissat_bve_commit_resolvents : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_bve_extend_need : armIsa.Hints := _decH #[
  "D48160925351945050000001E0730010001004A688546D20E4C2015A688546DDE105C1000+hm50mWWWW00e",
  "WWmWG0ckXu00dd/+/+V00000"]
@[expose] def ext_kissat_bve_extend_need : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_unit : armIsa.Hints := _decH #[
  "R4J15140B1U1Q19153D19350505053000050R070D0R0714052S0S05300150010224O5S02200064O5S7MHQF",
  "U6L1R6X6101080A10B30450870ZaWWXudbubeK0maWWWWWWW00eYWWWeWeY10XWWWauYWyWW00X///dv///l/l",
  "xT00007689A0B4"]
@[expose] def ext_kissat_bve_weaken_unit : List (SigEntry × Nat) :=
  [(("kissat_delete_binary", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eliminate_variable : armIsa.Hints := _decH #[
  "jA350X00H0Q040V0R0L0D1O1E10181505161102031112050505050000360606074805190A25003D193D0B0",
  "A3E070D3C0A3E07271Q03030511120D000000000000360606074805190A25003819380B0A3E07003C0A3E0",
  "7271J0J0J0J0J0J0909050D050B09081605194505000B0B5D194D0D000005070005071908162D3D194D0D0",
  "0000507000507150J0J0505090509052D100A000A1J0J092935050D000D100D15092509350X135051LI705",
  "053500051T3509500030080019000008090800090R070L0D053E1R07050J0J0D0B0X001010X00202000203",
  "50100748080808081608070R070S0S0S0505070R071D0P0J0R070D0D000B00080B0018090G06010203080H",
  "4019000900000J29000040000000200D25050R070R070R070R075S750005050D0O0O1D0D07150507150905",
  "05070595051J0J1O1D340X0040J240R150A05050J05151D0B0J041G12040R0R0R0X30X33O0O01373H03190",
  "72E05301J070000003E0E00070H09070H0E0E0B0I000K0K0K0E0E3F0F0J0807360D19070E0E07060J07170",
  "50B4E0E063636360D0E0B076E0D073F0F05050E09070E070X0050B1D0D7D050B073D07050O1D0524040515",
  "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",
  "AQb1UVX5YUXFdFXG0AbO002D4MFX7l2R5NX0X6AQb1UVX5YUXFdFXGlBOUDUXA0DbO00244MFX7l2R5N048007",
  "34MmAOm6Q1D301003m6Q4MmFD0300049nFX34M5Nn54nKOnDRNX4nL1n9209C000A4MnFX3nL1n54n7Gn925Nn",
  "KOnDRNX415AY8108BnU34MnFX3nL1n54n7Gn925NnKOnDRNX40BaG002HnU34MnFX3nL1n54n7Gn92p2KoUIoQ",
  "Hp9FoV0pB85NnKOnDRNX41DHeWG100HnU34MnFX3nL1n54n7Gn92p2KoUIoQHp9FoV0pB85NnKOnDRNX41EHeW",
  "G105HnU34MnFX3nL1n54n7Gn925NnKOnDRNX4p2KoUIoQHp9FoV0pB80HaG000HnU34MnFX3nL1n54n7Gn92p2",
  "KoUIoQHp9FoV0pB85NnKOnDRNX41DHeWG100HnU34MnFX3nL1n54n7Gn92p2KoUIoQHp9FoV0pB85NnKOnDRNX",
  "41DHeWG10864M5Nn54nKOnDRNX406600084M5Nn54nKOnDRNX4nL1n921D8610084M5Nn54nKOnDRNX4nL1n92",
  "1X38610XI040C50A7J23C7823GF123DG043872HD3237I423IJ3A3EK39L3613F33B504170357X423511417Z",
  "/////V3570417Z/////V35712351F23511417Z/////V35732351A225EYF2215ZK2215023H7Q2215X623A3A",
  "425623DQA32721F311110341022157225BD230712333F225012232R22532225A12211122ICQ22I41234L72",
  "31F0431F333722571223872216ZJ225F422143221I4223GI227HS2097XD425D27E72279d322791xK52aaXo",
  "WXmWgrgWWWWWWZmZyWXvvukWWWWXcWZmWWWWZmWhpWpXuyWqYmWWZWXrWXXXWmmWWYXXWWWWWWWWXnmbiZWWXj",
  "mWaWWWYWWWWWW+WhWWWWWXuWWWakWknuWd/+ppnnWXWaaWeWWWWqWWWWWZvkaWWWdoyWXyoWWWWWWWWWkZmWdW",
  "ytcYiWyWgWWWydWWkXvkiauXuXeqrgW10mXWWWWWYaYWWWYWWeWWWWWWmmaWWWWWWWmaWWaWWeWWWWWWWWWXWe",
  "mWeWWWWWWWWmmWWWWWaaaaWWWWWWeYaWWWWWWmWeWWaWWWnWWWWWYWWYWWmWWWWWfWWWWWWWWeWWWeWmWmaWWW",
  "WmeWWWWnWmWWWWWWWeWfWWmaeaWWWYWWWWWWWWWWWWmeWWWaWWWWWWWWWWWWWWW00eWqWWWWnYXeWWXWWbWWWW",
  "WaegYYWamWXWgYWWYmWbWYWWWWeWWWWaeWbWWWWWWYWeeeWWWWYYYYWWWWWWaXYWWWmnWfeamWYeWWeWWYbbXW",
  "WXaWWWXWWWWmWWWWaaWWWWWaWegXYWWXeeaWYWWemeWaWemXWaearYeoaYWqWXWgXWWqWeWWWWeaXeWYWqYWXe",
  "WmWWWWWWW40mWWmYWWWeeWWWWfmXiWmuuusYWWWmYWXnWmWWfmWXXWXWWigWWWWWXWWWWWWWWWWWmWaajmWWWW",
  "WWWmWWWWWWWamWWWaWWWWWWWkkWWWemWWWyWWWYdmce+WWWWXnmmWWeWWWWWWWmWWWWWWvudWWWXpmiWayWWcW",
  "WWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqWWWWW00Z/////d+Z///+jxzl//y//m/////plfuh/s//z/fx",
  "//w//r/x///zl/k//tl/n//////y/lXd////vvvv/////ttzx//++z/alo//vZ//l//vmXy//ysnl/z///+///",
  "//tt/////t/lhyx+tzldp/x//kld/t/k/z/tdsrxkxtx+t/z/hz/+t/l////ltzl/x+tx/zl+////////7000J",
  "B689A0B42CED"]
@[expose] def ext_kissat_eliminate_variable : List (SigEntry × Nat) :=
  [(("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool]), 64),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 576),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 800),
   (("kissat_generate_resolvent_pair", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool]), 80),
   (("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]), 304),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

@[expose] def hint_kissat_eliminate_variable_score : armIsa.Hints := _decH #[
  "YS221D0B041E040D0D0D0D0D38080J16080X02E190E0D0D272019000D0D0E0B1410040D0D0D0D0D36060J1",
  "1060X02419040D0D272819080D0D000B1B0E0B0004040E041D091525050515250X01D0X00E0B05050B0E0E",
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
  "X5421K0D0A071E1H0F28080A2I0K0K01050A50000A2306072101072G0X00001063B5801050A38400000003",
  "3FEIF6D18341008FEIF6DHH8254SKQI3158843029X28FEIF6DHH8254SKQI3016983100iWZsWcXmicWZXom5",
  "0maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWmW00Z//v/+u/lxz/p/XonV00000"]
@[expose] def ext_kissat_elim_heap_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_push : armIsa.Hints := _decH #[
  "Z540180D0A07161233082202070B2005020G0B0706030I2E0E0A1H0G0G09180820000A210A4E093E070X00",
  "H0F0B07020G0X328080A1K0F0F01000A5E0E0A2306072101072I0X00E01063B5801000A38020G0B0706030",
  "I2E0E0A1H0G0G09180820000A210A4E093EA0015001041X050100034X05X56X7I641E481008X05X56X7I64",
  "XGGXEHX63X121E88104155010005455YE2YGX3641848100855YE2YGX364YFGYAHYPFYNK3108883029YV855",
  "YE2YGX364YFGYAHYPFYNK3E169G317455aB6aDI641E48100855aB6aDI64aMGaKHaC3a721E8810G06017075",
  "053CG30734532331136J33I37L35G020F7142G5232122L7222J612270122I33225432211Y02211M2254022",
  "54XN2211K2254022540iWjnmuWeiWWXmWkuWucXmuWeiWWWWiWjnmuWeiWWiXnom50aWWWWWWWWWWWWWWWYWmW",
  "WWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWXeWWb00aWammgXWaWWWmW",
  "ceWeYWmeXWaWWWWaWammgXWaWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x/tt/tuiX/yl//nV00080"]
@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 32)]

@[expose] def hint_kissat_elim_heap_pop : armIsa.Hints := _decH #[
  "XM3K1E0J071D0X30X3070026092F0F070E210I0B070D13052E0E0A2G0I0I08050A54040A2200072808072H",
  "0X00408003B5E08050A3E0X3070560015001026EX37K45DD9E540610012EX37K0210055EX37KX2DX5X2OF1",
  "E5H100AEX37KX2DX5X2OFX43U1K6XFIXDG385EAH302BXLEEX37KX2DX5X2OFX43U1K6XFIXDG3480BX2312XQ",
  "2307XM22700XmWkuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXeWmYWaYG0eWmWceWeYWm",
  "eXaYWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuV00010"]
@[expose] def ext_kissat_elim_heap_pop : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_collect_neighbors : armIsa.Hints := _decH #[
  "ZH321G1F1O1H1I1K1X30Q0M2D0D0X00505050505300000074D0E190A2D0E0D01010519380109075505090D",
  "070705070D070723190D07070303030J0D0707130J0D0707070D0707260D07070D0D09070D070725190705",
  "05050J07150J0707072607271R0X0190B1D0D0E6E6E6D340D0B17353407A0016001002JKLX31620100BDON",
  "MMQLX3JK72BF9G54HIFH26RBe4200CDONMMQLX3JK72BF9G54HIFHPR16Ce4101DDONMMQPRX70LX3JK72BF9G",
  "54HIFH265DXW4200DDONMMQPRX70LX3JK72BF9G54HIFH265DXW4204GXLEDONMMQPRX70LX3JK72BF9G54HIF",
  "HXV8Y0126DGoW820X53aK6JKLX314301003aK6JKLX314301003aK6JKLX314301000XxWWkzxtkyWWWWZWWXW",
  "WWsWWWWWiWWWWmWWWXiWWWWkWZoWufmZmWWrgL0mWaeWWWWWWWemnWYXWaWeWeYWXWWaWaWXWWaWWeWaWWaWWW",
  "WWWWWaWWW00eWYaWWWWWWXaeemXeqYmbWbXeWqWYoYoWqmYoWbaYoWYmaWYmXWWYWWW00vWYcivpcimWWWXWWW",
  "WYWWWWWWWaWWWWWWYWWWWWWWcWXmeeWmfnWWWW00dd/xp//////ytdk/zktw/r/qjl+p/whwh+o/wh/qnwh/w/",
  "t/w/z//x///V00004689A"]
@[expose] def ext_kissat_elim_collect_neighbors : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate_variables : armIsa.Hints := _decH #[
  "eF3Q151N1T101E1D090B150575040B0735072509300NA40B0409040J040J090U1J040904090J1M05140X00",
  "40J240O140A04040J0O090B1505750D0B073507094D0D0J0M070505050J0M070D1M07192509050J050J050",
  "X00I0D0J07050O0O070E22092X30X3070D230F0B070D0H0U28080A2K0F0F010E0A50000A2506072101072G",
  "0X00005063B58010E0A380O070O1S0D0J050A2D0E090E0E0E090D05051X11J04090J0U0D1E0X00E0J240O1",
  "50A05050J050X0090M09094D0D070O070925190O07090E0E0E0J0O0709051O0709295E0X0240X0040X0050",
  "X0040X0440J0D050B0J150J1509150X00J05050B05090B15050E0E3E0E3E0E3E0E04050B0735050407090B",
  "15050E0E3E0E3E0E3E0E04050B0735050407150905X600150010074R7Q5V9X2DTBNF00700009BNF04RJDHE",
  "5V7Q9X2DT15901009BNF04RJDHE5V7Q9X2DT149010534R7Q5V35OM3030064R7Q5VXHN9X2DT45OM46040474",
  "RXHN9X27Q5VXRXHDT1XK701048XHN4R9X27Q5VXRXHYDXKDT08000094RYEMXHN9X27Q5VXRXHYDXKDT159010",
  "09XHN4R9X27Q5VXRXHYDXKDTYG50900049YVO4R9X27Q5VXRXHYDXKDTXHN0900009YVOXHN4R9X27Q5VXRXHY",
  "DXKDT15901009YVOXHN4R9X27Q5VXRXHYDXKDT1D9010584R7Q5VXRXHYDXK9X2DTXHN1480100AYVO4R9U9X2",
  "7Q5VXRXHYDXKDTXHN24MA020684R7Q5VXHN9X2DTXRXHYDXK3D4M8030074R7Q5VXHN9X2DTXRXH2DO7020084",
  "R7Q5VXRXHXHN9X2DTYDXK2DO8020084R7Q5VXHNXRXHYDXK9X2DT24M8020084R7Q5VXHNXRXHYDXK9X2DT24M",
  "80205AaCM4R5VXRXHYDXK7Q9X2XHNDTaB41OA0102EaCM4R5VXRXHYDXK7Q9X2XHNDTaB4aQOaLIaP5aMD0EXW",
  "0001CaCM4R5VXRXHYDXK7Q9X2XHNDTaB4aQOaLI0CXW0005FaCM4R5VXRXHYDXK7Q9X2XHNDTaB4aQOaLIbEDb",
  "GUb4X318FnW0100KaCM4R5VXRXHYDXK7Q9X2XHNDTaB4aQOaLIbEDbGUb4X3bFHbA3b02bQFbOK31E8KnW0302",
  "Lc08aCM4R5VXRXHYDXK7Q9X2XHNDTaB4aQOaLIbEDbGUb4X3bFHbA3b02bQFbOK3056LXYW031BCdCS4R5VdTL",
  "7Q9X2DTXRXHYDXKXHNaCMdUX10C0000D4Re4UdCS5VdTLaCMdUX17Q9X2DTXRXHYDXKXHN1DD0100DdCS4R5Vd",
  "TL7Q9X2DTXRXHYDXKXHNaCMdUX1e6D0D0006B4R5VdTL7Q9U9X2eOMDTXRXHYDXKXHN24OB020H9g4O4R7Q5VX",
  "HN9X2DTg3DXRXH09000714R01000134RgJD7Q03000034RgJD7Q03000734RgJD7Q143010034RgJD7Q143010",
  "534RgJD7Q143010034RgJD7Q143010F040E5067E2307XP2315F225112327C4470327Z42057aT2250920B7Y",
  "V2057M2271A22722227142271422711Y16XWZWWdZnuWWWcWWkdZmWWWYWeeWWeWWWWWWWWWWWWWWWbmWZWWWW",
  "WWuWWWWWWcWWWXmWkuWucXmuWicWXmZWiWWWWWWWWWWWiWZWWrgqWWWWXmWWWWWWWWZ+kbWiWYrgmWbgL0aWYW",
  "WWWWWaeWaWWWWWWeWmWYXaYWeWeaWmYWWeWaWWmWXWWYWmaWeYaWWWWWWWWWWWWWWWYWmWWWWWWWYWeWmWWnYW",
  "aXWXWWXWYWWWWWeeWmaeWWWWaenWWWWaWeWWWWXWW00YWXeWWWWWoaWYmWWWWXaWeXXWoXWaaaYWeXWWbWYoWg",
  "eWqmXegYWWXYXfWXXWoWWWWeWYWXWeaWmXWYmXWaWegaenXYWoWoWemXeWWWXaaWWYaWYfWoaemWWWYWbWWWWa",
  "mW00XWaZXmueWWYWecZXmmWaWWWWWWWWYWWWWWWWWWWWeWWmWXWWWWWWeWWWWWaYWWeWmWceWeYWmeXaYWWuXW",
  "cWWWWWWWWWeWaWXWaWWWmWWWWmWWWWWWWWWWmWWaWmWWYWWW00Xtv/yd////+hp/ul////ysnlzz+xz/pppx/d",
  "z//q/wh/fl+o/zlhxt/zxzj/zy+Z+///d/xZz/lt+lycWXr/t/lZtkzzv+h+f/klyd///yttl/xt/hj+xtkuWW",
  "/v/m////o//V0003B689A0B42CED"]
@[expose] def ext_kissat_eliminate_variables : List (SigEntry × Nat) :=
  [(("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_elim_heap_push", [i64, i64, i32], [i64]), 112),
   (("kissat_elim_collect_neighbors", [i64, i32], [i64]), 48),
   (("kissat_eliminate_variable", [i64, i32], [i64]), 1056)]

@[expose] def hint_kissat_has_elim_candidates : armIsa.Hints := _decH #[
  "D2E10180934190D0D0D0J19050730015001003A8806E15301014A8806EC50400000eWhWL0XWYXWW00mnWmY",
  "00aXW00kkz+/xV00000"]
@[expose] def ext_kissat_has_elim_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate : armIsa.Hints := _decH #[
  "YU3O150705051514051405051B0515052D0X0040B05050B04040D050434052E101809053D190505050J190",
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
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_eliminate_variables", [i64, i64], [i64]), 1184),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896)]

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
   (("kissat_find_gates", [i64, i32, i32, i32], []), 800),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("kissat_scale_delta", [i64, i64], [i64]), 32),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate
