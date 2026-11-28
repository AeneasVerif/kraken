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
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X4))]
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
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.flag LeanQbe.T.Arm64.ArmCond.cc), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 11 .w64), (.slot 13 .w64), (.slot 14 .w64),
  (.slot 15 .w64), (.slot 3 .w64), (.slot 17 .w64), (.slot 18 .w64), (.slot 12 .w64),
  (.slot 1 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 10 .w64), (.slot 6 .w64),
  (.slot 16 .w64), (.slot 9 .w64), (.slot 5 .w64), (.slot 2 .w64), (.slot 4 .w64)]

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

@[expose] def hint_full_bve_collect_m7 : armIsa.Hints := _decH #[
  "X150111213040505050505360606074008190A20053819380B0A3407053C0A340727400140010001400100",
  "6R66D7EF3D2B1254642006R66D7EF3D2B1254642000XukWWyZoyufmZmYL0XWmWWWeWWWWWWWWWW00meYmWaX",
  "eaWYmXWWW00uYWWiXmeeWmfne00+/lw//tzlt/w/z///VXWmbWWeYmeWbWYWWW00000"]
@[expose] def ext_full_bve_collect_m7 : List (SigEntry × Nat) := []

@[expose] def hint_full_bve_resolve_pair : armIsa.Hints := _decH #[
  "YF5F101813040G190D3H0D0I0I095D09220C0J2J090K120K3116070D240C0K490E320E0J0J095409260C01",
  "21090K160K3D1E070E240C0D2D090K140K3D290B094E2E3E2E3E2E3E240E0B074E24070D1690745B0D8F37",
  "EHG9F2147XG201A45B0D8F37EHG9FG4RIOH216ArG201B45B0D8F37EHG9FG4RIOHU611BrG108345B0D82D63",
  "0202745B0D8F3HGYAJY722DE7YG201845B0D8F3HGYAJY72YDE1D8YG10A3ZQ645ZPD0300005ZQ645ZPDB0D8",
  "14501005ZQ645ZPDB0D814501000eXtWWxpkjvtWWWkXWicWWyYWuidWZnWmcWWyYWuidWZnYL0mWYWWWWWWWW",
  "YWWWWWWaWWmmWXWWWWWaWaWWmmWXWWWWW00eWXeWWWWWWXfWWabWmYWWegXWmYWYWYmYWWegXWmYWYW00pWafv",
  "daypWWWcWWaWWWiWWeWZWvmWWWWWiWWeWZWvmW00Z/d/yd//////yb//tr+/v//lhz+/x/x/u/v//lhz+/x/x/",
  "VuWZuWWWWWWZwWWegXWcWWmqYXWaWaWdWcWWmqYXWaWaW00000"]
@[expose] def ext_full_bve_resolve_pair : List (SigEntry × Nat) := []

@[expose] def hint_full_bve_weaken : armIsa.Hints := _decH #[
  "X55L1M6N0N19153O19450505053404050O05050D040O0705350K2P1605080708070E56060Q074001500100",
  "74RBM5S9L6T7UJN1Q7ZK10184RBM5S9L6T7UJNMQ08ZK00294RBM5S9L6T7UMQXCOJN109jK10108001023045",
  "0670dcWWcZmWWkXubua/L0YWWWWWWWmYWWWWYWWWW00XWWWWfWeeXWWWWWeWeW00ZYaWWXuWXcWmWyWW00y///",
  "/b/llz/////l/l/VZWWWWwWmmYWWWWWmWmW00009689A0B42C"]
@[expose] def ext_full_bve_weaken : List (SigEntry × Nat) :=
  [(("full_extend_push_cl", [i64, i32, i32], [.bool]), 0),
   (("full_delete_binary", [i64, i32, i32], []), 0)]

@[expose] def hint_full_bve_commit_res : armIsa.Hints := _decH #[
  "bA4V1R1Q9710000M0X00K0K0K0M05040T04070505AK0N050N0505000O0B094816060721011908010638160",
  "6072101190801063816060721011908010638160607210119080104080B07451808072E0E19050E04070S0",
  "T09440405050B050E091X100080X10000080X112060802020000310100090E0B5E050L07020B220K320K01",
  "050B050K0E0B51000L071L07050515050M0515053O3L1K0K050405072E0E19000E05072404190E04241M04",
  "07L00150010054U8VARCQ6X2145010274U8VARCQ6X2RX0QM07Y000284UARCQQM8V6X2RX0P01T88102A4UQM",
  "XKNXOO8VARCQ6X2RX0XGT0A2000DARCQXOOXN0QMXGT4U8V6X2RX0XKN2Y0X0D2Y0Y0214DG100FARCQXOOXN0",
  "QMXGT4U8V6X2RX0XKN2Y0X0D2Y0Y022Y0X052Y0Y0E14FG102GARCQXOOXN0QMXGT4U8V6X2RX0XKNXR42Y0X0",
  "D2Y0Y022Y0X052Y0Y0E0GG001GARCQXOOXN0QMXGT4U8V6X2RX0XKNXR42Y0X0D2Y0Y022Y0X052Y0Y0E0GG00",
  "1GARCQXOOXN0QMXGT4U8V6X2RX0XKNXR42Y0X0D2Y0Y022Y0X052Y0Y0E0GG001GARCQXOOXN0QMXGT4U8V6X2",
  "RX0XKNXR42Y0X0D2Y0Y022Y0X052Y0Y0E0GG003EARCQXOOXN0QMXGT4U8V6X2RX0XKNa342Y0X0D2Y0Y020EG",
  "00274U8VARCQ6X2RX0QM07Y0000B4UQMXKNaMSaNTXOO8VARCQ6X2RX01LBQ101C4UQMXKNaMSaNTXOO8VARCQ",
  "6X2RX0aPL0CQ00034UQMXKN032001D4UaMSaNTXOO8VARCQ6X2RX0QMaPLXKNaT40Dam6002G4UaMSaNTXOO8V",
  "ARCQ6X2RX0QMaPLaU4b25XKNaT4b3E0Gom6000G4UaMSaNTXOO8VARCQ6X2RX0QMaPLaU4b25XKNaT4b3E0Gom",
  "6007K4UaMSaNTXOO8VARCQ6X2RX0QMaPLbR0bG6aU4bP1bH8XKNaT4b3Eb250Kaum600B94U8VARCQ6X2RX0QM",
  "dNLdS409k000302007F2303i322300eWZWauWfmWZseYXWWWWZsWWWWkZWWWzmWyWWWWWWWZmWWauYyWWauYyX",
  "cWtWfmbuYiXkWWWYkzmWWWW/+L0XWmWWYWWaWWWWWWWmemWWnWmYWmeeWWaWWWYWWagWWWXWWYWWeWWYWWWWmW",
  "WWaWWWXWWWWWWWWWWWWWWW00mWWWXWWYYmWWWWWeWeWWemeXWeaaWWYeWWWeYYXYWXWmWXWWbWWXWWWWeWWWYW",
  "WWWmWYmWmWWWmbeXWW00aXWWeWWmWXoWWeWWWWXoaWWWcXYWWinYieWWWWWXXmWWWeWaWmWeWcWYWXmWmWiWaW",
  "YWWaWcimemWmWW00Z+l//lz+/xu//////d/d//c/lz/lpp//vd///lxxzx/z+llz//m/lz//x/l/+/x//t+//u",
  "/+///+Xnlz//VXmWWmYXWadWWWWWWuWuWWvWmYWmiiWWcuWWWmaaYaWYXmmYWWlWmYWWaWmWXWaWWeXWWdWXWW",
  "WX+kmYWW0001B689A0B42CDE"]
@[expose] def ext_full_bve_commit_res : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("full_add_bin_m6", [i64, i32, i32], [i64]), 192),
   (("full_add_unit", [i64, i32], [.bool]), 128)]

@[expose] def hint_full_bve_ext_need : armIsa.Hints := _decH #[
  "D48160925351945050000001E0730010001004A688546D20E4C2015A688546DDE105C1000+hm50mWWWW00e",
  "WWmWG0ckXu00dd/+/+VuWXWX00000"]
@[expose] def ext_full_bve_ext_need : List (SigEntry × Nat) := []

@[expose] def hint_full_bve_weaken_unit_fid : armIsa.Hints := _decH #[
  "P4K15140B1U1Q19153D19350505053D0D050D0R0714052S0S05400150010224O5S02200064O5SHQFU6L7M1",
  "R6XI10174O5SHQFU6L7MKR07XI001080A10B30450870imWXudbubeK0YWWWWWWWW00XWWWWeWeY10aWWauYWy",
  "WW00d//y////l/lxTZWWWWmWma20007689A0B4"]
@[expose] def ext_full_bve_weaken_unit_fid : List (SigEntry × Nat) :=
  [(("full_delete_binary", [i64, i32, i32], []), 0)]

@[expose] def hint_full_bve_var_m7 : armIsa.Hints := _decH #[
  "iT350X10H0T0D0E0O0U0M1Q10181615051112030J1112050505050505360606074008190A20053819380B0",
  "A3E07053C0A3E07271T03030D11120J050505050505360606074008190A20053819380B0A3E07053C0A3E0",
  "7271K0K0K0K0K0K0909050D050B090611051945050D0B0B501940000808081507190112092630194606080",
  "8081507150K0K0505090509052D100A000A1K0K092935050D000D100D15092509350535051VI7050535000",
  "51X03509500030080019000008090800090V0D053E100K0K0U0B0X101010X10M0205020J09561607450505",
  "0L0L1805070N0N0N000007150P0K0505080B08060B0816090G0102030J060H4819080908080K2908084808",
  "0808280525050O075O075O075N450D05050U0L0L1D0D0715050715090505070595051K0K1M1D340X1040K2",
  "40O140A04040K05151D0B0K031I16030505050F0F3X30X308373J021907072D053E1K070E0E0E3D0D0E070",
  "J09070J0D0D0B0H0E0505050D0D3G0G0K0507310019070D0D07010K0717000B07603030300D000B07600D0",
  "73G0G05050D09070D070X1050B071D0D750D0B073507050X31D052303051505XM001500101LAT4RNX4VX5X",
  "0JX0X6545X29HFX7HQEUDOJX8UX9SXABXBCXCQXDLXE7XF1XGLccdP100OX0X64RHQATXG6JDJX8X42X21NX4V",
  "X5545X29HFX7EUDOUX9SXABXBCXCQXDLXE7XF25EOXpdW9200OX0X64RHQATXG6JDJX8X42X21NX4VX5545X29",
  "HFX7EUDOUX9SXABXBCXCQXDLXE7XF25EOXpdW920BL4R545X2NX4VX5X0X6YUXGAT9HFX7HQEUDOJX8UX9SXAB",
  "XBCXCQXDLXE7XF1SLccbM100QYUXGZJ6Z13ATZ7JZ62Z414RNX4VX5X0X6545X29HFX7HQEUDOJX8UX9SXABXB",
  "CXCQXDLXE7XF25EQccdm8200QYUXGZJ6Z13ATZ7JZ62Z414RNX4VX5X0X6545X29HFX7HQEUDOJX8UX9SXABXB",
  "CXCQXDLXE7XF25EQccdm820B74R545X2NX4VX5X0X6b1S07XM000N4R545X2NX4VX5X0X6b1SYUEYUXGAT9HFX",
  "7HQEUDOJX8UX9SXABXBCXCQXDLXE7XF0NuunM002Nb1S4RYUEYUXGATVX5545X29HFX7X0X6HQEUDOJX8UX9SX",
  "ABXBCXCQXDLXE7XFNX40NijdG004Nb1S4RYUEYUXGATVX5545X29HFX7X0X6HQEUDOJX8UX9SXABXBCXCQXDLX",
  "E7XFNX40NijdG003MATb1SYUXG4RVX5545X29HFX7X0X6HQEUDOJX8UX9SXABXBCXCQXDLXE7XFNX41DMccpH1",
  "01ObH1bF6b1S4RYUXGATVX5545X29HFX7X0X6HQEUDOJX8UX9SXABXBCXCQXDLXE7XFNX4285Ouwl0203QbH1b",
  "F6b1S4RYUDYUXGATVX5545X29HFX7X0X6HQEUDOJX8UX9SXABXBCXCQXDLXE7XFNX4bV518QXnq+0102N4R545",
  "X2X0X6ATb1SVX5YUXGFX7HQCXCBXBUX9SXAJX8QXDLXENX47XFEUDO9HcID18NXmZYU101PcM2cK1ATcIDb1SY",
  "UXG4RVX5545X29HFX7X0X6HQEUDOJX8UX9SXABXBCXCQXDLXE7XFNX4285PXnqy4201QcM2cK1ATcIDb1SYUXG",
  "4RVX5545X29HFX7X0X6HQEUDOJX8UX9SXABXBCXCQXDLXE7XFNX4cP518QXnqy4102N4R545X2X0X6ATb1SVX5",
  "YUXGFX7HQCXCBXBUX9SXAJX8QXDLXEdEXHNX47XFEUDO9H15NZWZYU100O4R545X2X0X6ATb1SVX5YUEYUXGFX",
  "7HQCXCBXBUX9SXAJX8QXDLXEdEXHNX47XFEUDO9H0OcWcYU002N4R545X2X0X6ATb1SVX5YUXGFX7HQCXCBXBU",
  "X9SXAJX8QXDLXEdEXHNX47XFEUDO9H15NZWZYU102PFX74RHQCXCb1SBXBUX9SXAYUEYUXGJX8QXDLXEX0X6AT",
  "VX5dEXHNX47XF545X2EUDO9HdV50PdnuX800194R545X2X0X6ATb1SVX5YUEYUXG09YU00264R545X2X0X6ATb",
  "1S06U00234R545X2036002B4RFX75X2X0X6ATb1SVX5YUXGdEXHUX9SXA4MUL0BYS401MFX74RHQCXCb1SBXBU",
  "X9SXAYUXGJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI5X2EUDO0MZmyX8003M4Rf1XJeSXKHQCXCb1SBXBUX9SXA",
  "FX7YUXGJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI5X26MUL0VNMYZmYG602N4Rf1XJeSXKHQCXCb1SBXBUX9SXA",
  "FX7YUXGJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI5X2fLN5MUL0VNYZmYG500Q4Rf1XJg4XLg0X0eSXKHQCXCb1",
  "SBXBUX9SXAFX7YUXGfLNJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI545X25MUL5OQXmyWg4501V4Rg6Mg7Ug8Lf",
  "1XJg4XLg0X0eSXKHQCXCb1SBXBUX9SXAFX7YUXGfLNgAOJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI545X2g950",
  "VukWYn0000Vg6Mg7Ug8Lg95gAO4Rf1XJg4XLg0X0eSXKHQCXCb1SBXBUX9SXAFX7YUXGfLNJX8QXDLXEX0X6AT",
  "VX5dEXHNX47XFeGXI545X20VXmyWga0002Q4Rf1XJg4XLg0X0eSXKHQCXCb1SBXBUX9SXAFX7YUXGfLNJX8QXD",
  "LXEX0X6ATVX5dEXHNX47XFeGXI545X25MUL5OQXmyWg4506X1NX4QXDhHJhG2LXEhB1h7UgSVgAOf1XJg4XLg0",
  "X0eSXKHQCXCb1SBXB4RUX9SXAFX7YUXGfLNh40JX87XFeGXI545X2ATX0X6VX5dEXH35L8X1ZyWYnW0301X2NX",
  "4QXDhHJhG2LXEhB1h7UgSVgAOf1XJg4XLg0X0eSXKHQCXCb1SBXB4RUX9SXAFX7YUXGfLNh40JX87XFeGXI545",
  "X2ATX0X6VX5dEXHhL81LX2ZyWYnW0103Vg6Mg7Ug8LgSV4Rf1XJg4XLg0X0eSXKHQCXCb1SBXBUX9SXAFX7YUX",
  "GfLNJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI545X2gAO0VukWbY0006X7g6Mg7Ug8LgSV4Rf1XJg4XLg0X0eSX",
  "KHQCXCb1SBXBUX9SXAFX7YUXGfLNJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI545X2gAOiC0j13j2JiK5j36j02",
  "iV1iUG0X7oukWbY0002X6g6Mg7Ug8LgSV4Rf1XJg4XLg0X0eSXKHQCXCb1SBXBUX9SXAFX7YUXGfLNJX8QXDLX",
  "EX0X6ATVX5dEXHNX47XFeGXI545X2gAOiC0j13j2JiK5j36j02iV10X6oukWbY0003Q4Rf1XJg4XLg0X0eSXKH",
  "QCXCb1SBXBUX9SXAFX7YUXGfLNJX8QXDLXEX0X6ATVX5dEXHNX47XFeGXI545X25MUL5OQXmyWg4501A4RFX7k",
  "SM5X2X0X6ATb1SVX5YUXGdEXH0AbO003D4RFX7kSM5X2X0X6ATb1SVX5YUXGdEXHl6LUDUX90DbO00244RFX7k",
  "SM5X204800734Rm5Mm1Q1D301003m1Q4RmAD0300049nAF4R545X2n03nFX3NX4nG8n4609S000A4RnAFnG8n0",
  "3n2In46545X2nFX3NX415Ac8109BnP24RnAFnG8n03n2In46545X2nFX3NX40BiG002GnP24RnAFnG8n03n2In",
  "46oQHoMJp5GoREp75545X2nFX3NX41DGiWG100GnP24RnAFnG8n03n2In46oQHoMJp5GoREp75545X2nFX3NX4",
  "1DGiWG105GnP24RnAFnG8n03n2In46545X2nFX3NX4oQHoMJp5GoREp750GiG000GnP24RnAFnG8n03n2In46o",
  "QHoMJp5GoREp75545X2nFX3NX41DGiWG100GnP24RnAFnG8n03n2In46oQHoMJp5GoREp75545X2nFX3NX41DG",
  "iWG10964R545X2n03nFX3NX406E00084R545X2n03nFX3NX4nG8n46158E10084R545X2n03nFX3NX4nG8n461",
  "58E10XU04305067223A7P23IF123HG02387823BH3E3EI3DJ37K33L3FA3113C304170367X423611417Z////",
  "/V3670417Z/////V36712361F23611417Z/////V36732361A227E8221EY62216ZH2216023G7Q2216E22508",
  "2250E2393A427325DA2327F2357022167225CD2347122501223182212422H4122F5D2250822793225A9225",
  "00225022237522786221BH227712258122501223342250V22503225022250X322500225002250S227F8225",
  "I4225HI227GS2097XD427D23E7223BdC227B0XXWimWiWYrgmWWWWWWZmZyWXvvv+WWWWWauWkWWWWWkWXkiWf",
  "mykWgXeWWXmWwmWmmmeeWWXWmmWWWWWWWXnmbiZWWXjmWaWWXWWWWZuXiWWWWWkWWWnuXwdWW//wkkcaWaWmmX",
  "WWWWYmWWWWZvkWmWWdoyWXyoWWWWWWWWWkZmWdWytcYiWyWgWWWydWWkXvkiauXuXeqrgW10aWeWWWWWYaYWWW",
  "YWWeWWWWWWYYWmWWWWWWYWmWWmWWmWWWWWWWWWWmaeWaWWWWWWWWeeWWXWeaWmWWWWWWWeYaWWWWWXWeWYWWYa",
  "WWYWWYWWWYWWWWWXaWWWWWWWXWWWXWYWYWmWWWYWWWWWYaWWWWWWWWeWfWWmaeaWWWYWWWWWWWWWWWWmeWWWaW",
  "WWWWWWWWWWWWWW00YWbWWWWYnYXeWWXWWbWWWWWYnXeeeWoWWaXeeWWgWWgmXWWWWaWWWWYaWYmWWWWWXWaaaW",
  "WWaYWeWWWWWWWaXYWWWmnWqaWXWWXWWeXYomWWmWWWaWWWYWWWWWmmWWWWWmXXeaeWWbXWWYWYXYWWaWemXWae",
  "arYeoaYWqWXWgXWWqWeWWWWeaXeWYWqYWXeWmWWWWWWW40aWWaWmWWYWeWWWWfmXiWmuuusWeWWYWeWcaYWWXc",
  "WWaaWWmWcbWWWWWWmWWWWWWWWWWeWYYcuWWWWWWWmWWWWWWWamWWWaWWWWXvuWWWaeWWdWWWe+WvZuWWWWccYW",
  "WXWWWWWWWYWWWWWWvudWWWXpmiWayWWcWWWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqWWWWW00/////v/m",
  "////ujxzl//y//m/////ujzdXl+x//tzdl//h//Y/z///+t/tl/xt/u//////+ltmp///pv/d//////ttzx//+",
  "+z+dt/yl/z//lyuW//+wb//t///x////++/////+/zzlplw/ry//x/xzv//t/k/z/tdsrxkxtx+t/z/hz/+t/l",
  "////ltzl/x+tx/zl+////////7cWlWWWWdoaYmWWZWWlWWWWWdoYu+mXaWWeYumWWqWWzWYWWWXeWemWaeWdWW",
  "WWWWXmeliWWWicWuWWWWWWeeYaWWXXYXueWZmWYWWmZd/WWXbwWWeWWWaWWWWXXWWWWWXWYYmimbWgZWWaWaYc",
  "WWeWnWYWeufganaeaXeWYWqYWXeWmWWWWmeYmWaXeaWYmXWWWWWWWWO00JB689A0B42CDE"]
@[expose] def ext_full_bve_var_m7 : List (SigEntry × Nat) :=
  [(("full_bve_weaken_unit_fid", [i64, i32, i32, i32], [.bool]), 64),
   (("full_set_inactive", [i64, i32, i32], []), 0),
   (("full_bve_gates_m7", [i64, i32, i32, i32], []), 512),
   (("full_bve_gates_fid", [i64, i32, i32, i32], []), 784),
   (("full_bve_resolve_pair", [i64, i32, i32, i32], [.bool]), 0),
   (("full_wstack_defrag_m6", [i64], []), 48),
   (("full_bve_weaken", [i64, i32, i32, i32], [.bool]), 80),
   (("full_bve_commit_res", [i64, i64, i64], [i64]), 304),
   (("full_dense_prop_unit_m7", [i64, i32], [.bool]), 208)]

@[expose] def hint_full_bve_var_key_m7 : armIsa.Hints := _decH #[
  "YS221D0B041E040D0D0D0D0D38080K16080X12E190E0D0D272019000D0D0E0B1410040D0D0D0D0D36060K1",
  "1060X12419040D0D272819080D0D000B1B0E0B0004040E041D091525050515250X11D0X10E0B05050B0E0E",
  "0D0505051B05040405600150010136245A41E3410156245A4Q6R82DE5420336245XIE103010156245XIEY3",
  "1Y462D0502031Z341510105020G5ZV2305E225002250022500wZemWWXiWhWmyWmWbmXiYZmY20aWWWWWWWXW",
  "WeWWWWWWaWXWWWW00fYWWYWWYWWmWaaWWWeWYWWmmWW80ZWZeWWefWXWWeaYXWWigWXWmeaWXne00X/lucbx//",
  "x/hvZ+u/tt///alxZ++///FmdvwaWWaWqcyXdWeeWWWxmayXXWWWG0010"]
@[expose] def ext_full_bve_var_key_m7 : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 0)]

@[expose] def hint_full_bve_heap_up_m7 : armIsa.Hints := _decH #[
  "P46130D0A0710110J25050A220303091E0E24040A280A4509353000000033F0IJ6D15341007F0IJ6DS3Q2H",
  "18615741000ZWZiicWZXom50XWWWWWWWWW00mXXWXWeWb00XWXaaYmfWuW00//+/zz/z/XonVXWYYWYW+jk000",
  "00"]
@[expose] def ext_full_bve_heap_up_m7 : List (SigEntry × Nat) := []

@[expose] def hint_full_bve_heap_down_m7 : armIsa.Hints := _decH #[
  "X54J1I0D0A071E1H0F28080A2G0I0I01050A50000A220607210107230X10002063B5801050A38400000003",
  "3FEIF6D18341008FEIF6DHH8J54SIQG3158843029X28FEIF6DHH8J54SIQG3026983100iWZsWcXmicWZXom5",
  "0maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWuW00Z//v/+u/lxz/p/XonVcWXdWmaYWiW+jk00000"]
@[expose] def ext_full_bve_heap_down_m7 : List (SigEntry × Nat) := []

@[expose] def hint_full_bve_heap_push_m7 : armIsa.Hints := _decH #[
  "Z540180D0A07161233082202070B2005020H0B0706030G2E0E0A1J0H0H09180820000A210A4E093E070X10",
  "H0F0B07020G0X328080A1I0F0F01000A5E0E0A2306072101072J0X10E03063B5801000A38020H0B0706030",
  "G2E0E0A1J0H0H09180820000A210A4E093EA0015001041X050100034X05X56X7G641E481008X05X56X7G64",
  "XGHXEJX63X121E88104155010005455YE2YGX3641848100855YE2YGX364YFGYAHYPFYNI3108883029YV855",
  "YE2YGX364YFGYAHYPFYNI3E369G317455aB6aDG641E48100855aB6aDG64aMHaKJaC3a721E8810G06017075",
  "053CG30734532331136H33L37K35G020F7142G5232122K7222H612270122L33225432211Y02211M2254022",
  "54XN2211K2254022540iWjnmuWeiWWXmWkuWucXmuWeiWWWWiWjnmuWeiWWiXnom50aWWWWWWWWWWWWWWWYWmW",
  "WWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWXeWWb00aWammgXWcWWWmW",
  "ceWeYWmeXWcWWWWaWammgXWcWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x/tt/tuiX/yl//nVaWeeW",
  "edp+WWWuWayYWmeXmdp+ZmWWaWeeWedp+WZmWWk00080"]
@[expose] def ext_full_bve_heap_push_m7 : List (SigEntry × Nat) :=
  [(("full_bve_var_key_m7", [i64, i32], [i64]), 16)]

@[expose] def hint_full_bve_heap_pop_m7 : armIsa.Hints := _decH #[
  "XM3I1E0K071D0F0F070022092X30X3070E230G0B070D1J052E0E0A2H0G0G08050A54040A26000728080721",
  "0X10406003B5E08050A3E0F070560015001026EF7I45DD9E540610012EF7I0210055EF7IX2DX5X2OX31E5H",
  "100AEF7IX2DX5X2OX3X4JU3K2XFGXDH385EAH302BXLEEF7IX2DX5X2OX3X4JU3K2XFGXDH3460BX2312XJ230",
  "7XT22700XmWkuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXeWmYWaYG0eWmWceWeYWmeXa",
  "ZWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuVXWWWuWayYWmeXmZvt/bWaWed00010"]
@[expose] def ext_full_bve_heap_pop_m7 : List (SigEntry × Nat) := []

@[expose] def hint_full_bve_collect_nbrs_m7 : armIsa.Hints := _decH #[
  "YT311H1G1O1F1X3131I0Q0M2D0D0X10505050505360606074D00190A2D000D0J0J0519320J090755050905",
  "0728190808080K180K072E1D07070D0D09070D07072519070505050K07150K0707072E07271R0X1190B3D6",
  "D6D6D340D0B17353407B001E001002J3LI1E20100BDONMMQLIJ371BG9H54HX3FF2ERBe4200CDONMMQLIJ37",
  "1BG9H54HX3FFPR1ECe4101DDONMMQPRX76LIJ371BG9H54HX3FF2E5DXW4200DDONMMQPRX76LIJ371BG9H54H",
  "X3FF2E5DXW4204GLIJ371BG9H54Y0JXL0DONMMQPRX76HX3FFXV22EDGXXX0202HLIJ371BG9H54Y0JXL0DONM",
  "MQPRX76HX3FFXV2Y4D1EHXXX010N3a3EJ3LI14301003a3EJ3LI14301003a3EJ3LI14301000zmWdkzxtkuWW",
  "WXmWWmWWhWWWWWZWYWYuWkWZoWufmZmWWrgL0eWYaWWWWWWWaeemXWmYWaWaXWWmWammeYaWaWWWWWWWWaWWW0",
  "0aWXYWWWWWWWoaaeWqgXeYmYmqWgWYeeaXYWYmaWYmXWWYWWW00imXZcivpceWWWWmWWWXWWWWWWWXWWXWWWcW",
  "XmeeWmfnWWWW00Zp/zv//////+hptl+thzlw/wct/f/xlltyh/w/t/w/z//x///ViWYcWWWWWWXqiemXeqYmbW",
  "bveWsWammeZqWbWeWbWYWWaWWW00004689A"]
@[expose] def ext_full_bve_collect_nbrs_m7 : List (SigEntry × Nat) := []

@[expose] def hint_full_elim_bve_m7 : armIsa.Hints := _decH #[
  "e23O1S1V1N101E1D090B09150575040B0735072509300VA40B0409040K040K090U1K040904090K1M05140X",
  "1040K240Q140A05050K0Q090B091505750D0B0735070945050K0505050K0D2M07192509050K050K050X10G",
  "0E0K07050Q0Q070D22092X30X3070E230F0B07050H0U20000A2I0F0F060D0A5E0E0A2108072606072J0X10",
  "E01083B50060D0A300Q070Q1T0D0K050A2D0E090E0E0E090D0505151K04090K0U0D1E0X10E0K240Q1E0A0D",
  "0D0K050X1090M09094D0D072E190000000K0E2Q0709295D0X1240X1040X1040X1040X1440K04050B0K150K",
  "1509150X10K05050B05090B093D0D3D0D3D0D3D0D050D0B073D0D0507090B093D0D3D0D3D0D3D0D050D0B0",
  "73D0D0507150905X800150010074R7O5X09SDNBVF00700009BVF04RJDHE5X07O9SDN15901009BVF04RJDHE",
  "5X07O9SDN149010634R7O5X035QM3030064R7O5X0XIV9SDN45QM46040474RXIV9S7O5X0XSXCDN1XK701048",
  "XIV4R9S7O5X0XSXCYEXKDN08000094RYFMXIV9S7O5X0XSXCYEXKDN15901009XIV4R9S7O5X0XSXCYEXKDNYH",
  "509000494R9S7OZ0Q5X0XSXCYEXKDNXIV0900009Z0QXIV4R9S7O5X0XSXCYEXKDN15901009Z0QXIV4R9S7O5",
  "X0XSXCYEXKDN1D9010684R7O5X0XSXCYEXK9SDNXIV148010094R9S7OZ0Q5X0XSXCYEXKDNXIV24M90201A4R",
  "9S7OZ0Q5X0XSXCYEXKDNXIVZPM14A010384R7O5X0XIV9SDNXSXCYEXK354M8030074R7O5X0XIV9SDNXSXC25",
  "Q7020084R7O5X0XIV9SDNXSXCYEXK25Q8020084R7O5X0XIVXSXCYEXK9SDN24M8020084R7O5X0XIVXSXCYEX",
  "K9SDN24M80205AaBM4R5X0XSXCYEXK7O9SXIVDNaA41QA0102EaBM4R5X0XSXCYEXK7O9SXIVDNaA4aPQaKGaO",
  "5aLE0EXW0001CaBM4R5X0XSXCYEXK7O9SXIVDNaA4aPQaKG0CXW0005FaBM4R5X0XSXCYEXK7O9SXIVDNaA4aP",
  "QaKGbD5bFUb3X310FnW0100KaBM4R5X0XSXCYEXK7O9SXIVDNaA4aPQaKGbD5bFUb3X3bEHb93aV2bPFbNI36D",
  "0KnW0302LbV0aBM4R5X0XSXCYEXK7O9SXIVDNaA4aPQaKGbD5bFUb3X3bEHb93aV2bPFbNI3E18LXYW031BCdB",
  "T4R7O9SDN5X0dSLXSXCYEXKXIVaBMdTX20C0000D4Re3UdBT5X0dSLaBMdTX27O9SDNXSXCYEXKXIV1DD0100D",
  "dBT4R7O9SDN5X0dSLXSXCYEXKXIVaBMdTX2e5D0D0006A4R7O9SeNMDN5X0dSLXSXCYEXKXIV24QA0202B4R7O",
  "9SeNMDN5X0dSLXSXCYEXKXIVeRQ14B01099fRQ4R7O5X0XIV9SDNfQ5XSXC09000914R01000134RgA47O0300",
  "0034RgA47O03000734RgA47O153010034RgA47O153010634RgA47O153010034RgA47O153010F040E5067YB",
  "2315F225112327C4470327YV2057b820B702307X42250X42057N2251A22522225162251622510mXmWZnuyi",
  "WWWiWWykdZWWWWmYYWWYWWWWWWWWWWWWWWsXmWWWWWiWWWWWWZWWWWuWdiWiZWuiWcZWWuXmcWWWWWWWWWWuWc",
  "WXgreWWWWWiWWWWWWWWW/pneZWWrgqWWbgL0YWXWWWWWWWemWeWWWWWWYWaWWmfWmYWmaYWeXWWaWaYWmXWeYW",
  "aXYWWWWWWWWWWWWWWWXWeWWWWWWWXWaWeWWenWYWmeWYWaWWWWWYYWaXYWWWWfYaeWWWXWYWWWWWXWW00XWWqW",
  "WWWWbaeWbWWWWWXfWYWeeameXWeYXWaWmWYmYXWeWqbXWWWnWqmWmmfWWWWaWXWWmaYWeWmXeWmYWabYaemnWe",
  "aWnWYmWWWXfXWWWnWWoeanYaWWWWmXeWWWWqmW00mYXmuiaWWWaWmicZXWWXWWWWWWWWWWWWWWWWWWWWeYWmWW",
  "WWWaWWWWWYXWWaWeWZaWaXWeaWoXmWiWmZWWWWWWWWXWeWYWeWWXWWWWWaWWWWWWWWWWaWWXWaWWWmWWW00xy/",
  "+Z/////mtd/m/////ybqh/lls/ly/dvz/p+//wlxz/l+trzx/+z+s/++lX/l//p/zn+/tx/d+ZWWw/x/tnxtk+",
  "y/lp+y/ul///ybzx/+z/wxlszxsWWd+lyd///+Y//VaZWXyWWWWWleuWlWWWWWZwhqWmmfWmZWucYWiXWWbmaY",
  "WmXegYaWXYXfWXXm+WmWWiWYkXWeaWuXy//bWaWekaenXZWmiXZWdmWWWZwYaWXYWbamfYaf//uXmZuWWWXzWW",
  "0003B689A0B42CDE"]
@[expose] def ext_full_elim_bve_m7 : List (SigEntry × Nat) :=
  [(("full_forward_sub_m7", [i64, i64], [i64]), 416),
   (("full_dense_prop_unit_m7", [i64, i32], [.bool]), 208),
   (("full_bve_heap_push_m7", [i64, i64, i32], [i64]), 96),
   (("full_bve_collect_nbrs_m7", [i64, i32], [i64]), 48),
   (("full_bve_var_m7", [i64, i32], [i64]), 1040)]

@[expose] def hint_full_has_elim_cands_fid : armIsa.Hints := _decH #[
  "D2E10180934190D0D0D0K19050730015001003A8806E15301014A8806EC50400000eWhWL0XWYXWW00mnWmY",
  "00aXW00kkz+/xVXnYXWa00000"]
@[expose] def ext_full_has_elim_cands_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_eliminate_m6 : armIsa.Hints := _decH #[
  "YU3O150705051514051405051B0515052D0X1040B05050B04040D050434052E101809053D190505050K190",
  "4070515150905150B05050Q0Q1K1810090B091D0D7D0E0B073D070K05441D0D0B040D0B14040904041E040",
  "40D0D090D0K0K150905D00150010034R7O5Q153010144R7OOX25Q04000144R7OOX25Q144010234R7OOX203",
  "000164R7OOX2XL8XJ0XHE146010174R7OOX2XL8XJ0XHEXO407000644R7OYJQYK504000064R7OYJQYK5YP0Y",
  "N81D6010064R7OYJQYK5YP0YN81E6010644RZK5ZJQ7O1D4010254RZK5ZJQ7OZUD145010144RZK5ZJQ7O040",
  "00704095067K230752057YB22500231732251XN20970mWWWWWWgYWcWXgreWWgWYYWWWmWsWgmoWWWWaWom50",
  "aWWYWaWWWWWYWWWWeYWaYWWWWWWWWWWWWa00bWeWaYYWWXWYmWWWXfWmWWWXXYXWXWWWWWamWWWW00YWeWWXWW",
  "WWWWWWWWeYWWWWXqWWWYWX00lxr/l/txx/+y/ul///yb+/ll/yzxz/z///yZY/+//yVagWmWeaaWXZWdmWWWZw",
  "XWmmWZYaYWYWWWZyzWXWWZ0XWWWWWWWWWWWWWWWWWWWW0023689"]
@[expose] def ext_full_eliminate_m6 : List (SigEntry × Nat) :=
  [(("f64u_nlogpown", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("full_scale_delta", [i64, i64], [i64]), 16),
   (("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 656),
   (("full_forward_sub_m7", [i64, i64], [i64]), 416),
   (("full_elim_bve_m7", [i64, i64], [i64]), 1168),
   (("full_rebuild_watches_nosort_fid", [i64], [i64]), 592)]

@[expose] def hints : List armIsa.Hints := [hint_full_bve_collect_m7,
    hint_full_bve_resolve_pair, hint_full_bve_weaken, hint_full_bve_commit_res,
    hint_full_bve_ext_need, hint_full_bve_weaken_unit_fid, hint_full_bve_var_m7,
    hint_full_bve_var_key_m7, hint_full_bve_heap_up_m7, hint_full_bve_heap_down_m7,
    hint_full_bve_heap_push_m7, hint_full_bve_heap_pop_m7, hint_full_bve_collect_nbrs_m7,
    hint_full_elim_bve_m7, hint_full_has_elim_cands_fid, hint_full_eliminate_m6]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_extend_push_cl", [i64, i32, i32], [.bool]), 0),
   (("full_delete_binary", [i64, i32, i32], []), 0),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("full_add_bin_m6", [i64, i32, i32], [i64]), 192),
   (("full_add_unit", [i64, i32], [.bool]), 128),
   (("full_set_inactive", [i64, i32, i32], []), 0),
   (("full_bve_gates_m7", [i64, i32, i32, i32], []), 512),
   (("full_bve_gates_fid", [i64, i32, i32, i32], []), 784),
   (("full_wstack_defrag_m6", [i64], []), 48),
   (("full_dense_prop_unit_m7", [i64, i32], [.bool]), 208),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("full_forward_sub_m7", [i64, i64], [i64]), 416),
   (("f64u_nlogpown", [i64, i64], [i64]), 48),
   (("full_scale_delta", [i64, i64], [i64]), 16),
   (("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 656),
   (("full_rebuild_watches_nosort_fid", [i64], [i64]), 592)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate
