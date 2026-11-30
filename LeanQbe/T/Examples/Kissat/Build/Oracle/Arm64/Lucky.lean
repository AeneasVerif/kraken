module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X6))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.ge), (.slot 2 .w64),
  (.slot 3 .w64)]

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

@[expose] def hint_kissat_lucky_order : armIsa.Hints := _decH #[
  "bJ20111213141506170809070A0909070B0C07160C6B4B4B1B2D070C0E372D0E170F0G0D0H0E2I0I0H0B0A",
  "070E3B1A070E0H0H0C07070J0C1707770B0C0E370E060C1B0B1D0D0E2K0K1D0D0E2K0K1D0D0E2K0D1B0B0E",
  "2D070B0C0E4B0B0E070E2D070E3B0B0E2B4B0B0E2B4B0B0E2B4B0B0E2B170B0C0E3B0B0E2B170E2E060C11",
  "0171070C0E310E47070E010E2D0A010E0E010E2B010E16010A0E271C4B0A0E2B07110E060C370727072707",
  "2701070C1E37010EX60010001006G581A2E460C31960100260A2020004781C3G5E460A2U91B701007G581U",
  "9A2E460C31B701007G581U9A2E460C317701055Y4F60C3A2U9050000B81C3Y6LY7MY5GG5E460Y4FA2U92D7",
  "B0201B81C3Y6LY7MY5GG5E460Y4FA2U92D7B0201CY9DY7MY5GG581E460C3Y4FY6LA2U917C0105FC381YCIY",
  "6LYVJY7MY5GG5E460Y4FYRHA2U9YQH0FmW0000FYQH81C3YCIY6LYVJY7MY5GG5E460Y4FYRHA2U917F1100FY",
  "QH81C3YCIY6LYVJY7MY5GG5E460Y4FYRHA2U91BF1105CC381A2YVJY7MY5GG5E460U9Y6LY4F0C0000EY6LYV",
  "JY7MY5GG581E460Y4FYRHC3YCIA2U917E0100EC381YCIY6LYVJY7MY5GG5E460Y4FYRHA2U917E0102GC381Y",
  "CIY6LYVJY7MY5GG5E460Y4FYRHA2U9ZM7ZOB0G0001GC381YCIY6LYVJY7MY5GG5E460Y4FYRHA2U9ZM7ZOB0G",
  "0001GC381YCIY6LYVJY7MY5GG5E460Y4FYRHA2U9ZM7ZOB0G0001FC381YCIY6LYVJY7MY5GG5E460Y4FYRHA2",
  "U9ZM70F0006CC381A2YVJY7MY5GG5E460U9Y4FY6L17C0100CC381A2YVJY7MY5GG5E460U9Y4FY6L17C0102D",
  "C381A2YVJY7MY5GG5E460U9Y4FY6LbA71BD0101DC381A2YVJY7MY5GG5E460U9Y4FY6LbA71BD0101DC381A2",
  "YVJY7MY5GG5E460U9Y4FY6LbA71BD0101DC381A2YVJY7MY5GG5E460U9Y4FY6LbA71BD0103DC381A2YVJY7M",
  "Y5GG5E460U9Y4FY6LcM71BD01035A260C3U9Y4F0500005Y4F60C3A2U911501005Y4F60C3A2U917501053A2",
  "60C31B301004A260C3U921B402083A260C3271302013A260C317301034A260C3eS11740103260A21120100",
  "260A21120100260A2112010402001YQ4312303X62201ZS22000cWWiiiiWWXmZWcWWWiWWXmWuWiWYrgmWWWZ",
  "WuWXmkcXuudZWuWXmWyWWuacXXmeiYWWXmWgrgWWWWWhWWWWWjmWjdpv+WWWWXXgL0aWemWWWWYaWamaWoaeWe",
  "YWYWWaWeWWWWXYaWeWmWaWWmWYWWeWfWYWWeWYWWmWaWXWWemXWWWWWgWWnWWWWWaWXWWWWWWXWWeeeW00YWae",
  "WWWWfYWYeYWfYaWanaXaWYWbWWWWanYWaWgWYWWeWXWWaWWmXaWbWXWWeWYWWmXaeWqWWWWXWmemYeXWYWWqWW",
  "WWWanWaaaW00YWaaaaaWWWmXWYWWWaWWWmWeWaWmWWYWWWXWeXWmcYWueZXWeWWmWiWmeWYWWmWaWmWWmYWWWe",
  "WWWWXWWmWWamYaXWmgWWeWWWW00Xv/td////bv/xlx/jxp/oytyt/v/m////ozv/t/X/x//l/z//t/+lyt/m/z",
  "//l/x/+/ytd+Z////y+dc/xdz/ul+Z/////o+fpnt/V00020"]
@[expose] def ext_kissat_lucky_order : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky_scan : armIsa.Hints := _decH #[
  "a04N2O1P1Q101R0SC6170727070E23160703030A030A03070T0T0703000E30130707000C00010C0B20060K",
  "090D040H00014116010601010A2601012A31010000200020001A0A020C0A000A3A061A0A12000A00000107",
  "0E3717010000030C030B0C032B060K090D040H0B4316030603030A2603032A31010101210020001A0A0U0E",
  "C001000100B4VHLFQ5MBODP8NJR6X0KS9X11UB0101C4VHLFQ5MBODP8NJR6X0KS9X1X2U0C0005D4VXOTHLFQ",
  "5MBODP8NJR6X0KS9X1X2U0D2003L4VXOTHLFQ5MBODP8NJR6X0KS9X1X2UYI4YJHY47YK0YHDY23YG9YFK0LeW",
  "W2002K4VXOTHLFQ5MBODP8NJR6X0KS9X1X2UYI4YJHY47YK0YHDY23YG90KeWW2001G4VXOTHLFQ5MBODP8NJR",
  "6X0KS9X1X2UYI4YJHY470G2004C4VHLFQ5MBODP8NJR6X0KS9X1X2U10C0108C4VHLFQ5MBODP8NJR6X0KS9X1",
  "X2U0C0003L4VHLFQ5MBODP8NJR6X0KS9X1X2UaN7b84b9HaQ0bABb7DaO1b69b5K0LeaW0002K4VHLFQ5MBODP",
  "8NJR6X0KS9X1X2UaN7b84b9HaQ0bABb7DaO1b690KeaW0001G4VHLFQ5MBODP8NJR6X0KS9X1X2UaN7b84b9Ha",
  "Q00GaW0007040450611231702081N2301V2271B2210aF22700ccWgeucWWYxWWuWWfuWWXWWWWWWWWuuXfZWu",
  "WWhiWXmWXdWWWWbmiX//or90eWWWWWWWWWWWWmaeWWWWWWWWWWWWWWWWaWWWWWWWWYWnWWWWWWWWWWXWmaWWWW",
  "WW00aWWWqWWWWWYWWeYaWWYXYWWYWmWXfeXbYmWWWWWeWXWemWWaYaWWeWemeYWYWWWW00YWWWWWWWWWfWWeWe",
  "WWWWWWWWWWWWWeWWWWWWWWXaWWmWmWWWWWWmbWWWWW00Zp//+d/////x/llxt//xzx//u+//yilzru//////lz",
  "z/k///txt//Z/k/lx/x////V0002B69A8BCD4EFG"]
@[expose] def ext_kissat_lucky_scan : List (SigEntry × Nat) :=
  [(("kissat_lucky_order", [i64], [i64]), 32),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_analyze_core", [i64], [i64]), 1168),
   (("kissat_decision_rate_update", [i64], []), 64),
   (("kissat_backtrack", [i64, i64], []), 144)]

@[expose] def hint_kissat_lucky_polar : armIsa.Hints := _decH #[
  "aL2H0G151K1B121F110V3X20707020X22D3707020X216021E2706020E0702021207080C0I0I0D3J1A0C1A0",
  "C0C0C0J07080C0I6D0D0E070E2X30X4070E1A0D0D0I0D070E0C2907090407040C6E231602030B0B0A02090",
  "9090B0B0B0B0B39090D080D08090E44160B0E0D0D0E0B0E1D010D160D010B0E1B0B03030303033B0B09080",
  "9080B0E4D16030E09090E030E1907091A0907030E220000G00100010076H40FL957GHFBK29470200A6H40F",
  "L957GHFBKKVJ1DB3943Aa0301DKVL9M440FL6H95BKJ1DBN37GHF0D1002DL9M440FL6H95BKKVJ1DBN37GHF1",
  "2Da0113DDBJ1L9M4N3957G6HKV40FLBKHF12De0100EL9M440FL6H95BKKVJ1DBN37GHFXA20Ea000CE6H40FL",
  "957GHFBKXM2KVJ1DBN3M4L92X5X6Ee0200HL9M46H40FL957GHFBKXM2KVJ1DBN3Y0JYDIYDM3X5X67HnW0308",
  "76H40FL957GHFBK3172703002ZK1ZL7020001AZK1ZL76HZM240FL957GHFBK0A000286H40FL957GHFBKZM22",
  "1780202AZL76HZM2957GHF40FLBKZU311A0102BZL76HZM2957GHF40FLBKZU3aK921BB0209AbE140FL6H95B",
  "KZM2bVB7GHF273A020AG2307YS831H100320330P2232043232H352333023334220222203X42230XR22I01X",
  "R51nWWWhWWWkWWWnWWWhWWWkWWWYuWeWWWWeWiWdWWWWaXkWWWWZWYXxWWWgr90XWWaWeWWaeWWXWWaWeWWaeW",
  "WWWWWgWWWYWXWWmWWWWWWWWWWWWmeWWWWXeWW00mWYeamXYaWWWmWYeamXYaWWWmaWXWmWnWWomfWWqYnegWWq",
  "WWeaamWeWaWW00XWXWcbWWWWWWXWXWcbWWWeWWWWWWWWWWZWZWWWWceWWmXWWavWWWWW00l/+jtvZo/zvt//+j",
  "tvZo/zvt//+/t/z+/+yu+e/b/+pwzlh/+p+lltsXxd/t//V000416"]
@[expose] def ext_kissat_lucky_polar : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky : armIsa.Hints := _decH #[
  "YF2006100610120X21A0A461A2A2A1N1X11T1R1SC00630160002020A020A020002000201070E3711020207",
  "0C07030C0723060K0B090D04030H4716070607070A2607072A31010101210220001A0A0U000X2B00100010",
  "114V01000114V01000414V101010114V101010264VX9SX7RX1NX3X1X5T1U6010174VX9SX7RX1NX3X1X5TXO",
  "U07000474VX9SX7RX1NX3X1X5TXOU070003G4VX9SX7RX1NX3X1X5TXOUY70Z1DZ24YJ2Z33Z09YH1YVBYUK0G",
  "ea0002F4VX9SX7RX1NX3X1X5TXOUY70Z1DZ24YJ2Z33Z09YH1YVB0Fea0001B4VX9SX7RX1NX3X1X5TXOUY70Z",
  "1DZ24YJ20Ba0001020610XWWWWWWZZWbaiZWWXjmWcWWayWWWWsW//wrWWWWYemWgWH0YWWWWWWWWWWWWeYaWW",
  "WWWWWWWWaYWWWWWWWWefWWaYWa00XWWWgWWWWWXWWaXYWWWmemWXWXYXWYWWWWWaaamWYnWY40XWWWWWWWWWam",
  "WYWYWWWWWWYWWWWWWWWWWWWWWW00lyl//Z/////z/ttzx//+/k//ylzxz/x////ltts//uz/xN0000769A8BCD"]
@[expose] def ext_kissat_lucky : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_lucky_polar", [i64], [i64]), 48),
   (("kissat_lucky_scan", [i64, .bool, .bool], [i64]), 1280)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_lucky_order, hint_kissat_lucky_scan,
    hint_kissat_lucky_polar, hint_kissat_lucky]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_analyze_core", [i64], [i64]), 1168),
   (("kissat_decision_rate_update", [i64], []), 64),
   (("kissat_backtrack", [i64, i64], []), 144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
