module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X6))]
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
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.slot 3 .w64), (.slot 1 .w64), (.slot 2 .w64),
  (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.ge)]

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
  "bO20111213141506170809070A0909070B0C07160C066B4B4B1B2D070C0E372D0E170F0G0D0H0I0J0E2J0J",
  "0H0B0A070E3B1A070E0H0H0C07070K0C1707770B0C0E370E060C061B0B1D0D0E2I0I1D0D0E2I0I1D0D0E2I",
  "0D1B0B0E2D070B0C0E4B0B0E070E2D070E3B0B0E2B4B0B0E2B4B0B0E2B4B0B0E2B170B0C0E3B0B0E2B170E",
  "2E060C06110171070C0E310E47070E010E2D0A010E0E010E2B010E16010A0E271C4B0A0E2B07110E060C37",
  "07270727072701070C1E37010EX60010001006G581A2E460C31960100260A2020004781C3G5E460A2U91B7",
  "01007G581U9A2E460C31B701007G581U9A2E460C317701065Y5F60C3A2U9050000D81C3YALY9MY6GG5E460",
  "Y8NY7OY5FA2U92D7D0201D81C3YALY9MY6GG5E460Y8NY7OY5FA2U92D7D0201EYCDYALY9MY6GG581E460C3Y",
  "5FY8NY7OA2U917E0105HC381YFJZ2KYALY9MY6GG5E460Y8NY7OY5FYUHA2U9YTH0HYWW0000HYTH81C3YFJZ2",
  "KYALY9MY6GG5E460Y8NY7OY5FYUHA2U917H1100HYTH81C3YFJZ2KYALY9MY6GG5E460Y8NY7OY5FYUHA2U91B",
  "H1106EC381A2Z2KYALY9MY6GG5E460U9Y8NY7OY5F0E0000GZ2KYALY9MY6GG581E460Y8NY7OY5FYUHC3YFJA",
  "2U917G0100GC381YFJZ2KYALY9MY6GG5E460Y8NY7OY5FYUHA2U917G0104IC381YFJZ2KYALY9MY6GG5E460Y",
  "8NY7OY5FYUHA2U9ZQ7ZSB0I0001IC381YFJZ2KYALY9MY6GG5E460Y8NY7OY5FYUHA2U9ZQ7ZSB0I0001IC381",
  "YFJZ2KYALY9MY6GG5E460Y8NY7OY5FYUHA2U9ZQ7ZSB0I0001HC381YFJZ2KYALY9MY6GG5E460Y8NY7OY5FYU",
  "HA2U9ZQ70H0006EC381A2Z2KYALY9MY6GG5E460U9Y5FY8NY7O17E0100EC381A2Z2KYALY9MY6GG5E460U9Y5",
  "FY8NY7O17E0103FC381A2Z2KYALY9MY6GG5E460U9Y5FY8NY7ObE71BF0101FC381A2Z2KYALY9MY6GG5E460U",
  "9Y5FY8NY7ObE71BF0101FC381A2Z2KYALY9MY6GG5E460U9Y5FY8NY7ObE71BF0101FC381A2Z2KYALY9MY6GG",
  "5E460U9Y5FY8NY7ObE71BF0103FC381A2Z2KYALY9MY6GG5E460U9Y5FY8NY7OcQ71BF01035A260C3U9Y5F05",
  "00005Y5F60C3A2U911501005Y5F60C3A2U917501063A260C31B301004A260C3U921B402083A260C3271302",
  "013A260C317301034A260C3f111740103260A21120100260A21120100260A2112010602001YV8332313324",
  "305X6220102263a22200022620uWXnnnmWWcWiWuWWXmWWcWZWXmWgrgWWWWXmiWWudZWyiZnmiWWcWZmWZWmu",
  "acXXmeWWWcWXgreWWWWWhWWWWWZiWZfy+lmWWWWXXgL0mXYWWWWWemWoWmYenWXWeWeWWmXWWWWWWnYWaWeWYW",
  "WeWXWWaWXaWeWXWWeWYWWmWaWWWYWaWWWWWgWWnWWWWWXWWeWWWWWWXWWeeeW00eWnWWWWXaeWfWeXaemWoama",
  "mWeWqWWWWgenWYWbWXWWaWWmWYWWYWamWqWaWXWWeWYWYmXWYmWWWWXWmemYeXWWmWbWWWWWWqnWaaaW00eWmm",
  "mmmWWYWaWeWWWmWWYWXWWmYWWWeWWWWmaWmeZXWiaXmmaWWYWXmYXWWeWYWWmYWWWYWeWWXWWWWWXWWmWWXaWn",
  "WeaYmWWeWWWW00dd+y////ytd/j/lztkl+ho/o//d+Z////Xky/x/m/z//t/+//x//v/o/+Z/t/z//l/x/uiy/",
  "ul////y+dc/xdzh+Z/m/////+Y+fpnt/V00040"]
@[expose] def ext_kissat_lucky_order : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky_scan : armIsa.Hints := _decH #[
  "a04P2Q1R1S101T0UC6170727070E23160703030A030A03070V0V0703000E30130707000C00010C0B20060I",
  "090D040H00014116010601010A2601012A31010000200020001A0A020C0A000A3A061A0A12000A00000107",
  "0E3717010000030C030B0C032B060I090D040H0B4316030603030A2603032A31010101210020001A0A0X00",
  "EC001000100B4X1HOFS5MBQDR8PJT6X2KU9X31X0B0101C4X1HOFS5MBQDR8PJT6X2KU9X3X2X00C0005D4X1X",
  "OVHOFS5MBQDR8PJT6X2KU9X3X2X00D2003L4X1XOVHOFS5MBQDR8PJT6X2KU9X3X2X0YI4YJHY47YK0YHDY23Y",
  "G9YFI0LeWW2002K4X1XOVHOFS5MBQDR8PJT6X2KU9X3X2X0YI4YJHY47YK0YHDY23YG90KeWW2001G4X1XOVHO",
  "FS5MBQDR8PJT6X2KU9X3X2X0YI4YJHY470G2004C4X1HOFS5MBQDR8PJT6X2KU9X3X2X010C0108C4X1HOFS5M",
  "BQDR8PJT6X2KU9X3X2X00C0003L4X1HOFS5MBQDR8PJT6X2KU9X3X2X0aN7b84b9HaQ0bABb7DaO1b69b5I0Le",
  "aW0002K4X1HOFS5MBQDR8PJT6X2KU9X3X2X0aN7b84b9HaQ0bABb7DaO1b690KeaW0001G4X1HOFS5MBQDR8PJ",
  "T6X2KU9X3X2X0aN7b84b9HaQ00GaW0007040780911231A020B1N2301V22A1B2210aF22A00ccWgeucWWYxWW",
  "uWWfuWWXWWWWWWWWuuXfZWuWWhiWXmWXdWWWWbmiX//or90eWWWWWWWWWWWWmaeWWWWWWWWWWWWWWWWaWWWWWW",
  "WWYWnWWWWWWWWWWXWmaWWWWWW00aWWWqWWWWWYWWeYaWWYXYWWYWmWXfeXbYmWWWWWeWXWemWWaYaWWeWemeYW",
  "YWWWW00YWWWWWWWWWfWWeWeWWWWWWWWWWWWWeWWWWWWWWXaWWmWmWWWWWWmbWWWWW00Zp//+d/////x/llxt//",
  "xzx//u+//yilzru//////lzz/k///txt//Z/k/lx/x////V0002B9CDBEFG7HIJ"]
@[expose] def ext_kissat_lucky_scan : List (SigEntry × Nat) :=
  [(("kissat_lucky_order", [i64], [i64]), 48),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_analyze_core", [i64], [i64]), 1168),
   (("kissat_decision_rate_update", [i64], []), 64),
   (("kissat_backtrack", [i64, i64], []), 144)]

@[expose] def hint_kissat_lucky_polar : armIsa.Hints := _decH #[
  "aL2H0G151I1B121F110X13X40707020X42D3707020X416021E2706020E0702021207080C0J0J0D3K1A0C1A",
  "0C0C0C0K07080C0J6D0D0E070E2X50X6070E1A0D0D0J0D070E0C2907090407040C6E231602030B0B0A0209",
  "09090B0B0B0B0B39090D080D08090E44160B0E0D0D0E0B0E1D010D160D010B0E1B0B03030303033B0B0908",
  "09080B0E4D16030E09090E030E1907091A0907030E220000G00100010076H40FO957GHFBI29470200A6H40",
  "FO957GHFBIKX1J1DB3943Aa0301DKX1L9M440FO6H95BIJ1DBN37GHF0D1002DL9M440FO6H95BIKX1J1DBN37",
  "GHF12Da0113DDBJ1L9M4N3957G6HKX140FOBIHF12De0100EL9M440FO6H95BIKX1J1DBN37GHFXA20Ea000CE",
  "6H40FO957GHFBIXM2KX1J1DBN3M4L92NLEe0200HL9M46H40FO957GHFBIXM2KX1J1DBN3Y0KYDJYDM3NL7HnW",
  "030876H40FO957GHFBI3172703002ZK1ZL7020001AZK1ZL76HZM240FO957GHFBI0A000286H40FO957GHFBI",
  "ZM221780202AZL76HZM2957GHF40FOBIZU311A0102BZL76HZM2957GHF40FOBIZU3aK921BB0209AbE140FO6",
  "H95BIZM2bVB7GHF273A020AG230AYS8312100320330P22520432522352335023354220222203X42250XR22",
  "K01XR51nWWWhWWWkWWWnWWWhWWWkWWWYuWeWWWWeWiWdWWWWaXkWWWWZWYXxWWWgr90XWWaWeWWaeWWXWWaWeW",
  "WaeWWWWWWgWWWYWXWWmWWWWWWWWWWWWmeWWWWXeWW00mWYeamXYaWWWmWYeamXYaWWWmaWXWmWnWWomfWWqYne",
  "gWWqWWeaamWeWaWW00XWXWcbWWWWWWXWXWcbWWWeWWWWWWWWWWZWZWWWWceWWmXWWavWWWWW00l/+jtvZo/zvt",
  "//+jtvZo/zvt//+/t/z+/+yu+e/b/+pwzlh/+p+lltsXxd/t//V000419"]
@[expose] def ext_kissat_lucky_polar : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky : armIsa.Hints := _decH #[
  "YF2006100610120X41A0A461A2A2A1P1X31V1T1UC00630160002020A020A020002000201070E3711020207",
  "0C07030C0723060I0B090D04030H4716070607070A2607072A31010101210220001A0A0X0000X4B0010001",
  "0114X101000114X101000414X1101010114X1101010264X1X9UX7TX1PX3X3X5V1X06010174X1X9UX7TX1PX",
  "3X3X5VXOX007000474X1X9UX7TX1PX3X3X5VXOX0070003G4X1X9UX7TX1PX3X3X5VXOX0Y70Z1DZ24YJ2Z33Z",
  "09YH1YVBYUI0Gea0002F4X1X9UX7TX1PX3X3X5VXOX0Y70Z1DZ24YJ2Z33Z09YH1YVB0Fea0001B4X1X9UX7TX",
  "1PX3X3X5VXOX0Y70Z1DZ24YJ20Ba0001020910XWWWWWWZZWbaiZWWXjmWcWWayWWWWsW//wrWWWWYemWgWH0Y",
  "WWWWWWWWWWWWeYaWWWWWWWWWWaYWWWWWWWWefWWaYWa00XWWWgWWWWWXWWaXYWWWmemWXWXYXWYWWWWWaaamWY",
  "nWY40XWWWWWWWWWamWYWYWWWWWWYWWWWWWWWWWWWWWW00lyl//Z/////z/ttzx//+/k//ylzxz/x////ltts//",
  "uz/xN000079CDBEFG"]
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
