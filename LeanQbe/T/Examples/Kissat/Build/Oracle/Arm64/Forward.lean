module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X14)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X12)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.le),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.slot 1 .w64), (.slot 0 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 2 .w64),
  (.gpr (XRegOrSp.reg (XReg.X29)))]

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

@[expose] def hint_kissat_remove_duplicated_binaries : armIsa.Hints := _decH #[
  "Z82000111213141526170707080839090A091B2C5D0E1A0F0F0C1G060H0D060D0G0A0G0G1G0A0C0F3G0G0C",
  "0F0C0G2G061F0C3I0C0C7E0I0G0C2H0I0J0C3E160E5E160E5E160E5E160E2I0E0J0C3E160I0C0E2I0C0I0E",
  "0J1I0I7E0D0J0C3E0C0I0I0I090I0I1K0C0K0CK001L0010077091B24LD3F4H51K70102BQ8D3B2X194LLKO7",
  "9170F4H52GMB0200CQ8X19B24LLKD370F4X3BH5O7913GIMC0302HXDEQ8X19B24LLKD370F4X3BH5O791X8IX",
  "CDXGFX9M0HXmW0002HXDEX8IX9MQ8X19B24LLKD370F4X3BH5O791XGFXHF0HXWW0002HXDEX8IX9MQ8X19B24",
  "LLKD370F4X3BH5O791XGFXHF0HXWW0004GXDEQ8X19B24LLKD370F4X3BH5O791X8IXCDXGF1MGXmW0102GXDE",
  "YGMQ8X19B24LLKD370F4X3BH5O791X8IXCD0GXWW0005DZ4G4LLKZ5MX19O791Q8B270D3F4H50D0000DZ4GX1",
  "9D3B24LLKZ5MO791Q870F4H51ID0100DD3B2Z4GX194LLKZ5MO791Q870F4H51ID0103ED3B2Z4GX194LLKZ5M",
  "O791Q870F4H5ZAI0E0001ED3B2Z4GX194LLKZ5MO791Q870F4H5ZAI0E0001ED3B2Z4GX194LLKZ5MO791Q870",
  "F4H5ZAI0E0001ED3B2Z4GX194LLKZ5MO791Q870F4H5ZAI0E0006D7091B24LD3F4H5LKZ5MX19Z4GO7Q80D00",
  "00D4LLKZ5MX19Z4GO791Q8B270D3F4H51ED0100D4LLKZ5MX19Z4GO791Q8B270D3F4H51ED010687091B24LD",
  "3F4H5LK080003eVE330301352313344365326020721E2032102252312442562620XmWgrgWWWZWYuWZXkibv",
  "mtcYuWWWlsWWvWXmWZmXWWWWaWpXqZmWwr90eeeWWmXWWWWWWnWYWWmWaWWmWYWWeWWemWWeeWeWYYWXWWmafX",
  "WWWWWWWWW00aaWWWeWqWWWWaWmXaWgWYWWeWXWWaWgaeWWWaWaaXXWWqWeYamnWYWmWXWW00YaWmYWWWeYWXWW",
  "eXXWaaWmmYYWeXWWboWWeWWmmXuWWWWWWWXWmXnWWW00Zpp///d+Z////p+lyt/X/x//l/z//t/XtWltpt/ttz",
  "z/+t/lxs+z/x+//z//V0007289"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_forward_flush_large : armIsa.Hints := _decH #[
  "XG24041013161D0D0D0F0F3202060G0C020C4E0I160C0K0K0C290C1K0I0J1K0K7K0E0J0C3K0C0K0K0K020K",
  "0G0C0K0K1I0C80000000014L0100004B34L74901G4010384L7490EGS2HDJFB319801008S2B34L7490EGHDJ",
  "F2K9802049B34L7490EGS2XE9HDJF09000094L7490EGS2XE9HDJFB31K9010094L7490EGS2XE9HDJFB31I90",
  "1001XA52mWWWiWYrgmWWWuWfmWWyWb90aWmWaWeWWWWWaeXWWWYWWWW00YWeWYWbWWWWXWaWmmXXaWWe00nWaW",
  "mWWYWmWeaWmWWieW00Zx/d/v/m////y/t+Y/zyt//lV00000"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_forward_dense_roundtrip : armIsa.Hints := _decH #[
  "e62M0M0A1L0A1L0A12181419111B0B3K0K0K0G0G3I0I06100I050C430E160C0K0K0C03030C0C1K0A0C0N0C",
  "2N0C0H0C0C0K0K0K3D0C2C330E160C0K0K0C03030C0C1C2L0C161505050L0F0C3K0A1F0C3I0A190J0C0H0L",
  "0303560E090K0I0I0K0L3E090C0J0C3I0I1D0E0C1I0H0G0I2000190C0J0C3E090C0J0C04041I0I13060K0E",
  "0H4K060I0I0E0E0H4L0C0C0J1I0I0IOK0I0J0C1L0L0L3K0C261L0L0L0O3P0I0I0O0L0L0J0L03061H0K020H",
  "0K0K020H1K0E0G0K0K02023909020603062I0L0D0J2D0A090L060L0A030629022I0I0P0L0L0J0L03061Q0C",
  "0H0K020H0K0K020H1Q0C0K0E0G0K0K02023909020603062I0L0Q0C0D0J2D0A090L060Q0C0L0Q0C0A030629",
  "020Q0C1Q0CX30000000314R0100005O17M4RI8G2175010084RK4G27MO1RBM9I83DFL8030094RK4G27MO1RB",
  "M9I8UL2DF90201BX3G4RK4G27MULXCIM9I8O1RB2DFB0200ETFX3G4RK4G27MULXCIO1XD5RBXB0M9I82DKEYm",
  "020FCYKDYLF4RK4G27MULXCIM9I8O1RB1KC01096ZC74RI87MG2O10600006O1ZC77M4RI8G214601018O1ZE4",
  "ZH5ZC77M4RI8G21F801009O1ZE4ZC77MZILZH54RI8G21K9G107Aa93ZH5O1ZE4a2FZC77M4RI8G22LKA0200A",
  "a93ZH5O1ZE4a2FZC77M4RI8G23LK0A0301CaOKa93aNLZH5O1ZE4a2FZC77M4RI8G23E90C0303DaOKa93aNLZ",
  "H5O1ZE4a2FZC77M4RI8G2b102GID02279bV4a2FO1ZC77Ma394RI8G21L90100BbV4a2FO1ZC77Ma394RI8G2c",
  "0Lc431KBXW0100BbV4a2FO1ZC77Ma39c0Lc434RI8G23IEKBa032644RO1ZC7I80400006ZC74RI87MG2O11K6",
  "01006ZC74RI87MG2O11K60104000000034RO1ZC71Q3010164RO1ZC7e8QeGPeCO06XG00014R01000174RO1Z",
  "C7e8QeGPeCOeII07ZG002A4RO1ZC7e8QeGPeCOeJOeIIeNLeO30AbG000A4RO1ZC7e8QeGPeCOeJOeIIeNLeO3",
  "0AbG006F4RO1ZC7e8QeGPeCOfG2f8Kf5EeJOfE9eIIf6GeO3eNL0FZXG00614R01000164RO1ZC7e8QeGPgCI0",
  "6XG00394RO1ZC7e8QgDPgCIgHLeGPgI309b000094RO1ZC7e8QgDPgCIgHLeGPgI309b0008E4RO1ZC7e8QhE2",
  "h6Kh3EgDPhC9gCIh4GeGPgI3gHL0EYu0003020A24230BL22B02XP52Y652aoWWWcWWWWWZWWWuWkWWWWWWWWW",
  "WmWiWWWXmWcWZmWWWWWWWZmWgWkWWZttlk+yWWWyWWeWaWWWkWWmYXWWWWWZmWWZmWyWWWWWaWWWpWWyWWWcWW",
  "YWWWfmYXuWrgnY10enWWnYWmWmeeWYWWWXYWWaemWWYWXYXWeaWWmWWWgWWnWWWWWWaWWeWWWWWWWWXWWmaWXW",
  "WaWWYWWWmWeWWWWWYWmaWXWWWXXWmYWWWeWYaYWeYWeXWWWWmWWWWWW00aWmWenWfWeaaWXaWWWmeYYaYaWWWW",
  "nWmaYWWfWWWXWeeaeWWYWYWWbWWWWWWWWmqWeYWmmWYqWXgWWeWbeWWeWneeYYWmXWWmmgXXWYaWXYnebXebWm",
  "mXWeWWWWae80YaWWWWXYWWencaWWWWWWWYWWWaeWWWnWYafnWWWWWWaXoWWWceWnopbcgimWWiWmWWXaWWcWWi",
  "WWeWWWiXqWWXmWiXWWWWWWWeXWWimWWWWWWWWaWmWWumWWWW00///p+l/cy/b/lpp/yp//+llxxpxt///+j+/t",
  "v//a///z/lltl//x/v//m///////++p/lv++//wZ/zh+ld/qd//l+jdlvx+/z/+k/eyb/xt/zwzlrzlqkY/z/l",
  "////tlF0001689ACDE"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_reconnect_irredundant : armIsa.Hints := _decH #[
  "ZK2S1O9K062I0A0T0T033R0Q0E0Q0I0H2932020I0H160U0C2206120C2I061C0K0K0U0U0U1U1A0J1I2L3V4K",
  "3V0L0C030L0L0R0L0T0P4K0K0L0L0J0L0906110C0H0I020H0I0I020H110C0I0E030I0I02023G0G0206090J",
  "520L010C0D0J0D0D0F0A3F0A0G0K0J010C0K010C0A090J5G02010C110C0K0HF0000000038O6S472KL30202",
  "88O6S47URPTQ3VQLL1U8Z811398O6S47URPTQ3VQLLKK129Z8100A8OPT6SLLURQ3KKX0E47VQ1IAnG1044Y5U",
  "8O6S470400027Y5U8O6S47URPTQ307YG0007Y5U8O6S47URVQPT07XG0009Y5U8O6S47URPTQ3YAIVQ1L9gG10",
  "38Y5U8O6S47URZ3PVQZ2T118ZG1004Y5U8O6S47040001AY5U8O6S47URZ3PVQZ2TZ41Z8K0ApG003DY5U8O6S",
  "47URZ3PVQZ2TZ41Z9KZ8KZE9ZDL0DXZG000DY5U8O6S47URZ3PVQZ2TZ41Z9KZ8KZE9ZDL0DXZG008IY5U8O6S",
  "47URZ3PVQZ2TZ41aA2a2IZVEZ9Ka8Ga03Z8KZE9ZDL0IXeZG001020821YA51ZsWWWWWXuWWWZsWZmWWWWWWWW",
  "XuWWWkydjWeWWcWZWaZsWkWWl/A0YWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWWeWWWWfWWXWmWeWWWWWYWWW00",
  "XWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWWamWeWamWWmeeafWWmWXXWW00XoaWWWWWuaeWXoafnWWWWWWWWmuY",
  "WWYiXaWWWmYWXWWfoWceWWW00z/v/d//cy/b/tz+kl//a///px++y+z////o//l/s/+k/dltiZsl/zz//V0000",
  "989ACDEFGH"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_scan_literal : armIsa.Hints := _decH #[
  "b46R1E101U1M0O0S0S0S010134040A0L0H23160309032C2G160G0303090J1J0L0L0G042C6903160X02L0K0",
  "I0L070703160A16380H0F065D2B0A0G0C1B0V0A0G0C0D2B060A0G0C030L0L080L09060C0J432G0A033G0G0",
  "G332G0A033G0G0G332G0A033G0G0G332G0A033G0G0D0G0J1C0C432G0A033G0G0D0C0C750A0C0A0C550C550",
  "C0C250C092L0609060C2L060C460C6I050K0C1C0L0J1K0K7K0E0J0C3K0C0L0L1L040L1L0GM001P00101DO1",
  "IM42MSGU7OCE8T6X1AR5X2E0T419DXf0100EO1IM42MSGU7OCE8T6X1AR5X2E0T4VL239EXf02047XR4IM42MS",
  "GU7OO14GK5P7X0400DXR4IM42MSGU7OO1CE8T6X1AR5X2E04IK5PDYn0404JYEIYDKY2PXR4IM42MSGU7OO1CE",
  "8T6X1AR5X2E0Y15YCLY590Jiqe0003JYEIYDKXR4IM42MSGU7OO1CE8T6X1AR5X2E0Y2PY15YCLY5923QJiga0",
  "200NE0YTFYEIYDKY15Y2PXR4CE7O8TIM6X1AR5X2YR842MSGUO1YH7YI3YCLY592QGNdWwe0209KZU9E0YTFYE",
  "IYDKY15Y2PXR4CE7O8TIM6X1AR5X2YR842MSGUO11DKXqm0100KZU9E0YTFYEIYDKY15Y2PXR4CE7O8TIM6X1A",
  "R5X2YR842MSGUO11DKXqm0100KZU9E0YTFYEIYDKY15Y2PXR4CE7O8TIM6X1AR5X2YR842MSGUO11DKXqm0103",
  "LZU9E0YTFYEIYDKY15Y2PXR4CE7O8TIM6X1AR5X2YR842MSGUO1a2D0LXqm0001LZU9E0YTFYEIYDKY15Y2PXR",
  "4CE7O8TIM6X1AR5X2YR842MSGUO1a2D0LXqm0001LZU9E0YTFYEIYDKY15Y2PXR4CE7O8TIM6X1AR5X2YR842M",
  "SGUO1a2D0LXqm0001LZU9E0YTFYEIYDKY15Y2PXR4CE7O8TIM6X1AR5X2YR842MSGUO1a2D0LXqm0004LZU9E0",
  "YTFYEIYDKY15Y2PXR4CE7O8TIM6X1AR5X2YR842MSGUO1c4D0LXqm000H3e5P42e2G0300019e5P42e2GXR4MS",
  "GU7OO1IM159Y01009XR4IMe5P42e2GMSGU7OO12K59a02029e5P42e2GXR4eI5MSGU7OO109a0000Ae5P42e2G",
  "XR4eI5MSGU7OO1IM1KAa0100Ae5P42e2GXR4eI5MSGU7OO1IM1IAa0104060FI0E1012O4317306XR22J0822K",
  "14X051052A51052eaWcWXgreWWWlWWWiWZWZWWkuWzmWWkuWXucyWWWyZkXucyZmjudWxmWWWWWiWXWZkWdaaW",
  "ufmuWWbmXiWkWgL0YWaWWWWWemWWmeWmWYWYaWWeWXWmWWmWXWWeaWWmWWXWWWYWWWaWWaWWeoWeWaWWWWWWWW",
  "WWWWWWaWXWWWW00XWYmWWWYaeWYebWgeXWXYWWaWWqgWWgWWmWbYWWeWWWmWWXWWWYWXYmWafWaqYeWamfeWYm",
  "XWaeWYWWoWWW00mmYWeWWXXWWbWWWaWXWXWWceWimWWceWWyYiWXWkXdWyYkXuayZmfmWXWWWaWWWWcWZWWmeW",
  "mXmXWmeaWcbW00X///y/ul///vtd/xlr/flz/zx//t/+th//f/+//rv//l//+///z///x/yw//pj/odvl/s/jl",
  "/w/z/talxZ+x///V0002989ACDEFGH"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : armIsa.Hints := _decH #[
  "dS3L111P1O1R0U07070L3Q160HB60L3V0X30L0J623V0A0K0X30L0E0C0L1L0L0K0L0L060J5I220A0I32020I",
  "4I220A0I32020I4I220A0I32020I4I220A0I32020K0I0J1C5I220A0I32020K0C1A035L06726I0C030L0E0C",
  "1L0L062A4T160A0T2A060X40T1A060X40O0C260J5E2E4E2E4E2E4E220E0J1C5L220C0L1L0L0K0L1L0L0L06",
  "0J5I220A0I32020I4I220A0I32020I4I220A0I32020I4I220A0I32020K0I0J1C5I220A0I32020K0C1A2L0A",
  "0L0K3I0I0L0L066L06020C33020C1X00A0A0A0J6E0E590E590E59020E0J0C6L020C1A0L4L0L011R1A0A0L4",
  "L0L0Q0L111L3K0H0K0A2K071K0X00L0L0A0L1L0L0Q0L0K211L3K0H0K0A2K071K0X00L0L0A0L1L0L0Q0LXA0",
  "01L00102ABPI74SDODX17K7X25U91FR2X5QAa02105BPI7X5Q4SX4X505G000BX5Q4SDODX191I7X4X5BP7X25",
  "UFR1X4Bo0100BBPI7X5Q4SX4X5DODX17X25U91FR2LEBeG2154Y6LBPI7X5Q1K401004Y6LBPI7X5Q1K401004",
  "Y6LBPI7X5Q1K401025Y6LBPI7X5QY9K0500015Y6LBPI7X5QY9K0500015Y6LBPI7X5QY9K0500015Y6LBPI7X",
  "5QY9K0500035Y6LBPI7X5QaEK0500025BPI7X5Q4SX4X505G000B4SX5QI7X4X5FR7X25UBPDODX1911X4BY81",
  "01Cb0X4X5Q4SI7X4X5BP915UFR7X2DODX11X6CaG110Cb0X4X5Q4SDODX191I7X4X5BP7X25UFR3E3LCXa0362",
  "AX5Q4SI7X4X5BP915UFR7X2DX12X4KAY8200BbUX6X5Q4SI7X4X5BP915UFR7X2DX12X4OBaH201Dc2X4X5Q4S",
  "I7X4X5BP915UFR7X2DX1bUX6c3O1TDYaG111Dc2X4X5Q4SI7X4X5BP915UFR7X2DX1bUX6c3O1TDYaG115DX5Q",
  "4SI7X4X5cQX4BPcRK915UFR7X2DODX112De8100DX5Q4SI7X4X5cQX4BPcRK915UFR7X2DODX112De8100DX5Q",
  "4SI7X4X5cQX4BPcRK915UFR7X2DODX112De81084eMLBPI7X5Q1K401004eMLBPI7X5Q1K401004eMLBPI7X5Q",
  "1K401025eMLBPI7X5QePK0500015eMLBPI7X5QePK0500015eMLBPI7X5QePK0500015eMLBPI7X5QePK05000",
  "35eMLBPI7X5QgUK050003C4SX5QI7X4X5FR7X25UhGX4BPDODX1910CY8001B4SX5QI7X4X5FR7X25UBPDODX1",
  "9113BY8100C4SX5QI7X4X5FR7X25UhGX4BPDODX191223CY8208CiG3BPI74SDODX17X25U91FRX4X5X5Q0CXa",
  "0000CiG3BPI77X25UX4X5X5QFR4SDODX19112CXG100CiG3BPI77X25UX4X5X5QFR4SDODX19112CXG10724Sk",
  "O11L2010024SkTL02000424SlL11L2010024SlQL02000K040G60H27231E4230232260E2322X42222a32220",
  "XL2220M22E1322E1022E1XU2222dJ22202226232322923228222212220XA2222X922220YXWWWuWjeWeWWXm",
  "WwmhmWmZuaWduWZyln+duWWWkWdmWZmcWWyZlWWXuc+Xuc+Xuc+Xuc+WWmeWc+WWc+jyxvtmWWWWWWXyWWWljy",
  "ZyWWkXtmWWyZlWyZlWyZlWyZlWWYWWZtmWyZ/uhmgL0eYaWYWWWWmaeWWWWWWWWWaWWmWWWWWWWWWeWeWWWWXW",
  "YWWmWaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWWfWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWWmWWmWXWWW",
  "WWWmWWWWW00XYWWWWWWWYaWWWWqWWWeYWWgWWWWWWWrgaWamXWWWmnWWeWYaWWmWWWmWWWmWWWmWamWWXWWXYW",
  "WWWWWWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWeWYeWWmaWWnWeWYmWW00eWWWeWWWYWWWWmWWYXmWWX",
  "uWWXeXWsYuhXeWWWcWZmWXuYWWkXdWYWyYlWyYlWyYlWyYkWWYWWYkWXYla+fypmWWWWWWWyWWWdWyXyWWdWpm",
  "XWkXdmkXdmkXdmkXdWWmWWWpmWaWpWXoW00l//xt/zx////tl/xt///+d///lv//X//////+mZp/o/z//++y//",
  "l/xp/+///+///+///+//o///y//zv///////yz+eyls/zx+f///l/kl/t/zv//l///l///l///l/vl/+gt/+n/",
  "l/w///V0003B89ACDEFGHLM"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 96),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_forward_connect_subsumer : armIsa.Hints := _decH #[
  "Z63I1M0208080K3I160H088K0E3E160F0C1A030K0E0E0E0E0E3G0G0A0D0G0H2316030E0E2C2916090E0E03",
  "0J130J0E040A00040F0C260H0I0K1E0E0J1E1F061H03090H1303090H1G1D190G0G03033M0M03060F0J5I0E",
  "040J0404080A380A0M1K0J0K0A0F0J5M03B0000000234L52HI2043620054L52HI9ML8304F5630394L52HI9",
  "ML8QFUKO0P4139Y6101B4L52HI9ML8QFUKO0P4XNDXOG2E3BY6204000000214X201000144LYP0YTI5204C00",
  "274LYUK52YTIZ4EYP0Z6F07C00074LYUK52YTIZ4EYP0Z6F07C006C4La13ZPGZLDYUKZVM52ZN9YTIYP0Z6FZ",
  "4E0Ch000802016ZL230202062H230202062YL230202062622204Y151052A51052YeWdiWWaWkWWWkuWkXeWY",
  "WWWqaWWWWWXiWhWXuWeXkkubu50YWfXWWWWXWWeWWWXWWWWWW00nWmXWeaWWXaWWWXWaaYXWammWYWWmWaeWWm",
  "oWWXeW00ZaeWWWcXYWcencaWWWWWWWmWWWWWeaYXWWuqWWdcWWv00d////+j+/z/lp//yp///z/ttxz/s+fdvZ",
  "+u/tl/++h//zl/V00010"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_collect_and_sort : armIsa.Hints := _decH #[
  "b3291815121L0L2K063M0M0B33000F000E0H2G3I0I0E0H160F0C2I061G0C2I061C0F0F0F0F0F1F1A0K0H0J",
  "0K0H160B145E2I0V0A0K0C0E3I160I0G0K0C0B0K0K030K0K0H1H0K0H0J0K0H0C0K0H2L0K0H1J1K0J1I1K0K",
  "7K0E0J0H3K0H0D0D0J130E0G034G0H3F0F3G5G0H3F0F3G5G0H3F0F3E5E0H33030K0E0J0C3E5E0H0K0C3303",
  "0K0C430E0K0H334E0H0K0C3G0G0C0K0C2G0G0K0C0J1E0I0E0343434E0K0I0J0C4I0K0CQ04C2FX2694D1L40",
  "10064D69C2FX2A5883KLF60301BLL4D69T3OMU0C2FX2A588PB1FBXX8113CLL4D69T3OMU0C2FX2A588PBKK1",
  "GCXX8100DOMPBLL4D69T3KKVFC2FX2U0A5881EDXX2108BLLY4F4D69T3OMU0C2FX2A5881BBYG111BLLY4F4D",
  "69C2FX2A588T3OMYFB0BXe0000AY4F4D69C2FX2A588LLU0T31GAu0100DLLY4F4D69T3OMYFBU0C2FX2A588Y",
  "G42GKDcG20C1ZVL0100025a5I69C2ZVLFX20500005ZVLC2FX2a5I691K501005ZVLC2FX2a5I691E501035a5",
  "IZVLaQD69C20500005ZVLa5I69aQDC21K501005a5I69aQDC2ZVL1K501018a5I69aQDC2ZVLaSKb03aUE0800",
  "018a5I69aQDC2ZVLaSKb03aUE0800018a5I69aQDC2ZVLaSKb03aUE0800016a5I69aQDC2ZVLaSK0600065ZV",
  "La5IaQD69C20500005a5IZVLaQD69C22KE502013ZVLC2aQD0300005ZVLa5IaQD69C21K501053ZVLC2aQD1K",
  "301003ZVLC2aQD1K30104020K2E2302aF2260XS22K02Y551XN51yWXy+lWWWZWXuW+uWiWdWZwuWWydrukZwy",
  "dXzkZm+WWWiWYrgmeeWcWWWWWWWWhmWcyWeWWeWWcWZWaZsWkWcgL0mWeWWWWWWeWaWXWWWmWeWaWWWmWXWWWW",
  "mWWWeWWWaWWWaWeWWWWYYaWeYWmaWWmWXWWWXXWeWWXWmWeWWWWWWWW00eWbWWWWWYaWYeWoWWeWaWYeWWgWWm",
  "WWWeWWWaWWWYWWaYWbWWWWXXYWanafYWWeWWomWWmoamWWmeeafWWmWWmW00micZWWWfWWuWkeWaWZWXuWXWiZ",
  "mucXuiZWycXmkWXWaWmWWYWWWYWWWWWaWXXuWYiWWWWWWmYWXWWfoWceWW00dd/m/////xmZul+h//d/p/vl//",
  "X/+////l///t///x//tv/m////zzx/sztjx//a/+e//++xs/+k/dltiZsl/+//V00010"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : armIsa.Hints := _decH #[
  "dH2A2R1L3I0H0I0A2K011I0X00L0L0A1L1A1O1R3L0A0L0A4T1L060L0C0P0P0L0A0L0A3L1A0Q0C060L0A0L0",
  "A1L0A0L0A121E060J1K0K03033303330333030I0K0J0C3L0L0I0C1L0L0D0C4L0L0G0G0K1A030C390G06030",
  "C5K0K0K0C0I0C030C2L1A0I0C030C0L0I0C030C2L0633030F390K0D0K0G0H243K0K0K0H160K0C2G061G0C2",
  "K061C0K0K0K0K0K1K160L0H0L1A0J0L0H39330L0G0L0C2I1A000I16090I1G0C0L0H2I1A000I16030I0L0H0",
  "F060L0H5I0L0L0C030C0L0H2G1A000G160I0G030C0L0H1L060L0H1L0X01R0L2K0H0K0A2K011K0X00L0L0A0",
  "K0L060L1213060J1K0K0E0E3E0E3E0E3E0E0I0K0J0C3L0L0I0C1L060LR001L001022475P0200003479R5P1",
  "L301003475PEL0300055V147UX2X4RX2O1Q50100547X4RX2OV1UX22QP502037XNP47X4RX2OV1UX2XCQ0700",
  "072UX2471Q201028Y9QUX247V1X4RX2OYF2YHE0800008Y9QV147YHEYF2UX2X4RX2O1I801008Y9QV147YHEY",
  "F2UX2X4RX2O1I80105547X4RUX2YF2YHE1D501007UX247V1X4RX2OYF2YHE2D370203AUX247V1X4RX2OZP3a",
  "89YF2YHEa9G2DIAY020A747X4RUX2YF2YHE2Y0X0M2Y0Y083L0I70301CbD047X4RUX2bL9bG3YF2YHEbEIbHF",
  "2Y0X0M2Y0Y081KCmG113DbD047X4RUX2bL9bG3YF2YHEbEIbHFbCL2Y0X0M2Y0Y081GDmG100EbD047X4RUX2b",
  "L9bG3YF2YHEbEIbHFbCLbND2Y0X0M2Y0Y081KEmG109AcSK47X4RUX2YF2dE3YHEdGG2Y0X0M2Y0Y0810Ab010",
  "4AcSK47X4RUX2bL9YF2YHEeGF2Y0X0M2Y0Y08203AG208247fGQ0200022fGQ47020000347fPRfGQ1L301003",
  "fGQ47fSL030004147010000347gI3gG21I30100347gI3gG21I30104040D6082X6230202092iE22602Y86d9",
  "51mWuWXuykWWbWWWWiWamaWWWXYuWWkWWWahWWYbmZtWXWXWWWuWiWmkuXuWmWWWYuWWkWXuXWuXWZWWdZnuWW",
  "qWWWWWYyWWWZWXreaWWZWXr00XWWmWWWWWXWWWWaXYWXXWXWWWWmWWaWmWWaWWWaWWaWXWWWaYWXWWWWWWWXWW",
  "mWWmWWaWXWWWWaWYWWWWWWaXYXYamWWWWXWWeWWWWXWemW80mWgWWWWWamWXWWWnWWmnWoWWWfaWYeeWWYeWWY",
  "WWYgWoWWYXXWnaWYWWYWoWfaWfaWYeWoWWmYWXeWWWWWoWnWnYeaWnWWWYaWXWeWWaeW10eXWuicYWWWWWWaWW",
  "WWWWWWWeWXcWWWWXWWWWmXpWWWWWYWeWaWXceWvWWWWWWeWXcWWuWaeaWXWaZXmueWWWWWWWWiWaWXWWWWWWWX",
  "WWW00Zx+l/X/////o/xzx/+z/+cz+vxt/it/xllk/xltlx//xh+x/vxyz+zmkv//x+f/at/at/vl+h/+/v/yd/",
  "///+h+z+zxdt+zo//xt/z/k//tl/T0001789ACDEF"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 256),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_forward_collect_and_sort", [i64], [i64]), 16),
   (("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_forward_check_clause", [i64, i32], [.bool]), 384),
   (("kissat_forward_connect_subsumer", [i64, i32], []), 160),
   (("kissat_forward_reconnect_irredundant", [i64], []), 224)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_remove_duplicated_binaries,
    hint_kissat_forward_flush_large, hint_kissat_forward_dense_roundtrip,
    hint_kissat_forward_reconnect_irredundant, hint_kissat_forward_scan_literal,
    hint_kissat_forward_check_clause, hint_kissat_forward_connect_subsumer,
    hint_kissat_forward_collect_and_sort, hint_kissat_forward_subsume_during_elimination]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
