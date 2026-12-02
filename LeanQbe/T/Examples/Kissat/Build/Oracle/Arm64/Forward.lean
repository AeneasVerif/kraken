module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X15)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.le), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X22))),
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
  "Z72000111213141526170707080839090A091B2C5D0E1A0F0F0C1G060H0D060D0I0A0I0I1I0A0C0F3I0I0C",
  "0F0C0I2I061F0C3J0C0C7D0J0I0C2H0I0K3D160D5D160D5D160D5D160D2I0D0K0C3D160I0C0D2I0C0C0I0K",
  "1I0I7D0E0K0C3D0C0I0I0I090I0I1L0C0L0CK001M0010077091B24MD3F4H51L70102BQ8D3B2X194MLLO791",
  "70F4H52JNB0200CQ8X19B24MLLD370F4X3BH5O7913IJNC0302HXDEQ8X19B24MLLD370F4X3BH5O791X8JXCD",
  "XGFX9N0HXmW0002HXDEX8JX9NQ8X19B24MLLD370F4X3BH5O791XGFXHF0HXWW0002HXDEX8JX9NQ8X19B24ML",
  "LD370F4X3BH5O791XGFXHF0HXWW0004GXDEQ8X19B24MLLD370F4X3BH5O791X8JXCDXGF1NGXmW0102GXDEYG",
  "NQ8X19B24MLLD370F4X3BH5O791X8JXCD0GXWW0004DZ4J4MLLZ5NX19O791Q8B270D3F4H50D0000DZ4JX19D",
  "3B24MLLZ5NO791Q870F4H51ID0100DD3B2Z4JX194MLLZ5NO791Q870F4H51ID0102ED3B2Z4JX194MLLZ5NO7",
  "91Q870F4H5Z9I0E0001ED3B2Z4JX194MLLZ5NO791Q870F4H5Z9I0E0001ED3B2Z4JX194MLLZ5NO791Q870F4",
  "H5Z9I0E0001ED3B2Z4JX194MLLZ5NO791Q870F4H5Z9I0E0006D7091B24MD3F4H5LLZ5NX19Z4JO7Q80D0000",
  "D4MLLZ5NX19Z4JO791Q8B270D3F4H51DD0100D4MLLZ5NX19Z4JO791Q8B270D3F4H51DD010587091B24MD3F",
  "4H5LL080003eOE330301352313344365326020721E2032102252312442562621eF6iWYrgmWWZWYuWZXkibv",
  "mtcYuWWZzmWvWXmWZmXWWWWaWpXqZmWwr90YYYWWaWeWWWWWnWYWWmWaWWmWYWWeWYaWWaeWeWYYWXWWmafXWW",
  "WWWWWWW00XXWWWYWbWWWWaemXaWgWYWWeWXWWaWnYWWYaWaaXXWWqWeYamnWYWmWXWW00nWaWmWWYYWXWWeXXW",
  "aaWmmYYWeeWXimWeWWmmXuWWWWWWWXWmXnWWW00yy///v/m////pklyt/X/x//l/z//t+juZzxt/ttzz/+t/lx",
  "s+z/x+//z//V0007389A"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_forward_flush_large : armIsa.Hints := _decH #[
  "XG2N0N1013161E0E0E0F0F3202060J0C020C4D0I160C0L0L0C290C1C0L0K1L0L7L0D0K0C3L0C0L0L0L020L",
  "0J0C0L0L1I0C80000000014M0100004B34M7N901J4010384M7N90EJS2HEJFB319801008S2B34M7N90EJHEJ",
  "F2L9802049B34M7N90EJS2XE9HEJF09000094M7N90EJS2XE9HEJFB31L9010094M7N90EJS2XE9HEJFB31I90",
  "1002XA52XO6aWWWZWWrgqWWWuWfmWWyWb90XWaWXWYWWWWWaeXWWWYWWWW00mYWWmXeWWWXYaWmmXXaWWe00ae",
  "XWaWWWmmWeaWmWWieW00+/v/+lyd///yxt+Y/zyt//lV00000"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_forward_dense_roundtrip : armIsa.Hints := _decH #[
  "e224040A1M0A1M0A121G1N191718083L0L0L0J0J3I0I06100I0M0C430D160C0L0L0C03030C0C1L0A0C0O0C",
  "2O0C0H0C0C0L0L0L3E0C2C330D160C0L0L0C03030C0C1C2M0C161808080M0F0C3L0A1F0C3I0A190K0C0H0M",
  "0303560D090L0I0I0L0M3D090C0K0C3I0I1E0D0C1I0H0J0I2000190C0K0C3D090C0K0C0N0N1I0I13060L0D",
  "0H4L060I0I0D0D0H4M0C0C0K1I0I0IOL0I0K0C1M0M0M3L0C261M0M0M0P3Q0I0I0P0M0M0K0M03061H0L020H",
  "0L0L020H2D0J1L02023909020603062M0M0E0K2E0A090M060M0A030629022I0I0Q0M0M0K0M03061R0C0H0L",
  "020H0L0L020H1R0C1D0J1L02023909020603062M0M0R0C0E0K2E0A090M060R0C0M0R0C0A030629020R0C1R",
  "0CX3000000031410100005O77441IGG21B50100841KNG274O7R8M9IG3EFM80300941KNG274O7R8M9IGUM2E",
  "F90201BX3J41KNG274UMXCIM9IGO7R82EFB0200ETFX3J41KNG274UMXCIO7XDMR8XB0M9IG2ELEYW020FCYKE",
  "YLF41KNG274UMXCIM9IGO7R81LC01096ZCB41IG74G2O70600006O7ZCB7441IGG21N601018O7ZENZH8ZCB74",
  "41IGG21F801009O7ZENZCB74ZIMZH841IGG21L9G107Aa93ZH8O7ZENa2FZCB7441IGG22MLA0200Aa93ZH8O7",
  "ZENa2FZCB7441IGG23ML0A0301CaOLa93aNMZH8O7ZENa2FZCB7441IGG23D90C0303DaOLa93aNMZH8O7ZENa",
  "2FZCB7441IGG2b102JID02279bVNa2FO7ZCB74a3941IGG21M90100BbVNa2FO7ZCB74a3941IGG2c0Mc431LB",
  "XW0100BbVNa2FO7ZCB74a39c0Mc4341IGG23IDLBa0326441O7ZCBIG0400006ZCB41IG74G2O71L601006ZCB",
  "41IG74G2O71L601040000000341O7ZCB1R30101641O7ZCBe8ReGQeCP06XG000141010001741O7ZCBe8ReGQ",
  "eCPeII07ZG002A41O7ZCBe8ReGQeCPeJPeIIeNMeO30AbG000A41O7ZCBe8ReGQeCPeJPeIIeNMeO30AbG006F",
  "41O7ZCBe8ReGQeCPfG2f8Lf5DeJPfE9eIIf6JeO3eNM0FZXG006141010001641O7ZCBe8ReGQgCI06XG00394",
  "1O7ZCBe8RgDQgCIgHMeGQgI309b0000941O7ZCBe8RgDQgCIgHMeGQgI309b0008E41O7ZCBe8RhE2h6Lh3DgD",
  "QhC9gCIh4JeGQgI3gHM0EYu0003020A242304L22405XC6C52Y652g56ZF6aoWWWcWWWWWZWWWuWkamWWWWWWW",
  "WmWiWWWXmWcWZnaWWWWWWZmWgWkWWZttlk+yWWWyWWeWaWWWkWWmYXWWWWWZmWWZmWyWWWWWaWWWpWWyWWWcWW",
  "YWWWfmYXuWrgnY10enWWnYWmWmeeWYWWWXYWWaemWWYWXYXWeaWWmWWWgWWnWWWWWWaWWeWWWWWWWWXWWmaWXW",
  "WaWWYWWWmWeWWWWWYWmaWXWWWXXWmYWWWeWYaYWeYWeXWWWWmWWWWWW00aWmWenWfWeaaWXaWWWmeYYaYaWWWW",
  "nWmaYWWfWWWXWeeaeWWYWYWWbWWWWWWWWmqWeYWmmWYqWXgWWeWbeWWeWneeYYWmXWWmmgXXWYaWXYnebXebWm",
  "mXWeWWWWae80YaWWWWXYWWencaWWWWWWWYWWWaeWWWnWYafnWWWWWWaXoWWWceWnopbcgimWWiWmWWXaWWcWWi",
  "WWeWWWiXqWWXmWiXWWWWWWWeXWWimWWWWWWWWaWmWWumWWWW00///p+l/cy/b/lpp/yp//+llxxpxt///+j+/t",
  "v//a///z/lltl//x/v//m///////++p/lv++//wZ/zh+ld/qd//l+jdlvx+/z/+k/eyb/xt/zwzlrzlqkY/z/l",
  "////tlF0001689ABCD"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_reconnect_irredundant : armIsa.Hints := _decH #[
  "ZI2S1P9L062I0A0T0T03310R0D0R0I0H2932020I0H160U0C2206120C2I061C0L0L0U0U0U1U1A0K1I2M3V4L",
  "3V0M0C030M0M010M0T0Q4L0L0M0M0K0M0906170C0H0I020H0I0I020H170C1D031I02023J0J0206090K5M0M",
  "070C0E0K0E0E0F0A3F0A0J0L0K070C0L070C0A090K5J02070C170C0L0HF0000000038P6S4B2LM3020288P6",
  "S4BU1PTQ3VRLM1U8Z811398P6S4BU1PTQ3VRLMKL129Z8100A8PPT6SLMU1Q3KLX0D4BVR1IAnG1044Y5U8P6S",
  "4B0400027Y5U8P6S4BU1PTQ307YG0007Y5U8P6S4BU1VRPT07XG0009Y5U8P6S4BU1PTQ3YAIVR1M9gG1138Y5",
  "U8P6S4BU1Z3QVRZ2T178ZG1104Y5U8P6S4B040001AY5U8P6S4BU1Z3QVRZ2TZ47Z8L0AxG003DY5U8P6S4BU1",
  "Z3QVRZ2TZ47Z9LZ8LZE9ZDM0DXhG000DY5U8P6S4BU1Z3QVRZ2TZ47Z9LZ8LZE9ZDM0DXhG008IY5U8P6S4BU1",
  "Z3QVRZ2TZ47aA2a2IZVDZ9La8Ja03Z8LZE9ZDM0IXehG001020822YA51ZR6ZsWWWWWXuWWWZsWZnaWWWWWWWX",
  "uWWWkydjWeWWcWZWaZsWkWWl/A0YWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWWeWWWWfWWXWmWeWWWWWYWWW00X",
  "WYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWWamWeWamWWmeeafWWmWXXWW00XoaWWWWWuaeWXoafnWWWWWWWWmuYW",
  "WYiXaWWWmYWXWWfoWceWWW00z/v/d//cy/b/tz+kl//a///px++y+z////o//l/s/+k/dltiZsl/zz//V00009",
  "89ABCDEFG"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_scan_literal : armIsa.Hints := _decH #[
  "aT611I101U143S07073N0N0A0M0H2D16030D032C2J160J0303090K1K0M0M0D0N2C6903160X02M0L0D2B031",
  "60A163G0H0F065E250A0J0C150V0A0J0C0E25060A0J0C030M0M0G0M090K432J0A033J0J03332J0A033J0J0",
  "3332J0A033J0J03332J0A033J0J0E030K1C0C432J0A033J0J0E0C0C780A0C0A0C580C580C0C280C092M060",
  "9060C2M060C460C6I080L0C1C0M0K1L0L7L0J0K0C3L0C0M0M1M0N0M1J0DM001T00111DO7I442MSGU7QCI8P",
  "6X1A15X2E0TN19DXf0100EI4O7TNVMCI7Q8P6X1A15X242E0MSGU239Er02047XRNI442MSGU7QO74DL8T7X04",
  "80DXRNI442MSGU7QO7CI8P6X1A15X2E04DL8TDYn0484JYEDYDLY2TXRNI442MSGU7QO7CI8P6X1A15X2E0Y18",
  "YCMY590Jiqe4003JYEDYDLXRNI442MSGU7QO7CI8P6X1A15X2E0Y2TY18YCMY5923RJjga0230NE0YTFYEDYDL",
  "Y18Y2TXRNCI7Q8PI46X1A15X2YRG42YHBYI3YCMY59MSGUO72RJNywf0239KZU9E0YTFYEDYDLY18Y2TXRNCI7",
  "Q8PI46X1A15X2YRG42MSGUO71EKXqo0110KZU9E0YTFYEDYDLY18Y2TXRNCI7Q8PI46X1A15X2YRG42MSGUO71",
  "EKXqo0110KZU9E0YTFYEDYDLY18Y2TXRNCI7Q8PI46X1A15X2YRG42MSGUO71EKXqo0111LZU9E0YTFYEDYDLY",
  "18Y2TXRNCI7Q8PI46X1A15X2YRG42MSGUO7a0E0LXXqo0001LZU9E0YTFYEDYDLY18Y2TXRNCI7Q8PI46X1A15",
  "X2YRG42MSGUO7a0E0LXXqo0001LZU9E0YTFYEDYDLY18Y2TXRNCI7Q8PI46X1A15X2YRG42MSGUO7a0E0LXXqo",
  "0001LZU9E0YTFYEDYDLY18Y2TXRNCI7Q8PI46X1A15X2YRG42MSGUO7a0E0LXXqo0004LZU9E0YTFYEDYDLY18",
  "Y2TXRNCI7Q8PI46X1A15X2YRG42MSGUO7c2E0LXXqo000H3e3T42e0D0310019e3T42e0DXRNMSGU7QO7I4189",
  "Y11009XRNI4e3T42e0DMSGU7QO72L89a42029e3T42e0DXRNeG8MSGU7QO709a1000Ae3T42e0DXRNeG8MSGU7",
  "QO7I41LAa1100Ae3T42e0DXRNeG8MSGU7QO7I41IAa1105060DH0C101222317L2306XR22I0822J15X051052",
  "A51052hG6aYWZWWrgqWWWdmWWcWXmXmWdiWkuWWdiWWyZkWWWkXtWyZkXucyZmjuWWWWiWXWZkWdaauufmuWWb",
  "mXiWkdgL0XWYWWWWWaeWWeaWeWXWXYWWaWWmeWWeWWmWaYWWeWWWmWWXWWWYWWWWeoWeWaWWWWWWWWWWWWWWaW",
  "XWWWW00mXeWWWXYaWXaYmbaWmWnWWYWWgbWWbWWeWYnWWaWWWeWWWmWWXWWmWafWaqYeWamfeWYmXWaeWYWWoW",
  "WW00eeXWaWWWmmWYmWWYWWmWmWZaWceWWZaWWkXcWWmdWpmkXdWyYkXuauXWWWaWWWWcWZWWmeWmXmXWmeaWcb",
  "W00///+lyd///yxp/ztw/qt+/+z//x//hr//q//l/wy//t///l//+///z/+//pj/odvl/s/jl/w/z/talxZ+x/",
  "//V0002989ABCDEFG"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : armIsa.Hints := _decH #[
  "dQ3M171Q1P112B0M3R160HB60M3V0X30M0K623V0A0L0X30M0D0C0M1M0M0L0M0M060K5I220A0I32020I4I22",
  "0A0I32020I4I220A0I32020I4I220A0I32020L0I0K1C5I220A0I32020L0C1A035M06726I0C030M0D0C1M0M",
  "062A4T160A0T2A060X40T1A060X40P0C260K5D2D4D2D4D2D4D220D0K1C5M220C0M1M0M0L0M1M0M0M060K5I",
  "220A0I32020I4I220A0I32020I4I220A0I32020I4I220A0I32020L0I0K1C5I220A0I32020L0C1A2M0A0M0L",
  "3I0I0M0M066M06020C33020C1X00A0A0A0K6D0D590D590D59020D0K0C6M020C1A0M4M0M07111A0A0M4M0M0",
  "R0M171M3L0H0L0A2L0B1L0X00M0M0A0M1M0M0R0M0L271M3L0H0L0A2L0B1L0X00M0M0A0M1M0M0R0MXA001M0",
  "0102ABQIB4SDPDX17L7X25U97F12X5RAa02305BQIBX5R4SX4X505K000BX5R4SDPDX197IBX4X5BQ7X25UF11",
  "X4Bo1110BBQIBX5R4SX4X5DPDX17X25U97F12MDBeK2354Y6MBQIBX5R1L481104Y6MBQIBX5R1L481104Y6MB",
  "QIBX5R1L481125Y6MBQIBX5RY9L05O0015Y6MBQIBX5RY9L05O0015Y6MBQIBX5RY9L05O0015Y6MBQIBX5RY9",
  "L05O0035Y6MBQIBX5RaEL05O0025BQIBX5R4SX4X505K000B4SX5RIBX4X5F17X25UBQDPDX1971X4BYA111Cb",
  "0X4X5R4SIBX4X5BQ975UF17X2DPDX11X6CaJ110Cb0X4X5R4SDPDX197IBX4X5BQ7X25UF13D3MCXa3372AX5R",
  "4SIBX4X5BQ975UF17X2DX12X4LAY9210BbUX6X5R4SIBX4X5BQ975UF17X2DX12X4PBaJ231Dc2X4X5R4SIBX4",
  "X5BQ975UF17X2DX1bUX6c3P1TDcaJ111Dc2X4X5R4SIBX4X5BQ975UF17X2DX1bUX6c3P1TDcaJ115DX5R4SIB",
  "X4X5cQX4BQcRL975UF17X2DPDX112DeP110DX5R4SIBX4X5cQX4BQcRL975UF17X2DPDX112DeP110DX5R4SIB",
  "X4X5cQX4BQcRL975UF17X2DPDX112DeP1184eMMBQIBX5R1L481104eMMBQIBX5R1L481104eMMBQIBX5R1L48",
  "1125eMMBQIBX5RePL05O0015eMMBQIBX5RePL05O0015eMMBQIBX5RePL05O0015eMMBQIBX5RePL05O0035eM",
  "MBQIBX5RgUL05O003C4SX5RIBX4X5F17X25UhGX4BQDPDX1970CcA001B4SX5RIBX4X5F17X25UBQDPDX19713",
  "BYA110C4SX5RIBX4X5F17X25UhGX4BQDPDX197223CcA238CiG3BQIB4SDPDX17X25U97F1X4X5X5R0CZa1000",
  "CiG3BQIB7X25UX4X5X5RF14SDPDX19712CZH110CiG3BQIB7X25UX4X5X5RF14SDPDX19712CZH11724SkO71M",
  "2010024SkTM02000424SlL71M2010024SlQM02000K040F60G27231D4230232260E2322X42222a32220XL22",
  "20M22D1322D1022D1XU2222dJ22202226232322923228222212220XA2222X922220YXWWWuWjeWeWWXmWwmh",
  "mWmZuaWduWZyln+duWWWkWdmWZmcWWyZlWWXuc+Xuc+Xuc+Xuc+WWmeWc+WWc+jyxvtmWWWWWWXyWWWljyZyWW",
  "kXtmWWyZlWyZlWyZlWyZlWWYWWZtmWyZ/uhpgL0eYaWYWWWWmaeWWWWWWWWWaWWmWWWWWWWWWeWeWYWWXWYWWm",
  "WaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWWfWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWWmWWmWXWWWWWWm",
  "WWWWW00XYWWWWWWWYaWWWWqWWWeYWWgWWWWWWWrgaWamXWWWmnWWeWYaWWmWWWmWWWmWWWmWamWWXWWXYWWWWW",
  "WWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWeWYeWWmaWWnWeWYmWW00eWWWeWWWYWWWWmWWYXmWWXuWWX",
  "eXWsYuhXeWWWcWZmWXuYWWkXdWYWyYlWyYlWyYlWyYkWWYWWYkWXYla+fypmWWWWWWWyWWWdWyXyWWdWpmXWkX",
  "dmkXdmkXdmkXdWWmWWWpmWaWpWXoW00l//xt/zx////tl/xt///+d///lv//X//////+mZp/o/z//++y//l/xp",
  "/+///+///+///+//o///y//zv///////yz+eyls/zx+f///l/kl/t/zv//l///l///l///l/vl/+gt/+n/l/w/",
  "//V0003B89ABCDEFGKL"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 96),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_forward_connect_subsumer : armIsa.Hints := _decH #[
  "YV3I142G0L3I160H0G8L0D3D160F0C1A033D0D0D3J0J0A0E0J0H2316030D0D2C2916090D0D030K130K0D0N",
  "0A000N0F0C260H0I0L1D0D0K1D1F061H03090H1303090H3E191J0303340403060F0K5D0D0N0K0N0N0G0A3G",
  "0A041L0K0L0A0F0K5403B0000000234M52HI20N3623054M52HI94LG30NF5637394M52HI94LGQFULO0PN139",
  "l6101B4M52HI94LGQFULO0PNXNEXOJ2D3Bl6204000000214X201000144MYP0YTI5204E00274MYUL52YTIZ4",
  "DYP0Z6F07XC00074MYUL52YTIZ4DYP0Z6F07XC006C4Ma13ZPJZLEYULZV452ZN9YTIYP0Z6FZ4D0Cx0008020",
  "16ZL230202062H230202062YL230202062622205Y151052A51052YR6YeWdiWWaWkWWWkuWkbiWYWWWqaWWWW",
  "WXiWhWXuyeXkkubvL0YWfXWWWWXWWeWWWXWWWWWW00nWmXWeaWWXaWWWXWaaYXWammWYWWmWaeWWmoWWXeW00Z",
  "aeWWWcXYWcencaWWWWWWWmWWWWWeaYXWWuqWWdcWWv00d////+j+/z/lp//yp///z/ttxz/s+fdvZ+u/tl/++h",
  "//zl/V00010"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_collect_and_sort : armIsa.Hints := _decH #[
  "b3291G18121M0M2L0634040533000F000D0H2J3I0I0D0H160F0C2I061J0C2I061C0F0F0F0F0F1F1A0L0H0K",
  "0L0H16051N5D2I0V0A0L0C0D3I160I0J0L0C050L0L030L0L0H1H0L0H0K0L0H0C0L0H2M0L0H1K1L0K1I1L0L",
  "7L0D0K0H3L0H0E0E0K130D0J034J0H3F0F3J5J0H3F0F3J5J0H3F0F3D5D0H33030L0D0K0C3D5D0H0L0C3303",
  "0L0C430D0L0H334D0H0L0C3J0J0C0L0C2J0J0L0C0K1D0I0D0343434D0L0I0K0C4I0L0CR001M001004C2FX2",
  "694E1M4010064E69C2FX2A88G3LMF60301BLM4E69T3O4U0C2FX2A88GP51FBXX8113CLM4E69T3O4U0C2FX2A",
  "88GP5KL1JCXX8100DO4P5LM4E69T3KLVFC2FX2U0A88G1DDXX2108BLMY4F4E69T3O4U0C2FX2A88G15BYG111",
  "BLMY4F4E69C2FX2A88GT3O4YF50BXe0000AY4F4E69C2FX2A88GLMU0T31JAu0110DLMY4F4E69T3O4YF5U0C2",
  "FX2A88GYGN2JLDcG23C1ZVM0100025a5I69C2ZVMFX20500005ZVMC2FX2a5I691L501005ZVMC2FX2a5I691D",
  "501035a5IZVMaQE69C20500005ZVMa5I69aQEC21L501005a5I69aQEC2ZVM1L501018a5I69aQEC2ZVMaSLb0",
  "3aUD0800018a5I69aQEC2ZVMaSLb03aUD0800018a5I69aQEC2ZVMaSLb03aUD0800016a5I69aQEC2ZVMaSL0",
  "600065ZVMa5IaQE69C20500005a5IZVMaQE69C22LD502213ZVMC2aQE0300005ZVMa5IaQE69C21L501053ZV",
  "MC2aQE1L301003ZVMC2aQE1L30104020J2E2302aF2260XS22J03Y551XN51e76yWXy+lWWWZWXuW+uWiWdWZw",
  "uWWydrukZwydXzkZm+WWWiWYrgmeeWcWWWWWWWWhmWcyWeWWeWWcWZWaZsWkWcgL0mWeWWWWWWeWaWXWWWmWeW",
  "aWWWmWXWWWWmWWWeWWWaWWWaWeWWWWYYaWeYWmaWWmWXWWWXXWeWWXWmWeWWWWWWWW00eWbWWWWWYaWYeWoWWe",
  "WaWYeWWgWWmWWWeWWWaWWWYWWaYWbWWWWXXYWanafYWWeWWomWWmoamWWmeeafWWmWWmW00micZWWWfWWuWkeW",
  "aWZWXuWXWiZmucXuiZWycXmkWXWaWmWWYWWWYWWWWWaWXXuWYiWWWWWWmYWXWWfoWceWW00ld/m/////xmZul+",
  "h//d/p/vl//X/+////l///t///x//tv/m////zzx/sztjx//a/+e//++xs/+k/dltiZsl/+//V00010"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : armIsa.Hints := _decH #[
  "dF2A211M3I0H0I0A2L071I0X00M0M0A1M1A1P113M0A0M0A4T1M060M0C0Q0Q0M0A0M0A3M1A0R0C060M0A0M0",
  "A1M0A0M0A121D060K1L0L03033303330333030I0L0K0C3M0M0I0C1M0M0E0C4M2J0L1A030C390J06030C5L0",
  "L0L0C0I0C030C2M1A0I0C030C0M0I0C030C2M0633030F390L0E0L0J0H2N3L0L0L0H160L0C2J061J0C2L061",
  "C0L0L0L0L0L1L160M0H0M1A0K0M0H39330M0J0M0C2I1A000I16090I1J0C0M0H2I1A000I16030I0M0H0F060",
  "M0H5I0M0M0C030C0M0H2J1A000J160I0J030C0M0H1M060M0H1M0X0110M2L0H0L0A2L071L0X00M0M0A0L0M0",
  "60M1213060K1L0L0D0D3D0D3D0D3D0D0I0L0K0C3M0M0I0C1M060MR001M0010224B5Q02000034B915Q1M301",
  "0034B5QEM0300055V74BUX2X41X2P1R5010054BX41X2PV7UX22RQ502037XNQ4BX41X2PV7UX2XCR0700072U",
  "X24B1R201028Y9RUX24BV7X41X2PYF2YHD0800008Y9RV74BYHDYF2UX2X41X2P1I801008Y9RV74BYHDYF2UX",
  "2X41X2P1I8010554BX41UX2YF2YHD1E501007UX24BV7X41X2PYF2YHD2E370203AUX24BV7X41X2PZP3a89YF",
  "2YHDa9J2EIAY022A74BX41UX2YF2YHD2Y0X042Y0Y0G3M0I70301CbD04BX41UX2bL9bG3YF2YHDbEIbHF2Y0X",
  "042Y0Y0G1LCmG113DbD04BX41UX2bL9bG3YF2YHDbEIbHFbCM2Y0X042Y0Y0G1JDmG100EbD04BX41UX2bL9bG",
  "3YF2YHDbEIbHFbCMbNE2Y0X042Y0Y0G1LEmG109AcSL4BX41UX2YF2dE3YHDdGJ2Y0X042Y0Y0G10Ab0104AcS",
  "L4BX41UX2bL9YF2YHDeGF2Y0X042Y0Y0G203AG22824BfGR0200022fGR4B02000034BfP1fGR1M301003fGR4",
  "BfSM03000414B01000034BgI3gG21I3010034BgI3gG21I30104040C6082X6230202092iE22602Y86d951mW",
  "uWXuykWWbWWWWiWamaWWWXYuWWkWWWahWWYbmZtWXWXWWWuWiWmkuXuWmWWWYuWWkWXuXcuXWZWWdZnuWWqWWW",
  "WWYyWWWZWXreaWWZWXr00XWWmWWWWWXWWWWaXYWXXWXWWWWmWWaWmWWaWWWaWWaWXWWWaYWXWWWWWWWXWWmWWm",
  "WWaWXWWWWaWYWWWWWWaXYXYamWWWWXWWeWWWWXWemW80mWgWWWWWamWXWWWnWWmnWoWWWfaWYeeWWYeWWYWWYg",
  "WoWWYXXWnaWYWWYWoWfaWfaWYeWoWWmYWXeWWWWWoWnWnYeaWnWWWYaWXWeWWaeW10eXWuicYWWWWWWaWWWWWW",
  "WWWeWXcWWWWXWWWWmXpWWWWWYWeWaWXceWvWWWWWWeWXcWWuWaeaWXWaZXmueWWWWWWWWiWaWXWWWWWWWXWWW0",
  "0Zx+l/X/////o/xzx/+z/+cz+vxt/it/xllk/xltlx//xh+x/vxyz+zmkv//x+f/at/at/vl+h/+/v/yd////+",
  "h+z+zxdt+zo//xt/z/k//tl/T0001789ABCDE"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 272),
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
