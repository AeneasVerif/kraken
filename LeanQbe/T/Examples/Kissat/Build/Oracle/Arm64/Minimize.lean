module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X14)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X15)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 13 .w64), (.slot 3 .w64), (.slot 5 .w64),
  (.slot 6 .w64), (.slot 7 .w64), (.slot 4 .w64), (.slot 12 .w64), (.slot 0 .w64),
  (.slot 8 .w64), (.slot 11 .w64), (.slot 1 .w64), (.slot 2 .w64)]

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

@[expose] def hint_full_min_mark : armIsa.Hints := _decH #[
  "I400102131404051607140820200009090505200000002391C3G50350000coaYb10XWW00mqW80YWWWW00Z/",
  "//++t/FXXeWG0000"]
@[expose] def ext_full_min_mark : List (SigEntry × Nat) := []

@[expose] def hint_full_sort_tmp : armIsa.Hints := _decH #[
  "cD2A1B0C08111D0C15191909205919092908000C040308240004040E070F09020G0G060F06190979030F08",
  "39080B0B09030F08300000203B0B300000203B0B300000203B0B300000203B0B03000F08300000203B0B03",
  "08064B0H0B000308030F300004243B0B0G0G500004243B0B0G0G500004243B0B0G0G500004243B0B0G0G23",
  "000F18300004243B0B0G0G2308180I180G080G03080338082B0B0J2K2J0J0L2L022K0L0B000H04086B0004",
  "08186B0004080C000F084040404009000F084009083B0B092G1F04250500200C4308S0000000356AH58BED",
  "C1204502305H58B6AEDC13043503325H5EDC16AXIE0500028XH46AEDH5XOGC18BXF008000086AH58BXF0XH",
  "4XOGEDC1198010086AH58BXF0XH4XOGEDC1138010676AXH4XOGC1YH9EDH50700007XH46AYH9EDH5XOGC113",
  "701007XH46AYH9EDH5XOGC1137010556AC1YH9EDH505000076AXH4XOGC1YH9EDH52307020256AC1YH9EDH5",
  "135010056AC1YH9EDH5135010056AC1YH9EDH513501045H5EDC16AXIE1M501017H5EDC16AeHIeFMXIE1970",
  "101AH5EDC1eP3eMGeI96AeHIeFMXIE30H4A0300DeQ0eS4eRHeP3eMGH5C1eI96AeHIeFMXIEED0D0002AeRHe",
  "I9eP36AeHIeFMXIEH5C1ED14A0100BeRHeP3eMGH5C1eI96AeHIeFMXIEED204B02029eI9eP36AeHIeFMXIEC",
  "1H5ED0900009eI9eP36AeHIeFMXIEH5C1ED204902028eP36AeHIeFMXIEC1H5ED19801008eP36AeHIeFMXIE",
  "C1H5ED19801063C1ED6A13301006C1hQGED6AhI3hLB196X21006EDC16AhI3hLBhR906G0000ciccWuuWkWW+",
  "ldpmWWW+WWlWWcijnmWWWWXmkuuWZWznxWznxWznxWznmWWiWWznmWZsdZsdZsdZscWWWiWYrgmWWWWWWWusig",
  "ne50YWXWWeWWWWWWWWWWWWnWWWmWWWWWWWamWmmmWWWXYWWWWWWWWWWWWWWWWWYWWXWWWXWWWWWWWWWWWWWWWa",
  "WeWWWWWaaeWaWWWWWWW00XWWmWaWWaWYmWWWWWqemWaeWYWWWWWYeWeeeWWWWnWWWWWWWWWWWWWWWWXXWWemWW",
  "WqWWWWWWWWWWWWYmYWbWWWWYoYbWYWWWWWaYG0YaZoWkeWWWeYXWmWYWWgWWbWWYdaymWWWWWockeWnaiyvaiy",
  "vaiyvaiymmaaWWiymYXppXppXppXpoWhWaWmWWYWWnWaWWkWdWWW00Zy/+//t//p/ul////+Zkd/tZ/xmX///x",
  "iXlld///+y////////////////yy//kl//+Z////////////wlv/m////uhxqlvZ////neVZWXWWeWWiWdmWWW",
  "WXynuWeyWal+WWWap+mmuWWWXZWWWWWWWWWWWWWWWWZZWWnmWWXyWWWWWWWWWWWWbmcWlWWWWdqahmcyWWWWkt",
  "000010"]
@[expose] def ext_full_sort_tmp : List (SigEntry × Nat) := []

@[expose] def hint_full_min_lit_dfs_m8 : armIsa.Hints := _decH #[
  "cI5J0101021N071A23071O1E131B1P150508100C250C1Q1M1R1K0K0K563D000000053G0H0502200716000L",
  "0C300C000I0C0I07070I0I0C070H0F001L0L16070L080H2H0H0H0H0H0H160505060401080G000G0H0L2000",
  "00022G07071505161615070G0808250704020G0268030F051404160704080323030303030307070H0F001L",
  "0L16070L080H2H0H0H0H0H0H160505060401080G000000022G07071505161615070G080825070G0268030F",
  "0514041607040803230303030303384615050505040502031G0G16070G0804240404040404000FH0019001",
  "03B49TBVP9J7SHANOPER3ENA10BXW0005249TB1120100E49TBVPXGR9J7SHANOPEXEMR3XKKXCQEN3145E030",
  "0E49TBVPXGR9J7SHANOPEXEMR3XKKXCQEN3145E0307NXR149TBXS4XUDVPXGR9J7SHANOPEXEMR3XKKXCQENY",
  "25YHLY7HY6GY85YM00NdqWW0004IXUD49TBVPXGR9J7SHANOPEXEMR3XKKXCQENXR1XS4Y6G0IaWW0002KXUD4",
  "9TBVPXGR9J7SHANOPEXEMR3XKKXCQENXR1XS4Y6GY85Z400KiWW0009IXR1XUD49VPXGR9J7SHANOPETBXEMR3",
  "XKKa60XCQENXS40ImW00095XR149TBa70bC5058004IXUD49TBVPXGR9J7SHANOPEXEMR3XKKXCQENXR1XS4Y6",
  "G0IaWW0002KXUD49TBVPXGR9J7SHANOPEXEMR3XKKXCQENXR1XS4Y6GY85c200KiWW0009IXR149TBXS4XUDVP",
  "XGR9J7SHANOPEXEMR3XKKXCQENcU00IaWW00085XR149TBcV0e25058003349TBeO11030101449TBeO1eT004",
  "0002649TBeO1eT0f35f5306G001040120340iWXaWWkWWWWZWWfWWzuWuWXaoXmWWXWWZWWfWWWWWXmWamWdkW",
  "WuWXaoXmiWWWmWXmWamWWWWdWeudWX+YgmiaWbgqjY10mWWWWmWWWWeWWWWWaWWaWWWYemWWWWWeWWWWWaWWWW",
  "WWWWYWWXWWWWYemWWWWWWaWWWWWYWWWXaWWWWWWWWWWWWXXYmWWWW00eWWWagWmWmaWWWWXYmaYWYYXaafWqaW",
  "aWWWWXYmaqWWWWWneYWmWoYXaafWqaWWYWWWWWneYgWoemeoYWWYWWWXWmmWWXWeG0aWWWWuWWWWWXWWWWWimW",
  "eWWWWWWWWaWWXWWWWWWWWWmWWWWZaWWeWWWWWWdaWYWWWmWWWWWWcZWWeZaWWuWWaWWWWWWW00X/d///th+/+/",
  "t////zw/tx/vxyttj+nt/sp///zw/st////+zlx+/+fxyttj+nt//xf///+zlxh+xc/cxx//x///z+c///z/kV",
  "uWWWeqXWXWeWWWWYbWeaWcaZeeoXkeWfiWWWYbWfeWWWWXYmaXWXsaZeeoXkeWWasWWWXYmaqXavWvaaWWaWWW",
  "YXvWWWYWn000070516789"]
@[expose] def ext_full_min_lit_dfs_m8 : List (SigEntry × Nat) := []

@[expose] def hint_full_shrink_lower_m8 : armIsa.Hints := _decH #[
  "X6430513031616230F0110001607100823230309090909130F011000160710082323030909090960019001",
  "0134964950360020000002295L10210020000002295XD1021007020A4B631430B32A020CB062B02A224112",
  "2B002241M22A20wemfXWWWwemfXWo90aWWWWWWWaWWeW00YYmaWWWWYYmaXa00eWWWWWWWeWWWWWW00X////xw",
  "/t////xw/tztVabWeWWWWabWeYe00030"]
@[expose] def ext_full_shrink_lower_m8 : List (SigEntry × Nat) :=
  [(("full_min_lit_dfs_m8", [i64, i32, .bool, .bool], [.bool]), 64)]

@[expose] def hint_full_shrink_blk_bool_m8 : armIsa.Hints := _decH #[
  "bU6K141R1T1L1B1U1Q1V0H0849092D0D0D0D2G0108CA0F3G0D2D0D1607000F3707030939071E09000C3I0C",
  "0I000C000700002N09090S0S48311G06000A08002906001P0P17000807080P0P2D0H0919091616190F011P",
  "0P16070M0809290909090909010F091P0P16070M080121010101010130000H0606370C090F08130371030F",
  "0831082J36390911010101030F01100016070008032303030303030508060F312505050531250505053125",
  "050505312505050509010F1831250505050908Q001900100FRH83C4KB5X0AK654OOQ7X1ERMUQVGTIL1GFm0",
  "100FRH8365KBC4AK4O5X0QVMUGTILOQ7X1ER2G1FeW02026C4KB5X0AK654O3M9J60300DC4KB5X0AK654OOQ7",
  "X1ERMUQVGTIL5HMIJ3Da05007XMMC4KB5X0AK654O1J70100FXMMC4KB5X0AK654OXLHQVMUGTILOQ7X1ER2J0",
  "FeW0210IXMMC4KB5X0AK654OXLHOQ7X1ERMUQVGTXNIXOJXQAIL10Im0108JXLHXMMYBJ5X0AK65YF34OQVMUG",
  "TC4ILYNEKBOQ7X1ERYK92FIJgWW4205JYBJ5X0AK65YF34OQVMUGTC4ILZ9NZDSYNEZ8IKBOQ7X1ER4HDG0JaY",
  "W1400IZFDYBJC4KB5X0AK654OYF3OQ7X1ERMUQVGTILZGGZEH0IXW2002MZEHZFDYBJ5X065YF34OZ9NKBC4OQ",
  "7X1ZDSYNEZ8IERZH0AKQVMUGTIL11MYa4111KYBJ5X0AK65YF34OQVMUGTC4ILZ9NZDSYNEZ8IKBOQ7X1ERZH0",
  "3HDGKaYW1308OZEHZFDYBJ5X0AK65YF34OQVMUGTC4ILZ9NZDSYNEZ8IKBOQ7X1ERZH0ZRAZOG0OimeW4004OZ",
  "EX2ZFX3YBX45X0AX56X6YFX74OQVMUGTCX8IX9Z9NZDSYNEZ8XAKXBOQ7X1ERZHXCZRAaT10OameW4004OZEHZ",
  "FDYBJ5X0AK65YF34OQVMUGTC4ILZ9NZDSYNEZ8IKBOQ7X1ERZH0ZRAbH90OameW40033cBMC4KB03000274OC4",
  "KBcBMAK5X0cDJ0700008cBMAK5X0cDJ654OC4KB11801008cBMAK5X0cDJ654OC4KB118010644OC4KBcBM154",
  "010154OC4KBcBMdD505000274OC4KBcBMdD5dH9dP107X00034cBMC4KB2Y0dN319401004cBMC4KB2Y0dN319",
  "401005cBMC4KB2Y0dN32Y0dN0195010C083D20230DC05BZD13131XA22EDQQ33F35G36H37I3443C230A38J3",
  "BK31L3233AM39N1Q2F32G52H62I724422C2A02J82KB2L12322MA2N9122MAJ22N99M2F32G52H62I724422C2",
  "A02J82KB2L12320M2F32G52H62I724422C2A02J82KB2L12320M2F32G52H62I724422C2A02J82KB2L12320j",
  "mWWjucyZkXsWWWWWiWXaWaukiXmWgrgWWWWWWWWZWWfWWWZWWfWXamiWWYecWWdWWWWWWyXZmWWWfpWluXmiuY",
  "rgL0YWWYaWWWWWWWWWXWmWWWWmWWWWWWmXWWWWWWeWWWWWWWWWWWWWWWWWmWWWamWWWWWWYWWWmWWWWWWWWWWW",
  "WXWWWWWWW00XWWXYWWWWWWWWWameWWWagWmWWmWeWqWWWWgbWWWWWWXYmaWWWXYmaYeWWYgaWmaaWXWWWfYXWe",
  "XeWomWYWWmWWWmWW00amXWauYiXcWoWWWWWaWWWWWeWaWmYWWWeXWWWmWWXWWWWWWXWWWWWWWaWWWWYWWZWdWW",
  "WuiWXuWWWWvWWWWmaeWWW00y//zv/////////o/d///th+//+//d+Z////Xrn/////zw/t///zw/txl//xZt+/",
  "tt/zWl/ixy/lzl+g//x/+l//+///VZWWYcWWWWWWWWWjWuWWWeqXWWXWWuXyWWWW+gkWWWWWYbWeWWWYbWeamW",
  "WayeXWeeWY/mWpaZWmYmXrWWaWXmWWXWWW000EB0516789OPQD"]
@[expose] def ext_full_shrink_blk_bool_m8 : List (SigEntry × Nat) :=
  [(("full_min_lit_dfs_m8", [i64, i32, .bool, .bool], [.bool]), 64)]

@[expose] def hint_full_min_shrink_m6 : armIsa.Hints := _decH #[
  "a82P1Q190719090C0C1E1N1U79090309020110001607000803230303030303050859093310000O28290931",
  "0719090C000O090F081808311S080801090909080805080829090841062B1908150906030906090908190F",
  "31010819010C060F061179010F0829080F010F452309010C18290909250418290909290704050C43200105",
  "0C190Q09190B190QT0000000034R6P8Q03000124R8Q0200026MUKNIE8Q4R6P06000064RIE8QMUKN6P15601",
  "0074RIE8QMUKN6PR507000294RIE8QMUKN6PR5X19X3109a00035IE6P4R8QKN0500006MUKNIE8Q4R6P1S601",
  "008MUY13KNIE8Q4R6PXPS20O82200AY7OMUKNIE8Q4R6PXPSY13Y600Ae00057IE4RY7OMUKN8Q6P1S701028I",
  "E4RY7OMUKN8Q6PYUS08000854R6PIE8QKN1B501005IE6P4R8QKN2B9502006IE6P4R8QKNZL91B601025IEKN",
  "4Ra0B8Q0500018a156Pa43a0B4RIE8QKN19801018a156Pa43a0B4RIE8QKN0800029a156Pa43a0B4RIE8QKN",
  "aD90900027a0B4R6Pa15IE8QKN19701007a0B4R6Pa15IE8QKN197010634Ra0B8Q0300015KNIE4Ra0B8Q050",
  "0005IEKN4Ra0B8Q291502025KNIE4Ra0B8Q11501017c25KNIEa0BbP14R8Q14711007bP1c44KNIE4Ra0B8Q0",
  "700026c44KNIE4Ra0B8Q215602010207B0XWeeWjmWccWuuWWxWWWaWYrgmWWWecWeWWWXmuWiWWWWWXmWWWYZ",
  "pWbvsWWWcWWoWjrgmWmL0XWWmWYYWWWeYWeWWWWWemYWeYYWYWaWmWmaWYWeXWaWWmWeWWWeWWWWeWWWWWWWa0",
  "0mWXWmWeWXXWWYaXWbWWWWbaeXWaXXYXWYWeWgYmXeWWqYmWeWaWWWaWWWYbWeWWWYmY00XWWamWZoWkeWWfWW",
  "WWWmWWWWWWWYWWWWWWmeWaWWeWWWmWWeWWvWWimWWWYWWWWaWWWWW00X///+d/z+//l/zyl/xty/m////mtZz/",
  "tzzxy/x/l/ew/yd/+dwk/l/t///p///xr/l///u/xVXuWYXWWmWYZmWaeZWlWWWWleyYWeYYaZWaWmWtbWZuWX",
  "ubnWmWeWWWiWWWagWmWWWdWa000080516789O"]
@[expose] def ext_full_min_shrink_m6 : List (SigEntry × Nat) :=
  [(("full_sort_tmp", [i64], []), 16),
   (("full_shrink_blk_bool_m8", [i64, i64, i64, i32, i64], [.bool]), 272),
   (("full_min_lit_dfs_m8", [i64, i32, .bool, .bool], [.bool]), 64)]

@[expose] def hints : List armIsa.Hints := [hint_full_min_mark, hint_full_sort_tmp,
    hint_full_min_lit_dfs_m8, hint_full_shrink_lower_m8, hint_full_shrink_blk_bool_m8,
    hint_full_min_shrink_m6]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize
