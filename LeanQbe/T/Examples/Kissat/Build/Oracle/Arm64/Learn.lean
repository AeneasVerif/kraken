module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X13)))]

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

@[expose] def hint_kissat_determine_new_level : armIsa.Hints := _decH #[
  "830010002031405061001600101040010120e1000X4000XyiN00000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : armIsa.Hints := _decH #[
  "dD2718160129090610053A0608080B8C0030000D0E05030C0E0F010F0G06050F06050F060541160EAH063D",
  "0I056J0J3J0E0D0G0C051B0E3K020E063L0603060E060B0603060E140K060602060G0B1E030D0E03030D0E",
  "1M0J0D0M0M03033N0N030B0G0250060E0002200130010N060206010G025N030E2E12100100020614050014",
  "0606000210130210230B1M0D1J1G1F130N401B100B0010012B00002130001000200626062A2O0638063702",
  "08070001160E01050I0A08160106020014050010000B160A361B040B00180606140214130214230B1D0J1C",
  "1G1F130N441B140B0414012B0404213000100020062606S00160010254PQ8NA67E940QRS5K40054PNA67Q8",
  "E95JFG465I50784PQ8NA67XUQXVRE9Y0S08Y400154PE9Y0SXUQXVR05200084PQ8NA67XUQXVRE9Y0S1O8Y41",
  "00B4PE9Q8YBOYLINA67XUQXVRY0SYFH1TBXXI100B4PQ8YBOYLINA67XUQXVRYFHE9Y0S3DGCBuO356E4PYLIQ",
  "8NA67XUQXVRY0SYFHE9Z8TZEKYBOZLL0EguA001E4PYLIQ8NA67XUQXVRY0SYFHE9Z8TZEKYBOZLL0EguA002D",
  "YLI4PQ8NA67XUQXVRY0SYFHE9Z8TZEKYBO0DYu900014P010001EYLI4PQ8NA67XUQXVRY0SYFHE9Z8TZEKYBO",
  "a140Egu9002HYLI4PQ8NA67XUQXVRY0SYFHE9Z8TZEKYBOa2Ka14a7Ga660Hou9000HYLI4PQ8NA67XUQXVRY0",
  "SYFHE9Z8TZEKYBOa2Ka14a7Ga660Hou9007LYLI4PQ8NA67XUQXVRY0SYFHE9Z8TZEKYBOaV3aKJa2KaTNaLDa",
  "14a7Ga660LgYu900A44PE9Y0SXUQ10421020000003C4PY0CY0SdBGdDFcN6dF3d9JE9cL4d7Dd6M0Cu0002A4",
  "PY0SdBGdDFcN6dF3d9JE9cL4d7D0Ai000154PY0SdBGdDFcN605000274Pf97f88eSOePAf18f6707ZO00244P",
  "fHIfJ8fIA104A10234PfHIfJ810321110000003B4PfHIh6Gh8FgH6hA3h4CgE0gF8h2Jh1D0Bi2002A4PfHIh",
  "6Gh8FgH6hA3h4CgE0gF8h2J0Ai200154PfHIh6Gh8FgH605200902031XK6314325300583141113213065831",
  "4111321306d9225262241A224102260YM22600uueqnmiaWnjngocnemXkeWXWaWWmZppiWWuueqnmiaWnjngo",
  "cneWWmYYWYWWWzmWWWZmuWWXxWXuWWWWWWWXWWWXuWdWWWyyXvx+WmWWWWWXvuWyeuL0aWWWWWWWWWWWWWXWaa",
  "WWWWWWWWWWWWeWemWWaeaWmaYYWWWeWWWaWWeqWWWXYWWmWaYWWWWWWWaWmeaWWWWWWWWW00aWWmYYWWWWmaYW",
  "WWXWWamYYaWWWWWWWWWWaWWmYYWWWWmaYWWYemaWWeWWYaYWeYXXWWWamWWWmaaYaWaWnWWemYnWWWeWWWYaea",
  "YWXWWWmXWY00eWWWWWWWWWamWWYWWaWdWWWWWWWWXvuWWWeWWWWWWWWWamWWYWWeWWWWWWWWWinWWWXmemWWvY",
  "aumWWWWWYWYWWmuWZWWWkiWyuWWWWWWWWWyuciWW00Z//////t++/xx///+/tx/h/z/noyZxql/////////t++",
  "/xx///+/tx/uvk/t//l//vtx/lxyz///ol//+/ttxt/p+y//kdwyp//l///xtdpvWX//+/ylxV0003B789A3BC",
  "DEFG"]
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints := _decH #[
  "ZQ3413171G101A1O1D0B020B3J5J5J5J2C0J02053J2C059U0B0U0F0N0V0X00X00X13J111B0J0E0F0V0X20B",
  "6F2F0B0M050C050N010C05110X20B4F0F0N0N0E0C052X30C050F3N0B0C051F010C050X10C0C0J0C0B0C0C0",
  "C1X40E1B020B3C5C5C5C260C02053J2605440B060E23060E16040216067604020E360E0E2634230B06L000",
  "00000ALDB746DG7493JOHAF05S0A0000ALD7493B746DGJOHAF05S1CA0100ALD7493B746DGJOHAF05S1CA01",
  "065LD7493DG5S1F50100ALDB746DG7493JOHAF05S2X48A0200BLDB746DGJOHAF074935SY2X41FB0106HY38",
  "LDB746DG7493Y2X4YNJYDX0YEX1YIJY6UJOHAF05S1NHdW0100IY38LDB746DG7493Y2X4YNJYDX0YEX1YIJY6",
  "UJOHAF05SYRX23NMCIdW0307ELDB746DGJOHAF074935SY2X4YNJYDX0YEX10EeW0000IY38LDB746DGJOHAF0",
  "74935SY2X4YNJYDX0YEX1YIJY6UZIX21CIZmW0109BLDB746DGJOHAF074935SY2X40B00023DG5SaTF030000",
  "6aTFLD7493DG5S16601006aTFLD7493DG5S16601062DG5S0200012DG5S13201002DG5S236202032DG5S162",
  "01002DG5S13201072DG5S162010392302gF2220G22200cuuWiWYrgmWWWiWiWcuWcztjxiWWWWWWWWmXuWuWZ",
  "mWWWWWxmWWahmWXtuZiWZkxszsWWrgL0YWWYaWeWWWWWaeWmWoWWmWWWWWWWemWaWXWYWWmXWWWaaWeWWWaenW",
  "WmeWXWWeWWWWWWWaWW00XWWXYWbWWWWXWaWfWXWWgWWWWWWbaeWYWWoXaWfWoWXYYeaoWXYaemWeaWWmWbWWWW",
  "WWYoWW00YeWWaWmWWYWmWaWaWYeXYipavaWWWWWaWWWWiWWXXmWWWWWfmXWWXoWWmWXaWncfoioWWWW00Zyd/z",
  "v/m////y/p/b/y//X//////mtd/x/+hyt/b+h/zxvdoh/zvtk//Zt/+l/m//////uh//V00014789A"]
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints := _decH #[
  "bK381M1I0O1N01023F0F062X2120G2C0C0J2J054D051606062P0P16020H0P01020614050H2604060614051",
  "614060E160B160406061405110B060B260B100T610E0101310B060B060B060B101A01000B0B100E1024040",
  "3010403030B1004341B000B031P00001402141C02041C0B1M0D1J1G1F1C0N441B140B0414012B040421340",
  "414042400200026010601100500360B0606100210140200140B130C1D1J1G140F401B100B0010012B00004",
  "0001000200626061601M0016001016475TBICO9M780680007789M47EN5TBICO1D7Y0101A78PX29M47ENHDK",
  "F5TBICO13Ao2100A789M47EN5TBICOHDKFQ30Ag00036475TBICOXOP781H68102747BICOY0HXOP785T07400",
  "0747BICOY0HXOP785T074002747BICOY0HXOP785T074006747Z5TBICOY0HXOP7826A7A200647XOP78ZA6BI",
  "CO06X0002847Z5TBICOY0HXOP78ZBA08A001847Z5TBICOY0HXOP78ZBA168A108547ZA6COXOP78054002447",
  "ZA6COXOP1344115C47ZA6CObKGbMFb10bOCbIJaU3aVPbGDbFM0Cu4002B47ZA6CObKGbMFb10bOCbIJaU3aVP",
  "bGD0Bu4001647ZA6CObKGbMFb10064001347COBI1032103147010003947COe3Je5GdG6e74e1DdVCdU30920",
  "02847COe3Je5GdG6e74e1DdVC082001040C20811XU5l///////////VXWmXnnYsXmmYbsbgemqecWeYeWWuue",
  "qnmiaWnjngoabYWbvWWXqaWWmWWWWWWdYWcWWeeYWgaaWmWpYWvmuuZZWaL0XWaaWWWWWWWWWWeaWXXWWXWWWW",
  "WfWWWWWYWWmWWWWWWWWWeWaWXWWWW00YWWWWWWWYWeeWWWYYXWmWYeWWWWWWWaWWmYYWWWWmmeWWWaYWWmqmWm",
  "YfebamWWmonWWeYWmWWYmWWaWYWWmWYm00mWWWWWWWWoWWWWWYWWWWWWWeWWWWWWWWWamWWWWWmWyWWWmWWWWW",
  "WWWWWWWWYWWYWWXWXWWWWXuWemkeXvWW00X/x//////xx/ll///xxz+/yfl///////t++/xx///++/lzl/tx/+",
  "cs/+/xilrs//++uyl/lv+d/uwp//p/x/+//w/V00008789A3BCD"]
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_reduce_purge", [i64], [i64]), 896),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_reduce_purge", [i64], [i64]), 896)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
