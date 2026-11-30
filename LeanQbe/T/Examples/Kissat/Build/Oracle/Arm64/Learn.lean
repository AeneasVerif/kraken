module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X10))),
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
  "dB2718160129090610053A0608080B8C003000010D05030C0D0E010E0F06050605060541160DAG063F0H05",
  "6E0E3E0D0F0I0C051B0D3J020D063K0603060D060B0603060D140J060602060L0B1D030M0D03030M0D1N0E",
  "0F0N0N03033M0M030B0L0250060D0002200130010M060206010L025M030D2D121001000206140500140606",
  "000210130210230B1N0F1E1I1L130M401B100B0010012B00002130001000200626062A2O06380637020807",
  "0001160D01050H0A08160106020014050010000B160A361B040B00180606140214130214230B1F0E1C1I1L",
  "130M441B140B0414012B0404213000100020062606S00160010254PQ8NA67E940QRS5K40054PNA67Q8E95I",
  "EF465I50784PQ8NA67XSQXTRE9XUS08Y400154PE9XUSXSQXTR05200084PQ8NA67XSQXTRE9XUS1O8Y4100B4",
  "PE9Q8Y9OYJHNA67XSQXTRXUSYDG1TBXXI100B4PQ8Y9OYJHNA67XSQXTRYDGE9XUS3FICBuO356E4PYJHQ8NA6",
  "7XSQXTRXUSYDGE9Z6TZCJY9OZJK0EguA001E4PYJHQ8NA67XSQXTRXUSYDGE9Z6TZCJY9OZJK0EguA002DYJH4",
  "PQ8NA67XSQXTRXUSYDGE9Z6TZCJY9O0DYu900014P010001EYJH4PQ8NA67XSQXTRXUSYDGE9Z6TZCJY9OZV40",
  "Egu9002HYJH4PQ8NA67XSQXTRXUSYDGE9Z6TZCJY9Oa0JZV4a5La460Hou9000HYJH4PQ8NA67XSQXTRXUSYDG",
  "E9Z6TZCJY9Oa0JZV4a5La460Hou9007LYJH4PQ8NA67XSQXTRXUSYDGE9Z6TZCJY9OaT3aIEa0JaRMaJFZV4a5",
  "La460LgYu900A44PE9XUSXSQ10421020000003C4PXUCXUSd9IdBLcL6dD3d7EE9cJ4d5Fd4N0Cu0002A4PXUS",
  "d9IdBLcL6dD3d7EE9cJ4d5F0Ai000154PXUSd9IdBLcL605000274Pf77f68eQOeNAeV8f4707ZO00244PfFHf",
  "H8fGA104A10234PfFHfH810321110000003B4PfFHh4Ih6LgF6h83h2CgC0gD8h0EgVF0Bi2002A4PfFHh4Ih6",
  "LgF6h83h2CgC0gD8h0E0Ai200154PfFHh4Ih6LgF605200902031XK6314325300483161113213074A110311",
  "101320307d9225262261A226102270YM22700ccYbaiZXWahigqnqgaWhoWWeXWWaWyyxWWccYbaiZXWahigqn",
  "qgWWaWmmWmWWdiWWWWycWWWkuWkWWWWWWWWeWWWkWXuWWddWkk/maWWWWWXvuWyeuL0XWWWWWWWWWWWWWWeXXW",
  "WWWWWWWWWWWYWYaWWXYXWaXWmmWWYWWWXWWYbWWWWemWaWXWmWWWWWWXWaaaWWWWWWWWW00XWWaWmmWWWaXWmW",
  "WWeWXaWmnWWWWWWWWWWXWWaWmmWWWaXWmWWoaXWWYWWWnWmYWmeeWWXaWWWaXXWnWXWaeWYaWqeWWYWWWWnYYY",
  "WXeWWmXWY00YWWWWWWWWWXaWWWmWXWXuWWWWWWWWkkWWWYWWWWWWWWWXaWWWmWYWWWWWWWWWZaeWWWiYaWWcen",
  "caWWWWWWmWmWacWWuWWZpWdcWWWWWWWWWyuciWW00//////z/tt++////tz+/w//lyitW+zZ/////////z/tt+",
  "+////tz+/+chtz//x//+j+/x+/dl//yp///tzz+z/y/td/xn+ta//x///+zvvvWXl/+/ylxV0003B89AB3CDEF",
  "GH"]
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints := _decH #[
  "ZQ3413171I101A1O1F0B020B3E5E5E5E2C0E02053E2C059U0B0U0L0M0V0X00X00X13E111B0E0D0L0V0X20B",
  "6L2L0B0N050C050M010C05110X20B4L0L0M0M0D0C052X30C050L3M0B0C051L010C050X10C0C0E0C0B0C0C0",
  "C1X40D1B020B3C5C5C5C260C02053E2605440B060D23060D16040216067604020D360D0D2634230B06L000",
  "00000ALFB746DI7493JOHAF05S0A0000ALF7493B746DIJOHAF05S1CA0100ALF7493B746DIJOHAF05S1CA01",
  "065LF7493DI5S1L50100ALFB746DI7493JOHAF05S2X48A0200BLFB746DIJOHAF074935SY2X41LB0106HY38",
  "LFB746DI7493Y2X4YNEYDX0YEX1YIEY6UJOHAF05S1MHdW0100IY38LFB746DI7493Y2X4YNEYDX0YEX1YIEY6",
  "UJOHAF05SYRX23MNCIdW0307ELFB746DIJOHAF074935SY2X4YNEYDX0YEX10EeW0000IY38LFB746DIJOHAF0",
  "74935SY2X4YNEYDX0YEX1YIEY6UZIX21CIZmW0109BLFB746DIJOHAF074935SY2X40B00023DI5SaTL030000",
  "6aTLLF7493DI5S16601006aTLLF7493DI5S16601062DI5S0200012DI5S13201002DI5S236202032DI5S162",
  "01002DI5S13201072DI5S162010392302gF2220G22200cuuWiWYrgmWWWiWiWcuWcztjxiWWWWWWWWmXuWuWZ",
  "mWWWWWxmWWahmWXtuZiWZkxszsWWrgL0YWWYaWeWWWWWaeWmWoWWmWWWWWWWemWaWXWYWWmXWWWaaWeWWWaenW",
  "WmeWXWWeWWWWWWWaWW00XWWXYWbWWWWXWaWfWXWWgWWWWWWbaeWYWWoXaWfWoWXYYeaoWXYaemWeaWWmWbWWWW",
  "WWYoWW00YeWWaWmWWYWmWaWaWYeXYipavaWWWWWaWWWWiWWXXmWWWWWfmXWWXoWWmWXaWncfoioWWWW00Zyd/z",
  "v/m////y/p/b/y//X//////mtd/x/+hyt/b+h/zxvdoh/zvtk//Zt/+l/m//////uh//V0001489AB"]
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints := _decH #[
  "bK381N1H0O1M01023L0L062X2120I2C0C0E2E054F051606062P0P16020G0P01020614050G2604060614051",
  "614060D160B160406061405110B060B260B100T610D0101310B060B060B060B101A01000B0B100D1024040",
  "3010403030B1004341B000B031P00001402141C02041C0B1N0F1E1I1L1C0M441B140B0414012B040421340",
  "414042400200026010601100500360B0606100210140200140B130C1F1E1I140L401B100B0010012B00004",
  "0001000200626061601M0016001016475TBHCO9N780680007789N47EM5TBHCO1F7Y0101A78PX29N47EMHFK",
  "L5TBHCO13Ao2100A789N47EM5TBHCOHFKLQ30Ag00036475TBHCOXOP781G68102747BHCOY0GXOP785T07400",
  "0747BHCOY0GXOP785T074002747BHCOY0GXOP785T074006747Z5TBHCOY0GXOP7826A7A200647XOP78ZA6BH",
  "CO06X0002847Z5TBHCOY0GXOP78ZBA08A001847Z5TBHCOY0GXOP78ZBA168A108547ZA6COXOP78054002447",
  "ZA6COXOP1344115C47ZA6CObKIbMLb10bOCbIEaU3aVPbGFbFN0Cu4002B47ZA6CObKIbMLb10bOCbIEaU3aVP",
  "bGF0Bu4001647ZA6CObKIbMLb10064001347COBH1032103147010003947COe3Ee5IdG6e74e1FdVCdU30920",
  "02847COe3Ee5IdG6e74e1FdVC082001040D20911XU5l///////////VXWmXnnYsXmmYbsbgemqecWeYeWWuue",
  "qnmiaWnjngoabYWbvWWXqaWWmWWWWWWdYWcWWeeYWgaaWmWpYWvmuuZZWaL0XWaaWWWWWWWWWWeaWXXWWXWWWW",
  "WfWWWWWYWWmWWWWWWWWWeWaWXWWWW00YWWWWWWWYWeeWWWYYXWmWYeWWWWWWWaWWmYYWWWWmmeWWWaYWWmqmWm",
  "YfebamWWmonWWeYWmWWYmWWaWYWWmWYm00mWWWWWWWWoWWWWWYWWWWWWWeWWWWWWWWWamWWWWWmWyWWWmWWWWW",
  "WWWWWWWWYWWYWWXWXWWWWXuWemkeXvWW00X/x//////xx/ll///xxz+/yfl///////t++/xx///++/lzl/tx/+",
  "cs/+/xilrs//++uyl/lv+d/uwp//p/x/+//w/V0000889AB3CDE"]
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
