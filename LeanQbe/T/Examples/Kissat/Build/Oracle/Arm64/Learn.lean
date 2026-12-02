module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 4 .w64), (.slot 5 .w64),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.slot 0 .w64)]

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
  "8300100020314050410014001000e1000X4000XyiN00000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : armIsa.Hints := _decH #[
  "dD2617140128080419053A0407070B8C093909010D050C0E0D0F010F0G0H050H050H0541100DA90H3C0I05",
  "6G0G3G0D0C0F0H051B0D3H020D0030030C030D030B030C030D10030C0C020E0J0B1D0C0K0D0C0C0K0D1K0L",
  "0M0K0K0C0C3N0N0C0B0J02500E0D0O020O0O0G013G010N000200010J025N0C0D2D12190109020013050910",
  "0404090219130219230B1E0H1C1G1F130P491B190B0919012B09092139091909290424042A2I0437043602",
  "07060901140D0105080A07140104020910050919090B140A341B000B09170404100210130210230B1C0G1H",
  "1F1P130E401B100B0010012B0000213909190929042404S00140010254QQ7NA66E849RST5K40054QNA66Q7",
  "E854FGPH5I50784QQ7NA66XSRXTSE8XUT08Y400154QE8XUTXSRXTS05200084QQ7NA66XSRXTSE8XUT1P8Y41",
  "00B4QE8Q7Y9PYJINA66XSRXTSXUTYD91FBXXI100B4QQ7Y9PYJINA66XSRXTSYD9E8XUT3CFHBuO356E4QYJIQ",
  "7NA66XSRXTSXUTYD9E8Z6FZCHY9PZJ00EguA001E4QYJIQ7NA66XSRXTSXUTYD9E8Z6FZCHY9PZJ00EguA002D",
  "YJI4QQ7NA66XSRXTSXUTYD9E8Z6FZCHY9P0DYu900014Q010001EYJI4QQ7NA66XSRXTSXUTYD9E8Z6FZCHY9P",
  "ZV00Egu9002HYJI4QQ7NA66XSRXTSXUTYD9E8Z6FZCHY9Pa03ZV0a5Ja4E0Hou9000HYJI4QQ7NA66XSRXTSXU",
  "TYD9E8Z6FZCHY9Pa03ZV0a5Ja4E0Hou9007MYJI4QQ7NA66XSRXTSXUTYD9E8Z6FZCHY9PaTCaLKaILa03aRNa",
  "JMZV0a5Ja4E0MqYu900A44QE8XUTXSR19421020000003B4QXUTd9GdBFcL4dD3d7CE8cJ0d5Hd4E0Bi0002A4",
  "QXUTd9GdBFcL4dD3d7CE8cJ0d5H0Ai000154QXUTd9GdBFcL405000274Qf76f67eQIeNAeV7f4607ZO00244Q",
  "fF8fH7fGA194A10234QfF8fH719321110000003B4QfF8h4Fh6PgF4h83h2HgC9gD7h0GgVC0Bi2002A4QfF8h",
  "4Fh6PgF4h83h2HgC9gD7h0G0Ai200154QfF8h4Fh6PgF405200F02001XK4342353463411413544811034114",
  "1354YHA3253123363073640A252221263270246J832531233630728252221263270E832531233630728252",
  "221263270YS832531233630728252221263270D223562214A22140ccYbaiZXWahigqnqgaWhoWWeXWWaWyyx",
  "WWccYbaiZXWahigqnqgWWaWmmWmWWdiWWWWyWWWWkuWkWWWWWWWWeWWWkWXuWWddWkk/maWWWWWXvuWyeuL0XW",
  "WWWWWWWWWWWWWeXXWWWWWWWWWWWWYWYWWWXYWWWXWmmWWYWWWWeWYXWWWWWWWaWXWmWWWWWWXWaaaWWWWWWWWW",
  "00XWWaWmmWWWaXWmWWWeWXaWmnWWWWWWWWWWXWWaWmmWWWaXWmWWoaXWWYWWWnWmYWmeeWWXaWWWaXXWnWXWae",
  "WYaWqeWWYWWWWnYYYWXeWWmXWY00YWWWWWWWWWXaWWWmWXWXuWWWWWWWWkkWWWYWWWWWWWWWXaWWWmWYWWWWWW",
  "WWWZaeWWWiYaWWcencaWWWWWWmWmWacWWuWWZpWdcWWWWWWWWWyuciWW00//////z/tt++////tz+/w//lyitW",
  "+zZ/////////z/tt++////tz+/+chtz//x//+j+/x+/dl//yp///tzz+z/y/td/xn+ta//x///+zvvvWXl/+/y",
  "lxV0007789AB0CD"]
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : armIsa.Hints := _decH #[
  "ZU3013161P191A1I1G0B020B1C0C0F5F5F5C2H0C02053C2H059M0B0M0F0E0U0N0N0O3C111B0C0D0F0U0L0B",
  "6F2F0B0K050H050E010H05110L0B4F0F0E0E0D0H052V0H050F3E0B0H051F010H050O0H0H0C0H0B0H0H0H1J",
  "0D1B020B1H0H0C5C5C5H240H02053C2405400B040D23040D14000214047400020D340D0D2430230B04L000",
  "00000ALGB644DP7093JIHAF95X00A0000ALG7093B644DPJIHAF95X01HA0100ALG7093B644DPJIHAF95X01H",
  "A01065LG7093DP5X01F50100ALGB644DP7093JIHAF95X02J7A0200BLGB644DPJIHAF970935X0Y2J1FB0106",
  "HY37LGB644DP7093Y2JYNCYDNYEOYICY6MJIHAF95X01EHdW0100IY37LGB644DP7093Y2JYNCYDNYEOYICY6M",
  "JIHAF95X0YRL3EKHIdW0307ELGB644DPJIHAF970935X0Y2JYNCYDNYEO0EeW0000IY37LGB644DPJIHAF9709",
  "35X0Y2JYNCYDNYEOYICY6MZIL1HIZmW0109BLGB644DPJIHAF970935X0Y2J0B00023DP5X0aTF0300006aTFL",
  "G7093DP5X014601006aTFLG7093DP5X014601062DP5X00200012DP5X013201002DP5X0234202032DP5X014",
  "201002DP5X013201072DP5X0142010392305gF2250G22500cuuWiWYrgmWWWiWiWcuWcztjxWWWWWWWWWmXuW",
  "uWZmWWWWWxmWWahmWXtuZiWZkxszmWWrgL0YWWYaWeWWWWWaeWmWoWWmWWWWWWWemWaWXWYWWmXWWWaaWeWWWa",
  "enWWmeWXWWeWWWWWWWaWW00XWWXYWbWWWWXWaWfWXWWgWWWWWWbaeWYWWoXaWfWoWXYYeaoWXYaemWeaWWmWbW",
  "WWWWWYoWW00YeWWaWmWWYWmWaWaWYeXYipavaWWWWWaWWWWiWWXXmWWWWWfmXWWXoWWmWXaWncfoioWWWW00Zy",
  "d/zv/m////y/p/b/y//X//////mtd/x/+hyt/b+h/zxvdoh/zvtk//Zt/+l/m//////uh//V0001489AB"]
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : armIsa.Hints := _decH #[
  "bS371P1T0Q1L01023404032E02032H0H0C2C05520F2H0H0G2G053K05140404200014020800010204100508",
  "2400040410051410040D140B140004041005110B040B240B190I411101310B040B040B040B191A010D1109",
  "0B0B190D19200000010900000B1309391B030B001309091H021H1C020H1C0B1F0P1G1E1K1C0L4H1B1H0B0H",
  "1H012B0H0H21300010002009290924010401190509340B0404190219100209100B130H1C1G1F100P491B19",
  "0B0919012B090949091909290424041401M0014001016465IBTCQ9P7706800079P7746EL5IBTCQ1K7Y0101",
  "99P7746EL5IBTCQHKK4139g0100A9P7746ELHKK4PE5IBTCQ33HCAp03256465IBTCQY6X0771868102746BTC",
  "QYE8Y6X0775I074000746BTCQYE8Y6X0775I074002746BTCQYE8Y6X0775I074006546Y6X077BTCQ145G100",
  "746BTCQZJIYE8Y6X0771A7C101846BTCQZJIYE8Y6X077ZPA08C001846BTCQZJIYE8Y6X077ZPA148C10A546",
  "aD4CQY6X077054002546aD4CQY68Y6X01054115C46aD4CQc3Ec5KbG9c7Cc1GbD0bE3bVPbUF0Cu4002B46aD",
  "4CQc3Ec5KbG9c7Cc1GbD0bE3bVP0Bu4001646aD4CQc3Ec5KbG9064001346CQBT1932103146010003946CQe",
  "IGeKFdV4eM0eGCeEHeD3092002846CQeIGeKFdV4eM0eGCeEH082004040B5091YF230462210a922C01YD5l/",
  "//////////VeaWiiermiaWnjngoabYXmYWoWWccYbaiZXWahigqnXemXkeWWjXWWWYWWWWWWdYWcWWeeYWgaaW",
  "mWpYWuccXmiiZZWaL0eoWWWWWWWWWWWWYWWmWWWWWWWWWeXWWeWWWmWWW00mWWWWWWWmYYWWWWmmeaWWoWWWWW",
  "WWXWWaWmmWWWaaYWWWXWmWabafWYWfbWqeWWmonWWeYWmWWYmWWaWmWaXWWeWYm00aWWWWWWWWamWWWWWmWWWW",
  "WWYWWWWWWWWWXaWWWWWaWdWWWaWWWWWWWWWWWWWWYWWYWWXWXWWWWXuWeZoWmdaXvWW00l+//////++/xx///+",
  "+/lt/Yh///////z/tt++////ttx/h/z+//nrtj/x/jn+tl/++uyl/lv+d/uwp//p+//tz//l/w/V0001789AB0",
  "CD"]
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_reduce_purge", [i64], [i64]), 880),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_reduce_purge", [i64], [i64]), 880)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
