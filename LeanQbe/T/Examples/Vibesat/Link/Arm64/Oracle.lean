/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 6 .w64), (.slot 3 .w64),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 4 .w64), (.slot 7 .w64), (.slot 5 .w64),
  (.slot 8 .w64), (.slot 2 .w64), (.slot 1 .w64), (.flag LeanQbe.T.Arm64.ArmCond.le),
  (.slot 9 .w64), (.slot 15 .w64), (.slot 14 .w64), (.slot 13 .w64), (.slot 10 .w64),
  (.slot 12 .w64), (.slot 11 .w64), (.slot 0 .w64), (.slot 16 .w64), (.slot 19 .w64),
  (.slot 18 .w64), (.slot 17 .w64), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X8)))]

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

@[expose] def hint_vg_rd32 : armIsa.Hints := _decH #["13000010000000700000"]
@[expose] def ext_vg_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr32 : armIsa.Hints := _decH #["000010000000700000"]
@[expose] def ext_vg_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd16 : armIsa.Hints := _decH #["2300000010000000F00000"]
@[expose] def ext_vg_rd16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr16 : armIsa.Hints := _decH #["14100010000000F00000"]
@[expose] def ext_vg_wr16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd8 : armIsa.Hints := _decH #["2300000010000000F00000"]
@[expose] def ext_vg_rd8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr8 : armIsa.Hints := _decH #["14100010000000F00000"]
@[expose] def ext_vg_wr8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_popcnt32 : armIsa.Hints := _decH #[
  "C120200020000000200000000000000000iH0d/V00000"]
@[expose] def ext_vg_popcnt32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_expected_mask : armIsa.Hints := _decH #[
  "D230304020103010300040004001001000110000005000jsaH00000"]
@[expose] def ext_vg_expected_mask : List (SigEntry × Nat) := []

@[expose] def hint_vg_clear_marks : armIsa.Hints := _decH #[
  "G340526050637575757250706183725084000000013614052153010036140521530100361405215301000Z",
  "iWXtjxkxWXG0XWWnWWWWWWWe20mWemWWWWWYa10XaWepavcfXWG0kl/kl/////vtT00000"]
@[expose] def ext_vg_clear_marks : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_export_vin1 : armIsa.Hints := _decH #[
  "bG420306090A0A0B020C0205020202021D070406041E1F0E0E1F0E0E1F0E0E1F050E0608121E0508120E06",
  "1E750E06081205081G123H060I0I013J021K13060L0J0H060A25050C150M030E0645050C150M03050E0708",
  "160L0505050L020B0I21060N1202110H080N263K1G0440030H080000000J0J3B0B0B00080H0851140J080H",
  "080N010L0J080H08080J080H0810030J080H08000L0O0I0J080H082L0L01010I01010O0O000C0101060101",
  "0L000L0201I00302100303AEP4QDAP7ODB95RMS6T8U15A0100ADAB9ODP7EP4Q5RMS6T8U15A0100ADAB9ODP",
  "7EP4Q5RMS6T8U15A01068EPB9OD4Q5RMS6T8U080000AEP4QDAP7ODB95RMS6T8U15A0100AEP4QDAP7ODB95R",
  "MS6T8U15A01069B9OD5RMS6TEP8U404Q2BV90200CB9OD404QYDGYF2YFX05RMS6TEP8U3BNOC0301CB9OD5RM",
  "S6TEP8U4QYUKYDGYFX0YIO2BNC0204EYGBYHNB9OD5RMS6TEP8U4QYUKYDGYFX0YIO0E0000IB94QYUKODYDGY",
  "FX0YIOYHNZ3J5RMS6TEP8UYRJYMIYGBYS21EIamW0100JYGBYHNB9OD5RMS6TEP8U4QYUKYDGYFX0YIOYRJYMI",
  "YS2Z3JZ6A2E7JYmW0209Ha6X1B94QYUKODYDGYFX0YIOYHNZ3J5RaAIa9BMS6TEP8U1HH010366T5RaRX0EPaS",
  "V8U2OI60200BaSVB9aUKOD5RMSb0G6TaRX0EP8U3OIHB0303EaSVB9aUKODb4HbKB5RbLX1MSb0G6TaRX0EP8U",
  "3OIJEa030H86Td0O5RaRX0EPd1IaSV8U08000T02001263513723338236492341YO22332232132385843123",
  "010206312231A2232H221002210X0223412317S238552324U2313XL4303214B22300223002230122589222",
  "512258422461224242227922171bE51YWWWWWWXiWWyWWebWWYWZWWWWWWmuWYZWWWmyWbWWWbgrWWWXWWaaaa",
  "WWeWW10aYWWXWWaWYWWeWWeWWWmWWWYWWWWWfWeWWWWWWaaoWWaWaWmWWWWWnWXWWWWWWaWWW00XaXWWWWoXaX",
  "WoeYfXamaoWamWWfWmYXWWmWeamaYaWaemYYfWWYWYWgWWWWaWmWqWWWWYoWYWK0maqWWWWWWWWWWWWWWWWWaW",
  "YieWWWWWWWXWZWWWmWeWWXXWWWimWWWXWWWWYWWWYWWWWWWZfa00Z/yoy///+xypy+fluayodoh/o///b+/xy/",
  "+//do/oZt/qk/vvj//v/v/X////p+l+Z////uh/v+70mW009B89ABC04D5E6"]
@[expose] def ext_vibesat_export_vin1 : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_wr16", [i64, i64, i32], []), 0)]

@[expose] def hint_vg_check_base_recs : armIsa.Hints := _decH #[
  "X96O1B041R0R1212160303030304030L060R04320202100C04060E0E0E040D08140R100C0009003X21I088",
  "00100010068NCBAO5H6G7K1I6010278NCBAO5H6G7KEI070001A8NCBAO5H6G7KEIJJGRHD0A0002A8NCBAO5H",
  "6G7KEIJJGRHD0A000298NCBAO5H6G7KEIJJGR0900039AO5HVR8NCB6G7KEIJJ29D90202CX70AO5HVR8NCB6G",
  "7KEIJJX3DX800C00040805F0670E20A1A2083120B3120930fuWWaWWWWYWWWWWWWW50YWWWWWYWWeWWWWmaaW",
  "WW00XWYWeeXaXbWWmgeoYrWWG0eaWWWmWZWWWWWWWWe00Xy/x/llytzr/+/Zkxur/+V0000B89ABC04D5E6"]
@[expose] def ext_vg_check_base_recs : List (SigEntry × Nat) :=
  [(("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_rd32", [i64, i64], [i32]), 0)]

@[expose] def hint_vg_check_clause_evs : armIsa.Hints := _decH #[
  "YU421R0212030D0R0R10111G1538030H060309091406020L080I0I0230140L020H0L02191H0C0O0O140212",
  "1006100904022714020I0O022I2B0H0H0C220M030413060B040G1D0202130909080B020204020G1I0I0812",
  "040K021006080210067001000101G5JHRHX3D2DPP5PT4B4V7X4FX59X6NGNX7LUJS3NKOG0302KRKSO5JHRHX",
  "3DPPT4B4V7X4FX59X6NGNX7QNLUJSX39VHX4D0K000CGX4D5JHX3DPPT4B4V7X4FX59X6NX7LUJSQNRKY5X81G",
  "GXWW0100LYKX9Y2R5JYJOLUJSYIQX4XAHX3DPPTQN4VRKY5X8XGX1XQX07X4FX59X6NX72GILXmW1202MYKX9Y",
  "2R5JYJOLUJSYIQX4XAHX3DPPTQN4VRKY5X8XGX1XQX07X4FX59X6NX7YNI1GMXmW1101PYKX9Y2R5JYJOLUJSY",
  "IQX4XAHX3DPPTQN4VRKY5X8XGX1XQX07X4FX59X6NX7YNIYLGYQBYRH19PuXmW110X0083830820B1043023F7",
  "223D32236132390523AE183773523433E8C2083P221722313020A32221D2222E0232342003120930221212",
  "3C3422322227F863B133D308322332221432225G223BH223292231142802483223C842092EA02216142092",
  "EA0ZWuWhWWWWWWYyWWWWWbgW00YWWeWWeWWXWoWWWWWWWWWWWWWWWeYYWWW00XWWWfWmaWmaeWmqfeeWWmaaXX",
  "WeqWbXaXXWWY00eXYaXXWWWWXaeWXWWWaWcWimWWWWWWm00Xz///j+lt+ltl+ktjll/+/ntzz/ct/nztmn//xV",
  "000GB89ABC04D5E6"]
@[expose] def ext_vg_check_clause_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vg_check_bin_evs : armIsa.Hints := _decH #[
  "XC421G021I02120K02020I0I0419091212191H0C0609091402200I040I221402191K020K04000J0004120I",
  "0O0820010001009GX07N4Q5DHKHX19GLILXA1O9010D0605706208102333020E3743213163230D620A3120B",
  "31200312043B20D3D2063I2232242612D00hWWWWWWWW00eYWWWWWWWWWWWW00aWeeWmaXXeWWmW00YWWXWWaW",
  "WeXW00l/p/dd+/nzzl/+//V0004B89ABC04D5E6"]
@[expose] def ext_vg_check_bin_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_vg_check_deriv_steps : armIsa.Hints := _decH #[
  "b842100219021R02100210000D020209020R0902020707070B020E02070B01010I111R1D0E040400320L22",
  "121N0N02121202040306060702020202090L044202021C0406011704082K0K021202121H0K02020K040908",
  "2202021C2106010101210O080908010K02121H0K0409082O02021C2106010101210O0O080908240O0O0422",
  "0202100C0406010101041104090804130203020K08022204063121040708130203020K0824000400D00100",
  "01001NXB22X410210HXIDX9B5JXCIOX6XJX59TX7UXEPN0NXBATX87X8XCJXDXGRXGV3X89KH0307NXIDX9BXE",
  "P5JYJX4NXBATX8XCJXDXPX7XNX8Y5QY70Y7X9X7UY8SXGVOX6XJX59TXCIXQX0YEXE2HGN0200OXIDX9BXVS5J",
  "XQX0Y5QYEXEY7X9Y3NXCIOX6XJX59TX7UXEPYJX4NXBATX8XCJXDXPX7XNX8Y8SXGV4OGK9Oe0402SXIDX9BYN",
  "GYTRXVS5JXQX0Y5QYEXEY7X9Y3NYP9XCIOX6XJX59TX7UXEPYJX4NXBATX8XCJXDXPX7XNX8Y8SXGVYMO0SXW0",
  "004TXIDX9BZHX1YTRXVS5JXQX0Y5QYEXEY7X9Y3NYP9ZEXAXCIZLKOX6XJX59TX7UXEPYJX4NXBATX8XCJXDXP",
  "X7XNX8Y8SXGV2GOTXW4206TXIDX9BaKX1YTRXVS5JXQX0Y5QYEXEY7X9Y3NYP9aHXAXCIaLKOX6XJX59TX7UXE",
  "PYJX4NXBATX8XCJXDXPX7XNX8Y8SXGV2GOTXW4207OXIDX9BbGGYJX4NXBAT5JX8XCJXDXPKXNX8Y52Y5QY70Y",
  "7X9X7UY8SOX6XJX59TXEPXCIXGRXGV0O0000NXIDX9BbGGXEP5JbJOYJX4NXBATX8XCJXDXPKXNX8Y5QY7X9X7",
  "UY8SXGRXGVOX6XJX59TXCI2H9N0202QXIDX9BbGGbQ0XEP5JbJOYJX4NXBATX8XCJXDXPKXNX8Y5QY7X9X7UY8",
  "SXGRXGVOX6XJX59TXCIbM9bR00Q0005MYJX4XIDX9B5JXCIOX6XJX59TX7UXEPNXBATX8XCJXDXGRXGVXPKXNX",
  "8Y5QY70Y7X9Y8S0M0000MXIDX9BbGGYJX4NXBAT5JX8XCJXDXPKXNX8Y5QY7X9X7UY8SOX6XJX59TXEPXCIXGR",
  "XGV17M010XT080870D20B10A332373620C3123I3322177422727IF2380023D86E3EG3623JF3513G31H03CH",
  "523217234312333022140434122702274023B3222139221G043F93HF223A6023A62223214003234B223522",
  "2173222E4239122303020A312239222306231AK2230422A1022A16227D32303020A3122306231AL2230422",
  "A1022A1B225H02212022131426A2080426A20852216K2213C42252741223C022732223I223C1S421522412",
  "23C022232223I223C1A421G22F0aWZiWcWWmWWYWWWWWWWWWcWiWWWWWWWuXmWWWWnmeWWWWWWWWmuWYqWWWWW",
  "W00XWWaWWWWaWWWeWWWmWWWWYWWWWWaWWWaWWWWWmWWWWWXWWWWWWWWWWWWWWWWWW00mWYeWYmYWaWaemYgWae",
  "WXaWXXWYeWWYeWaaWfWWWbWaqWqWreWWYWmWWWWWWW00XaWYWWWWWWYWWcXWWWXYWaaWWXWWWeWmuWeWemWWWu",
  "XyWaWeeWWXmZgamW00Zh/+g/vl/w/vht/pk/xh/tl/yt/zz/vl//vd/tt/b///r/st+p+rd//vw////////V00",
  "0KB89ABC04D5E6"]
@[expose] def ext_vg_check_deriv_steps : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

@[expose] def hint_vibesat_verify_vxg1 : armIsa.Hints := _decH #[
  "YH5L0H090L140215120204021D021J021R021I02140303030314000B05050J050R050L090905020505070E",
  "0E0E0E0L090I05070E0E0E0L0406041E0E7E0A06083E08341J0J13030H08021J3J141H0813140480030210",
  "0305CND4X05O7NODX0X1KQ6XAX1IB9URRJ0CY0007CY2SX0X1KQ4X05O6XA7NODXCBNDY09Y1I0C4000CND4X0",
  "5O7NY09XCBODY1IY2SX0X1KQ6XA1ECXW0100CND4X05O7NY09XCBODY1IY2SX0X1KQ6XA1ACXW010A7Y2SX0X1",
  "KQ4X05O6XA7N074000BY2SX0X1KQ4X05O6XA7NODXCBY1IY091HB4101DY2SX0X1KQ4X05O6XA7NODXCBZ2HY1",
  "IY09Z4J0D400E060AF0570C154302323A233112083220B32200342313B223132213M222092347YB2003120",
  "13H22130mWeiWWWWWWWuWbgrWWWWWWWWWXWWWWWWbW00YWaWWWeWWfaeWmWWWWWWWWWWWWWfamWWWWW00faYYW",
  "WaqXWWaWgWWWWbWeWmWYWWaogWWXWaH0aWWWmWWWeXWWWaWWdWlafnWWWWWWWWW40Z//jtvx//odz//p/X////",
  "mvl+l/v/xsxh//z/sD0005989ABC04D5"]
@[expose] def ext_vibesat_verify_vxg1 : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), 256)]

@[expose] def hint_vibesat_commit_vxg1 : armIsa.Hints := _decH #[
  "ZJ54031D244H0H0H101J0J17071E040O08040O080H00000H030303030O080G0K0002040O082003044E1E0A",
  "0A0E0E3A1A0F0F0A0E3A1A0F0F0A0E3A1A0F0F0A070E06084E1E0A0A0E070802010523090909080O080911",
  "0901040H0H0J0G0G230323030O080O08020207022O0810120L1303200300C00100010214R01000054R7B5I",
  "6NCD1O52107AQJ4R7B5I6NGOCDRJXAHU70Aq5003DQJXKX1XIK4R7B5I6NGOXHGCDXJXARJXAH19DYeL102EQJ",
  "XKX1XIK4R7B5I6NGOXHGCDXJXARJXAHXO90EYeL001EQJXKX1XIK4R7B5I6NGOXHGCDXJXARJXAHXO90EYeL00",
  "0EQJXKX1XIK4R7B5I6NGOXHGXO9CDXJXARJXAH17EaeL100EQJXKX1XIK4R7B5I6NGOXHGXO9CDXJXARJXAH17",
  "EaeL105EQJXKX1XIK4R7B5I6NGOXHGCDXJXARJXAHXO90EYeL00584R7B5I6NCDGOa9JaBG08c200A14R01000",
  "4080470520D1003Y7431130352231Y822300mfWWgWeWWWWWWWWaWWWWWWXkWWYyXkWtWhmWWWWWWWWWWYfeyc",
  "G0YWeaWmaWWWWWWaWWWYeWWaWWWWWWWWWWYWmWYWWWmaWWWWW00YnWaWWeYgWbWWWYeYWWaWWYmWWWWWWWWWnW",
  "fWXbgWfYeWWWe50ZWWWWaYWeeaaYYXXWmWWWWWWWmWWWWYiW00dz/uz/p//dvZ/n+Z/vlx//p//ul////////+",
  "y/blynZ/bvl///lL0002B89ABC04D5E6"]
@[expose] def ext_vibesat_commit_vxg1 : List (SigEntry × Nat) :=
  [(("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 880)]

@[expose] def hint_vibesat_xorgauss_wasm_fuel : armIsa.Hints := _decH #[
  "S33030315041504150415030E1115030L080601010L640L0L023303071001000109020H2X323421830332G",
  "31133H060F20710I31435736F040H20I3322F612275120F30XeenY00mWWWWWW00XYqYYqXYaeL000Z///nut",
  "vWtzxtkL00070"]
@[expose] def ext_vibesat_xorgauss_wasm_fuel : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32]), 384),
   (("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]), 992)]

@[expose] def hint_vibesat_xorgauss_wasm : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_vibesat_xorgauss_wasm : List (SigEntry × Nat) :=
  [(("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), 1056)]

@[expose] def hint_vibesat_preprocess_m6 : armIsa.Hints := _decH #[
  "Y7300410031913031004130004000310041004330300041303030001065004100413040004000410030410",
  "0310031303030004000400030003530004000400032304000400040003700100010824D5XA02000024D5XA",
  "02000224D5XA02000724D5XA02000714D01000E14D0100040208392301X12093XT22100XaWWWWWWmmaWWWe",
  "eoamWWWZWemWYWeH0aaWWWYYWWWWaWWWWWWWWWW00aoXeaoeWWYfarYYYnaYnXWWWYYqomXYaoeqY4000d////",
  "sxylsxl//xjsXxxwztuzz///xwcu/zxsxkdxN0001289"]
@[expose] def ext_vibesat_preprocess_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1344),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_sparse_collect", [i64], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 944),
   (("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1072),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32),
   (("kissat_probe", [i64, .bool], [i64]), 1216),
   (("kissat_compacting", [i64], [.bool]), 0)]

@[expose] def hint_vibesat_simplify_m6 : armIsa.Hints := _decH #[
  "J40041310041003131004000423040004000400500100010034D6X15203000124D6X102000414D01000414",
  "D01000502083223121230102210F22210mWemW10aWWaWWa80ebWoXXYXW4000/xln+xzzxz/N000218"]
@[expose] def ext_vibesat_simplify_m6 : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_probe", [i64, .bool], [i64]), 1216),
   (("kissat_eliminate", [i64, .bool], [i64]), 1216),
   (("kissat_compacting", [i64], [.bool]), 0),
   (("kissat_compact", [i64], [i64]), 944)]

@[expose] def hint_vibesat_search_m6 : armIsa.Hints := _decH #[
  "YF2303I004300313030003000302040O02060013040203020106020201060214140003000C0H0909000010",
  "04000208000000040208000013040004020600020004000013041300030000000013043004900100010214",
  "D39HJ1030314D39HJ103035S9THUJ4DX600500045S9THUJ4DX6012501134S9THUJ4D0400024S9THUJ4D040",
  "0024S9THUJ4D04000444DS9THUJ040001020830d//wb00XWnWWXYWaaWXYWWWWWWmmWWWWWWWW00YXeWWWmgW",
  "memgWnWYYWWnamWaYmefaqmmWWWWA0eWWWWWWWWWWWWWWWWWWWWWWWWWWW00/xyl//k/Z+lY/Z+b/xx/+zsxxt",
  "u/ljss+/////30000589ABC"]
@[expose] def ext_vibesat_search_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1344),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("kissat_restarting", [i64], [i64]), 64),
   (("kissat_reorder", [i64, i64], [i64]), 288),
   (("kissat_rephase", [i64], []), 656),
   (("vibesat_simplify_m6", [i64, .bool, .bool], [i64]), 1248),
   (("kissat_decide", [i64], [i64]), 96),
   (("kissat_restart", [i64], []), 160),
   (("kissat_switch_search_mode", [i64], []), 112),
   (("kissat_analyze", [i64], [i64]), 1184)]

@[expose] def hint_vibesat_solve_bytes_wasm : armIsa.Hints := _decH #[
  "R630303000800080000000A0L0105021314071303043310002513002001000109449OXAPDTX11040105020",
  "93K430132G020835231FG22F10YoWYWWWWWW00aWmWWWWW00YWgnaYXaL0Xeo00Z/+//x/YztvuoL0003289"]
@[expose] def ext_vibesat_solve_bytes_wasm : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 960),
   (("vibesat_preprocess_m6", [i64, i64], [i64]), 1376),
   (("vibesat_search_m6", [i64], [i64]), 1392),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_vibesat_solve_bytes : armIsa.Hints := _decH #[
  "XJ5303030E080E080E0E0E0A0L0105061E0E0E0XF0XF0L0XF060XF0A0F080XG0XG0C0A060A0F0F1A101F0C",
  "0F0A0A061A0A7A0F060L3A0L500100010644052L18725E402079XBX3RE4052L187X1XFX6XGX6XA0900009X",
  "BX3RE4052L187X1XFX6XGX6XA1A901009XBX3RE4052L187X1XFX6XGX6XA1F9010DX8230J8239I0G34G3133",
  "5132236F37K33738H020I30A2732312152222F6022H81222202383040H32792A2732312152222F6122383A",
  "2732312152222F60E2G42312152222F62K72J00XeXmWgrgWWWmWWWWWWWWW00mXWWWWWWmYXYYWWYWWW00eWq",
  "WWWWmeWWnXWWXYXaL0mYWWWeeWWWeembmXeo00Z///d+Z///+ld/+iawlzvuoL000A0"]
@[expose] def ext_vibesat_solve_bytes : List (SigEntry × Nat) :=
  [(("vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64]), 1440),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16,
    hint_vg_wr16, hint_vg_rd8, hint_vg_wr8, hint_vg_popcnt32, hint_vg_expected_mask,
    hint_vg_clear_marks, hint_vibesat_export_vin1, hint_vg_check_base_recs,
    hint_vg_check_clause_evs, hint_vg_check_bin_evs, hint_vg_check_deriv_steps,
    hint_vibesat_verify_vxg1, hint_vibesat_commit_vxg1, hint_vibesat_xorgauss_wasm_fuel,
    hint_vibesat_xorgauss_wasm, hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6,
    hint_vibesat_search_m6, hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("kissat_lucky", [i64], [i64]), 1344),
   (("kissat_sparse_collect", [i64], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 944),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32),
   (("kissat_probe", [i64, .bool], [i64]), 1216),
   (("kissat_compacting", [i64], [.bool]), 0),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_eliminate", [i64, .bool], [i64]), 1216),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1008),
   (("kissat_restarting", [i64], [i64]), 64),
   (("kissat_reorder", [i64, i64], [i64]), 288),
   (("kissat_rephase", [i64], []), 656),
   (("kissat_decide", [i64], [i64]), 96),
   (("kissat_restart", [i64], []), 160),
   (("kissat_switch_search_mode", [i64], []), 112),
   (("kissat_analyze", [i64], [i64]), 1184),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 960),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

/-- Zero-stack helper bounds `f0..f8`. -/
@[expose] def vgHelperExt : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_wr16", [i64, i64, i32], []), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_wr8", [i64, i64, i32], []), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

/-- Stack bounds for `f9..f12` (`vibesat_export_vin1..vg_check_bin_evs`). -/
@[expose] def vgPhase3Ext : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128)]

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
