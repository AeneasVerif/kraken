/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rsi, Reg64.rax, Reg64.rdx, Reg64.rdi, Reg64.rcx, Reg64.r13, Reg64.r9,
  Reg64.r8, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rdx), (.gpr Reg64.rdi), (.gpr Reg64.rcx), (.flag CondCode.z),
  (.flag CondCode.nz), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rsi),
  (.gpr Reg64.r12), (.gpr Reg64.r8), (.gpr Reg64.rbx), (.gpr Reg64.r9), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.gpr Reg64.r15), (.flag CondCode.g), (.slot 12 .w64), (.slot 9 .w64),
  (.gpr Reg64.rbp), (.slot 10 .w64), (.slot 13 .w64), (.slot 11 .w64), (.slot 8 .w64),
  (.slot 3 .w64), (.slot 2 .w64), (.slot 5 .w64), (.slot 4 .w64), (.slot 0 .w64),
  (.slot 1 .w64), (.slot 7 .w64), (.slot 6 .w64), (.flag CondCode.le), (.slot 14 .w64),
  (.slot 20 .w64), (.slot 19 .w64), (.slot 18 .w64), (.slot 15 .w64), (.slot 17 .w64),
  (.slot 16 .w64), (.slot 21 .w64), (.slot 24 .w64), (.slot 23 .w64), (.slot 22 .w64)]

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

@[expose] def _rLoc (cs : List Char) : Option (Loc x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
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

@[expose] def _rEntry (cs : List Char) : Entry x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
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

@[expose] def hint_vg_rd32 : x64Isa.Hints := _decH #["13000010000000700000"]
@[expose] def ext_vg_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr32 : x64Isa.Hints := _decH #["000010000000700000"]
@[expose] def ext_vg_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd16 : x64Isa.Hints := _decH #["2300000010000000F00000"]
@[expose] def ext_vg_rd16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr16 : x64Isa.Hints := _decH #["14100010000000F00000"]
@[expose] def ext_vg_wr16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd8 : x64Isa.Hints := _decH #["2300000010000000F00000"]
@[expose] def ext_vg_rd8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr8 : x64Isa.Hints := _decH #["14100010000000F00000"]
@[expose] def ext_vg_wr8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_popcnt32 : x64Isa.Hints := _decH #[
  "C100002000202000300000000000000000e00d/V00000"]
@[expose] def ext_vg_popcnt32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_expected_mask : x64Isa.Hints := _decH #[
  "D240405000304030400050005001001000100000005000jsaH00000"]
@[expose] def ext_vg_expected_mask : List (SigEntry × Nat) := []

@[expose] def hint_vg_clear_marks : x64Isa.Hints := _decH #[
  "G350026000633535353200306173320074000000013614258103010036142581030100361425810301000Z",
  "iWXtjxkxWXG0XWWnWWWWWWWe20mWemWWWWWYa10XaWepavcfXWG0kl/kl/////vtT00000"]
@[expose] def ext_vg_clear_marks : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_export_vin1 : x64Isa.Hints := _decH #[
  "aU400406090A0A0800060003000000001B0C0506053333333300030607330007130D061370030607200710",
  "1333060E0E013F01101406070F03062000062G040C065303062G04030C0A07160700000007000821060018",
  "08210D0700263C1A05540D073E0E30000001070D0752150E070D070201070E070D07070E070D07240E070D",
  "0701070F030E070D07270701010B01010F0F000603030603030700070F03I00301300303AEH4IDA5JPCOBB",
  "9MK6L8M10A0100ADAB95JOBEH4IPCMK6L8M10A0100ADAB95JOBEH4IPCMK6L8M10A01068EHB9OB4I5JMK6L8",
  "M0800009EH4IDA5JOBB9MK6L8M1090100AEH4IDA5JPCOBB9MK6L8M10A01069B9OB5JMK6LEH8M424I28N902",
  "00DB9OB424IYD0YDOYF3YFN5JMK6LEH8M38PDD0301CB9OB5JMK6LEH8M4IYU0YDOYFNYID28PC0204EYG8YHP",
  "B9OB5JMK6LEH8M4IYUQYDOYFNYID0E0000IB94IYUQOBYDOYFNYIDYHPZ3F5JYMEMK6LEH8MYRFYG8YS11CIXW",
  "W0100IYG8YHPB9OB5JMK6LEH8M4IYUQYDOYFNYIDYRFYS1Z3FYME2CAImW0209Ha6RB94IYUQOBYDOYFNYISYH",
  "PZ3F5JYMEa9TMK6LEH8M1DH010366L5JaRUEHaSN8M2FB60200DaSNB9aUCaUROB5JMKb0Ab0O6LaRUEH8M3F3",
  "DD0303HaSNB9aUCaUROBb4DbK0bKS5JbLVMKb0Ab0O6LaRUEH8M3F3EH030H86Ld0F5JaRUEHd1BaSN8M08000",
  "XF02001263B23D3394823C1923A2YO22492838533213032334222382723730631136334522257023520221",
  "12221122211122542221122253B4211236042112360221102211X143423110221112211222230231132322",
  "02306A426032254222382223471233802371M230272363XL23531431532422251122204223506235274283",
  "06235274283B223B122384221C122176223D1bE51cWWWWWWXiWWyyWubWWZWXmWWWWXmyWZXmWWmyWbWeWbgr",
  "WWWXmWdddcWWeWW10aYWWXWWaWYWWeWWeWWWmWWWYWWWWWfWeWWWWWWaaoWWaWaWmWWWWWnWXWWWWWWaWWW00X",
  "aXWWWWoXaXWoeYfXamaoWamWWfWmYXWWeWeamaYaWYaeYYfWWYWYWgWWWWaWmWqWWWWYoWYWK0maqWWWWWWWWW",
  "WWWWWWWWaWYieWWWWWXWWmZWWWmWiWWWnWWWimWWWXWWWWYWWWYWWWWWWYfa00Z/yoy///+xypy+fluayodoh/",
  "o///b+/xy//l/do/oZt/wdlvvj//v/v/X////p+l+Z////uh/v+7000E690A6BC"]
@[expose] def ext_vibesat_export_vin1 : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_wr16", [i64, i64, i32], []), 0)]

@[expose] def hint_vg_check_base_recs : x64Isa.Hints := _decH #[
  "X66E10051F0F18181604040404050407060F0538080810060506350B07150F1006000J003X010078001000",
  "10078PCSAE59616O7R107010288PCSAE596O7RE0ET080001A8PCSAE596O7RETJDGFHB0A0002A8PCSAE596O",
  "7RETJDGFHB0A000298PCSAE596O7RETJDGF0900039AE59VF8PCS6O7RETJD2JB90202CX70AE59VF8PCS6O7R",
  "ETJDX3BX800C000B020A14830232834533342312020921206212002V4282221J225054282221H225024282",
  "2210fuWWaZmWWYWWWWWWWW50YWWWWWYWWeWWWWmaaWWW00XWYWeeXaXbWWmgeoYrWWG0eaWWWmWZWWWWWWWWe0",
  "0Xy/x/llytzr/+/Zkxur/+V0005690A6BC"]
@[expose] def ext_vg_check_base_recs : List (SigEntry × Nat) :=
  [(("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_rd32", [i64, i64], [i32]), 0)]

@[expose] def hint_vg_check_clause_evs : x64Isa.Hints := _decH #[
  "YR481J0813040B0J0J1011181A37040F06040E0E15060807070808431507080F07081E13060E0E15081813",
  "06180005082A15080E012B330909063G040514060805081B0808140J0J07080A0A0508081B0B0718050J08",
  "1006070810067001000101D5DHX1D3DMPAPH4L7X2FX39X4NX5LQJK3BJSD0302HRJSS5DHX1DMPH4L7X2FX39",
  "X4NX5QBLQJKX3EVFX490H000CFX495DHX1DMPH4L7X2FX39X4NX5LQJKQBRJY5X61OFmW0100LYJX7Y2F5DYIE",
  "LQJKXBUX4VHX1DMPHQP4LRRY5X6XGNXQI7X2FX39X4NX52OBLXmW1202MYJX7Y2F5DYIELQJKXBUX4VHX1DMPH",
  "QP4LRRY5X6XGNXQI7X2FX39X4NX5YMB1OMXmW1101PYJX7Y2F5DYIELQJKXBUX4VHX1DMPHQP4LRRY5X6XGNXQ",
  "I7X2FX39X4NX5YMTYKOYQSYR91JPuXmW110U04093061043K53D4223I2223B54224D6G3C83F13533A23E03J",
  "9170307C20A2C222FA237142385020C264305392420C2443H53120201202221222292425K2307C3G336A32",
  "93401103314222772235723055231942331E222954291331562A62922043222H8230A2230A0dWyWhWWWWWW",
  "Y+WWWWWbgW00YWWeWWeWWXWoWWWWWWWWWWWWWWWeYYWWW00XWWWfWmaWmaeWmqfeeWWmaaXXWeqWbXaXXWWY00",
  "eXYWXXWWWWXaiWXWWWaWcWimWWWWWWm00Xz///j+lt+ltl+ktjll/+/ntzz/ct/nztmn//xV000L690A6BC"]
@[expose] def ext_vg_check_clause_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vg_check_bin_evs : x64Isa.Hints := _decH #[
  "X94819081D08130J09090D09051J0J18181J1D06060J0J15082008050045081J180A0805000900053E0720",
  "010001008GU7R4N5BHV9PL9LQ1E8010E040030910434538422322A635A36037552062120A2120C28230242",
  "31292254223121233202253E42542210uWWWlWWWWWWWW00eYWWWWWWWWWWWW00aWeeWmaXXeWWmW00XWWaWWe",
  "XW00l/p/dd+/nzzl/+//V0009690A6BC"]
@[expose] def ext_vg_check_bin_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_vg_check_deriv_steps : x64Isa.Hints := _decH #[
  "b34810081J081F08100810000B08080J080F0802020A0A0A0C0B020B0A0C0101011J1F1B02050500330721",
  "111903081813010504060601010101010J07054808081605060225072A020A11081819020A0A02050J0728",
  "080816001106010101210E070J07020208181902050J072E080816001106010101210E0E070J07250F0F05",
  "2808081006050635250J07051402040201070135063135020714020402010725000500D0010001001NX822",
  "X210200GXIBX9S5DXCTOX4XJX39HX7KXEMN0NX8AHX8AX8X9JXAXGL3X6J1G0307NXIBX9SXEM5DYJX2NX8AHX",
  "8X9JXAXPX5XNX6Y5NY70Y7X7X7KY8IXGLOX4XJX39HXCTXQUYEXB29EN0200OXIBX9SXVI5DXQUY5NYEXBY7X7",
  "Y3PXCTOX4XJX39HX7KXEMYJX2NX8AHX8X9JXAXPX5XNX6Y8IXGL4E19JO0402SXIBX9SYNOYTFXVI5DXQUY5NY",
  "EXBY7X7Y3PYPJXCTOX4XJX39HX7KXEMYJX2NX8AHX8X9JXAXPX5XNX6Y8IXGLYME0S0004UXIBX9SZHVYTFXVI",
  "5DXQUY5NYEXBY7X7Y3PYPJZEQXCTZL2ZLROX4XJX39HX7KXEMYJX2NX8AHX8X9JXAXPX5XNX6Y8IXGL29EU420",
  "6UXIBX9SaKVYTFXVI5DXQUY5NYEXBY7X7Y3PYPJaHQXCTaL2aLROX4XJX39HX7KXEMYJX2NX8AHX8X9JXAXPX5",
  "XNX6Y8IXGL29EU4207MXIBX9SbGEYJX2NX8AH5DX8X9JXAXPX5XNX6Y5NY70Y7X7X7KY8IOX4XJX39HXEMXCTX",
  "GL0M0000MXIBX9SbGEXEM5DbJFYJX2NX8AHX8X9JXAXPX5XNX6Y5NY7X7X7KY8IXGLOX4XJX39HXCT29JM0202",
  "PXIBX9SbGEbQ0XEM5DbJFYJX2NX8AHX8X9JXAXPX5XNX6Y5NY7X7X7KY8IXGLOX4XJX39HXCTbMJbR00P0005K",
  "YJX2XIBX9S5DXCTOX4XJX39HX7KXEMNX8AHX8X9JXAXGLXPX5XNX6Y5NY7X7Y8I0K0000MXIBX98X9SbGEYJX2",
  "NX8AH5DX8X9JXAXPX5XNX6Y5NY7X7X7KY8IOX4XJX39HXEMXCTXGL12M010XR060950610A402313223C2620B",
  "2123N23225C7223N323I942201723A96I3J43DC3B03133073O83L21A03HA523F30221F0237554325392123",
  "82022590423C21F143953G2743M3248523K072333020C2C222A5225J12344323E30224402352020A202244",
  "0222E72233022330634436A233H2210722A6022A6723441224402352020A20224452233022330634436A23",
  "3H2210822A6022A6B22AMN225DK425A2391222H623H402210R422A2591225H623H4A225K0aWdiWkWWmWWck",
  "WWWWWWWWcWeWWWWWWWuXWWWWWnmuWWWWWWWWmuWYqWWWWWW00XWWaWWWWaWWWeWWWmWWWWYWWWWWaWWWaWWWWW",
  "mWWWWWXWWWWWWWWWWWWWWWWWW00mWYeWYmYWaWaemYgWaeWXaWXXWYeWWYeWaaWfWWWbWaqWqWreWWYWmWWWWW",
  "WW00XaWYWWWWWWYWWcXWWWXYWaaWWXWWWeWmuWeWemWWWuXyWaWeeWWXmZgamW00Zh/+g/vl/w/vht/pk/xh/t",
  "l/yt/zz/vl//vd/tt/b///r/st+p+rd//vw////////V000P690A6BC"]
@[expose] def ext_vg_check_deriv_steps : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

@[expose] def hint_vibesat_verify_vxg1 : x64Isa.Hints := _decH #[
  "YE570D0B071500330305081J081F0813081308150404040415000108080F080A08070B0B01080101030A0A",
  "0A0A070B08010308080807050605AC0A06073C07351D0D14040907081D3D151907141505800301300305CN",
  "J4Q5E79OJX0RKV6OX13BBUURF0C0007CY2UX0RKV4Q5E6O79OJXCSNJY0BY1T0C0000CNJ4Q5E79Y0BXCSOJY1",
  "TY2UX0RKV6O1CC0100CNJ4Q5E79Y0BXCSOJY1TY2UX0RKV6O1CC010A7Y2UX0RKV4Q5E6O79070000BY2UX0RK",
  "V4Q5E6O7POJXCSY1TY0B19B0101DY2UX0RKV4Q5E6O7POJXCSZ29Y1TY0BZ4D0D000M060680A50B154333354",
  "B236502002220C2443753022434231542251222512225122251122567222722303H431122332373XQ232AA",
  "22A2520C282281322A2622560mWeiWWWWWWWuWbgriWWWWWWWWXWWWWWWdW00YWaWWWeWWfaeWmWWWWWWWWWWW",
  "WWfamWWWWW00faYYWWaqXWWaWgWWWWbWeWmWYWWaogWWXWaH0aWWWmWWWeXWWWaWWZWlafnWWWWWWWWW40Z//j",
  "tvx//odz//p/X////mvl+l/v/xsxh//z/sD0008690A6BC"]
@[expose] def ext_vibesat_verify_vxg1 : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), 256)]

@[expose] def hint_vibesat_commit_vxg1 : x64Isa.Hints := _decH #[
  "ZJ55041B2510200000121D0D1A0A250E07050E0709020C09040404040E07000A0301050E072004051A2C1C",
  "03030C0A3C1C03030C0A3C1C03030C0A3C1C03030C000A06071A2C1C03030C0007080103240J0J0J070E07",
  "0J110J010009090D0001240424040E070E0708080A082E07300714043400C00100010214F01000074F7S58",
  "5T616PCB1E72107AQD4F7S5T6PGECBRDXA9UA0A5003DQDXKVXIR4F7S5T6PGEXHOCBXJQRDXA91JDeL102EQD",
  "XKVXIR4F7S5T6PGEXHOCBXJQRDXA9XOJ0EeL001EQDXKVXIR4F7S5T6PGEXHOCBXJQRDXA9XOJ0EeL000EQDXK",
  "VXIR4F7S5T6PGEXHOXOJCBXJQRDXA910EeL100EQDXKVXIR4F7S5T6PGEXHOXOJCBXJQRDXA910EeL105EQDXK",
  "VXIR4F7S5T6PGEXHOCBXJQRDXA9XOJ0EeL00584F7S5T6PCBGEa9DaBO08c200A14F010004020C4A63053233",
  "11XS8363355348332ZI23330mvWWkWeWWWWWWWWaWWWWWWXiWWYyXkWtWhWWWWWWWWWWWcfeucG0YWeaWmaWWW",
  "WWWaWWWYeWWaWWWWWWWWWWYWmWYWWWmaWWWWW00YnWaWWeYgWbWWWYeYWWaWWYmWWWWWWWWWnWfWXbgWfYeWWW",
  "e50ZWWWWWYWeWaWYWXWWmWWWWWWWmWWWWYiW00dz/uz/p//dvZ/n///vlx//p//ul////////+y/blynZ/bvl/",
  "//lL0007690A6BC"]
@[expose] def ext_vibesat_commit_vxg1 : List (SigEntry × Nat) :=
  [(("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 88),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 328),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_search_propagate", [i64], [i64]), 1048)]

@[expose] def hint_vibesat_xorgauss_wasm_fuel : x64Isa.Hints := _decH #[
  "N340404252525240C11240707060101076507070034040A100100010702083X32343183043273113380436",
  "50531235502085522550Zevpc00mWWWWWW00XYqYYqXYaeL000Z///nutvWtzxtkL00070"]
@[expose] def ext_vibesat_xorgauss_wasm_fuel : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 1048),
   (("vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32]), 384),
   (("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]), 1160)]

@[expose] def hint_vibesat_xorgauss_wasm : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_vibesat_xorgauss_wasm : List (SigEntry × Nat) :=
  [(("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), 1224)]

@[expose] def hint_vibesat_preprocess_m6 : x64Isa.Hints := _decH #[
  "XD45241J140425141514252534041514040410066525140515152405242414040415151414541515142405",
  "151514700100010824B5S02000024B5S02000224B5S02000724B5S02000714B01000E14B01000302094923",
  "01X120020YfWWYfXaWXaoWXnmioWWuuoammWeZWvoecWfJ0aaWWWYYWWWWaWWWWWWWWWW00aoXeaoeWWYfarYY",
  "YnaYnXWWWYYqomXYaoeqY4000d////sxylsxl//xjsXxxwztuzz///xwcu/zxsxkdxN0001290"]
@[expose] def ext_vibesat_preprocess_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1576),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_sparse_collect", [i64], [i64]), 552),
   (("kissat_compact", [i64], [i64]), 1112),
   (("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1240),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1320),
   (("kissat_compacting", [i64], [.bool]), 0)]

@[expose] def hint_vibesat_simplify_m6 : x64Isa.Hints := _decH #[
  "C551425241425152405151500500100010034B6T5803000124B6T02000414B01000414B010004020942231",
  "312301022100XaWWfmWvmW30aWWaWWa80ebWoXXYXW4000/xln+xzzxz/N000219"]
@[expose] def ext_vibesat_simplify_m6 : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_probe", [i64, .bool], [i64]), 1320),
   (("kissat_eliminate", [i64, .bool], [i64]), 1416),
   (("kissat_compacting", [i64], [.bool]), 0),
   (("kissat_compact", [i64], [i64]), 1112)]

@[expose] def hint_vibesat_search_m6 : x64Isa.Hints := _decH #[
  "XL2404J5441404140004150E16001405141306031306031515140006090J0J451007200517340500051610",
  "0005340514140020140545900100010214B3J9D1030314B3J9D103035SJT9UD4BX600500045SJT9UD4BX60",
  "13501034SJT9UD4B0400024SJT9UD4B0400024SJT9UD4B04000444BSJT9UD040001020940XWWWcaWWiYaWW",
  "ieXmnZWWmWmoWWaaYWel//wb00XWnWWXYWaaWXYWWWWWWmmWWWWWWWW00YXeWWWmgWmemgWnWYYWWnamWaYmef",
  "aqmmWWWWA0eWWWWWWWWWWWWWWWWWWWWWWWWWWW00/xyl//k/Z+lc/Z+j/xx/+zsxxtu/ljss+/////30000590",
  "A6B"]
@[expose] def ext_vibesat_search_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1576),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("kissat_restarting", [i64], [i64]), 80),
   (("kissat_reorder", [i64, i64], [i64]), 336),
   (("kissat_rephase", [i64], []), 856),
   (("vibesat_simplify_m6", [i64, .bool, .bool], [i64]), 1448),
   (("kissat_decide", [i64], [i64]), 152),
   (("kissat_restart", [i64], []), 248),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze", [i64], [i64]), 1368)]

@[expose] def hint_vibesat_solve_bytes_wasm : x64Isa.Hints := _decH #[
  "R64040400070007000000020701030814150A140405341000231400200100010944JOSPBTT104010502004",
  "K43013270209252318G22810YoWYWWWWWW00aWmWWWWW00YWgnaYXaL0Xeo00Z/+//x/YztvuoL0003290"]
@[expose] def ext_vibesat_solve_bytes_wasm : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1128),
   (("vibesat_preprocess_m6", [i64, i64], [i64]), 1608),
   (("vibesat_search_m6", [i64], [i64]), 1624),
   (("kissat_extend", [i64], []), 56),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_vibesat_solve_bytes : x64Isa.Hints := _decH #[
  "XH540404000700070000000C070103061A0A0A000007000600000C070C0C06000600080810131806080000",
  "06A00306073007500100010644258L18V23C402079XBIRA425QL18VX1UX6CX6S0900009XBIRA425QL18VX1",
  "UX6CX6S10901009XBIRA425QL18VX1UX6CX6S109010JH2368F237202277322771230722227423510439121",
  "50A34831432333538202012062532412320222812232023850225926253241232562532412320828424123",
  "2270X422270XeXmWgrguWWmWWWWWWWWW00mXWWWWWWmYXYYWWYWWW00eWqWWWWmeWWnXWWXYXaL0mYWWWeeWWW",
  "eemXmXeo00Z///d+Z///+ld/+iawlzvuoL000A0"]
@[expose] def ext_vibesat_solve_bytes : List (SigEntry × Nat) :=
  [(("vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64]), 1672),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16,
    hint_vg_wr16, hint_vg_rd8, hint_vg_wr8, hint_vg_popcnt32, hint_vg_expected_mask,
    hint_vg_clear_marks, hint_vibesat_export_vin1, hint_vg_check_base_recs,
    hint_vg_check_clause_evs, hint_vg_check_bin_evs, hint_vg_check_deriv_steps,
    hint_vibesat_verify_vxg1, hint_vibesat_commit_vxg1, hint_vibesat_xorgauss_wasm_fuel,
    hint_vibesat_xorgauss_wasm, hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6,
    hint_vibesat_search_m6, hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 88),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 328),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 1048),
   (("kissat_lucky", [i64], [i64]), 1576),
   (("kissat_sparse_collect", [i64], [i64]), 552),
   (("kissat_compact", [i64], [i64]), 1112),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48),
   (("kissat_probe", [i64, .bool], [i64]), 1320),
   (("kissat_compacting", [i64], [.bool]), 0),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_eliminate", [i64, .bool], [i64]), 1416),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("kissat_restarting", [i64], [i64]), 80),
   (("kissat_reorder", [i64, i64], [i64]), 336),
   (("kissat_rephase", [i64], []), 856),
   (("kissat_decide", [i64], [i64]), 152),
   (("kissat_restart", [i64], []), 248),
   (("kissat_switch_search_mode", [i64], []), 208),
   (("kissat_analyze", [i64], [i64]), 1368),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 1128),
   (("kissat_extend", [i64], []), 56),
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

end LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
