module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X5))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 1 .w64), (.slot 3 .w64), (.slot 2 .w64)]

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

@[expose] def hint_kissat_compacting : armIsa.Hints := _decH #[
  "B200110011002130403030210013001000aeH000nY40YWW00/kbxN00000"]
@[expose] def ext_kissat_compacting : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_flush_trail : armIsa.Hints := _decH #[
  "D230113011301131002150103013001300101146010002146010001020010rWWWbYWH0XWWa00femeY4000/",
  "//ik/lxN000010"]
@[expose] def ext_kissat_compact_flush_trail : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864)]

@[expose] def hint_kissat_compact_mark_live : armIsa.Hints := _decH #[
  "cK2708191A1B1C1D16010E1F0F1G110G0G0G050G5G112G050G5G112G050G5G112G050G100F0E0H4F110F0F",
  "0F050F100H0110000000003G0G0G0I0I1J3H3F11000H0F0F0H000H01000H0K05000H1K05000H0K11000H0F",
  "3K11000H100H070H1J011K020F0F0L37000I0M000D022C30000D02110M0H20011D0H20011H0M0M0M0M0M1M",
  "150E070K0E0I6G0G0H000H1D0N05000H0G3G150G0C0K000H31010F0E4G0G0H1D050G3D111G3G0G0H1D050G",
  "3D111G3G0G0H1D050G3D111G3G0G0H1D050G3D11100G0E0H4G0G0H000H1D05000H0G3D11000H100H0HR08F",
  "C4378DBBA99HDJ6080000999BA7867DBFC43HDJ61090100999BADB7867FC43HDJ61090102B99BADB7867FC",
  "43HDJ6M0OF1GB0111B99BADB7867FC43HDJ6M0OF1GB0111B99BADB7867FC43HDJ6M0OF1GB0111B99BADB78",
  "67FC43HDJ6M0OF1GB0113A99BA7867DBFC43HDJ6YE01FA0112643J6BA9978DB0600008FC4378DBBA99HDJ6",
  "17801019FC4378DBBA99HDJ6YU7090000CFC4378YU7Z9GDBZDJBA99ZBIHDJ610Cm010H0000000743J6aVJB",
  "A9978DB1M70102B43J6aVJb6LbA7BA9978b5FDBb2K1MBO113C43J6aVJb6LbA7BA9978b5FDBb2KbDM1DCO10",
  "0Db5FaVJb2KbA7b6LbDMbCI43J6BA9978DB10DO1048cIM43J6aVJBA9978DB080003BcIM43J6aVJDBBA9978",
  "bA7b5Fb6L2CKBXe0220CcIM43J6aVJb6LbA7BA9978cPIb5FDB3CK0CXG366BDBBA9978cIM43J6aVJbA7b5Fd",
  "OK0BXe0003AcIM43J6aVJbA7DBBA9978dSF10AG110ADBBA9978dSFcIM43J6aVJbA710Am0111BDBBA9978dS",
  "FcIM43J6aVJbA7dU00BXm0003BDBBA9978dSFcIM43J6aVJbA7dU00BXm0003BDBBA9978dSFcIM43J6aVJbA7",
  "dU00BXm0003BDBBA9978dSFcIM43J6aVJbA7dU00BXm00002eO51XK51eXkWYWZmWahmedYbuaZnYyYXunkXWy",
  "WWaWYyWXWXuWWmWWiWcWediWkWWmWaWhmXWXWWWWWWhXwXuWWWWhmWWutmihucbyWYmWgr90YaXWWaWeWXWXWY",
  "YWWmXXWWeWmmWaWeeWXWmeWWeWaWWmoWWYXWWmWWWWWWWYYWeWXWYWaWmaWeWWWWWWYWXWXWWYWWXWWWmWWeWY",
  "WW00XYWoWYeamWqWmXXWWeWmmWaWeeWYWaaWemeaWWaqYeWefWWXWmmeoWXWWYYXXWamWoXaYefYeamYWWWWnW",
  "WmWqWXWWWmWWeWWaWfWW00ZWWWXmYWWuWZmWiWXuWcWWyWZWWiWWWWWkWWWWucWWXWaWYWWpaWceWWWWWWuWWW",
  "WWWWWWXWWaumWWaWWYWeWWaWWYWWXWWWWW00Xzv+h/vlo/+Z+/zz//l++//t/ll/x/tt/k/lod/odvl/dj/yz+",
  "k/kudi//vxyy/o/+hytvlavZo/x///+yz+/+Zxz/z+/+/l/lt/b//V000010"]
@[expose] def ext_kissat_compact_mark_live : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_assign_map : armIsa.Hints := _decH #[
  "G2F1A181B01490109090905032003300H40013001004CBA88A6F230402015CBA88A6FF013501006E3CBA88",
  "A6FF00600002O636icWWiYL0eWWaYWW00aWWYXWe00aYWeaW00Zp//xz/lV00000"]
@[expose] def ext_kissat_compact_assign_map : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_record_extend : armIsa.Hints := _decH #[
  "XD341G1I0H1B1D172A0A0A010A0F090H1F0F0I0H2F0A0A01090H0F0O0A0F2F0G090H3000000001200G0E6F",
  "00090H600130010289G4368I7GD50EBBI1F8010089GBI6850EB43I7GD2F98020244368I7GD1G4010064368",
  "I7GD50EB29G6020344368I7GD209402001J51XyWiWcWcWWWWWWbeK0YWWWWWWeWWmWWeWWW00XWWaWeWaWWfW",
  "maWWY10qWaWYWYWWWgWnWW00ly//mll/p/Zb+dol/xT00000"]
@[expose] def ext_kissat_compact_record_extend : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_binaries : armIsa.Hints := _decH #[
  "cH3L1P1D1F17112K0K0K0J0J3B0B0509290119051B0H5A11090H0G090H0G0H090H0Q3Q01090H1G05090H0Q",
  "0A0Q2Q0Q0C03090H2H090E1909790G0E0H390H050909090B090I0H0I0H13110E191A010A010A0B1G1G0B0B",
  "1G0G1G0B0B1G0G1G0A0A1909190B091A010A010A0B1G1G0B0B1G0G1G0B0B1G0G1G0A0A19091903090E0H1A",
  "1901030H0901030H090B1G1G0B0B1G0G1G0B0B1G0G1G09091A0A1A030H0H030E1309190919091303130309",
  "19091909130313030919091909130313030919091909130318030E1H1309190919091303180HI000000005",
  "DFBD6R50461350100850467L9PBDDF6RF723I80202DI3OJF79PBD7LMKDFJI50466RTB1MD0102CMKDFJIOJX",
  "8BF750467L9PBD6R23CC0200DX8BF79PBD7LX7MMKDFJIOJ50466R339CD030CEYJ350467L9PBDDF6RF7JIX8",
  "BYKCMKOJ0E0000EMKDFJIYKCOJX8BF7YJ350467L9PBD6R19E0100EMKDFJIYKCOJX8BF7YJ350467L9PBD6R1",
  "AE0105CYJ350467L9PBDDF6RF7JIX8BYKC0C000336R50DF03000046R50DFBD13401004DFBD6R5013401025",
  "DFBD6R50ZQ30500025DFBD6R50ZQ3050009250DF1820100250DF1820100250DF182010302001A2302fU222",
  "01aN6nYaWWenYYaemnYaaenWWWamoYegWWWaWWfXaamqWYXaamoYmWeWeWWWWWZWWrgqWWWXmWaWkWWWWbmWei",
  "ZmWrA0eWWWaeWWWWWWWWWWWWWWYaWWWWWWYWeWaWWWWWWWemWWWWWWXYWYWmeWWXWYWWWWWaeWWeWmWaWmaWWW",
  "YWWWWW00aWWWYaWWWWWWWWWWWWWWnYWWWWWWXaamYmWWWWWWaeWWWWWWWnWfWeaWWemXeWWWXYaWWamfWYeeYe",
  "XXXWmWXW00ivoWYcivfpcgivopcimeWZijnsbWWWWWecuxZigWWWxZijneWWWWWWeXWXWaWWWmmWWmWWWdWWWW",
  "WmWWcXnWW00Zp///xp/////////////+jv//////yno/ul//////nl//////+b/b/dp//klyd///yxp//o/b/v",
  "Zbvlzzz+//z/V00013034"]
@[expose] def ext_kissat_compact_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_arena : armIsa.Hints := _decH #[
  "c03S1P1T061U715G020B0B073A000F080009022D33030902110V0H2301190H23011H03030V0V0V1V11020A",
  "0G020B03030359090H080H1F0N05080H0F3F053F090F00080H15050503030875030809010X00X10X20Q000",
  "Q0H30390F0F08080003030E030B01120A0G020A0A0G022G0I1A07073D0D07010B0123030K0E2K050D03010",
  "3050B012D072003030E030G01120F0A020F0F0A022B0D1F0A0A37070A010G01230303030H0I0E2I0507030",
  "103050G01270A03030H23030H7HA9100078000E123802O00130010014X35QX0X1X231050064X37SEUBT9PC",
  "650QX0X1X26050064X37SEUBT9PC650QX0X1X260502EOQPX0QX1RX24X37SEUX07X4ABT9PC6VBSG1VEi0113",
  "FOQPX0QX1RX24X37SEUX07X4ABT9PC6VBSGX7819Fi0100GOQPX0QX1RX27SVBEUSGX4AX07X78X6F4X3BT9PC",
  "610Gu0107COQPX0QX1RX24X3YCV7SEUBT9PC6X0710CYW0110FYCVOQPX0QX1RX24X37SEUX07X4AYM3BT9PC6",
  "YJB208Fu023BFOQPX0QX1RX24X3YCV7SEUBT9PC6aR8aRX4aN9aNR0F+W00005OQPX0QX1RX24X3050001HOQP",
  "X0QX1RX24X3YCV7SEUBT9PC6aR8aRX4aN9aNRaJ0aPF0HZ+W0002KOQPX0QX1RX24X3YCV7SEUBT9PC6aR8aRX",
  "4aN9aNRaS0aPFaJ0b1Bb030Kc+W0000KOQPX0QX1RX24X3YCV7SEUBT9PC6aR8aRX4aN9aNRaS0aPFaJ0b1Bb0",
  "30Kc+W0006POQPX0QX1RX24X3YCV7SEUBT9PC6aR8aRX4aN9aNRbP7bHAbEGaS0bNDaPFbFIaJ0b1Bb030Pbm+",
  "W0006BYCVOQPX0QX1RX24X37SEUBT9PC60B00005OQPX0QX1RX24X3050001FYCVOQPX0QX1RX24X37SEUBT9P",
  "C6aN9aNRaR8aRX40F+W0002IYCVOQPX0QX1RX24X37SEUBT9PC6cK0aR8aRX4aN9aNRcPGcO30IXyW0000IYCV",
  "OQPX0QX1RX24X37SEUBT9PC6cK0aR8aRX4aN9aNRcPGcO30IXyW0007NYCVOQPX0QX1RX24X37SEUBT9PC6dHA",
  "d9Fd6BcK0dF7aR8aRX4d7DaN9aNRcPGcO30NXtWW00092f13f7918201002f13f7918201002f13f791820106",
  "04005061bO230732312B4221270H4221270Y342212703YB51b76Z56iWXgrebgmWXaWaWWXmWWWcWWWiWdYeW",
  "WWWWWeWcWWWWuWZWXuoWWWWWWWkyWWYzuWWWXuyWXWXuWWmWWiWcWediWkWX/qL0aWnWWWWWWXWWWmWnWWaeaX",
  "WmmWXWWWWaWXWmWXWWnWWaYWWeWWWXWWemWWWWmWWWWYWeWWWeWaWWWWWWYXWWmWWWWWWWWW00YWemWWWWWWmW",
  "WeWWmWYaYWmeeWWoWWWYWmmemWWWemeYXWWamWWWmaaYaWWWeWWWWbeaWYWaqYeWYbWWXWmmeoWXWWYYWW00aW",
  "eWWXWWWWWWWWWWWnWWWYaWWaepYWWWWWWeWWYaWWWemXYaumWWWWWYWciYWWiumWWWukWWWWvnmWXWaWYWWpaW",
  "ceWWW00Xv/kl/////+///l/+//vtx+/dl/+f///x++/k////c/lxy//ol//+/ttxt///lZt//mlp/x/odvl/vr",
  "/yz+k/kudi//vx//V0002B03489ABCD6E"]
@[expose] def ext_kissat_compact_arena : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_compact_variables : armIsa.Hints := _decH #[
  "Y34B1K1Q1P13101C1J1M1L13161U1X010180A010E011F790F0E0H290H015F4A2A1A1B210A0G010A072A4A2",
  "F290H2H080E190F0A0B0G0G470D0I09XD8090E0HF80HA3021303900000000I6S5X1EPCQU6S3QLOMMJKCAKX",
  "684X2IX5GX6X40X2X0X0U0I0000K6SX7A8B5X1EPCQU6S3QLOMMJKCAKX684X2IX5GX6X40X2X0X0U19K0100K",
  "6SX7A8B5X1EPCQU6S3QLOMMJKCAKX684X2IX5GX6X40X2X0X0U19K0106H6S4X2IX5GX65X1X40X2X0X0UU6QL",
  "OMMJKCS3EPCQAK2RX4H0200I6S5X1EPCQU6S3QLOMMJKCAKX684X2IX5GX6X40X2X0X0U3G79I030264X26SZ7",
  "X4Z6RIX5GX6060000J4X26SZ7X4Z6RIX5GX65X1X40X2X0X0UU6QLOMMJKCS3EPCQAK18J0100J4X26SZ7X4Z6",
  "RIX5GX65X1X40X2X0X0UU6QLOMMJKCS3EPCQAK18J0109060C20A50B1K232172335XF6120302312XH430F31",
  "GaS221202213D22F0122G12Z551251oWrgrgWbgrhguWbgrhgzgrgwtgrgsruWgqWWWWbclcWgqvzmWeWbgrWW",
  "XgrgrgL0eWWWWYWWWWWWmWWWWWWWWWWWWWWWWWWWWWWXYWWWWWWWWWWaWmWWWWWmWWWWW00aWWWWXWWWWWWgWW",
  "WWWWWWWWWWWWWWWWWWWWenWWWWWWWWWXYWgWWWWgeWWWWW00XWWXWWWXWWWWWeWWWWYWWWWWmWaWWWbWoWWWWW",
  "WWXWWWWWWWWWWW00d/t////y//////X//////////////////////cy///+f////zv/X////Xl/////V000480",
  "3489ABC"]
@[expose] def ext_kissat_compact_variables : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue_sift : armIsa.Hints := _decH #[
  "J4G0F045B37080H2D3G02080B0G5F37042G0F0430000000034350793GFA303014435079DA38BG40361020H",
  "20XmzmdiZs00XWW00mYWWWWmW40mimZaXo00+lx/u/+l/J00000"]
@[expose] def ext_kissat_compact_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue : armIsa.Hints := _decH #[
  "a0251A1B1G180E011F0F09072707270727090F0E0H39090H0E0C011C0K070401593I0D0H2K3J020D090I5F",
  "37042K0704010109011F270209015F3K0I0H2C3J020I0F0K573D042C0D04090109010E011F0F07353D2D04",
  "2D2D0D27350D2D042D2D0D27350D2D042D2D0D27350D2D042F29090F0E0H3F353727042729090H09094808",
  "P00000001650E8438AABCG060000650E8438AABCG1960100650E8438AABCG19601056E88ACG50AB4306000",
  "1650E8438AABCG060000650E8438AABCG1C601017XFC50E8438AABCG3K7M703028XFC50E8438AABCGXMM3D",
  "9I80365650E8438AABCG1960101750E8438AABCGYV93CDM70302850E8438AABCGYV9Z9M3IFK8036535043E",
  "80300006E850438ACGAB19601006E850438ACGAB19601029E850438AaK9CGaMFABaN71D9e01119E850438A",
  "aK9CGaMFABaN71D9e01119E850438AaK9CGaMFABbD71D9e01119E850438AaK9CGaMFABbD71D9e01119E850",
  "438AaK9CGaMFABc071D9e01119E850438AaK9CGaMFABc071D9e01119E850438AcJ7aK9CGaMFAB1D9G1118E",
  "850AB438AcJ7aK9CG1F8X01138E850438AdAFd79CGAB178G1118E850AB438AdAFd79CG178X0110AJ646464",
  "6C6bH6P6P6P6X46bgordeWeiekkuWYZYWznXnWkumumdieiekkWWWWWukuZsXxWWiWWWZXxWkudiWWWWZWWiii",
  "WWgK0eWWWWWWmWWWWWWWWWWWWWWWWWWWWWWWeemWWWWWmWaeWWeoWWWWWYWWoWXYWYWWWWWWW00aWXWWmWgWWe",
  "XWWWaWmWWYWeWWXWWmWgaaeXWWWWeWYaWaafWaWWWXWWfWenWXeWWWWbW10ZWWWaWcYeXWXWWamWmWYeWeWXaW",
  "aWcYeWWWWeceXoWvWWaWWWXWvWceZaWWWWXWaaaaaWW00X//////m/y/+//X//dz///p+///v/l//y/+//Zppd",
  "z/yl/d/vt/tti/t/n/y//i/ky/yd////n/T00000"]
@[expose] def ext_kissat_compact_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap_sift : armIsa.Hints := _decH #[
  "L7C3K070A045B3D090H2I3702090B073E5G070A045G30368BC501G32100668BC50438FFK37AG623017LG68",
  "BC50438FFK39B774321020F72XC6D6cuWkuWzmkuXR0aWWW00eWYWWYWWm00YeWceWimceWH0X//d/xZ/v/+lV",
  "00000"]
@[expose] def ext_kissat_compact_heap_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap : armIsa.Hints := _decH #[
  "XH3D191F010E011B0A080B0G2G1G2G1G2G180A0E0H38180H1E03011C2J3K0G03045A37080H2I3G02080A0G",
  "3E5B0G03045B01805507D99BF4305000055043BF997D185010055043BF997D185010600000014507D99BF1",
  "3401016XJC507D99BFXMJ1B6X01007XJC507D99BFXMJXQK3G3B7X03018Y0BXJC507D99BFXMJXQK38AG8Y03",
  "207I6666666E6XV6D6ZiWdiWkudiWzmWeYiWYipauWWWL0XWWWWWWWYWWWWWYXWWeWWWWWWWa00mWaWXWWXWWe",
  "WWnWmWbWWWWWWYo00XaWZaWceZaWemWWWWWmWWWWWWW00k//p/zn/y//d/+z+l/m//////uhV00000"]
@[expose] def ext_kissat_compact_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact : armIsa.Hints := _decH #[
  "R2301111P050B131F1G014A010A0A0A05082908090H290H152505184001300103246BP1Q20100646BPDBJG",
  "HFF3289602018L846BPDBJGHFF3M908000302001XU2301222102X3636YenWWWWiWiWWubea10aWeaWmWeaWW",
  "WW00gWXYWeWaYWmWn40aWaWmeWWW00l///Z/zv/d/tx+/+zN00013034"]
@[expose] def ext_kissat_compact : List (SigEntry × Nat) :=
  [(("kissat_compact_flush_trail", [i64], [i64]), 880),
   (("kissat_compact_mark_live", [i64], []), 16),
   (("kissat_compact_record_extend", [i64, i64, i64], [.bool]), 0),
   (("kissat_compact_binaries", [i64, i64, i64], []), 48),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_compact_arena", [i64, i64], [i64]), 256),
   (("kissat_compact_variables", [i64, i64, i64], []), 112),
   (("kissat_compact_queue", [i64, i64], []), 0),
   (("kissat_compact_heap", [i64, i64], []), 0),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_compacting,
    hint_kissat_compact_flush_trail, hint_kissat_compact_mark_live,
    hint_kissat_compact_assign_map, hint_kissat_compact_record_extend,
    hint_kissat_compact_binaries, hint_kissat_compact_arena, hint_kissat_compact_variables,
    hint_kissat_compact_queue_sift, hint_kissat_compact_queue, hint_kissat_compact_heap_sift,
    hint_kissat_compact_heap, hint_kissat_compact]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact
