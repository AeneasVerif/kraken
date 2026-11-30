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
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X7))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.slot 1 .w64)]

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
   (("kissat_search_propagate", [i64], [i64]), 880)]

@[expose] def hint_kissat_compact_mark_live : armIsa.Hints := _decH #[
  "cH2708191A1B1C1D16010E014F110F0F0F050F5F112F050F5F112F050F5F112F050F100F0E0G4F110F0F0F",
  "050F100G0110000000003707070H0H1I3G3F11000G0F0F0G000G01000G0J05000G1J05000G0J11000G0F3J",
  "11000G100G0K0G1I011H020F0F0L3D000K07000J022C3000000211001G2J01000G07000000001M150E0D0H",
  "0E0H67070G000G1K0N05000G073715070C0J000G31010F0E0147070G1K05073K111737070G1K05073K1117",
  "37070G1K05073K111737070G1K05073K1110070E0G47070G000G1K05000G073K11000G100G0GR08FC4378D",
  "BBA99HDJ6080000999BA7867DBFC43HDJ61090100999BADB7867FC43HDJ61090103A99BADB7867FC43HDJ6",
  "N01FA0101A99BADB7867FC43HDJ6N01FA0101A99BADB7867FC43HDJ6N01FA0101A99BADB7867FC43HDJ6N0",
  "1FA0103A99BA7867DBFC43HDJ6YF01FA0102643J6BA9978DB0600008FC4378DBBA99HDJ61K801019FC4378",
  "DBBA99HDJ6YVK090000CFC4378YVKZA7DBZEIBA99ZCHHDJ610Cm010H0000000743J6b0IBA9978DB1M70102",
  "B43J6b0Ib7LbBDBA9978b6FDBb3H10BO113DbDKbE7b6Fb0Ib3HbBDb7L43J6BA9978DB10DZ0100D43J6b0Ib",
  "7LbBDBA9978b6FDBb3HbV0bE70DO0028cDM43J6b0IBA9978DB080003BcDM43J6b0IDBBA9978bBDb6Fb7L2C",
  "JBXe0200CcDM43J6b0Ib7LbBDBA9978cKHb6FDB3CJ0CXG306BDBBA9978cDM43J6b0IbBDb6FdJJ0Be0003Ac",
  "DM43J6b0IbBDDBBA9978dNF10AG100ADBBA9978dNFcDM43J6b0IbBD10Am0102BDBBA9978dNFcDM43J6b0Ib",
  "BDdQ00Bm0003BDBBA9978dNFcDM43J6b0IbBDdQ00Bm0003BDBBA9978dNFcDM43J6b0IbBDdQ00Bm0003BDBB",
  "A9978dNFcDM43J6b0IbBDdQ00Bm00002eI51XK51XWbuWeWkWWnkXWyetWmkahmedYbuaZmWWYWXkWWmWyWWeW",
  "WZWYXxWZmWaWXWYyWeWeWWWWWYukmkWWWWYyWWcbyZY+XnlWWtWWgr90emaWWmXWWaWaWeeWYWaaWXWYYWWmXX",
  "WWWmeaWWaWYWWefWWWmeWWWWWWWWmmYWWeWmXWaXWYWWWWWWWmWeWeWWmWWeWWaWWYWWYWW00aeYeWfWoWYmYW",
  "aaWXWYYWWmXXWWeWmmWqeaYWWYgXaWaamWWeaamWeWWmmeeXaWamfWoYeoXaWmWWWaeWaWbWWeWWaWWYWWXWXf",
  "WW00iWWWcWeWZWWkWXmWdWWuWZmWiWXmWWWWWdWWWWiZWWWmXWWavWXoWWWWWWcWWWWWWWWWWeWXcaWWXWWWmY",
  "WWXWWWmWWeWWWWW00dtdvl/b+h/ulx/tt/z/xx/+/zz//l++/+dltvZ/vZyt/ps/+lltsXxd/+k/ddyt/o/b+h",
  "vceyt+////tdlt/m+/l/lt/tx/xz/yb//V000010"]
@[expose] def ext_kissat_compact_mark_live : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_assign_map : armIsa.Hints := _decH #[
  "G2F1A181B01490109090905092903300G40013001004CBA88A6F230402015CBA88A6FF013501006E3CBA88",
  "A6FF00600000icWWiYL0eWWaYWW00aWWYXWe00aYWeaW00Zp//xz/lV00000"]
@[expose] def ext_kissat_compact_assign_map : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_record_extend : armIsa.Hints := _decH #[
  "XD34171H0G1B1K1D2A0A0A010A090F0G19090H0G2F0A0A01090G0F0O0A0F2F07090G300000000120070E6F",
  "00090G60013001028974368IDGK50EBBH1980100897BH6850EB43IDGK29F8020244368IDGK174010064368",
  "IDGK50EB2976020344368IDGK209402001J51XyWiWcWcWWWWWWbeK0YWWWWWWeWWmWWeWWW00XWWaWeWaWWfW",
  "maWWY10qWaWYWYWWWgWnWW00ly//mll/p/Zb+dol/xT00000"]
@[expose] def ext_kissat_compact_record_extend : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_binaries : armIsa.Hints := _decH #[
  "cI3L1P1K1F1D112M0M0M0C0C3B0B0509290119051B0G5A11090G07090G070G090G0Q3Q01090G1705090G0Q",
  "0A0Q2Q0Q0J03090G290A0E190979070E0G390G050909090B090H0G0H0G13110E01191A010A010A0B17170B",
  "0B1707170B0B1707170A0A1909190B091A010A010A0B17170B0B1707170B0B1707170A0A19091903090E0G",
  "1A1901030G0901030G090B17170B0B1707170B0B17071709091A0A1A030G0G030E13091909190913031303",
  "0919091909130313030919091909130313030919091909130318030E1G1309190919091303180GI0000000",
  "05DFBK6R50461350100850467L9PBKDF6RFD23H80202DI3OCFD9PBK7LDFJHMM50466RTB1ID0102CDFJHMMO",
  "CX8BFD50467L9PBK6R23JC0200DX8BFD9PBK7LX7IDFJHMMOC50466R339JD030CEYJ350467L9PBKDF6RFDJH",
  "X8BYKJMMOC0E0000EDFJHMMYKJOCX8BFDYJ350467L9PBK6R19E0100EDFJHMMYKJOCX8BFDYJ350467L9PBK6",
  "R1AE0106CYJ350467L9PBKDF6RFDJHX8BYKJ0C000336R50DF03000046R50DFBK13401004DFBK6R50134010",
  "35DFBK6R50ZR30500025DFBK6R50ZR3050009250DF1820100250DF1820100250DF182010302001A2302g32",
  "2200nYaWWenYYaemnYaaenWWWamoYegWWWaWWfXaamqWYXaamoYmWeWXWWWWWWiWYrgmWWWXmWaWkWWWWbmWei",
  "ZmWrA0eWWWaeWWWWWWWWWWWWWWYaWWWWWWYWeWaWWWWWWWemWWWWWWXYWWeYXWWWaWeWWWWWaeWWeWmWaWmaWW",
  "WYWWWWW00aWWWYaWWWWWWWWWWWWWWnYWWWWWWXaamYmWWWWWWaeWWWWWWWnWbaXWmWXYWbWWWWXWaWWamfWYee",
  "YeXXXWmWXW00ivoWYcivfpcgivopcimeWZijnsbWWWWWecuxZigWWWxZijneWWWWWWXWaWaWmWWYWmWWmWWWdW",
  "WWWWmWWcXnWW00Zp///xp/////////////+jv//////yno/ul//////nl//////+b/mty+l/zv/m////y/p//o",
  "/b/vZbvlzzz+//z/V00013034"]
@[expose] def ext_kissat_compact_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_arena : armIsa.Hints := _decH #[
  "bV3S1T1U0Q1V715B020303073A000F090008022D3000080211001G2001080G00000000001X011020A0B020",
  "30B0B0B59090G080G1F0N05080G0F3F053F090F00080G1505052375030809010X10X20X30P000P0G30390F",
  "0F08080003030E030701120A0B020A0A0B021H0B0K0H0H0A0A3D0D0A0107012F030H0E2H050D0301030507",
  "012D0A2003030E030B01120F0A020F0F0A021K0A0D0K0K0F0F37070F010B01280303030G0K0E2K05070301",
  "03050B01270F03030G23030G7GA9100078000E123802O0013001001465PX1X2X33105006467SEVBU9TCQ50",
  "PX1X2X3605006467SEVBU9TCQ50PX1X2X360502EOPPX1QX2RX3467SEVX07X4ABU9TCQV3SB10Ei0113GX6FX",
  "79OPPX1QX2RX37SV3EVSBX4AX0746BU9TCQ18GZW0100GOPPX1QX2RX3467SEVX07X4ABU9TCQV3SBXO8X790G",
  "i0005COPPX1QX2RX346Y6X07SEVBU9TCQX0710CYW0100FY6X0OPPX1QX2RX3467SEVX07X4AYGBBU9TCQYD32",
  "08Fu020BFOPPX1QX2RX346Y6X07SEVBU9TCQaL8aLX4aH9aHR0F+W00005OPPX1QX2RX346050001HOPPX1QX2",
  "RX346Y6X07SEVBU9TCQaL8aLX4aH9aHRaD0aJF0HZ+W0002KOPPX1QX2RX346Y6X07SEVBU9TCQaL8aLX4aH9a",
  "HRaM0aJFaD0aR7aQ30Kc+W0000KOPPX1QX2RX346Y6X07SEVBU9TCQaL8aLX4aH9aHRaM0aJFaD0aR7aQ30Kc+",
  "W0006OOPPX1QX2RX346Y6X07SEVBU9TCQaL8aLX4aH9aHRbJAb8BaM0bHDaJFb9KaD0aR7aQ30OYu+W0006BY6",
  "X0OPPX1QX2RX3467SEVBU9TCQ0B00005OPPX1QX2RX346050001FY6X0OPPX1QX2RX3467SEVBU9TCQaH9aHRa",
  "L8aLX40F+W0002IY6X0OPPX1QX2RX3467SEVBU9TCQcE0aL8aLX4aH9aHRcJBcI30IXyW0000IY6X0OPPX1QX2",
  "RX3467SEVBU9TCQcE0aL8aLX4aH9aHRcJBcI30IXyW0007MY6X0OPPX1QX2RX3467SEVBU9TCQdBFd0AcE0d97",
  "aL8aLX4d1DaH9aHRcJBcI30MxmW00092eR3f1918201002eR3f1918201002eR3f19182010604035001bF230",
  "632312B4221260H4221260Y342212601Y251uWYrgmgrWWYeWeWWZWWWWiWWWuWkWWWWWWWWmWiWWWXmWcWZmW",
  "WWWWWWWzuWWbxpWWWZnuWYWZmWXWWWiWediWkWX/qL0eXYWWWWWWYWWXWXYWWemeYXXWWYWWWXWWYbWWYWXYXW",
  "eaWWmWWWeWWnWWWWXWWWWWWWmWWWmWeWWWWWWYXWWWWWWWWWW00aWnWWWWWWXWWWmWXWWaeaXWmmWXaWWWaXXW",
  "nWWWWnWmaYWWfWWWXWeeaeWWWmWWWWgmeWaWfeamWagWWXWmoWXWWYYWW00eWmWWYWWWWWWWWWWXYWWWaeWWen",
  "caWWWWWWmWWaeWWWnWYafnWWWWWWaWiuaWWvnWWWXmyWWWXpZWWYWaWWpaWceWWW00Zp+y//////z//+//z//p",
  "ltz+k//yp///tzz+z///+j+/tv//a///z/lltl//++dl//W/d/t/alo//ph/vz++udi//vx//V0002B034789A",
  "BCDE"]
@[expose] def ext_kissat_compact_arena : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_compact_variables : armIsa.Hints := _decH #[
  "XP481F1J1C13101A1B171D1K1H1I1M1L1X300010E011379030E0G290G01594P2P1P1X1210P03010P0Q2P4P",
  "29200G20080EXS8000E0GF80GA3021303900000000I6X256ECCJUHSKQDO7MBKAAFX6X34SIX4GRX4LX2MX0I",
  "0I0000K6X2X708856ECCJUHSKQDO7MBKAAFX6X34SIX4GRX4LX2MX0I19K0100K6X2X708856ECCJUHSKQDO7M",
  "BKAAFX6X34SIX4GRX4LX2MX0I19K0106H6X24SIX4GR56X4LX2MX0IUHQDO7MBKASKECCJAF23QH0200I6X256",
  "ECCJUHSKQDO7MBKAAFX6X34SIX4GRX4LX2MX0I33Q0I030264S6X2Z7QZ63IX4GR060000J4S6X2Z7QZ63IX4G",
  "R56X4LX2MX0IUHQDO7MBKASKECCJAF18J0100J4S6X2Z7QZ63IX4GR56X4LX2MX0IUHQDO7MBKASKECCJAF18J",
  "010506092005081V231512301dR2250022512Z551251YeYrgreWrgrjhWWrgrjhrgrhgzgrgwtgrgsrmWWbcl",
  "cWgqvzmWeWbgrWWXgrgrgL0XWWWWWeWWWWWYWWWWWWWWWWWWWWWWWWWWWWWXYWWWWWWWWWWaWmWWWWWmWWWWW0",
  "0mWWWWaWWWWWXeWWWWWWWWWWWWWWWWWWWWWWeXWWWWWWWWWXYWgWWWWgeWWWWW00aWWaWWWaWWWWXWWWWWeWWW",
  "WYWWaWWWbWoWWWWWWWXWWWWWWWWWWW00/+/////p/////yd//////////////////////dy///+f////zv/X//",
  "//Xl/////V00027034789A"]
@[expose] def ext_kissat_compact_variables : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue_sift : armIsa.Hints := _decH #[
  "J470F045B3D080G273K02080B0D5F3704270F04300000000343507937FA303014435079DA38BD40361020F",
  "20XmzmdiZs00XWW00mYWWWWmW40mimZaXo00+lx/u/+l/J00000"]
@[expose] def ext_kissat_compact_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue : armIsa.Hints := _decH #[
  "ZS251F1A1B180E013707270727072709070E0G37090G0E0C011C0H0J040159370D0G2K3H020D09075K3H04",
  "2H0J0401010901172D020901573D0K0G2H3J020K070D5H3J042J0C04090109010E0137353D2D042D2D0K27",
  "350D2D042D2D0K27350D2D042D2D0K27350D2D042D290D070E0G37353D2D042D290D0G09094808P0000000",
  "1650E8438FAACB060000650E8438FAACB1960100650E8438FAACB19601056E88FCB50AA43060001650E843",
  "8FAACB060000650E8438FAACB1C601017XFC50E8438FAACB3HJI703028XFC50E8438FAACBXMI3D97803656",
  "50E8438FAACB1960101750E8438FAACBYV93JCI70302850E8438FAACBYV9Z9I3K7D8036535043E80300006",
  "E850438FCBAA19601006E850438FCBAA19601028E850438FaK9CBAAaN71D8a01018E850438FaK9CBAAaN71",
  "D8a01018E850438FaK9CBAAbD71D8a01018E850438FaK9CBAAbD71D8a01018E850438FaK9CBAAc071D8a01",
  "018E850438FaK9CBAAc071D8a01018E850438FcJ7aK9CBAA1D8G1018E850AA438FcJ7aK9CB1D8X01038E85",
  "0438FdA7d79CBAA1D8G1018E850AA438FdA7d79CB1D8X01000bgordeWeiekkuWYZYWznXnWkumumdieiekku",
  "WWWWukuZsXxWWiWWWZXxWkudiWWWWZWWiiiiWgK0eWWWWWWmWWWWWWWWWWWWWWWWWWWWWWWeemWWWWWmWaeWWe",
  "oWWWWWYWWoWXYWYWWWWWWW00aWXWWmWgWWeXWWWaWmWWYWeWWXWWmWgaaeXWWWWeWYaWaafWaWWWXWWfWenWXe",
  "WWWWbW10ZWWWaWcYeXWXWWamWmWYeWeWXaWaWcYeWWWWeceXoWvWWaWWWXWvWceZaWWWWXWaaaaaWW00X/////",
  "/m/y/+//X//dz///p+///v/l//y/+//Zppdz/yl/d/vt/tti/t/n/y//i/ky/yd////n/T00000"]
@[expose] def ext_kissat_compact_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap_sift : armIsa.Hints := _decH #[
  "L7C3J0D0A045B3K090G2D3H02090B0K3E570D0A045730368BC501732100668BC50438FFJ3DA7623017L768",
  "BC50438FFJ39BK74321020G60cuWkuWzmkuXR0aWWW00eWYWWYWWm00YeWceWimceWH0X//d/xZ/v/+lV00000"]
@[expose] def ext_kissat_compact_heap_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap : armIsa.Hints := _decH #[
  "XE3H191F010E013A1A2A1A2A1A2A180A0E0G3A180G1E03011C2I3J0703045A3D080G273K02080A0D3E5B07",
  "03045B01805507H99BF4305000055043BF997H185010055043BF997H185010600000014507H99BF1340101",
  "6XJC507H99BFXMI1B6X01007XJC507H99BFXMIXQJ373B7X03018Y0BXJC507H99BFXMIXQJ38AD8Y03200ZiW",
  "diWkudiWzmWeYiWYipavcWWL0XWWWWWWWYWWWWWYXWWeWWWWWWWa00mWaWXWWXWWeWWnWmWbWWWWWWYo00XaWZ",
  "aWceZaWemWWWWWmWWWWWWW00k//p/zn/y//d/+z+l/m//////uhV00000"]
@[expose] def ext_kissat_compact_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact : armIsa.Hints := _decH #[
  "R2301111P050B131F17014A010A0A0A050A2A08090G290G152505184001300103246BP1Q20100646BPDBJ7",
  "HFF3289602018L846BPDBJ7HFF3M908000302001XU2301222100YenWWWWiWiWWubea10aWeaWmWeaWWWW00g",
  "WXYWeWaYWmWn40aWaWmeWWW00l///Z/zv/d/tx+/+zN00013034"]
@[expose] def ext_kissat_compact : List (SigEntry × Nat) :=
  [(("kissat_compact_flush_trail", [i64], [i64]), 896),
   (("kissat_compact_mark_live", [i64], []), 16),
   (("kissat_compact_record_extend", [i64, i64, i64], [.bool]), 0),
   (("kissat_compact_binaries", [i64, i64, i64], []), 48),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_compact_arena", [i64, i64], [i64]), 256),
   (("kissat_compact_variables", [i64, i64, i64], []), 80),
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
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact
