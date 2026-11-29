module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rax, Reg64.r9, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14,
  Reg64.r15, Reg64.rdx, Reg64.rcx, Reg64.rsi, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rcx),
  (.flag CondCode.nc), (.flag CondCode.z), (.gpr Reg64.rbx), (.gpr Reg64.r9), (.gpr Reg64.rdx),
  (.gpr Reg64.r8), (.gpr Reg64.r15), (.gpr Reg64.r12), (.gpr Reg64.rsi), (.gpr Reg64.r14),
  (.gpr Reg64.rdi), (.gpr Reg64.rbp), (.gpr Reg64.r13), (.flag CondCode.g), (.slot 1 .w64),
  (.slot 3 .w64), (.slot 2 .w64), (.slot 0 .w64), (.flag CondCode.l), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 6 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 9 .w64),
  (.slot 10 .w64), (.slot 12 .w64), (.slot 11 .w64)]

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

@[expose] def hint_kissat_compacting : x64Isa.Hints := _decH #[
  "93020110213040303021001200104K10101010afJ000nY40YWW00lkbxN00000"]
@[expose] def ext_kissat_compacting : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_flush_trail : x64Isa.Hints := _decH #[
  "830202031021500103001100101146010002146010001020010rWaWdcXJ0XWWa00femeY4000///ik/lxN00",
  "0010"]
@[expose] def ext_kissat_compact_flush_trail : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712)]

@[expose] def hint_kissat_compact_mark_live : x64Isa.Hints := _decH #[
  "b527081319161A1B1100040060350C70350C70350C70350C110C040260350C11020041013707070D0D1E32",
  "3C1001020C0F0201020001021501022501022001020C50010211020G021A001B020C0C0F3F010G070D0102",
  "6E0E010210011230010207010107071115040F0B04313101022H0501510D0G072B02300004001737070225",
  "07501747070225075017470702250750174707022507501107040217370702250750110202T08FA4I78D6B",
  "993HBJJ080000993B97867D6FA4IHBJJ1190100993B9D67867FA4IHBJJ1190103A93B9D67867FA4IHBJJN1",
  "1CA0101A93B9D67867FA4IHBJJN11CA0101A93B9D67867FA4IHBJJN11CA0101A93B9D67867FA4IHBJJN11C",
  "A0103A93B97867D6FA4IHBJJYF11CA010264IJJB99378D60600008FA4I78D6B993HBJJ1G801019FA4I78D6",
  "B993HBJJYVG090000CFA4I78YVGZA7D6ZEEB993ZCDHBJJ11Cm010H000000084E4IJJb0AB99378D61180102",
  "C4E4IJJb0AB99378b6Cb7KbBFD6b3B11Cu0103EbDGbE7b0Ab3BbBFb7K4E4IJJB99378b6CD611EXG100E4E4",
  "IJJb0AB99378b6Cb7KbBFD6b3BbV1bE70Eu00029cD14E4IJJb0AB99378D6090003CcDL4E4IJJb0AD6B9937",
  "8b6CbBFb7K2G7CZW0200CcDL4E4IJJb0AB99378b6Cb7KbBFD63G7BCXm0300DcDL4E4IJJb0AB99378b6Cb7K",
  "bBFD6cMB2G7DXm0204CD6B99378b6CcDL4E4IJJb0AbBFdH70CXW0003BD6B99378b6CcDL4E4IJJb0AbBF11B",
  "XW0100BD6B99378b6CcDL4E4IJJb0AbBF11BXW0102CD6B99378b6CcDL4E4IJJb0AbBFdN10CXW0003CD6B99",
  "378b6CcDL4E4IJJb0AbBFdN10CXW0003CD6B99378b6CcDL4E4IJJb0AbBFdN10CXW0003CD6B99378b6CcDL4",
  "E4IJJb0AbBFdN10CXW0005CD6B99378b6CcDL4E4IJJb0AbBFg710CXW0007G4332311cE22118223342324XE",
  "223202302XC22221eI51XZycXuWXZycXye/XmlYduiZun+ZWyWWWmWduZWyWWeWWdWYX/WZmWaWXWZyWiWuXWW",
  "WWYukmkkWWdZyWWkdydZ+Zn/Xu/WWgr90nWeWmmWeWeWmmWYWaaWWmXXWWaWeeWWaYYWWXWeWefWWWmeWWWWWW",
  "WWmmYWWeWmXWaXWYWWWWWWWmWeWeWWmWWeWWaWWYWWYWW00emaWeeWbWaWeeWXWYYWWeWmmWYWaaWYoXXWWWqa",
  "WaamWWeaamWeWWmmeeXaWamfWoYeoXaWmWWWaeWaWbWWeWWaWWYWWXWXfWW00aWWyWmWaWW+WXWWdmWeWXyWYW",
  "WkWWWWWWuWWkZWWWmXWWavWXoWWWWWWaWWWWWWWWWWeWXcaWWXWWWmYWWXWWWmWWeWWWWW00lklt/ll/m/t/ll",
  "/z/xx//l++//x/tt/uxzy//+dt/ps/+lltsX/d/+k/ddyt/o/b+hvceyt+////tdlt/m+/l/lt/tx/xz/yb//V",
  "00046045678"]
@[expose] def ext_kissat_compact_mark_live : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_assign_map : x64Isa.Hints := _decH #[
  "C2917181E0050350C2C01330240011001004CEA88769213402015CEA88769F311501006E1CEA88769F3060",
  "0000icXuyYL0eWWaYWW00aWWYXWe00aYWeaW00Zp//xz/lV00000"]
@[expose] def ext_kissat_compact_assign_map : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_record_extend : x64Isa.Hints := _decH #[
  "X7343102191F1750080103021101080308022820080M0E082803110231010101002103046C010302700110",
  "01026I7E94B66GF5C116010064B665CE9I7GF2136020244B66I7GF13401006I7E94B66GF5C213602007I7E",
  "94B66GF5CX41137010244B66I7GF21340201040090511J51+WcWZWXmZWWWdbeS0XWWWWWWaWWeWWeWWW00mW",
  "YWaWYWWaYWaWWY10gWYWXWWmWXYWnWW00d+l/udt/v/utudol/xT00003045"]
@[expose] def ext_kissat_compact_record_extend : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_binaries : x64Isa.Hints := _decH #[
  "c53113161913105D0D37070501302517025F1001020G01020G0201020E3E0001022501020E0F0E2E0E0F0G",
  "010222010402A10804023102050101171B020B021G100400131E000E000E07181807071808180707180818",
  "0E0E13031307031E000E000E071818070718081807071808180E0E13031301030402131E000E000E071F1F",
  "07071F0F1F07071F0F1F0E0E13031301020201041103130313031101110103130313031101110103130313",
  "0311011101031303130311011801041211031303130311011802J000000005D9B66N5C4E1G5010085C4J7L",
  "D99OB66NF32GB80202CIGODF39OB67LD9JB5C4J6NT71AC0102BD9JBODX87F35C4J7L9OB66N2GFB0200CX87",
  "F39OB67LX7AD9JBOD5C4J6N3K1IC030CDYJG5C4J7LD99OB66NF3JBX87YKFOD0D0000DD9JBYKFODX87F3YJG",
  "5C4J7L9OB66N11D0100DD9JBYKFODX87F3YJG5C4J7L9OB66N11D0106CYJG5C4J7LD99OB66NF3JBX87YKF0C",
  "000336N5CD90300004D9B66N5C11401004D9B66N5C11401035D9B66N5CZS10500025D9B66N5CZS10500045",
  "D9B66N5Cc4105000325CD9182010025CD9182010025CD918201098234A26302359331N222474326317X822",
  "94D224164326314XP2213b822950enYWWaenXYaeenYYaemWWXaamoYmWeWWoYefXeWaYefXabWWmWYWWbWWWu",
  "WbgriWWWXmWiWkWWWWbmWuyZpmrA0aWWWYaWWWWWWWWWWWWWWXYWWWWWWXYWeWWWWWWWnWWWWWWWYaWWmaYWWW",
  "eWmWWWWWaeWWeWmWaWmaWWWYWWWWW00YWWWXYWWWWWWWWWWWWWWenWWWWWWWnWbWWWWWWWemWWWWWWXYWgeYXW",
  "WYaWgWWWWbYaWWamfWYeeYeXXXWmWXW00civWXZciqvpbcivfpceaWWxZijneWWWmjnscuqWWXscuxYmWWWWWW",
  "YWeWeXWWWaWmWWmWWWcWWWWWmWWaXnWW00Xv///zv//////////////cy//////+b/m///////Y///////yh/X",
  "lvy//xp/X////mxp//o/b/vZbvlzzz+//z/V00066045678"]
@[expose] def ext_kissat_compact_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_arena : x64Isa.Hints := _decH #[
  "b83116180C1E705E020C0C0937010A080101026909010210011230010208010108081A1002070E02010121",
  "3101022H050939050E3901090813021505052175010E09000B0G0D0F080F023C3E080801010C0101040109",
  "0012090702090907022907290939090900090029010704350101000105010021092C010104010800120907",
  "020909070229072707380807000700280122080435010100010501002107224272A8A30C04123302P00110",
  "01002434L5FBGD1205008434L7JEEEOBK96CI51FBGD8050064L7JEOBK96CI51FBGD60502GOFPBQGRD434L7",
  "JEOBK96CIVCSEX47X09X0P1AGXuW0103HX6AX78OFPBQGRD7JEOSEX47X0P434LBK96CIVC11HXm0100HOFPBQ",
  "GRD434L7JEOBK96CIVCSEX47X0PXO1X780HuW0005DOFPBQGRD434LY6A7JEOBK96CIX0P18DaW0100FY6AOFP",
  "BQGRD4L7JEOYENBK96CIVCX0PX47283FuW0200GY6AOFPBQGRDYENBK96CIVC4L7JEOX0PX47YG318GuW0109F",
  "OFPBQGRD434LY6A7JEOBK96CIaIPaEEaEN0FyW00005OFPBQGRD4L050001HOFPBQGRD434LY6A7JEOBK96CIa",
  "IPaEEaENaACaG80HZyW0002KOFPBQGRD434LY6A7JEOBK96CIaIPaEEaENaJCaG8aACaOQaN10KcyW0000KOFP",
  "BQGRD434LY6A7JEOBK96CIaIPaEEaENaJCaG8aACaOQaN10KcyW0006POFPBQGRD434LY6A7JEOBK96CIaIPaE",
  "EaENbG9b5RaJCbESaG8b67b6TaACaOQaN10PauyW0006CY6AOFPBQGRD434L7JEOBK96CI0C00005OFPBQGRD4",
  "L050001FY6AOFPBQGRD434L7JEOBK96CIaEEaENaIP0FyW0002IY6AOFPBQGRD434L7JEOBK96CIcBCaIPaEEa",
  "ENcG8cF10IXuW0000IY6AOFPBQGRD434L7JEOBK96CIcBCaIPaEEaENcG8cF10IXuW0007NY6AOFPBQGRD434L",
  "7JEOBK96CId87cT9cBCd6QaIPcU8cUSaEEaENcGRcF10NXpWW00092eO1eU813201002eO1eU813201002eO1e",
  "U8132010XF043010A1G834131B32933262293923521236C622C5522C5X42352K221292225722A0A22B3D22",
  "36D22234235142362A42A02151238CF42A02156237C443BC2C70239C322C872297423A36223A42297A2238",
  "5222A12297642A0215F22A0H22A06239342379023893229754296219J229922226C229754296229E22A0B2",
  "2A0222A0922A0022A01Y251cWWrgroreWWoXoWZWuWWWdWXmcWZpaWWWWWWaWZWWWWyWXmWyvWWWWWWWdkWWXk",
  "yuWWWkZmcXuWXWWWyWedyWkWX/qL0YWemWWWWWWmWWeWemWYaYWmeeWWmWWWeWWneWWmWemeYXWWaWWWYWWaeW",
  "WWWeWWWWWWmWWmYWmWWWWWYXWWWWWWWWWW00XWaeWWWWWWeWWaWWeWXYXWeaaWWfWWWXWeeaeWWWaeaXWmWYeW",
  "WWeYYXYWWWaWWWWYqeWWeXeeWagWWXWmoWXWWYYWW00YWaWWWmWWWWWWWWWWemWWXYWWYafnWWWWWWaWWXYWWW",
  "aeWnYieWWWWWXWZcXWWcieWWWdXmWWypWWYWaWWpaWceWWW00y/td//////l//t//l/yxz/lpt//a///z/lltl",
  "///pltz+l/vd///lxxzx///tnx//udd//lyll/ph/vz++udy//vx//V000D6045678"]
@[expose] def ext_kissat_compact_arena : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_compact_variables : x64Isa.Hints := _decH #[
  "XP41131B1G191719171C161F1E1D1A11110100040018710804022102005141211111200101000808214121",
  "210222010402XS8010402F802B21101900000000J686S5IEGCBUESFQ6OCM7K9A3X6T4QIUGVX4LX2AX0D0J0",
  "000L6SX7K888J5IEGCBUESFQ6OCM7K9A3X6T4QIUGVX4LX2AX0D11L0100L6SX7K888J5IEGCBUESFQ6OCM7K9",
  "A3X6T4QIUGVX4LX2AX0D11L0106I686S4QIUGV5IX4LX2AX0DUEQ6OCM7K9SFEGCBA32ONI0200J686S5IEGCB",
  "UESFQ6OCM7K9A3X6T4QIUGVX4LX2AX0D3ON1J030274Q686SZ7NZ6OIUGV070000K4Q6SZ7NZ6OIUGV5IX41X4",
  "LX2AX0DUEQ6OCM7K9SFEGCBA318K0100K4Q6SZ7NZ6OIUGV5IX41X4LX2AX0DUEQ6OCM7K9SFEGCBA318K010X",
  "5D23BC123C31231B5238112278122881433222814302228043A22211239922322M2292G612034235206120",
  "3423522432229A423320229222223222231436229316372296222122971222402294122950434222522223",
  "043592924222332223D2221ZJ2221X6222B0222C12218B2224122252Z551251amrgrgmXgrgwsWXgrgwtgrg",
  "srwrgrrkrgrjhWWWbclcWgqvzmWeWbgrWWXgrgrgL0YWWWWWmWWWWWaWWWWWWWWWWWWWWWWWWWWWWWXYWWWWWW",
  "WWWWaWmWWWWWmWWWWW00XWWWWWeWWWWWYmWWWWWWWWWWWWWWWWWWWWWXenWWWWWWWWWXYWgWWWWgeWWWWW00eW",
  "WeWWWeWWWWYWWWWWmWWWWaWWaWWWbWoWWWWWWWXWWWWWWWWWWW00X/z/////d/////ul//////////////////",
  "///ycy///+f////zv/X////Xl/////V000E6045678"]
@[expose] def ext_kissat_compact_variables : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue_sift : x64Isa.Hints := _decH #[
  "I430104573F08022E330208070F51442301043000000003465C7B3319303014465C7BD9387F403010405A0",
  "010XnzmdiZs00XWW00mYWWWWmW40mimZaXo00+lx/u/+l/J00003045"]
@[expose] def ext_kissat_compact_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue : x64Isa.Hints := _decH #[
  "ZM251816191104003707270727072703070402370302040A001A0G0D0400533F07022B3G02070B0F57442G",
  "0D0400000A001327025B3D03022G3E02030B0D57442G07040A00040037353F2F042F2F0B27350F2F042F2F",
  "0B27350F2F042F2F0B27350F2F042F230F07040237353F2F042F230F0203034101Q0000000165CE14E88A6",
  "C906000065CE14E88A6C9136010065CE14E88A6C913601056E188C95CA64E0600016E15C884LC9A6060000",
  "65CE14L88A6C91A601017XFA5CE14L88A6C93GDE703028XFA5CE14L88A6C9XME3B3F803056E15C884LA6C9",
  "1A601017E15C884LA6C9YVA0700007E15C884LA6C9YVA3G7F703018E15C884LA6C9YVAZ7F33BD8030435C4",
  "EE10300006E15C4E88C9A613601006E15C4E88C9A613601028E15C4E88aG3C9A6aJ71F8a01018E15C4E88a",
  "G3C9A6aJ71F8a01018E15C4E88aG3C9A6b971F8a01018E15C4E88aG3C9A6b971F8a01018E15C4E88aG3C9A",
  "6bS71F8a01018E15C4E88aG3C9A6bS71F8a01018E15C4E88cF7aG3C9A61F8G1018E15CA64E88cF7aG3C91F",
  "8X01038E15C4E88d67d33C9A61F8G1018E15CA64E88d67d33C91F8X0103XP2301Y22210XP22100XgqrfwWY",
  "ZYZpsWWmumdieieZsacaXxYZYZpsWWWXnzmdiZsWiWWWZZxWkudiWWWWZWWiiiiWgK0YWWWWWWaWWWWWWWWWWW",
  "WWWWWWWWWWWWYWWWWWWXWWWWWeoWWWWWYWWoWXYWYWWWWWWW00XWWeWaWYmWYWeWWXWaWWWmYWWWeWaWYnWmYW",
  "WWWmWaWaafWaWWWXWWfWenWXeWWWWbW10uWWXWXmoWeWeWXaWaWWoWYWWfWXWXmoWWWWmimZaXoWaWWWXWvWce",
  "ZaWWWWXWaaaaaWW00l/////yd/d/t/ul/v/l//y/t//+lx///d/t/uy+lx/u/+l/t/tti/t/n/y//i/ky/yd//",
  "//n/T00016045678"]
@[expose] def ext_kissat_compact_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap_sift : x64Isa.Hints := _decH #[
  "M7A3G0C0104573603022C39020307063427280C0104533036DBA5E133210066DBA5E4B8FFG3C18623017L8",
  "6DBA5E4B8FFG3376743010804C07905101B0cuWiuWzmkuXR0aWWW00eWYWWYWWm00YeWceWimceWH0X//d/xZ",
  "/v/+lV00006045678"]
@[expose] def ext_kissat_compact_heap_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap : x64Isa.Hints := _decH #[
  "XF3G131800040039192919291929110904023911021401001A293D070104593F0B02273E0201090F342926",
  "07010456008055C7G93B84E05000055C4EB8937G115010055C4EB8937G1150106000000145C7G93B811401",
  "016XJA5C7G93B8XM9166X01007XJA5C7G93B8XMLXQD37167X03018Y06XJA5C7G93B8XMLXQD3E9F8Y0303YL",
  "230CX722C0022C00ZiWciWkudiWzmWeYiWYipavcWWL0XWWWWWWWYWWWWWYXWWeWWWWWWWa00mWaWXWWXWWeWW",
  "nWmWbWWWWWWYo00XaWZaWceZaWemWWWWWmWWWWWWW00k//p/zn/y//d/+z+l/m//////uhV00016045678"]
@[expose] def ext_kissat_compact_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact : x64Isa.Hints := _decH #[
  "K30101B050E17131C0050350929083102152505185001100103246BB1F201006JCH3F746BBDE281602017J",
  "CH3F746BBDEM118701008L8JCH3F746BBDEM108000202001XR23020fYaWWWWuiZnubea30mXWmWWeaWWWW00",
  "XeWaeWWaYWmWn40eaWmeWWW00X///yl/td//tx+/+zN00013045"]
@[expose] def ext_kissat_compact : List (SigEntry × Nat) :=
  [(("kissat_compact_flush_trail", [i64], [i64]), 728),
   (("kissat_compact_mark_live", [i64], []), 88),
   (("kissat_compact_record_extend", [i64, i64, i64], [.bool]), 24),
   (("kissat_compact_binaries", [i64, i64, i64], []), 104),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_compact_arena", [i64, i64], [i64]), 376),
   (("kissat_compact_variables", [i64, i64, i64], []), 168),
   (("kissat_compact_queue", [i64, i64], []), 56),
   (("kissat_compact_heap", [i64, i64], []), 56),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_compacting,
    hint_kissat_compact_flush_trail, hint_kissat_compact_mark_live,
    hint_kissat_compact_assign_map, hint_kissat_compact_record_extend,
    hint_kissat_compact_binaries, hint_kissat_compact_arena, hint_kissat_compact_variables,
    hint_kissat_compact_queue_sift, hint_kissat_compact_queue, hint_kissat_compact_heap_sift,
    hint_kissat_compact_heap, hint_kissat_compact]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact
