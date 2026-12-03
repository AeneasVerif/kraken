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
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000)]

@[expose] def hint_kissat_compact_mark_live : x64Isa.Hints := _decH #[
  "bF27081319161A1B11000460350C70350C70350C70350C110C040260350C11020041013707070D0D1E323C",
  "1001020C0F0201020001021501022501022001020C50010211020G021A001G020C0C0F3F010D070B01026E",
  "0E0102100102301B02301201010107071715040F0G04313101020B022H050B02015D0E0G070B0230000417",
  "37070225075017470702250750174707022507501747070225075011070402173707020102250102075001",
  "02110202R08FA4I78D6B993HBJJ080000993B97867D6FA4IHBJJ1190100993B9D67867FA4IHBJJ1190102A",
  "93B9D67867FA4IHBJJM11CA0111A93B9D67867FA4IHBJJM11CA0111A93B9D67867FA4IHBJJM11CA0111A93",
  "B9D67867FA4IHBJJM11CA0113A93B97867D6FA4IHBJJYE11CA011264IJJB99378D60600008FA4I78D6B993",
  "HBJJ1G801019FA4I78D6B993HBJJYUG090000CFA4I78YUGZ97D6ZDEB993ZBDHBJJ11Cm010H000000084E4I",
  "JJaVAB99378D61180102C4E4IJJaVAb6KbAFB99378b5CD6b2G17CXG103D4E4IJJaVAb6KbAFB99378b5CD6b",
  "2GbD71BDXG100EaVAb2GbAFb6KbD7bCD4E4IJJB99378b5CD611EC1049cI74E4IJJaVAB99378D6090003CcI",
  "L4E4IJJaVAD6B99378b5CbAFb6K2G7CZW0220CcIL4E4IJJaVAb6KbAFB99378b5CD63G7BCZ0366CD6B99378",
  "b5CcIL4E4IJJaVAbAFdO70CZW0003BcIL4E4IJJaVAbAFD6B99378b5C11BX0110BD6B99378b5CcIL4E4IJJa",
  "VAbAF11BXW0111CD6B99378b5CcIL4E4IJJaVAbAFdT10CZW0003CD6B99378b5CcIL4E4IJJaVAbAFdT10CZW",
  "0003CD6B99378b5CcIL4E4IJJaVAbAFdT10CZW0003CD6B99378b5CcIL4E4IJJaVAbAFdT10CZW0007G43323",
  "11cB22118223342324XN222282303XB22221eO51aW/WZWXuWXZycXye/XmlYduiZun+ZWyWWaWZyWZWXuWWmW",
  "WyWkWedyWkWWmWaWlmXmZWaWWWWhXwXvuWWylmWXu/mylukdydZyWgr90XYWmWYWaWWeWeWmmWYWaaWWmXXWWa",
  "WeeWXWmeWWeWaWWmoWWYXWWmWWWWWWWYYWeWXWYWaWmaWeWWWWWWYWXWXWWYWWXWWWmWWeWYWW00nWfWXaYeWb",
  "WaWeeWXWYYWWeWmmWYWaaWameaWWaqYeWefWWXWmmeoWXWWYYXXWamWoXaYefYeamYWWWWnWWmWqWXWWWmWWeW",
  "WaWfWW00XWWWWyWmWaWW+WXWWdmWeWXyWYWWkWWWWWiWWWWycWWXWaWYWWpaWceWWWWWWmWWWWWWWWWXWWaumW",
  "WaWWYWeWWaWWYWWXWWWWW00+y/b/ytvl/m/t/ll/z/xx//l++//x/tt/s/lp//odvl/dj/yz+k/kudy//vxyy/",
  "o/+hytvlavZo/x///+yz+/+Zxz/z+/+/l/lt/b//V00046045678"]
@[expose] def ext_kissat_compact_mark_live : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_assign_map : x64Isa.Hints := _decH #[
  "C2C19181E005035012301330240011001004CEA8896C213402015CEA8896CF311501006E1CEA8896CF3060",
  "0002O636icXuyYL0eWWaYWW00aWWYXWe00aYWeaW00Zp//xz/lV00000"]
@[expose] def ext_kissat_compact_assign_map : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_record_extend : x64Isa.Hints := _decH #[
  "X834181G02131F1E500709010219090G0227200102070M08072709010231010101002109046C0103026001",
  "1001028984B66IEGF5CE3BG1980100898BG665CE34BIEGF2918020244B66IEGF194010064B66IEGF5CE321",
  "96020344B66IEGF21340201040090511J51XyWiWcWcWWuWWdbeK0YWWWWWWeWWmWWeWWW00XWWaWeWaWWfWma",
  "WWY10qWaWYWYWWWgWnWW00ly//mll/p/Zb+dol/xT000040456"]
@[expose] def ext_kissat_compact_record_extend : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_binaries : x64Isa.Hints := _decH #[
  "c73113161913105D0D37070501302517025F1001020G01020G0201020E3E0001022501020E0F0E2E0E0F0G",
  "0102220104A10804023102050101171B020B021G1004131E000E000E071818070718081807071808180E0E",
  "13031307031E000E000E071818070718081807071808180E0E130313010304021E13000102030001020307",
  "1F1F07071F0F1F07071F0F1F03031E0E1E0102020104110313031303110111010313031303110111010313",
  "03130311011101031303130311011801041211031303130311011802I000000005D9B66N5C4E1G5010085C",
  "4J7LD99OB66NF32GB80202CIGODF39OB67LD9JB5C4J6NT71AC0102BD9JBODX87F35C4J7L9OB66N2GFB0200",
  "CX87F39OB67LX7AD9JBOD5C4J6N3K1IC030CDYJG5C4J7LD99OB66NF3JBX87YKFOD0D0000DD9JBYKFODX87F",
  "3YJG5C4J7L9OB66N11D0100DD9JBYKFODX87F3YJG5C4J7L9OB66N11D0105CYJG5C4J7LD99OB66NF3JBX87Y",
  "KF0C000336N5CD903000046N5CD9B611401004D9B66N5C11401025D9B66N5CZQ10500025D9B66N5CZQ1050",
  "00925CD9182010025CD9182010025CD918201098234A26302359331N222474326317X82294D22416432631",
  "4XM2213bC22951aN6nYaWWenYYaemnYaaenWWWamoYegWWWaWWfXaamqWYXaamoYmWeWeWWqWWZWWrgrmWWXmW",
  "iWkWWWWbmWuyZpmrA0eWWWaeWWWWWWWWWWWWWWYaWWWWWWYWeWaWWWWWWWemWWWWWWXYWYWmeWWXWYWWWWWaeW",
  "WeWmWaWmaWWWYWWWWW00aWWWYaWWWWWWWWWWWWWWnYWWWWWWXaamYmWWWWWWaeWWWWWWWnWfWeaWWemXeWWWXY",
  "aWWamfWYeeYeXXXWmWXW00ivoWYcivfpcgivopcimeWZijnsbWWWWWecuxZigWWWxZijneWWWWWWeXWXWaWWWm",
  "mWWmWWWcWWWWWmWWaXnWW00Zp///xp/////////////+jv//////yno/ul//////nl//////+b/b/dp//klyd/",
  "//yxp//o/b/vZbvlzzz+//z/V00066045678"]
@[expose] def ext_kissat_compact_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_arena : x64Isa.Hints := _decH #[
  "bE311F13061G70570209090838010E030101026C0C0102100102301C023012010101030313100208070203",
  "032333030201022H0501020737050E3703070C01021505052375030809000D0A080B0C0B023C3908080E0E",
  "0C03030403010012070102070701022701270731070700070023030104350303000305030023072C030304",
  "030800120807020808070227082808310108000800230322010435030300030503002308224272A8A30C04",
  "123302O00110010014E5BDAL11050064J7IEGBP9FC651BDAL6050064J7IEGBP9FC651BDAL60502EOBPDQAR",
  "L4J7IEGX0OX48BP9FC6V9S713Ei0103FOBPDQARL4J7IEGX0OX48BP9FC6V9S7X731CFi0100GOBPDQARL7IEG",
  "S7X48X0OX73X6E4JBP9FC6V911Gi0107COBPDQARL4JYCK7IEGBP9FC6X0O1CCYW0110FYCKOBPDQARL4J7IEG",
  "X0OX48YKNBP9FC6V92C1Fu023BGOBPDQARL414JYCK7IEGBP9FC6aREaRNaN9aNO0GXyW00005OBPDQARL4J05",
  "0001HOBPDQARL4JYCK7IEGBP9FC6aREaRNaN9aNOaJCaP80HZ+W0002KOBPDQARL4JYCK7IEGBP9FC6aREaRNa",
  "N9aNOaSCaP8aJCb1Qb030Kc+W0000LOBPDQARL474JYCK7IEGBP9FC6aREaRNaN9aNOaSCaP8aJCb1Qb030Ljy",
  "W0006POBPDQARL4JYCK7IEGBP9FC6aREaRNaN9aNObP7bERaSCbNSaP8bF1bFTaJCb1Qb030Pau+W0006CYCKO",
  "BPDQARL4E4J7IEGBP9FC60C00005OBPDQARL4J050001FYCKOBPDQARL4J7IEGBP9FC6aN9aNOaREaRN0F+W00",
  "02JYCKOBPDQARL414J7IEGBP9FC6cKCaREaRNaN9aNOcPRcO30JZuW0000JYCKOBPDQARL414J7IEGBP9FC6cK",
  "CaREaRNaN9aNOcPRcO30JZuW0007NYCKOBPDQARL4J7IEGBP9FC6dH8d67cKCdFQaREaRNd71d7SaN9aNOcPRc",
  "O30NXpmW00092f11f7813201002f11f7813201002f11f78132010XQ0200BG636A312331041203020419030",
  "9422A142349122B322322822B2522B2X322247232A1235AS2216922A5H2221B22101223482309023093222",
  "14234C3235102233A42152C412382F42152C42222332373443A2227023B3322285222A1222722223123926",
  "222A4222702223922285222A1222712223442152C4H2379M239952382322275222942213E2229522139222",
  "75222932213M221322213J22A03YB51b76Z56iWXgrhbgmWXaZaWcXmWWWkWZWiWdceWWWWWWeWcWWWXuWZWXv",
  "oWWWWWWWkyWWYzvmWWXukWXmWyWWmWWyWkWedyWkWX/qL0aWnWWWWWWXWWWmWnWWaeaXWmmWXWWWWaWXWmWXWW",
  "nWWaYWWeWWWXWWemWWWWmWWWWYWeWWWaWYWWWWWWYXWWmWWWWWWWWW00YWemWWWWWWmWWeWWmWYaYWmeeWWoWW",
  "WYWmmemWWWemeYXWWamWWWmaaYaWWWeWWWWbeaWXWYgXaWYbWWXWmmeoWXWWYYWW00aWeWWXWWWWWWWWWWWnWW",
  "WYaWWaepYWWWWWWeWWYaWWWemXYaumWWWWWYWciYWWiumWWWycWWWWkfmWXWaWYWWpaWceWWW00Xv/kl/////+",
  "///l/+//vtx+/dl/+f///x++/k////c/lxy//ol//+/ttxt///lZt//mlp/z/vZyt/vr/yz+k/kudy//vx//V0",
  "00D6045678"]
@[expose] def ext_kissat_compact_arena : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_compact_variables : x64Isa.Hints := _decH #[
  "XO41131B1G191719171C161F1E1D1A11110100040018710804022102005141211111200101000808214121",
  "2102220104XS8010402F802B21101900000000J686S5KEGCBUESFQ6OCM7K9A3X6T4PIUGVX4LX2AX0D0J000",
  "0L6SX7I888J5KEGCBUESFQ6OCM7K9A3X6T4PIUGVX4LX2AX0D11L0100L6SX7I888J5KEGCBUESFQ6OCM7K9A3",
  "X6T4PIUGVX4LX2AX0D11L0106I686S4PIUGV5KX4LX2AX0DUEQ6OCM7K9SFEGCBA32RQI0200J686S5KEGCBUE",
  "SFQ6OCM7K9A3X6T4PIUGVX4LX2AX0D3RQ1J030264P6SZ7QZ6RIUGV060000K4P6SZ7QZ6RIUGV5KX41X4LX2A",
  "X0DUEQ6OCM7K9SFEGCBA318K0100K4P6SZ7QZ6RIUGV5KX41X4LX2AX0DUEQ6OCM7K9SFEGCBA318K010X5D23",
  "BC123C31232B52361122863433222614302226043A22221239922312M2291G612037238206120372382243",
  "1229A423320229122223222231434229316352294221122951222702297122980437222822223043892914",
  "222332223D2222ZG2222X6222B0222C12216B222712228122992Z551251oYrgrgWbgrhguWbgrhgzgrgwtgr",
  "gsrwrgrriWWbclcWgqvzmWeWbgrWWXgrgrgL0eWWWWYWWWWWWmWWWWWWWWWWWWWWWWWWWWWWXYWWWWWWWWWWaW",
  "mWWWWWmWWWWW00aWWWWXWWWWWWgWWWWWWWWWWWWWWWWWWWWWWenWWWWWWWWWXYWgWWWWgeWWWWW00XWWXWWWXW",
  "WWWWeWWWWYWWWWWmWaWWWbWoWWWWWWWXWWWWWWWWWWW00d/t////y//////X//////////////////////cy//",
  "/+f////zv/X////Xl/////V000E6045678"]
@[expose] def ext_kissat_compact_variables : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue_sift : x64Isa.Hints := _decH #[
  "I430104573F0802233E0208070E51442301043000000003465C7B3319303014465C7BD9387E403610405A0",
  "010XnzmdiZs00XWW00mYWWWWmW40mimZaXo00+lx/u/+l/J00003045"]
@[expose] def ext_kissat_compact_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue : x64Isa.Hints := _decH #[
  "ZQ251816191104003307270727072703070402330302040D001D070B0400533G0F02273A020F030G574427",
  "0B0400000300172F0203005D370B022F3A020B0D075A442E0G0403000300040037353F2F042F2F0F27350F",
  "2F042F2F0F27350F2F042F2F0F27350F2F042F230307040237353F2F042F23030203034101P0000000165C",
  "E14B88A6C906000065CE14B88A6C9136010065CE14B88A6C913601056E188C95CA64I06000165CE14I88A6",
  "C906000065CE14I88A6C91D601017XFD5CE14I88A6C937BL703028XFD5CE14I88A6C9XML3F3G8036565CE1",
  "4I88A6C9136010175CE14I88A6C9YV33EGL7030285CE14I88A6C9YV3Z9L3BD78036535C4BE10300006E15C",
  "4B88C9A613601006E15C4B88C9A613601028E15C4B88aK3C9A6aN71F8a01118E15C4B88aK3C9A6aN71F8a0",
  "1118E15C4B88aK3C9A6bD71F8a01118E15C4B88aK3C9A6bD71F8a01118E15C4B88aK3C9A6c071F8a01118E",
  "15C4B88aK3C9A6c071F8a01118E15C4B88cJ7aK3C9A61F8G1118E15CA64B88cJ7aK3C91F8X01138E15C4B8",
  "8dA7d73C9A61F8G1118E15CA64B88dA7d73C91F8X011C02051XN23150231592307T2210E2304L4110301U2",
  "240E2305E22510225102251AJ6464646C6bH6P6P6P6X46bgordeWeiekkuWYZYWznXnWkumumdieiekkuWWWW",
  "u+uZsXxWWiWWWZZxWkudiWWWWZWWiiiiWgK0eWWWWWWmWWWWWWWWWWWWWWWWWWWWWWWeemWWWWWmWaeWWeoWWW",
  "WWYWWoWXYWYWWWWWWW00aWXWWmWgWWeXWWWaWmWWYWeWWXWWmWgaaeXWWWWeWYaWaafWaWWWXWWfWenWXeWWWW",
  "bW10ZWWWaWcYeXWXWWamWmWYeWeWXaWaWcYeWWWWeceXoWvWWaWWWXWvWceZaWWWWXWaaaaaWW00X//////m/y",
  "/+//X//dz///p+///v/l//y/+//Zppdz/yl/d/vt/tti/t/n/y//i/ky/yd////n/T00026045678"]
@[expose] def ext_kissat_compact_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap_sift : x64Isa.Hints := _decH #[
  "M7A3G0C0104573603022B3C0203070C3427280C0104533036DBA59133210066DBA594E8FFG3C18623017L8",
  "6DBA594E8FFG337C743210604C0790CB2XC6D6cuWiuWzmkuXR0aWWW00eWYWWYWWm00YeWceWimceWH0X//d/",
  "xZ/v/+lV00006045678"]
@[expose] def ext_kissat_compact_heap_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap : x64Isa.Hints := _decH #[
  "XF3G131800040031192919291929110904023111021401001A213D070E04593B0F022E3702010907342926",
  "07010456008055C7G93B84E05000055C4EB8937G115010055C4EB8937G1150106000000145C7G93B811401",
  "016XJA5C7G93B8XM1166X01007XJA5C7G93B8XMLXQD37167X03018Y06XJA5C7G93B8XMLXQD3E978Y0323YL",
  "2302X72220022207I6666666E6XV6D6ZiWciWkudiWzmWeYiWYipavcWWL0XWWWWWWWYWWWWWYXWWeWWWWWWWa",
  "00mWaWXWWXWWeWWnWmWbWWWWWWYo00XaWZaWceZaWemWWWWWmWWWWWWW00k//p/zn/y//d/+z+l/m//////uhV",
  "00016045678"]
@[expose] def ext_kissat_compact_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact : x64Isa.Hints := _decH #[
  "M30101B05091E131700503508210801022102152505184001100103246BB1F20100646BBD9J7H3FE281602",
  "018L846BBD9J7H3FEM108000202001XU23022X3636YenWWWWiWiZnubea30aWeaWmWeaWWWW00gWXYWeWaYWm",
  "Wn40aWaWmeWWW00l///Z/zv/d/tx+/+zN00013045"]
@[expose] def ext_kissat_compact : List (SigEntry × Nat) :=
  [(("kissat_compact_flush_trail", [i64], [i64]), 1016),
   (("kissat_compact_mark_live", [i64], []), 88),
   (("kissat_compact_record_extend", [i64, i64, i64], [.bool]), 40),
   (("kissat_compact_binaries", [i64, i64, i64], []), 104),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_compact_arena", [i64, i64], [i64]), 392),
   (("kissat_compact_variables", [i64, i64, i64], []), 168),
   (("kissat_compact_queue", [i64, i64], []), 72),
   (("kissat_compact_heap", [i64, i64], []), 56),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_compacting,
    hint_kissat_compact_flush_trail, hint_kissat_compact_mark_live,
    hint_kissat_compact_assign_map, hint_kissat_compact_record_extend,
    hint_kissat_compact_binaries, hint_kissat_compact_arena, hint_kissat_compact_variables,
    hint_kissat_compact_queue_sift, hint_kissat_compact_queue, hint_kissat_compact_heap_sift,
    hint_kissat_compact_heap, hint_kissat_compact]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact
