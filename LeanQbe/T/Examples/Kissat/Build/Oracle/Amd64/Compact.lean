module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r15, Reg64.rsi, Reg64.rax, Reg64.r9, Reg64.rbp, Reg64.r12,
  Reg64.r13, Reg64.r14, Reg64.rdx, Reg64.rcx, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rcx),
  (.flag CondCode.nc), (.flag CondCode.z), (.gpr Reg64.rbx), (.gpr Reg64.r9), (.gpr Reg64.rdx),
  (.gpr Reg64.r8), (.gpr Reg64.r12), (.gpr Reg64.rsi), (.gpr Reg64.r14), (.gpr Reg64.rdi),
  (.gpr Reg64.rbp), (.gpr Reg64.r13), (.flag CondCode.g), (.gpr Reg64.r15), (.slot 0 .w64),
  (.slot 1 .w64), (.slot 3 .w64), (.slot 2 .w64), (.flag CondCode.l), (.slot 5 .w64),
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
   (("kissat_search_propagate", [i64], [i64]), 1048)]

@[expose] def hint_kissat_compact_mark_live : x64Isa.Hints := _decH #[
  "bF2708131916111A1B00040060350B70350B70350B70350B110B040260350B11020041013707070C0C1D32",
  "3B1001020B0E0201020001021501022501022001020B50010211020F021C001A020B0B073E010F07010102",
  "6D0D01021001123001020D010107071115040E0A04313101020A022G050A02015D0H0F070A023000040017",
  "37070225075017470702250750174707022507501747070225075011070402173707020102250102075001",
  "02110202R09FI4H4J78D6B993HAJK090000A93B97867D6FI4H4JHAJK11A0100A93B9D67867FI4H4JHAJK11",
  "A0103B93B9D67867FI4H4JHAJKN11BB0101B93B9D67867FI4H4JHAJKN11BB0101B93B9D67867FI4H4JHAJK",
  "N11BB0101B93B9D67867FI4H4JHAJKN11BB0103B93B97867D6FI4H4JHAJKYF11BB010274H4JJKB99378D60",
  "700009FI4H4J78D6B993HAJK1F90101AFI4H4J78D6B993HAJKYVF0A0000DFI4H4J78YVFZA7D6ZEDB993ZCC",
  "HAJK11DXW010H000000084H4JJKb0CB99378D61180102C4H4JJKb0Cb7LbBEB99378b6BD6b3A11CXG103EbD",
  "FbE7b0Cb3AbBEb7L4H4JJKB99378b6BD611EXG100E4H4JJKb0Cb7LbBEB99378b6BD6b3AbV1bE70EXG0028c",
  "D14JJKb0CB99378D6080003BcDI4JJKb0CD6B99378b6BbBEb7L2F7BXm0200BcDI4JJKb0Cb7LbBEB99378b6",
  "BD63F7ABXG306BD6B99378b6BcDI4JJKb0CbBEdJ70Bm0003AcDI4JJKb0CbBED6B99378b6B11AG100AD6B99",
  "378b6BcDI4JJKb0CbBE11Am0102BD6B99378b6BcDI4JJKb0CbBEdP10Bm0003BD6B99378b6BcDI4JJKb0CbB",
  "EdP10Bm0003BD6B99378b6BcDI4JJKb0CbBEdP10Bm0003BD6B99378b6BcDI4JJKb0CbBEdP10Bm000D04311",
  "021F4333304ZB224042230Z6221372325123048221052210Q221202304XJ2242bG22211eI51mZyWiWdWWal",
  "mudnZycXye/XmlYduiZmWWYWX+WXmWyWWeWWdWYX/WZmWaWXWZyWiWuXWWWWYukmkkWWdZyWWkdydZ+Zn/Xu/W",
  "Wgr90aeYWWeWmWXWXWYYWWeWmmWYWaaWWmXXWWWmeaWWaWYWWefWWWmeWWWWWWWWmmYWWeWmXWaXWYWWWWWWWm",
  "WeWeWWmWWeWWaWWYWWYWW00YaXaWamfWWqWmXXWWaWeeWXWYYWWeWmmWgeaYWWYgXaWaamWWeaamWeWWmmeeXa",
  "WamfWoYeoXaWmWWWaeWaWbWWeWWaWWYWWXWXfWW00aWWWZmYWWmWZuWaWW+WXWWdmWeWXuWWWWWcWWWWkZWWWm",
  "XWWavWXoWWWWWWaWWWWWWWWWWeWXcaWWXWWWmYWWXWWWmWWeWWWWW00Zxpyt/o/b/+Z+/zz//t/ll/z/xx//l+",
  "+//Zltv//vZyt/ps/+lltsX/d/+k/ddyt/o/b+hvceyt+////tdlt/m+/l/lt/tx/xz/yb//V00046067892"]
@[expose] def ext_kissat_compact_mark_live : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_assign_map : x64Isa.Hints := _decH #[
  "C2917181D0050350B2B01330240011001004CDA88769213402015CDA88769F311501006E1CDA88769F3060",
  "0000icXuyYL0eWWaYWW00aWWYXWe00aYWeaW00Zp//xz/lV00000"]
@[expose] def ext_kissat_compact_assign_map : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_record_extend : x64Isa.Hints := _decH #[
  "X834181F02191E1D500701030211010F0227200102070M08072703010231010101002103046B0103026001",
  "1001028984A66IDGE5BE9BF1180100898BF665BE94AIDGE2138020244A66IDGE134010064A66IDGE5BE921",
  "36020344A66IDGE213402010400A0711J51XyWiWcWcWWuWWdbeK0YWWWWWWeWWmWWeWWW00XWWaWeWaWWfWma",
  "WWY10qWaWYWYWWWgWnWW00ly//mll/p/Zb+dol/xT000040678"]
@[expose] def ext_kissat_compact_record_extend : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_binaries : x64Isa.Hints := _decH #[
  "c83113161913105C0C37070501302517025E1001020F01020F0201020D3D0001022501020D0E0D2D0D0E0F",
  "0102210H04A10804023102050101171A020A021F100400131D000D000D071818070718081807071808180D",
  "0D13031307031D000D000D071818070718081807071808180D0D130313010304021D130001020300010203",
  "071E1E07071E0E1E07071E0E1E03031D0D1D01020201041103130313031101110103130313031101110103",
  "1303130311011101031303130311011801041211031303130311011802I000000005D9B66N5B4D1F501008",
  "5B4K7ID99OB66NF32FA80202CIFOCF39OB67ID9JA5B4K6NT71HC0102BD9JAOCX87F35B4K7I9OB66N2FEB02",
  "00CX87F39OB67IX7HD9JAOC5B4K6N3L1JC030CDYJF5B4K7ID99OB66NF3JAX87YKEOC0D0000DD9JAYKEOCX8",
  "7F3YJF5B4K7I9OB66N11D0100DD9JAYKEOCX87F3YJF5B4K7I9OB66N11D0106CYJF5B4K7ID99OB66NF3JAX8",
  "7YKE0C000336N5BD903000046N5BD9B611401004D9B66N5B11401035D9B66N5BZR10500025D9B66N5BZR10",
  "5000925BD9182010025BD9182010025BD918201098234B2630435A331N224474328319X822A4D226164328",
  "316XO2213bF22A50nYaWWenYYaemnYaaenWWWamoYegWWWaWWfXaamqWYXaamoYmWeWXWWYmWWiWYrgsWWWXmW",
  "iWkWWWWbmWuyZpmrA0eWWWaeWWWWWWWWWWWWWWYaWWWWWWYWeWaWWWWWWWemWWWWWWXYWWeYXWWWaWeWWWWWae",
  "WWeWmWaWmaWWWYWWWWW00aWWWYaWWWWWWWWWWWWWWnYWWWWWWXaamYmWWWWWWaeWWWWWWWnWbaXWmWXYWbWWWW",
  "XWaWWamfWYeeYeXXXWmWXW00ivoWYcivfpcgivopcimeWZijnsbWWWWWecuxZigWWWxZijneWWWWWWXWaWaWmW",
  "WYWmWWmWWWcWWWWWmWWaXnWW00Zp///xp/////////////+jv//////yno/ul//////nl//////+b/mty+l/zv",
  "/m////y/p//o/b/vZbvlzzz+//z/V00066067892"]
@[expose] def ext_kissat_compact_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_arena : x64Isa.Hints := _decH #[
  "bC3H1A110E13705B0209090838010D03010102670701021001123001020301010303111002080B02030323",
  "33030201022G0501020D3D05073D030D0B0102150505237503080D000C0D080F0B0F023B3D090908080B03",
  "030403010012070102070701022107270731070700070029030104350303000305030023072B0303040301",
  "00120907020909070229072707310107000700280322010435030300030503002307224272A8A30B041233",
  "02O0011001001465FCIJ1105007467HE3ELBP9ACE51FCIJ705006467HELBP9ACE51FCIJ60502EOFPCQIRJ4",
  "67HELX0OX48BP9ACEV9SB11Ei0103GX6DX73OFPCQIRJ7HELSBX48X0O46BP9ACEV911GXm0100GOFPCQIRJ46",
  "7HELX0OX48BP9ACEV9SBXO1X730Gi0005COFPCQIRJ46Y6K7HELBP9ACEX0O1BCYW0100FY6KOFPCQIRJ467HE",
  "LX0OX48YENBP9ACEV92B1Fu020BFOFPCQIRJ46Y6K7HELBP9ACEaL8aLNaHDaHO0F+W00005OFPCQIRJ460500",
  "01HOFPCQIRJ46Y6K7HELBP9ACEaL8aLNaHDaHOaDBaJ90HZ+W0002KOFPCQIRJ46Y6K7HELBP9ACEaL8aLNaHD",
  "aHOaMBaJ9aDBaRQaQ30Kc+W0000KOFPCQIRJ46Y6K7HELBP9ACEaL8aLNaHDaHOaMBaJ9aDBaRQaQ30Kc+W000",
  "6POFPCQIRJ46Y6K7HELBP9ACEaL8aLNaHDaHObJ7b8RaMBbHSaJ9b91b9TaDBaRQaQ30Pau+W0006BY6KOFPCQ",
  "IRJ467HELBP9ACE0B00005OFPCQIRJ46050001FY6KOFPCQIRJ467HELBP9ACEaHDaHOaL8aLN0F+W0002IY6K",
  "OFPCQIRJ467HELBP9ACEcEBaL8aLNaHDaHOcJ1cI30IXyW0000IY6KOFPCQIRJ467HELBP9ACEcEBaL8aLNaHD",
  "aHOcJ1cI30IXyW0007NY6KOFPCQIRJ467HELBP9ACEdB7d09cEBd9QaL8aLNd11d1SaHDaHOcJRcI30NXpmW00",
  "092eR1f1813201002eR1f1813201002eR1f18132010XJ04063001G432B36406140304314061A030A31A923",
  "4A423348225352253Q22B4023348235BS2256922B5T224102210022C4122B0422421430131A0430131A823",
  "413235AB42A521412384F42A5214623A542374023B5322485224A12247423946224A42247A22485224A122",
  "47642A5214X823954237402384322475224982242A2249F22475224972242D2242P22B0122B11Y251uWYrg",
  "sgrWWYeceWiZWWWWyWcWuWkimWWWWWWmWiWWWZmWcWZpaWWWWWWWzuWWbxpWWWZmyWZWXuWXWWWyWedyWkWX/q",
  "L0eXYWWWWWWYWWXWXYWWemeYXXWWYWWWXWWYbWWYWXYXWeaWWmWWWeWWnWWWWXWWWWWWWmWWWeWaWWWWWWYXWW",
  "WWWWWWWW00aWnWWWWWWXWWWmWXWWaeaXWmmWXaWWWaXXWnWWWWnWmaYWWfWWWXWeeaeWWWmWWWWgmeWYWaqYeW",
  "agWWXWmoWXWWYYWW00eWmWWYWWWWWWWWWWXYWWWaeWWencaWWWWWWmWWaeWWWnWYafnWWWWWWaWiuaWWvnWWWX",
  "uiWWWWypWWYWaWWpaWceWWW00Zp+y//////z//+//z//pltz+k//yp///tzz+z///+j+/tv//a///z/lltl//+",
  "+dl//W/d/x/odvl/ph/vz++udy//vx//V000D6067892"]
@[expose] def ext_kissat_compact_arena : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_compact_variables : x64Isa.Hints := _decH #[
  "XO41131A1F191719171B161E1D1C1H11110100040018710804022102005141211111200101000808214121",
  "2102210104XS8010402F802B21101900000000J686S5LEFCAUDSEQ6OBM7K9A3X6T4QIUGVX4IX2HX0C0J000",
  "0L6SX7J888K5LEFCAUDSEQ6OBM7K9A3X6T4QIUGVX4IX2HX0C11L0100L6SX7J888K5LEFCAUDSEQ6OBM7K9A3",
  "X6T4QIUGVX4IX2HX0C11L0106I686S4QIUGV5LX4IX2HX0CUDQ6OBM7K9SEEFCAA32ONI0200J686S5LEFCAUD",
  "SEQ6OBM7K9A3X6T4QIUGVX4IX2HX0C3ON1J030274Q686SZ7NZ6OIUGV070000K4Q6SZ7NZ6OIUGV5LX41X4IX",
  "2HX0CUDQ6OBM7K9SEEFCAA318K0100K4Q6SZ7NZ6OIUGV5LX41X4IX2HX0CUDQ6OBM7K9SEEFCAA318K010X5D",
  "23BC123C5123235238112298122281433424814304248043A42421239A22314M22A1G61403443540614034",
  "4354243142AA42334022A12224322243143642A3163742A6241122A712244022A4122A5043442452224304",
  "35A2A14224332243D4314242ZI2242X6224B0224C12218B2244122452Z551251YegrgreWrgrjhWWrgrjhrg",
  "rhgzgrgwtgrgsrmWWbclcWgqvzmWeWbgrWWXgrgrgL0XWWWWWeWWWWWYWWWWWWWWWWWWWWWWWWWWWWWXYWWWWW",
  "WWWWWaWmWWWWWmWWWWW00mWWWWaWWWWWXeWWWWWWWWWWWWWWWWWWWWWWeXWWWWWWWWWXYWgWWWWgeWWWWW00aW",
  "WaWWWaWWWWXWWWWWeWWWWYWWaWWWbWoWWWWWWWXWWWWWWWWWWW00/+/////p/////yd///////////////////",
  "///dy///+f////zv/X////Xl/////V000E6067892"]
@[expose] def ext_kissat_compact_variables : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue_sift : x64Isa.Hints := _decH #[
  "I430104573E08022D330208070E51442301043000000003465B7A3319303014465B7AD9387E403010407B0",
  "010XnzmdiZs00XWW00mYWWWWmW40mimZaXo00+lx/u/+l/J00003067"]
@[expose] def ext_kissat_compact_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_queue : x64Isa.Hints := _decH #[
  "ZQ251816191104003707270727072703070402370302040H001H0F0C0400533E07022A3F02070A0E57442F",
  "0C0400000300172E0203005E3A07022F3C020H0E0A5F442F0H0403000300040037353E2E042E2E0A27350E",
  "2E042E2E0A27350E2E042E2E0A27350E2E042E230E07040237353E2E042E230E0203034101P0000000165B",
  "E14D88A6C906000065BE14D88A6C9136010065BE14D88A6C913601056E188C95BA64I06000165BE14I88A6",
  "C906000065BE14I88A6C91H601017XFH5BE14I88A6C93FCD703028XFH5BE14I88A6C9XMD3A3E8030565BE1",
  "4I88A6C9136010175BE14I88A6C9YV33FHD7030285BE14I88A6C9YV3Z9D3CEA8030535B4DE10300006E15B",
  "4D88C9A613601006E15B4D88C9A613601028E15B4D88aK3C9A6aN71E8a01018E15B4D88aK3C9A6aN71E8a0",
  "1018E15B4D88aK3C9A6bD71E8a01018E15B4D88aK3C9A6bD71E8a01018E15B4D88aK3C9A6c071E8a01018E",
  "15B4D88aK3C9A6c071E8a01018E15B4D88cJ7aK3C9A61E8G1018E15BA64D88cJ7aK3C91E8X01038E15B4D8",
  "8dA7d73C9A61E8G1018E15BA64D88dA7d73C91E8X0105XO230102301a9221002210022100bgordeWeiekku",
  "WYZYWznXnWkumumdieiekkuWWWWu+uZsXxWWiWWWZZxWkudiWWWWZWWiiiiWgK0eWWWWWWmWWWWWWWWWWWWWWW",
  "WWWWWWWWeemWWWWWmWaeWWeoWWWWWYWWoWXYWYWWWWWWW00aWXWWmWgWWeXWWWaWmWWYWeWWXWWmWgaaeXWWWW",
  "eWYaWaafWaWWWXWWfWenWXeWWWWbW10ZWWWaWcYeXWXWWamWmWYeWeWXaWaWcYeWWWWeceXoWvWWaWWWXWvWce",
  "ZaWWWWXWaaaaaWW00X//////m/y/+//X//dz///p+///v/l//y/+//Zppdz/yl/d/vt/tti/t/n/y//i/ky/yd",
  "////n/T00016067892"]
@[expose] def ext_kissat_compact_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap_sift : x64Isa.Hints := _decH #[
  "M7H3F0B0104573603022B39020307063427280B0104533036CBH5D133210066CBH5D4A8EFF3B18623017L8",
  "6CBH5D4A8EFF3376743010806C09A0710130cuWiuWzmkuXR0aWWW00eWYWWYWWm00YeWceWimceWH0X//d/xZ",
  "/v/+lV00006067892"]
@[expose] def ext_kissat_compact_heap_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact_heap : x64Isa.Hints := _decH #[
  "XF3F131800040039192919291929110904023911021401001H293C070104593E0A02273D0201090E342926",
  "07010456008055B7F93B84D05000055B4DB8937F115010055B4DB8937F1150106000000145B7F93B811401",
  "016XJH5B7F93B8XM9166X01007XJH5B7F93B8XMIXQC37167X03018Y06XJH5B7F93B8XMIXQC3D9E8Y0303YL",
  "230CX722C0022C00ZiWciWkudiWzmWeYiWYipavcWWL0XWWWWWWWYWWWWWYXWWeWWWWWWWa00mWaWXWWXWWeWW",
  "nWmWbWWWWWWYo00XaWZaWceZaWemWWWWWmWWWWWWW00k//p/zn/y//d/+z+l/m//////uhV00016067892"]
@[expose] def ext_kissat_compact_heap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_compact : x64Isa.Hints := _decH #[
  "M30101A05091D131B00503507270801022102152505184001100103246BA1E20100646BAD9JBH3FD281602",
  "018L846BAD9JBH3FDM108000202001XU23040YenWWWWiWiZnubea30aWeaWmWeaWWWW00gWXYWeWaYWmWn40a",
  "WaWmeWWW00l///Z/zv/d/tx+/+zN00013067"]
@[expose] def ext_kissat_compact : List (SigEntry × Nat) :=
  [(("kissat_compact_flush_trail", [i64], [i64]), 1064),
   (("kissat_compact_mark_live", [i64], []), 88),
   (("kissat_compact_record_extend", [i64, i64, i64], [.bool]), 40),
   (("kissat_compact_binaries", [i64, i64, i64], []), 104),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_compact_arena", [i64, i64], [i64]), 392),
   (("kissat_compact_variables", [i64, i64, i64], []), 168),
   (("kissat_compact_queue", [i64, i64], []), 56),
   (("kissat_compact_heap", [i64, i64], []), 56),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 376)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_compacting,
    hint_kissat_compact_flush_trail, hint_kissat_compact_mark_live,
    hint_kissat_compact_assign_map, hint_kissat_compact_record_extend,
    hint_kissat_compact_binaries, hint_kissat_compact_arena, hint_kissat_compact_variables,
    hint_kissat_compact_queue_sift, hint_kissat_compact_queue, hint_kissat_compact_heap_sift,
    hint_kissat_compact_heap, hint_kissat_compact]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 376)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact
