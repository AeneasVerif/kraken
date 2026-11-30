module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rcx, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15,
  Reg64.r8, Reg64.r9, Reg64.rsi, Reg64.rax, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rbx),
  (.gpr Reg64.r13), (.gpr Reg64.r15), (.gpr Reg64.r14), (.gpr Reg64.rbp), (.gpr Reg64.rax),
  (.gpr Reg64.rcx), (.gpr Reg64.r9), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.gpr Reg64.r12),
  (.gpr Reg64.rdx), (.slot 0 .w64), (.gpr Reg64.rsi), (.flag CondCode.nz), (.flag CondCode.g),
  (.slot 2 .w64), (.slot 8 .w64), (.slot 15 .w64), (.slot 14 .w64), (.slot 17 .w64),
  (.slot 16 .w64), (.slot 13 .w64), (.slot 7 .w64), (.slot 11 .w64), (.slot 9 .w64),
  (.slot 5 .w64), (.slot 6 .w64), (.slot 3 .w64), (.slot 4 .w64), (.slot 12 .w64),
  (.slot 1 .w64)]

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

@[expose] def hint_kissat_reorder_sift : x64Isa.Hints := _decH #[
  "XE30012213141506070158392A2B3C2D020E0E0E0E000E0E0E0A02070B0C0D0A0229720D0600070B020A0B",
  "2026070140000000300000005F4H5D36E6F367G503017F4H5D36E6FQ8NG2AB7X020BH2300O231002320023",
  "30143402010431020204320203043302041221102212022130iWWlzmWWWjxjxWbfG0aWWWWWWWWWW00aWmWW",
  "WYWWWWWWWYWY50aWWYemWWWananWWW00Z/p+ua//xWXX////v/vH00056234567"]
@[expose] def ext_kissat_reorder_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reorder_impl : x64Isa.Hints := _decH #[
  "wI2E0C18191G1A13171D1D14161513170H0802090G010901090109A809011212080209094B0A1008010H28",
  "0802012I000G0159090208022I00090G080211010G0A0A0H4808020G103G010B0G0808000108010B0B0B0G",
  "0G0G0B0B180H0G08080G0G0B0G0B0G080G080B0801080G01080G080B080G08085G010B0G0808000108010B",
  "0B0B0G0G0G0B0B180H0G08080G0G0B0G0B0G080G080B0801080G01080G080B080G080829020A0G090A0802",
  "6B0B08021H080801123H080209080808010909010909010H194H20390938080H020G01080G323A10080802",
  "020G5H20000G010B0G080G00010G010B0B0B0808080B0B1G0H080G0G08080B080B080G0G080B0801080G01",
  "080G080B080G08082G010B0G080G00010G010B0B0B0808080B0B1G0H080G0G08080B080B080G0G080B0801",
  "080G01080G080B080G0808302G010B0G080A00010A010B0B0B0G0G0G0B0B1A0H0G0G0G0E0A0B0A0B0G080A",
  "0G0B0G010G0A010G0A0G080G0A0G0G4G010B0G080A00010A010B0B0B0G0G0G0B0B1A0H0G0G0G0E0A0B0A0B",
  "0G080A0G0B0G010G0A010G0A0G080G0A0G0G29020802090208020H3B1G01110B0G0C0800010A010B0B080G",
  "0G0G0B0B1A0H0G0A080G0A0B0A0B080C0G080A0801080G01080G080C080G0808310C080A0G00010G010C0C",
  "0C08080B08081G0H0808080G0C0B0C0B080A0G080C0801080G01080G080C080G080839022H0H6H08022G09",
  "080211080H180112090G0A0809010H593G272C3A28020B0B0B0B000B0B0B07020B0C0A0807022G72080800",
  "0B0C02070C202809010H0H0H0H1C092G001208090G0201593G282A332B020B0B0B0B000B0B0B08020G0A03",
  "0A08022G720A0B000A0A02080G20290G01010101010H0902080G010A010801030103080108080108E90G01",
  "12000H59092H3G2G022G280G300A030228084808210A0AD9170H6H08022G09080211090H19090B010H5E3C",
  "16293G14020002050808080005080C080205090G044802296200020G0C000G0C02080920290B010H0H150E",
  "2G02015E3C16293G140200020B0B0B0B000B0B0C0B0208090G044B0228620002060G000C09020B09202908",
  "0101013H1826062G19010B0G0C0E00010A010B0B0E0G0G0G04041A0H0G0A0E0G0A040A040E0C0G0E0A0E01",
  "0E0G010E0G0E0C0E0G0E083E010C040A290911023H150H1G0G3E0E1131094H192H38XN001800100IX17V36",
  "E6F7C7JDKHL9MBNJOFP4QLRNDR6P4T518I0100IX17V36E6F7C7JDKHL9MBNJOFP4QLRNDR6P4T518I0109GBN",
  "JODKFP6E6F7C7JV3X17LR4QNDR6P4T50G0000IBNJODKFP6E6F7C7JV3X17LR4QNDR6P4T5HL9M18I0102JBNJ",
  "ODKFP6E6F7C7JV3X17LR4QNDR6P4T5HL9MXSS0J0002MV3X177C7JY1TDKHL9MXSS4QY7UBNJOFP6E6FLRNDR6",
  "P4T5Y6B1GMYWWW0100OBNJODADKFP6E6F7C7JV3X17LR4QNDR6P4T5HL9MXSSY6BY7UY19Y1T2G8OXWWW020AN",
  "V3ZGAZGVX177C7JY1TDKHL9MXSS4QY7UBNJOFP6E6FLRNDR6P4T519N0101OV3ZGAZGVX177C7JY1TDKHL9MXS",
  "S4QY7UBNJOFP6E6FLRNDR6P4T5ZI90O000DLd7Gd897C7JDKHL9MXSSBNJOFP6E6F4QV3X17LRNDR6P4T518L0",
  "100LBNJODKFP6E6F7C7JV3X17LR4QNDR6P4T5HL9MXSSdR8d890L0005BX17V36E6F4QNDFPR6P4T5DK0B0000",
  "GBNJODKFP6E6F7C7JV3X17LR4QNDR6P4T518G0101HBNJODKFP6E6F7C7JV3X17LR4QNDR6P4T5eF80H0005KB",
  "NJODKFP6E6F7C7JeFX0f7TV3eGSX17f8X1LR4QNDR6P4T519K0102LBNJODKFP6E6F7C7JeFX0f7TV3eGSX17f",
  "8X1LR4QNDR6P4T5fD90L0004LBNJODKFP6F7JeFX0f7TV3eGSX17f8X1LR4QNDR6P4T5fD9fNUfGA0LXmWW000",
  "IA6E6FNDFPV34QR6P4T5DK0A0000BX17V36E6F4QNDFPR6P4T5DK19B0101BX17V36F4QNDFPR6P4T5DKmLX21",
  "8B010984QR6P4T56E6FNDDK1980100A6E6FNDFGFP4QR6P4T5DK298A02049T5R6P44QqKT6E6FNDDK090001A",
  "qKCqKTR6P4T56E6F4QNDDK0A0000AqKCqKT4QR6P4T56E6FNDDK1VA0103GqPVqKCqKT4QR6P4T56E6FNDDKqU",
  "GqUJqVAqVUqTX23893G0302HqPVqKT4QR6P4T56E6FNDDKqUGqUJqVAqVUqTX2r99r6327CHXWW02079R6P4T5",
  "6E6F4QNDqKTDK1890102GtCCR6P4T56E6F4QNDqKTDKtL9tLVtMGtMUtKBtKJ38A7G0302GtCCR6P4T56E6F4Q",
  "NDqKTDKtLVtMUtKBtKJtU9tR728GGmW0207AT5R6P4484QqKT6E6FNDDK19A0100AT5R6P4484QqKT6E6FNDDK",
  "19A010D7qKBqKTND6E6F484Q2A3702009NDqKT6E6F4QDKT5R6P43A3890301ENDqKBqKT6E6F4Qx93xE9x8AD",
  "KT5xA8R6P41GE0101FNDqKBqKTP46E6F4Qx93xE9x8ADCDKT5xA8R61GF01024qKCqKT4B4Q2A3402014NDz67",
  "V34Q194010086E6FNDFGFPz67V34Q298802046zN9zNJ4Qz67V3ND0600016zN8zNJNDV3z674Q0600006zN8z",
  "NJNDz67V34Q1X2601016zSX2zNJNDz67V34Q3FBA603029zSX2zNJNDz67V34Q+6E+3A+1F4B6G49Y04028zSX",
  "2zNJNDz67V34Q+6E+3A2898Y02075zNJNDV3z674Q19501006XWC5zNJNDV3z674Q3F8A603029XWC5zNJNDV3",
  "z674QXWOEXWLAXWJF4C9G49Y04028XWC5zNJNDV3z674QXWOEXWLA2B98Y02075V3z67NDzNJ4Q19501018XZ2",
  "FV3z67NDzNJXZ66XZ564Q188Y01036XZ2F4Qz67V3NDzNJ060004AXZ2F4Qz67V3NDzNJXb04XZ66XZ56XaVC1",
  "9Ae0110DXZ2FV3z67NDzNJXb04XZ66XZ56XaVCXb1AXbE54B4Q19Da011cT2230002328E23B4723F2123G31A",
  "3D938A3H13EB37CXJ239B42219022AF422C9343693511221E822B992218X82339622B5B234A423CB443AA2",
  "AC823IC823AA222CC043JC2CA063IA2BJ2AC022AI023JBE22A4122B4123110221408293282200211023110",
  "2214082932822002113234A423CB443AA2AC823IC823AA222CC043JC2CA063IA2BJ2AC022AI023JBE22A41",
  "22B4123110221408293282200211023110221408293282200211522B9022C7Y422AD422C85439129G4234B",
  "722AH943CA35B422BBH22CD422C80236A322B9423AAA23EB223FC823AB222CE043IC2CA063FB2AI2BE043I",
  "A2BFF22A9122B9143113390221904211293043113390221904211293022B9423AAA23EB223FC823AB222CE",
  "043IC2CA063FB2AI2BE043IA2BFF22A9122B9143113390221904211293043113390221904211293522B6I2",
  "33CU22B604200282022B604200282023110221606200282211023110221606200282211222B6I233CU22B6",
  "04200282022B604200282023110221606200282211023110221606200282211U431133A022A3XM431132C0",
  "22C2XM221112200522C7R23515233B022B3322C74233B023111436932A743412C192284322C22439B2C612",
  "2C4023AC023BC023CC143DC2CA043AC2CB043BC2CC043CC2CD142A42CA022AB022AC122A95434929172296",
  "1239B063AB2922B4022B9022BA022B4522B1J233B3233BB22C75636A33132BB2223243AB2C6243492C2622",
  "C61431C2C40239C023BC043CC2C1143DC2C90439C2CB043BC2CC043CC2CD142A42C9022CB022CC043992C1",
  "022BA5634A2C22AA722C602294022C90431C2C3022C4063492C1299022C302224aM2217XA22C702200P232",
  "152311022110231132301U233B0234B2435B2B30433B2B4022B5222C3422B052210X02301I41B030BT231C",
  "0233C0234C1435C2C10431C2C30433C2C4022C51226102263422B0X62301V230BXH22C72aG51c951YuWZWZ",
  "ikfuXdXcWWWWWWWWmWWWbpWyWWcWWWZ+uWWWWXkwzmWiWWWuWWWlxWWWWWbxhsWWWWWuXyYYsgrbWbdeWkaiak",
  "ciWWYrgrguWWWWWWWWWWWXmWX/sWWWXtjtiWWmiWWWWZWWZ/iWWWZkxkuWWeWWWiW+WuWWWWWWWaWWWWWWWWWW",
  "YWWWWYuWWWWWWWWWWWYWWWWuWWWWWWWmWWWceWWWWWWWmWWWWWWWWWWWmWWWWcduWYukWWZpnnyWWWWWWyWWml",
  "uWWWWWWWWWaWWWXuWWWWWWWmWWWdaXuWWWXmWyWcWcWXdmWWXgrhWWWWWbgrgr90XWWWmWWWWWWWWWWWWWWWWW",
  "WWWWWWWnaWWWXWWYWWWXWWWWYeWYamWWWaWWeWWWaWWWWfWWnWXWWWWWWWWXWWWeWWXWWmWXWWWWWWWWWWenXa",
  "nYafWWWWWWmWWWWWWWoWWWYaeoWWWWWXWWWWWWWXaWWWemWmWWXWWWWWWWWWWWWWWWWWWWWWWWWWYYaaWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmmXaWWWafWWaaWWWWWWYXWWWWWWeWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWmWWeeWYWWWWWWoaWWamWWWWXXYYfWWWWW00mWWeWmmWaegWYWWWWWWWWWomWWXWeoWeWWqWXWW",
  "WWqWWWXaWXYeXWWYmWaWWWYmWWWamaemWoWeWWWWWWmWWaWWWmWeWgnWWWWWWaaaaemmenYamYWWWWeWWWWWWW",
  "fXaWXYafWaWWWWmWWWWWWWoWoYaeWfWbWmWWWWWWWWaqWWWWWWWWWYgWeWnXYYWWWWWWWWWYgWWWWWWWWWWWom",
  "WmWWWWWWWWWomWWWWWWWWWWomYeeWoaWmYamWYYWaaYXWXWmnaWYWaWWWWWWWWWaqWWWWWWWWWWWomWeeWmaaY",
  "XaWaebWfYWXYemWWWWmnXWmWWWW00XmXcYWwWXWYWWWWXWWWiWWWWXWWWWYWWWWYeWWWWWYeamWaWWWeWWWWfW",
  "WWWWWfWoWWWWWeWaWWWWWWWWZWWYWaWcWaWWmWWWWWWWWWWWWWWWWWmWWfYWWWWoaoaWWWaWWWWXWWWoaWWWXa",
  "faeWWWWWWaWYWWWWWWeWWZWWWWWWWaWWXmWWWWWWWXWWWWWaWWXmWWWeWWWXWWWiWWWYWWWWXWWWiWWWWWWWXW",
  "WWiWWWWWWmWWeWXWXnWWaWWWWYWaWWXceWWWWWWeWWZWWWWuWWWXWWWiWWWZWauaWWmWWiWWWYWmZaWWeWWWWW",
  "WWWWWWWW00X/+///l++//tlZ/x//sf/+x/+gy//z/kf/kXcd/zyWacd///yt/zxdzuau//tmWmu////sltkl+h",
  "/l/////+///q//+l/l/gy//////xxupckfkixolxWp//iWad////bymjyvti/sXd/+uWel///+v+fxtd/b/r+l",
  "/zol/s//otd/+vd/xl/vhpl+yyfv//+vd/xl/vhp///sf/+x/+gy+///sf/+x/+gy///sf/+x/+gyxll+ht+/v",
  "s//xx/ttxzvz++zmlv/p//zol/s//otd///sf/+x/+gy/ll+ytoZyt/qlr/ix/yhkl////Yiyo/////V000L62",
  "34567"]
@[expose] def ext_kissat_reorder_impl : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

@[expose] def hint_kissat_reorder : x64Isa.Hints := _decH #["14H1001800100030004000dN00000"]
@[expose] def ext_kissat_reorder : List (SigEntry × Nat) :=
  [(("kissat_reorder_impl", [i64], [i64]), 320)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_reorder_sift, hint_kissat_reorder_impl,
    hint_kissat_reorder]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
