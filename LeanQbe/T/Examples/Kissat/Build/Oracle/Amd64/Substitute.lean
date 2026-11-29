module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rsi, Reg64.r13, Reg64.rcx, Reg64.rdx, Reg64.rax, Reg64.rbx, Reg64.rbp, Reg64.r12,
  Reg64.r14, Reg64.r15, Reg64.rdi, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbx), (.gpr Reg64.r9), (.gpr Reg64.r12), (.gpr Reg64.r14), (.gpr Reg64.r15),
  (.gpr Reg64.rbp), (.flag CondCode.nz), (.gpr Reg64.rcx), (.gpr Reg64.r8), (.flag CondCode.c),
  (.gpr Reg64.rdx), (.flag CondCode.z), (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.rax),
  (.gpr Reg64.rdi), (.gpr Reg64.r13), (.slot 1 .w64), (.slot 0 .w64), (.slot 16 .w64),
  (.slot 7 .w64), (.slot 10 .w64), (.slot 14 .w64), (.slot 15 .w64), (.slot 4 .w64),
  (.slot 13 .w64), (.slot 9 .w64), (.slot 6 .w64), (.slot 12 .w64), (.slot 3 .w64),
  (.slot 8 .w64), (.slot 5 .w64), (.slot 2 .w64), (.slot 11 .w64), (.flag CondCode.l)]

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

@[expose] def hint_kissat_tarjan_pop_scc : x64Isa.Hints := _decH #[
  "Q501112131415260728090A0B2C27094A4A4B062D0A195E0907195094FH4F37GB1D290J55H2E89e8200A4F",
  "H4F37GB1D290J55H6C2EAAu82022UE4F1C20100BUI4FV8H4X37F37GB1D290J52CEBYG202CUI4FV8H4X37F3",
  "7GB1D290J5X6E1CCYG10206310012003U23040XjoeWjnXmdozmiWiXgL0mWaaYWWWWWWWmW00meWYYXeWWXWa",
  "WeW00mWWWmWWWmamWWaWW00//+/d/xxzl//z/n/l/V00026567189"]
@[expose] def ext_kissat_tarjan_pop_scc : List (SigEntry × Nat) := []

@[expose] def hint_kissat_determine_representatives : x64Isa.Hints := _decH #[
  "aC2101171A1C1E1F13181512060D090E0F0D080D050D0E0D0E0E0D0E0E0D0E0DEE080D19791B3B050F4605",
  "0E0F184F4B050E220E1F4804493F260G040G030E0E0E26032F09080B28094F4F4B062D0F1952090F195606",
  "0606384906060F04281B0F080809060F56063B1F490606021F7G060F0615060E0D4B08383B08383B08383B",
  "083E080D190E4B083E090E4EK001E00100CDCBA974071FJJ3JKHLPMNNLO1EC0100CDCBA974071FJJ3JKHLP",
  "MNNLO1EC010CC40FJDCBAJ3JKHLPM71NNLO972E5C0200597DCBA4071050002D40FJDCBAJ3JKHLPM71NNLO9",
  "7Y751ED0112H40FJDCBAJ3JKH2HLPM71Y75NNYNPL8LO97YVQ3RSGHYaW0313OZ0RZ6T40FJDCBAJKHLPM71Y7",
  "5NNYNPLOZ1Sa4UYVQa3VZVX0a1Ga2Ha04a5I972E3OgaW1200PZ0RZ6T40FJDCBAJKHLPM71Y75NNYNPLOZ1Sa",
  "4UYVQa3VZVX0a1Ga2Ha04a5I97Z922E8PmgaW1202IZ0RZ6T40FJDCBAJKHLPM71Y75NNYNPLO97YVQZ1SaGE1",
  "8IXaW1100QZ0RZ6T40FJDCBAJKHLPM71Y75NNYNPLO97YVQZ1SaGX1aH3a4Ua3VZVX0a1Ga2Ha04a5I282QYXa",
  "W1202RZ0RZ6T40FJDCBAJKHLPM71Y75NNYNPLOZ1SaGX1aH3a4UYVQa3VZVX0a1Ga2Ha04a5I97aL218RXeaW1",
  "10P5974071DCBA1E501005974071DCBA1E501005974071DCBA1E501026974071dSEDCBA0600016974071dS",
  "EDCBA0600016974071dSEDCBA0600016974071dSEDCBA0600036974071f6EDCBA06000X30205AE23786A3E",
  "73F634B3AA3G4Z322BE5227A7221G4A39A3D43641B03CB92334C22B49424C2AD1232122354023840430431",
  "8F23B4A2241D42B5242942492B8I2248922870228722287062871413C452287022873224A8228702287322",
  "87022874224FJ229EX2224G522AA623670biWsWyWWsWysWysWysWyWWWWsxaWWlfuZyWWhWWZxmWWWjmmWxYZ",
  "WlbxWWcWWZkldquajoWZudYZrWXgrgriWWWWWWWWrgr90eWYWemWYWWYWWYWWYWWWmeWWWWaWWXWWeWWXXWWYW",
  "nWWWXWWeeaWWWWWWeWWWWWWWWWWWWWWemWmWWWWWWYYYYaefaWWW00aWXWaeWXWWXWWXWWXWemeaWWWYYmYWqW",
  "bWmWmqWXeemWXWmWaaYmWWYYWaWaWmWWWeWWWaWeaeWemWWWWWfXXXYaaoWWW00aWaWWaWWaWWaWWaWWWWWXWW",
  "WZWWWiWWXuWWvmWWWWmWWXWWWXWfWWYWWWYZYmWWWmWWeWWWWWeWWWWWWWWWWWWWWWW00Z//p/z/td/z//z//z",
  "//z/c/lp///xw/x+t/qk/++t/ylk//z+l/ttw///xu/t/t+////l///t/ltl/kl/////k++avpoh///V000H65",
  "67189"]
@[expose] def ext_kissat_determine_representatives : List (SigEntry × Nat) := []

@[expose] def hint_kissat_substitute_eliminate_vars : x64Isa.Hints := _decH #[
  "Y332063C15091B2612131G66560E0E0F2A0607080C0D0E3F08080F01040F09084B2X214090C090C2101340",
  "40A07070A0F0C0A09074B2X218070F090F090F2E0E38080C25099001E001001400100003405G7215301054",
  "40M2O3QG1540101540M2O3QGX25050003740M2O3QGX25X9EXDA07Y0000B40M2O3QGX25X9EXDAXF7XQFXNIX",
  "HC18Bw0106540M2O3QGX25050000740M2O3QGX25YQAX9E1C7X01020401005AY6230A0ZWWkZWWZZuWWWdXmW",
  "cdmWXuWZWlX/gpWWc10YWWWWWWWWeXWWWWWWWWmYWWWWmXWWWWWWnW00XWWWWWamaaWmWWWWYeeeXWWWmeWmYW",
  "WaeeW40cXYWWWuWWWZWnWWXmWWuWXqXWWWWWWY00Zy/////o/tt+/////vlllz//+dl+/x//tld/N000165671",
  "89"]
@[expose] def ext_kissat_substitute_eliminate_vars : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72)]

@[expose] def hint_kissat_substitute_binaries : x64Isa.Hints := _decH #[
  "ZV361E0E171A10151C12264E0E3C0C0B280C01096E0A1B0F0F09231B0B0F11011B090E060E0101270F090E",
  "060E0E0603091E0E1B090E0E3G3909097E070809390E0D093A160A5A160A5A160A5A160A270E0D093E160E",
  "2709060D063E5E5E5E2A0E0D093E2A09090E0D09AE0A0D093E090E0E1C163C1A0B1B0B1613090E090E09P0",
  "01E001019AX0CKE7EUG0I544M2KO1E90102CVEVVI5G0X9CM244EUQIKOAX0CK3GF8C0300DVVX9CG0CKAX0I5",
  "44QIX8TXARM2EUKO4GH87De0402JXCGXDHXJAVVX9CG0CKAX0I544QIX8TXARM2EUKOXF7XIEXMF13JiYW0111",
  "EXJAVVX9CG0CKAX0I544QIX8TXARM2EUKO3GH7Em0300JXDHXF7XJAVVX9CG0CKAX0I544QIX8TXARXCGXS3M2",
  "KOEUXMF0JeoW0006IXDHXF7XJAVVX9CG0CKAX0I544QIX8TXARM2EUKOXCGXS30IaYW0009EZM8X9CZKGI5M24",
  "4ZLFEUQIVVG0KOAX0CK0E0000EI5G0ZKGZM8X9CM244ZLFEUQIVVKOAX0CK17E0100EI5G0ZKGZM8X9CM244ZL",
  "FEUQIVVKOAX0CK17E0103FI5G0ZKGZM8X9CM244ZLFEUQIVVKOAX0CKZR70F0001FI5G0ZKGZM8X9CM244ZLFE",
  "UQIVVKOAX0CKZR70F0001FI5G0ZKGZM8X9CM244ZLFEUQIVVKOAX0CKZR70F0001FI5G0ZKGZM8X9CM244ZLFE",
  "UQIVVKOAX0CKZR70F0003FI5G0ZKGZM8X9CM244ZLFEUQIVVKOAX0CKb370F0002EZM844ZKGZLFX9CEUQIVVG",
  "0M2KOAX0CKI50E0000EZM8X9CZKGI5M244ZLFEUQIVVG0KOAX0CK1AE0100EZM8X9CZKGI5M244ZLFEUQIVVG0",
  "KOAX0CK1AE0106E44M2KOAX0CKEUQIZKGG0I5ZLFX9CZM8VV0E0000E44ZKGZLFX9CZM8EUQIVVG0M2KOAX0CK",
  "I51EE0100E44ZKGZLFX9CZM8EUQIVVG0M2KOAX0CKI51EE0107AAX0CKEUG0I544M2KOQAQI0A0000A44M2KOA",
  "X0CKEUQIZKGG0I513A0101B44M2KOAX0CKEUQIZKGG0I5dI30B000G0209AL83403833723245230442230223",
  "54222A73436C33B14110311E22B7122B3XG414131494141314542432A4cS224514228230B22440aWhWgWZW",
  "WrgrmWWZiWZkxszsWWWibmWcYyuhpXkibmWWW/iWWhWXaWWWWuWWamWuXcWiddXrgqJ0maaaWWWWWWXWYWWWWW",
  "WnWWeWWWWWWWaeWmXWWeWXWWaWWmWWnWWWmeWXaXYWnWWXYWYeYWWWWWWWWWW00eYYWWffWYWWmXeWWWWqemWb",
  "WWWWWWYoaWeWqWaWWmWYWWeWqemWWgaWWoWnWemWWneXaXYWaXWWYWWW40aeXWaWWWmYWXaWncfoioWWWaWmYY",
  "WeeXXWaaWmYWWhaWWWWWWWWWeeWWWWWeWYWaZYWWWW00ldvv//ij/x/+lyd///+Zkl/m//////uhp/l+Z/t/+/",
  "/x//l+ZkW/lZt/+x+y/k//+zlztzx/tz//x///N00096567189"]
@[expose] def ext_kissat_substitute_binaries : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_substitute_clauses : x64Isa.Hints := _decH #[
  "Z33611121013032A0627070E3C0405040E0968080E09160E19360E090A0E0E0A0A1416093E0E09361E3E0E",
  "09360A092E3E3E08363B08351A09360D061A3A2A4A2A4A2A4A2E0A0D091A3A2E0909094B0E0C0C3E0E0E0C",
  "0E0B1B2C1B2C3A1B0B160A091A09J001E001017B2G3919H4F4ID02AG702007B2G3919H4F4ID01470101BB2",
  "G3919H4F4IO7D0TCMGPT14BXe0103DV5LAB2G3919HMGTCPT4F4IO7D01EDi0100DB2G3919H4F4IO7D0TCMGP",
  "TXGELA0DXe0004C919HMGTCO7PTD04F4IXU4B2G30CX8000C919HMGTCO7PTD0B2G3XU44F4I1ACX8102D919H",
  "MGTCO7PTD0B2G3XU44F4IYCA0DX8003C919HMGTCO7PTD04F4IXU4B2G3285CX8200C919HMGTCO7PTD04F4IX",
  "U4B2G32A5CX8201D919HMGTCO7PTD04F4IXU4B2G3YQA15DX8102EXU4B2G3919H4F4IMGZN5ZM8TCO7PTD00E",
  "bW0000E919HMGTCO7PTZN5ZM8D04F4IXU4B2G31EEX8100E919HMGTCO7PTZN5ZM8D04F4IXU4B2G31EEX8106",
  "8XU4B2G3919H4F4ID0080000EXU4B2G3919H4F4ID0MGZN5ZM8TCO7PT0EgW0004BXU4B2G3919H4F4ID0MGZN",
  "5ZM80B0002BXU4B2G3919H4F4ID0MGZN5ZM80B000A0230A5231CN2334X92243aR2243X3232B262C12A02B2",
  "I22A0122C1222A01XU51XWkuWcWeWWdWbuWWxmWc+jyxvtWWeWkXvvxmWdWyZmkYWWXuWmluXuWvgJ0maWWWWY",
  "XWmWWWWWmXWeWWmWWWWWWWWXWmWaWWWWWWeWWaWWWWaYWWWWWWWWW00eYWYgWXWWeXWWWWeWqaWWgWWWWWWWWq",
  "meWYYWWWeeaWaYWqWWYXXaWYWWYWW40ceWYWWYWZuWuWWfuXYla+fypmWWWdWeevuWXWkWmaWWaWeWXceWvWWW",
  "00llx/xZ/z//lz////l+dp//X///////+Y/d/xx///ddt/px+t/pxzzmlv//x//N00046567189"]
@[expose] def ext_kissat_substitute_clauses : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296)]

@[expose] def hint_kissat_substitute : x64Isa.Hints := _decH #[
  "H362B264B1B02261B1B26261B0B161B0G095001E0010014001000300000001401G10104240GG0200020205",
  "AR20640mYXWaWeahci30aWWWmeXaWnWWW80YfbaYWemmemem4000X//vjntx/k+/k/k/N000045671"]
@[expose] def ext_kissat_substitute : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_determine_representatives", [i64], [i64]), 184),
   (("kissat_substitute_eliminate_vars", [i64, i64], [.bool]), 776),
   (("kissat_substitute_binaries", [i64], [.bool]), 424),
   (("kissat_substitute_clauses", [i64], [.bool]), 392),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_tarjan_pop_scc,
    hint_kissat_determine_representatives, hint_kissat_substitute_eliminate_vars,
    hint_kissat_substitute_binaries, hint_kissat_substitute_clauses, hint_kissat_substitute]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232),
   (("kissat_propagate_ignore_hot", [i64, i64], [i64]), 712),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_backtrack", [i64, i64], []), 168),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute
