module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r13, Reg64.rax, Reg64.rcx, Reg64.rbp, Reg64.rsi, Reg64.rdx, Reg64.r12, Reg64.rdi,
  Reg64.r8, Reg64.r9, Reg64.rbx, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r8), (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.gpr Reg64.r14), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r15), (.gpr Reg64.rsi),
  (.flag CondCode.le), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r13), (.flag CondCode.c),
  (.gpr Reg64.r12), (.gpr Reg64.rbp), (.flag CondCode.l), (.gpr Reg64.rdi), (.slot 2 .w64),
  (.slot 5 .w64), (.slot 11 .w64), (.slot 10 .w64), (.slot 9 .w64), (.slot 1 .w64),
  (.slot 3 .w64), (.slot 4 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 6 .w64),
  (.slot 0 .w64)]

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

@[expose] def hint_kissat_analyze_failed_literal : x64Isa.Hints := _decH #[
  "e42021021313040504061718193A31211B1C1D1314322303042E3F0F040E1G0123330203030631040E2204",
  "0E070E03040E43040E0007091103030E2633030E141E232402020304030604063122078122074333720927",
  "040406212202030E2F3433021103071E3F0E0F070E1D243401030E0204040631030E22030E070E09030E49",
  "030E03020707063122090E034352042007091103030E2634040E131E162C1007091134040E131E71333H02",
  "040E07071619060921000G0F0508000B6109010912210909A907440E040E040E040E122213022114010421",
  "171902040902040709090900070407060400060904020904072E000B03010904037007091103030E263404",
  "0E131EX1001300106C4IKJX9DX9KG560XDLX5BM8XBMONX7C2O4CG203E4IKJX9DX9KG560XDLX5BM8XBMONX7",
  "CXTFY2G2O4EaWG22A4Z60Z89Z774I14401014Z60Z89Z774I0400025Z60Z89Z774IZH4050006E4IKJX9DX9K",
  "G560XDLX5BM8XBMO9X7Ca44a7413EaWG10454IKJX9KG5602PQ5820014I01000054IKJX9KG5601C58100C4I",
  "KJX9DX9KG560X5BX7CXDLM8XBMON5OFR3SCG501G4IKJX9DX9KG560bARX5BX7Cb8OXDLM8XBMONb9FbCS2TGG",
  "G220G4IKJX9DX9KG560bARX5BX7Cb8OXDLM8XBMONb9FbCS13GG104G4IKJX9DX9KG560bARbPTX5BX7Cb8OXD",
  "LM8bQGXBMON3PSQGeWG303Ec2P4IKJX9KG560bPTc3SXDLX5BM8XBMONX7C3347EG300E4Ic2PbPTc3SKJX9KG",
  "560X5BX7CXDLM8XBMON237EY0204Jc2Pc4Q4IKJX9KG560bARbPTc3SXDLX5BM8XBMONX7CcKFbQGcQD2O3JcW",
  "X022K4eT0eV9eU74I13401014eT0eV9eU74I0400025eT0eV9eU74If8305000354IfMCKJX9DX9K0500008fO",
  "0fQ9fP7fMC4IKJX9DX9K13801019fO0fQ9fP7fMC4IKJX9DX9KfT309000214I01000064IfMCK7KJX9DX9K14",
  "60107E4IfMCKJX9DX9KgF4gI3h85h98gR7hA0h7Fh6Gh5O0EY0002D4IfMCKJX9DX9KgF4gI3h85h98gR7hA0h",
  "7Fh6G0DY000514I01000114I01000324IiR30200024kJ0kL9kK74I13401014kJ0kL9kK74I0400025kJ0kL9",
  "kK74IkU305000XDXB2350B23A1123B27223A743943250411031104110311X62311023112224B7231102311",
  "XC23A1223B214394325P223B8239402311423114223B4231124110311041103114812038215Z/////V375H",
  "2364663361103418833637112034242259D222AXN23142224B82314V221B9234548205312110381XI22053",
  "230702270O23079227002270X22318S2291ZN2307322701nG6aecXaWaYyyWWWiWWWWbcWfncaWWWWxZjwuca",
  "WZxWWufWWkulyXYXmmfmYaZWoWYWWWWcuWikWWWZiWWWuXuWWkaWymnuiWWZWuXeXsXnvsXnuWWxWYaZWoWYWX",
  "sWWWiWyWyXWyuvrgqvvwqXeD0mYWaXWWWWWWWWWWWWWWWWWWWWeeeeWWWWWWmaeWWWWWXWWWWWaWmWWWeeXWYW",
  "mWWWWWWWXXWWWYWWmWmXWWWmWWWWWWWXYWWWWWWWWWWWWWWWWWWWeXWYWmWXWWeWeWmWWWWWWWWWWWWWWWWW00",
  "eXWYWmeWWWWWWWWWWWWeXYaeeaaaaWWWWWWeYaWWXXYWomWmWYWeXWWaaWmXWeaWWaWWWmmmnWXWWemfWoYafW",
  "XYXXaWWneaeXWWWWYYWWYYYegWWaWmXWeaWmWaeamfXYWaeXWYWWXYYWXWYG0YWWWWWWWWWWWWWXWWWWWWWWWW",
  "WWXWWWWWWWWfWWWWWWWeWWWWWmWWmWWXWWWWWWWWWeWWYWWWWaWWWWWeWWdauiWWuaWWWWeWWWYWWeYWWeWWWW",
  "WWXWWWWWWYWWWWWaWkXciWWWWWWWeWWW00//dz/x+/l////yW+Xdxa/lzxtllpppp/////llxt//zzx+e/+//v",
  "/lz//tp+/z/lt//t//++++y/y//c/b+hxpb/yxyzt/+zltlz////xx//xxulZ//p+/z/lt+l/plo/bzx/tWy/x",
  "//zxx/z/wV000C6A360BC"]
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_update_smooth", [i64, i64], []), 96)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : x64Isa.Hints := _decH #[
  "XO41171C0E0C1G101F150144040E030E22030E2B030E2C06014404040E030E31030E22030E0E030E2D030E",
  "210007091103030E2634040E131E90000000174I5OI0GGA7M5KF1B701008A74IECI0GG5OM5KF2B38020624",
  "I5O1D2010184I5OXDCI0GGA7M5KF2D38020A00000014YG0YI9YH74I13401014YG0YI9YH74I0400025YG0YI",
  "9YH74IYR3050003J2314YU2307022700emiYeWeWmZWWWuXuWcWaWuWuWiYrYJ0XWaWeYWWaYWYWmXWXWWXWmW",
  "mXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeWYWWWeWWWaWWW00Z+lx/tz+/xy/ytb+h",
  "+h/s/d/b+h/l/lN00025A360B"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208)]

@[expose] def hint_kissat_analyze_reason_side_literals : x64Isa.Hints := _decH #[
  "aG311G170E071F1D181513140144040E030E22030E29030E2706014404040E030E31030E22030E0E030E29",
  "030E22211301032113030221033I39010E121E09030E032104064303030E2311110303030E31220E044304",
  "1637060704063I26043404040E030E31030E22030E0E030E0B430E000E0406030E2113031E1423030E0E13",
  "0E21130E04032103030E2634040E131EN0000000184CHDFF9GL5J8NPPU198010099G4CD7HDFFL5J8NPPU29",
  "3902068FF9GHD4CNPJ8L5PU198010194CXG7HDFF9GL5J8NPPU2939020B4FF9GHD4C0400009NP9GJ8YGO4CH",
  "DFFL5PU0900009FF9GHD4CNPJ8YGOL5PU0900029NP9GJ8YGO4CHDFFL5PU0900009NP9GJ8YGO4CHDFFL5PU0",
  "9000664CYGOFF9GHDZJ9060000BNP9GJ8YGO4CZJ9ZMJHDFFL5PU240B0202DNP9GJ8YGO4CZJ9ZMJZT0HDFFZ",
  "S4L5PU13D0111CNP9GJ8YGO4CZJ9ZMJHDFFL5PUZT00C0000DNP9GJ8YGO4CZJ9ZMJZT0HDFFL5PUa730DaW00",
  "09ENP9GJ8YGO4CZJ9ZMJZT0b37HDFFL5bBIPU13Ee011D4FF9GHD4C0400014FF9GHD4C04000064CYG7YGOFF",
  "9GHD13601044FF9GHD4C0400014FF9GHD4C13401014FF9GHD4C0400025FF9GHD4CdO3050007020A7M43023",
  "31Z02314X92327K2321C2253XE22701hM51emiamXaYXmaWiWemiWWWjmWWcWkWXufiWdYZiWikWYXmcWcWWWW",
  "zvmmiWmieXmWWiWyWZWYWiWiWcXgrYJ0XWaWmaaWWaYWmWWWXYYaaWWmaWeWeWXWXXWeWWfXWmemaWWmWWWWWW",
  "WXWaXWXWXWeWmWmWWmeWeWmWWWWW00mYWeYYWWYXWgWYWWnXYYWWfYeamamWmWmmaWWammeaeYWaeWYegWWaWm",
  "YWnWmWoamfWfWYeaWamfWaWWW40aWWWWmWWWWaWWWWWWWWmWWWWYWWyXWiZWWaWWYWWWmYWWWWWWiuWWWWWWWW",
  "mWWWWaWXWWWaWWWYWWWW00X+lx/lxx+lxz/h/x/+zzvv//bvlo/o/+/+k/p//s+/ltlx/tk/xlh/xt+/x+z+l+",
  "ho/b/b/xlp/o/b/t//lN00046A360BC"]
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_analyze_core : x64Isa.Hints := _decH #[
  "ZD2D1F131505C11G1202021212020212121302211401042117190204090204070909090I07040706040I06",
  "0904020904072E0I0003010904030006570737010I0904030E2222210210190I1103030E2637070E141E12",
  "31130E11090304070702031311120203040E040633130E22G00130010054C8FAUD56D1G5010834C6D8F030",
  "00444C6D8FXC304000214C1G1010044CYT06D8F39434032224CZGG0200011ZJG0100022ZJG4C0200015ZR0",
  "ZUIZT9ZJG4C14501015ZR0ZUIZT9ZJG4C0500026ZR0ZUIZT9ZJG4Ca740600026SG4C8FAUD56D0600016SG4",
  "CD58FAU6D0600016SG4CD58FAU6D0600016SG4C8FAUD56D060004020A7L2301ZS2031ZF22201a451umWWek",
  "WWYYaWYYXieYaZWoWYgWcaXWWyuWWWXmWWWWquXcammWeWX//oL0YWYWWWWXWeWWWWWWWeXWYWWWWWWWWaWWWW",
  "WWWWWWWWWWWWWWaWWWWWWW00XWXWWWemqaWWWeYWmaWmXWeaWYeeYYWWWmWWWWWWWWXWaenXYqoqYWWW00caWW",
  "WWaWWWWWWWXWWWWWWWWWWaieWWWWWWWaWWWWWWWWWWWWWWW00lz/z///c+dt+/tlx+/p+/z/lt/xllxvZ/+//m",
  "Zua/ipz/tkzzucudx///V00015A360B"]
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 408),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 584),
   (("kissat_shrink_and_minimize_impl", [i64], []), 496),
   (("kissat_analyze_reason_side_literals", [i64], []), 128),
   (("kissat_update_smooth", [i64, i64], []), 96),
   (("kissat_learn_clause", [i64, i64], [i64]), 1240),
   (("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 272),
   (("kissat_analyze_failed_literal", [i64], [i64]), 392)]

@[expose] def hint_kissat_analyze : x64Isa.Hints := _decH #[
  "232221001300101A23070XJ000Y4000/xN00010"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1304),
   (("kissat_decision_rate_update", [i64], []), 80)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_failed_literal,
    hint_kissat_restore_bump_analyzed_mode, hint_kissat_analyze_reason_side_literals,
    hint_kissat_analyze_core, hint_kissat_analyze]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_update_smooth", [i64, i64], []), 96),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32),
   (("kissat_one_literal_on_conflict_level", [i64], [i64]), 408),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 584),
   (("kissat_shrink_and_minimize_impl", [i64], []), 496),
   (("kissat_learn_clause", [i64, i64], [i64]), 1240),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("kissat_decision_rate_update", [i64], []), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
