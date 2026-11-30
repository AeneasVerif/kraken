module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r13, Reg64.rax, Reg64.r12, Reg64.rcx, Reg64.rsi, Reg64.rdx, Reg64.rbp, Reg64.rdi,
  Reg64.r8, Reg64.r9, Reg64.rbx, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r8), (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rcx),
  (.gpr Reg64.r14), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r15), (.gpr Reg64.rsi),
  (.flag CondCode.le), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.r13), (.gpr Reg64.rbp),
  (.flag CondCode.c), (.gpr Reg64.r12), (.flag CondCode.l), (.gpr Reg64.rdi), (.slot 2 .w64),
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
  "e62021021313040504061718193A31211B1C1D1314322E0E032F3G0G030F0E0E0123330203030631040F22",
  "040F070F03040F43040F0007091103030F2633030F141F2324020203040306040631220781220743337209",
  "27040406212202030F2G3433021103071F3G0F0G070F030D243401030F0204040631030F22030F070F0903",
  "0F49030F03020707063122090F034352042007091103030F2634040F131F162C1007091134040F131F7133",
  "3H02040F07071619060921000E0G0508000B6109010912210909A907440F040F040F040F12221302211401",
  "0421171902040902040709090900070407060400060904020904072F000B03010904037007091103030F26",
  "34040F131FX1001300106C4IKJX9DX9KG560XDLX5BM8XBMONX7C2O4CG203E4IKJX9DX9KG560XDLX5BM8XBM",
  "ONX7CXTGY2E2O4EaWG20A4Z60Z89Z774I14401014Z60Z89Z774I0400025Z60Z89Z774IZH4050006E4IKJX9",
  "DX9KG560XDLX5BM8XBMO9X7Ca44a7413EaWG10454IKJX9KG5602PQ5820014I01000054IKJX9KG5601C5810",
  "0C4IKJX9DX9KG560X5BX7CXDLM8XBMON5OGR3SCG501G4IKJX9DX9KG560bARX5BX7Cb8OXDLM8XBMONb9GbCS",
  "2TEGG220G4IKJX9DX9KG560bARX5BX7Cb8OXDLM8XBMONb9GbCS13GG104G4IKJX9DX9KG560bARbPTX5BX7Cb",
  "8OXDLM8bQEXBMON3PSQGeWG303Ec2P4IKJX9KG560bPTc3SXDLX5BM8XBMONX7C3347EG300E4Ic2PbPTc3SKJ",
  "X9KG560X5BX7CXDLM8XBMON237EY0204Jc2Pc4Q4IKJX9KG560bARbPTc3SXDLX5BM8XBMONX7CcKGbQEcQD2O",
  "3JcWX020K4eT0eV9eU74I13401014eT0eV9eU74I0400025eT0eV9eU74If8305000354IfMCKJX9DX9K05000",
  "08fO0fQ9fP7fMC4IKJX9DX9K13801019fO0fQ9fP7fMC4IKJX9DX9KfT309000214I01000064IfMCK7KJX9DX",
  "9K1460107E4IfMCKJX9DX9KgF4gI3h85h98gR7hA0h7Gh6Eh5O0EY0002D4IfMCKJX9DX9KgF4gI3h85h98gR7",
  "hA0h7Gh6E0DY000514I01000114I01000324IiR30200024kJ0kL9kK74I13401014kJ0kL9kK74I0400025kJ",
  "0kL9kK74IkU305000XCXB2350D23A17222A763B33943250411031104110311X62311023112224B72311023",
  "11XC23A1223B314394325P226B8239402311423114226B4231124110311041103114813038315Z/////V37",
  "5H2364663321103418833237113034342259D223AXN23142224B82314V221B9234548205313110381XI220",
  "53230702270O23079227002270X22318S2291ZN2307322700aecXaWaYyyWWWiWWWWbcWfncaWWWWxZjwucaW",
  "ZxWWufWWkulyXYXmmfmYaZWoWYWWWWcuWikWWWZiWWWuXuWWkWWymnuiWWZWuXeXsXnvsXnuWWxWYaZWoWYWXs",
  "WWWiWyWyWWyuvrgqvvwqXeD0mYWaXWWWWWWWWWWWWWWWWWWWWeeeeWWWWWWmaeWWWWWXWWWWWaWmWWWeeXWYWm",
  "WWWWWWWXXWWWYWWmWmXWWWmWWWWWWWXYWWWWWWWWWWWWWWWWWWWeXWYWmWXWWeWeWmWWWWWWWWWWWWWWWWW00e",
  "XWYWmeWWWWWWWWWWWWeXYaeeaaaaWWWWWWeYaWWXXYWomWmWYWeXWWaaWmXWeaWWaWWWmmmnWXWWemfWoYafWX",
  "YXXaWWneaeXWWWWYYWWYYYegWWaWmXWeaWmWaeamfXYWaeXWYWWXYYWXWYG0YWWWWWWWWWWWWWXWWWWWWWWWWW",
  "WXWWWWWWWWfWWWWWWWeWWWWWmWWmWWXWWWWWWWWWeWWYWWWWaWWWWWeWWdauiWWuaWWWWeWWWYWWeYWWeWWWWW",
  "WXWWWWWWYWWWWWaWkXciWWWWWWWeWWW00//dz/x+/l////yW+Xdxa/lzxtllpppp/////llxt//zzx+e/+//v/",
  "lz//tp+/z/lt//t//++++y/y//c/b+hxpb/yxyzt/+zltlz////xx//xxulZ//p+/z/lt+l/plo/bzx/tWy/x/",
  "/zxx/z/wV000C6A620BC"]
@[expose] def ext_kissat_analyze_failed_literal : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_update_smooth", [i64, i64], []), 96)]

@[expose] def hint_kissat_restore_bump_analyzed_mode : x64Isa.Hints := _decH #[
  "XO41171C0F0C1E101G150144040F030F22030F2B030F2C06014404040F030F31030F22030F0F030F2D030F",
  "210007091103030F2634040F131F90000000174I5OI0GEA7M5KG1B701008A74IECI0GE5OM5KG2B38020624",
  "I5O1D2010184I5OXDCI0GEA7M5KG2D38020A00000014YG0YI9YH74I13401014YG0YI9YH74I0400025YG0YI",
  "9YH74IYR3050003J2314YU2307022700emiYeWeWmZWWWuXuWcWaWuWuWiYrYJ0XWaWeYWWaYWYWmXWXWWXWmW",
  "mXWWWWW00mYWaXWmYXWXafWoWoWameWfWoWeWW40aWWWWWWXWWWWWeWYWWWeWWWaWWW00Z+lx/tz+/xy/ytb+h",
  "+h/s/d/b+h/l/lN00025A620B"]
@[expose] def ext_kissat_restore_bump_analyzed_mode : List (SigEntry × Nat) :=
  [(("kissat_bump_analyzed", [i64, .bool], []), 208)]

@[expose] def hint_kissat_analyze_reason_side_literals : x64Isa.Hints := _decH #[
  "aF311E170F071G1D101813140144040F030F22030F29030F2706014404040F030F31030F22030F0F030F29",
  "030F22211301032113030221033539010F121F09030F033F04062303030F2311110303030F31220F044103",
  "04163706070406230I26043404040F030F31030F22030F0F030F0B430F05030F2113031F1423030F0F130F",
  "21130F04032103030F2634040F131FN0000000194CHDFG9EL8J0JUNQPJ1990100A9E4CD7HDFGL8J0JUNQPJ",
  "293A02069FG9EHD4CNQJ0JUL8PJ1990101A4CXG7HDFG9EL8J0JUNQPJ293A020B4FG9EHD4C040000ANQ9EJ0",
  "JU4CHDFGL8PJYGO0A0000AFG9EHD4CNQJ0JUL8PJYGO0A00029NQ9EJU4CHDFGL8PJYGO0900009NQ9EJU4CHD",
  "FGL8PJYGO090006DNQ9EJ0JUZJ94CZM3ZMPHDFGL8PJYGO15D010064CYGOFG9EHDZJ9060002E4CHDFG9EL8N",
  "QJ0JUYGOZJ9ZMPZP5ZR4PJ13E0101DNQ9EJ0JUZJ94CZMPHDFGL8PJYGOZP50D0000ENQ9EJ0JUZJ94CZMPZP5",
  "HDFGL8PJYGOa630E000AFNQ9EJ0JUZJ94CZMPZP5b37HDFGL8bBIYGOPJ13Fe010B4FG9EHD4C0400014FG9EH",
  "D4C04000064CYG7YGOFG9EHD13601044FG9EHD4C0400014FG9EHD4C13401014FG9EHD4C0400025FG9EHD4C",
  "dL3050008020A7F230864323341Z0231422280XM4331280H2254XH22721hI51nWufWYeaZWeWuWnWuWZiWWX",
  "mZmWkYZWXumZiWikWYXmcWcWWWWzvmmiWmieXmWWiWyWZWYWiWiWcXgrYJ0YWeXWeeWWeaXWWWWYaXWWaXWYWY",
  "WWeWeeYXWWfXWmemaWnWWWWWWWWXWaXWXWXWeWmWmWWmeWeWmWWWWW00XWaWmaaWWaYWqWaWXYWmWYeoXaXaWa",
  "WaaXWmWammeaeYWemWYegWWaWmYWnWmWoamfWfWYeaWamfWaWWW40eWWWXWWWWWeWWWWWWaWWWWWmWdWeZWuWW",
  "aWWYWWWmYWWWWWWiuWWWWWWWWmWWWWaWXWWWaWWWYWWWW00Zy/t+/tty/tx+t/t/zx+l/vkhytyt/t/pty+//s",
  "+/ltlx/k+/xlh/xt+/x+z+l+ho/b/b/xlp/o/b/t//lN00056A620BC"]
@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_analyze_core : x64Isa.Hints := _decH #[
  "ZD2D1G131505C11E1202021212020212121302211401042117190204090204070909090I07040706040I06",
  "0904020904072F0I0003010904030006570737010I0904030F2222210210190I1103030F2637070F141F12",
  "31130F11090304070702031311120203040F040633130F22G00130010054C8GAUD56D1E5010834C6D8G030",
  "00444C6D8GXC304000214C1E1010044CYT06D8G39434030224CZGE0200011ZJE0100022ZJE4C0200015ZR0",
  "ZUIZT9ZJE4C14501015ZR0ZUIZT9ZJE4C0500026ZR0ZUIZT9ZJE4Ca740600026SE4C8GAUD56D0600016SE4",
  "CD58GAU6D0600016SE4CD58GAU6D0600016SE4C8GAUD56D060004020A7L2301ZS2061ZF22301a451umWWek",
  "WWYYaWYYXieYaZWoWYgWcaXWWyuWWWXmWWWWquXcammWeWX//oL0YWYWWWWXWeWWWWWWWeXWYWWWWWWWWaWWWW",
  "WWWWWWWWWWWWWWaWWWWWWW00XWXWWWemqaWWWeYWmaWmXWeaWYeeYYWWWmWWWWWWWWXWaenXYqoqYWWW00caWW",
  "WWaWWWWWWWXWWWWWWWWWWaieWWWWWWWaWWWWWWWWWWWWWWW00lz/z///c+dt+/tlx+/p+/z/lt/xllxvZ/+//m",
  "Zua/ipz/tkzzucudx///V00015A620B"]
@[expose] def ext_kissat_analyze_core : List (SigEntry × Nat) :=
  [(("kissat_one_literal_on_conflict_level", [i64], [i64]), 408),
   (("kissat_deduce_first_uip_clause", [i64], [i64]), 584),
   (("kissat_shrink_and_minimize_impl", [i64], []), 496),
   (("kissat_analyze_reason_side_literals", [i64], []), 128),
   (("kissat_update_smooth", [i64, i64], []), 96),
   (("kissat_learn_clause", [i64, i64], [i64]), 1256),
   (("kissat_bump_analyzed", [i64, .bool], []), 208),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("kissat_restore_bump_analyzed_mode", [i64, .bool], []), 272),
   (("kissat_analyze_failed_literal", [i64], [i64]), 392)]

@[expose] def hint_kissat_analyze : x64Isa.Hints := _decH #[
  "232221001300101A23070XJ000Y4000/xN00010"]
@[expose] def ext_kissat_analyze : List (SigEntry × Nat) :=
  [(("kissat_analyze_core", [i64], [i64]), 1320),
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
   (("kissat_learn_clause", [i64, i64], [i64]), 1256),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 96),
   (("kissat_decision_rate_update", [i64], []), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
