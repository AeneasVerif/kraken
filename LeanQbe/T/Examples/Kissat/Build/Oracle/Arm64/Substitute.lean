module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X3))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.slot 1 .w64), (.slot 0 .w64), (.slot 2 .w64),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt)]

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

@[expose] def hint_kissat_tarjan_pop_scc : armIsa.Hints := _decH #[
  "XA501112131415260728090A0B2C2D094A4A380B0607091A0E07090A080F07092A0A070907090D0A0F3D0D",
  "4094GH4J57HF3B1D2905D2IJ9e8220A4GH4J57HF3B1D2905D6J2IAAu82222UI4G1C20100BUI4GVJH4J5X3D",
  "7HF3B1D2902C7BZ4201020010XXoWWWcWWWeWZozmiWiXgL0mmWeWmWmWWWWWWWmW00meeWamfWfeWWXWaWeW0",
  "0mWWWYWWWWWWmamWWaWW00//+/dd/o/b/al//z/n/l/V00000"]
@[expose] def ext_kissat_tarjan_pop_scc : List (SigEntry × Nat) := []

@[expose] def hint_kissat_determine_representatives : armIsa.Hints := _decH #[
  "bJ2I0I1A171H1D1412151K18060L0F0D080E0J0E0D0E010L010D0L0D0D0L0D180D3D383J080L19560D0B4D",
  "0B0D2D160M0D1828080D380B0321081J300000380F381J060N0C0O0P0Q0R0S260028090J0B2D094848310B",
  "060009180E000908010F000928080009000908010F28081606063D3J0F0J00281B0J080809060J3J16062J",
  "0B183J0F06060T1J2J0J3D060J061U090D0B060G0L380B0D0J080J00210B0030210B0030210B003D080L19",
  "0G380B0D3D090G4JJ001G00100BDHB79A4G7IFVJ2H4PX0NKL51JB0100BDHB79A4G7IFVJ2H4PX0NKL51JB01",
  "0B59ADHB74G7I050000B4GFVDHB7J2H4PX07INKL59A2TUB0212C4GFVDHB7J2H4PX07INKL59AY9U1TC0112E",
  "4GFVDHB7J2H4PX07IY9UNKYKML59AYSX13TX2DEfW0313OYTTZ234GFVDHB7J2H4PX07IY9UNKYKML59AYUX2a",
  "0Ra1SYSX1ZRNZVQZTOZUPZSC2X3JOuaW1220PYTTZ234GFVDHB7J2H4PX07IY9UNKYKML59AYUX2a0Ra1SYSX1",
  "ZRNZVQZTOZUPZSCZ512DJPmuaW1222IYTTZ234GFVDHB7J2H4PX07IY9UNKYKML59AYSX1YUX2aCX31DIXaW11",
  "00QYTTZ234GFVDHB7J2H4PX07IY9UNKYKML59AYUX2aCX3aDJa0Ra1SYSX1ZRNZVQZTOZUPZSC2D0QZaaW120U",
  "59A4G7IDHB71D5010059A4G7IDHB71D5010059A4G7IDHB71D5010269A4G7IdVDDHB706000189A4G7IdVDe7",
  "JDHe68B708000189A4G7IdVDe7JDHe68B708000189A4G7IdVDe7JDHe68B708000369A4G7If9DDHB7060007",
  "M4302313YT2220E220142323Z52232YC2240X422515iB6E6E6E6O6rmYuXmWYuXouXouXmWXmWWWWWsZaWWde",
  "uYyWWhWZtWWWWuWWWcWWWeWZozmWZWWWtZnwiWXoWbmiWkqWberYqWWWWWWWWrgr90XWWeXYWWeWWeWWeWWeWW",
  "emmeWWWaaWWXWWeWWWmWeemWWWmmWeWmWmWWWWWWaWWWWWWWmWWWmYWXWYWWWWWWWYYYaefaWWW00mWaWnWWaW",
  "WaWWaWWaXYaeeaWWWYYmYWqWbWmWeWaaeWWmeeWamfWfeWWXXWYWYWeWWWeWWWeXWemXYWWWWWXXXXYaaoWWW0",
  "0mWmWWmWWmWWmWWmWWWWWWXWWWZWWWkWWXuXpWWWWeWWWYWWWWWWmamWXWWWXXneWWWmWWuWWWWXWWWWWWWWWW",
  "WWWWWW00l/+l/t+y//t//t//t//tyxtdlp///xw/x+t/qk//l/ttl/+/dd/o/b/al//zylx/x/l///l///lz/k",
  "/zv/////+++avpoh///V0003B6789ABCDEFG"]
@[expose] def ext_kissat_determine_representatives : List (SigEntry × Nat) := []

@[expose] def hint_kissat_substitute_eliminate_vars : armIsa.Hints := _decH #[
  "Y83U063D1O091B1G061X21U1O663A160G0G3A06070H080E0G300H0H0J010I0J090H3H0B2X4110908090820",
  "0031010A0H0H070A0807090H3H0B2X4180H0J090J090J2G0G38080G0G0G0D099001G0010014M01000034M5",
  "X27U1O3010544MMX2OUQO1D4010154MMX2OUQOX2D05000374MMX2OUQOX2DX9GXDA07Z0000B4MMX2OUQOX2D",
  "X9GXDAXF7XQJXN0XH81HBx010654MMX2OUQOX2D05000074MMX2OUQOX2DYQ7X9G1A7Z01030409307Hb82303",
  "322300kZWWZXuWWWdXmWcZmWXuWZmhX/gnWWc10YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWnW00XWWWWWamaa",
  "WmWWWWYeeeXWWWmeWmYWWaeeW40cXYWWWyWWWZWnWWXuWWuWXqXWWWWWWY00Zy/////o/tt+/////vlllz//+d",
  "l+/x//tld/N000146789"]
@[expose] def ext_kissat_substitute_eliminate_vars : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_substitute_binaries : armIsa.Hints := _decH #[
  "aA2G061P0P1Q1R1M1O1N1U261C0C0C0I0I37070B20070G05096A0G1B0H0H092J1B0H1J0J1B0F0D060D0J0J",
  "280H0F0A060A0D060J091A0A1B090A0A3X239097G080D093F0G0L3A160A5A160A5A160A5A160A2D0A0L093",
  "G160D090G2D09060L1H0H0J5J5J5H2A0H0L093G2A09090G0L1D0D7A0H0L093A090G0G0G070G063D1A0B1B0",
  "B0G060T091T090K090K09N001G001018APCQERGMIO4X3MUKN1K80102CVIIOGMX97MU4X3TCERQKAPCQKN3X2",
  "18C0300EVIX97GMCQAPIO4X3QKXB5MUTCERX80KN4X21D8EaW0402KXDX2XE1XKGVIX97GMCQAPIO4X3QKXB5M",
  "UTCERX80KNXG8XJAXNH1JKvWW0111FXKGVIX97GMCQAPIO4X3QKXB5MUTCERX80KN3X218FeW0300KXE1XG8XK",
  "GVIX97GMCQAPIO4X3QKXB5XDX2XTJMUX80KNTCERXNH0KneW0006JXE1XG8XKGVIX97GMCQAPIO4X3QKXB5MUT",
  "CERX80KNXDX2XTJ0JfWW0008FZL8X97ZJX2IOMU4X3ZK1TCERQKVIGMAPCQKN0F0000FZJX2ZL8IOGMX97MU4X",
  "3ZK1TCERQKVIAPCQKN1DF0100FIOGMZJX2ZL8X97MU4X3ZK1TCERQKVIAPCQKN1DF0102GIOGMZJX2ZL8X97MU",
  "4X3ZK1TCERQKVIAPCQKNZPD0G0001GIOGMZJX2ZL8X97MU4X3ZK1TCERQKVIAPCQKNZPD0G0001GIOGMZJX2ZL",
  "8X97MU4X3ZK1TCERQKVIAPCQKNZPD0G0001GIOGMZJX2ZL8X97MU4X3ZK1TCERQKVIAPCQKNZPD0G0006FZL84",
  "X3ZJX2ZK1X97TCERQKVIGMAPCQMUKNIO0F0000FZL8X97ZJX2IOMU4X3ZK1TCERQKVIGMAPCQKN1AF0100FZL8",
  "X97ZJX2IOMU4X3ZK1TCERQKVIGMAPCQKN1AF0105F4X3APCQERQKZJX2MUKNGMIOZK1X97ZL8TCVI0F0000F4X",
  "3ZJX2ZK1X97ZL8TCERQKVIGMAPCQMUKNIO1AF0100F4X3ZJX2ZK1X97ZL8TCERQKVIGMAPCQMUKNIO1AF01069",
  "APCQERGMIO4X3MUKNQK090000AAPCQERQKZJX24X3MUKNGMIO1TA0101020BH3YM6X46cO6sWWWcWXgreWWXsW",
  "XtjxkuWWZWYuWZXkibvmtcYuWWZzmWhWXaWWWWuWWamXmYiWidWXrgqH0eYYaWeWWWWWYWaWWWWWemWaWWWWWW",
  "WnWYWWmWaWWmWYWWeWYaWWaeWXaXYWnWWXYWYeaWWWWWWWWWW00aXXWWaooWaWXWYmWWWYaeWYmWWWWWYemXaW",
  "gWYWWeWXWWaWnYWWYaWWoWnWemWWneXWYaWeXWWYWWW40emYWeWWXXWWoWepavcfWWXWWeXXWaaWmmYYWeeWXi",
  "mWWWWWWWWeeWWWWWmWaWaZYWWWW00dpyy//oux/t/y/ul///vtd/ul/////vklyt/X/x//l/z//t+juZzxt/+x",
  "+y/k//+zlz/xt/lz//x///N0000B6789ABCDEFG"]
@[expose] def ext_kissat_substitute_binaries : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_substitute_clauses : armIsa.Hints := _decH #[
  "ZH2G061X31M1O1U0U2D0621010I380G0H0G0A0F273G0G0A0F160X2092G061A092G06190G0G0X20X20X21X2",
  "160F1H2G0G092D064A0A090D0927060D090J5D3D072706270B0A093H0A092J0A060L06472737273727372D",
  "070L09472D090F094B0I080J3I0D0D080D0B1B2D1B2D3A1B0B0G060D0F1D0FH001G001015BMGU9X34TDO2D",
  "0502005BMGU9X34TDO1X2501019BMGU9X34TO1M0T8DOPI1X29g0113ABMGU9X34TO1M0T8DOPILD1AAg0100B",
  "BMGUO19X3M0T8PILDVH4TDO1GBZ0106A9X3T8O1PIM0DO4TY4X2BMGU0AA000B9X3T8O1PIM0DOBMY4X2GUY9H",
  "4T1DBA116A9X3T8O1PIM0DO4TY4X2BMGU2GHAA220B9X3T8O1PIM0DO4TY4X2BMGUZ2J2AHBA234DY4X2BMGU9",
  "X34TO1M0ZVHZUGT8PIDOa0J0DXq0000E9X3a0JT8O1PIM0ZVHZUGDOa1A4TY4X2BMGU1DEYK110E9X3a0JT8O1",
  "PIM0ZVHZUGDOa1A4TY4X2BMGU1DEYK1166Y4X2BMGU9X34TDO060000CY4X2BMGU9X34TDOO1M0ZVHZUGT8PI0",
  "CZe0004AY4X2BMGU9X34TDOO1M0ZVHZUG0Ae000294TY4X2BMGU9X3DOO1M0ZVH09e0003020AHeH631532430",
  "I262512422I01Y751diWcWeWWdWbuWWxmWjvtcyxmWWWkWZZdkWWuWkXmjXWWWuWiWmkuXuWvgH0aXWWWWWXWa",
  "WWWWWmXWeWXWWWWWWWWXWeWaWWWWWWWWWWaWWWWaYWXWWWWWWWWW00YWmXbWWmWeXWWWWeWqaWWqWWWWWWWqma",
  "WYeeWWWoWoWaYWgWWYXXWnaWYWWYWW40ZaWYWWYWZuWuWWfmYaypokfmWWWcWXXZcWWeWcWmaWWYWeWaWXceWv",
  "WWW00Zx+/zn/+//lz////l+dp/+Z//////+Y/p/vll//+e+h/nx/h/vxyz+zmkv//x//N000366789AB"]
@[expose] def ext_kissat_substitute_clauses : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192)]

@[expose] def hint_kissat_substitute : armIsa.Hints := _decH #[
  "R2G061G0B1G063G0B0G0B0U1G061B0G0B1G061G061B0B0G061B0X20F5001G0010014O010003000000014O1",
  "X21010424OGX20200020206HR207H0ZYa10aWWWmeXaWnWWW80YfbaYWemmemem4000X//vjntx/k+/k/k/N00",
  "0046789"]
@[expose] def ext_kissat_substitute : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_determine_representatives", [i64], [i64]), 128),
   (("kissat_substitute_eliminate_vars", [i64, i64], [.bool]), 912),
   (("kissat_substitute_binaries", [i64], [.bool]), 288),
   (("kissat_substitute_clauses", [i64], [.bool]), 272),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_search_propagate", [i64], [i64]), 864)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_tarjan_pop_scc,
    hint_kissat_determine_representatives, hint_kissat_substitute_eliminate_vars,
    hint_kissat_substitute_binaries, hint_kissat_substitute_clauses, hint_kissat_substitute]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute
