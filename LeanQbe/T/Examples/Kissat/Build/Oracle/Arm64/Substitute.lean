module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X3))]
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
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 2 .w64), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.slot 1 .w64), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X26))),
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
  "bM21011A1H171K1L14121M1N060O0F0D080E0J0E0D0E000O000D0O0D0D0O0D180D3D383J080O19790D0B2D",
  "0B0J0D2D160J0P0D1828080D380B0J0Q2I0810080C0C0C0C0C380F3810060R050S0T0D080U260C2809000B",
  "2D0948483I0B060C09180E0C09080I0F0C0928080C090C09080I0F2808160606303I0F000C281B00080809",
  "0600301606200B18300F0606031020003D0600061J060G0O380B080J080J0I200B0I3I200B0I3I200B0I3D",
  "080O190G380B083D090G4JJ001G00100BD7BH9A4G71FKJ4HLPNNML21JB0100BD7BH9A4G71FKJ4HLPNNML21",
  "JB010BB4GFKD7BHJ4HLPN71NML29A23JB020059AD7BH4G71050002C4GFKD7BHJ4HLPN71NML29AY6J13C011",
  "2E4GFKD7BHJ4HLPN71Y6JNMYMPL29AYUV33X0DEfW0313OYV3Z5Q4GFKD7BHJ4HLPN71Y6JNMYMPL2Z0X0a3X1",
  "a4UYUVZURa2X2a0Sa1TZV59A2X30OiaW1220PYV3Z5Q4GFKD7BHJ4HLPN71Y6JNMYMPL2Z0X0a3X1a4UYUVZUR",
  "a2X2a0Sa1TZV59AZ8I2D0PmiaW1222IYV3Z5Q4GFKD7BHJ4HLPN71Y6JNMYMPL29AYUVZ0X0aFX31DIXaW1100",
  "QYV3Z5Q4GFKD7BHJ4HLPN71Y6JNMYMPL29AYUVZ0X0aFX3aG0a3X1a4UZURa2X2a0Sa1TZV52DCQYfaW120S59",
  "A4G71D7BH1D5010059A4G71D7BH1D5010059A4G71D7BH1D5010269A4G71dVDD7BH06000189A4G71dVDe7JD",
  "7e68BH08000189A4G71dVDe7JD7e68BH08000189A4G71dVDe7JD7e68BH08000369A4G71f9DD7BH060005aA",
  "2322X74313302XB2220I4242221L22410XhWbmZWWbmZbmZbmZWWZWWWWbmvWWXwcWtWWYuWzuWWWcWWWXmWWY",
  "WWytiWWuWWbuyWpWWceWhWiWkqWberYqWWWWWWWWrgr90YWWmYaWWmWWmWWmWWmWWaYWWWWXWWWeWYWWWaWYWW",
  "WWWaWWWWaWaWWWWWWXWWWWWWWWWWWWWWXYWYWWWWWWWYYYaefaWWW00XWWeXYWWeWWeWWeWWeYaYXWWWWmqWmb",
  "WXeaWYWXXYWWaYYWXaYeYgWWWeeWmWmYWWWXWWWWmXWnWXYWWWWWXXXXYaaoWWW00XWXWWXWWXWWXWWXWWWWWW",
  "eWWWuWWZmWWkWiuWWWYWWWWmWWWWWaXaWWeWWWeigWWWYWWXmWWWWXWWWWWWWWWWWWWWWW00//y//lzv//l//l",
  "//l//lvtxy///++t+/r/zZt/x/zzx//tvv/ytvlvZ///lZ+/+/x///z///+/z+z/zv/////+++avpoh///V000",
  "3B56789ABCDEF"]
@[expose] def ext_kissat_determine_representatives : List (SigEntry × Nat) := []

@[expose] def hint_kissat_substitute_eliminate_vars : armIsa.Hints := _decH #[
  "Y83X0063D1Q091B1G061S1X01Q663A160G0G3A06070H080E0G300H0H0J010I0J090H3H0B2X411090809082",
  "00031010A0H0H070A0807090H3H0B2X4180H0J090J090J2G0G38080G0G0G0D099001G0010014P01000034P",
  "5S7X01Q3010544PMSOX0QQ1D4010154PMSOX0QQX2D05000374PMSOX0QQX2DX9GXDA07Z0000B4PMSOX0QQX2",
  "DX9GXDAXF7XQJXN0XH81HBx010654PMSOX0QQX2D05000074PMSOX0QQX2DYQ7X9G1A7Z01030408206Gb8230",
  "2322200kZWWZXuWWWdXmWcZmWXuWZmhX/gnWWc10YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWnW00XWWWWWama",
  "aWmWWWWYeeeXWWWmeWmYWWaeeW40cXYWWWyWWWZWnWWXuWWuWXqXWWWWWWY00Zy/////o/tt+/////vlllz//+",
  "dl+/x//tld/N000145678"]
@[expose] def ext_kissat_substitute_eliminate_vars : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_substitute_binaries : armIsa.Hints := _decH #[
  "aA2G061X30X31K1R1P1Q1T1X0261C0C0C0I0I37070B20070G05096A0G1B0H0H092J1B0H1J0J1B0F0D060D0",
  "J0J280H0F0A060A0D060J091A0A1B090A0A3S39097G080D093F0G0O3A160A5A160A5A160A5A160A2D0A0O0",
  "93G160D090G2D09060O1H0H0J5J5J5H2A0H0O093G2A09090G0O1D0D7A0H0O093A090G0G0G070G063D1A0B1",
  "B0B0G060U091U090M090M09N001G001018AX3CKERGPIQ4NMX0KT1M80102CVIIQGPX97MX04NTCERQMAX3CKK",
  "T3S18C0300EVIX97GPCKAX3IQ4NQMXB5MX0TCERX80KT4S1D8EaW0402KXDSXE1XKGVIX97GPCKAX3IQ4NQMXB",
  "5MX0TCERX80KTXG8XJAXNH1JKvWW0111FXKGVIX97GPCKAX3IQ4NQMXB5MX0TCERX80KT3S18FeW0300KXE1XG",
  "8XKGVIX97GPCKAX3IQ4NQMXB5XDSXTJMX0X80KTTCERXNH0KneW0006JXE1XG8XKGVIX97GPCKAX3IQ4NQMXB5",
  "MX0TCERX80KTXDSXTJ0JfWW0008FZL8X97ZJSIQMX04NZK1TCERQMVIGPAX3CKKT0F0000FZJSZL8IQGPX97MX",
  "04NZK1TCERQMVIAX3CKKT1DF0100FIQGPZJSZL8X97MX04NZK1TCERQMVIAX3CKKT1DF0102GIQGPZJSZL8X97",
  "MX04NZK1TCERQMVIAX3CKKTZPD0G0001GIQGPZJSZL8X97MX04NZK1TCERQMVIAX3CKKTZPD0G0001GIQGPZJS",
  "ZL8X97MX04NZK1TCERQMVIAX3CKKTZPD0G0001GIQGPZJSZL8X97MX04NZK1TCERQMVIAX3CKKTZPD0G0006FZ",
  "L84NZJSZK1X97TCERQMVIGPAX3CKMX0KTIQ0F0000FZL8X97ZJSIQMX04NZK1TCERQMVIGPAX3CKKT1AF0100F",
  "ZL8X97ZJSIQMX04NZK1TCERQMVIGPAX3CKKT1AF0105F4NAX3CKERQMZJSMX0KTGPIQZK1X97ZL8TCVI0F0000",
  "F4NZJSZK1X97ZL8TCERQMVIGPAX3CKMX0KTIQ1AF0100F4NZJSZK1X97ZL8TCERQMVIGPAX3CKMX0KTIQ1AF01",
  "069AX3CKERGPIQ4NMX0KTQM090000AAX3CKERQMZJS4NMX0KTGPIQ1UA0101020AG0sWWWcWXgreWWXsWXtjxk",
  "uWWZWYuWZXkibvmtcYuWWZzmWhWXaWWWWuWWamXmYiWidWXrgqH0eYYaWeWWWWWYWaWWWWWemWaWWWWWWWnWYW",
  "WmWaWWmWYWWeWYaWWaeWXaXYWnWWXYWYeaWWWWWWWWWW00aXXWWaooWaWXWYmWWWYaeWYmWWWWWYemXaWgWYWW",
  "eWXWWaWnYWWYaWWoWnWemWWneXWYaWeXWWYWWW40emYWeWWXXWWoWepavcfWWXWWeXXWaaWmmYYWeeWXimWWWW",
  "WWWWeeWWWWWmWaWaZYWWWW00dpyy//oux/t/y/ul///vtd/ul/////vklyt/X/x//l/z//t+juZzxt/+x+y/k/",
  "/+zlz/xt/lz//x///N0000B56789ABCDEF"]
@[expose] def ext_kissat_substitute_binaries : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_substitute_clauses : armIsa.Hints := _decH #[
  "ZE2G061N1P1Q1X00X02D0621010G380A0H0A070F2J3A0A0A0F160S1927060A090D0D0S0S0S1S160F1H2D0D",
  "092A064A0A090D0927060D090J5D3D072706270B0A093H0A092I0A060O06472737273727372D070O09472D",
  "090F094B0G080I3G0G0G080G0B1B2D1B2D3A1B0B0G060D0F1D0FH001G001015BPGX09N4UDQ2D0502005BPG",
  "X09N4UDQ1S501019BPGX09N4UO1M0T8DQPG1S9g0113BVHLDBPGX0O19NM0T8PG4UDQ1ABi0100BBPGX09N4UO",
  "1M0T8DQPGXGALD0Bg0004A9NT8O1PGM0DQ4UXUSBPGX00AA000B9NT8O1PGM0DQBPXUSGX0Y3H4U1DBA106A9N",
  "T8O1PGM0DQ4UXUSBPGX02JHAA200B9NT8O1PGM0DQ4UXUSBPGX0YSJ2AHBA204DXUSBPGX09N4UO1M0ZPHZOJT",
  "8PGDQZQI0DXm0000E9NZQIT8O1PGM0ZPHZOJDQZRA4UXUSBPGX01DEK100E9NZQIT8O1PGM0ZPHZOJDQZRA4UX",
  "USBPGX01DEK1066XUSBPGX09N4UDQ060000CXUSBPGX09N4UDQO1M0ZPHZOJT8PG0CZW0004AXUSBPGX09N4UD",
  "QO1M0ZPHZOJ0A0002AXUSBPGX09N4UDQO1M0ZPHZOJ0A00030209Ge8831H32I30J330282H12I22J02031XU5",
  "1zmWiWmWWkWhmWXtWWxpkjvtWWWWyWcckyWXmWyZWwYWWWuWmkuXuWvgH0XWeWWWWXYWeWWWWXWYWmWYWWWWWW",
  "WWYWmWeWWWWWWWWWWeWWWWaYWWWWWWWWW00maWaqWYWWmYWWWWmXeeWXeWWWWWWXfWeWammWWXaXaWeaWqWWYX",
  "XaWYWWYWW40imWaWWaWdmXmWWpWafvdaypWWWWiWYYciWWmWiXWeWWaWeWXceWvWWW00+/t/sd/x/+/x///+/y",
  "ld/yd//////yb/d/o+///ynyt/Zt+t/pxzzmkv//x//N0004656789A"]
@[expose] def ext_kissat_substitute_clauses : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192)]

@[expose] def hint_kissat_substitute : armIsa.Hints := _decH #[
  "R2G061G0B1G063G0B0G0B0X01G061B0G0B1G061G061B0B0G061B0S0F5001G0010014Q010003000000014Q1",
  "S1010424QGS0200020205GR206G0ZYa10aWWWmeXaWnWWW80YfbaYWemmemem4000X//vjntx/k+/k/k/N0000",
  "45678"]
@[expose] def ext_kissat_substitute : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_determine_representatives", [i64], [i64]), 128),
   (("kissat_substitute_eliminate_vars", [i64, i64], [.bool]), 912),
   (("kissat_substitute_binaries", [i64], [.bool]), 288),
   (("kissat_substitute_clauses", [i64], [.bool]), 288),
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
