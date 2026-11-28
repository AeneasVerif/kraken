module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 2 .w64), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X27))),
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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_full_tarjan_pop_scc : armIsa.Hints := _decH #[
  "X2501112131415260728090A0B272C094A4A380B061A0D0A080E2A0A1F090C0A0E3C0C5094GH47HF3B1D29",
  "0J55C2IJ9e4220A4GH47HF3B1D290J55C6J2IAAu42222UI4G1720100BUI4GVJH4X3C7HF3B1D290J527FBXK",
  "202CUI4GVJH4X3C7HF3B1D290J5X6F17CXK101020010XXoWWXmWmZozmiWiXgL0mWaaYWWWWWWWmW00meWYYX",
  "eWWXWaWeW00mWWWmWWWmamWWaWW00//+/d/xxzl//z/n/l/VXWuWaaYmWWYWkWmW00000"]
@[expose] def ext_full_tarjan_pop_scc : List (SigEntry × Nat) := []

@[expose] def hint_full_tarjan_scc : armIsa.Hints := _decH #[
  "bF27071A1H1F1C1K1L1M181J060N0E0C080D0J0D0C0D010N010C0N0C0C0N0C0N180C3C383J080N1979080B",
  "280B0J0828160J0O0P1C2C0C0P380B0J0Q200811080505050505380E3811060R03020I0S0T042605280901",
  "0B25094848300B06180D08000E28081C090C080E2C0C160606063C310E06060105281B0108080906013116",
  "06210B18310E06060U1121013C0601061J060G0N380B083J280B0J3J280B0J3J280B0J3C080N190G380B08",
  "3C090G4JK001G00100BDFBH9A4G77FVJLHKPX0NX1LM1JB0100BDFBH9A4G77FVJLHKPX0NX1LM1JB010CB4GF",
  "VDFBHJLHKPX077NX1LM9A2CJB020059ADFBH4G77050002C4GFVDFBHJLHKPX077NX1LM9AY7J1CC0112E4GFV",
  "DFBHJLHKPX077Y7JNX1YNOLM9AYVP3UX2CEfW0313OZ0UZ6Q4GFVDFBHJLHKPX077Y7JNX1YNOLMZ1X2a4TYVP",
  "ZVRa3Sa12a2Ia03a549A2X31OcaW1220PZ0UZ6Q4GFVDFBHJLHKPX077Y7JNX1YNOLMZ1X2a4TYVPZVRa3Sa12",
  "a2Ia03a549AZ902C1PmcaW1222IZ0UZ6Q4GFVDFBHJLHKPX077Y7JNX1YNOLM9AYVPZ1X2aGX315IXaW1100QZ",
  "0UZ6Q4GFVDFBHJLHKPX077Y7JNX1YNOLM9AYVPZ1X2aGX3aH1a4TZVRa3Sa12a2Ia03a5425CQXfaW1202RZ0U",
  "Z6Q4GFVDFBHJLHKPX077Y7JNX1YNOLMZ1X2aGX3aH1a4TYVPZVRa3Sa12a2Ia03a549AaLC15RwaW110P59A4G",
  "77DFBH1C5010059A4G77DFBH1C5010059A4G77DFBH1C5010269A4G77dSCDFBH06000169A4G77dSCDFBH060",
  "00169A4G77dSCDFBH06000169A4G77dSCDFBH06000369A4G77f6CDFBH060006M6300312323Z12240F2222b",
  "02221H2250X422620biWsWiWWsWisWisWisWiWWWWsZaWWdeuYyWWhWWXxmWWWXmWWZWXWdbxWWcWWXkdWauWX",
  "oWYuZWZrWXgberWWWWWWWWWrgr90eWYWemWYWWYWWYWWYWWWmeWWWWaWWXWWeWWXXWWYWnWWWXWWeeaWWWWWWe",
  "WWWWWWWWWWWWWWemWmWWWWWWYYYYaefaWWW00aWXWaeWXWWXWWXWWXWemeaWWWYYmYWqWbWmWmqWXeemWXWmWa",
  "aYmWWYYWaWaWmWWWeWWWaWeaeWemWWWWWfXXXYaaoWWW00aWaWWaWWaWWaWWaWWWWWXWWWZWWWkWWXuWWvmWWW",
  "WmWWXWWWXWfWWYWWWYZYmWWWmWWiWWWWWeWWWWWWWWWWWWWWWW00Z//p/z/td/z//z//z//z/c/lp///xw/x+t",
  "/qk/++t/ylk//z+l/ttw///xu/t/t+////l///t/ltl/kl/////k++avpoh///ViWYWeuWYWWYWWYWWYWvWmiW",
  "WWabWaXeWhnWXXeWZmnWWYXmWeebWWWadWeWeXWWWWmWWWeWmemWnmWWWWWnXXxcijqWWW0003B789ABCDEFGH"]
@[expose] def ext_full_tarjan_scc : List (SigEntry × Nat) := []

@[expose] def hint_full_subst_elim_vars : armIsa.Hints := _decH #[
  "Y83S063C1M091B1G061S1L1U663G160G0G3A060C0F0H0D0G3708080F010J0F0908380B2X41J090H090H270",
  "73J0J0A0C0C0A0F0H0A090C3C0B2X4180C0F090F090F2G0G38080C0G0G0M099001G0010014Q01000034Q5U",
  "7S1M3010544QMSOLQU1M4010154QMSOLQUX2M05000374QMSOLQUX2MX9GXDA07Z0000B4QMSOLQUX2MX9GXDA",
  "XFCXQFXN7XHH18Bx010654QMSOLQUX2M05000074QMSOLQUX2MYQAX9G1H7Z0101040A307I0kZWWZXuWWWdXm",
  "WcZmWXuWZmhX/gnWWc10YWWWWWWWWeXWWWWWWWWmYWWWWmXWWWWWWnW00XWWWWWamaaWmWWWWYeeeXWWWmeWmY",
  "WWaeeW40cXYWWWyWWWZWnWWXuWWuWXqXWWWWWWY00Zy/////o/tt+/////vlllz//+dl+/x//tld/NZWWWWWjW",
  "eeXWWWWWcmmmYWWXumXWaWWemuW80005789AB"]
@[expose] def ext_full_subst_elim_vars : List (SigEntry × Nat) :=
  [(("full_add_unit", [i64, i32], [.bool]), 128),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_set_inactive", [i64, i32, i32], []), 0)]

@[expose] def hint_full_subst_rewrite_bins : armIsa.Hints := _decH #[
  "a82G061K0K1X21O1M1Q1X31S261G0G0G00003H0H0B210H05096A081B0G0G092J1B0B0G1J0J1B0E0G060G0J",
  "0J2C0G0E0G060G0G060J091G0G1B090G0G3U3909097G0C0F093E0G0N093A160A5A160A5A160A5A160A2C0A",
  "0N093A160A2C09060N06385858582A080N093G2A09090G0N091C0C7A080N093A090G0G0G0H0G063C1A0B1B",
  "0B0G061L090P090P09P001G001018AKCX2EOGMIQ4TMSKX31P80102BV0IQGMX9HMS4TEOQPKX3AKCX23U7FB0",
  "300DV0X9HGMCX2AKIQ4TQPX81XA5MSEOKX34U7FCDu0402JXCUXD7XJ8V0X9HGMCX2AKIQ4TQPX81XA5MSEOKX",
  "3XFCXIAXMG1JJicW0111EXJ8V0X9HGMCX2AKIQ4TQPX81XA5MSEOKX33U7CEXm0300JXD7XFCXJ8V0X9HGMCX2",
  "AKIQ4TQPX81XA5XCUXSJMSKX3EOXMG0JesW0006IXD7XFCXJ8V0X9HGMCX2AKIQ4TQPX81XA5MSEOKX3XCUXSJ",
  "0IacW0009EZMFX9HZKUIQMS4TZL7EOQPV0GMKX3AKCX20E0000EIQGMZKUZMFX9HMS4TZL7EOQPV0KX3AKCX21",
  "CE0100EIQGMZKUZMFX9HMS4TZL7EOQPV0KX3AKCX21CE0103FIQGMZKUZMFX9HMS4TZL7EOQPV0KX3AKCX2ZRC",
  "0F0001FIQGMZKUZMFX9HMS4TZL7EOQPV0KX3AKCX2ZRC0F0001FIQGMZKUZMFX9HMS4TZL7EOQPV0KX3AKCX2Z",
  "RC0F0001FIQGMZKUZMFX9HMS4TZL7EOQPV0KX3AKCX2ZRC0F0003FIQGMZKUZMFX9HMS4TZL7EOQPV0KX3AKCX",
  "2b3C0F0002EZMF4TZKUZL7X9HEOQPV0GMMSKX3AKCX2IQ0E0000EZMFX9HZKUIQMS4TZL7EOQPV0GMKX3AKCX2",
  "1AE0100EZMFX9HZKUIQMS4TZL7EOQPV0GMKX3AKCX21AE0106E4TMSKX3AKCX2EOQPZKUGMIQZL7X9HZMFV00E",
  "0000E4TZKUZL7X9HZMFEOQPV0GMMSKX3AKCX2IQ1AE0100E4TZKUZL7X9HZMFEOQPV0GMMSKX3AKCX2IQ1AE01",
  "079AKCX2EOGMIQ4TMSKX3QP090000A4TMSKX3AKCX2EOQPZKUGMIQ1LA0101B4TMSKX3AKCX2EOQPZKUGMIQdI",
  "L0B0001020CI0hWWWZWWrgqWWWZiWZkxszsWWWibmWcYyuhpXkibmWWW/iWWhWXaWWWWuWWamWuXcWidWXrgqH",
  "0maaaWWWWWWXWYWWWWWWnWWeWWWWWWWaeWmXWWeWXWWaWWmWWnWWWmeWXaXYWnWWXYWYeYWWWWWWWWWW00eYYW",
  "WffWYWWmXeWWWWqemWbWWWWWWYoaWeWqWaWWmWYWWeWqemWWgaWWoWnWemWWneXaXYWaXWWYWWW40aeXWaWWWm",
  "YWXaWncfoioWWWaWmYYWeeXXWaaWmYWWhaWWWWWWWWWeeWWWWWeWYWaZYWWWW00ldvv//ij/x/+lyd///+Zkl/",
  "m//////uhp/l+Z/t/+//x//l+ZkW/lZt/+x+y/k//+zlztzx/tz//x///NuccWWpoWaWXmZuWWWXynmWlWWWWW",
  "WdqiWmXyWeWXWWaWWmXyn/WmyeWXaXZWnWWXYmYeYaWeYWWaWWW8000B789ABCDEFGH"]
@[expose] def ext_full_subst_rewrite_bins : List (SigEntry × Nat) :=
  [(("full_add_bin_m6", [i64, i32, i32], [i64]), 192),
   (("full_add_unit", [i64, i32], [.bool]), 128)]

@[expose] def hint_full_subst_rewrite_ar : armIsa.Hints := _decH #[
  "ZA2G061K1S1Q1L0L2A062G0G0J3F0C0H0C080E273C0C0C0E160T1928060C090A0C0T0T0T1T160E182C0C09",
  "2A064C0C092H060A09085C3C0H2H062H0B3M1A09280A060N064H2H3H2H3H2H3H2C0H0N094H2C090E094B0J",
  "0F083J0G0G0F0G0B1B2C1B2C3A1B0B0G060A0E1A0EJ001G001015BSGL9K4PDQ2AU502005BSGL9K4PDQ1T50",
  "1019BSGL9K4POGMUDQTFPJ1T9i0113BVHLABSGL9KMUOGTFPJ4PDQ1CBi0100BBSGL9K4POGMUDQTFPJXGCLA0",
  "Bi0004A9KTFOGPJMUDQ4PXUTBSGL0AA000B9KTFOGPJMUDQBSGLY38XUT4P1ABA102C9KTFOGPJMUDQBSGLY38",
  "XUT4PYDA0CA003A9KTFOGPJMUDQ4PXUTBSGL2X3MAA200B9KTFOGPJMUDQ4PXUTBSGLYQ82AMBA201C9KTFOGP",
  "JMUDQ4PXUTBSGLYQ8YRA1MCA102DXUTBSGL9K4PMUZMMZLX3TFOGPJDQZN80DXe0000E9KZN8TFOGPJMUZMMZL",
  "X3DQZOA4PXUTBSGL1CEK100E9KZN8TFOGPJMUZMMZLX3DQZOA4PXUTBSGL1CEK1066XUTBSGL9K4PDQ060000C",
  "XUTBSGL9K4PDQMUZMMZLX3TFOGPJ0CYm00049XUTBSGL9K4PDQMUZMMZLX30900029XUTBSGL9K4PDQMUZMMZL",
  "X3090001020DI0kuWcWeWWdWbuWWxmWjvtcyxmWWWdWuvxmWZWyZWwYWWWuWmkuXuWvgH0maWWWWYXWmWWWWWm",
  "XWeWXWWWWWWWWXWeWaWWWWWWeWWeWWWWaYWWWWWWWWW00eYWYgWXWWeXWWWWeWqaWWqWWWWWWWqmaWYYWWWeea",
  "WeaWqWWYXXaWYWWYWW40ceWYWWYWZuWuWWfmYaypokfmWWWZWeevmWXWiXWeWWaWeWXceWvWWW00llx/xZ/z//",
  "lz////l+dp/+Z//////+Y/p/xx///dZt/Zt+t/pxzzmkv//x//NmaWayWYWWmYWWWWmXuiWXyWWWWWWXzWiWaa",
  "WWWuyeWyeXeWiaYYlncWWaWW80009789ABCDEF"]
@[expose] def ext_full_subst_rewrite_ar : List (SigEntry × Nat) :=
  [(("full_add_unit", [i64, i32], [.bool]), 128),
   (("full_add_bin_m6", [i64, i32, i32], [i64]), 192)]

@[expose] def hint_full_substitute : armIsa.Hints := _decH #[
  "R2G061G0B1G063G0B0G0B0S1G061B0G0B1G061G061B0B0G061B0U0E5001G0010014Q010003000000014Q1U",
  "1010424QGU0200020207IR208I0ZYa10aWWWmeXaWnWWW80YfbaYWemmemem4000X//vjntx/k+/k/k/Ncokea",
  "WnXWnWnW80004789A"]
@[expose] def ext_full_substitute : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 96),
   (("full_tarjan_scc", [i64], [i64]), 128),
   (("full_subst_elim_vars", [i64, i64], [.bool]), 608),
   (("full_subst_rewrite_bins", [i64], [.bool]), 288),
   (("full_subst_rewrite_ar", [i64], [.bool]), 272),
   (("full_arena_sweep_m6", [i64], [i64]), 384),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560)]

@[expose] def hints : List armIsa.Hints := [hint_full_tarjan_pop_scc, hint_full_tarjan_scc,
    hint_full_subst_elim_vars, hint_full_subst_rewrite_bins, hint_full_subst_rewrite_ar,
    hint_full_substitute]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_add_unit", [i64, i32], [.bool]), 128),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_set_inactive", [i64, i32, i32], []), 0),
   (("full_add_bin_m6", [i64, i32, i32], [i64]), 192),
   (("full_backtrack", [i64, i64], []), 96),
   (("full_arena_sweep_m6", [i64], [i64]), 384)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute
