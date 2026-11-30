module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X13)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X0))]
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
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X21))), (.slot 2 .w64),
  (.slot 1 .w64), (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 0 .w64),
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
  "bJ21011A1H171D1K1L1M1N1O060P0F0D080E0J0E0D0E000P000D0P0D0D0P0D180D3D383J080P1979080B28",
  "0B0J0828160J0Q0D1828080D380B0J0R2I0810080C0C0C0C0C380F3810060S050C0T0U0D04260D2809000B",
  "230948483I0B060D09180E0D09080I0F0D0928080D090D09080I0F2808160606303I0F000C281B00080809",
  "0600301606200B18300F06060V1020003D0600061J060G0P380B083J280B0J3J280B0J3J280B0J3D080P19",
  "0G380B083D090G4JJ001G00100BD7BH9A4G71FX0JLHKPONNLM1JB0100BD7BH9A4G71FX0JLHKPONNLM1JB01",
  "0BB4GFX0D7BHJLHKPO71NNLM9A2DJB020059AD7BH4G71050002C4GFX0D7BHJLHKPO71NNLM9AY6J1DC0112E",
  "4GFX0D7BHJLHKPO71Y6JNNYMQLM9AYUX13VX2DEfW0313OYVVZ5R4GFX0D7BHJLHKPO71Y6JNNYMQLMZ0X2a3X",
  "3a44YUX1ZUSa2Ua0Ca1TZV59A220OiaW1220PYVVZ5R4GFX0D7BHJLHKPO71Y6JNNYMQLMZ0X2a3X3a44YUX1Z",
  "USa2Ua0Ca1TZV59AZ8I220PmiaW1222IYVVZ5R4GFX0D7BHJLHKPO71Y6JNNYMQLM9AYUX1Z0X2aF213IXaW11",
  "00QYVVZ5R4GFX0D7BHJLHKPO71Y6JNNYMQLM9AYUX1Z0X2aF2aG0a3X3a44ZUSa2Ua0Ca1TZV523DQYfaW120S",
  "59A4G71D7BH1D5010059A4G71D7BH1D5010059A4G71D7BH1D5010269A4G71dVDD7BH06000169A4G71dVDD7",
  "BH06000169A4G71dVDD7BH06000169A4G71dVDD7BH06000369A4G71f9DD7BH060007M2322ZE223242312X7",
  "2302XU4241250L2220YR22420XhWbmZWWbmZbmZbmZbmZWWWWbmvWWXwcWtWWYuWzuWWWcWWWXmWWYWWytiWWu",
  "WWbuyWpWWceWhWiWkqWberYqWWWWWWWWrgr90YWWmYaWWmWWmWWmWWmWWaYWWWWXWWWeWYWWWaWYYaWWWaaWYW",
  "aWaWWWWWWXWWWWWWWWWWWWWWXYWYWWWWWWWYYYaefaWWW00XWWeXYWWeWWeWWeWWeYaYXWWWWmqWmbWXeaWYWX",
  "XYWWaYYWXaYeYgWWWeeWmWmYWWWXWWWWmXWnWXYWWWWWXXXXYaaoWWW00XWXWWXWWXWWXWWXWWWWWWeWWWuWWZ",
  "mWWkWiuWWWYWWWWmWWWWWaXaWWeWWWeigWWWYWWXmWWWWXWWWWWWWWWWWWWWWW00//y//lzv//l//l//l//lvt",
  "xy///++t+/r/zZt/x/zzx//tvv/ytvlvZ///lZ+/+/x///z///+/z+z/zv/////+++avpoh///V0003B6789AB",
  "CDEFG"]
@[expose] def ext_kissat_determine_representatives : List (SigEntry × Nat) := []

@[expose] def hint_kissat_substitute_eliminate_vars : armIsa.Hints := _decH #[
  "Y83V063D1R091B1G061V1K1L663G160G0G3A060D070H0E0G31080807000J070908380B2X41J090H090H210",
  "13J0J0A0D0D0A070H0A090D3D0B2X4180D07090709072G0G38080D0G0G0R099001G0010014M01000034M5L",
  "7V1R3010544MMVOKQL1R4010154MMVOKQLX2R05000374MMVOKQLX2RX9GXDA07Z0000B4MMVOKQLX2RX9GXDA",
  "XFDXQ7XN1XHH18Bx010654MMVOKQLX2R05000074MMVOKQLX2RYQAX9G1H7Z01010409206H0kZWWZXuWWWdXm",
  "WcZmWXuWZmhX/gnWWc10YWWWWWWWWeXWWWWWWWWmYWWWWmXWWWWWWnW00XWWWWWamaaWmWWWWYeeeXWWWmeWmY",
  "WWaeeW40cXYWWWyWWWZWnWWXuWWuWXqXWWWWWWY00Zy/////o/tt+/////vlllz//+dl+/x//tld/N00005678",
  "9A"]
@[expose] def ext_kissat_substitute_eliminate_vars : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_substitute_binaries : armIsa.Hints := _decH #[
  "a82G061Q0Q1O1N1R1M1U1V261G0G0G0I0I3H0H0B200H0G0C096A0G1B0808092J1B081J0J1B0F0D060D0J0J",
  "27080F0A060A0D060J091A0A1B090A0A3L39097G070D093F0G0P3A160A5A160A5A160A5A160A2D0A0P093G",
  "160D090G2D09060P385858582A080P093G2A09090G0P1D0D7A080P093A090G0G0G0H0G063D1A0B1B0B0G06",
  "0K091K090S090S09N001G001018AQCOENGRIM4X2MVKU1S80102BVIIMGRX9HMV4X2ENQSAQCOKU3L17B0300D",
  "VIX9HGRCOAQIM4X2QSXBCMVENX80KU4L1D7DYW0402JXDLXE1XKGVIX9HGRCOAQIM4X2QSXBCMVENX80KUXG7X",
  "JAXN81JJimW0111EXKGVIX9HGRCOAQIM4X2QSXBCMVENX80KU3L17EaW0300JXE1XG7XKGVIX9HGRCOAQIM4X2",
  "QSXBCXDLXTJMVX80KUENXN80JfeW0006IXE1XG7XKGVIX9HGRCOAQIM4X2QSXBCMVENX80KUXDLXTJ0IamW000",
  "8EZL7X9HZJLIMMV4X2ZK1ENQSVIGRAQCOKU0E0000EZJLZL7IMGRX9HMV4X2ZK1ENQSVIAQCOKU1DE0100EIMG",
  "RZJLZL7X9HMV4X2ZK1ENQSVIAQCOKU1DE0102FIMGRZJLZL7X9HMV4X2ZK1ENQSVIAQCOKUZPD0F0001FIMGRZ",
  "JLZL7X9HMV4X2ZK1ENQSVIAQCOKUZPD0F0001FIMGRZJLZL7X9HMV4X2ZK1ENQSVIAQCOKUZPD0F0001FIMGRZ",
  "JLZL7X9HMV4X2ZK1ENQSVIAQCOKUZPD0F0006EZL74X2ZJLZK1X9HENQSVIGRAQCOMVKUIM0E0000EZL7X9HZJ",
  "LIMMV4X2ZK1ENQSVIGRAQCOKU1AE0100EZL7X9HZJLIMMV4X2ZK1ENQSVIGRAQCOKU1AE0105E4X2AQCOENQSZ",
  "JLMVKUGRIMZK1X9HZL7VI0E0000E4X2ZJLZK1X9HZL7ENQSVIGRAQCOMVKUIM1AE0100E4X2ZJLZK1X9HZL7EN",
  "QSVIGRAQCOMVKUIM1AE01069AQCOENGRIM4X2MVKUQS090000AAQCOENQSZJL4X2MVKUGRIM1KA0101020BH0s",
  "WWWcWXgreWWXsWXtjxkxWWZWYuWZXkibvmtcYuWWZzmWhWXaWWWWuWWamXmYiWidWXrgqH0eYYaWeWWWWWYWaW",
  "WWWWemWaWWWWWWWnWYWWmWaWWmWYWWeWYaWWaeWXaXYWnWWXYWYeaWWWWWWWWWW00aXXWWaooWaWXWYmWWWYae",
  "WYmWWWWWYemXaWgWYWWeWXWWaWnYWWYaWWoWnWemWWneXWYaWeXWWYWWW40emYWeWWXXWWoWepavcfWWXWWeXX",
  "WaaWmmYYWeeWXimWWWWWWWWeeWWWWWmWaWaZYWWWW00dpyy//oux/t/y/ul///vtd/ul/////vklyt/X/x//l/",
  "z//t+juZzxt/+x+y/k//+zlz/xt/lz//x///N0000B6789ABCDEFG"]
@[expose] def ext_kissat_substitute_binaries : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_substitute_clauses : armIsa.Hints := _decH #[
  "ZE2G061Q1V1M1K0K2A062G0G0J370D0H0D080F213D0D0D0F160X21928060D090A0D0X20X20X21X2160F1H2",
  "D0D092A064A0A090D0928060D09085D3D0H2H062H0B0A093R0A09280A060P064H2H3H2H3H2H3H2D0H0P094",
  "H2D090F094B0J07083J0G0G070G0B1B2D1B2D3A1B0B0G060A0F1A0FH001G001015BVGK9Q4SDM2AL502005B",
  "VGK9Q4SDM1X2501019BVGK9Q4SOGMLT7DMPJ1X29g0113BVHLABVGK9QMLOGT7PJ4SDM1DBi0100BBVGK9Q4SO",
  "GMLT7DMPJXGDLA0Bg0004A9QT7OGPJMLDM4SXUX2BVGK0AA000B9QT7OGPJMLDMBVXUX2GKY3H4S1DBA106A9Q",
  "T7OGPJMLDM4SXUX2BVGK2URAA200B9QT7OGPJMLDM4SXUX2BVGKYS82ARBA204DXUX2BVGK9Q4SMLZPRZOUT7O",
  "GPJDMZQ80DXe0000E9QZQ8T7OGPJMLZPRZOUDMZRA4SXUX2BVGK1DEK100E9QZQ8T7OGPJMLZPRZOUDMZRA4SX",
  "UX2BVGK1DEK1066XUX2BVGK9Q4SDM060000CXUX2BVGK9Q4SDMMLZPRZOUT7OGPJ0CYm00049XUX2BVGK9Q4SD",
  "MMLZPRZOU0900029XUX2BVGK9Q4SDMMLZPRZOU090001020CH1XU51zmWiWmWWkWhmWXtWWxpkjvtWWWWyWcck",
  "yWXmWyZWwYWWWuWmkuXuWvgH0XWeWWWWaYXWWWWWXWYWmWYWWWWWWWWYWmWeWWWWWWWWWWeWWWWaYWWWWWWWWW",
  "00maWaqWYWWmYWWWWmXeeWXeWWWWWWXfWeWammWWXaXaWeaWqWWYXXaWYWWYWW40imWaWWaWdmXmWWpWafvday",
  "pWWWWiWYYciWWmWiXWeWWaWeWXceWvWWW00+/t/sd/x/+/x///+/yld/yd//////yb/d/o+///ynyt/Zt+t/px",
  "zzmkv//x//N000096789ABCDE"]
@[expose] def ext_kissat_substitute_clauses : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192)]

@[expose] def hint_kissat_substitute : armIsa.Hints := _decH #[
  "R2G061G0B1G063G0B0G0B0V1G061B0G0B1G061G061B0B0G061B0L0F5001G0010014M010003000000014M1L",
  "1010424MGL0200020206HR207H0ZYa10aWWWmeXaWnWWW80YfbaYWemmemem4000X//vjntx/k+/k/k/N00004",
  "6789"]
@[expose] def ext_kissat_substitute : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_determine_representatives", [i64], [i64]), 128),
   (("kissat_substitute_eliminate_vars", [i64, i64], [.bool]), 928),
   (("kissat_substitute_binaries", [i64], [.bool]), 288),
   (("kissat_substitute_clauses", [i64], [.bool]), 272),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_search_propagate", [i64], [i64]), 880)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_tarjan_pop_scc,
    hint_kissat_determine_representatives, hint_kissat_substitute_eliminate_vars,
    hint_kissat_substitute_binaries, hint_kissat_substitute_clauses, hint_kissat_substitute]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute
