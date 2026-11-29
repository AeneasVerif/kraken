module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X8))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.flag LeanQbe.T.Arm64.ArmCond.le),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.slot 1 .w64), (.slot 0 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 2 .w64),
  (.gpr (XRegOrSp.reg (XReg.X29)))]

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

@[expose] def hint_kissat_remove_duplicated_binaries : armIsa.Hints := _decH #[
  "Z82000111213141526170707080839090A091B2C5D0E1A0F0F0C17060G070607070A0707170A0C0F37070C",
  "0F0C0727061F0C3H0C0C770H0I0C2G070J0C3E160E5E160E5E160E5E160E2H0E0J0C3E160H0C0E2H0C070H",
  "0J1H0H7E0D0J0C3E0C07070709070K1L0C0L0CK00170010077091B24MD3F4H51L70102AQ8D3B2X194MLL91",
  "70F4H52IKA0200BQ8X19B24MLLD370F4X3BH5913IHKB0302GXDEQ8X19B24MLLD370F4X3BH591X8HXCDXGFX",
  "9K0GuW0002GXDEX8HX9KQ8X19B24MLLD370F4X3BH591XGFXHF0GmW0002GXDEX8HX9KQ8X19B24MLLD370F4X",
  "3BH591XGFXHF0GmW0004FXDEQ8X19B24MLLD370F4X3BH591X8HXCDXGF1KFuW0102FXDEYGKQ8X19B24MLLD3",
  "70F4X3BH591X8HXCD0FmW0005CZ4I4MLLZ5KX1991Q8B270D3F4H50C0000CZ4IX19D3B24MLLZ5K91Q870F4H",
  "51HC0100CD3B2Z4IX194MLLZ5K91Q870F4H51HC0103DD3B2Z4IX194MLLZ5K91Q870F4H5ZAH0D0001DD3B2Z",
  "4IX194MLLZ5K91Q870F4H5ZAH0D0001DD3B2Z4IX194MLLZ5K91Q870F4H5ZAH0D0001DD3B2Z4IX194MLLZ5K",
  "91Q870F4H5ZAH0D0006C7091B24MD3F4H5LLZ5KX19Z4IQ80C0000C4MLLZ5KX19Z4I91Q8B270D3F4H51EC01",
  "00C4MLLZ5KX19Z4I91Q8B270D3F4H51EC010687091B24MD3F4H5LL080001020010XmWgrgWWWZWYuWZXkibv",
  "mtcYuWWWlsWWvWXmWZmXWWWWaWpXqZmWwr90eeemWmXWWWWWWnWYWWmWaWWmWYWWeWWemWWeeWeWYYWXWWmafX",
  "WWWWWWWWW00aaWWWeWqWWWWaWmXaWgWYWWeWXWWaWgaeWWWaWaaXXWWqWeYamnWYWmWXWW00YaWmYWWWeYWXWW",
  "eXXWaaWmmYYWeXWWboWWeWWmmXuWWWWWWWXWmXnWWW00Zpp///d+Z////p+lyt/X/x//l/z//t/XtWltpt/ttz",
  "z/+t/lxs+z/x+//z//V0000823456078"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_forward_flush_large : armIsa.Hints := _decH #[
  "XG2N0N1B1I161K0K0K08083E0E060F0C0E0C490H160C0K0K0C2D0C1K0H0J1K0K7K090J0C3K0C0K0K0K0E0K",
  "0F0C0K0K1H0C8000000001470100004BI477N9B1F401037477N9BEFSEJ8BI1D701007SEBI477N9BEFJ82KD",
  "702048BI477N9BEFSEXEDJ80800008477N9BEFSEXEDJ8BI1K801008477N9BEFSEXEDJ8BI1H801001XA52mW",
  "WWiWYrgmWWWuWfmWWyWb90aWmWaWeWWWWWaeXWWWYWWWW00YWeWYWbWWWWXWaWmmXXaWWe00nWaWmWWYWmWeaW",
  "mWWieW00Zx/d/v/m////y/t+Y/zyt//lV00000"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_forward_dense_roundtrip : armIsa.Hints := _decH #[
  "e22O0O0A170A170A1P1Q181D131B0B3C0K0K0K0I0I3H0H06071F0H0N0C490E160C0K0K0C09090C0C1K0A0C",
  "0R0C2R0C0G0C0C0K0K0K320C2C390E160C0K0K0C09090C0C1C2706170707070H1C0K0K0K0K0A0H080J0C0G",
  "0S0D0D560I0F0K09090K0S3I0F0C0J0C3E0E190I0C1E0G08092N0N1I0C0J0C3I0F0C0J0C0B0B4D160E0E09",
  "090G1K3F0C0C0J061H0H0HOK0H0J0C1707073K0C261707070M340H0H0M07070J0709061G0K0E0G0K0K0E0G",
  "1F0E0D0F0F0K0K3I0I0K0609062K070F0J2F0A0I0706070A09062I0K2H0H0407070J070906100C0G0K0E0G",
  "0K0K0E0G100C0F0E0D0F0F0K0K3I0I0K0609062K07000C0F0J2F0A0I0706000C07000C0A09062I0K000C10",
  "0CX20000000384LK8GP7OO3RBMDIQ32K78030074LO3S2IQ7OGPTK07000294LK8GP7OO3RBMDIQU722K90201",
  "BX4IK8GP7OU7XEHMDIQ4LO3RB22FB0200DX4IK8GP7OU7XEHO3XFNRBXDFMDIQ4L22KDq020FCYM2YNFK8GP7O",
  "U7XEHMDIQ4LO3RB1KC01076S24LIQ7OGPO30600006O3S27O4LIQGP1B601018ZI7O3S2ZEB7O4LIQGP1H8110",
  "08O3ZEBZKHS24LIQ7OGP0800059a2DO3ZEBZKH7OS24LIQGP2SK902009a2DO3ZEBZKH7OS24LIQGP3SKN9030",
  "1BaHKa2DaGSO3ZEBZKH7OS24LIQGP3IFNB0303CaHKa2DaGSO3ZEBZKH7OS24LIQGPaQN289C02279bOBZKHO3",
  "7OS2ZS84LIQGP1F90100BbTDbOBZKHO37OS2ZS8bPF4LIQGP1KB1100CbOBZKHO3S24LIQ7OGPZS8bPFbTDbUK",
  "0CXW000444LO3S2IQ0400006S24LIQ7OGPO31K601006S24LIQ7OGPO31K60105000000034LO3S2103010164",
  "LO3S2dR0e34dVM06XG00014L01000174LO3S2dR0e34dVMe5H07ZG002A4LO3S2dR0e34dVMe6Me5HeA7eB90A",
  "bG000A4LO3S2dR0e34dVMe6Me5HeA7eB90AbG006E4LO3S2dR0e34dVMf3KeOEe6Mf1Ie5HePDeB9eA70EXnG0",
  "0614L01000164LO3S2dR0e34fVH06XG00394LO3S2dR0g04fVHg47e34g5909b000094LO3S2dR0g04fVHg47e",
  "34g5909b0008D4LO3S2dR0h1KgMEg04gVIfVHgNDe34g59g470DXi00030204142309L22902XU52Y652oeWWW",
  "uWWWWWiWWZWXuWWWWWWWWWYWXmWWWcWWuWkWWWWWWWWkWXeXuWWk+zzxxmWWWkaWWyWWXuWYWeaWWWWWkWWWWW",
  "WWWaWWWpWWyWWWcWWYWWWfmYWyWWrgnY10XYaWYaeYWYXXWWeWWWaeWWnYWWWeWaeaXWmWYWWWXWWYaWWWWWWm",
  "WXWWWWWWWWWWmWXWeWWmWWeWWYWXWWWWWWeXWeWWXWmYWWWWWWWYWeYWeXWWWWWWWmWWWW00mYWXYaXaXWmmWa",
  "mWWYXWeememWWWYaYWmeWXaWWWaXXWnWWWeWeWWqWWWWWWWXegWWmaWWgmWbeWXWWrWWXWYbWmaWaWmgXXWYaW",
  "XYnebXebWmmXWaWWeWWae80emWWWWaeWXYaumWWWWWWWeWWWnWWWYaWencaWWWWWWmceWWWvWYcgiqvfoWWWcW",
  "XWimWWuWXmWXWWWXmcmWWZWaWWWWWeXWWimWWWWWWWWaWmWWieWWWWW00l//+lv/yxpytz+kl/ol//vz/lklk/",
  "///vtx+/d/yp///tzz+z///l/d/+Z///////ylf/+/t//el/rlvy/+m//z/vq+/t/t+/eyb/xt/zwzlrzlqkY/",
  "z/t//l//tlF00016234560"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_flush_binary_watches_impl", [i64], []), 96)]

@[expose] def hint_kissat_forward_reconnect_irredundant : armIsa.Hints := _decH #[
  "ZF2T1M9K06270A0505093L000H00070G2D3I0I070G160K1C2I06070C0K0K0K0K0K111A0J1H273U4K3U070C",
  "0907070L0705044K0K07070J070I06130C0G0H0E0G0H0H0E0G130C0F090H0F0F0E0E3D0D0E060I0J5H0703",
  "0C0F0J2F0A3F0A0D070J030C07030C0A0I0J5D0E030C130C0K0GF0000000038M6T422KE3020288M6T42ULP",
  "5Q9V0LE1K8Z8113AX0HKK8M6TLEP5ULQ942V017As0100A8M6T42ULP5Q9V0LEXH7KK0AZ80024XV18M6T4204",
  "00027XV18M6T42ULP5Q907YG0007XV18M6T42ULV0P507XG0009XV18M6T42ULP5Q9Y4HV0179gG1038XV18M6",
  "T42ULYT4V0YS5138ZG1004XV18M6T42040001AXV18M6T42ULYT4V0YS5YU3Z2K0ApG003DXV18M6T42ULYT4V",
  "0YS5YU3Z3KZ2KZ8IZ770DXZG000DXV18M6T42ULYT4V0YS5YU3Z3KZ2KZ8IZ770DXZG008HXV18M6T42ULYT4V",
  "0YS5YU3a4EZP9Z3Ka2DZQHZ2KZ8IZ770HqZG001020211Y151diWWWWWZmuWWdiWdWWWWWWWWWZmWWWzukwWmW",
  "WcWaZsWkWWl/A0aWenWWXYaXWWmaYYWWXWWWWnWWYaeWWWWWmWWWWoWWXWmWWWWWYWWW00YWaWmWWnYWoWeYXX",
  "WWWoWWWeaXXYXYWWWWfWWmWfWWWmefWWmWXXWW00ZaeWWWWXmemWZaepYWWWWWWWXXmaWWauYeWWXWYWWfoWce",
  "WWW00Xx/p+l/+jv+h/lxyy//+f///dtzzvzx////b/+//j/y+/liZsl/zz//V0000923456078A"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_scan_literal : armIsa.Hints := _decH #[
  "b4601H18111O0M0707070L0L3S0S0A0B0G27160I070I2C2F160F0I0I0D0J1J07070V0S2C6I0D160X02K0Q0",
  "V0K020209160A163P0G0F065B2N0A0D0C1N0U0A0D0C0B2N060A0D0C0909090P090I060C0J4B2N0A0B3N0N0",
  "B3B2N0A0B3N0N0B3B2N0A0B3N0N0B3B2N0A0B3N0N0D0B0J1C0C4D2N0A0D3N0N0B0C0C770A0C0A0C570C570",
  "C0C270C0I29060I060C29060C460C6K070Q0C1K0H0J1K0K7K090J0C3K0C0K0K1K0S0K170VM001300101COL",
  "IO4EG17MCH856X1A05X2E8TS1DCqG100DOLIO4EG17MCH856X1A05X2E8TSVB2IDDqG2046XRSIO4EG17MOL4V",
  "Q736G400CXRSIO4EG17MOLCH856X1A05X2E84VQ73CXeG404IYEVYDQY23XRSIO4EG17MOLCH856X1A05X2E8Y",
  "17YCKY5I0Icga0003IYEVYDQXRSIO4EG17MOLCH856X1A05X2E8Y23Y17YCKY5I294IcbY0200ME8YTFYEVYDQ",
  "Y17Y23XRSCH7M85IO6X1A05X2YRP4EG1OLYH2YI9YCKY5I24DMZmwe0209JZUIE8YTFYEVYDQY17Y23XRSCH7M",
  "85IO6X1A05X2YRP4EG1OL1BJXqm0100JZUIE8YTFYEVYDQY17Y23XRSCH7M85IO6X1A05X2YRP4EG1OL1BJXqm",
  "0100JZUIE8YTFYEVYDQY17Y23XRSCH7M85IO6X1A05X2YRP4EG1OL1DJXqm0103KZUIE8YTFYEVYDQY17Y23XR",
  "SCH7M85IO6X1A05X2YRP4EG1OLa2D0KXqm0001KZUIE8YTFYEVYDQY17Y23XRSCH7M85IO6X1A05X2YRP4EG1O",
  "La2D0KXqm0001KZUIE8YTFYEVYDQY17Y23XRSCH7M85IO6X1A05X2YRP4EG1OLa2D0KXqm0001KZUIE8YTFYEV",
  "YDQY17Y23XRSCH7M85IO6X1A05X2YRP4EG1OLa2D0KXqm0004KZUIE8YTFYEVYDQY17Y23XRSCH7M85IO6X1A0",
  "5X2YRP4EG1OLc4B0KXqm000H3e534Ee2V0300018e534Ee2VXRSG17MOLIO178X01008XRSIOe534Ee2VG17MO",
  "L2Q78Y02028e534Ee2VXRSeI7G17MOL08Y00009e534Ee2VXRSeI7G17MOLIO1K9Y01009e534Ee2VXRSeI7G1",
  "7MOLIO1H9Y01050607B00C0C12231DI230EXU22F0822G14X051052A51052XWmWuWbgrWWWWlWWWiWZWZWWku",
  "WzmWWkuWXucyWWWyZkXucyZmjudWxmWWWWWiWXWZkWdaaWufmuWWbmXiWkWgL0eWmWWWWWemWWmeWmWYWYaWWe",
  "WXWmWWmWXWWeaWWmWWXWWWYWWWaWWaWWeoWeWaWWWWWWWWWWWWWWaWXWWWW00aWgWWWWYWeWYebWgeXWXYWWaW",
  "WqgWWgWWmWbYWWeWWWmWWXWWWYWXYmWafWaqYeWamfeWYmXWaeWYWWoWWW00YYWeXWWWaXWWbWWWaWXWXWWceW",
  "imWWceWWyYiWXWkXdWyYkXuayZmfmWXWWWaWWWWcWZWWmeWmXmXWmeaWcbW00d///p/X////v/d/xlr/flz/zx",
  "//t/+th//f/+//rv//l//+///z///x/yw//pj/odvl/s/jl/w/z/talxZ+x///V0002823456078"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : armIsa.Hints := _decH #[
  "dT3710131M140T0202073L160GB6093U0X3090J6E3U0A0K0X309070C0717070K0707060J5H2E0A0H3E0E0H",
  "4H2E0A0H3E0E0H4H2E0A0H3E0E0H4H2E0A0H3E0E0K0H0J1C5H2E0A0H3E0E0K0C1A0I5906776H0C0I090E0C",
  "1707062A41160A012A060X4011A060X40M0C260J592949294929492E090J1C572E0C0717070K0717070706",
  "0J5H2E0A0H3E0E0H4H2E0A0H3E0E0H4H2E0A0H3E0E0H4H2E0A0H3E0E0K0H0J1C5H2E0A0H3E0E0K0C1A270A",
  "070K3H0H0707066H06070C3I070C1X00A0A0A0J0669095D095D095D0E090J0C670E0C1A07470703101A0A0",
  "747070L0713173K0G0K0A2K021K0X007070A0717070L070K23173K0G0K0A2K021K0X007070A0717070L07X",
  "A001700102AB3I245DMDX17K7X25T90F42X5LAa02105B3I2X5L45X4X505G000BX5L45DMDX190I2X4X5B37X",
  "25TF41X4Bo0100BB3I2X5L45X4X5DMDX17X25T90F4297BeG2154Y67B3I2X5L1K401004Y67B3I2X5L1K4010",
  "04Y67B3I2X5L1K401025Y67B3I2X5LY9K0500015Y67B3I2X5LY9K0500015Y67B3I2X5LY9K0500015Y67B3I",
  "2X5LY9K0500035Y67B3I2X5LaEK0500025B3I2X5L45X4X505G000B45X5LI2X4X5F47X25TB3DMDX1901X4BY",
  "8101Cb0X4X5L45I2X4X5B3905TF47X2DMDX11X6CaG110Cb0X4X5L45DMDX190I2X4X5B37X25TF43EI9CXa03",
  "62AX5L45I2X4X5B3905TF47X2DX12X4KAY8200BbUX6X5L45I2X4X5B3905TF47X2DX12X4MBaH201Dc2X4X5L",
  "45I2X4X5B3905TF47X2DX1bUX6c3M11DYaG111Dc2X4X5L45I2X4X5B3905TF47X2DX1bUX6c3M11DYaG115DX",
  "5L45I2X4X5cQX4B3cRK905TF47X2DMDX11EDe8100DX5L45I2X4X5cQX4B3cRK905TF47X2DMDX11EDe8100DX",
  "5L45I2X4X5cQX4B3cRK905TF47X2DMDX11EDe81084eM7B3I2X5L1K401004eM7B3I2X5L1K401004eM7B3I2X",
  "5L1K401025eM7B3I2X5LePK0500015eM7B3I2X5LePK0500015eM7B3I2X5LePK0500015eM7B3I2X5LePK050",
  "0035eM7B3I2X5LgUK050003C45X5LI2X4X5F47X25ThGX4B3DMDX1900CY8001B45X5LI2X4X5F47X25TB3DMD",
  "X1901IBY8100C45X5LI2X4X5F47X25ThGX4B3DMDX19027ICY8208CiGIB3I245DMDX17X25T90F4X4X5X5L0C",
  "Xa0000CiGIB37X25TI2X4X5X5LF445DMDX1901ECX8100CiGIB37X25TI2X4X5X5LF445DMDX1901ECX810824",
  "5kP31720100245kU7020004245lM31720100245lR702000K040AE0717231042301322E0E2321X42212a322",
  "10XL2210M22013220102201XU2212dM2210222E232321923218221212210XA2212X922120meWWcWZgWYWWW",
  "iWcqYyWaW+XWX+WW/Zyln+WWWWkWdmWZmcWWyZlWWXuc+Xuc+Xuc+Xuc+WWmeWc+WWc+jyxvtmWWWWWWXyWWWl",
  "jyZyWWkXtmWWyZlWyZlWyZlWyZlWWYWWZtmWyZ/uhmgL0YWnWWmWWWaXYWWWWWWWWWXWWaWWWWWWWWWWeWeWWW",
  "WXWYWWmWaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWWfWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWWmWWmWX",
  "WWWWWWmWWWWW00emWWWWWWWnWWWWbWWWYWmWYmWWWWWWYrgaWamXWWWmnWWeWYaWWmWWWmWWWmWWWmWamWWXWW",
  "XYWWWWWWWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWeWYeWWmaWWnWeWYmWW00YWWWYWWWWmWWWaWWWmi",
  "WWWkWWWgWebmsYugWWWWcWZmWXuYWWkXdWYWyYlWyYlWyYlWyYkWWYWWYkWXYla+fypmWWWWWWWyWWWdWyXyWW",
  "dWpmXWkXdmkXdmkXdmkXdWWmWWWpmWaWpWXoW00Z//+z//k////zx/+z////n///x+l/ul//////umZp/o/z//",
  "++y//l/xp/+///+///+///+//o///y//zv///////yz+eyls/zx+f///l/kl/t/zv//l///l///l///l/vl/+g",
  "t/+n/l/w///V0003B23456078AHI"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 96),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_forward_connect_subsumer : armIsa.Hints := _decH #[
  "Z43H1S0E0O0O0K3H160G0O8K0939160B0C1A0I0K09090909093F0F0A080F0G2I160I09092C2D160D09090I",
  "0J1I0J090P0A0N0P0B0C260G0H0K19090J1918061G0I0D0G1I0I0D0G1P1F1D0P0P0I0I3B0B0I06080J5H09",
  "0P0J2P0A3P0A0B1K0J0K0A080J5B0IB000000023475EHH2NP362005475EHH9SLO3NPB563039475EHH9SLOQ",
  "BUKONPP1I9Y6101B475EHH9SLOQBUKONPPXN8XOF29IBY6204000000214X2010001447YPNYTH5E04C002747",
  "YUK5EYTHZ49YPNZ6807C000747YUK5EYTHZ49YPNZ6807C006B47a1IZLFYUKZVB5EZNDYTHYPNZ68Z490BbG0",
  "08020CEZL2301020E1H2301020E1YL2301020E1622104Y151052A51052YeWdiWWaWkZWWkuWkXeWYWWWqaWW",
  "WWWXiWhWXuWeXkkubu50YWfXWWWWXWWeWWWXWWWWWW00nWmXWeaWWXaWWWXWaaYXWammWYWWmWaeWWmoWWXeW0",
  "0ZaeWWWcXYWcencaWWWWWWWmWWWWWeaYXWWuqWWdcWWv00d////+j+/z/lp//yp///z/ttxz/s+fdvZ+u/tl/+",
  "+h//zl/V00010"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_collect_and_sort : armIsa.Hints := _decH #[
  "b02I1O1Q1E17072H063S0S0V3D0N090N0K0G2P3B0B0K0G160K1C2B060K0C0H0K0K0K0K1B1A0H0G0J0H0G16",
  "0V1P592H0U0A0K0C093H160H0F0K0C0V0K0K0D0K0H0G1G0H0G0J0H0G0C0H0G270H0G1J1K0J1H1K0K7K090J",
  "0G3K0G0F0F0J06191D094D0G38083D5D0G38083D5D0G38083D590G3D0D0K090J0C39590G0K0C3D0D0K0C4D",
  "090K0G3D490G0K0C38080C0K0C28080K0C0J061H1H0949494H0K0H0J0C4H0K0CQ04CEFX26I481740100648",
  "6ICEFX2AQ8O3H7B60301BL7486ITDOSUNCEFX2AQ8OPV1KBXX8113DV9KHOSPVL7486ITDCEFX2UNAQ8O1KDXa",
  "8100DL7486ITDOSUNCEFX2AQ8OPVXGKKH0DXX8006BL7XUB486ITDOSUNCEFX2AQ8O1VBYG111BL7XUB486ICE",
  "FX2AQ8OTDOSY9V0BXe0000AXUB486ICEFX2AQ8OL7UNTD1FAu0100DL7XUB486ITDOSY9VUNCEFX2AQ8OYAP2F",
  "KDcG20C1ZP70100025ZVH6ICEZP7FX20500005ZP7CEFX2ZVH6I1K501005ZP7CEFX2ZVH6I19501035ZVHZP7",
  "aKF6ICE0500005ZP7ZVH6IaKFCE1K501005ZVH6IaKFCEZP71K501027ZVH6IaKFCEZP7aNKaR90700017ZVH6",
  "IaKFCEZP7aNKaR90700017ZVH6IaKFCEZP7aNKaR90700016ZVH6IaKFCEZP7aNK0600065ZP7ZVHaKF6ICE05",
  "00005ZVHZP7aKF6ICE2K9502013ZP7CEaKF0300005ZP7ZVHaKF6ICE1K501053ZP7CEaKF1K301003ZP7CEaK",
  "F1K30104020J1E2301a622G0XS22G02XS51XN51ZmWdpvyeWWXmWyWliWcWZmXziWWkZwydXzkZm+tXulYWWWu",
  "WbgrWmmWiWWWWWWWWtWWjuWmWWmWWcWaZsWkWcgL0YWXWWWWWWWaWYWWmWWeWaWYWWWeWWmWWWeWWWaWWWYWWW",
  "WeWmWWWWaaeWmaXWeWXWWYWWWYYWmWWXWmWWWWWWWW00XWWqWWWWWbYWXaWfWWaWYWXaWWbWWeWWWaWWWYWWWX",
  "WWXeaWgWWWWYYaWfYeoaWWmWXbWWXXafWWWmefWWmWWmW00YXmuiWWWamWiWdaWYWXmWyWWmcXuiZWycXmkZWu",
  "dWWYWeXWWWaWWWaWWWWWeWYZmWauWWWWWXWYWWfoWceWW00y/+Z/////nuXyd/b//p/v/yt//m//l///t///x/",
  "//z//ylp/X////xxt/jxkxt/+f/yn//zztj/y+/liZsl/+//V00010"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : armIsa.Hints := _decH #[
  "dB2A2L173H0G0H0A2K031H0X007070A151A101L5C06070A070A211706070C0M0M070A04070A04371A04040",
  "70A070A1H1E060J0639093909390939090K090J0C37070K0C1707080C4K0K0707091A0I0C3F07060I0C5K0",
  "K0K0C090C0I0C2D1A090C0I0C0D090C0I0C2K063B0B0F3D0709070N0G2P3707070G16091C2N06070C09090",
  "9090919160K0G071A0J0K0G3K3D070F070C2I1A080I160K0I1F0C0K0G2K1A080K160I0K0K0G0B060K0G5K0",
  "7070C0I0C0K0G2F1A080F160K0F0I0C0K0G1706070G170X01L072K0G0K0A2K031K0X007070A0K0706071K1",
  "E060J063H0H3H0H3H0H3H0H070H0J0C3H0H070C170607Q0017001022425M0200003429L5M17301003425ME",
  "7030005542X4LX20V3U524M502006X84V342U5X4LX200600082U54210201028X84U542V3X4LX20YDHYFE08",
  "00008X84V342YFEYDHU5X4LX201K801008X84V342YFEYDHU5X4LX201K80106542X4LU5YDHYFE18501007U5",
  "42V3X4LX20YDHYFE28I70203AU542V3X4LX20ZOIa7FYDHYFEa87289AY020A742X4LU5YDHYFE2Y0X0S2Y0Y0",
  "O3K8I70301CbC842X4LU5bKDbFBYDHYFEbDIbGF2Y0X0S2Y0Y0O19CmG113EbM9bBKbC842X4LU5bKDbFBYDHY",
  "FEbDIbGF2Y0X0S2Y0Y0O17EYY0100EbC842X4LU5bKDbFBYDHYFEbDIbGFc77bBK2Y0X0S2Y0Y0O0EmG007AcL",
  "942X4LU5YDHd7DYFEd9F2Y0X0S2Y0Y0O18Ab0104AcL942X4LU5bKDYDHYFEe9B2Y0X0S2Y0Y0O28IAG208242",
  "f900200022f9042020000342fILf9017301003f9042fL7030004142010000342gBEg9K1730100342gBEg9K",
  "17301020400E021X720312YE6cN51XWXmWZnuyiWXeWWWZWXaXWWWWesWWZmWWXYuWWniWzuWeWeWWZWYXxWdW",
  "YWWWWhWWXuWdWaZWaWiWWykdZWWgWWWtWWWWcWWXreaWWZWXr00YWXWWWWWWWeWWWXWemWeeWeWWWaWWXWaWWX",
  "WWWXWWXWWeWWWmeWWWWWWWaWYWWYWWWmWaWWWWmWeWWWWWWYWnWWWWWWYWnYeWWWWXWemW80XWWqWWWWWbaWWe",
  "WWaeWaaeamWWYfWWoYWWWoWWWmWWomamWWeaamWeWWeYeXamXamWfWYeWYWeWbWWWWWXfWemXWYYWWWenaWXWe",
  "WWaeW10mYXmuiaWWWWWWXWWWWWWWWWYWWfmWWWWeWWWaWiuWWWWWmXWWavWZaWWWWWXWWauWZWWnWmWaWmicZX",
  "WWWWWWZWWeWYWWWWWWWWXWWW00dty/+Z/////mt+/k//tl/ntlskz/xb/+xxxt+xzx+//+w/s/+lltsXxd//lv",
  "dyo/yo//b/vl/x/d/m/////yb/k/z/xxb//kzt/z/k//tl/T0000823456078"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 256),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_forward_collect_and_sort", [i64], [i64]), 16),
   (("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_forward_check_clause", [i64, i32], [.bool]), 384),
   (("kissat_forward_connect_subsumer", [i64, i32], []), 160),
   (("kissat_forward_reconnect_irredundant", [i64], []), 224)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_remove_duplicated_binaries,
    hint_kissat_forward_flush_large, hint_kissat_forward_dense_roundtrip,
    hint_kissat_forward_reconnect_irredundant, hint_kissat_forward_scan_literal,
    hint_kissat_forward_check_clause, hint_kissat_forward_connect_subsumer,
    hint_kissat_forward_collect_and_sort, hint_kissat_forward_subsume_during_elimination]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
