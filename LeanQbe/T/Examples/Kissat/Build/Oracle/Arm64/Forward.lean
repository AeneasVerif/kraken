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
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X11))]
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
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.flag LeanQbe.T.Arm64.ArmCond.le),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X15))),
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

@[expose] def hint_kissat_remove_duplicated_binaries : armIsa.Hints := _decH #[
  "Z82000111213141526170707080839090A091B2C5D0E1A0F0F0C17060G070607070A0707170A0C0F37070C",
  "0F0C0727061F0C3H0C0C0C770H0I0C2G070J0C3E160E5E160E5E160E5E160E2H0E0J0C3E160E2H0C0C070J",
  "0C1H0H7E0D0J0C3E0C07070709070K1L0C0L0CL00170010077091B24MD3F4H51L70102AQ8D3B2X194MLL91",
  "70F4H52IKA0200BQ8X19B24MLLD370F4X3BH5913IHKB0302GXDEQ8X19B24MLLD370F4X3BH591X8HXCDXGFX",
  "9K0GuW0002GXDEX8HX9KQ8X19B24MLLD370F4X3BH591XGFXHF0GmW0002GXDEX8HX9KQ8X19B24MLLD370F4X",
  "3BH591XGFXHF0GmW0004FXDEQ8X19B24MLLD370F4X3BH591X8HXCDXGF1KFuW0102FXDEYGKQ8X19B24MLLD3",
  "70F4X3BH591X8HXCD0FmW0005CZ5I4MLLZ6KX1991Q8B270D3F4H50C0000CD3B2Z5IX194MLLZ6K91Q870F4H",
  "51HC0100CD3B2Z5IX194MLLZ6K91Q870F4H51HC0103DD3B2Z5IX194MLLZ6K91Q870F4H5ZBH0D0001DD3B2Z",
  "5IX194MLLZ6K91Q870F4H5ZBH0D0001DD3B2Z5IX194MLLZ6K91Q870F4H5ZBH0D0001DD3B2Z5IX194MLLZ6K",
  "91Q870F4H5ZBH0D0003DD3B2Z5IX194MLLZ6K91Q870F4H5aJH0D0002C7091B24MD3F4H5LLZ6KX19Z5IQ80C",
  "0000C4MLLZ6KX19Z5I91Q8B270D3F4H51EC0100C4MLLZ6KX19Z5I91Q8B270D3F4H51EC010687091B24MD3F",
  "4H5LL080001020010uWbgrWWWWibmWcYyuhpXkibmWWW/iWWvWXmWZmXWWWWaWpXqZmWwr90aaaeWeWmWWWWWa",
  "eWmXWWeWXWWaWWmWWnWWWmeWeWYYWXWWmafXWWWWWWWWW00YYWWWaWgWWWWbYaWeWqWaWWmWYWWeWqemWWgaWa",
  "aXXWWqWeYamnWYWmWXWW00XYWeXWWWaWmWaWmYYWeeXXWaaWmYWWhaWWeWWmmXuWWWWWWWXWmXnWWW00Xvv///",
  "p/X////mxp/l+Z/t/+//x//l+ZkW/lZt/ttzz/+t/lxs+z/x+//z//V0000823456078"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 128)]

@[expose] def hint_kissat_forward_flush_large : armIsa.Hints := _decH #[
  "XF2N0N1B1I161K0K0K08083E0E060E0C490H160C0K0K0C2D0C1C0K0J0C1K0K7K090J0C3K0C0K0K0K0E0K0F",
  "0C0K0K1H0C9000000001470100004BI9B477N1F401015BI9B477NEF05000179B477NEFQEJ8BI1D701007QE",
  "BI9B477NEFJ82KD702048BI9B477NEFQEXCDJ808000089B477NEFQEXCDJ8BI1K8010089B477NEFQEXCDJ8B",
  "I1H801000aWWWXmWgrgWWWXmWpWWyWb90XWaWWmXWWWWWWemYWWWeWWW00mYWWeWqWWWWgaeXXWYaWWe00YaWm",
  "YWWWeXWWmeXWWieW00+/v//d+Z////Xtlyb/xt//lV00000"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_forward_dense_roundtrip : armIsa.Hints := _decH #[
  "bK2E0E0A170A170A1H1D1O1B141P0P3C0K0K0K0808390906071N090Q0C4F0I160C0K0K0C0F0F0C0C1K0A0C",
  "0R0C2R0C0G0C0C0K0K0K3M0C2C3F0I160C0K0K0C0F0F0C0C1C270J06190909OK090J0C1707073K0C261707",
  "07033L0H0H0307070J0709061G0K0E0G0K0K0E0G1F0E0D0F0F0K0K3I0I0K0609062K070F0J2F0A0I070607",
  "0A09062I0K1H0H0L07070J0709061G0K0E0G0K0K0E0G1F0E0D0F0F0K0K3I0I0K0609062K070F0J2F0A0I07",
  "06070A09062I0K100CL000000038427EKOGHO4RPMBID3MK780300742SMID7EGHO4TK0700029427EKOGHO4R",
  "PMBIDU72MK90201BX48KOGH7EU7XE9MBID42O4RP2MNB0200DX48KOGH7EU7XE9O4XFQRPXDNMBID422MKDq02",
  "0FCYMMYNNKOGH7EU7XE9MBID42O4RP1KC0107442O4SMID0400006SM42ID7EGHO41K601006SM42ID7EGHO41",
  "K60105342O4SM1030101642O4SMaR0b3LaV306XG001742O4SMaR0b3LaV3b5H07ZG001A42O4SMaR0b3LaV3b",
  "63b5HbB9bA70AbG000A42O4SMaR0b3LaV3b63b5HbB9bA70AbG005E42O4SMaR0b3LaV3c3KbOEb63c1Ib5HbP",
  "DbB9bA70EXnG005442O4SMaR0040001642O4SMaR0b3LcUH06XG001942O4SMaR0cVLcUHd37b3Ld4909b0000",
  "942O4SMaR0cVLcUHd37b3Ld4909b0005D42O4SMaR0dSKdHEcVLdQIcUHdIDb3Ld49d370DXi0003020214230",
  "9L22900ZWWWWiWXmWyWWWWWWWWXmWWWcWWuWkWWWWWWWdWWqWyWWdlk+zzuWWWaWWWpWWyWWWcWWYWWWfmYWyW",
  "WrgnY10eWWemeYXWWaWWWWWWmWWWWaeaXWmWYWWWWWWeWWWWWWeWWmWWWWWWWWWXWmYWWWWWWWYWeYWeXWWWWW",
  "WWmWWWW00aWWaeaXWmWYeWWXWeenWWWYaYWmeWXaWWWmaaemWWaWaWWgWWWWWWWWqWmgXXWYaWXYnebXebWmmX",
  "WaWWeWWae80XYWWWaeWnYieWWWWWmWWnWWWYaWencaWWWWWeZaWWWimXZbcgiqvWWWWWWeXWWimWWWWWWWWaWm",
  "WWieWWWWW00Z/p//pltz+l/vd//z/lkz///vtx+/d/yp//+/ttk///t/p//X///////+d+/eyb/xt/zwzlrzlq",
  "kY/z/t//l//tlF00016234560"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_flush_binary_watches_impl", [i64], []), 96)]

@[expose] def hint_kissat_forward_reconnect_irredundant : armIsa.Hints := _decH #[
  "Z72S1M9K06270A050509300L0H0L070G2D3I0I070G160K1C2I06070C0K0K0K0K0K111A0J1H273T4K3T070C",
  "090707000705044K0K07070J070H061G0E090G0E0E090G1F0D0I0F0F09093E0E09060H0J5H07030C0F0J2F",
  "0A3F0A0E070J070A0H0J5E09030C130C0K0GG0000000038M6S422KE3020288M6S42U0P5Q9VLLE1K8Z8113A",
  "X0HKK8M6SLEP5U0Q942VL17As0100A8M6S42U0P5Q9VLLEXH7KK0AZ80024XV18M6S420400027XV18M6S42U0",
  "P5Q907YG0007XV18M6S42VLU0P507XG0009XV18M6S42U0P5Q9Y4HVL179gG1038XV18M6S42YT4VLYS5U0138",
  "bG1009XV18M6S42YT4VLYS5U0YU309bG0004XV18M6S42040001AXV18M6S42YT4VLYS5U0YU3Z2K0ArG002DX",
  "V18M6S42YT4VLYS5U0YU3Z3KZ2KZ8HZ770DXbG000DXV18M6S42YT4VLYS5U0YU3Z3KZ2KZ8HZ770DXbG007HX",
  "V18M6S42YT4VLYS5U0YU3a09ZLDZ3KZUEZMIZ2KZ8HZ770HqbG001020210ZsWWWWkZWWWzmWyWWWWWWWZmWWW",
  "zukwWmWWcWaZsWkWWl/A0aXWWmWWnWmYWmeeWWaWWWWWWaYWWWWWmWWWWoWWXWmWWWWWYWWW00YWmWeWWemeXW",
  "eaaWWYeWWWeYYXYWWWWfWWmWfWWWmefWWmWXXWW00XoaWWWcXYWWinYieWWWWWXXmaWWauYeWWXWYWWfoWceWW",
  "W00Xx+l/d//c/lz/lpp//vd///lxxzx////b/+//j/y+/liZsl/zz//V0000923456078A"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_scan_literal : armIsa.Hints := _decH #[
  "b1641318111U0M07070700003P0P0A0B0G27160I070I2C2F160F0I0I0D0J1J07070V0P2C6I0D160X0220Q0",
  "V0209090K160A163O0G0F065B2N0A1N0T0A0B2N060A0K0I0I0O0I0I060C0J4B2N0A0B3N0N0B3B2N0A0B3N0",
  "N0B3B2N0A0B3N0N0B3B2N0A0B3N0N0D0B0J1C0C4D2N0A0D3N0N0B0C0C1D0C770A0C0A0C570C570C0C270C0",
  "I29060I060C29060C460C6K070Q0C1C0K0J0C1K0K7K090J0C3K0C0K0K1K0P0K170VN001H00101CO0IU4EG1",
  "7MC3856X1A45X2E8TP1DCqG100DO0IU4EG17MC3856X1A45X2E8TPVB2IDDqG2046XRPIU4EG17MO04VQ7H6G4",
  "00CXRPIU4EG17MO0C3856X1A45X2E84VQ7HCXeG404IYEVYDQY2HXRPIU4EG17MO0C3856X1A45X2E8Y17YC2Y",
  "5I0Icga0003IYEVYDQXRPIU4EG17MO0C3856X1A45X2E8Y2HY17YC2Y5I29LIcbY0200ME8YTFYEVYDQY17Y2H",
  "XRPC37M85IU6X1A45X2YRO4EG1O0YH9YIKYC2Y5I2LDMZmwe0201NE8YTFYEVYDQY17Y2HXRPC37M85IU6X1A4",
  "5X2YRO4EG1O0YH9YIKYC2Y5IZ0D1LNZmwe0105JZOIE8YTFYEVYDQY17Y2HXRPC37M85IU6X1A45X2YRO4EG1O",
  "01BJXqm0100JZOIE8YTFYEVYDQY17Y2HXRPC37M85IU6X1A45X2YRO4EG1O01BJXqm0100JZOIE8YTFYEVYDQY",
  "17Y2HXRPC37M85IU6X1A45X2YRO4EG1O01DJXqm0103KZOIE8YTFYEVYDQY17Y2HXRPC37M85IU6X1A45X2YRO",
  "4EG1O0ZSD0KXqm0001KZOIE8YTFYEVYDQY17Y2HXRPC37M85IU6X1A45X2YRO4EG1O0ZSD0KXqm0001KZOIE8Y",
  "TFYEVYDQY17Y2HXRPC37M85IU6X1A45X2YRO4EG1O0ZSD0KXqm0001KZOIE8YTFYEVYDQY17Y2HXRPC37M85IU",
  "6X1A45X2YRO4EG1O0ZSD0KXqm0004KZOIE8YTFYEVYDQY17Y2HXRPC37M85IU6X1A45X2YRO4EG1O0bUB0KXqm",
  "000I3e2H4EdVV0300018e2H4EdVVXRPG17MO0IU178X01008XRPIUe2H4EdVVG17MO02Q78Y02028e2H4EdVVX",
  "RPeF7G17MO008Y00009e2H4EdVVXRPeF7G17MO0IU1K9Y01009e2H4EdVVXRPeF7G17MO0IU1I9Y01040607B0",
  "09091L431C30DXU22E0822F10meWiWYrgmWWWZuWWZWWuWuWZsWdiWWZsWWWkXtWWWdWxmkXtWyZkXucyWWWWX",
  "mYZkWdaaWufmuWWbmXiWkWgL0aWeWWWWWYaWWaYWaWWmWnWWYWWeaWWeaWWeWYXWWaWWWeWWWmWWXWWXWWWeYm",
  "mWWWWWWWWWWWWWaWXWWWW00YWbWWWWYnYWWoXeYoWeWemWXWWbYmWaYmWaWXemWYWWWaWWWeWWWmWeqWXaXeeW",
  "amfeWYmXWaeWYWWoWWW00XXWaWmWWYWeWXeWWXWWeWeWXoWZaWWXoWWWdWpWWeZmfudWpmkXdWyYiWWeWWmWWc",
  "WZWWmeWmXmXWmeaWcbW00Z///v/m////ujv/+xzlwh/l/k//z//rw//pwl/t/zkl/x///t///l//+//ct/ztyl",
  "l/s/jl/w/z/talxZ+x///V0002823456078"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : armIsa.Hints := _decH #[
  "dR3710131M140S0202073L160GB6093T0X3090J6E3T0A0K0X309070C0717070K0707060J5H2E0A0H3E0E0H",
  "4H2E0A0H3E0E0H4H2E0A0H3E0E0H4H2E0A0H3E0E0K0H0J1C5H2E0A0H3E0E0K0C1A0I5906776H0C0I090E0C",
  "1707062A41160A012A060X4011A060X40M0C260J592949294929492E090J1C572E0C0717070K0717070706",
  "0J5H2E0A0H3E0E0H4H2E0A0H3E0E0H4H2E0A0H3E0E0H4H2E0A0H3E0E0K0H0J1C5H2E0A0H3E0E0K0C1A270A",
  "070K3H0H0707066H063I170C1X00A0A0A0J0669095D095D095D0E090J0C670E0C1A07470703101A0A07470",
  "70L0713173K0G0K0A2K021K0X007070A0717070L070K23173K0G0K0A2K021K0X007070A0717070L07XB001",
  "700102AB3I245DMDX17K7X25S90F42X5LAa02105B3I2X5L45X4X505G000BX5L45DMDX190I2X4X5B37X25SF",
  "41X4Bo0100BB3I2X5L45X4X5DMDX17X25S90F4297BeG2154Y67B3I2X5L1K401004Y67B3I2X5L1K401004Y6",
  "7B3I2X5L1K401025Y67B3I2X5LY9K0500015Y67B3I2X5LY9K0500015Y67B3I2X5LY9K0500015Y67B3I2X5L",
  "Y9K0500035Y67B3I2X5LaEK0500025B3I2X5L45X4X505G000BF4I245X5LX4X57X25SB3DMDX1901X4BYG101",
  "Cb0X4X5L45I2X4X5B3905SF47X2DMDX11X6CaG110Cb0X4X5L45DMDX190I2X4X5B37X25SF43EI9CXa0362AX",
  "5L45I2X4X5B3905SF47X2DX12X4KAY8200BbUX6X5L45I2X4X5B3905SF47X2DX12X4MBaH201Dc2X4X5L45I2",
  "X4X5B3905SF47X2DX1bUX6c3M11DYaG111Dc2X4X5L45I2X4X5B3905SF47X2DX1bUX6c3M11DYaG115DX5L45",
  "I2X4X5cQX4B3cRK905SF47X2DMDX11EDe8100DX5L45I2X4X5cQX4B3cRK905SF47X2DMDX11EDe8100DX5L45",
  "I2X4X5cQX4B3cRK905SF47X2DMDX11EDe81084eM7B3I2X5L1K401004eM7B3I2X5L1K401004eM7B3I2X5L1K",
  "401025eM7B3I2X5LePK0500015eM7B3I2X5LePK0500015eM7B3I2X5LePK0500015eM7B3I2X5LePK0500035",
  "eM7B3I2X5LgUK050003CF4hGX4I245X5LX4X57X25SB3DMDX1900Cb0001B45X5LI2X4X5F47X25SB3DMDX190",
  "1IBY8100CF4hGX4I245X5LX4X57X25SB3DMDX19027ICb0201DF4hGX4I245X5LX4X57X25SB3DMDX190i071I",
  "Db0106CiFIB3I245DMDX17X25S90F4X4X5X5L0CXa0000CiFIB37X25SI2X4X5X5LF445DMDX1901ECX8100Ci",
  "FIB37X25SI2X4X5X5LF445DMDX1901ECX8108245kO31720100245kT7020004245lL31720100245lQ702000",
  "K040AD0717231042301322D0E2321X42212a32210XL2210M22013220102201XU2212dJ2210222D23232192",
  "3218221212210XA2212X922120YXWWWuWjeWeWWXmWwmhmWmZuaWduWZyln+duWWWWydmWZmcWWyZlWWXuc+Xu",
  "c+Xuc+Xuc+WWmeWc+WWc+jyxvtmWWWWWWXyWWWljyZyWWkXtmWWyZlWyZlWyZlWyZlWWYWWZtmWyZ/uhmgL0eY",
  "aWYWWWWmaeWWWWWWWWWaWWmWWWWWWWWWXWXWWWWXWYWWmWaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWW",
  "fWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWWmWWmWXWWWWWWmWWWWW00XYWWWWWWWYaWWWWqWWWeYWWgWWWWWWWgre",
  "mWmXWWWmnWWeWYaWWmWWWmWWWmWWWmWamWWXWWXYWWWWWWWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWe",
  "WYeWWmaWWnWeWYmWW00eWWWeWWWYWWWWmWWYXmWWXuWWXeXWsYuhXeWWWWiZmWXuYWWkXdWYWyYlWyYlWyYlWy",
  "YkWWYWWYkWXYla+fypmWWWWWWWyWWWdWyXyWWdWpmXWkXdmkXdmkXdmkXdWWmWWWpmWaWpWXoW00l//xt/zx//",
  "//tl/xt///+d///lv//X///////YWkl+/z//++y//l/xp/+///+///+///+//o///y//zv///////yz+eyls/z",
  "x+f///l/kl/t/zv//l///l///l///l/vl/+gt/+n/l/w///V0003B23456078AGH"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 96),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 128)]

@[expose] def hint_kissat_forward_connect_subsumer : armIsa.Hints := _decH #[
  "Z23H1P0E0Q0Q0K3H160G0Q8B0939161A0I0B09090909093F0F0A080F0G2I160I09092C2D160D09090I0J1I",
  "0J090O0A0K0O2N0C260G0H091I0I0J1I1B061G0D0F0G1D0D0F0G1O181F0O0O0D0D3N0N0D060B0J5K0I0O0J",
  "2O0A3O0A0N1K0J0K0A0B0J5N0DC000000023475EHH2KO362005479PLQ5EHH3KON5O3006479PLQ5EHHQN2KO",
  "6O2029479PLQ5EHHQNUBOKPO1I9YO101B479PLQ5EHHQNUBOKPOXL8XMF29IBYO204000000214X2010001447",
  "YPKYTH5E04C002747YU95EYTHZ4IYPKZ6B07C000747YU95EYTHZ4IYPKZ6B07C006B47a1DZL8YU9ZVN5EZNF",
  "YTHYPKZ6BZ4I0BbG0080209DZI2301020D1H2301020D1YL2301020D1622100fWWzmWWmXuiWXxWXubWWeWWY",
  "mmWWWWWYuWsWZmWnkkubu50eXaeWWWWYWWmWWWaWWWWW00YaYWaXWmWWamWWWaWmmeaWoaWWaWXWWemWXYWWXe",
  "W00inWWWWuaeWvYaumWWWWWWYWWWWWWmeaYWXneWdcWWv00/////vtx/tz+l//ol///t++/lt+xpolodzn/k//",
  "zx//zl/V00010"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_forward_collect_and_sort : armIsa.Hints := _decH #[
  "aC2I1B1N1E12022H0637070V3F0Q0D0Q0K0G2U38080K0G160K1C28060K0C0H0K0K0K0K1U1A0J160V185D2H",
  "0T0A0D3H160H091K0C0V07070F071G0J0C2P1H0G1J1K0J1H1K0K7K090J0G3K0G020F0J06191D094D0G3808",
  "3D5D0G38083D5D0G38083D590G3D0D0K090J0C39590G3D0D0K0C4D090K0G384K0G39090C29090D0C0J061H",
  "1H0949494H0K0H0J0C4H0K0CU04CEF26I4O1P4010064O6IAN8BCEF23HPU60301BLP4O6ICEF2TFO7AN8BUQP",
  "V1KBXn0113DVDKHO7PVLPTF4O6IAN8BCEF2UQ1KDaX8100DLP4O6ICEF2TFO7AN8BUQPVXGKKH0DXn00027XUU",
  "4O6IAN8BCEF21P70102BLPXUU4O6ICEF2TFO7AN8BUQ1VBXY0111BLPXUU4O6IAN8BCEF2TFO7Y5V0BXe0000A",
  "XUU4O6IAN8BCEF2LPUQTF19Au0100DLPXUU4O6ICEF2TFO7Y5VAN8BY68UQ29KDag0201ELPXUU4O6ITFO7Y5V",
  "AN8BY68UQCEF2Y8K19EXYG1061ZDP0100025ZJH6ICEZDPF20500005ZDPCEF2ZJH6I1K501005ZDPCEF2ZJH6",
  "I19501035ZJHa8FZDP6ICE0500005ZJH6Ia8FCEZDP1K501005ZJH6Ia8FCEZDP1K501027ZJH6Ia8FCEZDPaB",
  "KaF90700017ZJH6Ia8FCEZDPaBKaF90700017ZJH6Ia8FCEZDPaBKaF90700016ZJH6Ia8FCEZDPaBK0600036",
  "ZJH6Ia8FCEZDPcFK0600025ZJHa8FZDP6ICE0500005ZJHa8FZDP6ICE2K9502013ZDPCEa8F0300005ZJHa8F",
  "ZDP6ICE1D501006ZJHa8FZDP6ICEd9D0600033ZDPCEa8F1K301003ZDPCEa8F1K30101020I10XuWZvy+aWWW",
  "iZm+uWiWZm+sWWdXzkZm+tXulhmydnWWWiWYrgmeeWZWWWWWbuXtWYWmWWcWaZsWkWcgL0XWWmWWWWWWYWXWaW",
  "WmWeWaWWaWWeWWWaWWWYWWWXWWWWaWeWWWWYYaWfaWWmWXWWWeoWWXWmWWWWWWWW00mWgWWWWWYnWWmYWWeWaW",
  "YWWYmWaWWWYWWWXWWWWmWWqYWbWWWWXXYWaoWWeWWqWWafWWWmefWWmWWmW00XWuicWWWXaXmkeWaWXmkWWeZW",
  "ycXmkZWudXmiZmWXWaWmWWYWWWXWWaWWmyWpWWWWXWYWWfoWceWW00kl/X/////uy/+/x//d/p/x//ul/t///x",
  "///z///+//+dv/m////zzx/sx//cl+t//tj/y+/liZsl/+//V000012"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : armIsa.Hints := _decH #[
  "cH2A2L173H0G0H0A2K031H0X007070A151A10135C06070A070A211706070C0M0M070A04070A04371A04040",
  "70A070A1K1E060J0639093909390939090H090J0C39090H0C17070D0C4H0H0808091A3F08065H0H0H0C2I1",
  "A0I190C1B0C2H0638080I3F070B070N0G2O3707070G160H1C2N06070C0H0H0H0H0H1B16071A0J3I39070H0",
  "70C2F1A0D0F160I0F1H0C2I1A0D0I16090I08065I0H0H0C271A0D07160I07190C1H0G1706070G170X01L07",
  "2K0G0K0A2K031K0X00K0K0A0K070607171E060J063H0H3H0H3H0H3H0H0K0H0J0C3H0H0K0C170607U001700",
  "1022425M0200003429L5M17301003425ME7030005542X43X20VLU524M502006X84VL42X43X20U50600082U",
  "54210201028X84YDKYFEX43X20U542VL0800008X84VL42YFEYDKX43X20U51H801008X84VL42YFEYDKX43X2",
  "0U51H801065YDKYFEX4342U51D501007YDKYFEX43X20U542VL2DB702018YDKYFEX43X20U542VLZOB1D8010",
  "1AYDKYFEa68X43X20U542VLZOBa5F2D9Am0201BYDKYFEa68X43X20U542VLZOBa5Fa991DBm01047YDKYFE42",
  "X43U52Y0X0P2Y0Y0Q3HD970301Cb2DYDKYFE42X43U5bAFb58b39b6I2Y0X0P2Y0Y0Q1HCo0113EbCBb1Hb2Db",
  "AFb58YDKYFEX43b39b6I42U52Y0X0P2Y0Y0Q17Em8100Eb2DYDKYFE42X43U5bAFb58b39b6IbT7b1H2Y0X0P2",
  "Y0Y0Q0Eo00028cBBYDKYFEX4342U52Y0X0P2Y0Y0Q1D80103AcBB42X43U5YDKcP9YFEcRH2Y0X0P2Y0Y0Q1DA",
  "b0102AYDKYFEdN8cBB42X43U5bAF2Y0X0P2Y0Y0Q2D9Aa0201BYDKYFEdN8cBB42X43U5bAFdQ92Y0X0P2Y0Y0",
  "Q1DBa0104242eJ00200022eJ042020000342eSLeJ017301003eJ042eV7030004142010000342fLEfJ71K30",
  "100342fLEfJ71K301020400D021X720410aWcWWkdZnmWbWWWWiWamaWWWWesWyWYbmWniWzuaYWWWuWmkuXuW",
  "mWWbmdWkaZWaWiWWykdZWWgWWWtWWWWcWWXreaWWZWXr00eWaWWWWWWXWWWWaXYWXXWYYWWWmWWWWaWWXWWYWe",
  "WWaYWWWWWWWYYWmaWWWmWWWmWeWWWWWWYWnWWWWWWYWnYeWWWWXWemW80aWYmWWWWWqmWXWWWnWWmnXXWWWeWe",
  "WWYWWWmWXeaWWYXXaWYWWYXXWeYWYWeWYWeWbWWWWWXfWemXWYYWWWenaWXWeWWaeW10YWecZXmmWWWWWWaWWW",
  "WWWWWWYWiWWWmWWaWiuWWWaWeWXceWvWWWWWmZWcWnWmWaWmicZXWWWWWWZWWeWYWWWWWWWWXWWW00+/p/ul//",
  "//+Y/xzx/+z/+czzy+z/l/ltlxzx+//zlt/pxzzmkv//xyy/lx/x/l/x/d/m/////yb/k/z/xxb//kzt/z/k//",
  "tl/T0000823456078"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 208),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 208),
   (("kissat_forward_collect_and_sort", [i64], [i64]), 16),
   (("kissat_forward_flush_large", [i64], []), 64),
   (("kissat_forward_check_clause", [i64, i32], [.bool]), 336),
   (("kissat_forward_connect_subsumer", [i64, i32], []), 160),
   (("kissat_forward_reconnect_irredundant", [i64], []), 224)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_remove_duplicated_binaries,
    hint_kissat_forward_flush_large, hint_kissat_forward_dense_roundtrip,
    hint_kissat_forward_reconnect_irredundant, hint_kissat_forward_scan_literal,
    hint_kissat_forward_check_clause, hint_kissat_forward_connect_subsumer,
    hint_kissat_forward_collect_and_sort, hint_kissat_forward_subsume_during_elimination]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 128),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_unwatch_large", [i64, i32, i32], []), 0),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 208)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
