module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X9))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 6 .w64), (.slot 3 .w64),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.slot 4 .w64), (.slot 7 .w64), (.slot 5 .w64),
  (.slot 2 .w64), (.slot 1 .w64), (.flag LeanQbe.T.Arm64.ArmCond.le), (.slot 9 .w64),
  (.slot 8 .w64), (.slot 15 .w64), (.slot 14 .w64), (.slot 13 .w64), (.slot 10 .w64),
  (.slot 0 .w64), (.slot 12 .w64), (.slot 11 .w64), (.slot 18 .w64), (.slot 17 .w64),
  (.slot 16 .w64), (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X8)))]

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

@[expose] def hint_vg_rd32 : armIsa.Hints := _decH #["13000010000000700000"]
@[expose] def ext_vg_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr32 : armIsa.Hints := _decH #["000010000000700000"]
@[expose] def ext_vg_wr32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd16 : armIsa.Hints := _decH #["2300000010000000F00000"]
@[expose] def ext_vg_rd16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr16 : armIsa.Hints := _decH #["14100010000000F00000"]
@[expose] def ext_vg_wr16 : List (SigEntry × Nat) := []

@[expose] def hint_vg_rd8 : armIsa.Hints := _decH #["2300000010000000F00000"]
@[expose] def ext_vg_rd8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_wr8 : armIsa.Hints := _decH #["14100010000000F00000"]
@[expose] def ext_vg_wr8 : List (SigEntry × Nat) := []

@[expose] def hint_vg_popcnt32 : armIsa.Hints := _decH #[
  "C120200020000000200000000000000000iH0d/V00000"]
@[expose] def ext_vg_popcnt32 : List (SigEntry × Nat) := []

@[expose] def hint_vg_expected_mask : armIsa.Hints := _decH #[
  "D230304020103010300040004001001000110000005000jsaH00000"]
@[expose] def ext_vg_expected_mask : List (SigEntry × Nat) := []

@[expose] def hint_vg_clear_marks : armIsa.Hints := _decH #[
  "I3405260506170708585857250706193725094000000013614052153010036140521530100361405215301",
  "000ZiWXtjxkuWXG0XWWnWWWWWWWe20mWemWWWWWYa10XaWepavcfXWG0kl/kl/////vtT00000"]
@[expose] def ext_vg_clear_marks : List (SigEntry × Nat) := []

@[expose] def hint_vibesat_export_vin1 : armIsa.Hints := _decH #[
  "bG4203060A0B0B0C020D0205020202021E07040604181F08081F08081F08081F0508060912180509120806",
  "18750806091205091G123H060I0I013J021K13060L0J0H060B25050D150M03080645050D150M0305080709",
  "160L0505050L020C0H21060N1202110I090N263G170442030I0902020205053J0J0J0K090I09511405090I",
  "090H010L05090I090905090I09120305090I09080L0O0005090I092L0L010N0E010C0O0O000D0101060101",
  "0L000L0201I00302100303AEP4QDBP7OEBA5RMS6T8U15A0100ADBBAOEP7EP4Q5RMS6T8U15A0100ADBBAOEP",
  "7EP4Q5RMS6T8U15A01068EPBAOE4Q5RMS6T8U080000AEP4QDBP7OEBA5RMS6T8U15A0100AEP4QDBP7OEBA5R",
  "MS6T8U15A01069BAOE5RMS6TEP8U404Q2CN90200CBAOE404QYDGYF2YFV5RMS6TEP8U3CNOC0301CBAOE5RMS",
  "6TEP8U4QYUKYDGYFVYIO2CNC0204EYGCYHNBAOE5RMS6TEP8U4QYUKYDGYFVYIO0E0000IBA4QYUKOEYDGYFVY",
  "IOYHNZ3J5RMS6TEP8UYRJYMIYGCYS218IamW0100JYGCYHNBAOE5RMS6TEP8U4QYUKYDGYFVYIOYRJYMIYS2Z3",
  "JZ6B287JYmW0209Ha6X0BA4QYUKOEYDGYFVYIOYHNZ3J5RaAHa9CMS6TEP8U1IH010366T5RaRCEPaSN8U2OE6",
  "0200BaSNBAaUGOE5RMSb076TaRCEP8U3O0IB0303EaSNBAaUGOEb4IbKJ5RbLKMSb076TaRCEP8U3O05Ea030H",
  "86Td0O5RaRCEPd1EaSN8U08000O0200192351B8341362373334YO224322321C43133010205412241A2242H",
  "221002210X0224412316ZN4337214163283063142224102260522730427328204273282B22356224662237",
  "922171bE51YWWWWWWXiWWyWWebWWYWZWWWWWWmuWYZWWWmyWbWWWbgrWWWXWWaaaaWWeWW10aWWWXWWaWYWWeW",
  "WeWWWmWWWYWWWWWfWeWWWWWWaaoWWaWaWmWWWWWnWXWWWWWWaWWW00XaXWWWWoXaXWoeYfXamaoWamWWfWmYXW",
  "WmWeamaYaWaemYYfWWYWYWgWWWWaWmWqWWWWYoWYWK0maqWWWWWWWWWWWWWWWWWaWYieWWWWWWWXWZWWWmWeWW",
  "XXWWWimWWWXWWWWYWWWYWWWWWWZfa00Z/yoy///+xypy+fluayodoh/o///b+/xy/+//do/oZt/qk/vvj//v/v",
  "/X////p+l+Z////uh/v+70mW008B9ABCD02EFG5"]
@[expose] def ext_vibesat_export_vin1 : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_wr16", [i64, i64, i32], []), 0)]

@[expose] def hint_vg_check_base_recs : armIsa.Hints := _decH #[
  "X96O1C041R0R1212160303030304030L060R04320202100D0406080808040E09140R100D000A003X11H098",
  "00100010068NCCAO5I6G7K1H6010278NCCAO5I6G7KEH070001A8NCCAO5I6G7KEHJJGRHE0A0002A8NCCAO5I",
  "6G7KEHJJGRHE0A000298NCCAO5I6G7KEHJJGR0900039AO5IVR8NCC6G7KEHJJ2AE90202CX70AO5IVR8NCC6G",
  "7KEHJJX3EX800C0004080F80560G30B1A2094120C4120A40fuWWaWWWWYWWWWWWWW50YWWWWWYWWeWWWWmaaW",
  "WW00XWYWeeXaXbWWmgeoYrWWG0eaWWWmWZWWWWWWWWe00Xy/x/llytzr/+/Zkxur/+V0000B9ABCD02EFG5"]
@[expose] def ext_vg_check_base_recs : List (SigEntry × Nat) :=
  [(("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_rd32", [i64, i64], [i32]), 0)]

@[expose] def hint_vg_check_clause_evs : armIsa.Hints := _decH #[
  "YU421H0212030E0H0H10111G1O39030I06030A0A1406020L090H0H0230140L020I0L021A1E0D0O0O140212",
  "1006100A04022714020H0O022H2C0I0I0D220M030413060C040G1E0202130A0A090C020204020G1H0H0912",
  "040K021006090210067001000101G5JHHHX2D2DPPOPT4C4X37X4FX59X6NGNX7LUJS3NKRG0302LRKSR5JHHH",
  "X2DPPOPT4C4X37X4FX59X6NGNX7QNLUJSX3AVIX4E0L000CGX4X85JHX2DPPT4C4X37X4FX59X6NX7LUJSQNRK",
  "Y5X91GGXWW0100LYKXAY2R5JYJOLUJSYIQX4X8HX2DPPTQN4X3RKY5X9XGX0XQV7X4FX59X6NX72GHLXmW1202",
  "MYKXAY2R5JYJOLUJSYIQX4X8HX2DPPTQN4X3RKY5X9XGX0XQV7X4FX59X6NX7YNH1GMXmW1101PYKXAY2R5JYJ",
  "OLUJSYIQX4X8HX2DPPTQN4X3RKY5X9XGX0XQV7X4FX59X6NX7YNHYLGYQCYRI1APuXmW110V083840930C1024",
  "023F6223D46239E523AG1A3533443E936137DC209492309I2314020942221D2223E0232442004120A40221",
  "2123C4422422226F843B133E322432221432235G224BH224292241122283224C882902E92D72GA02216182",
  "902E92D72GA0ZWuWhWWWWWWYyWWWWWbgW00YWWeWWeWWXWoWWWWWWWWWWWWWWWeYYWWW00XWWWfWmaWmaeWmqf",
  "eeWWmaaXXWeqWbXaXXWWY00eXYaXXWWWWXaeWXWWWaWcWimWWWWWWm00Xz///j+lt+ltl+ktjll/+/ntzz/ct/",
  "nztmn//xV000GB9ABCD02EFG5"]
@[expose] def ext_vg_check_clause_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_arena_next", [i64, i32], [i32]), 0)]

@[expose] def hint_vg_check_bin_evs : armIsa.Hints := _decH #[
  "XC421G021H02120K02020H0H041A0A12121A1I0D060A0A1402200H040H2214021A1K020K04000J0004120H",
  "0O0920010001009GV7N4Q5EHKHX09GLHLX81O9010D060F605309102334020G4743213153230E620B4120C4",
  "1200412024B20E4D2054I2242242512E00hWWWWWWWW00eYWWWWWWWWWWWW00aWeeWmaXXeWWmW00YWWXWWaWW",
  "eXW00l/p/dd+/nzzl/+//V0004B9ABCD02EFG5"]
@[expose] def ext_vg_check_bin_evs : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_vg_check_deriv_steps : armIsa.Hints := _decH #[
  "b84210021A021C021002100I0E02020A020C0A02020707070C020802070C01010H1K111E05040400300L22",
  "121N0N021212020403060608020202020A0L044202021D0406011704092K0K021I02121O0K0I0I0K040A09",
  "2202021D21060101012G0O090A09010K02121O0K040A092O02021D21060101012G0O0O090A09240O0O0422",
  "0202100D04060101010411040A090413010301020902220406312104070913010301020924000400D00100",
  "01001NX421X510210HXIEX9C5JXCHOXAXJX99TX7UXEKXEPNINX4ATX87X8XBJXCXGX33X6A2H0307NXIEX9CX",
  "EP5JYJX5NX4ATX8XBJXCXPX2XNX6Y5QY70Y7X7X7UY8SXGX3OXAXJX99TXCHXQVYEXD2OGN0200OXIEX9CXVS5",
  "JXQVY5QYEXDY7X7Y3NXCHOXAXJX99TX7UXEPYJX5NX4ATX8XBJXCXPX2XNX6Y8SXGX34OGIAOe0402SXIEX9CY",
  "NGYTRXVS5JXQVY5QYEXDY7X7Y3NYPAXCHOXAXJX99TX7UXEPYJX5NX4ATX8XBJXCXPX2XNX6Y8SXGX3YMO0SXW",
  "0004TXIEX9CZHX0YTRXVS5JXQVY5QYEXDY7X7Y3NYPAZEX8XCHZLKOXAXJX99TX7UXEPYJX5NX4ATX8XBJXCXP",
  "X2XNX6Y8SXGX32GOTXW4206TXIEX9CaKX0YTRXVS5JXQVY5QYEXDY7X7Y3NYPAaHX8XCHaLKOXAXJX99TX7UXE",
  "PYJX5NX4ATX8XBJXCXPX2XNX6Y8SXGX32GOTXW4207OXIEX9CbGGYJX5NX4AT5JX8XBJXCXPX2XNX6Y51Y5QY7",
  "0Y7X7X7UY8SOXAXJX99TXEKXEPXCHXGX30O0000NXIEX9CbGGXEKXEP5JbJOYJX5NX4ATX8XBJXCXPX2XNX6Y5",
  "QY7X7X7UY8SXGX3OXAXJX99TXCH2RAN0202QXIEX9CbGGbQ0XEKXEP5JbJOYJX5NX4ATX8XBJXCXPX2XNX6Y5Q",
  "Y7X7X7UY8SXGX3OXAXJX99TXCHbMAbR00Q0005NYJX5XIEX9C5JXCHOXAXJX99TX7UXEKXEPNX4ATX8XBJXCXG",
  "X3XPX2XNX6Y51Y5QY70Y7X7Y8S0N0000MXIEX9CbGGYJX5NX4AT5JX8XBJXCXPX2XNX6Y5QY7X7X7UY8SOXAXJ",
  "X99TXEKXEPXCHXGX317M010XQ080960E30C10D43237462004123H4223FB022477223HD2365223B96C3C638",
  "33I83511703D7523910223902324523441233402214063412372690228432213C63EA3G73A442242140042",
  "44B2245222173223C72304522406231DK2240422D1022D16226B32304222406231DL2240422D1022D1B22F",
  "G02212022131225602256G221892233C42152641224D02263122490224H242BF3D3S42152641224D022631",
  "22490224H242BF3D3A42BF21E0aWZiWcWWmWWYWWWWWWWWWcWiWWWWWWWuXmWWWWnmeWWWWWWWWmuWYqWWWWWW",
  "00XWWaWWWWaWWWeWWWWWWWWYWWWWWaWWWaWWWWWmWWWWWWWWWWWWWWWWWWWWWWWW00mWYeWYmYWaWaemYgWaeW",
  "XaWXXWYeWWYeWaaWfWWWbWaqWqWreWWYWmWWWWWWW00XaWYWWWWWWYWWcXWWWXYWaaWWXWWWeWmuWeWemWWWuX",
  "yWaWeeWWXmZgamW00Zh/+g/vl/w/vht/pk/xh/tl/yt/zz/vl//vd/tt/b///r/st+p+rd//vw////////V000",
  "JB9ABCD02EFG5"]
@[expose] def ext_vg_check_deriv_steps : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

@[expose] def hint_vibesat_verify_vxg1 : armIsa.Hints := _decH #[
  "YH5L0I0A0L140211120204021E021R0210021H02140303030314000C01010R0105010L0A0A010201010507",
  "0707070L0A0H01050707070L0406041808780B06093809341J0J13030I09021J3J141I0913140480030210",
  "0305CNE4V5O7NOEX0X0KQ6JX1HBAUSRR0CY0007CY2SX0X0KQ4V5O6J7NOEXCCNEY0AY1H0C4000CNE4V5O7NY",
  "0AXCCOEY1HY2SX0X0KQ6J18CXW0100CNE4V5O7NY0AXCCOEY1HY2SX0X0KQ6J1BCXW010A7Y2SX0X0KQ4V5O6J",
  "7N074000BY2SX0X0KQ4V5O6X87NOEXCCY1HY0A1IB4101DY2SX0X0KQ4V5O6X87NOEXCCZ2IY1HY0AZ4J0D400",
  "I080B80F60C30D152324A23311209422004220241234422314B22413221372244Q2343XO230CA22C052004",
  "12014A22C0622130mWeiWWWWWWWuWbgrWWWWWWWWWXWWWWWWbW00YWaWWWeWWfaeWmWWWWWWWWWWWWWfamWWWW",
  "W00faYYWWaqXWWaWgWWWWbWeWmWYWWaogWWXWaH0aWWWmWWWeXWWWaWWdWlafnWWWWWWWWW40Z//jtvx//odz/",
  "/p/X////mvl+l/v/xsxh//z/sD000599ABCD02EF"]
@[expose] def ext_vibesat_verify_vxg1 : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), 256)]

@[expose] def hint_vibesat_commit_vxg1 : armIsa.Hints := _decH #[
  "ZJ54031I244A0A0A101J0J170718040O09040O090A00000A030303030O090G0K0002040O0920030448180B",
  "0B08083B1B0F0F0B083B1B0F0F0B083B1B0F0F0B0708060948180B0B080709020105230E0E0E090O090E11",
  "0E01040G0G0A0J0J230323030O090O09020207022O0910120L1303200300C00100010214C01000054C7R5H",
  "6NCI1O52107AQJ4C7R5H6NGOCIRJXAAU70Aq5003DQJXKX0XIK4C7R5H6NGOXHGCIXJX8RJXAA1EDYeL102EQJ",
  "XKX0XIK4C7R5H6NGOXHGCIXJX8RJXAAXOE0EYeL001EQJXKX0XIK4C7R5H6NGOXHGCIXJX8RJXAAXOE0EYeL00",
  "0EQJXKX0XIK4C7R5H6NGOXHGXOECIXJX8RJXAA17EaeL100EQJXKX0XIK4C7R5H6NGOXHGXOECIXJX8RJXAA17",
  "EaeL105EQJXKX0XIK4C7R5H6NGOXHGCIXJX8RJXAAXOE0EYeL00584C7R5H6NCIGOa9AaBJ08c200A14C01000",
  "4080060F30E1024Y7431130452241Y822400mfWWgWeWWWWWWWWaWWWWWWXkWWYyXkWtWhmWWWWWWWWWWYfeyc",
  "G0YWeaWmWWmWeWWaWWWWeWWaWWWWWWWWWWYWmWYWWWmaWWWWW00YnWaWWeYgWbWWWYeYWWaWWYmWWWWWWWWWnW",
  "fWXbgWfYeWWWe50ZWWWWaYWeeaaYYXXWmWWWWWWWmWWWWYiW00dz/uz/p//dvZ/n+Z/vlx//p//ul////////+",
  "y/blynZ/bvl///lL0002B9ABCD02EFG5"]
@[expose] def ext_vibesat_commit_vxg1 : List (SigEntry × Nat) :=
  [(("vg_popcnt32", [i32], [i32]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 864)]

@[expose] def hint_vibesat_xorgauss_wasm_fuel : armIsa.Hints := _decH #[
  "S3303031504150415041503081115030L090601010L640L0L023303071001000109020H3X3234318304327",
  "31133H060830610I414356368040H30I43228612265120840XeenY00mWWWWWW00XYqYYqXYaeL000Z///nut",
  "vWtzxtkL00070"]
@[expose] def ext_vibesat_xorgauss_wasm_fuel : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 160),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32]), 384),
   (("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]), 976)]

@[expose] def hint_vibesat_xorgauss_wasm : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_vibesat_xorgauss_wasm : List (SigEntry × Nat) :=
  [(("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), 1040)]

@[expose] def hint_vibesat_preprocess_m6 : armIsa.Hints := _decH #[
  "Y7300410031A13031004130004000310041004330300041303030001065004100413040004000410030410",
  "0310031303030004000400030003530004000400032304000400040003700100010824E5X802000024E5X8",
  "02000224E5X802000724E5X802000714E01000E14E0100040209492301X120A4XT22100XaWWWWWWmmaWWWe",
  "eoamWWWZWemWYWeH0aaWWWYYWWWWaWWWWWWWWWW00aoXeaoeWWYfarYYYnaYnXWWWYYqomXYaoeqY4000d////",
  "sxylsxl//xjsXxxwztuzz///xwcu/zxsxkdxN000129A"]
@[expose] def ext_vibesat_preprocess_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1376),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect", [i64], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 928),
   (("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1056),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_compacting", [i64], [.bool]), 0)]

@[expose] def hint_vibesat_simplify_m6 : armIsa.Hints := _decH #[
  "J40041310041003131004000423040004000400500100010034E6X05203000124E6X002000414E01000414",
  "E01000502094223131230102210F22310mWemW10aWWaWWa80ebWoXXYXW4000/xln+xzzxz/N000219"]
@[expose] def ext_vibesat_simplify_m6 : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_eliminate", [i64, .bool], [i64]), 1232),
   (("kissat_compacting", [i64], [.bool]), 0),
   (("kissat_compact", [i64], [i64]), 928)]

@[expose] def hint_vibesat_search_m6 : armIsa.Hints := _decH #[
  "YF2303I004300313030003000302040201060013040203020106020201060214140003000D0J0I0I000010",
  "04000209000000040209000013040004020600020004000013041300030000000013043004900100010214",
  "E3IJA1030314E3IJA103035SITJUA4EX600500045SITJUA4EX6012501134SITJUA4E0400024SITJUA4E040",
  "0024SITJUA4E04000444ESITJUA04000302094XP2301422100d//wb0000YXeWWWmgWmemgWnWYYWWnamWaYm",
  "efaqmmWWWWA0eWWWWWWWWWWWWWWWWWWWWWWWWWWW00/xyl//k/Z+lY/Z+b/xx/+zsxxtu/ljss+/////300014",
  "9ABC"]
@[expose] def ext_vibesat_search_m6 : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1376),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_restarting", [i64], [i64]), 64),
   (("kissat_reorder", [i64, i64], [i64]), 288),
   (("kissat_rephase", [i64], []), 672),
   (("vibesat_simplify_m6", [i64, .bool, .bool], [i64]), 1264),
   (("kissat_decide", [i64], [i64]), 96),
   (("kissat_restart", [i64], []), 160),
   (("kissat_switch_search_mode", [i64], []), 128),
   (("kissat_analyze", [i64], [i64]), 1168)]

@[expose] def hint_vibesat_solve_bytes_wasm : armIsa.Hints := _decH #[
  "R630303000900090000000B0L010502131407130304331000251300200100010944AOX8PETX01040105020",
  "A4K43013270209452318G22810YoWYWWWWWW00aWmWWWWW00YWgnaYXaL0Xeo00Z/+//x/YztvuoL000329A"]
@[expose] def ext_vibesat_solve_bytes_wasm : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 944),
   (("vibesat_preprocess_m6", [i64, i64], [i64]), 1408),
   (("vibesat_search_m6", [i64], [i64]), 1424),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_vibesat_solve_bytes : armIsa.Hints := _decH #[
  "XJ530303080908090808080B0L0105061808080XE0XE0L0XE060XE0B0F090XF0XF0D0B060B0F0F1B101F0D",
  "0F0B0B061B0B7B0F060L3B0L500100010644052L187258402079XBX2R84052L187X1XEX6XFX6X80900009X",
  "BX2R84052L187X1XEX6XFX6X81B901009XBX2R84052L187X1XEX6XFX6X81F9010DX8230J8239I0G3473143",
  "5132336837K33638H020I40A263241215232286022H81223202384040H42692A263241215232286122483A",
  "2632412152322860E2742412152322862K72J00XeXmWgrgWWWmWWWWWWWWW00mXWWWWWWmYXYYWWYWWW00eWq",
  "WWWWmeWWnXWWXYXaL0mYWWWeeWWWeembmXeo00Z///d+Z///+ld/+iawlzvuoL000A0"]
@[expose] def ext_vibesat_solve_bytes : List (SigEntry × Nat) :=
  [(("vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64]), 1472),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16,
    hint_vg_wr16, hint_vg_rd8, hint_vg_wr8, hint_vg_popcnt32, hint_vg_expected_mask,
    hint_vg_clear_marks, hint_vibesat_export_vin1, hint_vg_check_base_recs,
    hint_vg_check_clause_evs, hint_vg_check_bin_evs, hint_vg_check_deriv_steps,
    hint_vibesat_verify_vxg1, hint_vibesat_commit_vxg1, hint_vibesat_xorgauss_wasm_fuel,
    hint_vibesat_xorgauss_wasm, hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6,
    hint_vibesat_search_m6, hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_arena_next", [i64, i32], [i32]), 0),
   (("kissat_has_binary", [i64, i32, i32], [.bool]), 0),
   (("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 192),
   (("kissat_new_binary_clause", [i64, i32, i32], [i64]), 208),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]), 864),
   (("kissat_lucky", [i64], [i64]), 1376),
   (("kissat_sparse_collect", [i64], [i64]), 400),
   (("kissat_compact", [i64], [i64]), 928),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32),
   (("kissat_probe", [i64, .bool], [i64]), 1200),
   (("kissat_compacting", [i64], [.bool]), 0),
   (("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_eliminate", [i64, .bool], [i64]), 1232),
   (("kissat_classify", [i64], []), 0),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 992),
   (("kissat_restarting", [i64], [i64]), 64),
   (("kissat_reorder", [i64, i64], [i64]), 288),
   (("kissat_rephase", [i64], []), 672),
   (("kissat_decide", [i64], [i64]), 96),
   (("kissat_restart", [i64], []), 160),
   (("kissat_switch_search_mode", [i64], []), 128),
   (("kissat_analyze", [i64], [i64]), 1168),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 64),
   (("kissat_parse_dimacs_body", [i64, i64], [i64]), 944),
   (("kissat_extend", [i64], []), 16),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48),
   (("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_fixed_bytes", [i64], [i64]), 0)]

/-- Zero-stack helper bounds `f0..f8`. -/
@[expose] def vgHelperExt : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_wr16", [i64, i64, i32], []), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_wr8", [i64, i64, i32], []), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

/-- Stack bounds for `f9..f12` (`vibesat_export_vin1..vg_check_bin_evs`). -/
@[expose] def vgPhase3Ext : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 160),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128)]

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
