module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X20))),
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X24))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X28))),
  ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X8))),
  ((XRegOrSp.reg (XReg.X12))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X13)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.gpr ((XRegOrSp.reg (XReg.X0)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.gpr ((XRegOrSp.reg (XReg.X22)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.slot 7 .w64), (.slot 6 .w64), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 1 .w64), (.slot 3 .w64), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X11)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.flag (LeanQbe.T.Arm64.ArmCond.le)),
  (.flag (LeanQbe.T.Arm64.ArmCond.gt)), (.slot 2 .w64), (.slot 0 .w64),
  (.flag (LeanQbe.T.Arm64.ArmCond.lt)), (.gpr ((XRegOrSp.reg (XReg.X12)))), (.slot 9 .w64),
  (.slot 8 .w64), (.slot 10 .w64), (.slot 14 .w64), (.slot 13 .w64), (.slot 12 .w64),
  (.slot 11 .w64), (.gpr ((XRegOrSp.reg (XReg.X13)))), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.gpr ((XRegOrSp.reg (XReg.X14))))]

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

@[expose] def hint_ar_rd32 : armIsa.Hints := _decH #[
  "E1000110112021303010002000303000f400000XgW00d//V00000"]
@[expose] def ext_ar_rd32 : List (SigEntry × Nat) := []

@[expose] def hint_ar_next_word : armIsa.Hints := _decH #[
  "8201104110001110110023000202A2300040102000Y5000G0e00Z/+V00010"]
@[expose] def ext_ar_next_word : List (SigEntry × Nat) := [(("ar_rd32", [i64], [i32]), 0)]

@[expose] def hint_ar_aalloc : armIsa.Hints := _decH #[
  "E3112050607070708070205000303100130010005000nWG0ee00/+iwV00000"]
@[expose] def ext_ar_aalloc : List (SigEntry × Nat) := []

@[expose] def hint_u64_mul128 : armIsa.Hints := _decH #[
  "M21030200070102030006000600070607010302030000000000000XgmW00d///V00000"]
@[expose] def ext_u64_mul128 : List (SigEntry × Nat) := []

@[expose] def hint_ar_cmul : armIsa.Hints := _decH #[
  "87009020910061000040A3423333003243110805106021120414242203222000f00000000Z/V00050"]
@[expose] def ext_ar_cmul : List (SigEntry × Nat) :=
  [(("u64_mul128", [i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_cadd : armIsa.Hints := _decH #["9520500010011021300000f00000080Z/P00000"]
@[expose] def ext_ar_cadd : List (SigEntry × Nat) := []

@[expose] def hint_ar_csub : armIsa.Hints := _decH #["9560800010110061000000f00000080Z/R00000"]
@[expose] def ext_ar_csub : List (SigEntry × Nat) := []

@[expose] def hint_ar_cneg : armIsa.Hints := _decH #[
  "A33030A0001001103110001040400010o00000000d/J00000"]
@[expose] def ext_ar_cneg : List (SigEntry × Nat) := []

@[expose] def hint_ar_cfrom_small : armIsa.Hints := _decH #[
  "7210B0112001301000Y80000010/R00000"]
@[expose] def ext_ar_cfrom_small : List (SigEntry × Nat) := []

@[expose] def hint_ar_cpow2 : armIsa.Hints := _decH #[
  "C280800000000000332031100101412301020102030135l//////////+0oW000010fO0d/y100000"]
@[expose] def ext_ar_cpow2 : List (SigEntry × Nat) := []

@[expose] def hint_ar_pnum : armIsa.Hints := _decH #[
  "F651104080201010102070004040A01300330100300243563027203003708297030001040610130G0Xa40Y",
  "YmWo20mW00Zxud+hR00000"]
@[expose] def ext_ar_pnum : List (SigEntry × Nat) := []

@[expose] def hint_ar_pch : armIsa.Hints := _decH #["44C130B011002310020004000H000X+T00000"]
@[expose] def ext_ar_pch : List (SigEntry × Nat) := []

@[expose] def hint_ar_pvarint : armIsa.Hints := _decH #[
  "F6C1200020606090906071A010804012003301003002435D307120301040710130eW80eWW00YamW20ZW00d",
  "xo//R00000"]
@[expose] def ext_ar_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_ar_parse_aig : armIsa.Hints := _decH #[
  "XE38030B130B130B130BPB040E0F030G0B0H0H4G0G2I00200A0A0B78003J051E0B2J0I6A08020503073302",
  "02030H05400130010K5X9F4K5L6MQE11501007X9FQEX4I4KXKH5L6M21J7G2055X9F4K5L6MYKE20H5G20A06",
  "0830910A0H20B3520C3520D3520E3520F322301X920B322031M20B30yWWWWWdWWWXXXgmWWWWWWWWen00aWW",
  "WYeWYWXaWWWWWWWWWofaoeWW00YWWfeWYXWaWbeWWWXWqWWWWWXYa90ciWWWWWZWWWWaaWaaWWWWWWWWW00l//",
  "v//al/xy/t/rl///yWt/////zxtD0001998BDGEACF"]
@[expose] def ext_ar_parse_aig : List (SigEntry × Nat) :=
  [(("ar_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("ar_pch", [i64, i64, i64, i8], [.bool, i64]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("ar_pvarint", [i64, i64, i64], [.bool, i64, i32]), 0)]

@[expose] def hint_ar_parse_art_header_and_tables : armIsa.Hints := _decH #[
  "aJ4B11MB0B040A130B1B08130B0A04130B130B081B030410010B047A040A030303530303033003030M0302",
  "0105002000002000002000002000200000200000I00A000A000A000A000A000A000A000A000A000A000A00",
  "0A000A000A0A130B3B0303030503331313131M0308030B3A0304033301010B03330B033M0308130B3A0301",
  "0401330A010301310B03130B033304031M0308B00130010EA4LUNSOQPOQMMK1KRISX0013A010E74LXT1MMK",
  "2KRO0OQ07000J14L01000014L1M1010234LbHMbJ003000314L01000014L1M1010224LcAM02000514L1M101",
  "0224Ld8M02000L02090C2301223212233122311020814234122351223612237122200122021220352231N2",
  "231N221422243122415222512226122270XXuWekWyWWYWZmXuZmWWWaofuWWWeWWWWWWWWaofaoeaYYXWmeWW",
  "qmffeWbgrWWWaYaWWaaeWWWWWWWg90eWWWWWWWWWeWeWWWWWWYWaWWWWWfWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWfaofaoW00aWaXWXWYWnWeaWYWXWYeYYWWWWeaXYofaofaofWWWWWWWWWWWWWmWWWWWWg",
  "mWWgWYfemWgnfYrWWWWWWW20eWWYWiWWWWXmWuvmWWWWWWWcWWWWWWWWWWWWWWWWXWmWeaYWfeWdWWZWWWWWWW",
  "WWWWWWWWWWWWWWWW00l////n/tz/ykx+z/ln/x/z/ulxu////dtzwxjsxjsxj////////////+Z//////W///h",
  "/xik//Wzjwr///////R0008298"]
@[expose] def ext_ar_parse_art_header_and_tables : List (SigEntry × Nat) :=
  [(("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_aalloc", [i64, i64], [i64]), 0)]

@[expose] def hint_ar_mcmp : armIsa.Hints := _decH #[
  "J26010B0B11120B0442170B01040803080308032001300103366504311311000YyWq00aWWWX00YeWgWK0aW",
  "W00vavl/h+700000"]
@[expose] def ext_ar_mcmp : List (SigEntry × Nat) := []

@[expose] def hint_ar_mhas_from : armIsa.Hints := _decH #[
  "F3907082202023605060007081C330A3036143791035110361437920735232013001001E51ZmWZm00aeWW0",
  "0eYaWW40XmWns00dlxql/N00000"]
@[expose] def ext_ar_mhas_from : List (SigEntry × Nat) := []

@[expose] def hint_ar_sigbit : armIsa.Hints := _decH #["41303030300000000060V00000"]
@[expose] def ext_ar_sigbit : List (SigEntry × Nat) := []

@[expose] def hint_ar_msig : armIsa.Hints := _decH #[
  "81G0B1314531M0L042001M0010125G4J2ML21202020D0620800kWG0mWW40eWa20cW00dd/tR0000498BD"]
@[expose] def ext_ar_msig : List (SigEntry × Nat) := [(("ar_sigbit", [i32], [i64]), 0)]

@[expose] def hint_ar_mvanish : armIsa.Hints := _decH #[
  "F262B471A01090809310B01080712043001300100350436612341014504366A2044003X183213303163040",
  "2030082122032612400kWYy60mWWWWWW00eWnWaaW80cWWi00dd+z/tt/F00040"]
@[expose] def ext_ar_mvanish : List (SigEntry × Nat) :=
  [(("ar_mhas_from", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_ar_munion : armIsa.Hints := _decH #[
  "Q4L0I440409043D0A070808333008050J0G0G030G330J330G6H1M4064E9I8L6F5K7T4769M6E400AB6C9DM4",
  "E9I8L6F5KA77T0AZG002AB64E9I8L6F5KDMC9A77T0AS00284E9I8L6F5K7TDMC93GJ38E341080H40F30A10C",
  "02X751051XuykWWzuWdWW00XWeY00YWYmmaX80uicXWiuWZWW00X////uZ/w+/tzF0000A98BDGEACFH"]
@[expose] def ext_ar_munion : List (SigEntry × Nat) := [(("ar_sigbit", [i32], [i64]), 0)]

@[expose] def hint_ar_compact : armIsa.Hints := _decH #[
  "X7303U003V203X0100B5000000106020204570749074907490007040457000400060D0D0X1000810005014",
  "31D101004GVBUNX0432DX1402017GVBUNX043SX1RDX4607Y00009GVBUNX043SX1RDX46X62X31109Y01009G",
  "VBUNX043SX1RDX46X62X31109Y01000XWWWWlWWlZu+dmWdWtjvR0mWeWYWWWWWWWWWWWWW00eWaWXeWWWWWXW",
  "WYWWW00uWXWaXmiZWmfpWZWuO0d/Z/p/yd/////z//x///V00000"]
@[expose] def ext_ar_compact : List (SigEntry × Nat) := []

@[expose] def hint_ar_sort_combine : armIsa.Hints := _decH #[
  "ZH2T1H1F233G1J0B040B433333300304054005150T382B5K033M031I0L553333030303000000001A030732",
  "03172L0B0B03134E1503150K050K0K0X2050E0E0L3505303000000031310101011X3300I0M300I0L05830I",
  "0L0515830I0M0503080L0F0E054K480M3030000000010101011X4303E05K00130010078HHGJJ6TAX54X24X",
  "607800076T8HAX54X24X6HGJJ107110076T8HAX54X24X6HGJJ107110678HHGJJ6TAX54X24X61I781015HGJ",
  "J6TXJT4X63HF05430164X24X6XKHHGJJ6T2LE6X020184X24X6XKHHGJJY0K6TXSE3MIL8Z0340BYEL4X24X6X",
  "KHHGJJ6TXSEY0KYDIYCM0Bg10027YEL4X24X6XKHHGJJ6T1E7Y1100BYEL4X24X6XKHHGJJ6TXSEY0KYDIYCM0",
  "Bg1003BXLFXKHHGJJ6TXJTZP0ZPX5XM3XMR4X61LBG101CXLFXKHHGJJa3EZVKa0X26TXJTZPX5XMR4X63LMIC",
  "bG370Fa5La7Ia6Ma0X26TXJTZPX5XMRXLFXKH4X6a3EZVKHGJJ0FcWN003Ca6Ma0X26TXJTZPX5XMRXLFXKH4X",
  "6a3EHGJJ1ICm5110Da6Ma0X26TXJTZPX5XMRXLFXKH4X6a3EZVKHGJJ2LIDXm5232Ba0X26TXJTZPX5XMRXLFX",
  "KH4X6a3EHGJJ2MIBe2232A8HHGJJXHIcBR6TAX5cCF4X24X61EAbG111C8HHGJJcJKXHIcBR6TAX5cCFcFE4X2",
  "4X61LCx8110D8HHGJJXHIcBR6TAX54X24X6cCFcFEcJKcNL0DdnG007043000I0F232FXK22I0XN40E1080P43",
  "20311Z82319XC22911dQ5GZnuWXxmkyWWW/mWZ+WZmkWkydkWWWWWdfWWayWWdkZayycWWXuWddddWWhsL0YWW",
  "WYWWWWWWWaWWWWWWWWWWWoWWeWWWWWWWeWWWmWWWWemmWmWWWWWYWW00mWXWWWXWWeWmWXYWWaWWWmWWWWfWWa",
  "YWWWqWWaWWWeWWWeaeeWgWWWWXfWW00XmucivmciWeWjmWXsWXmcZcjpcWWWWWZWWWWaWvpcXWWiWWWWuXZZZZ",
  "WWXm00kl/z///z//ikl/zv//t//+/////juWtx//+t//t///l///ltld/X////yb//V0003B98BDGEACFHI"]
@[expose] def ext_ar_sort_combine : List (SigEntry × Nat) :=
  [(("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_gallop : armIsa.Hints := _decH #[
  "X45E0K0M0C230303031X70L0G0C630303031X70106090C28032M0M0M230303031X7030L0G0803400130011",
  "038I5H4J2EK302004AK8I5H4J4LGEM4040538I5H4J2LG302010A0E20A40C30G10D01XN51iWWWWiWWZ00mWW",
  "WWXWWWeW00eWWWnWmWaaW80XZbmWWZaWWv00le//+y+//pt/F0000898BDGEAC"]
@[expose] def ext_ar_gallop : List (SigEntry × Nat) := [(("ar_mcmp", [i64, i64], [i32]), 0)]

@[expose] def hint_ar_merge_products : armIsa.Hints := _decH #[
  "YF40014L2I2K2E3M1G1J1H20301X11X895023F023202020045353205021589492929010605150209060D05",
  "3A05310101011A05310A2011023207172B0B0F0X0043232210X20X0043131212111111111010X004C00000",
  "0003434R9X91134100JXAX1XAX65T434R9X9X8XAELXCX8XCN6V6PX1HNEVJKKTGHIRM41X2DX0Jv4400NXI1X",
  "JX2XKDXAX1XAX65T434R9X9X8XAELXCX8XCN6V6PXLX0X1HNEVJKKTGHIRM3UF0Ncf0301N434R9X9ELX8XAXC",
  "X8XCN6V6PXLX0X1HY5UVJTGRMY6FHINEKKXAX1XAX65TY703X26DNYWWZ4300NY6FXAX1XAX65T434R9X9Y70X",
  "8XAELXCX8XCN6V6PXLX0X1HNEVJKKTGHIRMY5U316DNZY8301QY91YA6Y6FXAX1XAX65T434R9X9Y70X8XAELX",
  "CX8XCN6V6PXLX0YBDX1HNEVJKKTGHIRMY5U12Qif0101PY6FXAX1XAX65T434R9X9Y70X8XAELXCX8XCN6V6PX",
  "LX0X1HNEVJKKTGHIRMY5UYBDYJ211PZY8100PY6FXAX1XAX65T434R9X9Y70X8XAELXCX8XCN6V6PXLX0YBDYJ",
  "2X1HNEVJKKTGHIRMY5U216PZY8204OZK6ZLDXAX1XAX65T434R9X9X8XAELXCX8XCN6V6PX1HNEVJKKTGHIRMX",
  "LX0ZJX2Y5U0OZaG002KZLDELX8XAXCN4R6P9X9XLX5Y6FZJX2X1HVJTGHIRMXAX65TNEKKY5S0KYWY8002OZLD",
  "XAX1XAX65T434R9X9ELX8XAXCX8XCN6PX1HVJTGRMNEKKXLX5Y6FZJX2aL0aK1HI0OXo800U043100H1043500",
  "J002201X2230K1237L44381393F22280833134336732M0I0402132342762K02012L72J52M2Y22248083663",
  "4732M33N020301G2662742K02012L72J52M22N302274522K03C2662012L72J52M22N352201322N33234702",
  "030422M2022J512201082742K02012L7082742K02012L7082742K02012L7G22M2022J5X32219222192ZE51",
  "051XffskyWgkkWWYkhWyWXuWWWXpdp+WdWWZpmlrkwrxjtI0YWWWWWWmWWWYWWWWWXaWYXWYWWWWWWWeWWWWWW",
  "WWWWWW00XWWWWWWeWWWXYmWWYWoWXemXWWWWWaWaeWWXWWWWWWWW00aeWWWaWWWYWWiWimWWWWWWXaWZWWvnmW",
  "WcWWeWX00X/y//////d///yw///x+x/zkWy/////s/tl//z////////V000AB98BDGEACFHI"]
@[expose] def ext_ar_merge_products : List (SigEntry × Nat) :=
  [(("ar_sort_combine", [i64], [i32]), 128),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_apply : armIsa.Hints := _decH #[
  "bJ331112171K1G333F20302H1T0B601B0L052303030E1L053X203030I0L052A0B503000030205100K02170",
  "7050G0G021707050I030I1305100305030005000503055B5303030G03101202031A0L05090B0L05521A070",
  "40L05020D0807040L050D320B07040L05020B07040L050304032J07040L0513260333033L2G2J1F4362330",
  "3030H23110I0532220A0J050I0522172B0B0J050I05020T3G2L2502311L0L0L1202020212370222121E020",
  "20F0F050I05050I05F001300100A4MHGFKDN7O5X9X5TX5XBBP9Q2X2IAX6200EFKHGX5TX5XB5X9X0X6PFIJX",
  "3H4MDN7OBP9Q3X2ILEJ307CFK4MDN7O5X9Y4X2X5TX5XBBP9QY5IHG13CYWH100E4MY5IHGFKY4X2D7DN717O5",
  "X9X5TX5XBBP9Q232EmC205BFK4MYOKDN7O5X9Y4X2X5TX5XBBP9Q0BX1004B4MY4X2X5TX5XBFKBP9Q5X9DN7O",
  "YOK16BaG100DFK4MYOKDHDN7I7O5X9Y4X2X5TX5XBBP9Q2LJDa1203HFK4MYOKDHDN7I7OZSLaG9515X9a4GY4",
  "X2X5TX5XBBP9Q267HXu120H24MY4X22EF20200K4MY4X2cS2cSXCcLJcLXDcIGcIXEcA0cAXAcFLcFXFX5TX5X",
  "BFKBP9Q5X9DN7O3EFIKamW0300K4MY4X2cSXCcLXDcIXEcAXAcFXFX5XBcVIFKdD3dDX5dF1dFSBP9QdAH5X9D",
  "N7O3JEFKaWm0305NdJEdKF4MY4X2cSXCcLXDcIXEcAXAcFXFX5XBcVIFKdDX5dFSBP9Qe4Re3X6dAH5X9DN7Od",
  "IJ0NmYW0004PeCTdJEdKF4MY4X2cSXCcLXDcIXEcAXAcFXFX5XBcVIFKdDX5dFSBP9Qe4Re3X6dAH5X9DN7OdI",
  "JeGG2L3PnWaW1210PeCTdJEdKF4MY4X2cSXCcLXDcIXEcAXAcFXFX5XBcVIFKdDX5dFSBP9Qe4Re3X6dAH5X9D",
  "N7OdIJeL30PXWaW100Q02080BA372354343360391020D0I23AH02301J2210cJ2380423B9223CB223DD623E",
  "0G224E54333320D82DD2BC29B2HA3221412265C82DD2BC29B2HA1431130004311300P22081221622237D22",
  "0022211B82DD2BC29B2HA782DD2BC29B2HA0eWWWWoikWmXuXtWWWXiWWuWhXxpwxkkcWWcWWWWWdWWWWWtWWW",
  "aXWyduWWWemYWeWZtWWWkWWuXkXjxkvgL0eXWWWWWWYWWmWWaWWWeWWeWWWWWWWWWXWWWeWYWWXWWaWWYWeWWW",
  "WWWWWaWWWWWaWWWYWWeWXWWWWWWWW00amoWWWWWWWWeWWYfeWaoWaWWWWWWWWWWoWeaoXamWoeYfWXaamWWWeY",
  "XaYYWmYWYWWYnWWaWWoWaWWWWW00uWWacaWuWZWWWWWWWWWWinmWfYcYWWYWWWWWZWWWWWZWWWWWcWWWWmXWWe",
  "vWWfpWWacWceWaWauYWW00d//o+h////////l//vbl/oh/p/////////+f/lohyo/+flvb/yto////lxytvu+Z",
  "x/v//wy//p/+h/t/////V000FB98BDGEACFHI"]
@[expose] def ext_ar_apply : List (SigEntry × Nat) :=
  [(("ar_sigbit", [i32], [i64]), 0),
   (("ar_mhas_from", [i64, i32, i32], [.bool]), 0),
   (("ar_compact", [i64], []), 0),
   (("ar_mvanish", [i64, i64], [.bool]), 48),
   (("ar_cmul", [i64, i64, i64, i64, i64], [i64, i64]), 48),
   (("ar_munion", [i64, i64, i32, i64], [i64]), 96),
   (("ar_merge_products", [i64, i32], []), 304)]

@[expose] def hint_ar_add_q : armIsa.Hints := _decH #[
  "X16A0A041019041019050D0X10905293900000B143301421300530043003303030D0D400130010084L969S",
  "878X572536108d0006A4LNDNR969S878X5X3072530Au000184LNDNR969S878X5X300800080833632209000",
  "1L2317P2301G4351340042142356222262263422710ytaypvXWmZsWbYm00eaWWWWWW20aYWWmmea90XWiZWi",
  "WuWWWfmeWWW00//////////tx/+c/ltD000619"]
@[expose] def ext_ar_add_q : List (SigEntry × Nat) :=
  [(("ar_mvanish", [i64, i64], [.bool]), 48),
   (("ar_msig", [i64], [i64]), 48)]

@[expose] def hint_ar_build_sp0 : armIsa.Hints := _decH #[
  "ZA530A1J0J230B133G010K3B5M03081K0F3A0E0M051003080G050M05031H0H013I0I210A0A010B2801020A",
  "071G050M054801020A001G050M050310051G0G3B53320A0313080300330A010E1B33130A1903320A031308",
  "0300330A010E1B1M052M0503130A0M051M05031005I00130010124LDJ02200024LDJ1M2210134LDJIM0320",
  "0514L01000044LDJX8FX7K1M4A1016XDEX7K4LDJX9MX8F1G6B105BY23Y30XDEX7K4LDJX9MX8FXGGXRHY1I0",
  "BXnC000BXDEX7K4LDJX9MX8FXGGXRHY1IY23Y300BiB0029XDEX7K4LDJX9MX8FXGGXRHY1I2309iB2039XDEX",
  "7K4LDJX9MX8FXGGXRHY1I2769iB20414L01000024LZ9G1M2210174LZ9GZEMZHIZIKZFJZGH07200074LZ9GZ",
  "EMZHIZIKZFJZGH07200184LZ9GZEMZHIZIKZFJZGHZN208a200864LZ9GZEMZHIZIKaG906X200184LZ9GZEMZ",
  "FJZGHZHIZIKaL208a200502090R40E10G0YQ4061020X440G10D0040A10E00XWWWaWWWWeXuYZmWeWWaWyXXu",
  "XvWeWWWWWWWWWZnWWWWZWmWWWekWvYL0YaeWafYaWWWmWWmWfYWWWeeWWWWWeYWWmaWWaWWXWWaWWYXYaWWWWW",
  "00aXWamYWXWmaWeeWXWWWeYWaaWYWXWamWWfWWYYWWWoeYWWXWWWmWYWe00YWyWWmWWWWXWkWWeWWWWWWWWWWW",
  "WWXuWWWWXWWWWWXcWWW00dty/o/v/y+/t/ll/z///lx/tt/x/z/mlX/W+Zwx//+XZvt/yl/+//x/lV0000998B",
  "DGEACF"]
@[expose] def ext_ar_build_sp0 : List (SigEntry × Nat) :=
  [(("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool]), 112),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_merge_products", [i64, i32], []), 304)]

@[expose] def hint_ar_load_rule : armIsa.Hints := _decH #[
  "Y5333K131I4305233M233E2F2T2X25B13000J30000003020001050H0701050411070147010701074101070",
  "107410107010741000104041107014700044043231313030H0H0G05500130010184LBKFIXCX2X9TX6FX3ES",
  "M1G86103C4LBKFIXCX2X9TX6FX3ESMXJGY2HXMJXT30CXW6000D4LBKFIXJGY2HXCX2XMJX9TX6FXT3X3EXU2S",
  "M10DYY6100D4LBKFIXJGY2HXCX2XMJX9TX6FXT3X3EXU2SM10DYY6101020900bcpdmZuWWlWlWlWlWWWWkWdx",
  "jtjxYrgT0YWWWWWYWWYWWWWWWWWWWWWWWWWWWWWWWW00XWWWWWXWWXeWWWWWWWWgYWWWeWWWWWeWW00YWWWXWX",
  "iWabmbmbmbmXWZaWWXanWuWWW40ly/////y//yd////////ex///l/////l//V0000B98BDGEACFHI"]
@[expose] def ext_ar_load_rule : List (SigEntry × Nat) := [(("ar_msig", [i64], [i64]), 48)]

@[expose] def hint_ar_store_rule : armIsa.Hints := _decH #[
  "YE3XG213X0213U2V2X8810B4101010206070104010905060D090509310107590107490417090D094D07090",
  "D070D4707090D070D4707090D070D470107040417090D094D010401060601010X101081141136001300100",
  "350437XG0350007RX843OVEX0LU507XG1X17Z01049RX843OVEX0LU507XGX6X1XL609Z0000BRX843OVEX0LU",
  "507XGX6X1XL6XE6XD211Bp0100BRX843OVEX0LU507XGX6X1XL6XE6XD211Bp01000rwWWWWdmWWlWdmZuXyWZ",
  "ulmyWWWdW/zsztD0XWWaWWYWWWWWWWWWWWWWWWWWWWWWWWWW00mWYWWXeWWWWWWWWWmWWWWmnWWYWWWWW00eWW",
  "YWYuWabmYuXiWsWWuXmieWXoWWWoaZ00l//+d/v//yd////////+////+cz//x/////V00000"]
@[expose] def ext_ar_store_rule : List (SigEntry × Nat) := []

@[expose] def hint_ar_build_R : armIsa.Hints := _decH #[
  "dD333XG131V16130U0X12B47030033030307020B501A030400200B00010304140B0D01030X10202030X009",
  "053003010020030020031333030513030513051313131000135X83B3G00033000000G0L002X2001T0B521A",
  "03040002200B00070304170F0U0B0E053D020D791A0X10X02X10B0X10X10X10X1060A09030704440X13X10",
  "A070432070422030B423702221I0H0K0J0503052L1I0B044030303300040543050X2383B5I033J031H0G45",
  "00023333030303110101001A03073203172G0B0B0503301003231K051313131320150K050K0K0F050E0E0G",
  "35050001333303030332310101001X3330H0J330H0G0580030G0515830H0J05X00013001006FVFR4MBXGBS",
  "KU3DX1X06R3007BXGBS4MFVFRKUH64DX1X097R401CBXGBS4MFVFRKUH6S9RX0X72QX1PD11CmR100DBXGBS4M",
  "FVFRKUS9RX0X72QX1PDH6X67213DeR20684MBXGBSFVFRKUYBX0YAX108U00564MBXGBSFVFRKU2KI6U20114M",
  "1T1010074MBXGBSFVFRZOX8ZOX53EKI7ZU301EZUKZVI4MaEX2aHTZOX8ZOX5aALa9GBXGBSFVFRZTE17Edt01",
  "00EZUKZVI4MBXGBSFVFRZTEaALa9GaEX2aHTZOX8ZOX5273EihO204E4MaEX2aHTZOX8ZOX5aALa9GbAUBXGBS",
  "FVFRZTEb9F3KIJEZvO302I4MaEX2aHTZOX8ZOX5aALa9GbAUBXGBSFVFRZTEb9FbGJbEKbFIbJD2H3IZvO200I",
  "4MaEX2aHTZOX8ZOX5bJDaALbGJa9GbAUBXGBSFVFRZTEb9FbEKbFI47263IlYO401JbL24MaEX2aHTZOX8ZOX5",
  "bJDaALbGJa9GbAUBXGBSFVFRZTEb9FbEKbFI47639J+bG484NcF6cG34MaEX2aHTZOX8ZOX5bJDaALbGJa9GbA",
  "UBXGBSFVFRZTEb9FbEKbFIcE7bL2cH90NaXyh0004I4MaEX2aHTZOX8ZOX5aALa9GbAUBXGBSFVFRZTEb9FbGJ",
  "bEKd1HbFI201IZvO2034dTLdVIdRT4M0400004dTLdVIdRT4M13401004dTLdVIdRT4M13401053dRTeSX24M3",
  "LI33030114M1K1010034MeTLdRT2GK3020154MeTLfAIdRTf6K3JHG543408fNG4MeTLdRTf6KfMHfLJfAI08a",
  "10028fNG4MeTLdRTf6KfMHfLJfAI08a10047eUIeTL4MdRTeSX2hKReVX61G70101AeUIeTL4MhUEhQKhRFdRT",
  "eSX2hKReVX63GJHAO370Di0Gi2Hi1JhRFdRTeSX2hKReVX6eUIeTLhUEhQK4M0DZW7003Ai1JhRFdRTeSX2hKR",
  "eVX6eUIeTLhUE4M13Ae1110Bi1JhRFdRTeSX2hKReVX6eUIeTLhUEhQK4M2G3Bu12329hRFdRTeSX2hKReVX6e",
  "UIeTLhUE4M2JH9a023A020805233O3231Ja2232La5230N0C0310102L22N02O32J1a640G10D0XF431130032",
  "200322112XM51a551/mWZ+WZmkWkydkWWWWXfamYihmWWfuWadkWokkZmWkWXvvvuWqWWfnuWWZmWyWWWWiYyW",
  "WWWXmWtWpWkWkyeqoXXXXfbYmWWWWWZWYyWdWcbgT0aWWWWWWWWWWWamWYWWWXWWWWeWWWmWWWaWWWWeaWaWWW",
  "WWaWeWWWWWYWYaWnWmYWeWWaWaWWmWWWWWWWWWWWmWWWWWWWWmWWeWYWWWWWWWW00mWXYWWaWWWmWWWWYeWXWW",
  "WWmWWWbeWWeWWWYWWWaaYWYmWWWWoWamWWWaXWXYWemeXWaWWYeYWWfWYWWWWmWWWWaeeWWWWWWeWYaWXaWeWW",
  "eWW00jmWXsWXmcZcjpcWWWWWWWWWWXWWWWeXnpcWWWcWWWcWeuuuuWWWYWWmWWXmWkWWWucWiaWXWeuWZWWZbW",
  "WWWWWWaaWWWWaWWvWWnmWiXpmWWW00Z+l/zv//t//+/////xkWb///+////rl//l///x///ttv/ul///+h/ol/",
  "//py/yx/kllz/t//vlvd/b/x///+/////tXl//////d/Zolyt/l//l//V0004B98BDGEACFHI"]
@[expose] def ext_ar_build_R : List (SigEntry × Nat) :=
  [(("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_ttsim : armIsa.Hints := _decH #[
  "ZV5G121X01XH0V5J3B47055D0A2627052A0102030101020B610A030522030503053B030K000X8365D0A090",
  "7051A070D07090B070D04590A0D0705070C070507370L0L0M0M170A0XG0XI8D0A295U0A070520070507054",
  "A0I070I09070D0A07090007090U0B8D0A295U0A070520070507055B0707071B0D0D0D04570X1070406043L",
  "1U3MJ0023000200AMJ9GDX06143GVB27K5X6FXH3UX1HAf830167K5X6OX1FXHGVDX02966I2008OX1GV61437",
  "K5X6FXHDX02678X62208OX1GV61437K5X6FXHDX02678X62019OX1GV61437K5X6FXHDX0S72969f62029OX1G",
  "V61437K5X6FXHDX0X272969X620327K5X62122220067K5X6OX1FXHGVDX031236I307FYHX8OX1PHMJ9GDX06",
  "143GVB27K5X6FXHNUYL619Fog1100FYHX8OX1PHMJ9GYL6DX06143GVB2NU7K5X6FXH297Fer1202FOX1MJ9GD",
  "X06143GVB27K5X6FXHNUPHYHX8YL60FuoG001FYHX8OX1PHMJ9GB2NUYL643DX061GV7K5X6FXH2D7Fha1208I",
  "FXHa4XGDX0YHX8PHMJ9GOX1YL67Ka0MZULa5XI6143GVB25X6490DUIbleA400I43a4XGOX1a5XI61FXHDX0YH",
  "X8PHMJ9GYL67Ka0MZULGVB25X65790DUIbwaQ501La8043a4XGOX1a5XI61FXHDX0YHX8PHMJ9GYL67Ka0MZUL",
  "GVB25X6a67aAU29DLhqfK207GYHX8PHMJ9GDX06143GVB27K5X6FXHOX1YL6a0MZUL490DUGXvb1400IFXHa4X",
  "GDX0YHX8PHMJ9GOX1YL67Ka0MZULa5XI6143GVB25X65790DUIbleA501LbO0FXHa4XGDX0YHX8PHMJ9GOX1YL",
  "67Ka0MZULa5XI6143GVB25X6bM7bQU29DLg+mK203020A4G2301Y622103YQ6bH646fvdWWcyXXWWWuWycZmWW",
  "WWWiWkZXuWedWWWZmWWWWkZmaWWiWkWWWWukWWX+YL0geeXWWWmWWWWaaWmWWeWWWWWWeWXWmWmWWWWaaWmWWW",
  "WmYWYWmWW00fWWXWWWaaWoWWeWmWWYYWfWWaWXWWamYWWeeWeWWWWYYWfWYWWeXWXWeWW00iXWWYeWWWWWeWeY",
  "XWWWWWWaWaXWmWYZWWWXmWWWWcWmWWWaWaWWWWeaWWWWW00X////a//zZZ/pp+h//l+/dvvv/b//t/z//m/vl/",
  "lltb//ylvv/b/xy/dz/y/l//V0001798BDGEA"]
@[expose] def ext_ar_ttsim : List (SigEntry × Nat) := []

@[expose] def hint_ar_dzero : armIsa.Hints := _decH #[
  "92000007100041841084000000001431110110143111011014311101000dWWgrg00YWaeWWW00XWYaWWW00Z",
  "WYWWWC0y/xp///V00000"]
@[expose] def ext_ar_dzero : List (SigEntry × Nat) := []

@[expose] def hint_ar_dlit : armIsa.Hints := _decH #[
  "33B00301000000060632331130002232122113220012200022110kZG00020dXO0Z//R00030"]
@[expose] def ext_ar_dlit : List (SigEntry × Nat) := [(("ar_dzero", [i64], []), 0)]

@[expose] def hint_ar_dmul : armIsa.Hints := _decH #[
  "XB770B16390D3X10D0906093D0X1360X10D06093D0X1360X10D06093D0X1360X10D0706040816390D3X10D",
  "09070802084034361501230100443615072040001443726150174011044372615017401020631030332106",
  "2012302120ddWWXvuZpmddWkkWS0mmWWXWWWWWWWWWWWWa00eeWWWqWWWWWWWWWWWY00ZZWYWuuXnmZZWccWC0",
  "Zdd//+Z///////////xV00030"]
@[expose] def ext_ar_dmul : List (SigEntry × Nat) := [(("ar_dzero", [i64], []), 0)]

@[expose] def hint_ar_daxpy : armIsa.Hints := _decH #[
  "X1320707024716060707361909060736190906073619090602070418471606070208400000000343506112",
  "3011034350611230110343506112301000tWWXkXkXkXk00YWWaeWWWWWWWW00XWWYaWWWWWWWW00XWYWZWZWZ",
  "WY00y//xp////////V00000"]
@[expose] def ext_ar_daxpy : List (SigEntry × Nat) := []

@[expose] def hint_ar_dcanon : armIsa.Hints := _decH #[
  "bJ3L800B0M082B0B0M0801010107211B0X1083D1B3608010B320A0X1080816690208013X00X10811331K0M",
  "081I04133F031T02473707363607363607363601070408433301081B0H0M0M03031X402173636070637370",
  "70637370706373701070408173636010803610321021766070667070667070667010704081367010803331",
  "E050B233H031I030M0M0E0E35030303031A033203172G0B0B0716393906093636060936360609363602060",
  "408133030020803331F15X0001F0010024J7L1K2010037L4J5G2KM3020274J7L5GCMBKL0K307000387L4J5",
  "GCMBKL0K3T71X08010084J7L5GCMBKL0K3T72X0X180202BX8DT7UX04J7L5GCMBKL0K3VX111B1100CUX04J7",
  "L5GCMBKL0K3T7VX1X8DX910CXW0002CUX04J7L5GCMBKL0K3T7VX1X8DX910CXW0003C4J7L5GCMBKL0K3T7VX",
  "1UX0X8DX910CXW0000C4J7L5GCMBKL0K3T7VX1UX0X8DX9112CXW010437L4JYMK03000047LYNI4JYMK1E401",
  "017YPEYNI7L4JYMKZ1TYUF0700008YPE7LZ22YNI4JYMKZ1TYUF11841108YPE7LZ22YNI4JYMKZ1TYUF11841",
  "037YNI7L4JYMKYPEZ1TYUF1G7010084JYMKYPEZ1TaMGYUF7LYNI0800029aOHYNI7L4JYMKYPEZ1TYUFaMG09",
  "1000BaOHYNI7LaMG4JaPMaV2YMKYPEZ1TYUF11BZ1110BaOHYNI7LaMG4JaPMaV2YMKYPEZ1TYUF11BZ110387",
  "LYNI4JYMKYPEZ1TaMGYUF08000094JYMKYPEZ1TaMGYUF7Ld42YNI119a011094JYMKYPEZ1TaMGYUF7Ld42YN",
  "I119a010434J7LYMK2GF3020164JfFE7LYMKf2FfCM3HIG6X03408fIG7L4JYMKf2FfHIfGHfCM08a10024fIG",
  "7L4JYMK1F411008fIG7L4JYMKf2FfHIfGHfCM08a10027fIG7L4JYMKf2FfHIfGH0710009fIG7L4JYMKf2FfH",
  "IfGHfCMg77129i11109fIG7L4JYMKf2FfHIfGHfCMg77129i1102040B10D0iN40E10G00ayWkyWWzukydkZtW",
  "WXdWWWXdWWfuW/mWZ+Z+Z+Z+Wu/mXxmWZtXxmzukyWWWWkyWXxnxnxnxndWWYkWZmX/WWXuWkXuXWWWWWkT0aW",
  "WeWWaWWWWWWWWWWWWWaWmWWWaWWmWWmWWWWWWWWWWWXWWWmWWWWWWWWWaWeeWWeWWWWWWWWWWWYWWYWXWWWaeY",
  "YWmXWWWmWmW00YWWaWWYmWWWWWWWWWbWWYWeWWXYWWeWWgWWWWWWWWWWWWmWWgWWWWWWWWWYWaaWWbWWWWWWWW",
  "WWXXWWXWWmWXYaXXWeWoWWfefW00aWdkWekydkZtXxmWWXWiXmXWWWeWjuXXtXtXtXtWWamWzuXXxmzukydkWi",
  "WWdiWmzmzmzmzmXWWWYWXuWxmWWuWcWuWpWWWWc00Xx//p//ul/////////r//x/l//zv//d//X///////////",
  "+l//X/////////x/tp//m//////////zy//y/+l/zvtzz/l+h//blb/V0000A98BDGEACFH"]
@[expose] def ext_ar_dcanon : List (SigEntry × Nat) :=
  [(("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_install_rule : armIsa.Hints := _decH #[
  "YB43AB2M0303030M1702030403060507010605013303013232030132120412060906490206090209420206",
  "09020942020609020942030204041206090649030403070703030J0G050G05234360013001003504L831J3",
  "510045X64L8R6H2JG4D20575X64L8R6HLGKJX3707D00095X64L8R6HLGKJX37S7QM139aD10095X64L8R6HLG",
  "KJX37S7QM139aD104040G3090C4310301aE2310322310gzWWWWWZuWWdmZuXyW+WXkZtXuWWWWZ/T0aWmWYWW",
  "XWWWWWWWWWWWWWWWWWWWWWW00YWeWXWWWqWWWWWWWWWeWWWWXXYWWaW00aWWWXWXiWYYuXiWsWhWWcWpWumWWu",
  "WW00Z//v/d/y//+Z/////////l////yjx//t/V0002598BDG"]
@[expose] def ext_ar_install_rule : List (SigEntry × Nat) :=
  [(("ar_mvanish", [i64, i64], [.bool]), 48)]

@[expose] def hint_ar_mask6 : armIsa.Hints := _decH #[
  "81A0A0A000A000A031001300100000005000lW100000"]
@[expose] def ext_ar_mask6 : List (SigEntry × Nat) := []

@[expose] def hint_ar_do_gate : armIsa.Hints := _decH #[
  "cJ3T0H0H1B0A04040E0A0A030A030A0M6B630403330A01100B030B0G05000C0G051A00110A3B3340000400",
  "300A130G051B2A042A0X20X20J0J0J2F1B23303H23030305233B331B00030G05000A04460A0705331B0003",
  "0G052B630G050330304G0513030A2B1330304G052G0I0K0H0F1J0301110A110A0A0A0A0A0A10000A0A1000",
  "52024702470247000204085200080A003H030B2A004T2J4X00202020X00X134360B47050B0259090A29090",
  "D0D27050B0219090A070707070B020I05023207172I053B0202020B0E05301F050A03101B130041030031X",
  "500130010454LFEFX69H7T1M5U10164LNM9HFEFX67T136XS10064LFEFX6NM9H7T1G6XM10974LNM9HFEFX67",
  "TXO307XS00264LNMFEFX67T9H136XS10064LNM9HFEFX67T1G6XS10564LNMFEFX67T9H2KI6XS20494LNMYUI",
  "Z4JZ7FFEFX67TZ0X21K9l010094LZ7FNMYUIZ4JFEFX67TZ0X22KG9l0201A4LZ7FNMYUIZBGZ4JFEFX67TZ0X",
  "22KHA+0203CZRK4LZ7FNMYUIZ4JFEFX67TZ0X2ZBGZSH0C+0000DZRK4LZ7FNMYUIZBGZ4JZSHZT3FEFX67TZ0",
  "X217Ddu010784LNMFEFX6YUIZ4J7TZ0X208cC00094LNMYUIZ4JZ7FFEFX67TZ0X22KG9l020584LNMFEFX6YU",
  "IZ4J7TZ0X208cC0016FEFX6Z0X27T4LNM1P6F10084LNMFEFX6YUIZ4J7TZ0X21G8cC103FcJPNM4LcRJcRRcS",
  "X57TFEFX6Z0X2cLGcMIcOHcNKcPF0F+0001AcJPNM4LcRJcRRcSX57TFEFX6Z0X20A+0001DcJPNM4LcRJcRRc",
  "SX57TFEFX6Z0X2cOHcMIcLG0D+0002FcJPFEFX6Z0X2cLG4LcRJcRRcSX57TcOHcNKcMINMcPF0FmE005BcJPF",
  "EFX6Z0X2cLG4LcRJcRRcSX57TNM10BmE110BcJPFEFX6Z0X2cLG4LcRJcRRcSX57TNM10BmE10324L7T022000",
  "B4LNMeQHeRScRJcRRcSX57QFEFX6Z0X22GFBXy0201D4LNMeQHeRScRJcRRcSX57QFEFX6Z0X2eUFf1K1GDXy0",
  "100C4LNMeQHf5TeRScRRcSX57QFX6eUFf1KZ0X22GECYi0201E4LNMeQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f",
  "7Ef8J3G01EYi0300Ef8J4LNMeQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f7E4G01IEau0401Jf8J4LNMfHX0fIX1",
  "eQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f7EfCIfA0fB13G62JpWG300JfJGf8J4LNMeQHf5TeRScRRcSX57QFX6",
  "eUFf1KZ0X2f7EfCIfA0fB1fK60Jfm0002Lf8J4LNMfHX0fIX1eQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f7EfCI",
  "fA0fB1fL2fQ61GLXWpWG100LNMfHX0fIX1fL2f8J4LfQ6eQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f7EfCIfA0f",
  "B127DLYiY4210LNMfHX0fIX1fL2f8J4LfQ6eQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f7EfCIfA0fB127DLYiY4",
  "201MNMfHX0fIX1fL2f8J4LfQ6eQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f7EfCIfA0fB1fS729DMYYiY4203MNM",
  "fHX0fIX1fL2f8J4LfQ6eQHf5TeRScRRcSX57QFX6eUFf1KZ0X2f7EfCIfA0fB1g4729DMYiY420F02090E230C",
  "ZG20E1X220G1ZH4100350J235B9231D12320a3433034H12202120A032203YT4031010E42D12C0C22H44aD5",
  "l///////////VgL51P51G51XulaqWWiWWWXdWWWWWWWcXuWWXuWWWdWXuWWWlWWlZu+dmWaWWWWaWWWaXXWmcZ",
  "tWoWmcZtWXuaWauWkWWWfnuWWzuYuWWWWWnuYyWkXWWWWWadWyW/WWWY00nYWaWXWWYWWmmYWWmWXWWYmWWWWW",
  "WWWeWYWWWWWWWWWWmWWWWWWWWWWYWmWWWmYWmWYWWWmWWmWWXWWWWWeWWWWWWfWmWWWWmWWaWmYWWWWXWWWWWW",
  "20XWemWYeemWXWWeWWmWeWWeaWeWWWWeWWWaWXeWWWWWWWWYeWWWbgqWeWWXWWWXWeXWWWXWWeeWWfWYmmWaWe",
  "WWWaWWbWmeaXWWWmaYWfXammaWXWWXYq00uZWWWWaWYWWXWWaaWWWoamWWWuWuWYWWWWWWXWaXmiZWmWWWWWWW",
  "WWWWWWWWYXoWWWWYXoWWuWWWeWcWWWWmmcWiuWZmWWWWWuWaWWWWWWWWWXWiWWWWWWG0l///z/kl/vdkl/yv/l",
  "+kl/l/ddt/l///tl/t/p/yd////////xl///met/l//y///z/ly///y//ldl/b/w+k/t/d///tudn+/dtz//+/",
  "tx/ais+/t/z/uXWtV0006B98BDGEACFHI"]
@[expose] def ext_ar_do_gate : List (SigEntry × Nat) :=
  [(("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_mask6", [i32], [i64]), 0),
   (("ar_ttsim", [i64, i32, i32, i64], [.bool, i64]), 80),
   (("ar_dlit", [i64, i32, i32], []), 32),
   (("ar_dzero", [i64], []), 0),
   (("ar_dmul", [i64, i64, i64], []), 32),
   (("ar_daxpy", [i64, i64, i64], []), 0),
   (("ar_dcanon", [i64, i64], [i32]), 96),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_install_rule", [i64, i32, i32], [.bool]), 112)]

@[expose] def hint_ar_do_cone : armIsa.Hints := _decH #[
  "X2630413330A0J131003050ABB430403310A0A01110201070202010202010113001305200130010734L6G8",
  "J1M3010302090020B1220D10eWWaXuWX/+WYmzY00aeWWWWWWaWWWmWWWWI0YWWWWWqXWYWWYmYWe00YWWeWWW",
  "WWeWiW00l/v////+tz/x//ulx/lV0000498BD"]
@[expose] def ext_ar_do_cone : List (SigEntry × Nat) :=
  [(("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_load_rule", [i64, i32], [.bool]), 144),
   (("ar_store_rule", [i64, i32], [.bool]), 0),
   (("ar_apply", [i64, i32], [.bool]), 528)]

@[expose] def hint_ar_setup_dynamic : armIsa.Hints := _decH #[
  "YI23100500080001030000030J040J080I0K2G2M4HX70M00A000A000A000A000A000A000A000A000A000A0",
  "00A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A0A10013",
  "00101020900XaofaranaofaogfaofbeoagWWW5000baofaofaofaofaofaoeWWWWWWWWWWWWWWWWWWWWWWaWaG",
  "0kW00///////rsxjsxjsxjsxjsxjsxl//////////////////////r/oV0XW000798BDGEA"]
@[expose] def ext_ar_setup_dynamic : List (SigEntry × Nat) :=
  [(("ar_aalloc", [i64, i64], [i64]), 0)]

@[expose] def hint_arisca_check_aig : armIsa.Hints := _decH #[
  "YN470419091D0D03070B0707260B1232080308190B13023206060202060C020C0708330B230008130B2300",
  "08F30B3M03041A03230B0303131J000303000003033113130303031313330A13130B0M000013000813100B",
  "130BC00130010254L5061EDB905O0007EDB9N6K74L5061137F10334L506103000054L5061EDX39175O1061",
  "4L01000014L1M1010314L01000014L1M1010414L01000014L1G1010324LYPG020001020901c751neWWXWdX",
  "WWXaeWXaXnWWd//mWWYWWYWWWWZmYWZmcWaH0maWaWWaWWWWWWWWWWmWWWaeeWeeWoXWWWWWaWWWWW00YaWeWW",
  "WmWWWWWWWWWaYeWmWWWaWeaWeWWoeWWeYeWmaW40mWYWWWWWWWWWWWWWWWWWWWWWWWWWXbXmWWXmWom00lxt/Z",
  "+d+//////////txl+////n/ln/l/+hl//lvl+/maN0000498BD"]
@[expose] def ext_arisca_check_aig : List (SigEntry × Nat) :=
  [(("ar_parse_art_header_and_tables", [i64, i64, i64], [.bool]), 112),
   (("ar_setup_dynamic", [i64], [.bool]), 64),
   (("ar_do_gate", [i64], [.bool]), 256),
   (("ar_do_cone", [i64], [.bool]), 576),
   (("ar_build_sp0", [i64], [.bool]), 384),
   (("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_apply", [i64, i32], [.bool]), 528),
   (("ar_build_R", [i64, i32], [.bool]), 128)]

@[expose] def hint_ar_check_main : armIsa.Hints := _decH #[
  "010013001020632231430002060000200000XV00030"]
@[expose] def ext_ar_check_main : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 96),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624)]

@[expose] def hint_arisca_check_bytes : armIsa.Hints := _decH #[
  "O6A0A0A0905090509050909090D0807061D790D040829083340013001076O743506172P60600006O743506",
  "172P619601006O743506172P619601000qWmWgrgWWWW00eXWWWWWWWW00aWqWWWWmfaL0YWWWWgao00Z///p+",
  "Z///+kaoL00000"]
@[expose] def ext_arisca_check_bytes : List (SigEntry × Nat) :=
  [(("ar_check_main", [i64, i64, i64, i64, i64], [.bool]), 656)]

@[expose] def hints : List armIsa.Hints := [hint_ar_rd32, hint_ar_next_word, hint_ar_aalloc,
    hint_u64_mul128, hint_ar_cmul, hint_ar_cadd, hint_ar_csub, hint_ar_cneg,
    hint_ar_cfrom_small, hint_ar_cpow2, hint_ar_pnum, hint_ar_pch, hint_ar_pvarint,
    hint_ar_parse_aig, hint_ar_parse_art_header_and_tables, hint_ar_mcmp, hint_ar_mhas_from,
    hint_ar_sigbit, hint_ar_msig, hint_ar_mvanish, hint_ar_munion, hint_ar_compact,
    hint_ar_sort_combine, hint_ar_gallop, hint_ar_merge_products, hint_ar_apply, hint_ar_add_q,
    hint_ar_build_sp0, hint_ar_load_rule, hint_ar_store_rule, hint_ar_build_R, hint_ar_ttsim,
    hint_ar_dzero, hint_ar_dlit, hint_ar_dmul, hint_ar_daxpy, hint_ar_dcanon,
    hint_ar_install_rule, hint_ar_mask6, hint_ar_do_gate, hint_ar_do_cone,
    hint_ar_setup_dynamic, hint_arisca_check_aig, hint_ar_check_main, hint_arisca_check_bytes]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.Hints
