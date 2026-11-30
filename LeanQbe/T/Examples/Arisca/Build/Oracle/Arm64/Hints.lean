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
  ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X12))),
  ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X10))), ((XRegOrSp.reg (XReg.X11)))]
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
  (.flag (LeanQbe.T.Arm64.ArmCond.gt)), (.slot 0 .w64), (.slot 2 .w64),
  (.flag (LeanQbe.T.Arm64.ArmCond.lt)), (.slot 9 .w64), (.slot 8 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.slot 10 .w64), (.slot 14 .w64), (.slot 13 .w64),
  (.slot 12 .w64), (.slot 11 .w64), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X15)))), (.gpr ((XRegOrSp.reg (XReg.X14))))]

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
  "F651104080701010107020004040A07300330700300243563072203003708792030001040610130G0Xa40Y",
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
  "F2J2B421A01070803310B0108001L04300130010035M4G6J1L3410145M4G6JAL044001040810B00kWYy60m",
  "XYWeeW00eWnWaaW80cWWi00dd+z/tt/F0000498BD"]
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
  "ZH2X21L1M233E1F0B040B433333300304054005150X2382B5J033H031I0M553333030303000000001A0003",
  "3200172M0B0B03134K1500150G050G0G0H050J0J0I3505303000000031310101011X3300T0K300T0I05820",
  "10005158201000503080M0T0I054H480J3030000000010101011X4303I05K001K0010078LHEJF6X2AR4G4X",
  "507800076X28LAR4G4X5HEJF107110076X28LAR4G4X5HEJF107110668LHEJF6X2AR4X51K681015HEJF6X2X",
  "JX24X53LM35430164G4X5XKLHEJF6X22MK6X020184G4X5XKLHEJFY0J6X2XSK3HIM8Z0340BYEM4G4X5XKLHE",
  "JF6X2XSKY0JYDIYCH0Bg10027YEM4G4X5XKLHEJF6X21K7Y1100BYEM4G4X5XKLHEJF6X2XSKY0JYDIYCH0Bg1",
  "0039XLMXKLHEJF6X2XJX2ZPX6XMR4X5109G101CXLMXKLHEJFa3JZVGa0H6X2XJX2ZPX6XMR4X53IKTCbG370F",
  "a5Ia7Ta6Ka0H6X2XJX2ZPX6XMRXLMXKL4X5a3JZVGHEJF0FcWN003Ca6Ka0H6X2XJX2ZPX6XMRXLMXKL4X5a3J",
  "HEJF11Cm5110Da6Ka0H6X2XJX2ZPX6XMRXLMXKL4X5a3JZVGHEJF201DXm5232Ba0H6X2XJX2ZPX6XMRXLMXKL",
  "4X5a3JHEJF201Be223298LHEJFXHKcBM6X2ARcCT4X51I9bG111B8LHEJFcJHXHKcBM6X2ARcCTcFI4X51GBx8",
  "110C8LHEJFXHKcBM6X2AR4X5cCTcFIcJHcNG0CZvG008043000B0F2318XJ2310022B0XN40E10G0P23213220",
  "1322321dQ5GZnuWXxmkyWWW/mWZ+WZmkWkydkWWWWWdfWWayWWdkZayycWWXuWddddWWhsL0YWWWYWWWWWWWaW",
  "WWWWWWWWWWoWWeaWWWWWWeWWWmWWWWemmWmWWWWWYWW00mWXWWWXWWeWmWXYWWaWWWmWWWWfWWaYWWWqWWaWWW",
  "eWWWeaeeWgWWWWXfWW00XmucivmciWeWjmWXsWXmcZcjpcWWWWWZWWWWaWvpcXWWiWWWWuXZZZZWWXm00kl/z/",
  "//z//ikl/zv//t//+/////juWtx//+t//t///l///ltld/X////yb//V0003B98BDGEACFHI"]
@[expose] def ext_ar_sort_combine : List (SigEntry × Nat) :=
  [(("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_gallop : armIsa.Hints := _decH #[
  "X45E0K0M0C230303031X70L0G0C630303031X70106090C28032M0M0M230303031X7030L0G0803400130011",
  "038I5H4J2EK302004AK8I5H4J4LGEM4040538I5H4J2LG302010A0E20A40C30G10D01XN51iWWWWiWWZ00mWW",
  "WWXWWWeW00eWWWnWmWaaW80XZbmWWZaWWv00le//+y+//pt/F0000898BDGEAC"]
@[expose] def ext_ar_gallop : List (SigEntry × Nat) := [(("ar_mcmp", [i64, i64], [i32]), 0)]

@[expose] def hint_ar_merge_products : armIsa.Hints := _decH #[
  "YF43004L2I2K2E3M1G1J1H23301X11295033F033303030745353305031589492929010605150309060D053",
  "A05330303031A05330A2311073207172B0B0F0U043737210X20U043333232313131313010U04C000000003",
  "4X04R9X81134100JXAX1XAX55T4X04R9X8X80X8NELXCX96XA6PX1HNEVJKKTGHIRM41X2DUJn4400NXI1XJX2",
  "XKDXAX1XAX55T4X04R9X8X80X8NELXCX96XA6PXLUX1HNEVJKKTGHIRM3VF7Naf0301N4X04R9X8ELX80X8NXC",
  "X96XA6PXLUX1HY5VVJTGRMY6FHINEKKXAX1XAX55TY773X26DNYWWY4300NY6FXAX1XAX55T4X04R9X8Y77X80",
  "X8NELXCX96XA6PXLUX1HNEVJKKTGHIRMY5V316DNYY8301QY91YA6Y6FXAX1XAX55T4X04R9X8Y77X80X8NELX",
  "CX96XA6PXLUYBDX1HNEVJKKTGHIRMY5V13Qef0101PY6FXAX1XAX55T4X04R9X8Y77X80X8NELXCX96XA6PXLU",
  "X1HNEVJKKTGHIRMY5VYBDYJ311PYY8100PY6FXAX1XAX55T4X04R9X8Y77X80X8NELXCX96XA6PXLUYBDYJ3X1",
  "HNEVJKKTGHIRMY5V216PYY8204OZK6ZLDXAX1XAX55T4X04R9X8X80X8NELXCX96XA6PX1HNEVJKKTGHIRMXLU",
  "ZJX2Y5V0OYaG002KZLDELX8NXCX94R6P9X8XLX6Y6FZJX2X1HVJTGHIRMXAX55TNEKKY5S0KYWY8002OZLDXAX",
  "1XAX55T4X04R9X8ELX80X8NXCX96PX1HVJTGRMNEKKXLX6Y6FZJX2aL1aK3HI0OXY800T063100H10J0043500",
  "K0022J1V2391023711230L62384G833234336732M0G2232342762L02J12172K52M2XP22489836634732M33",
  "N2G2662742L02J12172K52M22N302274522L03C2662J12172K52M22N3522J1322N33234702031422M2022K",
  "5122J1082742L02J1217082742L02J1217082742L02J1217G22M2022K5X32209222092ZE51051XffskyWgk",
  "kWWYkhWyWXuWWWXpdp+WdWWZpmlrkwrxjtI0YWWWWWWmWWWYWWWWWXaWYXWYWWWWWWWeWWWYWWWWWWWW00XWWW",
  "WWWeWWWXYmWWYWoWXemXWWWWWaWaeWWXWWWWWWWW00aeWWWaWWWYWWiWimWWWWWWXaWZWWvnmWWcWWeWX00X/y",
  "//////d///yw///x+x/zkWy/////s/tl//z////////V000AB98BDGEACFHI"]
@[expose] def ext_ar_merge_products : List (SigEntry × Nat) :=
  [(("ar_sort_combine", [i64], [i32]), 128),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_apply : armIsa.Hints := _decH #[
  "bK331112171F1G333T20302K1I0B601B0L052303030J1L053X203030E0L052A0B523202000305130F02170",
  "7050G0G021707050E000E1305100305030005000503055B5303030G03101303001A0L05070B0L05531A020",
  "40L0503060802040L0506330B02040L05030B02040L050604062J02040L0513200333033L2E2T1J430B633",
  "000000K20130H0533230A0I050H0522172B0B0I050H05020E3T2L2502311L0L0L1202020212370222121G0",
  "2020J0J050H05050H05F001300100A4MHGFFDS7X65QX5IX5XBBX89X92X2EAX6200EFFHGX5IX5XB5QX0X5PT",
  "IHX3K4MDS7X6BX89X93X2ELEJ307CY4X2FF4MDS7X65QX5IX5XBBX89X9Y5EHG10CYX2100E4MY5EHGFFY4X2D",
  "7DS717X65QX5IX5XBBX89X9203EmC205BY4X2FF4MYOFDS7X65QX5IX5XBBX89X90BY2004B4MY4X2X5IX5XBF",
  "FBX89X95QDS7X6YOF10BaG100DY4X2FF4MYOFDHDS7K7X65QX5IX5XBBX89X92LJDe2203HY4X2FF4MYOFDHDS",
  "7K7X6ZSLaG7515Qa4GX5IX5XBBX89X9202HZm220H24MY4X22GJ20200K4MY4X2cS2cSXCcLTcLXDcIEcIXEcA",
  "1cAPcFLcFXFX5IX5XBFFBX89X95QDS7X63GJHKamW0301I4MY4X2cSXCcLXDcIXEcAPcFXFX5XBd0HFFdEOdGN",
  "BX89X9dBK5QDS7X63IGJIXWm0305NdKGdLJ4MY4X2cSXCcLXDcIXEcAPcFXFX5XBd0HFFdEOdGNBX89X9e5Re4",
  "X5dBK5QDS7X6dJI0NmYW0004PeDEdKGdLJ4MY4X2cSXCcLXDcIXEcAPcFXFX5XBd0HFFdEOdGNBX89X9e5Re4X",
  "5dBK5QDS7X6dJIeHT2L3PnWaW1210PeDEdKGdLJ4MY4X2cSXCcLXDcIXEcAPcFXFX5XBd0HFFdEOdGNBX89X9e",
  "5Re4X5dBK5QDS7X6dJIeM30PXWaW100P02080BA332394383320341020G0I23AE02301J2210cJ2350423B92",
  "23CC223DH723E0O4370361D82HD2CC29B2EA3220812219C82HD2CC29B2EA1431130004311300P220512212",
  "22233D220022211B82HD2CC29B2EA782HD2CC29B2EA0YWWWWapZmaWkWjuWWWhWWcWYukyZwxkkcWWcWWWWWd",
  "WWWWWtWWWaXWyduWWWemYWeWZtWWWkWWuXkXjxkvgL0YWeWWWWWWWWaWWXWWWYWWYWWWWWWWWWWXWWWeWYWWXW",
  "WaWWYWeWWWWWWWWaWWWWWaWWWYWWeWXWWWWWWWW00XaamWWWWWWWYWWWogWXamXWWWWeWWWWWWoWeaoXamWoeY",
  "fWXaamWWWeYXaYYWmYWYWWYnWWaWWoWaWWWWW00cWWXXnWcWWuWWWWWWWWWZaiWWfYcYWWYWWWWWZWWWWWZWWW",
  "WWcWWWWmXWWevWWfpWWacWceWaWauYWW00X//yto////////x//+fh/yo/y////l/////+f/lohyo/+flvb/yt",
  "o////lxytvu+Zx/v//wy//p/+h/t/////V000FB98BDGEACFHI"]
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
  "878X672536108d0006A4LNDNR969S878X6X3072530Au000184LNDNR969S878X6X300800080833632209000",
  "1L2317P2301G4351340042142356222262263422710ytaypvXWmZsWbYm00eaWWWWWW20aYWWmmea90XWiZWi",
  "WuWWWfmeWWW00//////////tx/+c/ltD000619"]
@[expose] def ext_ar_add_q : List (SigEntry × Nat) :=
  [(("ar_mvanish", [i64, i64], [.bool]), 48),
   (("ar_msig", [i64], [i64]), 48)]

@[expose] def hint_ar_build_sp0 : armIsa.Hints := _decH #[
  "ZA530A1I0I230B133G010K3B5M03081K0F3A0E0J051003080H050J05031M0M013G0G210A0A010B2801020A",
  "071H050J054801020A001H050J050310051H0H3B53320A0313080300330A010E1B33130A1103320A031308",
  "0300330A010E1B1M052M0503130A0M051M05031005I00130010124LDI02200024LDI1M2210134LDIIM0320",
  "0514L01000044LDIX8FX7K1J4A1016XDEX7K4LDIX9JX8F1H6B105BY23Y30XDEX7K4LDIX9JX8FXGHXRMY1G0",
  "BXnC000BXDEX7K4LDIX9JX8FXGHXRMY1GY23Y300BiB0029XDEX7K4LDIX9JX8FXGHXRMY1G2309iB2039XDEX",
  "7K4LDIX9JX8FXGHXRMY1G2769iB20414L01000024LZ9H1M2210174LZ9HZEMZHIZIKZFGZGJ07200074LZ9HZ",
  "EMZHIZIKZFGZGJ07200184LZ9HZEMZHIZIKZFGZGJZN208a200864LZ9HZEMZHIZIKaG106X200184LZ9HZEMZ",
  "FGZGJZHIZIKaL208a200502090R40G10D0YQ4061020X440D10B0040A10E00XWWWaWWWWeXuYZmWeWWaWyXXu",
  "XvWeWWWWWWWWWZnWWWWZWmWWWekWvYL0YaeWafYaWWWmWWoWfYWWWeWWWWWWeYWWmaWWaWWXWWaWWYXYaWWWWW",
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
  "YE3XG213X0213U2V2XA810B4101010206070104010905060D090509310107590107490417090D094D07090",
  "D070D4707090D070D4707090D070D470107040417090D094D010401060601010X101081141136001300100",
  "350437XG0350007RXA43OVEX0LU507XG1X17Z01049RXA43OVEX0LU507XGX6X1XL609Z0000BRXA43OVEX0LU",
  "507XGX6X1XL6XE6XD211Bp0100BRXA43OVEX0LU507XGX6X1XL6XE6XD211Bp01000rwWWWWdmWWlWdmZuXyWZ",
  "ulmyWWWdW/zsztD0XWWaWWYWWWWWWWWWWWWWWWWWWWWWWWWW00mWYWWXeWWWWWWWWWmWWWWmnWWYWWWWW00eWW",
  "YWYuWabmYuXiWsWWuXmieWXoWWWoaZ00l//+d/v//yd////////+////+cz//x/////V00000"]
@[expose] def ext_ar_store_rule : List (SigEntry × Nat) := []

@[expose] def hint_ar_build_R : armIsa.Hints := _decH #[
  "dE3333131U16130V0X12B47030033030307020B501A030400200B00010304140B0D01030X10202030X0090",
  "53003010020030020031333030513030513051313131000135V3B3M00033000000M0L002F001X20B521A03",
  "040002200B00070304170E010B0I053D020D731A0X10X02X10B0X10X10X10X1060A03090704440X13X10A0",
  "70432070422090B423702221T0J0H0G0503052L1M0B040B4030303300040543050X2383B5I033J031H0M45",
  "00013333030303110101001A00033200172M0B0B0503301003231G051313131320150G050G0G0H050J0J0I",
  "35050001333303030332310101001X3330F0E330F0I05820100051582010005X00013001006FUFR4KBXABS",
  "KV3DX1X06R3007BXABS4KFUFRKVH64DX1X097R401CBXABS4KFUFRKVH6S9RX0X72QX1PD11CmR100DBXABS4K",
  "FUFRKVS9RX0X72QX1PDH6X67213DeR20674KBSFUFRKVYBX0YAX107E00554KBSFUFRKV2HT5E20114K1T1010",
  "064KBSFUFRZOVZOX63IHT6XU301DZUHZVT4KaEFaHX2ZOVZOX6aALa9MBSFUFRZTI17DZt0100DZUHZVT4KBSF",
  "UFRZTIaALa9MaEFaHX2ZOVZOX6273DcbO204E4KaEFaHX2ZOVZOX6aALa9MbA1bAX5BSFUFRZTIb9E3HTGEZnO",
  "302I4KaEFaHX2ZOVZOX6aALa9MbA1bAX5BSFUFRZTIb9EbGGbEHbFTbJD2J9IZnO200I4KaEFaHX2ZOVZOX6bJ",
  "DaALbGGa9MbA1bAX5BSFUFRZTIb9EbEHbFT47269IkYO401JbL24KaEFaHX2ZOVZOX6bJDaALbGGa9MbA1bAX5",
  "BSFUFRZTIb9EbEHbFT47693JybG484NcF6cG94KaEFaHX2ZOVZOX6bJDaALbGGa9MbA1bAX5BSFUFRZTIb9EbE",
  "HbFTcE7bL2cH30NaXuh0004H4KaEFaHX2ZOVZOX6aALa9MbAX5BSFUFRZTIb9EbGGbEHd1JbFT230HXvO2034d",
  "TLdVMdRT4K0400004dTLdVMdRT4K13401004dTLdVMdRT4K13401063dRTeTX24K3LM33030114K1G1010034K",
  "eULdRT2MG3020154KeULfBIdRTf7G3JHM543408fOM4KeULdRTf7GfNHfMJfBI08a10028fOM4KeULdRTf7GfN",
  "HfMJfBI08a10047eVMeUL4KdRTeTX2hLRf0X51070101AeVMeUL4KhVJhRGhSHdRTeTX2hLRf0X53IEFAO370D",
  "i1Ii3Fi2EhSHdRTeTX2hLRf0X5eVMeULhVJhRG4K0DZW7003Ai2EhSHdRTeTX2hLRf0X5eVMeULhVJ4K11Ae11",
  "10Bi2EhSHdRTeTX2hLRf0X5eVMeULhVJhRG4K201Bu12329hSHdRTeTX2hLRf0X5eVMeULhVJ4K2019a023D02",
  "0A0623302231Ma2232N82203XF2303YD42N22M1O2230XM2300XP40G10D0XF231132200322312XM51a551dy",
  "WW/mWyZmZtXxmWWWWgfaWpYyWWYkWXXxmappmyWZmWkkkkWWqWWfnuWWZmWyWWWWiYyWWWWXmWtWpWkWkyeqoX",
  "XXXfbYmWWWWWZWYyWdWcbgT0XWWWWWWWWWWWXaWWmWWWeWWWYWWWaWWWXWWWWYXWXWWWWWWaWeWWWWeYWYaWnW",
  "mYWeWWaWaWWmWWWWWWWWWWWmWWWWWWWWmWWeWYWWWWWWWW00aWWemWXWWWaWWWWWoWWeWWWaWWWXgWWYWWWWmW",
  "WXXWmWqWWWWYoWamWWWaXWXYWemeXWaWWYeYWWfWYWWWWmWWWWaeeWWWWWWeWYaWXaWeWWeWW00ZiWWjmWiXmv",
  "pivmWWWWWWWWWWeWWWYWiivmWWXmWWXmYccccWWWWYWWmWWXmWkWWWucWiaWXWeuWZWWZbWWWWWWWaaWWWWaWW",
  "vWWnmWiXpmWWW00/p//kl/z///t////+xmXl///t///zh//x///+///zz+l+Z////uh/ol///py/yx/kllz/t/",
  "/vlvd/b/x///+/////tXl//////d/Zolyt/l//l//V0004B98BDGEACFHI"]
@[expose] def ext_ar_build_R : List (SigEntry × Nat) :=
  [(("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_ttsim : armIsa.Hints := _decH #[
  "ZV5G121X01XH0V5J3B4705560A2927052A0102030101090B610A030529030503053B030K000XA365D0A090",
  "7051A070D07090B070D04590A0D0705070C070507370L0L0M0M170A0XG0XI8D0A295U0A070520070507054",
  "A0I070I09070D0A07090007090U0B8D0A295U0A070520070507055B0707071B0D0D0D04570X1070406043L",
  "1U3MJ0023000200AMJ9GDX06143GVB27K5X5FXH3UX1HAf830167K5X5OX1FXHGVDX02696I2008OX1GV61437",
  "K5X5FXHDX02978X62208OX1GV61437K5X5FXHDX02978X62019OX1GV61437K5X5FXHDX0S72699f62029OX1G",
  "V61437K5X5FXHDX0X272699X620327K5X52192220067K5X5OX1FXHGVDX031936I307FYHXAOX1PHMJ9GDX06",
  "143GVB27K5X5FXHNUYL619Fog1100FYHXAOX1PHMJ9GYL6DX06143GVB2NU7K5X5FXH297Fer1202FOX1MJ9GD",
  "X06143GVB27K5X5FXHNUPHYHXAYL60FuoG001FYHXAOX1PHMJ9GB2NUYL643DX061GV7K5X5FXH2D7Fha1208I",
  "FXHa4XGDX0YHXAPHMJ9GOX1YL67Ka0MZULa5XI6143GVB25X5490DUIbleA400I43a4XGOX1a5XI61FXHDX0YH",
  "XAPHMJ9GYL67Ka0MZULGVB25X55790DUIbwaQ501La8043a4XGOX1a5XI61FXHDX0YHXAPHMJ9GYL67Ka0MZUL",
  "GVB25X5a67aAU29DLhqfK207GYHXAPHMJ9GDX06143GVB27K5X5FXHOX1YL6a0MZUL490DUGXvb1400IFXHa4X",
  "GDX0YHXAPHMJ9GOX1YL67Ka0MZULa5XI6143GVB25X55790DUIbleA501LbO0FXHa4XGDX0YHXAPHMJ9GOX1YL",
  "67Ka0MZULa5XI6143GVB25X5bM7bQU29DLg+mK203020A4G2301Y622103YQ6bH646fvdWWcyXXWWWuWycZmWW",
  "WWWiWkZXuWedWWWZmWWWWkZmaWWiWkWWWWukWWX+YL0geeXWWWmWWWWaaWmWWeWWWWWWeWXWmWmWWWXaaWmWWW",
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
  "bJ3L800B0M082B0B0M0801010102211B0D083X01B3108090B310A0D080817660108093X10D0811331E0M08",
  "1T04133K031F02473707363607363607363601070408433301081B0H0M0M03031X40217363607063737070",
  "637370706373701070408173636010803610321021766070667070667070667010704081766010803331I0",
  "50B233I031K030M0M0F0F35030303031A033203172J0B0B071639390609363606093636060936360206040",
  "8163939020803331H15X0001H0010024G7L1E2010037L4G5J2EM3020274G7L5JCMBEL0K307000387L4G5JC",
  "MBEL0K3T21X18010084G7L5JCMBEL0K3T22X1D80202BX8X0T2UX14G7L5JCMBEL0K3VD19B1100CUX14G7L5J",
  "CMBEL0K3T2VDX8X0X990CXW0002CUX14G7L5JCMBEL0K3T2VDX8X0X990CXW0003C4G7L5JCMBEL0K3T2VDUX1",
  "X8X0X990CXW0000C4G7L5JCMBEL0K3T2VDUX1X8X0X9911CXW010437L4GYME03000047LYNT4GYME1I401017",
  "YPIYNT7L4GYMEZ1FYUK0700008YPI7LZ22YNT4GYMEZ1FYUK11841108YPI7LZ22YNT4GYMEZ1FYUK11841037",
  "YNT7L4GYMEYPIZ1FYUK1J7010084GYMEYPIZ1FaMJYUK7LYNT0800029aOHYNT7L4GYMEYPIZ1FYUKaMJ09100",
  "0BaOHYNT7LaMJ4GaPMaV2YMEYPIZ1FYUK11BZ1110BaOHYNT7LaMJ4GaPMaV2YMEYPIZ1FYUK11BZ110387LYN",
  "T4GYMEYPIZ1FaMJYUK08000094GYMEYPIZ1FaMJYUK7Ld42YNT119a011094GYMEYPIZ1FaMJYUK7Ld42YNT11",
  "9a010434G7LYME2JH3020164GfFF7LYMEf2HfCM3IKJ6X03408fIJ7L4GYMEf2HfHKfGIfCM08a10024fIJ7L4",
  "GYME1H411008fIJ7L4GYMEf2HfHKfGIfCM08a10027fIJ7L4GYMEf2HfHKfGI0710009fIJ7L4GYMEf2HfHKfG",
  "IfCMg77129i11109fIJ7L4GYMEf2HfHKfGIfCMg77129i1102040D10B0iN40A10E00ayWkyWWzukydkZtWWXd",
  "WWWXdWWfuW/mWZ+Z+Z+Z+Wu/mXxmWZtXxmzukyWWWWkyWXxnxnxnxndWWYkWZmX/WWXuWkXuXWWWWWkT0aWWeW",
  "WaWWWWWWWWWWWWWaWmWWWaWWmWWmWWWWWWWWWWWXWWWmWWWWWWWWWaWeeWWeWWWWWWWWWWWYWWYWXWWWaeYYWm",
  "XWWWmWmW00YWWaWWYmWWWWWWWWWbWWYWeWWXYWWeWWgWWWWWWWWWWWWmWWgWWWWWWWWWYWaaWWbWWWWWWWWWWX",
  "XWWXWWmWXYaXXWeWoWWfefW00aWdkWekydkZtXxmWWXWiXmXWWWeWjuXXtXtXtXtWWamWzuXXxmzukydkWiWWd",
  "iWmzmzmzmzmXWWWYWXuWxmWWuWcWuWpWWWWc00Xx//p//ul/////////r//x/l//zv//d//X///////////+l/",
  "/X/////////x/tp//m//////////zy//y/+l/zvtzz/l+h//blb/V0000A98BDGEACFH"]
@[expose] def ext_ar_dcanon : List (SigEntry × Nat) :=
  [(("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_install_rule : armIsa.Hints := _decH #[
  "YB43AB2M0303030M1702030403060507010605013303013232030132120412060906490206090209420206",
  "09020942020609020942030204041206090649030403070703030J0G050G05234360013001003504L831J3",
  "510045X54L8R6H2JG4D20575X54L8R6HLGKJX3707D00095X54L8R6HLGKJX37S7QM139aD10095X54L8R6HLG",
  "KJX37S7QM139aD104040G3090C4310301aE2310322310gzWWWWWZuWWdmZuXyW+WXkZtXuWWWWZ/T0aWmWYWW",
  "XWWWWWWWWWWWWWWWWWWWWWW00YWeWXWWWqWWWWWWWWWeWWWWXXYWWaW00aWWWXWXiWYYuXiWsWhWWcWpWumWWu",
  "WW00Z//v/d/y//+Z/////////l////yjx//t/V0002598BDG"]
@[expose] def ext_ar_install_rule : List (SigEntry × Nat) :=
  [(("ar_mvanish", [i64, i64], [.bool]), 48)]

@[expose] def hint_ar_mask6 : armIsa.Hints := _decH #[
  "81A0A0A000A000A031001300100000005000lW100000"]
@[expose] def ext_ar_mask6 : List (SigEntry × Nat) := []

@[expose] def hint_ar_do_gate : armIsa.Hints := _decH #[
  "cK330H0H1B0A0404000A0A030A030A0J6B630403330A01100B030B0M05000C0M051A00110A3B3340000400",
  "300A130M051B2A042A0X20X20G0G0G2E1B23303H23030305233B331B00030M05000A04460A0705331B0003",
  "0M052B630M050330304M0513030A2B1330304M052G0K0E0I0F0T0H0301110A110A0A0A0A0A0A10000A0A10",
  "0052024702470247000204085200080A003K000B2A004T2H4U0202020U0X034390B46050B0256060A26060",
  "X10X126050B0217070A070707070B020M05023207172M053B0202020B0E05301F050A03101B13004103003",
  "1X500130010454LF0FX59H7Q1J5U10164LNJ9HFGFX57Q136XS10064LFGFX5NJ9H7Q1M6XM10964LNJ9HFX57",
  "QXO306S00254LNJFX57Q9H135S10054LNJ9HFX57Q1M5S10554LNJFX57Q9H2KI5S20484LNJYUIZ4GZ7EFX57",
  "QZ0X21K8d010084LZ7ENJYUIZ4GFX57QZ0X22KM8d020194LZ7ENJYUIZBMZ4GFX57QZ0X22KH9k0203BZRK4L",
  "Z7ENJYUIZ4GFX57QZ0X2ZBMZSH0Bk0000CZRK4LZ7ENJYUIZBMZ4GZSHZT3FX57QZ0X217CZu010774LNJFX5Y",
  "UIZ4G7QZ0X207Z400084LNJYUIZ4GZ7EFX57QZ0X22KM8d020574LNJFX5YUIZ4G7QZ0X207Z40015FX5Z0X27",
  "Q4LNJ1M5710084LNJFHFX5YUIZ4G7QZ0X21M8cC103FcJMNJ4LcRHcRRcSX67QFX5Z0X2cLGcMKcOIcQTcNEcP",
  "F0Fk00018cJMNJ4LcRRcSX67QFX5Z0X208d0001CcJMNJ4LcRHcRRcSX67QFX5Z0X2cOIcMKcLG0Ck0002FcJM",
  "FX5Z0X2cLG4LcRHcRRcSX67QcOIcQTcNEcMKNJcPF0Fe60059cJMFX5Z0X2cLG4LcRRcSX67QNJ109a61109cJ",
  "MFX5Z0X2cLG4LcRRcSX67QNJ109a610324L7Q022000A4LNJeQKeRScRHcRRcSX67QFX5Z0X22GFAy0201C4LN",
  "JeQKeRScRHcRRcSX67QFX5Z0X2eUFf1I1GCy0100C4LNJeQKf5TeRScRRcSX67QFX5eUFf1IZ0X22GECYi0201",
  "E4LNJeQKf5TeRScRRcSX67QFX5eUFf1IZ0X2f7Ef8H3G01EYi0300Ef8H4LNJeQKf5TeRScRRcSX67QFX5eUFf",
  "1IZ0X2f7E4G01MEau0401Jf8H4LNJfHUfIX0eQKf5TeRScRRcSX67QFX5eUFf1IZ0X2f7EfCMfA0fB13G72JpW",
  "G300JfJGf8H4LNJeQKf5TeRScRRcSX67QFX5eUFf1IZ0X2f7EfCMfA0fB1fK70Jfm0002Lf8H4LNJfHUfIX0eQ",
  "Kf5TeRScRRcSX67QFX5eUFf1IZ0X2f7EfCMfA0fB1fL2fQ91GLXWpWG100LNJfHUfIX0fL2f8H4LfQ9eQKf5Te",
  "RScRRcSX67QFX5eUFf1IZ0X2f7EfCMfA0fB126DLYiY4210LNJfHUfIX0fL2f8H4LfQ9eQKf5TeRScRRcSX67Q",
  "FX5eUFf1IZ0X2f7EfCMfA0fB127X1LYiY4201MNJfHUfIX0fL2f8H4LfQ9eQKf5TeRScRRcSX67QFX5eUFf1IZ",
  "0X2f7EfCMfA0fB1fS627DMYYiY4203MNJfHUfIX0fL2f8H4LfQ9eQKf5TeRScRRcSX67QFX5eUFf1IZ0X2f7Ef",
  "CMfA0fB1g472DX1MYiY420M02090723407230122234ZC20E1X220G1ZF2200V231G12320C2204U220422204",
  "Y6220482200443312G112202120E032203YT4031010E22G1A2200322044aD5l///////////VgL51P51G51X",
  "ulaqWWiWWWXdWWWWWWWcXuWWXuWWWdWXuWWWlWWlZu+dmWaWWWWaWWWaXWWmcZtWoWmcZtWXuaWauWkWWWfnuW",
  "WzuYuWWWWWnuYyWkXWWWWWadWyW/WWWY00nYWaWXWWYWWmmYWWmWXWWYmWWWWWWWWeWYWWWWWWWWWWmWWWWWWW",
  "WWWYWmWWWmYWmWYWWWmWWmWWXWWWWWeWWWWWWfWmWWWWmWWaWmYWWWWXWWWWWW20XWemWYeemWXWWeWWmWeWWe",
  "aWeWWWWeWWWaWXeWWWWWWWWYeWWWbgqWeWWXWWWXWeXWWWXWWeeWWfWYmmWaWeWWWaWWbWmeaXWWWmaYWfXamm",
  "aWXWWXYq00uZWWWWaWYWWXWWaaWWWoamWWWuWuWYWWWWWWXWaXmiZWmWWWWWWWWWWWWWWWYXoWWWWYXoWWuWWW",
  "eWcWWWWmmcWiuWZmWWWWWuWaWWWWWWWWWXWiWWWWWWG0l///z/kl/vdkl/yv/l+kl/l/ddt/l///tl/t/p/yd/",
  "///////xl///met/l//y///z/ly///y//ldl/b/w+k/t/d///tudn+/dtz//+/tx/ais+/t/z/uXWtV0005B98",
  "BDGEACFHI"]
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
