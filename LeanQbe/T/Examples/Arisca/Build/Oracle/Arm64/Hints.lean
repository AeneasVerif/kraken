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
  ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X10)))]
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
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.slot 12 .w64), (.slot 11 .w64), (.slot 10 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X13)))), (.gpr ((XRegOrSp.reg (XReg.X14)))),
  (.gpr ((XRegOrSp.reg (XReg.X15))))]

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
  "C2808000000000003320311001014123010201020300oW000010fO0d/y100000"]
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
  "F3907082202023605060007081C330A3036143791035110361437920735232013001000ZmWZm00aeWW00eY",
  "aWW40XmWns00dlxql/N00000"]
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
  "00XuykWWzuWdWW00XWeY00YWYmmaX80uicXWiuWZWW00X////uZ/w+/tzF0000A98BDGEACFH"]
@[expose] def ext_ar_munion : List (SigEntry × Nat) := [(("ar_sigbit", [i32], [i64]), 0)]

@[expose] def hint_ar_compact : armIsa.Hints := _decH #[
  "X8303U003V203X0100B500000010602020404570749074907490007040457000400060D0D0X10008100050",
  "1431D101004GVBUNX0432DX1402017GVBUNX043SX1RDX4607Y00009GVBUNX043SX1RDX46X62X31109Y0100",
  "9GVBUNX043SX1RDX46X62X31109Y01000eWWWZuWZu+dnyWWdWtjvR0aWYWWmWWWWWWWWWWWWW00YWXWWgWWWW",
  "WWbWWYWWW00cWWeXWiZWuaWfpWZWuO0X/u/y//X//////n//x///V00000"]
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
  "1322320ZnuWXxmkyWWW/mWZ+WZmkWkydkWWWWWdfWWayWWdkZayycWWXuWddddWWhsL0YWWWYWWWWWWWaWWWWW",
  "WWWWWWoWWeaWWWWWWeWWWmWWWWemmWmWWWWWYWW00mWXWWWXWWeWmWXYWWaWWWmWWWWfWWaYWWWqWWaWWWeWWW",
  "eaeeWgWWWWXfWW00XmucivmciWeWjmWXsWXmcZcjpcWWWWWZWWWWaWvpcXWWiWWWWuXZZZZWWXm00kl/z///z/",
  "/ikl/zv//t//+/////juWtx//+t//t///l///ltld/X////yb//V0003B98BDGEACFHI"]
@[expose] def ext_ar_sort_combine : List (SigEntry × Nat) :=
  [(("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_gallop : armIsa.Hints := _decH #[
  "X45E0K0M0C230303031X70L0G0C630303031X70106090C28032M0M0M230303031X7030L0G0803400130011",
  "038I5H4J2EK302004AK8I5H4J4LGEM4040538I5H4J2LG302010A0E20A40C30G10D00iWWWWiWWZ00mWWWWXW",
  "WWeW00eWWWnWmWaaW80XZbmWWZaWWv00le//+y+//pt/F0000898BDGEAC"]
@[expose] def ext_ar_gallop : List (SigEntry × Nat) := [(("ar_mcmp", [i64, i64], [i32]), 0)]

@[expose] def hint_ar_merge_products : armIsa.Hints := _decH #[
  "YB43004L2I2K2E3M1G1J1H23301X11295033F033303030745353305031589492929010605150309060D053",
  "A05330303031A05330A2311073207172B0B0F3737210X23333232313131313012V04C00000000KXAX1XAX5",
  "5T4X04R9X8X80X8NELXC2XCX96XA6PX1HNEVJKKTGHIRM41X2DVKXn4400NXI1XJX2XKDXAX1XAX55T4X04R9X",
  "8X80X8NELXCX96XA6PXLVX1HNEVJKKTGHIRM3UF7Naf0301N4X04R9X8ELX80X8NXCX96XA6PXLVX1HY5UVJTG",
  "RMY6FHINEKKXAX1XAX55TY773X26DNYWWY4300NY6FXAX1XAX55T4X04R9X8Y77X80X8NELXCX96XA6PXLVX1H",
  "NEVJKKTGHIRMY5U316DNYY8301QY91YA6Y6FXAX1XAX55T4X04R9X8Y77X80X8NELXCX96XA6PXLVYBDX1HNEV",
  "JKKTGHIRMY5U13Qef0101PY6FXAX1XAX55T4X04R9X8Y77X80X8NELXCX96XA6PXLVX1HNEVJKKTGHIRMY5UYB",
  "DYJ311PYY8100PY6FXAX1XAX55T4X04R9X8Y77X80X8NELXCX96XA6PXLVYBDYJ3X1HNEVJKKTGHIRMY5U216P",
  "YY8204IZLDXAX55T4R9X8X8NELXCX96XA6PX1HNEVJKKTGHIRMXLV21X2IaK200OZK6ZLDXAX1XAX55T4X04R9",
  "X8X80X8NELXCX96XA6PX1HNEVJKKTGHIRMXLVZJX2Y5U0OYaG002KZLDELX8NXCX94R6P9X8XLSY6FZJX2X1HV",
  "JTGHIRMXAX55TNEKKY5X60KYWY8002LZLQXAX55T4R9X8X8NELXCX96PX1HNEVJKKTGHIRMXLSY6FZJX2aL1aK",
  "30LaK00O063100H10J0043500K0022J1V2391023711230L62384G832234336733M0G2222342762L02J1217",
  "2K52M3XP22489836634733M32N2G2662742L02J12172K52M32N202274522L03C2662J12172K52M32N2522J",
  "1322N23234702031462742K52M3I62742K52M3V42J1209262L02J1217022090bbcvxmqyyWYkhWyWXuWWWXp",
  "dp+WdWWZpmlrkwrxjtI0mWWWWWWWWWWWWWWXaWYXWYWWWWWWWeWWWYWWWWWWWW00eWWWWWWWWWYmWWYWoWXemX",
  "WWWWWaWaeWWXWWWWWWWW00nWWWeWWYWWiWimWWWWWWXaWZWWvnmWWcWWeWX00d/d/////////w///x+x/zkWy/",
  "////s/tl//z////////V000AB98BDGEACFHI"]
@[expose] def ext_ar_merge_products : List (SigEntry × Nat) :=
  [(("ar_sort_combine", [i64], [i32]), 128),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_apply : armIsa.Hints := _decH #[
  "aG3X2131011121I333F20302E130B601B2000000J4G0000002M052A0B523202010305130H021707050I0I0",
  "217070500010M1305100305030005000503055B5303030M03111303011A060B521A02070807320B020B070",
  "4072311041G05132J0333033021231J4B633101010H29130B33230A22172B0B03023K2G2502311G0G0G120",
  "2020212370222121M02020J0J2I052305K00130010094LHIFX6DX57X25TX5X9BO9P2G09X6200DX5X95TX0R",
  "PFIKX3EFX6HI4LDX57X2BO9P3GHMDc2301EX5X95TX0RPFIKX3EFX6HI4LDX57X2BO9PX9M2G0Ec2204D4L5TD",
  "X57X2Y2GY2X8F2FX6X5X9BO9PY30HI11Dac2100D4LY30HIF2FX6Y2X8D7DX57X25TX5X9BO9P213DmS205A4L",
  "5TDX57X2Y2X8YMHFX6X5X9BO9P0AY2004A4LBO9PFX6X5X9Y2X85TDX57X2YMH1JAY8100B4L5TDIDX57X2Y2X",
  "8YMHFX6X5X9BO9P2GJBa2201D4L5TDIDX57X2Y2X8YMHFKFX6X5X9BO9PZQG1JDi2101E4L5Ta2MDIDX57X2Y2",
  "X8YMHFX6ZQGaC6X5X9BO9P231EXe2201F4L5Ta2MDIDX57X2Y2X8YMHFX6ZQGaC6X5X9BO9PaF113FXe210734",
  "LY2GY2X82MJ30200G4LBO9PFX6c13c1XBbU1bUXCbMRbR0bRXDX5X9Y2X85TDX57X23MJ2GeW8301E4LBO9PFX",
  "6c1XBbUXCbMRbRXDX5X9Y2X85TDX57X2cB22MJEXW8200H4LcPScRQBO9PFX6c1XBbUXCbMRbRXDX5X9Y2X8cB",
  "NcMH5TDX57X23IMJHmX0301I4LcPScRQBO9PFX6c1XBbUXCbMRbRXDX5X9Y2X8cBNcMH5TDX57X2cTI2MJImX0",
  "201McUMcVJ4LcPScRQBO9PFX6c1XBbUXCbMRbRXDX5X9Y2X8cBNcTIdBFdAEcMH5TDX57X20MmWa0002NcUMcV",
  "J4LcPScRQBO9PFX6c1XBbUXCbMRbRXDX5X9Y2X8cBNcTIdBFdAEcMH5TDX57X2dJK2G3NamWa0210NcUMcVJ4L",
  "cPScRQBO9PFX6c1XBbUXCbMRbRXDX5X9Y2X8cBNcTIdBFdAEcMH5TDX57X2dO30NmWa000Q040H1090B832430",
  "3361350020A0J4380311F220162208B239B02202E2242XC2212YQ2310G22B9063C03B33A15222862261222",
  "3B1227C022L206340335374B220512216140F10C0V220142210P2202422B90aWWWapZmaWkWjuWYuiXidkZw",
  "xkkcWWXmWZmWtWXWedX+WWWYaWmYWWzuWWXuXnkXjxkvgL0eeWWWWWWWWaWWWWYWWWWWWWWWWWaaWWemYYWWeW",
  "WWWWWWXWWWWWXWWWWmWYWaWWWWWWW00aaWWWWWWWWYWWYmXWaWWWaWWWWWYYWYaeXXWYaWWWYWmfWmmaWmWmWW",
  "qeWWWYWaWWWWW00cWWXXnWcWWyWWWWWXocWWfYcYWWWmWXmWZWWWXmWWWaWeWYceWYiuWWmuimaWauYWW00Z//",
  "pp////////x//w/z/t///t/////vv/xtlzz/xt///x+/b+kdm+/+l/+td///x/t/////V000DB98BDGEACFHI"]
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
  "YR530A1I0I230B133G010K3B5M03081K0B3A0E0B100308031M0M013G0G210A0A010B2801020A075801020A",
  "001J050H050310051K0K3B53320A0313080300330A010E1B33130A1103320A0313080300330A010E1B3313",
  "0A1M05031005L0013001012DI4L02100024LDI1M2210134LDIIM03200514L0100003X7K4LDI1H351014DIX",
  "7K4LX9H0430005XDEX7K4LDIX9H1J5B1016XDEX7K4LDIX9HXFJ06B001AXT3XU0XDEX7K4LDIX9HXFJXMMXSG",
  "0AvC000AXDEX7K4LDIX9HXFJXMMXSGXT3XU00AcB0028XDEX7K4LDIX9HXFJXMMXSG2308cB2018XDEX7K4LDI",
  "X9HXFJXMMXSG2768cB20414L01000024LZ0K1M2210174LZ0KZ5MZ8HZ9IZ6GZ7J07200074LZ0KZ5MZ8HZ9IZ",
  "6GZ7J07200184LZ0KZ5MZ8HZ9IZ6GZ7JZE208a200834LZ0KZ5M03200064LZ0KZ5MZ8HZ9Ia7106X200184LZ",
  "0KZ5MZ6GZ7JZ8HZ9IaC208a200502090R40G10D0Y74061020X640D10B0040E10G00aWWaWWYWkWmyWYWWXWd",
  "WekWkeYWWWWWWWWXumWZWmWWWekWvYL0efWanWWWaWWamYemWWYWWWWWWaaaWYWWYWWYWWWYXYaWWWWW00maWm",
  "WWaXWYYWWeWWYWmXXWWmWeYYWWWWXXWWXWmYXWWWmWYWe00mdWWaWWWWWeZmWYWWWWWWWWWWWWWyWWXWWWWWXc",
  "WWW00+/p+///tz/xx//l//x+/zz/+//lvv+Z/Xzj//yktxyl/+//x/lV0000898BDGEAC"]
@[expose] def ext_ar_build_sp0 : List (SigEntry × Nat) :=
  [(("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool]), 112),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_merge_products", [i64, i32], []), 304)]

@[expose] def hint_ar_load_rule : armIsa.Hints := _decH #[
  "Y6333K131I4305233M233E2F2T2X25B13000J30000003020001050H0701050404110701470107010741010",
  "70107410107010741000104041107014700044043231313030H0H0G05500130010184LBKFIXCX2X9TX6FX3",
  "ESM1G86103C4LBKFIXCX2X9TX6FX3ESMXJGY2HXMJXT30CXW6000D4LBKFIXJGY2HXCX2XMJX9TX6FXT3X3EXU",
  "2SM10DYY6100D4LBKFIXJGY2HXCX2XMJX9TX6FXT3X3EXU2SM10DYY6101020900XfqvyW+WWZuZuZuZuWWWWk",
  "WdxjtjxYrgT0mWWWWWmWWmWWWWWWWWWWWWWWWWWWWWWWW00eWWWWWeWWgWWWWWWWWXgYWWWeWWWWWeWW00mWWW",
  "eWhWXXiXiXiXiWXWZaWWXanWuWWW40Z/d/////d//X////////yex///l/////l//V0000B98BDGEACFHI"]
@[expose] def ext_ar_load_rule : List (SigEntry × Nat) := [(("ar_msig", [i64], [i64]), 48)]

@[expose] def hint_ar_store_rule : armIsa.Hints := _decH #[
  "YF3XE213X0213U2V2XA810B4101010206070104010905060D09050931010759010749040417090D094D070",
  "90D070D4707090D070D4707090D070D470107040417090D094D010401060601010X1010811411360013001",
  "00350437XE0350007RXA43OVEX0LU507XE1X17Z01049RXA43OVEX0LU507XEX6X1XL609Z0000BRXA43OVEX0",
  "LU507XEX6X1XL6XE6XD211Bp0100BRXA43OVEX0LU507XEX6X1XL6XE6XD211Bp01000bkmWWWXyWWZuXyW+Wl",
  "WWZulmyWWWdW/zsztD0eWXWWWmWWWWWWWWWWWWWWWWWWWWWWWWW00aWWmWWgWWWWWWWWWYmWWWWmnWWYWWWWW0",
  "0YWWWmWsWXXiWsWhWbmWWuXmieWXoWWWoaZ00Z///n/+l//X/////////u////+cz//x/////V00000"]
@[expose] def ext_ar_store_rule : List (SigEntry × Nat) := []

@[expose] def hint_ar_build_R : armIsa.Hints := _decH #[
  "d83333131316130U0X12B47030033030307020B511A01210B01001304140B0D00030X10202030X00905300",
  "3010020030020031333030513030513051313131000135X23B3M00033000000M0L002F001T0B571A060727",
  "0B07021304120E0B3D020D0B731A0X10X02X10B0X10X10X10X1060A03090704440X13X10A0704320704220",
  "90B423702221H0J0I0G0523052L1M0B040B4030303300040543050X2383B5I033J031H0M45000133330303",
  "03110101001A00033200172M0B0B0503301003231G051313131320150G050G0G0H050J0J0I350500013333",
  "03030332310101001X3330F0E330F0I05820100051582010005X30013001006FXAFR4KBVBX6KU3DX1X06R3",
  "006H6BVBX64KFRKU4DX1X096M401CH6BVBX64KFXAFRKUS9RX0X72QX1PD10CnM100CH6X67BVBX64KFRKUS9R",
  "X0X72QX1PD203CnC201DH6X67BVBX64KFRKUS9RX0X72QX1PDXA310DnC10464KBX6FRKUYAX0Y9X106600544",
  "KBX6FRKU2IH4620114K1T1010044KBX6FRZNX233IH4E301BZTIZUH4KaDFaGTZNX2a9La8MBX6FRZSX512Bx0",
  "100B4Ka8MZTIZUHa9LBX6FRZSX5aDFaGTZNX2223BXZG201C4Ka8MZTIZUHa9LBX6FRZSX5aDFaGTZNX2aJ312",
  "CXZG10254KBX6FRZNX2ZSX52IH5E200A4KaDFaGTZNX2a9La8MBX6FRZSX5b7E3IHGAcO301E4KaDFaGTZNX2a",
  "9La8MBX6FRZSX5b7EbBGb9IbAHbED2J9EcO200E4KaDFaGTZNX2bEDa9LbBGa8MBX6FRZSX5b7Eb9IbAH47269",
  "Ev8401FbH24KaDFaGTZNX2bEDa9LbBGa8MBX6FRZSX5b7Eb9IbAH47693FXoG484JcB6cC94KaDFaGTZNX2bED",
  "a9LbBGa8MBX6FRZSX5b7Eb9IbAHcA7bH2cD30JeZb0004E4KaDFaGTZNX2a9La8MBX6FRZSX5b7EbBGb9IcTJb",
  "AH230EcO2034dRLdTMdPT4K0400004dRLdTMdPT4K13401004dRLdTMdPT4K13401063dPTeRX24K3LM330301",
  "14K1G1010034KeSLdPT2MG3020154KeSLf9IdPTf5G3JHM543408fMM4KeSLdPTf5GfLHfKJf9I08a10028fMM",
  "4KeSLdPTf5GfLHfKJf9I08a10047eTMeSL4KdPTeRX2hJReUX51070101AeTMeSL4KhTJhPGhQHdPTeRX2hJRe",
  "UX53IEFAO370DhVIi1Fi0EhQHdPTeRX2hJReUX5eTMeSLhTJhPG4K0DZW7003Ai0EhQHdPTeRX2hJReUX5eTMe",
  "SLhTJ4K11Ae1110Bi0EhQHdPTeRX2hJReUX5eTMeSLhTJhPG4K201Bu12329hQHdPTeRX2hJReUX5eTMeSLhTJ",
  "4K2019a023D020A0623205231042201ZQ220154300232aC220002211XP2300XP40G10D0XF2311322003223",
  "10luWX/WXudWdkZtWWWWWqoeXcbuWWayWYZtWfddXuWdWWyyyyWXeWWfnuWWZmWyWWWWiYyWWWWiYyYiXuXxnY",
  "oeaaabaqgWWWWWWcYyWdWcbgT0YWWWWWWWWWWWYeWXWWWWmWWWaWWWeWWWYWWWWaYWYWWWWWWeXXWWWWeYWYaW",
  "nWmYWeWWWYWWeWWWWWWWWWWYWWWWWWWWYWWXWWeWWWWWWW00eWWnWWYWWWeWWWWXaWWmWWWeWWWYqWWaWWWXWW",
  "WYYXWXeWWWWbaWmmWWWaXWXYWemeXWaWeYXWWaWeWWWYWWWWWnXWWWWWWXWWemWaWeWWeWW00cuWWxWWuZXpcv",
  "pWWWWWWWWWWWmWWWaWuvpWWWZWWWZWaiiiiWWWWYWWmWWXmWkWWWucWiYWmYcWiWWiqWWWWWWWmmWWWWmWZaWX",
  "ZWiXpmWWW00X/d/+y//x///l////ztWY////l///wt//t///z///xxy/yd////mt+kl///py/yx/kllz/t/lxy",
  "v/t/l///x////+yb//////y/yki/t/l//l//V0003B98BDGEACFHI"]
@[expose] def ext_ar_build_R : List (SigEntry × Nat) :=
  [(("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_ttsim : armIsa.Hints := _decH #[
  "ZL5G121X0100U8B0B4705560A2927052A0107030101070B610A2723053B030I000XA360B5D0A0907051A07",
  "0D07090B070D04590A0D0705070C070507370L0L0M0M170A0XF0XG0B8D0A295XE0A2V27054A0H070H09070",
  "D0A07090V07090XE0B8D0A295XE0A2V27055B0707071B0D0D0D04570X1070406043L1V3MM0023000200961",
  "9GDX043GUB2F07I5X53VX1J9eH3016F0GUDX07I5X5NX12696I2008NX1GU6143F0DX07I5X52978a62208NX1",
  "GU6143F0DX07I5X52978a62019NX1GU6143F0DX07I5X5S72699i62029NX1GU6143F0DX07I5X5X272699a62",
  "0327I5X5217222006F0GUDX07I5X5NX131736I3017F0GUDX07I5X5NX1XR32177I204EYFXANX1OJ619GDX04",
  "3GUB2F07I5X5MVYJ619Ega9100EYFXANX1OJ619GYJ6DX043GUB2MVF07I5X5297Eef9202ENX1619GDX043GU",
  "B2F07I5X5MVOJYFXAYJ60Ein2001EYFXANX1OJ619GB2MVYJ643DX0GUF07I5X52D7Efa9208HF0a3XFDX0YFX",
  "AOJ619GNX1YJ67IZVMZTLa4XG43GUB25X549VDXEHYtfA400H43a4XGa3XFF0DX0YFXAOJ619GNX1YJ67IZVMZ",
  "TLGUB25X5579VDXEHYzb6501Ka8V43a4XGa3XFF0DX0YFXAOJ619GNX1YJ67IZVMZTLGUB25X5a67aAXE29DKb",
  "wgC202KaJ9aKD43a4XGa3XFF0DX0YFXAOJ619GNX1YJ67IZVMZTLGUB25X5a672VXEKhqqO203FYFXAOJ619GD",
  "X043GUB2F07I5X5NX1YJ6ZVMZTL49VDXEFzY5400HF0a3XFDX0YFXAOJ619GNX1YJ67IZVMZTLa4XG43GUB25X",
  "5579VDXEHYtfA501KbMVF0a3XFDX0YFXAOJ619GNX1YJ67IZVMZTLa4XG43GUB25X5bK7bOXE29DKbkoK202Kc",
  "19c2DF0a3XFDX0YFXAOJ619GNX1YJ67IZVMZTLa4XG43GUB25X5bK72VXEKgzb8204020E46230102220Y8221",
  "00pokWWjuYYWWidXmyWWWWWukZXuWaZmWWXuWWWWdWyXWWukWWWWukWWX+YL0qmXWWaWWWWXWYWWeWWWWWWaWW",
  "meWeWWWWfWYWWWWmYWYWeWW00oWWYWWWeWmWYWaWWWmXWWaWemWYeXWWaaWaWYWWWmXWYWWeXWXWqWW00uYWWa",
  "mWWWWaYWmeWWWWWeaXWmWXXmWWWuWWWWZWaWWWeaWWWWeaWWWWW00Z///+f//wcd/d+//x/tv+klz//t/k//ul",
  "yt/ttxo/x/Z+lz/xy/dz/y+t//V0001698BDGE"]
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
  "bB3L800B2B0B01010102211B3X11B3108090B310A0817660108093D1X00811331E1M081T04133K031F0247",
  "3707363607363607363601070408433301081B0H0M0M03031X402173636070637370706373707063737010",
  "70408173636010803610321021766070667070667070667010704081766010803331I050B233I031K030M0",
  "M0F0F35030303031A033203172J0B0B0716393906093636060936360609363602060408163939020803331",
  "H15X2001H0010024G7L1E2010037L4G5J2EM3020044G5J7LCM1E4010174GCM5J7LBEJ0I307000284G5J7LC",
  "MBEJ0I3P21D801008P24GCM5J7LBEJ0I32DX08020094GCM5J7LBEJ0I3P2RX01D90101BX2X1P2QD4GCM5J7L",
  "BEJ0I3RX019B1100CQD4GCM5J7LBEJ0I3P2RX0X2X1X390CXW0002CQD4GCM5J7LBEJ0I3P2RX0X2X1X390CXW",
  "0002C4GCM5J7LBEJ0I3P2RX0QDX2X1X390CXW0000C4GCM5J7LBEJ0I3P2RX0QDX2X1X3911CXW010437L4GYG",
  "E03000047LYHT4GYGE1I401017YJIYHT7L4GYGEYRFYOK0700008YJI7LYS2YHT4GYGEYRFYOK11841108YJI7",
  "LYS2YHT4GYGEYRFYOK11841037YHT7L4GYGEYJIYRFYOK1J7010084GYGEYJIYRFaGJYOK7LYHT0800029aIHY",
  "HT7L4GYGEYJIYRFYOKaGJ091000BaIHYHT7LaGJ4GaJMaP2YGEYJIYRFYOK11BZ1110BaIHYHT7LaGJ4GaJMaP",
  "2YGEYJIYRFYOK11BZ110387LYHT4GYGEYJIYRFaGJYOK08000094GYGEYJIYRFaGJYOK7LcU2YHT119a011094",
  "GYGEYJIYRFaGJYOK7LcU2YHT119a010434G7LYGE2JH3020164Gf9F7LYGEeSHf6M3IKJ6X03408fCJ7L4GYGE",
  "eSHfBKfAIf6M08a10024fCJ7L4GYGE1H411008fCJ7L4GYGEeSHfBKfAIf6M08a10027fCJ7L4GYGEeSHfBKfA",
  "I0710009fCJ7L4GYGEeSHfBKfAIf6Mg17129i11109fCJ7L4GYGEeSHfBKfAIf6Mg17129i1102040D10B0i94",
  "0A10E00fuWzuWXxmzukydkWWYkWWWYkWWpmX/WWdydydydyXn/WZtWWdkZtXxmzuWWWWzuWZtZtZtZtYkWWYkW",
  "XuW/mWkWZmkaWWWkT0eWWmWWeWWWWWWWWWWWWWeXWWWWeWXWWXWWWWWWWWWWWWYWWXWWWWWWWWWWeWmmWWmWWW",
  "WWWWWWWWaWWYWWmWWWWmmaWmWWYW00aWWeWWbWWWWWWWWWWgWWaWmWWYaWWmWWqWWWWWWWWWWWXWWWqWWWWWWW",
  "WWaWeeWWgWWWWWWWWWWYYWWXWWeWWnWeeYWeWYnW00eWkyWmzukydkZtWWWYWuZWYWWWmWxmYZkZkZkZkWWfWX",
  "xmYZtXxmzukyWuWWkuXXxXxXxXxWYWWWYWWyWjuWcWXmcYiWWc00Zt//d//m//////////h//t+///xp/+l/+Z",
  "///////////y//+Z/////////t/ld//X//////////xv//y//d/+z/llx/l/wz/V0000A98BDGEACFH"]
@[expose] def ext_ar_dcanon : List (SigEntry × Nat) :=
  [(("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_install_rule : armIsa.Hints := _decH #[
  "YA43AB2M0202020M1702030403060507090605063303023636030236160404120609064902060902094202",
  "060902094202060902094203020404120609064903040307070303031G05214170013001003504L8R13351",
  "0044L5X58R6H2JG4E20154L5X58R6HLG135E10474L5X58R6HLGKJX3707E00094L5X58R6HLGKJX37S7QM139",
  "aE10094L5X58R6HLGKJX37S7QM139aE103040G3090C4310301aI22410gzWWWWW+WWXyW+WlWdmWXkZtXuWWW",
  "WZ/T0aWWWmWWeWWWWWWWWWWWWWWWWWWWWWW00YWWWeWWbWWWWWWWWWXeWWWWXXYWWaW00aWWWeWhWWmsWhWbmY",
  "uWWcWpWumWWuWW00Z//v///d//m/////////yl////yjx//t/V0002598BDG"]
@[expose] def ext_ar_install_rule : List (SigEntry × Nat) :=
  [(("ar_mvanish", [i64, i64], [.bool]), 48)]

@[expose] def hint_ar_mask6 : armIsa.Hints := _decH #[
  "81A0A0A000A000A031001300100000005000lW100000"]
@[expose] def ext_ar_mask6 : List (SigEntry × Nat) := []

@[expose] def hint_ar_do_gate : armIsa.Hints := _decH #[
  "cD330H0H1B0A04040X20A0A030A030A0J6B630403330A01100B030B000C0M051A00110A3B3340000400300",
  "A130M051B2A042A0T0T0G0G0G2E1B23303H23030305233B331B00030M05000A04460A0705331B00030M052",
  "B630330305M0513030A2B1330304M052G0K0E0I0F1H0301110A110A0A0A0A0A0A10000A0A1000520247024",
  "70247000204085200080A003K0B2A004B2H0B4U0202020U0X034390B46050B0256060A26060X10X126050B",
  "0217070A070707070B02023207174M053B0202020B0E05301F050A03101B130041030031X800130010444L",
  "FX29H7X61J4E10154LNJ9HFX27X6135S10054LFX2NJ9H7X61M5Q10564LFX2NJ9H7X6UM06Q00364LNJ9HFX2",
  "7X6XM306S00254LNJFX27X69H135S10054LNJ9HFX27X61M5S10554LNJFX27X69H2KI5S20484LYSIZ2GZ5EN",
  "JFX27X6YUT1K8d010084LZ5ENJYSIZ2GFX27X6YUT2KM8d020194LZ5ENJYSIZ9MZ2GFX27X6YUT2KH9k0203B",
  "ZPK4LZ5ENJYSIZ2GFX27X6YUTZ9MZQH0Bk0000CZPK4LZ5ENJYSIZ9MZ2GZQHZR3FX27X6YUT17CZu010774LN",
  "JFX2YSIZ2G7X6YUT07Z400084LYSIZ2GZ5ENJFX27X6YUT2KM8d020194LYSIZ2GZ5ENJFX27X6YUTb3M139d0",
  "10374LNJFX2YSIZ2G7X6YUT07Z40015YUT4L7X6FX2NJ1M5D10074LNJFX2YSIZ2G7X6YUT1M7Z4103EcGMNJ4",
  "LYUTcOHcOX5cPR7X6FX2cIGcJKcLIcKEcMF0Ei80018cGMNJ4LYUTcOX5cPR7X6FX208c8001CcGMNJ4LYUTcO",
  "HcOX5cPR7X6FX2cLIcJKcIG0Ci8002EcGMFX2cIGYUT4LcOHcOX5cPR7X6cLIcKEcJKNJcMF0EeA0059cGMFX2",
  "cIGYUT4LcOX5cPR7X6NJ109aA1109cGMFX2cIGYUT4LcOX5cPR7X6NJ109aA10324L7X602200094LNJeNKYUT",
  "cOHcOX5cPR7X6FX22GF9i8201B4LNJeNKYUTcOHcOX5cPR7X6FX2eQFeTI1GBi8100A4LNJeNKeTIYUTcOX5cP",
  "R7X6FX2eQF2GEAiG201C4LNJeNKeTIYUTcOX5cPR7X6FX2eQFf3Ef4H3G01CiG300Cf4H4LNJeNKeTIYUTcOX5",
  "cPR7X6FX2eQFf3E4G01MCv0401Hf4H4LNJfEUfFX0eNKf70f81f9MeTIYUTcOX5cPR7X6FX2eQFf3E3G72HvWG",
  "300HfGGf4H4LNJeNKeTIYUTcOX5cPR7X6FX2eQFf3Ef9Mf70f81fH70HXo0002Jf4H4LNJfEUfFX0eNKf70f81",
  "f9MeTIYUTcOX5cPR7X6FX2eQFf3EfI2fN91GJevWG100JNJfEUfFX0fI2f4H4LfN9eNKf70f81f9MeTIYUTcOX",
  "5cPR7X6FX2eQFf3E26DJZaY4210JNJfEUfFX0fI2f4H4LfN9eNKf70f81f9MeTIYUTcOX5cPR7X6FX2eQFf3E2",
  "7X1JZaY4201KNJfEUfFX0fI2f4H4LfN9eNKf70f81f9MeTIYUTcOX5cPR7X6FX2eQFf3EfP627DKpaY4203KNJ",
  "fEUfFX0fI2f4H4LfN9eNKf70f81f9MeTIYUTcOX5cPR7X6FX2eQFf3Eg172DX1KZaY4206EfGGf4H4LNJeNKeT",
  "IYUTcOX5cPR7X6FX2eQFf3Ef9M201EXo020H0209072320A2212Z920E1X220G1aC230G12310C2202U220222",
  "202Y62202C22G012201120E0YU4031010F22G0E22020Zm+feWWuWWWXdWWWWWWZWyWWWyWWWXuWyWWWdmWdny",
  "lZuWYWWWWYWWWYWmmeZXxmfWeXmzudWmWpWXuWWXcdWWZtWhWWWWWYdWhmXuaWWWWadWyW/WWWY00XYaWeWYWW",
  "aWeeXWWeWWmWXeWWWWWWWWaWXWWWWWWWWWWeWWWWWWWWWWXWeWWWeXWaWWWWYWWYWWWaWWWWXWWWWWWXaYWWWW",
  "YWWWmaWeWWWXWWWWWW20YWnWWamnWWWWaWWeWaWWaYWaWYYWYWWWYWWqWWWWWWWWXaWWWYrgWaWWWmWWWmaWmW",
  "WWWXXWWXaWgYWWmXWWWWmWWqYXWmaWWYWmeYYammaWXWWXYq00XmcWWWWeWaWWXWYYWWWfYeWWWiWiWWmWWWWW",
  "WmYWucXmeWWWWWWWWWWWWWWWXWvWWWWWmimZWWWXWWuWWWYYWuXpWWkWWWWWZWWmWWWWWWWWXWiWWWWWWG0///",
  "/x+y//oky//y/t/dd/t/ppx/t/xxzx/x/v/+Z////////zt///uah/t//+l//+/t+l////zyz/yt/hvx+/y///",
  "+/W+dxy+/t//x+/lvus+/t/z/uXWtV0003B98BDGEACFHI"]
@[expose] def ext_ar_do_gate : List (SigEntry × Nat) :=
  [(("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_mask6", [i32], [i64]), 0),
   (("ar_ttsim", [i64, i32, i32, i64], [.bool, i64]), 64),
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
   (("ar_apply", [i64, i32], [.bool]), 512)]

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
  "4L01000014L1M1010314L01000014L1M1010414L01000014L1G1010324LYPG020001020900neWWXWdXWWXa",
  "eWXaXnWWd//mWWYWWYWWWWZmYWZmcWaH0maWaWWaWWWWWWWWWWmWWWaeeWeeWoXWWWWWaWWWWW00YaWeWWWmWW",
  "WWWWWWWaYeWmWWWaWeaWeWWoeWWeYeWmaW40mWYWWWWWWWWWWWWWWWWWWWWWWWWWXbXmWWXmWom00lxt/Z+d+/",
  "/////////txl+////n/ln/l/+hl//lvl+/maN0000498BD"]
@[expose] def ext_arisca_check_aig : List (SigEntry × Nat) :=
  [(("ar_parse_art_header_and_tables", [i64, i64, i64], [.bool]), 112),
   (("ar_setup_dynamic", [i64], [.bool]), 64),
   (("ar_do_gate", [i64], [.bool]), 240),
   (("ar_do_cone", [i64], [.bool]), 560),
   (("ar_build_sp0", [i64], [.bool]), 384),
   (("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_apply", [i64, i32], [.bool]), 512),
   (("ar_build_R", [i64, i32], [.bool]), 128)]

@[expose] def hint_ar_check_main : armIsa.Hints := _decH #[
  "010013001020632231430002060000200000XV00030"]
@[expose] def ext_ar_check_main : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 96),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 608)]

@[expose] def hint_arisca_check_bytes : armIsa.Hints := _decH #[
  "O6A0A0A0905090509050909090D0807061D790D040829083340013001076O743506172P60600006O743506",
  "172P619601006O743506172P619601000qWmWgrgWWWW00eXWWWWWWWW00aWqWWWWmfaL0YWWWWgao00Z///p+",
  "Z///+kaoL00000"]
@[expose] def ext_arisca_check_bytes : List (SigEntry × Nat) :=
  [(("ar_check_main", [i64, i64, i64, i64, i64], [.bool]), 640)]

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
