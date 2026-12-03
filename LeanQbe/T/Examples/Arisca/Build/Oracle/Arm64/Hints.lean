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
  (.flag (LeanQbe.T.Arm64.ArmCond.le)), (.flag (LeanQbe.T.Arm64.ArmCond.gt)),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.slot 2 .w64), (.slot 0 .w64),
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
  "F651104080201010102070004040A01300330100340243563027203403708297034001040610130G0Xa40Y",
  "YmWo20mW00Zxud+hR00000"]
@[expose] def ext_ar_pnum : List (SigEntry × Nat) := []

@[expose] def hint_ar_pch : armIsa.Hints := _decH #["44C130B011002310020004000H000X+T00000"]
@[expose] def ext_ar_pch : List (SigEntry × Nat) := []

@[expose] def hint_ar_pvarint : armIsa.Hints := _decH #[
  "F6C1200020606090906071A010804012003301003402435D307120341040710130eW80eWW00YamW20ZW00d",
  "xo//R00000"]
@[expose] def ext_ar_pvarint : List (SigEntry × Nat) := []

@[expose] def hint_ar_parse_aig : armIsa.Hints := _decH #[
  "XE38030B130B130B130BPB040E0F030G0B0H0H4G0G2I00200A0A0B78003J051E0B2J0I6A08020503073302",
  "02030H05400130010K5X9F4K5L6MQE11501007X9FQEX4I4KXKH5L6M21J7G2255X9F4K5L6MYKE20H5G22A06",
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
  "2KRO0OQ07000J14L01000014L1M1011234LbHMbJ003200314L01000014L1M1011224LcAM02200514L1M101",
  "1224Ld8M02200L02090C2301223212233122311020814234122351223612237122200122021220352231N2",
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
  "J26010B0B11120B0442170B01040803080308032001300113366504311311100YyWq00aWWWX00YeWgWK0aW",
  "W00vavl/h+700000"]
@[expose] def ext_ar_mcmp : List (SigEntry × Nat) := []

@[expose] def hint_ar_mhas_from : armIsa.Hints := _decH #[
  "F3907082202023605060007081C330A3036143791035110361437920735232013001001E51ZmWZm00aeWW0",
  "0eYaWW40XmWns00dlxql/N00000"]
@[expose] def ext_ar_mhas_from : List (SigEntry × Nat) := []

@[expose] def hint_ar_sigbit : armIsa.Hints := _decH #["41303030300000000060V00000"]
@[expose] def ext_ar_sigbit : List (SigEntry × Nat) := []

@[expose] def hint_ar_msig : armIsa.Hints := _decH #[
  "81G0B1314531M0L042001M0010125G4J2ML21222020D0620800kWG0mWW40eWa20cW00dd/tR0000498BD"]
@[expose] def ext_ar_msig : List (SigEntry × Nat) := [(("ar_sigbit", [i32], [i64]), 0)]

@[expose] def hint_ar_mvanish : armIsa.Hints := _decH #[
  "F262B471A01090809310B01080712043001300100350436612341114504366A204C003X183213303163040",
  "2030082122032612400kWYy60mWWWWWW00eWnWaaW80cWWi00dd+z/tt/F00040"]
@[expose] def ext_ar_mvanish : List (SigEntry × Nat) :=
  [(("ar_mhas_from", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_ar_munion : armIsa.Hints := _decH #[
  "Q4L0I440409043D0A070808333008050J0G0G030G330J330G6H1M4064E9I8L6F5K7T4769M6E470AB6C9DM4",
  "E9I8L6F5KA77T0AhJ002AB64E9I8L6F5KDMC9A77T0AiT00284E9I8L6F5K7TDMC93GJ38aE371080H40F30A1",
  "0C02X751051XuykWWzuWdWW00XWeY00YWYmmaX80uicXWiuWZWW00X////uZ/w+/tzF0000A98BDGEACFH"]
@[expose] def ext_ar_munion : List (SigEntry × Nat) := [(("ar_sigbit", [i32], [i64]), 0)]

@[expose] def hint_ar_compact : armIsa.Hints := _decH #[
  "X5303U003V203X0100B50210602020457074907490749000704045700040D060D0D0X100081000501431D1",
  "01004GVBUNX0432DX1402217GVBUNX043SX1RDX4607YG0009GVBUNX043SX1RDX46X62X31109YG1109GVBUN",
  "X043SX1RDX46X62X31109YG1101YM6XWWWWlWWlZu+dmXtWtjvR0mWeWYWWWWWWWWWWWWW00eWaWXeWWWWWXWW",
  "YWWW00uWXWaXmiZWmfpWZWuO0d/Z/p/yd/////z//x///V00000"]
@[expose] def ext_ar_compact : List (SigEntry × Nat) := []

@[expose] def hint_ar_sort_combine : armIsa.Hints := _decH #[
  "Z92F1J1K233M1G0B040B433333300304054005150F382B5K033H031I0L2563332300201A03073203172L05",
  "3B0B03134E1503150E050E0E01050T0T0L05056030233030201X2300I0H300I0L350535830I0L051580030",
  "H0503080L0T0E054I381L30302300201X330084E05L00130011068J6FARHMJG4X406200066F8JAR4X4HMJG",
  "106111066F8JAR4X4HMJG106111668J6FARHMJG4X41K621115HMJG6FXJF4X43JK05430156F4X4XKJHMJG2L",
  "E5123176F4X4XKJHMJGXSEY0K3HIL7Z13407XSE6F4X4XKJHMJGY0K3HIL7Y33436ZGL6F4X4XKJHMJG1E6311",
  "0AZGL6F4X4XKJHMJGXSEY0KZFIZEH0Ac3003BXLKXKJHMJG6FXJFZT0ZTX5XM3XMR4X41LBG101Ca416FXJFZT",
  "X5XMRXLKXKJ4X4a7Ta3EHMJG3LHICu2370CXLKXKJHMJGa3Ea7Ta4X66FXJFZTX5XMR4X43LHICbG372CXLKXK",
  "JHMJGa3Ea7Ta4X66FXJFZTX5XMR4X43LHICbG373CbOHa416FXJFZTX5XMRXLKXKJ4X4a7THMJG1ICm5110DbO",
  "Ha4X66FXJFZTX5XMRXLKXKJ4X4a7Ta3EHMJG2LIDXm5232Ca41a4X66FXJFZTX5XMRXLKXKJ4X4a7THMJG2H3C",
  "m42329XHK8JcNX66FARcOTHMJG4X41E9XD111BXHK8JcNX66FARcOTHMJG4X4cREcVI1HBXnD110BXHK8JcNX6",
  "6FARcOTcREcVIHMJG4X41HBdD119020I0F231AZC40E10G0S4320311I2303XH2303J2303M2309XF22901e45",
  "GyXucjxmkyWWW/mWZ+WWWyZmxtjxmWWWWXweWWayWvtkZayycWWXuWddddWWhsL0mYWWWWWWWWWWWaWWWoWWWW",
  "WWWWWeWYWWWWWaWWeWWWWWWWWemmWmWWWWWYWW00aWeXWWWWmWeWmWXYWWafWWWaWWWWXaWXWmWWbYWWaWWWaW",
  "WWeaeeWgWWWWXfWW00iWucivmciWeWjmWXsWWWiXmvpivmWWWWWuWWWWaWvpcXWWiWWWWuXZZZZWWXm00Zp/lz",
  "///+//ikl/zv//tj///t////ysWb+///rv//t///t///ltld/X////yb//V0003B98BDGEACFHI"]
@[expose] def ext_ar_sort_combine : List (SigEntry × Nat) :=
  [(("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_gallop : armIsa.Hints := _decH #[
  "U5E0K0M0C23231X70L0G0C63231X70106090C28032M0M0M23231X7030L0G0803400130011038I5H4J2EK30",
  "2004AK8I5H4J4LGEM4040538I5H4J2LG302010A0E20A40C30G10D01XN51ZiWWWZiWWx00mWWWWXWWWeW00eW",
  "WWnWmWaaW80XZbmWWZaWWv00le//+y+//pt/F0000898BDGEAC"]
@[expose] def ext_ar_gallop : List (SigEntry × Nat) := [(("ar_mcmp", [i64, i64], [i32]), 0)]

@[expose] def hint_ar_merge_products : armIsa.Hints := _decH #[
  "YB40014L2I2K2E3M1G1J1H20301X11X895023F02322045353205021589492929010605150209060D053A05",
  "31211A05310A2011023207172B0B0F0X0043232210X40X0043131212111111111010X004C000000003434R",
  "9X91134110JXAX1XAX65T434R9X9X8XAELXCX8XCN6V6PX1HNEVJKKTGHIRM41X4DX0Jv44F0NXI1XJX4XKDXA",
  "X1XAX65T434R9X9X8XAELXCX8XCN6V6PXLX0X1HNEVJKKTGHIRM3UF0NXcf7311N434R9X9ELX8XAXCX8XCN6V",
  "6PXLX0X1HY5UVJTGRMY6FHINEKKXAX1XAX65TY703X46DNYWYp4370NY6FXAX1XAX65T434R9X9Y70X8XAELXC",
  "X8XCN6V6PXLX0X1HNEVJKKTGHIRMY5U316DNaWpY8371QY91YA6Y6FXAX1XAX65T434R9X9Y70X8XAELXCX8XC",
  "N6V6PXLX0YBDX1HNEVJKKTGHIRMY5U12QXWcif3101PY6FXAX1XAX65T434R9X9Y70X8XAELXCX8XCN6V6PXLX",
  "0X1HNEVJKKTGHIRMY5UYBDYJ211PiWpY8110PY6FXAX1XAX65T434R9X9Y70X8XAELXCX8XCN6V6PXLX0YBDYJ",
  "2X1HNEVJKKTGHIRMY5U216PmXpY8234OZK6ZLDXAX1XAX65T434R9X9X8XAELXCX8XCN6V6PX1HNEVJKKTGHIR",
  "MXLX0ZJX4Y5U0OkWZaJ002KZLDELX8XAXCN4R6P9X9XLX5Y6FZJX4X1HVJTGHIRMXAX65TNEKKY5S0KoWs9002",
  "OZLDXAX1XAX65T434R9X9ELX8XAXCX8XCN6PX1HVJTGRMNEKKXLX5Y6FZJX4aL0aK1HI0OXeXo900U043100H1",
  "043500J002201X2230K1237L44381393F22280833134336732M0I0402132342762K02012L72J52M2Y22248",
  "0836634732M33N020301G2662742K02012L72J52M22N302274522K03C2662012L72J52M22N352201322N33",
  "234702030422M2022J512201082742K02012L7082742K02012L7082742K02012L7G22M2022J5X322192221",
  "92ZE51051XffskyWgkkWWYkhWyWjuWWWXpdp+WdWWxpmlrkwrxjtI0YWWWWWWmWWWYWWWWWXaWYXWYWWWWWWWe",
  "WWWWWWWWWWWW00XWWWWWWeWWWXYmWWYWoWXemXWWWWWaWaeWWXWWWWWWWW00aeWWWaWWWYWWiWimWWWWWWXaWZ",
  "WWvnmWWcWWeWX00X/y//////d///yw///x+x/zkWy/////s/tl//z////////V000AB98BDGEACFHI"]
@[expose] def ext_ar_merge_products : List (SigEntry × Nat) :=
  [(("ar_sort_combine", [i64], [i32]), 128),
   (("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_apply : armIsa.Hints := _decH #[
  "bF331112171I1M333T20302K1H0B601B0L05232F1L053X403030E0L052A0B523202000305130I021707050",
  "M0M021707050E000E1305100305030005000503055B532M031J1303001A0L05030B0L05521A07040L05020",
  "00807040L0500300B07040L05000B07040L050204022J07040L0513260333033L2E2T1K4363302F20130M0",
  "532220A0T050M0522172B0B0T050M05020H3E2L0512311L05050M05050M050L0L1222123K0222121J02020",
  "K0K050M05F001300100A4GHMFIDS7X55NX5HX5XBBX99XA2X4EAX6210EFIHMX5HX5XB5NX0X6PTIJX3K4GDS7",
  "X5BX99XA3X4ELEJ357CFI4GDS7X55NY4X4X5HX5XBBX99XAY5EHM10CYXH100E4GY5EHMFIY4X4D7DS717X55N",
  "X5HX5XBBX99XA203EmS225BFI4GYOIDS7X55NY4X4X5HX5XBBX99XA0BZ1004B4GY4X4X5HX5XBFIBX99XA5ND",
  "S7X5YOI16BaI100DFI4GYOIDKDS7E7X55NY4X4X5HX5XBBX99XA2LJDi1213HFI4GYOIDKDS7E7X5ZSLaG3515",
  "Na4MY4X4X5HX5XBBX99XA267Hby122H24GY4X42JK22210K4GY4X4cS2cSXCcLTcLXDcIEcIXEcA1cAQcFLcFX",
  "FX5HX5XBFIBX99XA5NDS7X53JKMKamW2350I4GY4X4cSXCcLXDcIXEcAQcFXFX5XBcVMFIdDPdFOBX99XAdAF5",
  "NDS7X53TJKIXWu2335NdJJdKK4GY4X4cSXCcLXDcIXEcAQcFXFX5XBcVMFIdDPdFOBX99XAe4Re3X6dAF5NDS7",
  "X5dIT0NamZW9004OeCH4GY4X4cSXCcLXDcIXEcAQcFXFX5XBcVMFIdDPdFOBX99XAdKKdJJe4Re3X6dAF5NDS7",
  "X5dIT0OfYXm5000PeCHdJJdKK4GY4X4cSXCcLXDcIXEcAQcFXFX5XBcVMFIdDPdFOBX99XAe4Re3X6dAF5NDS7",
  "X5dITeGE1LPvWcWJ11Q020B0BA332394383320371020D0I23AG02301J2210cJ2340423B9223CC223DH623E",
  "0M4360351D82HD2CC29B2GA3220812219C82HD2CC29B2GA1431130004311300U82HD2CC29B2GA982HD2CC2",
  "9B2GA222041221222233D220022211B82HD2CC29B2GA3aS6Z56aA6eWWapZnqWWWWWyXtWWWXiWWuWhjxpwxk",
  "kcWWcWWWWWdWWWWWtWWWaXcyduWWWemYWeWZtWWWkWcuXkXjxkvgL0eWWWWWWYXYXWWWWWaWWWeWWeWWWWWWWW",
  "WXWWWeWYWWXWWaWWYWeWWWWWWWWaWWWWWaWWWYWWeWXWWWWWWWW00amWWWWWXaXaeWaWWYfeWaoWaWWWWWWWWW",
  "WoWeaoXamWoeYfWXaamWWWeYXaYYWmYWYWWYnWWaWWoWaWWWWW00cWWXXnWWWWWiWZWWWWWWWWWWinmWfYcYWW",
  "YWWWWWZWWWWWZWWWWWcWWWWmXWWevWWfpWWacWceWaWauYWW00d//o//////ytytd/t//vbl/oh/p/////////",
  "+f/lohyo/+flvb/yto////lxytvu+Zx/v//wy//p/+h/t/////V000FB98BDGEACFHI"]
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
  "Z8530A1J0J230B133G010K3B5M03081K0B3A0E1003080G050M05031H0H013I0I210A0A010B2801020A071G",
  "050M054801020A001G050M050310051G0G3B53320A0313080300330A010E1B33130A1903320A0313080300",
  "330A010E1B1M052M0503130A0M051M05031005I00130010124LDJ02200024LDJ1M2211134LDJIM03600514",
  "L0100003X7K4LDJ1M351115XDEX7K4LDJX9M1G5R113AY03Y10XDEX7K4LDJX9MXEGXPHXVI0A/C000AXDEX7K",
  "4LDJX9MXEGXPHXVIY03Y100AdR0028XDEX7K4LDJX9MXEGXPHXVI2308dR2038XDEX7K4LDJX9MXEGXPHXVI27",
  "68dR20414L01000024LZ7G1M2211174LZ7GZCMZFIZGKZDJZEH07600074LZ7GZCMZFIZGKZDJZEH07600184L",
  "Z7GZCMZFIZGKZDJZEHZL208a600864LZ7GZCMZFIZGKaE906X600184LZ7GZCMZDJZEHZFIZGKaJ208a600502",
  "090R40E10G0YK4061020X440G10D0040A10E00mWWYWWWWaWyXXuWaWWYWkWmyWymaWWWWWWWWWXumWWZWmWWW",
  "ekWvYL0XYaWYanYWWWeWWeWanWWWaaWWWWWaXWWeYWWYWWWmWWWYXYaWWWWW00YWmYeXWWmeYWaaWWmWWaXWYY",
  "WXWWmYeWWamWXXWWWfaWYXWWWmWYWe00XWkWWeWWWWWmdWWaWWWWWWWWWWWWWWyWWWXWWWWWXcWWW00Zx+lvly",
  "/+llx/tt/+///tz/xx/z/+/udm/mlXzj///Wntxyl/+//x/lV0000898BDGEAC"]
@[expose] def ext_ar_build_sp0 : List (SigEntry × Nat) :=
  [(("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_add_q", [i64, i32, i32, i32, i64, i64], [.bool]), 112),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_merge_products", [i64, i32], []), 304)]

@[expose] def hint_ar_load_rule : armIsa.Hints := _decH #[
  "Y3333K131I4305233M233E2F2T2X45B13000J3023020001050H07010504110701470107010741010701074",
  "10107010741000104041107014700044043231313030H0H0G05500130010184LBKFIXCX4X9TX6FX3ESM1G8",
  "6113C4LBKFIXCX4X9TX6FX3ESMXJGY2HXMJXT30CXe6000D4LBKFIXJGY2HXCX4XMJX9TX6FXT3X3EXU2SM10D",
  "YYE110D4LBKFIXJGY2HXCX4XMJX9TX6FXT3X3EXU2SM10DYYE111020900bcpdmZuWWlWlWlWlWWWZkWdxjtjx",
  "YrgT0YWWWWWYWWYWWWWWWWWWWWWWWWWWWWWWWW00XWWWWWXWWXeWWWWWWWWgYWWWeWWWWWeWW00YWWWXWXiWab",
  "mbmbmbmXWZaWWXanWuWWW40ly/////y//yd////////ex///l/////l//V0000B98BDGEACFHI"]
@[expose] def ext_ar_load_rule : List (SigEntry × Nat) := [(("ar_msig", [i64], [i64]), 48)]

@[expose] def hint_ar_store_rule : armIsa.Hints := _decH #[
  "YC3XG213X0213U2V2X8810B412206070104010905060D090509310107590107490417090D094D07090D070",
  "D4707090D070D4707090D070D470107040417090D094D010401060601010X1010811411360013001003504",
  "37XG0350007RX843OVEX0LU507XG1X17Z01149RX843OVEX0LU507XGX6X1XL609d0000BRX843OVEX0LU507X",
  "GX6X1XL6XE6XD211Bt0110BRX843OVEX0LU507XGX6X1XL6XE6XD211Bt01101XS6rwWWWWdmWWlWdmZuXyWZu",
  "lmyWWXtW/zsztD0XWWaWWYWWWWWWWWWWWWWWWWWWWWWWWWW00mWYWWXeWWWWWWWWWmWWWWmnWWYWWWWW00eWWY",
  "WYuWabmYuXiWsWWuXmieWXoWWWoaZ00l//+d/v//yd////////+////+cz//x/////V00000"]
@[expose] def ext_ar_store_rule : List (SigEntry × Nat) := []

@[expose] def hint_ar_build_R : armIsa.Hints := _decH #[
  "d1333XG131V16130U0X12B4703003327020B501A030400200B00010304140B0D01030X10202030X0090533",
  "23231323031333030513030513051313131000135X83B3G0003302G0L002X4001T0B521A03040002200B00",
  "070304170F0U0B0E053D020D731A0X10X02X10B0X10X10X10X1060A03090704440X13X10A0704320704220",
  "90B423K02221I0H0K0J0503052L1I0B044030303300040543050X4383B5I033J031H0G1530023333231120",
  "1A03073203172G053B0B0503301003231K051313131320150K050K0K0F050E0E0G05053001333323323120",
  "1X2330H0J330H0G35053580030G051580030J05X10013001006FVFR4MBXGBSKU3DX1X06R3007BXGBS4MFVF",
  "RKUH64DX1X097R481CBXGBS4MFVFRKUH6S9RX0X72QX1PD11CqR110DBXGBS4MFVFRKUS9RX0X72QX1PDH6X67",
  "213DgR23684MBXGBSFVFRKUYBX0YAX108U00564MBXGBSFVFRKU2KI6U22114M1T1011074MBXGBSFVFRZOX8Z",
  "OX53EKI7ZU351EZUKZVI4MaEX4aHTZOX8ZOX5aALa9GBXGBSFVFRZTE17Elt2110EZUKZVI4MBXGBSFVFRZTEa",
  "ALa9GaEX4aHTZOX8ZOX5273EilQ234E4MaEX4aHTZOX8ZOX5aALa9GbAUBXGBSFVFRZTEb9F3KIJEdvO322I4M",
  "aEX4aHTZOX8ZOX5aALa9GbAUBXGBSFVFRZTEb9FbGJbEKbFIbJD2H9IYdvO230I4MaEX4aHTZOX8ZOX5bJDaAL",
  "bGJa9GbAUBXGBSFVFRZTEb9FbEKbFI47269Ia/YO4F1JbL24MaEX4aHTZOX8ZOX5bJDaALbGJa9GbAUBXGBSFV",
  "FRZTEb9FbEKbFI47693Jf+bH4F4NcF6cG94MaEX4aHTZOX8ZOX5bJDaALbGJa9GbAUBXGBSFVFRZTEb9FbEKbF",
  "IcE7bL2cH30Ndpyh3004I4MaEX4aHTZOX8ZOX5aALa9GbAUBXGBSFVFRZTEb9FbGJbEKd1HbFI201IcdvO2034",
  "dTLdVIdRT4M0440004dTLdVIdRT4M13441104dTLdVIdRT4M13441153dRTeSX44M3LI33130114M1K101103d",
  "RT4MeTL2GK312315dRT4MeTLf6KfAI3JHG5P3405f6KdRT4MeTLfAI3JHG5J3438gSGdRT4MeTLf6KgRHgQJfA",
  "I08aJ0047eUIeTL4MdRTeSX4hOReVX61G78101AhVFdRTeSX4hOReVX6eUIeTLi2EhUK4M3GJHAi2370AeUIeT",
  "L4MhUKi2EhVFdRTeSX4hOReVX63GJHAYO372AeUIeTL4MhUKi2EhVFdRTeSX4hOReVX63GJHAYO373AjLJhVFd",
  "RTeSX4hOReVX6eUIeTLi2E4M13Ae5110BjLJhVFdRTeSX4hOReVX6eUIeTLi2EhUK4M2G3Bu52329hVFdRTeSX",
  "4hOReVX6eUIeTLi2E4M2J39a223A020805233O3231Ja2232La5230N0C0310102L22N02O32J1a640G10D0XI",
  "431130032200322113XM51a551YS6/mWZ+WWWyZmxtjxmWWWWgfaWpYyWWWfuXrtkWokkZmWkWXvvvuWqWWfnu",
  "WWZmWyWWWWiYyWWWWXmWtWpZkWkyeqoXXXXfbgsWWWWWZWYyXtWcbgT0aWWWoWWWWWWWWWYWWmWWWeWWWYWeWW",
  "mWWWWWWWWeaWaWWWWWaWeWWWWWYWYaWnWmYWeWWaWaWWmWWWWWWWWWWWmWWWWWWWWmWWeWYWWWWWWWW00mWXYW",
  "WafWWWaWWWWWfWWeWWWaWWWXgaWWeWWWXWWWaaYWYmWWWWoWamWWWaXWXYWemeXWaWWYeYWWfWYWWWWmWWWWae",
  "eWWWWWWeWYaWXaWeWWeWW00jmWXsWWWiXmvpivmWWWWWWWWWWeWWWWeXnpcWWWcWWWcWeuuuuWWWYWWmWWXmWk",
  "WWWucWiaWXWeuWZWWZbWWWWWWWaaWWWWaWWvWWnmWiXpmWWW00Z+l/zv//tj///t/////bmXl///t///zhp//l",
  "///z///ttv/ul///+h/ol///py/yx/kllz/t//vlvd/b/x///+/////tXl//////d/Zolyt/l//l//V0004B98",
  "BDGEACFHI"]
@[expose] def ext_ar_build_R : List (SigEntry × Nat) :=
  [(("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_ttsim : armIsa.Hints := _decH #[
  "ZV5G121X01XH0V5J3B47055D0A2627052A0102030101020B610A030522030503053B030K000X8365D0A090",
  "7051A070D07090B070D04590A0D0705070C070507370L0L0M0M170A0XG0XI8D0A295U0A070520070507054",
  "A0I070I09070D0A07090007090U0B8D0A295U0A070520070507055B0707071B0D0D0D04570X1070406043L",
  "1U3MJ0023000200AMJ9GDX06143GVB27K5X6FXH3UX1HAf837167K5X6OX1FXHGVDX02966M2008OX1GV61437",
  "K5X6FXHDX02678X72208OX1GV61437K5X6FXHDX02678X72219OX1GV61437K5X6FXHDX0S72969f72029OX1G",
  "V61437K5X6FXHDX0X272969f720327K5X62122220067K5X6OX1FXHGVDX031236M347FYHX8OX1PHMJ9GDX06",
  "143GVB27K5X6FXHNUYL619Fwg7100FYHX8OX1PHMJ9GYL6DX06143GVB2NU7K5X6FXH297Fgr7222FOX1MJ9GD",
  "X06143GVB27K5X6FXHNUPHYHX8YL60F+oH001FYHX8OX1PHMJ9GB2NUYL643DX061GV7K5X6FXH2D7Fhc7228I",
  "FXHa4XGDX0YHX8PHMJ9GOX1YL67Ka0MZULa5XI6143GVB25X6490DUIbliQ400I43a4XGOX1a5XI61FXHDX0YH",
  "X8PHMJ9GYL67Ka0MZULGVB25X65790DUIbwiU511La8043a4XGOX1a5XI61FXHDX0YHX8PHMJ9GYL67Ka0MZUL",
  "GVB25X6a67aAU29DLxqvS207GYHX8PHMJ9GDX06143GVB27K5X6FXHOX1YL6a0MZUL490DUGXzb3400IFXHa4X",
  "GDX0YHX8PHMJ9GOX1YL67Ka0MZULa5XI6143GVB25X65790DUIbliQ511LbO0FXHa4XGDX0YHX8PHMJ9GOX1YL",
  "67Ka0MZULa5XI6143GVB25X6bM7bQU29DLw+vK203020A4G2301Y622103YQ6bH646fvdWWcyXXWWWuWycZmWW",
  "WWWiWkZXuWedWWWZmWWWWkZmaWWiWkWWWWukWWX+YL0geeXWWWmWWWWaaWmWWeWWWWWWeWXWmWmWWWWaaWmWWW",
  "WmYWYWmWW00fWWXWWWaaWoWWeWmWWYYWfWWaWXWWamYWWeeWeWWWWYYWfWYWWeXWXWeWW00iXWWYeWWWWWeWeY",
  "XWWWWWWaWaXWmWYZWWWXmWWWWcWmWWWaWaWWWWeaWWWWW00X////a//zZZ/pp+h//l+/dvvv/b//t/z//m/vl/",
  "lltb//ylvv/b/xy/dz/y/l//V0001798BDGEA"]
@[expose] def ext_ar_ttsim : List (SigEntry × Nat) := []

@[expose] def hint_ar_dzero : armIsa.Hints := _decH #[
  "7407100041841084000000001431110110143111011014311101100dWWgrgC0YWaeWWW00XWYaWWW00ZWYWW",
  "WC0y/xp///V00000"]
@[expose] def ext_ar_dzero : List (SigEntry × Nat) := []

@[expose] def hint_ar_dlit : armIsa.Hints := _decH #[
  "33B00301000000060632331130002232122113220012200022110kZG00020dXO0Z//R00030"]
@[expose] def ext_ar_dlit : List (SigEntry × Nat) := [(("ar_dzero", [i64], []), 0)]

@[expose] def hint_ar_dmul : armIsa.Hints := _decH #[
  "XB770B16390D3X10D0906093D0X1360X10D06093D0X1360X10D06093D0X1360X10D0706040816390D3X10D",
  "09070802084034361501230110443615072048001443726150174211044372615017421120631030332106",
  "2012302120ddWWXvuZpmddWkkWS0mmWWXWWWWWWWWWWWWa00eeWWWqWWWWWWWWWWWY00ZZWYWuuXnmZZWccWC0",
  "Zdd//+Z///////////xV00030"]
@[expose] def ext_ar_dmul : List (SigEntry × Nat) := [(("ar_dzero", [i64], []), 0)]

@[expose] def hint_ar_daxpy : armIsa.Hints := _decH #[
  "X1320707024716060707361909060736190906073619090602070418471606070208400000000343506112",
  "3011034350611230110343506112301100tWWXkXkXkXk00YWWaeWWWWWWWW00XWWYaWWWWWWWW00XWYWZWZWZ",
  "WY00y//xp////////V00000"]
@[expose] def ext_ar_daxpy : List (SigEntry × Nat) := []

@[expose] def hint_ar_dcanon : armIsa.Hints := _decH #[
  "bG3L800B0M082B0B0M080127211B0X1083D0B3108120B36081B310A0X1080816690108023X00X10811331K",
  "0M081I04133F031T02473707363607363607363601070408433301080B1J0M231X30217363607063737070",
  "6373707063737010704081736360108036103210B121766070667070667070667010704081367010803331",
  "E050B233H031I0J0M2E0533231A033203172J053B0B0716393906093636060936360609363602060408113",
  "636020803331F15X0001F0011024G7L1K2011037L4G5J2KM3023274G7L5JCMBKL0K307O00387L4G5JCMBKL",
  "0K3T71X08O1108T74G7L5JCMBKL0K32X0X18XG232BUX0T74G7L5JCMBKL0K3VX1X8D12BXp1110BUX0T74G7L",
  "5JCMBKL0K3VX1X8D12BXp1114CUX0T74G7L5JCMBKL0K3VX1X8DXN20CZp1003CT74G7L5JCMBKL0K3VX1UX0X",
  "8DXN20CZvG000CT74G7L5JCMBKL0K3VX1UX0X8DXN211CZvG1143YTK7L4G03100047LYUI4GYTK1E481117Z0",
  "EYUI7L4GYTKZ8TZ5F07H0008Z0E7LZ92YUI4GYTKZ8TZ5F118X51108Z0E7LZ92YUI4GYTKZ8TZ5F118X51137",
  "4GYTKZ0EZ8TZ5F7LYUI1H761107YUI7L4GYTKZ0EZ8TZ5F1H7O1129aVJYUI7L4GYTKZ0EZ8TZ5FaUH09fH000",
  "BaVJYUI7LaUH4Gb0Mb62YTKZ0EZ8TZ5F11Bl9110BaVJYUI7LaUH4Gb0Mb62YTKZ0EZ8TZ5F11Bl911487LYUI",
  "4GYTKZ0EZ8TdCHZ5F08YO00094GYTKZ0EZ8TdCHZ5F7LdD2YUI119aM11094GYTKZ0EZ8TdCHZ5F7LdD2YUI11",
  "9aM1143YTK7L4G2MF312315YTK7L4GfBFfLM3HIJ5P3406fBFYTK4GfOE7LfLM3HIJ6X33434gHJYTK7L4G1F4",
  "31108gHJYTK7L4GfBFgGIgFHfLM08aJ0027gHJYTK7L4GfBFgGIgFH07J0009gHJYTK7L4GfBFgGIgFHfLMgK7",
  "129iJ1109gHJYTK7L4GfBFgGIgFHfLMgK7129iJ112040D10B0j440E10G00fuWzuWXxmzukydkWWWfuZWifuW",
  "YkWdyWW/m/m/m/mWu/mXxmWZtXxmzukyWiWWkyWXxnxnxnxndWWYkWZmX/WWXuWyWdXuXZWWWWkT0eWWmWWeWW",
  "WWWWWWWWWeWXWWWWWXWWaWWaWWWWWWWWWeWWXWWWmWWWWWWWWWaWWeWWeWWWWWWWWWWWYWWYWXWWWaeYaXWWeX",
  "WWWmWmW00aWWeWWbWWWWWWWWWWgaWWmXWWWemWYWWYmWWWWWWWWaWWWmWWgWWWWWWWWWYWYaWWbWWWWWWWWWWX",
  "XWWXWWmWXYaXYWmmaWoWWfefW00eWkyWmzukydkZtWWWWeZWiWeWWYWZkWejujujujuWWamWzuXXxmzukydkWi",
  "WWdiWmzmzmzmzmXWWWYWXuWxmWWuWiWZWuWpWWWWc00Zt//d//m//////////hp/+/z///kl/v//ul////////",
  "t//+l//X/////////x/xp//m//////////zy//y/+l/zvtzx+k/t+h//blb/V0000A98BDGEACFH"]
@[expose] def ext_ar_dcanon : List (SigEntry × Nat) :=
  [(("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0)]

@[expose] def hint_ar_install_rule : armIsa.Hints := _decH #[
  "Y943AB2M032M17020304030605070106050133030132320301321204120609064902060902094202060902",
  "0942020609020942030204041206090649030403070703030J0G050G05234360013001003504L831J35110",
  "45X64L8R6H2JG4D23575X64L8R6HLGKJX3707XT00095X64L8R6HLGKJX37S7QM139bT11095X64L8R6HLGKJX",
  "37S7QM139bT114040G3090C4310301aE2310322311X96gzWWWWWZuWWdmZuXyW+WXkZtXuWWWuZ/T0aWmWYWW",
  "XWWWWWWWWWWWWWWWWWWWWWW00YWeWXWWWqWWWWWWWWWeWWWWXXYWWaW00aWWWXWXiWYYuXiWsWhWWcWpWumWWu",
  "WW00Z//v/d/y//+Z/////////l////yjx//t/V0002598BDG"]
@[expose] def ext_ar_install_rule : List (SigEntry × Nat) :=
  [(("ar_mvanish", [i64, i64], [.bool]), 48)]

@[expose] def hint_ar_mask6 : armIsa.Hints := _decH #[
  "81A0A0A000A000A031001300100000005000lW100000"]
@[expose] def ext_ar_mask6 : List (SigEntry × Nat) := []

@[expose] def hint_ar_do_gate : armIsa.Hints := _decH #[
  "cN3T0H0H1B0A04040E0A0A030A030A0G6B630403330A01100B030B0M05000C0M051A00110A3B3340000400",
  "300A130M051B2A042A03000J0J0J2F1B23303H23030305233B331B00030M05000A04460A0705331B00030M",
  "052B630M050330304M0513030A2B1330304M052X40I0K0J0F1H0301110A110A0A0A0A0A0A10000A0A10005",
  "2024702470247000204085200080A003I0K000B2A004X42H4X0072X00X10B46420559090A29090D0D22052",
  "607040M050M0519090A060606060607040M050M05123207172M053B0707070B0F05301T050A03101B13004",
  "1030031X600130010454LFEFR9H7T1G5U11164LNG9HFEFR7T136XU10064LFEFRNG9H7T1M6XU11974LNG9HF",
  "EFR7TXO307XU00264LNGFEFR7T9H136XU10064LNG9HFEFR7T1M6XU11564LNGFEFR7T9H2KI6XU20494LNGYU",
  "IZ4JZ7FFEFR7TZ0X61K9l210094LZ7FNGYUIZ4JFEFR7TZ0X62KM9l4221A4LZ7FNGYUIZBMZ4JFEFR7TZ0X62",
  "KHA+K203CZRK4LZ7FNGYUIZ4JFEFR7TZ0X6ZBMZSH0CX+8000DZRK4LZ7FNGYUIZBMZ4JZSHZT3FEFR7TZ0X61",
  "7Ddv811784LNGFEFRYUIZ4J7TZ0X608cE00094LNGYUIZ4JZ7FFEFR7TZ0X62KM9l222584LNGFEFRYUIZ4J7T",
  "Z0X608cE0016FEFRZ0X6NG7T4L1M6V11084LNGFEFRYUIZ4J7TZ0X61M8cE113FcJM4LcRHcRX5cSS7TFEFRZ0",
  "X6NGcLX4cMIcOJcNKcPF0F/1001AcJM4LcRHcRX5cSS7TFEFRZ0X6NG0A/1001DcJM4LcRHcRX5cSS7TFEFRZ0",
  "X6NGcOJcMIcLX40D/1002FcJMFEFRZ0X6NGcLX4cOJcRHcRX5cNKcMI4LcSS7TcPF0FeWV005BcJMFEFRZ0X6N",
  "GcLX44LcRHcRX5cSS7T10BXWV110BcJMFEFRZ0X6NGcLX44LcRHcRX5cSS7T10BXWV11324L7T022000C4LeRK",
  "eSQcRHcRX5cSS7PFEFRZ0X6eQING2MTCY+0231E4LeRKeSQcRHcRX5cSS7PFEFRZ0X6eQINGeVTf2J1MEc+011",
  "0D4LeRKf6X4eSQcRX5cSS7PFReVTf2JZ0X6eQING22FDbk0231F4LeRKf6X4eSQcRX5cSS7PFReVTf2JZ0X6eQ",
  "INGf8Ff9H3201Fjk0310Ff9H4LeRKf6X4eSQcRX5cSS7PFReVTf2JZ0X6f8FeQING4201MFsy0491If9H4LeRK",
  "f6X4eSQcRX5cSS7PFReVTf2JZ0X6f8FeQINGfDMfB0fC11EIXsy0110Kf9H4LeRKfIX0fB0fC1f6X4eSQcRX5c",
  "SS7PFReVTf2JZ0X6f8FfDMfJX1eQING17KttW0111Lf9H4LeRKfIX0fB0fC1f6X4eSQcRX5cSS7PFReVTf2JZ0",
  "X6f8FfDMfJX1eQINGfL722DLXttW0230Mf9H4LeRKfIX0fB0fC1f6X4eSQcRX5cSS7PFReVTf2JZ0X6f8FfDMf",
  "JX1eQINGfL7fP612MZttW0110MeRKfIX0fB0fC14Lf6X4eSQcRX5cSS7PFReVTf2JZ0X6f8Ff9HfDMfJX1fL7f",
  "P6eQING22DMY+xm0230Mf9H4LfP6eRKfIX0fB0fC1f6X4eSQcRX5cSS7PFReVTf2JZ0X6f8FfDMfJX1fL7eQIN",
  "G22DMY/kW4231NeRKfIX0fB0fC14Lf6X4eSQcRX5cSS7PFReVTf2JZ0X6f8Ff9HfDMfJX1fL7fP6eQINGfQ229",
  "DNc+xm0223Nf9H4LfP6eRKfIX0fB0fC1f6X4eSQcRX5cSS7PFReVTf2JZ0X6f8FfDMfJX1fL7eQINGg0229DNc",
  "/kW422G02090E231CZG20E1J2300E20G1aF232G12330a022003434135H12203120D032204ZH4031010C220",
  "0142G22C1C22H51aD5l///////////VZm+feWWuWWWYkWWWWWWWWWWWWiZmWWyXmWkWXuWWWlWWlZu+dmWaWWW",
  "WaWWWaXXWmcZtWoWmcZtWXuaWauWkWWWfnuWWzuYuWWWWWnuYyWkXWWWWWadWyW/WWWY00XYaWeWYWWYWmWYYa",
  "XWWYWXWWaWWWWWWWWWWWeWYWWWWWWWWWWmWWWWWWWWWWYWmWWWmYWmWYWWWmWWmWWXWWWWWeWWWWWWfWmWWWWm",
  "WWaWmYWWWWXWWWWWW20YWnWWamnWWXWemXWYWnWXWWmWYWWeWWWWmWWWaWXeWWWWWWWWYeWWWbgqWeWWXWWWXW",
  "eXWWWXWWeeWWfWYmmWaWeWWWaWWbWmeaXWWWmaYWfXammaWXWWXYq00XmcWWWWeWaWWYWWWWmmWWWWWXafWWWi",
  "XmWaWWWWWWXWaXmiZWmWWWWWWWWWWWWWWWYXoWWWWYXoWWuWWWeWcWWWWmmcWiuWZmWWWWWuWaWWWWWWWWWXWi",
  "WWWWWWG0////x+y//oky//y/clz/v+i/y/+//v//l///k//t/p/yd////////xl///met/l//y///z/ly///y/",
  "/ldl/b/w+k/t/d///tudn+/dtz//+/tx/ais+/t/z/uXWtV0006B98BDGEACFHI"]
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
  "V630413330A0J131003050ABB430401320A0A03130222021202020313001305200130010734L6G8J1M3011",
  "302090020B1220D10eXZaXuWX/+WYmzY00aeWWWWWWaWWWmWWWWI0YWWWWWqXWYWWYmYWe00YWWeWWWWWeWiW0",
  "0l/v////+tz/x//ulx/lV0000498BD"]
@[expose] def ext_ar_do_cone : List (SigEntry × Nat) :=
  [(("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_load_rule", [i64, i32], [.bool]), 144),
   (("ar_store_rule", [i64, i32], [.bool]), 0),
   (("ar_apply", [i64, i32], [.bool]), 528)]

@[expose] def hint_ar_setup_dynamic : armIsa.Hints := _decH #[
  "YI23100500080001030000030J040J080I0J2G2M4HX70M00A000A000A000A000A000A000A000A000A000A0",
  "00A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A000A0A10013",
  "00101020901K6XaofaranaofaogfaofbeoagWWW5000baofaofaofaofaofaoeWWWWWWWWWWWWWWWWWWWWWWaW",
  "aG0kW00///////rsxjsxjsxjsxjsxjsxl//////////////////////r/oV0XW000698BDGE"]
@[expose] def ext_ar_setup_dynamic : List (SigEntry × Nat) :=
  [(("ar_aalloc", [i64, i64], [i64]), 0)]

@[expose] def hint_arisca_check_aig : armIsa.Hints := _decH #[
  "YN470419091D0D03070B0707260B1232080308190B13023206060202060C020C0708330B230008130B2300",
  "08F30B3M03041A03230B0303131J000303000003033113130303031313330A13130B0M000013000813100B",
  "130BC00130010254L5061EDB905O0007EDB9N6K74L5061137F11334L506103000054L5061EDX39175O1161",
  "4L01000014L1M1011314L01000014L1M1011414L01000014L1G1011324LYPG022001020901c751neWWXWdX",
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
