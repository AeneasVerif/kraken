module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X3))),
  ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X8))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X11))),
  ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X28)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ne)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.gpr ((XRegOrSp.reg (XReg.X23)))), (.slot 0 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.gpr ((XRegOrSp.reg (XReg.X4)))),
  (.gpr ((XRegOrSp.reg (XReg.X6)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X27)))), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.slot 2 .w64), (.slot 3 .w64), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 1 .w64), (.slot 6 .w64), (.slot 7 .w64)]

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

@[expose] def hint_bv_read_u32 : armIsa.Hints := _decH #[
  "G2000010112021303100002010301000001040010120XaG00000beW10///V00000"]
@[expose] def ext_bv_read_u32 : List (SigEntry × Nat) := []

@[expose] def hint_bv_count_atoms : armIsa.Hints := _decH #[
  "H2410050106070521010110050208070908200170010325A4B2792120104032041000eWWWW20afWYf10aZW",
  "a00X/pb/xbT000045643"]
@[expose] def ext_bv_count_atoms : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate_node : armIsa.Hints := _decH #[
  "aV57070711111117150606060C0C06060C040C0606060C0D0D0D0A0A0A11010117070710020502000D0D0A",
  "0A0A1101011005000D0A0A0A150C0D0A0A0A1C0D0D0A0A070B0B0B172B10020602000D0D0A0A0701010B17",
  "20020602000D0A0A07171C00010001061D0D0A0A070B0B0B172B1C0C07000700061D0A0A07171006000D0D",
  "0A0A070B0B0B172B1C0C06061D0101011C000000040A010C01080D0A0A0A16400100010R01000104010001",
  "060100010YA02051283273483503120204122301020312233102061H2210B2272122135222114041213122",
  "11120311222112021822721221332221140612131221112021522723222162272322214227212213322214",
  "20311206112301020210220072272122133222122211120311206102021122205227232221120415222312",
  "22062272122133222142031120611231132221522107227232221120411202102200322721221332221420",
  "3112061123113222122220942722133221142210622848220552220000YWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWaWW00efXWWeYfaWWgWWeYWoWWbWmaWmWWWqWWWWqWeWaWWYmWWWYrgrgrgqW00ZW",
  "aWiXWWWWWfWWXWXeWWamWgWYWWWoWWWWoWXWWmWaeWWYaeWWWWWWWW10k/lbz+/lvjt//Zt/lu+x//n+/t+/l/",
  "+dz//+c/hltt/u/t//uaWbWWWd/V000645643"]
@[expose] def ext_bv_validate_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate : armIsa.Hints := _decH #[
  "R260C1400082404460D0B0A0A0E0A0F010101041615290801010115300150010A347QAJG030000647QAJGH",
  "FGBIE196010J04052061A20415204102091020A1F2301416152210510101010101010101010G0XYWmWWWWW",
  "W00mYYeWbWqf50eWWWcrmWWa00l/t+lxxl/n+tbL0001656439A"]
@[expose] def ext_bv_validate : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_bv_hash_pair : armIsa.Hints := _decH #[
  "B2000010100010000010000000000000f50Z/V00000"]
@[expose] def ext_bv_hash_pair : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_init : armIsa.Hints := _decH #[
  "FBH2I0I0405000510007100051831084000000012JI7311201002JI7311201002JI7311201000cWWrgqWWW",
  "ggL0YWemWWWWaeWW00XWaeWWWXYaWW00YWaWWWmmXWW00y/td///yxp//V00000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : armIsa.Hints := _decH #[
  "XE4004060606060600060800011J1I05020D020D00010K0K1H1L1M1N50060C083306000102020C1J011005",
  "15052030400100010A64ONIX2HX0KX4LLJ126X211084ONIX2HX0KX4LLJX8NX6M2218d2211A4ONIX2HX0KX4",
  "LLJX8NX6MX92XA10Al2004020B1X9E36B30731C34D35E32F33G040H12G30C2B62702C12D42E52F20dZXYWW",
  "WyWdXgWWbWWW10XWWXaWWWWWWWWW00geWmYWomWWXamXbgK0ZXWWmaWiWZWWuoWWWW00X//////fl+px+g///z",
  "s/WXgN00070"]
@[expose] def ext_bv_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_bv_aig_not : armIsa.Hints := _decH #["11000000000000300000"]
@[expose] def ext_bv_aig_not : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_or : armIsa.Hints := _decH #["331021000000000000V00000"]
@[expose] def ext_bv_aig_or : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_aig_xor : armIsa.Hints := _decH #[
  "4400102100406051310302122200220102321000000000dV000315"]
@[expose] def ext_bv_aig_xor : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_aig_beq : armIsa.Hints := _decH #["14000000000000700000"]
@[expose] def ext_bv_aig_beq : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 112)]

@[expose] def hint_bv_aig_ite : armIsa.Hints := _decH #[
  "746060612011210100100011602311543283020200102220023300200100000L000d/+H00040"]
@[expose] def ext_bv_aig_ite : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_lits_mark : armIsa.Hints := _decH #["12000010000000700000"]
@[expose] def ext_bv_lits_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_release : armIsa.Hints := _decH #["2320D100000000010804000dN00000"]
@[expose] def ext_bv_lits_release : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_alloc : armIsa.Hints := _decH #[
  "C32041202130308010308010110010001000aH000nW40YeW00X/+j/N00000"]
@[expose] def ext_bv_lits_alloc : List (SigEntry × Nat) := []

@[expose] def hint_bv_coi_mark : armIsa.Hints := _decH #[
  "Y73I061H060504120272030508320801083L130N0810210422010102020J140J0M0C0C3O3M0J0J0O0O0K0K",
  "0M0M0K060M0606060J0M0O0J0K0J0O0O0K44010208282J0O0K08282828B0000000247I40AH510490004AH7",
  "I514012461004AH7I5140134610537IAH400310015AH7IX83X6LX9N105Q1116XC0AH7IX83X6LX9N06XL001",
  "8AH7IXC0X83X6LX9NXN2XL14MJOK8dM4077XC0X83X6LAHX9NZ427I07ZL0028XC0X83X6LAHX9NZDK7IZCO08",
  "dL0017XC0X83X6LAHX9NZDK7I07ZL0000XmiZWZWuWWWWWWWzuWYWuiWquWcWXgreWWH0maXWeWeYWWWWWWWWY",
  "eeWYWWWYYWaWWWWWW00eYWmaWaXYWWXfWWWXaaWXWaWXXWYmWWWXg40maXWXWeWWWWWaeiuWWeeWWWeWYWeWWX",
  "WW00/lx+/t/tzx/uXW///ytt/z/t/zy/ul///yhN00000"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : armIsa.Hints := _decH #[
  "A1C0001010420020101042001000101021000210000aW00YWH000Zx+T0m4000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : armIsa.Hints := _decH #[
  "61101000010000242302022200000000X40dV00010"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : armIsa.Hints := _decH #[
  "K3006030I02020I01010104230I01010I02020204200100010117022310213060013103020220102220000",
  "XWWWW00mWaW40ZWWu00X+//t/N0aWX0020"]
@[expose] def ext_bv_write_dec : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_lit : armIsa.Hints := _decH #[
  "534001101101015110111000104020a00d/R00000"]
@[expose] def ext_bv_write_lit : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_dimacs_hdr : armIsa.Hints := _decH #[
  "380101001C23000rA0000000l//V00010"]
@[expose] def ext_bv_write_dimacs_hdr : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_clause_end : armIsa.Hints := _decH #["12000020000000V00000"]
@[expose] def ext_bv_write_clause_end : List (SigEntry × Nat) := []

@[expose] def hint_bv_dimacs_write : armIsa.Hints := _decH #[
  "bK26171P0D1B061A0Q0Q051R0008630400082S0E0E0S0S0314030I0C0C3J3I03030J0J0H0H0I0I0H060I06",
  "0606030I0J030H030J0J0H490C01040Q0Q03030C0Q080Q05050230000R10000R0T0E1T0S1T0T0R08330E0J",
  "0S0H0Q0C01080T080T050502100R100R100R100R0R0879190902070205100802080018420409082S0E0E0S",
  "0S021402030C0C323H0T0T02020I0I0H0H03060H0606060T0I020T030T02020H4R0Q047E1S29080E0S01G9",
  "0849A1011008010C09C00100010114F01000374FMUGAAP5V87DB3QER7XQ3107GAAPMU874FDB5V412R07YE4",
  "93D4FGAAPMU87DB5VQRP2X8SX6EO1R04I3JHDdoS40714F01000314F01000314F01000344Fb09bAX05V1048",
  "1008GAAP4Fb0X1bAX05V87DB2908Z2213CGAAP4Fb0X1bAX05V87DBbD9bE0bRSbPE4IT2HCZh240914F01000",
  "E02091H233232321YO2310020I1XF2300XB2351022222234582254YE22544632231C300I2254422150rXeW",
  "egmrbeamWWWWWWWWWWWWWWXxmWaXmXmWYWWgmWWWWWWXgWWWWaWWWWWWWWWZtWWeZWZWWaeK0mWWWXWWWWWWWW",
  "WWWammWYWWWWWWWWmWWWWWWWYWWWWWWWWWWWWWWWfXWWaWWWWW00fWWWWWWWWeWWWWmWWmWWYoWWWYeeWXaXYe",
  "mWWWeWWbWWWWXWWWWgWYWWWbaWWWammWYeYYXY10aWWWWWWWWWWWWWWWWWWWWWemvmWWmmWWXWamWWZaoWWbeW",
  "WiWvmWXeWWWWWnXpWWXXWWWWmW00d///b////////d///+l/+//mYX///vll/ytzvk////l//rg///z////gtw",
  "l/WaZ///o+//vlxvzxT0006B56439AJKLMI"]
@[expose] def ext_bv_dimacs_write : List (SigEntry × Nat) :=
  [(("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_bv_slice_ok : armIsa.Hints := _decH #[
  "D43031I08041006010002030D00200100010149362518304E0000XW90e00ab00mWW00y/trV00000"]
@[expose] def ext_bv_slice_ok : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_extract : armIsa.Hints := _decH #[
  "XT600414100611041J030204051M0M0C01313M0M3I0M0M0K0C0M3M3K0K310M0M0K0C0M3M3K0K310M0M0K0C",
  "0M3M3K0K310H0M051811010C013I3101310H08A001000102559876G7X24B05F0036LJ59H0N2M3871H6X210",
  "06LJ59H0N2M3871H6X21006LJ59H0N2M3871H6X21027LJ59H0N2M387QH07X20017LJ59H0N2M387QH07X200",
  "17LJ59H0N2M387QH07X20017LJ59H0N2M387QH07X20037LJ59H0N2M387Z7H07X2004060670520413431830",
  "0J2281022000ddZmWWXvuyWddZmWyykWZpnuWWaWYW10eWWWWYaWWWWWWWWWWWWWWWWWWWaWWmn00aWWWYXYWW",
  "WWmWWWYWWWWeWWWXWoXWee40ZpnumXWyykaZpnumkkdYXvuyeWWWWW00/p///xzv///+////x////l///z+hz/",
  "llN00023564"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : armIsa.Hints := _decH #[
  "Y060042A0B01050111041H0405041133330103313101033131010331310J0105081132320J080I0405113J",
  "3J010J3131010J3131010J313103010518113232030870010001055J06ANH598B05Q00066AJ08BNH77591J",
  "6XL10066AJ08BNH77591J6XL1065J06ANH59YJI135Q1005J06ANH59YJI135Q1005J06ANH59YJI135Q1010A",
  "0470680300520910zuWWzukydkZtWWWkyWWzukydkZtWWaWWW10mWWnWWWWWWWWWWeeWWaWWWWWWWWWWXWWWn0",
  "0eWWemWWWWWWWWXaaWWYmWWWWWWWWWqnXWW40kyWekydkZtXxmWWdkWekydkZtXxmWWWeW00d/d//kl///////",
  "/ytp//ul////////+Yzy//N0000556439"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : armIsa.Hints := _decH #[
  "D40042004170460151B333019082001A001044BA6FF75E194A102060900A2051820310dkWdyaW10eWWWWXW",
  "X00aWWYWWnW40ZtWZiWW00/p//x/+z/N0000656439A"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : armIsa.Hints := _decH #[
  "K54040420043004170P0R041I310I324I040I39084001S0010054B7A896E5F05U00784BORNPM76E5FIS7A1",
  "98bG10194BORNPM76E5FIS7AQ9109bG1020A0570380A0092041O20J10XuWWyyWeWWam00mWWWWWWWYaWaI0e",
  "XWWWWaYWWmY90yWWkkWWWWWW00Z/dz////rx/+/v50000956439AJKL"]
@[expose] def ext_bv_blast_bin_bitwise : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_and : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_and : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_blast_or : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_or : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_blast_xor : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_xor : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192)]

@[expose] def hint_bv_full_adder_carry : armIsa.Hints := _decH #[
  "B50041I0413041104110400100100010302051363103023287232101000nY4000X/kzxN000315"]
@[expose] def ext_bv_full_adder_carry : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_add : armIsa.Hints := _decH #[
  "L500430041B042I3F0I3E1I041304033308110419083001Q001046477SHBDQ6R5P2A96XI2037477SHBDQ6R",
  "5PK91A7XI103080J80L00K2061C20M1X420310kWXvuYWW10aWWWWWWWWWn00YYYWemWWemW40XdWWyyWWW00X",
  "/vxv/k///k//N0000A56439AJKLM"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_eq : armIsa.Hints := _decH #[
  "E50043B042I310I321I041I0407082001A0010357S49EB6E5F2A75P202080J80A0092051X020310ZpmaW10",
  "eWWWWWn00anWWWmW40XvuWW00X/oz//+//N0000756439AJ"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_ult : armIsa.Hints := _decH #[
  "H50043B04404111040530301I311I040908200100010357E47EB5F6S2A95P202080A80J0092061XG20310Z",
  "nuWXvuaW10mWWWWWWWWn00fWWWYmWWmW40XuyWWuuWW00Z/b///w//+//N0000756439AJ"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_get_lsb_d : armIsa.Hints := _decH #[
  "65I042810013010010001064832233830131002071122101420128332210022220XdaY1080m40ZmW00l/+/",
  "N00040"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : armIsa.Hints := _decH #[
  "U50046I050I051H3J3J0H0J3H3H0H0J3H3H0H0J3H3H0I0H05181H3J3J0I084000000014739062511I4D100",
  "4739062511I4D1004739062511I4D1000ZtWWZtXxmzukyWX/10YWWYaWWWWWWWWWWmW80XWWXYWWWWWWWWWae",
  "W40XxmXXxmzukydkYWx00y//zv/////////pl/N00000"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : armIsa.Hints := _decH #[
  "G5004170A0105011004040405110109083001F001041HF0100025HF7A4B5E67195Q102080380600A2041E2",
  "091010mWamWX00eXYgYW40m00l/dzxhx/N0000656439A"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : armIsa.Hints := _decH #[
  "XV50042104061I0H0M051801320232013202320J08013J0J32013J0J320J08013J0J32013J0J320J08013J",
  "0J32013J0J32030J0518180132023201320232030890010001046HI59JMC0IH67136XM1006HI59JMC0IH67",
  "136XM1006HI59JMC0IH67136XM1017HI59JMC0IH67L307XM0017HI59JMC0IH67L307XM0017HI59JMC0IH67",
  "L307XM0017HI59JMC0IH67L307XM0037HI59JMC0IH67ZI307XM0030606005204132308B22800ZpmyyWWXvu",
  "kkWkkZpmZpmyyWyyddWWmW10aWWWWWYaWWWWWWWWWWWWWWWWWWWWWWWWX00YWWWWWnYWWWWWeWWWWYWWWWWmWW",
  "WWaebW40XzulkWXW+ydtWdtXzuXzulkWlkZxmWWW00/v////+zv/////l////x////+/////tlr/N00013564"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : armIsa.Hints := _decH #[
  "XV50042104061I0M0H051801320232013202320J08013J0J32013J0J320J08013J0J32013J0J320J08013J",
  "0J32013J0J32030J0518180132023201320232030890010001046HI59IMC0JH67136XM1006HI59IMC0JH67",
  "136XM1006HI59IMC0JH67136XM1017HI59IMC0JH67L307XM0017HI59IMC0JH67L307XM0017HI59IMC0JH67",
  "L307XM0017HI59IMC0JH67L307XM0037HI59IMC0JH67ZI307XM0030606005204132308B22800ZpmyyWWXvu",
  "kkWkkZpmZpmyyWyyddWWmW10aWWWWWYaWWWWWWWWWWWWWWWWWWWWWWWWX00YWWWWWnYWWWWWeWWWWYWWWWWmWW",
  "WWaebW40XzulkWXW+ydtWdtXzuXzulkWlkZxmWWW00/v////+zv/////l////x////+/////tlr/N00013564"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : armIsa.Hints := _decH #[
  "XT50042104061H01013K0302051J0J0C01313J0J3J0J0J0M0C0J3J3M0M310J0J0M0C0J3J3M0M310J0J0M0C",
  "0J3J3M0M310I0J051811010C013J3101310I0890010001047HH59C0NKP2O3671I7YA1007HH59C0NKP2O367",
  "1I7YA1007HH59C0NKP2O3671I7YA1018HH59C0NKP2O367RI08YA0018HH59C0NKP2O367RI08YA0018HH59C0",
  "NKP2O367RI08YA0018HH59C0NKP2O367RI08YA0038HH59C0NKP2O367Z8I08YA0030606005204132308H228",
  "00ddZmWWXvuyWddZmWyykWZpnuWXumW10eWWWWYaWWWWWWWWWWWWWWWWWWWWWWX00aWWWYXYWWWWmWWWYWWWWe",
  "WWWXWmWbW40ZpnumXWyykaZpnumkkdYXvuyeW+WW00X/p///xzv///+////x////l///z+//r/N00013564"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : armIsa.Hints := _decH #[
  "X84004210413043H013105051J3M0M3M0J0M3J0J3J0J0M3J0J3J0J0M3J0J3J0I0J0518113202320I084001",
  "0001045B067F359KH1I5Q1005B067F359KH1I5Q1005B067F359KH1I5Q101060600520410yyWWkkZpmyyddW",
  "WyyaW10mWWemWWWWWWWWWWeWXWX00eWWaeWWWWWWWWWXaWWnW40lkWadtXzulkZxmWkiWW00X/d//td///////",
  "//zt/+z/N00003564"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : armIsa.Hints := _decH #[
  "Y9640404200430040606170920040P00003Q042E023S040T001C020J0J320C0J0J320D0J0J321F3J331J04",
  "090809080C090E0C1821321104090804140600003S43100405193313040F08C001A0010084B8T8V9X06P59",
  "7F7U08dU0099P7JA6P9X08T8V4B7F7U199jS102F4BRX1P7JAX1X3X5Q9H9X06P7F7U8T8VVPSR2E9Fd+G202F",
  "4BRX1P7JAX1X3X5Q9X06P7F7U8T8VVPSRX890FZ+G001H4BRX1P7JAX9EXGTX1X3XHGX5Q9X06P7U8VVPX8X2S",
  "RXES19HYdpG100I4BRX1P7JAX9EXGTX1X3XHGX5Q9X06P7U8VVPX8X2SRXI9XES12IadpG10A1JA0100015JA6",
  "P4BP79X01E5I1009P7JA6P9X08T8V4B7F7U2909jS2045JA6P4BP7ZDE1S521016JA6P4BP7ZDEZMS1F6210C0",
  "E3373280I70980K00520410235CN2031D2341020L1822C542361E43013151221022226XE42922I3XE22C50",
  "XuWXvuWWWXuWWWWWWXxnuXuXuWWdWWkWWeWWWam00mWWWWWWYYeWWmaYaWmWWWWmWmWWXWWWWWYWWYaWaI0fWW",
  "bWWWfXamWeYXYWfWWWWeWeWaWmWXWYWYgWWmY90yWWu+WWWWyWWmWWWWzu+W+W+WWZmWcmWWWWWWW00//b//r/",
  "//jzo//lxyv/b////l/l/t+//z/x/xh/+/v50007B56439AJKLMI"]
@[expose] def ext_bv_blast_shift_var : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_shl : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_shl : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ushr : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ushr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ashr : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ashr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_mul : armIsa.Hints := _decH #[
  "YO5004300406193E041B30321004070816200435233Q04040504133303330333033I030508133I08130H05",
  "133H0H3H0H033H0H3H0H033H0H3H0H033H0H3H0I030508133H0H3H0I08230432031304051P33320313040E",
  "081B08C001R001056DR4S7FI96U5A1E6XK1007DR4S7FI9ME5A6U177ZK10587FI9XA74SX9X26UDR5A2EB8b1",
  "20197FI9XA74SX9X26UDR5AXIB1E9b1101A4SX9X2I96UDR7FXIBXNQXA75A1IAr8100A7FXIBI9XA74SX9X26",
  "UDRXNQ5A1IAw1100A7FXIBI9XA74SX9X26UDRXNQ5A1IAw1106A4SX9X2I96UDR7FXIBXNQXA75A0Ar8000A4S",
  "X9X2I96UDR7FXIBXNQXA75A1IAr8100A4SX9X2I96UDR7FXIBXNQXA75A1IAr8107C4SX9X2I96UDR7FXIBaSG",
  "XNQaTTXA75A1ECYf8109060980320J132320820L192202R231102061A2202aE2301020I10zuWWdWWddWWdd",
  "XvukkZpmWWZmWdZnuyWWZmdWWWXxmdeWW10mWmWWWYWWWaWWXWWWWWWWWWWWWnWWmWWWWWWamWWWWmWWWWWWn0",
  "0eWfWWWXeWeYWWWqWWWWWWWWWWaWmWgWWWWWYoeWeeefWWWmYmW40kyWWZWWZxmYZxm+ydtXzuYWXuXZvy+kWW",
  "XuZWWWWzuZWWW00X//d/b///zl/lv//+Z//////////p+l/X/////uhl/lllb//+/w//N0003B56439AJKLMI"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_clz : armIsa.Hints := _decH #[
  "Y140042004061705041C0202020I320C0I0I0I02320C0I0I0I02320C0I0I0I02330205081C000000023308",
  "1T3004203S040P020310041C0202020F3310040A081R087001B0010454EG7BB5Q69135O1005BB69G74E5Q1",
  "35I1005BB69G74E5Q135I1057YBG4EG7BBY7T5Q692AR7ZG2018YBG4EG7BBY7T5Q69YER1A8ZG101AYBG4EG7",
  "BBY7T5Q69YERYJSYLP1AAxG104060500M20A182041YJ2301G22106P6969696H6XA6ZmWWWdWkWkWWXuXuXuX",
  "uWWmW10YXWWWWWXWWWaWWaWWWWWWWWWWWX00XWoWWWeWmXWYWWYmWWWWWWWWgbW40XvWWWZmcWdaWeymymymym",
  "WWW00ly+h/u/l+/z/v/ZulydydydylZr/N0001B56439AJKLMI"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_into : armIsa.Hints := _decH #[
  "D70044704103200331J040J3908200100010479AH78P4B5S7E6F197ZL1010C03C0K70A80900J20410yXvuY",
  "WW10eWWWWWen00aWmWWeWW40kWyyWWW00/p+///l//N0000856439AJK"]
@[expose] def ext_bv_blast_ite_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_slice : armIsa.Hints := _decH #[
  "46J046J04100100010A4A301362320348317020F112210220C11221022351040C12102233C02021222C30X",
  "WWYY1080aWW4000l/t//N00070"]
@[expose] def ext_bv_blast_ite_slice : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_blast_sub_with_borrow : armIsa.Hints := _decH #[
  "L60044B04303A003020041H040H4H041H041H040708200100010468T49GB7Q6R5P2S76XP2050A0I70M80L0",
  "0K2051X12091020A1C20A1720J10XuWZpmYWW10YWWWWWWWWWen00XaemXYWWWeWW40yWXvuWWW00d/ytk/zx/",
  "//l//N0000B56439AJKLMI"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_udiv_umod : armIsa.Hints := _decH #[
  "Z5600443040623041304130413041905041J3J3J0M3J3J0M3J3J0M3J3H0J05081J3J3H0813040R6102041H",
  "0H3H051H3M0M3M0M0H3M0M3M0M0H3M0M3M0M0H3M0M3M0J0H05081M3K0K3K0J081H04141J3M3M0H041S0804",
  "0504123202320232023H020508123H08E001000109D4EEVQ7TQNB7A6GX195TFX1JX0KF8X40Dah0000D4EEV",
  "7A6GKFX19NBQ75TFX1JX08X4TQ1HDYeC100D4EEV7A6GKFX19NBQ75TFX1JX08X4TQ1HDYeC106CFX14EJX0EV",
  "YNX35TNB7AQ7KFX198X40CYb0000J4EEVYQRQ7TQNB7A6GX19Z22Z2UZ11Z1X25TFX1JX0YNX38X4KF1SJaec4",
  "101I4EEVYQR7AZ2UZ1X2X19Q75TFX1JX0YNX3NB8X4Z4SKFTQ6G0IaeeC000I4EEVYQRQ7TQNB7A6GX19Z2UZ1",
  "X25TFX1JX0YNX38X4Z4SKF1JIXYc4100I4EEVYQRQ7TQNB7A6GX19Z2UZ1X25TFX1JX0YNX38X4Z4SKF1JIXYc",
  "4108J4EEVYQRQ7TQNB7A6GX19Z2UZ1X25TFX1JX0YNX3KF8X4Z4Sb9P0JYYc4000J7AZ2UZ1X2X19Q75TYQRFX",
  "14EJX0EVYNX3NB8X4Z4SKFb9PTQ6G1HJeeZ11148FX14EJX0EVYNX3Q7KF7A08a00009FX14EJX0EVYNX3Q7KF",
  "7AX191H9a01009FX14EJX0EVYNX3Q7KF7AX191H9a010D060380I20A1343773008233152341023510209132",
  "04132061320M1YH2361A4320312YQ20K1X222770ZmWdZnuyWWWWXxmWWWkkWWkkZpmyyddWWkWdyWXvuWZpnv",
  "uyykkWYWWWWWW10XWWmWWWWWWWaXWWWYWeWWYWWWWWWWWWWWYWWWWWmWWeWWWWWWWWWWWWWWWWn00mWgWWWWWY",
  "qYWmWWmeaWWXeWWWWWWWWWWmWXWWmeWWbWWWWWWWWWXenYabWW40XuXZvy+kWWWWWzmWWWdtWadtXzulkZxmWd",
  "mZiWWyyWnvuyykkddWWWWWWWW00/////+l/X/////utv+l/+/lp//yd/////////+//z/+/d//m/////////yk",
  "zxtr//N0008B56439AJKLMI"]
@[expose] def ext_bv_blast_udiv_umod : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 192),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 208),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_udiv : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_udiv : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 368)]

@[expose] def hint_bv_blast_umod : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_umod : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 368)]

@[expose] def hint_bv_blast_add_into : armIsa.Hints := _decH #[
  "N60044B04203F003E1H041I040I3008120411041104190830010001046478PGB7T6Q5R2A96XQ2037478PGB",
  "7T6Q5RJ91A7XQ1040A0K70I80M00L2061X020J1G2031720310kWXvuYWW10aWWWWWWWWWWen00YWnYYWemWWe",
  "WW40XdWWyyWWW00/v+zxv/k///l//N0000B56439AJKLMI"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_cpop_layer : armIsa.Hints := _decH #[
  "XQ5F07020E0E09100405050219290A0S0R042H0101010I03030H0805041I3J3J0J0I3J3J0J0I3J3J0J0I3J",
  "3J0H0I05081I3J3J0H080H0H0H1H0I08500100010594P87QAA7SR9FRSDEP92IB92201A4P87QAA7SR9FRSDE",
  "P9VB0A2001C4P87QAA7SR9FRSDEVBP9X31X631HCZW2100C4P87QAA7SR9FRSDEVBP9X31X631HCZW21010A06",
  "70980J00320K10ZtWWdkZtXxmzuWWWWWmWWY00meYWWXWWWWWWWWWWWeWWWYYWW00eWXWWWqWWWWWWWWWbYWWm",
  "WWbe00XWXxmYZtXxmzukyWWfWWWWWW80l/Z/y//+Z/////////nv/+///rlV0000956439AJKL"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 208)]

@[expose] def hint_bv_blast_cpop : armIsa.Hints := _decH #[
  "YI40043004061906070F00000005051F10040112040M000K0L041J0J3232030803081I3I0I3I0I3I0I3H0I",
  "050803081I3H0803084A0A0A0A0515123I3I020I3232020I3232020I323203020518123I3I030860A001B0",
  "01099SEX0F674SBX2CBQGH9X3M094000CSEX0F67X3MX6LX5KH95A4SBX2CBQG13Ca4101ESEX0F67X3MX6LX5",
  "KH95AX83XAJ4SBX2CBQG1HEq4100ESEX0F67X3MX6LX5KH95AX83XAJ4SBX2CBQG1HEq410A5CB4SQG67H9115",
  "81006674SBX2CBQGH93EFA613437CB4SQAQG67H9Z31137G1007CB4SQAQG67H9Z31137G1007CB4SQAQG67H9",
  "Z31137G108060600320J18231102041H232112301020A122212120910dyWWWkyWWdkZtXxmzuWWWWWdWWWyk",
  "dZmWWXxmWWWWWXWW10eWWaeWWWWWWWWWXWaWmWWmWWWWWWeYWWWWWWWWWWX00aWWYaWWWWWWWWWemWWfWWfeWW",
  "WWWaXWWWeaaYmagW40ZiWWWdkWYZtXxmzukyWdWWWZmWaldpvuWWWzmXWWWcWWW00X/////p//xp/////////k",
  "///W//Wd/////py///jttw/nh/N0003756439AJ"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 288),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : armIsa.Hints := _decH #[
  "aM300000001202000A0B0B1010011001100B2B060606060606060606060606020901010131210422090101",
  "01313221042209010101313221042209010101120F01010131232104512104513221045132210451322104",
  "51322104220F01010131210441041J010101010F0F043600010101233I0I0I020841041J113M0405041233",
  "030K023K0K0K023K0K0K023K0K0H0205081233030H08700100010N4cAHcAX2VBFA0400009cLF47cAHcAX2V",
  "BFAN9cFJcFU20290201AcLF47cAHcAX2VBFAN9cO2cFJcFU10A01033dC0VBFA0300006dC0VBFAN9dHJdNM1H",
  "6X01006dC0VBFAN9dHJdNM1H6X010X604032061C2301120912205122331U2223122801231102001D222312",
  "280123110208152211B222312280123110208152211B22231228012311143212111221022071I2213D2223",
  "H2223H2223H2223H221022001D43110C15232F32213D2300062C12002F2U22030XmXuWWyZmkXuWXwnXmWyW",
  "YWWnXncWZYkyifxnndkcazuupnncuWWcazmWupsWZYiWWWWWWmWaX10YWWeWWWWWWWWeWWWYWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWW00XWWbWWWWWWWbaWaWXWWWaaWaWaWWWeWWXWWWaWWWmW",
  "WYWWaWWWWWmWWWYWWWWeWWgrgrgWWWW00mYyWnkbutYyWWuWWmYkcWXiWWmYeXWciaWvmmZcYWiueXmmYfWmYW",
  "ioWeXoeXWamWWWWWWWWaC0/y//m///////mt/t/y///tt/t/t///l//z///t//+///x//t////+////x////l/",
  "/WWWWZ////V0004556439"]
@[expose] def ext_bv_eval_ops_core : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 192),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_eval_ops_shift_mul : armIsa.Hints := _decH #[
  "YI300000001202000A0707101001100113072706060606060606060606313221042I0B010101412321042I",
  "0B010101412321042I0B01010141232104220B010101312104512104512104512104512104512104100100",
  "010O04032051C231112041223212230122081P2210H22112207122210G22112207122210G2211220712221",
  "0E22101221112338G2210D2210D2210D2210D22100upnndZYkcayifuupWXncyWcaxmWupkWZYkyWWWWmWaX1",
  "000YWWaWWeWWmWXWWYWWWaWWWWmWWWYWWWWeWWrgrgWWWW00eXmmZXWcYWiaWueXaWmYimYWfoWeXceXWciWWW",
  "WWWWaC0lx//t//l/+//z//x///t///+////x////l/+WWWZ////V000445643"]
@[expose] def ext_bv_eval_ops_shift_mul : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 224),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48)]

@[expose] def hint_bv_eval_ops_div_cpop : armIsa.Hints := _decH #[
  "X03000000012020001070710100110011007270606063122045132220451322204100100010C02051D2302",
  "02311223212233142221922137222052223B222052223B22200uptZYkyifuWmWaX10YWWWWW00YWWWeWWXWX",
  "gWWWW00eXpXWciaWuWWWWaC0lx///l//z/yZ////V0004256"]
@[expose] def ext_bv_eval_ops_div_cpop : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 384),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 384)]

@[expose] def hint_bv_eval_node : armIsa.Hints := _decH #[
  "XP300000001202000B07071010011001100727060606060606060C0606060606060606D132332104513221",
  "045132210451322104513221047030100100010G04042051E20312230122311XR222032201H221032211D2",
  "21032211D221032211D221032211F2210522100cZyifxnndkcazuuptZYkzuWWWWWWWWWWmWaX10aWWWW00XW",
  "WWaWWWmWWYWWWeWWWWWWYrgrgrgWWWW00YXqaWvmmZcYWiueXpXWciuWWWWWWWWWWWWWaC0Z///z///t//+///",
  "x///l//////uWWWWWZ////V000245643"]
@[expose] def ext_bv_eval_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 448),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 336),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_eval_program : armIsa.Hints := _decH #[
  "52B04152908200100010226B47192110102061010aeY80YWe4000Xv/lN00003564"]
@[expose] def ext_bv_eval_program : List (SigEntry × Nat) :=
  [(("bv_eval_node", [i64, i32], [.bool]), 528)]

@[expose] def hint_bv_init_workspace : armIsa.Hints := _decH #[
  "XQ4C5600000A0202020101010103010D0K0C070507030D030M051I0J050C1J0I0C01030J090I0I050M2I12",
  "9M24070S0S1005212101190708070S0S5001000105E9A7B4EGX2X07CX3BX0AUK25F69X33Q1SK1SE8100F9A",
  "7B4EGX2X07CX3BX0AUK25F69X33Q1SKX4M1IF810464EXFVXGX1GX2XBSX0706800094EXFVXGX1GX2XBSX0G9",
  "A7B5F2979821D080480500920A12203102321023510236182282J2311XB22121221512216F434833242306",
  "B22600cWWWqrgrfbWWWWWWWWWWW00XWWWWWWWWWWWWWWoWWWWWWW00mWYWYWWWWWWWWmfWnWoWWa10mWoWWmWW",
  "WWWWXWeWmWmWtkm00//+l/x/x//////t+lj+zsf//tT0007756439AJ"]
@[expose] def ext_bv_init_workspace : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_bv_read_u32, hint_bv_count_atoms,
    hint_bv_validate_node, hint_bv_validate, hint_bv_hash_pair, hint_bv_aig_init,
    hint_bv_mk_and, hint_bv_aig_not, hint_bv_aig_or, hint_bv_aig_xor, hint_bv_aig_beq,
    hint_bv_aig_ite, hint_bv_lits_mark, hint_bv_lits_release, hint_bv_lits_alloc,
    hint_bv_coi_mark, hint_bv_dec_len, hint_bv_lit_bytes, hint_bv_write_dec, hint_bv_write_lit,
    hint_bv_write_dimacs_hdr, hint_bv_write_clause_end, hint_bv_dimacs_write, hint_bv_slice_ok,
    hint_bv_blast_extract, hint_bv_blast_append, hint_bv_blast_not, hint_bv_blast_bin_bitwise,
    hint_bv_blast_and, hint_bv_blast_or, hint_bv_blast_xor, hint_bv_full_adder_carry,
    hint_bv_blast_add, hint_bv_blast_eq, hint_bv_blast_ult, hint_bv_blast_get_lsb_d,
    hint_bv_copy_lits, hint_bv_blast_replicate, hint_bv_blast_rotl, hint_bv_blast_rotr,
    hint_bv_blast_ashrc, hint_bv_blast_reverse, hint_bv_blast_shift_var, hint_bv_blast_shl,
    hint_bv_blast_ushr, hint_bv_blast_ashr, hint_bv_blast_mul, hint_bv_blast_clz,
    hint_bv_blast_ite_into, hint_bv_blast_ite_slice, hint_bv_blast_sub_with_borrow,
    hint_bv_blast_udiv_umod, hint_bv_blast_udiv, hint_bv_blast_umod, hint_bv_blast_add_into,
    hint_bv_blast_cpop_layer, hint_bv_blast_cpop, hint_bv_eval_ops_core,
    hint_bv_eval_ops_shift_mul, hint_bv_eval_ops_div_cpop, hint_bv_eval_node,
    hint_bv_eval_program, hint_bv_init_workspace]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 176),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_eval_node", [i64, i32], [.bool]), 528),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 448),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 464),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 336),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 384),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 288),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 208),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 368),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 208),
   (("bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32]), 256),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 224),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 192),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 192),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_dimacs_write", [i64, i32], [.bool]), 192),
   (("bv_write_clause_end", [i64], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_dec", [i64, i32], [i64]), 32),
   (("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_coi_mark", [i64, i32], []), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0),
   (("bv_hash_pair", [i32, i32], [i32]), 0),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_read_u32", [i64, i64], [i32]), 0)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core
