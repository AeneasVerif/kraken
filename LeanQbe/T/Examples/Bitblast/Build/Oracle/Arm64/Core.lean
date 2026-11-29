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
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X27))),
  ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X29)))]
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
  (.gpr ((XRegOrSp.reg (XReg.X28)))), (.gpr ((XRegOrSp.reg (XReg.X29)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X27)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.slot 1 .w64), (.slot 3 .w64), (.slot 4 .w64),
  (.slot 5 .w64), (.slot 2 .w64), (.slot 6 .w64)]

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

@[expose] def hint_bv_read_u32 : armIsa.Hints := _decH #[
  "G2000010112021303100002010301000001040010120XaG00000beW10///V00000"]
@[expose] def ext_bv_read_u32 : List (SigEntry × Nat) := []

@[expose] def hint_bv_count_atoms : armIsa.Hints := _decH #[
  "H2410050106070521010110050208070908200170010325A4B2792120104032041000eWWWW20afWYf10aZW",
  "a00X/pb/xbTiwWaw200045643"]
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
  "+dz//+c/hltt/u/t//uaWbWWWd/VXWmwYXWmcoeWWyeWmdXaWWkXWeXWmWXuYWWXvWqmeeWdWeWWdx/w///uW0",
  "00645643"]
@[expose] def ext_bv_validate_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate : armIsa.Hints := _decH #[
  "R260C1400082404460D0B0A0A0E0A0F010101041615290801010115300150010A347QAJG030000647QAJGH",
  "FGBIE196010J04052061A20415204102091020A1F2301416152210510101010101010101010G0XYWmWWWWW",
  "W00mYYeWbWqf50eWWWcrmWWa00l/t+lxxl/n+tbLmWeXmaamWkXewA001656439A"]
@[expose] def ext_bv_validate : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_bv_hash_pair : armIsa.Hints := _decH #[
  "B2000010100010000010000000000000f50Z/V00000"]
@[expose] def ext_bv_hash_pair : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_init : armIsa.Hints := _decH #[
  "FBH2I0I0405000510007100051831084000000012JI7311201002JI7311201002JI7311201000cWWrgqWWW",
  "ggL0YWemWWWWaeWW00XWaeWWWXYaWW00YWaWWWmmXWW00y/td///yxp//VZWeuWWWZaiWW00000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : armIsa.Hints := _decH #[
  "XE4004060606060600060800011J1I05020D020D00010K0K1H1L1M1N50060C083306000102020C1J011005",
  "15052030400100010A64ONIX2HX0KX4LLJ126X211084ONIX2HX0KX4LLJX8NX6M2218d2211A4ONIX2HX0KX4",
  "LLJX8NX6MX92XA10Al2004020B1X9E36B30731C34D35E32F33G040H12G30C2B62702C12D42E52F20dZXYWW",
  "WyWdXgWWbWWW10XWWXaWWWWWWWWW00geWmYWomWWXamXbgK0ZXWWmaWiWZWWuoWWWW00X//////fl+px+g///z",
  "s/WXgNsmXiaXrWWWYfW/+r80070"]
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
  "746060612011210100100011602311543283020200102220023300200100000L000d/+HXE0040"]
@[expose] def ext_bv_aig_ite : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_lits_mark : armIsa.Hints := _decH #["12000010000000700000"]
@[expose] def ext_bv_lits_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_release : armIsa.Hints := _decH #["2320D100000000010804000dN80000"]
@[expose] def ext_bv_lits_release : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_alloc : armIsa.Hints := _decH #[
  "C32041202130308010308010110010001000aH000nW40YeW00X/+j/NXoW80000"]
@[expose] def ext_bv_lits_alloc : List (SigEntry × Nat) := []

@[expose] def hint_bv_coi_mark : armIsa.Hints := _decH #[
  "Y73I061H060504120272030508320801083L130N0810210422010102020J140J0M0C0C3O3M0J0J0O0O0K0K",
  "0M0M0K060M0606060J0M0O0J0K0J0O0O0K44010208282J0O0K08282828B0000000247I40AH510490004AH7",
  "I514012461004AH7I5140134610537IAH400310015AH7IX83X6LX9N105Q1116XC0AH7IX83X6LX9N06XL001",
  "8AH7IXC0X83X6LX9NXN2XL14MJOK8dM4077XC0X83X6LAHX9NZ427I07ZL0028XC0X83X6LAHX9NZDK7IZCO08",
  "dL0017XC0X83X6LAHX9NZDK7I07ZL0000XmiZWZWuWWWWWWWzuWYWuiWquWcWXgreWWH0maXWeWeYWWWWWWWWY",
  "eeWYWWWYYWaWWWWWW00eYWmaWaXYWWXfWWWXaaWXWaWXXWYmWWWXg40maXWXWeWWWWWaeiuWWeeWWWeWYWeWWX",
  "WW00/lx+/t/tzx/uXW///ytt/z/t/zy/ul///yhNmaXWeWeYaWd+/WWWZeeWYWeWYZWdmWWWZq80000"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : armIsa.Hints := _decH #[
  "A1C0001010420020101042001000101021000210000aW00YWH000Zx+TaX2m4000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : armIsa.Hints := _decH #[
  "61101000010000242302022200000000X40dV00010"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : armIsa.Hints := _decH #[
  "K3006030I02020I01010104230I01010I02020204200100010117022310213060013103020220102220000",
  "XWWWW00mWaW40ZWWu00X+//t/NXWWeW8aWX0020"]
@[expose] def ext_bv_write_dec : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_lit : armIsa.Hints := _decH #[
  "534001101101015110111000104020a00d/R40000"]
@[expose] def ext_bv_write_lit : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_dimacs_hdr : armIsa.Hints := _decH #[
  "380101001C23000rA0000000l//V00010"]
@[expose] def ext_bv_write_dimacs_hdr : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_clause_end : armIsa.Hints := _decH #["12000020000000V00000"]
@[expose] def ext_bv_write_clause_end : List (SigEntry × Nat) := []

@[expose] def hint_bv_dimacs_write : armIsa.Hints := _decH #[
  "bE261P1E0D1Q06170B0B051R090863042A0B0B0A0A0314030I0C0C333M0I0I03030J0J0M0M0H060M060606",
  "0I0K030J0H0J0J0J0H400C010403030I0I0C01080S05050230000R10000R0T0B1T0A1T0T033I0B0J0A0H0T",
  "0C010801080S050502100R100R100R100R0369084T1T0R020P020510080208001842042A0B0B0A0A021402",
  "030C0C323H0S0S02020I0I0H0H03060H0606060S0I020S030S02020H4R0T047B1A2B0A01H90840A1011008",
  "010C09E00100010114F01000374FMUG7AEDQ5V8P3BAR7ZA31074FG7AEDQMU8P5V412R97ZK4918G7AEDQMU8",
  "P4F5VR931238cQ311D4FG7AEDQMU8P5VR9QRP2X6AX4BO14KIJHDddK40714F01000214F01000314F0100034",
  "4Fb1X0bBX15V10481008G7AEDQ4Fb1X0bBX15V8P2908c22119G7AEDQ4Fb1X0bBX15V8PbE9109k2101CG7AE",
  "DQ4Fb1X0bBX15V8PbE9bF0bQAbOB4IS2HCZk240814F01000B02091H233232315YK2300020I1XC2300XD435",
  "134J02251YN632231C300O2215022J40begWYYqbfgXaWWWWWWWWWWWWWWZtWWeZXmWYWWWgmWWWWWWgmWWWeW",
  "WWWWWWWWdkWWmcZWWaeK0aWWWWWWWWWWWWWWWfXWWeWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWoYWWmWWWW00Ye",
  "WWWWWWWYWWWWWWXWWWbaWWWammWaXYemWaWWWWXeWWWWWWWWqWaWWWgeWWWfXWWeYYXY10XWWWWWWWWWWWWWWW",
  "WWWWWWnXpWWXXWWXWamWWWvamWXgWWuXpWWYmWWWWXYZcWWYYWWWmW00X///vl///////v//////z//WaZ///o",
  "+//tzvk//p////zgt//////+rlq/+Wed///bz//lxvzxTcmWWWWWWWcWWWWWWYWW/xyWWWjXWWeYcnWWiWWWWY",
  "reWWWWWWXgmhWX/tuWWWwYWWmacYa2006B56439AJIKLM"]
@[expose] def ext_bv_dimacs_write : List (SigEntry × Nat) :=
  [(("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_bv_slice_ok : armIsa.Hints := _decH #[
  "D43031I08041006010002030D00200100010149362518304F0000XW90e00ab00mWW00y/trVZWeg00000"]
@[expose] def ext_bv_slice_ok : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_extract : armIsa.Hints := _decH #[
  "XT600424100611041J030204051M0M0C01313M0M3I0M0M0K0C0M3M3K0K310M0M0K0C0M3M3K0K310M0M0K0C",
  "0M3M3K0K310H0M051811010C013I3101310H08A001000102559876G7U4B05F0036MJ59I0O2N3871H6X2100",
  "6MJ59I0O2N3871H6X21006MJ59I0O2N3871H6X21027MJ59I0O2N387RH07X20017MJ59I0O2N387RH07X2001",
  "7MJ59I0O2N387RH07X20017MJ59I0O2N387RH07X20037MJ59I0O2N387Z8H07X20040606705204134318300",
  "K2281022000eWkkdWWWZpnuWkkdWXvuyWddZmWWeWaY10mWWWWaeWWWWWWWWWWWWWWWWWWWeWXXX00eWWWaYaW",
  "WWXWWWWaWWWWmWWWYXaYWmm40ddZnWYXvuyeddZnWyykaZpnumWWWWW00Z/d///txp///z////t///+////xyt",
  "x++/NuWWWeaiWWWYWWWWeWWWXWWWWaZeaXXW80023564"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : armIsa.Hints := _decH #[
  "Y060044A0B01050111041H0405041133330103313101033131010331310J0105081132320J080I0405113J",
  "3J010J3131010J3131010J313103010518113232030870010001055L06APH598B05Q00066AL08BPH77591J",
  "6XL10066AL08BPH77591J6XL1065L06APH59YLI135Q1005L06APH59YLI135Q1005L06APH59YLI135Q1010A",
  "0470680300520910aWZtWWZtXxmzukyWWXxmWZtXxmzukyWWmWYY10YWWYaWWWWWWWWWXXWWWmWWWWWWWWWWaW",
  "WXX00XWWXYWWWWWWWWWammWWgWWWWWWWWWYoaaWW40XxmXXxmzukydkWWWzuXXxmzukydkWWWXWW00X/y//zv/",
  "////////o+l//X/////////uhtp//NZWWYcWWWWWWWWWjXmWW+WWWWWWWWWdqeiWW8000556439"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : armIsa.Hints := _decH #[
  "D40043004170460151B333019082001A001044CA6FG75E194A102060900A2051920310eWkyWlueY10mWWWW",
  "YWX00eWWaWXYW40dkWcuWW00Z/d//t/zx/NuWWeWYaW8000656439A"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : armIsa.Hints := _decH #[
  "K54040420045004170T0S041I310I324I040I39084001R0010054B7A896E5F05U00784BQSPTO76E5FKR7A1",
  "98bG10194BQSPTO76E5FKR7AS9109bG1020A0570380A0092041Q20J10YWdWWZpmXWeeam00YWWWWWWWWaaWa",
  "I0XWaWWWWmeWWmY90ZmWXvuWWWWWW00/y/t///+tl/+/v5ZWeWWWXemWXWcQ000956439AJIK"]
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
  "B50041I0413041104110400100100010302051363103023287232101000nY4000X/kzxNnYa800315"]
@[expose] def ext_bv_full_adder_carry : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_add : armIsa.Hints := _decH #[
  "L500450041B042I3F0I3E1I041304033308130417083001P001046497RJBFP6S5T2A76XI2037497RJBFP6S",
  "5TM71A7XI103080J80K00I2051E20L1X420310XWWWXuWddWeYY10mWmWWWWWWXX00eeeXYWWXYWW40ayWZpmW",
  "WW00l/dldzx//zx//NumuYaWWYaWW8000A56439AJIKL"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_eq : armIsa.Hints := _decH #[
  "E50045B042I310I321I041I0407082001A0010357R49GB6E5F2A75P202080J80A0092051X220310XWWWkkW",
  "oY10XWWWWWXX00oaWWYWW40ddWWW00l+ht//x//NXqeWWaWW8000756439AJ"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64)]

@[expose] def hint_bv_blast_ult : armIsa.Hints := _decH #[
  "H50045B04404111040530301I311I040908200100010357E47GB5F6R2A95P202080A80J0092061XI20310Y",
  "WWkdWWddWoY10YWWWWWWWWXX00XaWWWgWWYWW40dZmWZZWWW00/yt///h//x//NZeWWWqWWaWW8000756439AJ"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 160)]

@[expose] def hint_bv_blast_get_lsb_d : armIsa.Hints := _decH #[
  "65I042810013010010001064832233830131002071122101420128332210022220XdaY1080m40ZmW00l/+/",
  "NXW80040"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : armIsa.Hints := _decH #[
  "U50046I050I051H3J3J0H0J3H3H0H0J3H3H0H0J3H3H0I0H05181H3J3J0I084000000014739062511I4D100",
  "4739062511I4D1004739062511I4D1000ZtWWZtXxmzukyWX/10YWWYaWWWWWWWWWWmW80XWWXYWWWWWWWWWae",
  "W40XxmXXxmzukydkYWx00y//zv/////////pl/NZWWYcWWWWWWWWWimW80000"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : armIsa.Hints := _decH #[
  "G5004270A0105011004040405110109083001F001041IF0100025IF7A4B5E67195Q102080380600A2041F2",
  "0910aWWWWWWY10XWWfWWX00mYaqaW40XW00X/+lxstt/NXmafeeW8000656439A"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : armIsa.Hints := _decH #[
  "XV50043104061I0H0M051801320232013202320J08013J0J32013J0J320J08013J0J32013J0J320J08013J",
  "0J32013J0J32030J0518180132023201320232030890010001046II59KMD0JH67136XM1006II59KMD0JH67",
  "136XM1006II59KMD0JH67136XM1017II59KMD0JH67M307XM0017II59KMD0JH67M307XM0017II59KMD0JH67",
  "M307XM0017II59KMD0JH67M307XM0037II59KMD0JH67ZJ307XM0030606005204132308C22800eWddXvuWWZ",
  "pmyyWyyddWddXvuXvukkWXWY10eWWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWX00aWWWWXYaWWWWWmWWWWaWWWWXW",
  "WWWWemgW40Zxm+yWYXzulkWlkZxmZxm+yW+ydtWWWW00Z/p////zxp////+/////t////z/////k/h/NiWWWWY",
  "aiWWWWXWWWWWeWWWWYWWWWWnWqW80013564"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : armIsa.Hints := _decH #[
  "XV50043104061I0M0H051801320232013202320J08013J0J32013J0J320J08013J0J32013J0J320J08013J",
  "0J32013J0J32030J0518180132023201320232030890010001046II59JMD0KH67136XM1006II59JMD0KH67",
  "136XM1006II59JMD0KH67136XM1017II59JMD0KH67M307XM0017II59JMD0KH67M307XM0017II59JMD0KH67",
  "M307XM0017II59JMD0KH67M307XM0037II59JMD0KH67ZJ307XM0030606005204132308C22800eWddXvuWWZ",
  "pmyyWyyddWddXvuXvukkWXWY10eWWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWX00aWWWWXYaWWWWWmWWWWaWWWWXW",
  "WWWWemgW40Zxm+yWYXzulkWlkZxmZxm+yW+ydtWWWW00Z/p////zxp////+/////t////z/////k/h/NiWWWWY",
  "aiWWWWXWWWWWeWWWWYWWWWWnWqW80013564"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : armIsa.Hints := _decH #[
  "XT50043104061H01013K0302051J0J0C01313J0J3J0J0J0M0C0J3J3M0M310J0J0M0C0J3J3M0M310J0J0M0C",
  "0J3J3M0M310I0J051811010C013J3101310I0890010001047IH59D0OKQ2P3671I7YA1007IH59D0OKQ2P367",
  "1I7YA1007IH59D0OKQ2P3671I7YA1018IH59D0OKQ2P367SI08YA0018IH59D0OKQ2P367SI08YA0018IH59D0",
  "OKQ2P367SI08YA0018IH59D0OKQ2P367SI08YA0038IH59D0OKQ2P367Z9I08YA0030606005204132308I228",
  "00mWkkdWWWZpnuWkkdWXvuyWddZmWZnWY10mWWWWaeWWWWWWWWWWWWWWWWWWWWWWX00eWWWaYaWWWXWWWWaWWW",
  "WmWWWYXWWgW40ddZnWYXvuyeddZnWyykaZpnumXyWW00d/d///txp///z////t///+////xz//h/NuWWWeaiWW",
  "WYWWWWeWWWXWWWWaYWWqW80013564"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : armIsa.Hints := _decH #[
  "X94004310413043H01310501051J3M0M3M0J0M3J0J3J0J0M3J0J3J0J0M3J0J3J0I0J0518113202320I0840",
  "010001045C067G359LH1I5Q1005C067G359LH1I5Q1005C067G359LH1I5Q101060600520410XWZpmWXvukkZ",
  "pmyyWXvueY10YWWXYWWWWWWWWWWWmWYWX00XWWWnWWWWWWWWWWaeWXYW40XzuWm+ydtXzulkYWyuWW00ly//+y",
  "//////////pl/zx/NZWWXZWWWWWWWWWWimWYaW80003564"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : armIsa.Hints := _decH #[
  "Y9640404200450040606170520040E0000480C020S0C0S023P040A0Q00160C020202320C0202320D0J0J32",
  "1R3J331J040B080A182804003212040A040600003T431004051A331I040B08B001F001007496E9G7B7V8X2",
  "5707ZU009849R77V8I8X2LF6E9G1A8cS102C49TX0R7LFX3X19G6E7V8I8X2X1EUT1AC/0104I49TX0R7LFXDS",
  "XM0XMUX3X19H9GXLQ6E7V8X2X1EX7AUTXIP1BIakxG100H49TX0R7LFXDSXMUX3X19GXLQ6E7V8X2X1EX7AUTX",
  "NBXIP12HYZrG1071LF010001949R77B7V8I8X2LF6E9G2AR9jS2006LF6E49R7Z2R9G06X20045LF6E49R7Z2R",
  "1T521016LF6E49R7Z2RZMT1B6210E0A3380480A00620510430C327P20915227272341020I182351F224382",
  "2C01231152225XO2243C20J1822C00aWWXuWXvuWWZmWWWWXxnuXuXuWWXuWWXuWXWWeeam00mWWWWWWoWWYem",
  "WWWWWWmWmWWWWWeaeWWeWWaaWaI0fWWbWWWfXWXaeWfWWWWeWeWbWaWaYaWeafeWWmY90yWWu+WWXuWWWWWzu+",
  "W+W+WWWyXWW+WWWWWWWW00X//b//r///jz/ztl/b////l/l/r/t/tvt/ltjl/+/v5wWWgWWWoYWYemWwWWWWmW",
  "mWgWeWeceWmeomWXWcQ006B56439AJIKLM"]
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
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 256)]

@[expose] def hint_bv_blast_ushr : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ushr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 256)]

@[expose] def hint_bv_blast_ashr : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ashr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 256)]

@[expose] def hint_bv_blast_mul : armIsa.Hints := _decH #[
  "YP5004500406193E041B30321004070816200435233P04040504133303330333033I030508133I08180305",
  "08133H0H3H0H033H0H3H0H033H0H3H0H033H0H3H0I030508133H0H3H0I08230432031304051T3332031304",
  "0E081B08C001S001056FS4R7FK96X25A1E6XK1007FS4R7FK9OE5A6X2177ZK10587FK9XC74RXBU6X2FS5A2E",
  "B8b120197FK9XC74RXBU6X2FS5AXKB1E9b1101A4RXBUK96X2FS7FXKBXPPXC75A1IAr8100A7FXKBK9XC74RX",
  "BU6X2FSXPP5A1IAw1100A7FXKBK9XC74RXBU6X2FSXPP5A1IAw1106A4RXBUK96X2FS7FXKBXPPXC75A0Ar800",
  "0A4RXBUK96X2FS7FXKBXPPXC75A1IAr8100A4RXBUK96X2FS7FXKBXPPXC75A1IAr8107C4RXBUK96X2FS7FXK",
  "BaVGXPPb0QXC75A1ECYf8109060980320J132320A20K192202R231102061A2202aF2301020M10YWWWWWdkW",
  "WXuWXvuWXvukkZpmyyWWWkWWykdZmWWkWyWWWdkWzWYY10aWaWWWWWWWXWWWeWWWWWWWWWWWYaWYWWWWWWWoWW",
  "WWYWWWWWWXX00YWYeWWWgWYWmWWbWWWWWWWWWWYnYWXeWWWWWgfWXXXXaWWYWgWW40ZtWWWuWW+yWm+ydtXzul",
  "kWeWdWaldpvuWWdWiWWWZtWiWWW00//v/vl///h/x+l//m//////////ujv/yd/////Xj/zzzyt//x/h//NcWc",
  "mWWWqWaXmWWlWWWWWWWWWWdocWZuWWWWW+oWYYYZeWWaWqWW8003B56439AJIKLM"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 256),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_clz : armIsa.Hints := _decH #[
  "Y140043004061705041C0202020I320C0I0I0I02320C0I0I0I02320C0I0I0I02330205081C000000023308",
  "1Q34203R040T02031004051C0202020F3310040A081S087001B001045694EH7CB5P135H1005CB69H74E5P1",
  "35I1005CB69H74E5P135I1056694EH7CBY8Q5P2AS6XH2017694EH7CBY8Q5PYES1A7XH1019694EH7CBY8Q5P",
  "YESYJRYLT1A9jH102060500L20A1920410aWWWdWWWWdWyWyWWZmZmZmZmWXWY10aYWWWWWXWWWeWWeWWWWWWW",
  "WWWWX00YXaWWXeWmXWaWWbWWWWWWWWWqgW40ZoWWWZmiWkeWnvXvXvXvWWWW00X/vyt/nzl+/z/p+dm/ululul",
  "u+dh/NcZeWkYmXWYWiXulWdmdmdmdXuqW8000B56439AJIKLM"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_into : armIsa.Hints := _decH #[
  "D70047704103200331J040J3908200100010479AK78T4B5R7E6F197ZL1010C03C0I70A80900J20410XWdWk",
  "kWoYY10YWWWWWXXX00XWaWWYWWW40ZmddWWWW00ly/t//x///NZWeWWaWWW8000856439AJI"]
@[expose] def ext_bv_blast_ite_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 112)]

@[expose] def hint_bv_blast_ite_slice : armIsa.Hints := _decH #[
  "46J046J04100100010A4A301362320348317020F112210220C11221022351040C12102233C02021222C30X",
  "WWYY1080aWW4000l/t//NeWW80070"]
@[expose] def ext_bv_blast_ite_slice : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 192),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_blast_sub_with_borrow : armIsa.Hints := _decH #[
  "L60047B04303A003020041H040H4H041H041H040708200100010468Q49JB7P6S5T2R76XP2050A0M70L80K0",
  "0I2051X42091020A1C20A1720J10eWWWWkWWyyWoYY10mWWWWWWWWXXX00fYaWemWWYWWW40dWWkkWWWW00Z//",
  "bxt/k///x///NwaeWnWWWaWWW8000B56439AJIKLM"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_udiv_umod : armIsa.Hints := _decH #[
  "Z6600463040623041304130413041905041J3J3J0M3J3J0M3J3J0M3J3H0J05081J3J3H0813040S61041H0H",
  "3H0305081H3M0M3M0M0H3M0M3M0M0H3M0M3M0M0H3M0M3M0J0H05081M3K0K3K0J081H04141J3M3M0H041R08",
  "040504123202320232023H020508123H08E001000109D4EGX2S7VPPB7A6GX395QHVLX0MF8X30Dah0000D4E",
  "GX27A6GMFX39PBS75QHVLX08X3VP1HDYeC100D4EGX27A6GMFX39PBS75QHVLX08X3VP1HDYeC106CHV4ELX0G",
  "X2YPX15QPB7AS7MFX398X30CYb0000H4EGX2YSSS7VPPB7A6GX39Z31Z3U5QHVLX0YPX18X3MF1RHXYc4101H4",
  "EGX2YSS7AZ3UX39S75QHVLX0YPX1PB8X3Z5RMFVP6G0HYaaC000H4EGX2YSSS7VPPB7A6GX39Z3U5QHVLX0YPX",
  "18X3Z5RMF1JHnc4100H4EGX2YSSS7VPPB7A6GX39Z3U5QHVLX0YPX18X3Z5RMF1JHnc4108I4EGX2YSSS7VPPB",
  "7A6GX39Z3U5QHVLX0YPX1MF8X3Z5RbCT0IXXc4000I7AZ3UX39S75QYSSHV4ELX0GX2YPX1PB8X3Z5RMFbCTVP",
  "6G1HIaaXH1148HV4ELX0GX2YPX1S7MF7A08a00009HV4ELX0GX2YPX1S7MF7AX391H9a01009HV4ELX0GX2YPX",
  "1S7MF7AX391H9a010D060380M20A134367300A23215233102341020913204132061320L1YH235192312YS2",
  "0I1X222760XWWWWWWyWXuykdWWWWWkyWWWZpmWZpmyyddXvuWWyW/mWddWWkkddZpnvuWeWWWWYY10eWaWWWWW",
  "WWXWeWWWmYWWWmWWWWWWWWWWWaWWWWYWWXWWWWWWWWWWWWWWWWXX00aWYmWWWWWrWmaWWaYXWWWgWWWWWWWWWW",
  "bWWYWYXWWWqWWWWWWWWWbYaemqWW40kWe+ldpmWWWWdiWWWXzuXXzulkZxm+yWmlWjmWZpmYddZpnvuyyWWWWW",
  "WWW00l/////p/ul////+b+lp//txy///X//////////q//x/xy//+Z/////////nxtk+t//NiWdmWWWWXwXmiW",
  "WeaZWWW+WWWWWWWWWWhWWaWaZWWXyWWWWWWWWWkaenXeWW8007B56439AJIKLM"]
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
  "N60047B04203F003E10041I040I30081I041I041I04170830010001046498TJB7Q6P5S2A76XQ2037498TJB",
  "7Q6P5SM71A7XQ1040A0I70M80L00K2051X320J1G2031720310XWWWWWZmWkkWoYY10XWWWXWWWWWWXXX00mae",
  "mmYaWWYWWW40fuWddWWWW00l+ltk+lxt//x///NXmenXmaeWWaWWW8000B56439AJIKLM"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 112),
   (("bv_mk_and", [i64, i32, i32], [i32]), 64),
   (("bv_aig_or", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_cpop_layer : armIsa.Hints := _decH #[
  "XQ5F07020E0E09100405050229390A0R0S042H0101010I03030H0805041I3J3J0J0I3J3J0J0I3J3J0J0I3J",
  "3J0H0I05081I3J3J0H080H0H0H1H0I08500100010594T87SAA7US9FTRDER92IB92201A4T87SAA7US9FTRDE",
  "R9X1B0A2001C4T87SAA7US9FTRDEX1BR9X51X831HCZW2100C4T87SAA7US9FTRDEX1BR9X51X831HCZW21010",
  "A0670980J00320I10XamWWWkyWWzukydkZtWWWWWYeaWY00YXWeWWaWWWWWWWWWWXWWWWaYWW00XWWaWWYmWWW",
  "WWWWWWqeWYWWWbe00aWdkWekydkZtXxmWXaWWWWWW80l/yl/p//ul////////+dd/x///rlVZmWiWWdmWWWWWW",
  "WWXuuWaWWWgm0000956439AJIK"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 208)]

@[expose] def hint_bv_blast_cpop : armIsa.Hints := _decH #[
  "YD40044004061906070F00000005051F10040112040M041J0J3232020508133303330333033H030508133H",
  "080I08054A0A0A0A0515123I3I020I3232020I3232020I323203020518123I3I030860B001B001098TEX1F",
  "674RCUDBRGI9084000A67X4MI95ATEX1F4RCUDBRG1IA9101B67X4MI95ATEX1F4RCUDBRGX6I0B9000C67X4M",
  "I95ATEX1FX6IX8J4RCUDBRG1HCa9100C67X4MI95ATEX1FX6IX8J4RCUDBRG1HCa91075DB4RRG67I91158100",
  "6674RCUDBRGI93EFA613436DB4RRG67I9YV113681006DB4RRG67I9YV113681006DB4RRG67I9YV113681080",
  "60600320J19231102041H232112301020A122212120910mluWWWzuWWkydkZtXxmWWWWWZmWdZnuyWWkyWWWW",
  "WYWY10mWWemWWWWWWWWWYWeXXWWmWWWWWWYWWWWWWWWWX00eWWaeWWWWWWWWWnWWemmWgWWWWWYmWWYeebWeqW",
  "40cuWWWkyWadkZtXxmzuWkWWWXuXZvy+kWediWWWWiWWW00d/////d//td////////+z//kkl/X/////wl//xl",
  "lr/Yt/NuWWeuWWWWWWWWXYWWnnmW+WWWWWbmWWammgWzeW8003756439AJ"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 288),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : armIsa.Hints := _decH #[
  "aM300000001F0F0F0T0707101001100110072R060606060606060606060606000E010101312104200E0101",
  "0131322104200E01010131322104200E010101100701010131232104512104513221045132210451322104",
  "51322104200701010131210440041F000000000E0E04360001010122330303070841041J113M0405041233",
  "030K023K0K0K023K0K0K023K0K0H0205081233030H08700100010N3cAAVRFT0300007cLE4BcAAVRFTN9cFF",
  "207702018cLE4BcAAVRFTN9cO7cFF10801033dC0VRFT0300006dC0VRFTN9dHJdNM1H6X01006dC0VRFTN9dH",
  "JdNM1H6X0107040I2041E203122051220A122061Z12051ZV20310XmXuWWyZmkXuWXwnXmWyWYWWnXncWZYky",
  "ifxnndkcazuupnncuWWcazmWupsWZYiWWWWWWmWaX10YWWeWWWWWWWWeWWWYWWWeWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWmWWWW00XWWbWWWWWWWbaWaWXWWWaaWaWaWWWeWWXWWWaWWWmWWYWWaWWWWWmW",
  "WWYWWWWeWWgrgrgWWWW00mYyWnkbutYyWWuWWmYkcWXiWWmYeXWciaWvmmZcYWiueXmmYfWmYWioWeXoeXWamW",
  "WWWWWWWaC0/y//m///////mt/t/y///tt/t/t///l//z///t//+///x//t////+////x////l//WWWWZ////VZ",
  "WWlWWWWWWWleWeWZWWWeeWeWeWWWmWWYWWWeWWXWWWaWWeWWWWXWWWWaWWWWmWW////yWWWW0000856439AJI"]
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
  "WWWWaC0lx//t//l/+//z//x///t///+////x////l/+WWWZ////VaWWeWWmWXWWYWWaWWWeWWWXWWWWaWWWWmW",
  "X///yWWWW000445643"]
@[expose] def ext_bv_eval_ops_shift_mul : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 208),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48)]

@[expose] def hint_bv_eval_ops_div_cpop : armIsa.Hints := _decH #[
  "X03000000012020001070710100110011007270606063122045132220451322204100100010C02051D2302",
  "02311223212233142221922137222052223B222052223B22200uptZYkyifuWmWaX10YWWWWW00YWWWeWWXWX",
  "gWWWW00eXpXWciaWuWWWWaC0lx///l//z/yZ////VaWWWmWWYWZyWWWW0004256"]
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
  "x///l//////uWWWWWZ////VYWWWeWWXWWWaWWWmWWWWWWd/////yWWWW000245643"]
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
  "52B04152908200100010226B47192110102061010aeY80YWe4000Xv/lNcWm80003564"]
@[expose] def ext_bv_eval_program : List (SigEntry × Nat) :=
  [(("bv_eval_node", [i64, i32], [.bool]), 528)]

@[expose] def hint_bv_init_workspace : armIsa.Hints := _decH #[
  "XP4C560Q0Q0F0J0J0J070101010T0T0D0I0C0P050P0Q0D0S0211050C0R03010C0T0S03020101050I211J9I",
  "240P0R0R1005212101190708020R0R5001000105GX429F7E4BGQX0PCHB0BGA7KJ5A69X3SQTSI1RGG100G9F",
  "7E4BGQX5RX0PCHB0BGA7KJ5A69X3SQTSI0G800364BXDTXESGQX5RX0P06800094BXDTXESGQX5RX0P9F7E5A2",
  "9798217080A8050032041220910206102301040C131C020M1Q42C12100uWWYorgraqWWWWWWWWWW00aWWWWW",
  "WWWWWWWWXaWWWWWW00YWWeWeWWWWWWWYWoXWoWWa10YWYeWYWWWWWWWaXWXWmWtkm00Z//v//l/l/////+/v+x",
  "zsf//tTcWWmWmWWWWWXWcXaYfsWWe2002B56439AJIKLM"]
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
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 160),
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
   (("bv_blast_clz", [i64, i32, i32], [i32]), 208),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 384),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 256),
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
