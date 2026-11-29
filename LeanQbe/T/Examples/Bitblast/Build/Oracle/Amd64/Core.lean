module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r13), (Reg64.rsi), (Reg64.r12), (Reg64.rdi), (Reg64.rbx), (Reg64.rbp), (Reg64.r15),
  (Reg64.r8), (Reg64.rcx), (Reg64.rdx), (Reg64.rax), (Reg64.r14), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr (Reg64.rax)), (.gpr (Reg64.rcx)), (.gpr (Reg64.rdx)), (.gpr (Reg64.rsi)),
  (.flag (CondCode.nz)), (.flag (CondCode.nc)), (.flag (CondCode.z)), (.flag (CondCode.c)),
  (.gpr (Reg64.rbp)), (.gpr (Reg64.rbx)), (.gpr (Reg64.r13)), (.gpr (Reg64.r12)),
  (.gpr (Reg64.r15)), (.gpr (Reg64.r14)), (.slot 0 .w64), (.gpr (Reg64.rdi)), (.gpr (Reg64.r9)),
  (.gpr (Reg64.r8)), (.slot 4 .w64), (.slot 7 .w64), (.slot 8 .w64), (.slot 3 .w64),
  (.slot 9 .w64), (.slot 10 .w64), (.slot 1 .w64), (.slot 2 .w64), (.slot 5 .w64),
  (.slot 6 .w64), (.flag (CondCode.a)), (.slot 11 .w64), (.slot 13 .w64), (.slot 12 .w64)]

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

@[expose] def _rLoc (cs : List Char) : Option (Loc x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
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

@[expose] def _rEntry (cs : List Char) : Entry x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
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

@[expose] def hint_bv_read_u32 : x64Isa.Hints := _decH #[
  "E4000110112021303010002000300000XaJ00000beW10///V00000"]
@[expose] def ext_bv_read_u32 : List (SigEntry × Nat) := []

@[expose] def hint_bv_count_atoms : x64Isa.Hints := _decH #[
  "H2410050106000523030310050107080907200180010325A4B2892120104001023000eWWWW20afWYf10aZW",
  "a00X/pb/xbT000044520"]
@[expose] def ext_bv_count_atoms : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate_node : x64Isa.Hints := _decH #[
  "aV580808131313181506060607070606070407060606070505050A0A0A13030318080C100205020005050A",
  "0A0A130303100500050A0A0C1507050A0A0C1705050A0A0800000C182C100206020005050A0A0803030C18",
  "2100060000050A0A0C1C170001000D0615050A0A0800000C182C17070800080D06150A0A0C1C1006000505",
  "0A0A0800000C182C1707060615030303170D0000040A01070107050A0A0A16400100010R01000104010001",
  "060100010X404061043263073283390202A120BA1200A2231A0205AV22707402A2A13200A3208AA22A1540",
  "5A2A13208AR22A18202A1205A0200A1208AA22A18202A1205AE205A52281A22A18202A1205A0200AO205A1",
  "208A622A18202A1205A0200AH22A1F2282000YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WaWW00efXWWeYfaWWgWWeYWoWWbWmaWmWWWqWWWWqWeWaWWYmWWWYrgrgrgqW00ZWaWiXWWWWWfWWXWXeWWamW",
  "gWYWWWoWWWWoWXWWmWaeWWYaeWWWWWWWW10k/lbz+/lvjt//Zt/lu+x//n+/t+/l/+dz//+c/hltt/u/t//uaW",
  "bWWWd/V000464520B6"]
@[expose] def ext_bv_validate_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate : x64Isa.Hints := _decH #[
  "R2607140007240446050B0A0A0C0A0D010101041615290703030315300100010A348QAJE030000648QAJEH",
  "DGBIC196010704041053A202A5202A020BA0206AF230AH22A00G0XYWmWWWWWW00mYYeWbWqf50eWWWcrmWWa",
  "00//t+lxxl/n+tbL000164520B6"]
@[expose] def ext_bv_validate : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_bv_hash_pair : x64Isa.Hints := _decH #[
  "B2F0F03030001000001000000000000050Z/V00000"]
@[expose] def ext_bv_hash_pair : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_init : x64Isa.Hints := _decH #[
  "DBG2H0H04050005A002051730074000000012JH7110201002JH7110201002JH7110201000cWWrgrmWWggL0",
  "YWemWWWWaeWW00XWaeWWWXYaWW00YWaWWWmmXWW00y/td///yxp//V00000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : x64Isa.Hints := _decH #[
  "XD5406060606060006070002191H05010501050F01010F1G13181022200607074600010202071900251505",
  "200220400100010A64BNHX2GX0FX43L9126X211084BNHX2GX0FX43L9X8IX682218d2211A4BNHX2GX0FX43L",
  "9X8IX68X92XA10Al200302023X9830731C3233311A34A2702C12322130cZXcWWXyWcXgWWbWWW30XWWXaWWW",
  "WWWWWW00geWmYWomWWXamXbgK0ZXWWmaWiWZWWuWWWWW00X//////fl+px+g///zs/WXgN00053452"]
@[expose] def ext_bv_mk_and : List (SigEntry × Nat) :=
  [(("bv_hash_pair", [i32, i32], [i32]), 0)]

@[expose] def hint_bv_aig_not : x64Isa.Hints := _decH #["11001020A3000000000300000"]
@[expose] def ext_bv_aig_not : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_or : x64Isa.Hints := _decH #["333021000000000000V00000"]
@[expose] def ext_bv_aig_or : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_aig_xor : x64Isa.Hints := _decH #[
  "44803021003060433193011221002291000000000dV0002245"]
@[expose] def ext_bv_aig_xor : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_aig_beq : x64Isa.Hints := _decH #["14000000000000700000"]
@[expose] def ext_bv_aig_beq : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 128)]

@[expose] def hint_bv_aig_ite : x64Isa.Hints := _decH #[
  "74606061003101010010001140204354318301122100232A00000L000d/+H000314"]
@[expose] def ext_bv_aig_ite : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_lits_mark : x64Isa.Hints := _decH #["12000010000000700000"]
@[expose] def ext_bv_lits_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_release : x64Isa.Hints := _decH #["145100000000030804000dN00000"]
@[expose] def ext_bv_lits_release : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_alloc : x64Isa.Hints := _decH #[
  "B441000110107030107030310010001000aJ000nW40YeW00X/+j/N00000"]
@[expose] def ext_bv_lits_alloc : List (SigEntry × Nat) := []

@[expose] def hint_bv_coi_mark : x64Isa.Hints := _decH #[
  "Y732061H06050410007001050711100703073A190C07103423010103030F14080F07073G3B08080G0G0F0D",
  "0B0F0B060D06060D080F0G080B080G0G0B4401030727280G0B07272727B000000024724FAH530490004AH7",
  "2534F10461004AH72534F1146105372AH4F0310015AH72X89X6AX9C105Q1116XC0AH72X89X6AX9C06XL001",
  "8AH72XC0X89X6AX9CXN3XL14F8GB8XM4077XC0X89X6AAHX9CZ437207ZL0028XC0X89X6AAHX9CZDB72ZCG08",
  "dL0017XC0X89X6AAHX9CZDB7207ZL0000XmiZWZWuWWWWWWWzuWYWuyWquWaWXgreWWH0maXWeWeYWWWWWWWWY",
  "eeWYWWWYYWaWWWWWW00eYWmaWaXYWWXfWWWXaaWXWaWXXWYmWWWXg40maXWXWeWWWWWWWiuWWWeWWWeWYWeWWX",
  "WW00/lx+/t/tzx//vW///ytt/z/t/zy/ul///yhN000064520B6"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : x64Isa.Hints := _decH #[
  "A170001010420020101042001000101021000210000aW00YWH000Zx+T00000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : x64Isa.Hints := _decH #["610090F0F1000000000000X00dV000014"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : x64Isa.Hints := _decH #[
  "K3006010F02020F03030304230F01010F02020204200100010117022310213043133010223102210000XWW",
  "WW00mWaW40ZWWu00X+//t/N00020"]
@[expose] def ext_bv_write_dec : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_lit : x64Isa.Hints := _decH #[
  "5340F130310101531F11100010402000d/R00000"]
@[expose] def ext_bv_write_lit : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_dimacs_hdr : x64Isa.Hints := _decH #[
  "38F101001C23090rA0000000l//V00010"]
@[expose] def ext_bv_write_dimacs_hdr : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_clause_end : x64Isa.Hints := _decH #["12F00020000000V00000"]
@[expose] def ext_bv_write_clause_end : List (SigEntry × Nat) := []

@[expose] def hint_bv_dimacs_write : x64Isa.Hints := _decH #[
  "bE26101C051106190B0B0510080748242A0B0B0A0A0114000107073H3001010H0H0F0F00000F060006060G",
  "01000H010G010H0H0G4F07030401010H0H0703070H05050211100000100000010B1B0A1B0B00310B0A0A01",
  "010703070307030505021000100B100B10000068074010081000051F0700070F1728242A0B0B0A0A001400",
  "010707303H0303000002020H0H02060H060601030G0003020300000H4102047B1A2B0A0GH80740A0001F07",
  "000709E00100010114D01000374DMJG9ACDI5K8L3BA87ZA30074DG9ACDIMJ8L5K432E87ZK4818G9ACDIMJ8",
  "L4D5KR833208cQ301D4DG9ACDIMJ8L5KR8QEP2X6AX4BO3401HGDdK40714D01000214D01000314D01000344",
  "Db1MbBN5K1F481008G9ACDI4Db1MbBN5K8L28F8c22119G9ACDI4Db1MbBN5K8LbE81F9k2101CG9ACDI4Db1M",
  "bBN5K8LbE8bFFbQAbOB4G30HCk240814D01000O020B3H634833A381323751230A322A4YE43693171435832",
  "A3230A5432830AM2318A43593212230AN230A2230A322A3B43A33950403A2A3622A4XV4319308C203A3837",
  "C36735A321F203A8223A022590begWYYqbfgXaWWWWWWWWWWWWWWZtWWeZZWWYYWWgmWWWWWWgmWWWWWWWWWWW",
  "WWdkWWmccWWaeK0aWWWWWWWWWWWWWWWfXWWeWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWoYWWmWWWW00YeWWWWWW",
  "WYWWWWWWXWWWbaWWWammWaXYemWaWWWWXeWWWWWWWWqWaWWWgeWWWfXWWeYYXY10XWWWWWWWWWWWWWWWWWWWWW",
  "WXpWWWXWWXWamWWWvamWWWWWuXpWWWWWWWWWWZcWWWYWWWWW00X///vl///////v//////z///aZ///o+//tzv",
  "k//p////zgt//////+rlq//+ed///bz//lxvzxT000B64520B6"]
@[expose] def ext_bv_dimacs_write : List (SigEntry × Nat) :=
  [(("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_bv_slice_ok : x64Isa.Hints := _decH #[
  "B4000270426030102000500200100010149062538004E0000ZWP0e00ab00mWW00y/trV00000"]
@[expose] def ext_bv_slice_ok : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_extract : x64Isa.Hints := _decH #[
  "XQ742426241G010204051H0H0703333H0H3H0H0H03070H3H3303330H0H03070H3H3303330H0H03070H3H33",
  "03330F030517130307033H3303330F07A001000102559886E7O4B05F0036MG59I0O2N1881F6X21006MG59I",
  "0O2N1881F6X21006MG59I0O2N1881F6X21027MG59I0O2N188RF07X20017MG59I0O2N188RF07X20017MG59I",
  "0O2N188RF07X20017MG59I0O2N188RF07X20037MG59I0O2N188Z8F07X20040605704102334318309K22810",
  "22900eWkkdWWWZpnuWkkdWXvuyWddZmWWfWiY30mWWWWaeWWWWWWWWWWWWWWWWWWWeWXXX00eWWWaYaWWWXWWW",
  "WaWWWWmWWWYXaYWmm40ddZnWYXvuyeddZnWyykaZpnumWWWWW00Z/d///txp///z////t///+////xytx++/N0",
  "0023452"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : x64Isa.Hints := _decH #[
  "XU744A0B030503241F0405041133330103313101033131010331310G0105071132320G070H0405133G3G03",
  "0G3333030G3333030G333301030517123333010770010001055L06APF598B05Q00066AL08BPF78591G6XL1",
  "0066AL08BPF78591G6XL1065L06APF59YLH115Q1005L06APF59YLH115Q1005L06APF59YLH115Q1010A0270",
  "580090410B30aWZtWWZtXxmzukyWWXxmWZtXxmzukyWWoWYY30YWWYaWWWWWWWWWXXWWWmWWWWWWWWWWaWWXX0",
  "0XWWXYWWWWWWWWWammWWgWWWWWWWWWYoaaWW40XxmXXxmzukydkWWWzuXXxmzukydkWWWXWW00X/y//zv/////",
  "////o+l//X/////////uhtp//N000054520B"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : x64Isa.Hints := _decH #[
  "C544418040A5F151B313F19072001A001044CA6DG85C194A102060B90610439200A0eWkyWlmfY30mWWWWYW",
  "X00eWWaWXYW40dkWcuWW00Z/d//t/zx/N000064520B6"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : x64Isa.Hints := _decH #[
  "H5404043464180002041F330F32540F3907400110010054B7A896C5D05U007A4BQPP0POO86C5DK1KE7A19A",
  "p010194BQPPOO86C5DKE7AS9109bG1040A0470080690B1023Q430A08A7432931AN22800YWdYWZpmXaeeim0",
  "0YWWWWWWWWaaWaI0XWaWWWWmeWWmY90ZmWXvuWWWWWW00/y/t///+tl/+/v5000364520B6"]
@[expose] def ext_bv_blast_bin_bitwise : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_and : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_and : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208)]

@[expose] def hint_bv_blast_or : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_or : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208)]

@[expose] def hint_bv_blast_xor : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_xor : List (SigEntry × Nat) :=
  [(("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208)]

@[expose] def hint_bv_full_adder_carry : x64Isa.Hints := _decH #[
  "6642424242400100100010302043363193013287232A0aen3000nY4000X/kzxN000314"]
@[expose] def ext_bv_full_adder_carry : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_add : x64Isa.Hints := _decH #[
  "G64641B042F3D0F3C242401310724180730010001046497EJBFL6P5O2A86XI2037497EJBFL6P5OM81A7XI1",
  "070204336308329311G233A2221142292C22839200A0XWWaXunddWfYY30mWmWWWWWWXX00eeeXYWWXYWW40a",
  "yWZpmWWW00l/dldzx//zx//N000464520B6"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_eq : x64Isa.Hints := _decH #[
  "B645B042F330F32242408072001A0010357E49GB6C5D2A85P203060690B104332308U200A0XWXYkkWoY30X",
  "WWWWWXX00oaWWYWW40ddWWW00l+ht//x//N000164520B6"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_ult : x64Isa.Hints := _decH #[
  "E645B044F432405303F1F33240907200100010357C48GB5D6E2A95P205060680B105332309I2290F2290B2",
  "00A0YWYkdWXddWoY30YWWWWWWWWXX00XaWWWgWWYWW40dZmWZZWWW00/yt///h//x//N000164520B6"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_get_lsb_d : x64Isa.Hints := _decH #[
  "56427100330100100010548321338303319222301429128332230022120XdaY3080m40ZmW00l/+/N00040"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : x64Isa.Hints := _decH #[
  "U50046F050F051H3G3G0H0G3H3H0H0G3H3H0H0G3H3H0F0H05171H3G3G0F074000000014719062531F4D100",
  "4719062531F4D1004719062531F4D1000ZtWWZtXxmzukyWX/10YWWYaWWWWWWWWWWmW80XWWXYWWWWWWWWWae",
  "W40XxmXXxmzukydkYWx00y//zv/////////pl/N00000"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : x64Isa.Hints := _decH #[
  "E64280A030503240404051303090730010001041ID0100025ID7A4B5C68195Q10208008059061023F20BA0",
  "aWWWWYWY30XWWfWWX00mYaqaW40XW00X/+lxstt/N000064520B6"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : x64Isa.Hints := _decH #[
  "XT6444061F0H030517023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G",
  "023G0G3G010G051717023G0G3G023G0G3G010790010001046IF59K3D0JH68116XM1006IF59K3D0JH68116X",
  "M1006IF59K3D0JH68116XM1017IF59K3D0JH68M107XM0017IF59K3D0JH68M107XM0017IF59K3D0JH68M107",
  "XM0017IF59K3D0JH68M107XM0037IF59K3D0JH68ZJ107XM0030605904102332308C22800eWddXvuWWZpmyy",
  "WyyddWddXvuXvukkWXXY30eWWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWX00aWWWWXYaWWWWWmWWWWaWWWWXWWWWW",
  "emgW40Zxm+yWYXzulkWlkZxmZxm+yW+ydtWWWW00Z/p////zxp////+/////t////z/////k/h/N00013452"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : x64Isa.Hints := _decH #[
  "XT6444061F030H0517023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G",
  "023G0G3G010G051717023G0G3G023G0G3G010790010001046IF59J3D0KH68116XM1006IF59J3D0KH68116X",
  "M1006IF59J3D0KH68116XM1017IF59J3D0KH68M107XM0017IF59J3D0KH68M107XM0017IF59J3D0KH68M107",
  "XM0017IF59J3D0KH68M107XM0037IF59J3D0KH68ZJ107XM0030605904102332308C22800eWddXvuWWZpmyy",
  "WyyddWddXvuXvukkWXXY30eWWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWX00aWWWWXYaWWWWWmWWWWaWWWWXWWWWW",
  "emgW40Zxm+yWYXzulkWlkZxmZxm+yW+ydtWWWW00Z/p////zxp////+/////t////z/////k/h/N00013452"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : x64Isa.Hints := _decH #[
  "XR6444061H0202380102051G0G0703333G0G3G0G0G03070G3G3303330G0G03070G3G3303330G0G03070G3G",
  "3303330F0G0517130307033G3303330F0790010001047IH59D0O8Q2P16B1F7YA1007IH59D0O8Q2P16B1F7Y",
  "A1007IH59D0O8Q2P16B1F7YA1018IH59D0O8Q2P16BSF08YA0018IH59D0O8Q2P16BSF08YA0018IH59D0O8Q2",
  "P16BSF08YA0018IH59D0O8Q2P16BSF08YA0038IH59D0O8Q2P16BZ9F08YA0030602904105332308I22800mW",
  "kkdWWWZpnuWkkdWXvuyWddZmWZnXY30mWWWWaeWWWWWWWWWWWWWWWWWWWWWWX00eWWWaYaWWWXWWWWaWWWWmWW",
  "WYXWWgW40ddZnWYXvuyeddZnWyykaZpnumXyWW00d/d///txp///z////t///+////xz//h/N00013452"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : x64Isa.Hints := _decH #[
  "X854441104002H02320502051G3303330G033G0G3G0G033G0G3G0G033G0G3G0F0G0517123303330F074001",
  "0001045C068G159LH1F5Q1005C068G159LH1F5Q1005C068G159LH1F5Q101060590410230XWZpmWXvukkZpm",
  "yyWXvmfY30YWWXYWWWWWWWWWWWmWYWX00XWWWnWWWWWWWWWWaeWXYW40XzuWm+ydtXzulkYWyuWW00ly//+y//",
  "////////pl/zx/N00003452"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : x64Isa.Hints := _decH #[
  "Y3640404346406061805340C000047070F0H070H0133040A000116070201013207010132050F0F32113F31",
  "240B070A1727040032240A04060000301B2124051A31240B07B0010001007496C9Q7B7K8J5807ZU009749R",
  "87K8JLD6C9Q1A7ZC102B49TMR8LDX3N9Q6C7K8JX1CUO1ABlG104K49TMR8LDXDHXDPXM1XMRX3N9QXL0XLI6C",
  "7K8JX1CX7AUOXI3XIL1BKuy+0100J49TMR8LDXDHXDPXMRX3N9QXLI6C7K8JX1CX7AUOXNBXI3XIL12Jidk010",
  "71LD010001849R87B7K8JLD6C9Q2A08cS2007LD6C49R8Z20Z2E9Q07Y20046LD6C49R8Z23Z2E10621016LD6",
  "C49R8Z2EZMO1B6210H0A3880280690510430435C377P20BAD239A2231A623AAF4327228423315436834A52",
  "29AS22A1723081228094272213722281230AX1231A0aWWnuWnnuWWpmWWWWnxnuXuXuWWXuWWXuaXWaeeim00",
  "mWWWWWWoWWYemWWWWWWmWmWWWWWeaeWWeWWaaWaI0fWWbWWWfXWXaeWfWWWWeWeWbWaWaYaWeafeWWmY90yWWu",
  "+WWXuWWWWWzu+W+W+WWWyXWWwWWWWWWWW00X//b//r///jz/ztl/b////l/l/r/t/tvt/ltjl/+/v5000B6452",
  "0B6"]
@[expose] def ext_bv_blast_shift_var : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_shl : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_shl : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ushr : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ushr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_ashr : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ashr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 272)]

@[expose] def hint_bv_blast_mul : x64Isa.Hints := _decH #[
  "YK646406193C041B303224080716340025213304040504113101310131013H010507113H0717010507113G",
  "0G3G0G013G0G3G0G013G0G3G0G013G0G3G0H010507113G0G3G0H073401220124051H313201240C071B07C0",
  "010001057FL4F4E7DK96K5A1C7Z81009F0FL4F4E7DK9OC5A6K189kG105A7DK9XC84F4EXBJ6KFLXFR5A2CBA",
  "o1201A7DK9XC84EXBJ6KFLXFR5AXKB1CAf1101C4F4EXBJK96KFL7DXKBXFRXPPXC85A1HCYoG100C7DXKBK9X",
  "C84F4EXBJ6KFLXFRXPP5A1HCZa1100C7DXKBK9XC84F4EXBJ6KFLXFRXPP5A1HCZa1106C4F4EXBJK96KFL7DX",
  "KBXPPXC8XFR5A0CYgG000C4F4EXBJK96KFL7DXKBXFRXPPXC85A1HCYoG100C4F4EXBJK96KFL7DXKBXFRXPPX",
  "C85A1HCYoG107E4F4EXBJK96KFL7DXKBaVQXPPb0IXC8XFR5A1CEeoG10R063030B800132389222304223032",
  "2300233A72298G2230A237A0205A02230122136236A0229852321a9235A12230522860234A022861223082",
  "213322A4523170227112230G22300YWWWWadkWXXnWXvuWXvukkZpmyyWWWkWWykdZmWWkWumWYdkWzXYY30aW",
  "aWWWWWWWXWWWeWWWWWWWWWWWYaWYWWWWWWWoWWWWYWWWWWWXX00YWYeWWWgWYWmWWbWWWWWWWWWWYnYWXeWWWW",
  "WgfWXXXXaWWYWgWW40ZtWWWuWW+yWm+ydtXzulkWeWdWaldpvuWWdWeWWWZtWiWWW00//v/vl///h/x+l//m//",
  "////////ujv/yd/////Xj/zzzyt//x/h//N000964520B6"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_clz : x64Isa.Hints := _decH #[
  "XU544406180504100202020030020H0H0H0030020H0H0H0030020H0H0H0031000507100202020031071002",
  "242033040102012405100202020D31240A071D077001B001045694CH85ICB11591005CB69H84C5I115I100",
  "5CB69H84C5I115I1057694CH8Y9LY8Q5ICB2AD7XH2018694CH8Y9LY8Q5ICBYED1A8XH101A694CH8Y9LY8Q5",
  "ICBYEPYJEYLO1AAvH10C04049063323415202AYI433935A0221442301222A514318233122836232B22281F",
  "22B20aWWYdWWaWdWuWyWWZmZmZmZmWXXY30aYWWWWWXWWWeWWeWWWWWWWWWWWX00YXaWWXeWmXWaWWbWWWWWWW",
  "WWqgW40ZmWWWZmeWkWWnuXuXuXuWWWW00X/vyt//zl+/z/p//m//l/l/l/+dh/N000664520B6"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_into : x64Isa.Hints := _decH #[
  "B84780410320031240F3907200100010479AK88O4B5E7C6D197ZL1030800C0680B902334317301X222710X",
  "WdYkkWoYY30YWWWWWXXX00XWaWWYWWW40ZmddWWWW00ly/t//x///N000264520B6"]
@[expose] def ext_bv_blast_ite_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_slice : x64Isa.Hints := _decH #[
  "2747410010001084A30336132934831722230422302235A122301233A0208A222A30XWYYY3080aWW4000l/",
  "t//N00070"]
@[expose] def ext_bv_blast_ite_slice : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 208),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_blast_sub_with_borrow : x64Isa.Hints := _decH #[
  "F747B04303A003F34240F5424240807200100010468I49JB7L6P5O2E86XP20A0204338347338329311K41A",
  "130A0221142292520BA0206A622835206AF230A0eWWnYkaeyyWoYY30mWWWWWWWWXXX00fYaWemWWYWWW40dW",
  "WkkWWWW00Z//bxt/k///x///N000564520B6"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_udiv_umod : x64Isa.Hints := _decH #[
  "Z0747406342424241905041H3H3H003H3H003H3H003H3G0H05071F3F3G07240G012223041F0F3F0F050S1G",
  "3H0H3H030G33033H030G33033H030G33033H000G05071H3G0G3G000724141H32320G041F07040504113101",
  "310131013G010507113G07E001000109D4CGMS8VLPB7A6QX395IHNLTMD8U0Dah0000D4CGM7AMDS86QX39PB",
  "5IHNLT8UVL1GDYf4100D4CGM7AMDS86QX39PB5IHNLT8UVL1GDYf4106CHN4CLTGMYPV5IPB7AS8MDX398U0CY",
  "b0000L4CGMYSGYSPS8VLPB7A6QX39Z33Z3JYT1YTR5IHNLTYPV8UZ0KMD1FLemiC101J4CGMYSP7AZ3JX39YTR",
  "5IHNLTYPVPB8UZ5EZ0KMDS8VL6Q0JeaaC000J4CGMYSPS8VLPB7A6QX39Z3JYTR5IHNLTYPV8UZ5EZ0KMD10JX",
  "Yc4100J4CGMYSPS8VLPB7A6QX39Z3JYTR5IHNLTYPV8UZ5EZ0KMD10JXYc4108K4CGMYSPS8VLPB7A6QX39Z3J",
  "YTR5IHNLTYPVMD8UZ5EZ0KbC30KYYc4000K7AZ3JX39YTR5IYSPHN4CLTGMYPVPB8UZ5EZ0KbC3MDS8VL6Q1GK",
  "maXH1148HN4CLTGMYPVS8MD7A08a00009HN4CLTGMYPVS8MD7AX391G9a01009HN4CLTGMYPVS8MD7AX391G9a",
  "010H04008063363D7359341A239A523AA023BA020BA3202A3205A5233AYF23CA9837138936832C22303YP2",
  "01A223115221102211G22880XWWWWWWyWXuykdWWWWWkyWXWZpmWZpmyyddXvuWWyWxXWddWWkkddZpnvuWfYa",
  "eYYY30eWaWWWWWWWXWeWWWmYWWWmWWWWWWWWWWWaWWWWYWWXWWWWWWWWWWWWWWWWXX00aWYmWWWWWrWmaWWaYX",
  "WWWgWWWWWWWWWWbWWYWYXWWWqWWWWWWWWWbYaemqWW40kWe+ldpmWWWWdiWWWXzuXXzulkZxm+yWmlWfWWZpmY",
  "ddZpnvuyyWWWWWWWW00l/////p/ul////+b+lp//txy///X//////////q//x/xy//+Z/////////nxtk+t//N",
  "000E64520B6"]
@[expose] def ext_bv_blast_udiv_umod : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 224),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 208),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_udiv : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_udiv : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 400)]

@[expose] def hint_bv_blast_umod : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_umod : List (SigEntry × Nat) :=
  [(("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 400)]

@[expose] def hint_bv_blast_add_into : x64Isa.Hints := _decH #[
  "H747B04203D003C24240F3007242424180730010001046498OJB7I6L5P2A86XQ2037498OJB7I6L5PM81A7X",
  "Q1090204338317348339321K2212422935201A22301322849200A7200A0XWWYaeZnYkkWoYY30XWWWXWWWWW",
  "WXXX00maemmYaWWYWWW40fuWddWWWW00l+ltk+lxt//x///N000564520B6"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_cpop_layer : x64Isa.Hints := _decH #[
  "XP5D08020C0C092405050229390A0200042H0303030001010H0705041H3G3G0G0H3G3G0G0H3G3G0G0H3G3G",
  "000H05071H3G3G00070H0H0H1H00075001000105B4F4O88SAA8UP9DT2TEDCR920BB4201C4F4O88SAA8UP9D",
  "T2TEDCR9X1B0C4001E4F4O88SAA8UP9DT2TEDCX1BR9X53X8110E4100E4F4O88SAA8UP9DT2TEDCX1BR9X53X",
  "8110E41070A3130570B8029001H22315223122231223093232AYS42312900XamWWWkyWWzukydkZtWWWWWYe",
  "aWc00YXWeWWaWWWWWWWWWWXWWWWaYWW00XWWaWWYmWWWWWWWWWqeWYWWWbe00aWdkWekydkZtXxmWXaWWWWWW8",
  "0l/yl/p//ul////////+dd/x///rlV000364520B6"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224)]

@[expose] def hint_bv_blast_cpop : x64Isa.Hints := _decH #[
  "YA5454061906080D00000005051D2403240D0411013H3H0H050S1H3H0H3H0H3H0H3G0H05071H3G07020705",
  "4A0A0A0A0515123H3H020H3232020H3232020H323201020517123H3H01070B50B001B001099TCX10684F4E",
  "CPDBROI9094000B68X4DI95ATCX104F4ECPDBRO12B9101C68X4DI95ATCX104F4ECPDBROX620C9000D68X4D",
  "I95ATCX10X62X814F4ECPDBRO1GDa9100D68X4DI95ATCX10X62X814F4ECPDBRO1GDa91075DB4ERO68I9135",
  "81007684F4ECPDBROI93CDA713038DB4F4ERARO68I9YV3118X01008DB4F4ERARO68I9YV3118X01008DB4F4",
  "ERARO68I9YV3118X010E06303059001622302232A0202A02230G233A1231A0206A02230122A322230YP223",
  "022230022300mlmWWWzuWWkydkZtXxmWWWWWZmWdZnuyWWkyWaaWWYYY30mWWemWWWWWWWWWYWeXXWWmWWWWWW",
  "YWWWWWWWWWX00eWWaeWWWWWWWWWnWWemmWgWWWWWYmWWYeebWeqW40cuWWWkyWadkZtXxmzuWcWWWXuXZvy+kW",
  "ediWWWWaWWW00d/////d//td////////+z//kkl/X/////wl//xllr/Yt/N000464520B6"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 304),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : x64Isa.Hints := _decH #[
  "aM300000001D0D0D0308081F1F031F031F08280606060606060606060606060F0C030D0D33342F0C030D0D",
  "330222342F0C030D0D330222342F0C0303031F09030D0D3321342C23342C230122342C230122342C230122",
  "342C230122342F0A030D0D3334541D000000000C0C04360F030303213202020807541G110C22040504113H",
  "0H0H013H0H0H013H0H0H013H0H0F010507113H0H0F07700100010N3cAAV8FO0300007cLC4BcAAVEFON9cFD",
  "208702018cLC4BcAAVEFON9cO8cFD10801033dC0V8FO0300006dC0V8FON9dHGdN21F6X01006dC0V8FON9dH",
  "GdN21F6X010V02023D23110200A2204A2206AX2232A0209A922117232A0208A222A2A22117232A0208A222",
  "A2A22117232A0200A022A2H2211D2211H2211H2211H2211H2211I22113200AE2305L225032211YF22110Xm",
  "XuWWyZmkXuWXopXmWyWYWWpXpcWZciuivpXpcicivmvpXpcuWWcivmWvpcWZciWWWWWWmWaX10YWWeWWWWWWWW",
  "eWWWYWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWW00XWWbWWWWWWWbaWaWXWWWaaW",
  "aWaWWWeWWXWWWaWWWmWWYWWaWWWWWmWWWYWWWWeWWgrgrgWWWW00mYyWnkbutYyWWuWWmWkaWXiWWmYeXWciaW",
  "vmmZcYWiueXmmYfWmYWioWeXoeXWamWWWWWWWWaC0/y//m///////mt/t/y///tt/t/t///l//z///t//+///x",
  "//t////+////x////l//WWWWZ////V000364520B6"]
@[expose] def ext_bv_eval_ops_core : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 240),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_append", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_blast_not", [i64, i32, i32], [i32]), 64),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_extract", [i64, i32, i32, i32, i32], [i32]), 48),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_eval_ops_shift_mul : x64Isa.Hints := _decH #[
  "YI300000001C0C0C0A08081F1F031F031F0828060606060606060606060D230122342F0B0303031D232134",
  "2F0B0303031D2321342F0B0303031D2321342F0D03030333342D23342D23342D23342D23342D2334100100",
  "010604001043E202A4230A020BAZL231A0209A0vpXpcZciciuivmvpWXpcuWcixWWvpiWZciuWWWWmWaX1000",
  "YWWaWWeWWmWXWWYWWWaWWWWmWWWYWWWWeWWrgrgWWWW00eXmmZXWcYWiaWueXaWmYimYWfoWeXceXWciWWWWWW",
  "WaC0lx//t//l/+//z//x///t///+////x////l/+WWWZ////V000264520B6"]
@[expose] def ext_bv_eval_ops_shift_mul : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 400),
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 288),
   (("bv_blast_replicate", [i64, i32, i32, i32], [i32]), 64),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 240),
   (("bv_blast_reverse", [i64, i32, i32], [i32]), 32),
   (("bv_blast_ashrc", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotr", [i64, i32, i32, i32], [i32]), 48),
   (("bv_blast_rotl", [i64, i32, i32, i32], [i32]), 48)]

@[expose] def hint_bv_eval_ops_div_cpop : x64Isa.Hints := _decH #[
  "X2300000001101000B08081F1F031F031F0828060606012334212300223421230022341001000107040210",
  "43E200A4230A2231A922A1D2281H22810vpcZciuivmWmWaX10YWWWWW00YWWWeWWXWXgWWWW00eXpXWciaWuW",
  "WWWaC0lx///l//z/yZ////V000244520"]
@[expose] def ext_bv_eval_ops_div_cpop : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 400),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 416)]

@[expose] def hint_bv_eval_node : x64Isa.Hints := _decH #[
  "Y0300000001101000B08081F1F031F031F082806060606060606070606060606060606AD2301220021342D",
  "230022342D230022342D230022342D230022344D2F3D100100010904021043E200A220BA4230AXQ2280L22",
  "A0H22A0H22A0H22A00cZiivpXpcicivmvpcZcivmWWWWWWWWWWmWaX10aWWWW00XWWWaWWWmWWYWWWeWWWWWWY",
  "rgrgrgWWWW00YXqaWvmmZcYWiueXpXWciuWWWWWWWWWWWWWaC0Z///z///t//+///x///l//////uWWWWWZ///",
  "/V000154520B"]
@[expose] def ext_bv_eval_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 352),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_eval_program : x64Isa.Hints := _decH #[
  "52B04152907200100010226B48192110102053010aeY80YWe4000Xv/lN00003452"]
@[expose] def ext_bv_eval_program : List (SigEntry × Nat) :=
  [(("bv_eval_node", [i64, i32], [.bool]), 544)]

@[expose] def hint_bv_init_workspace : x64Isa.Hints := _decH #[
  "XP475600000D000000010101010808050H0701050101050F0311050709030107080F0F020303050H23109H",
  "2402090910052323031908070209095001000105HX439D7C4BGIX0LCKBJAGARK05A626QX3FQ8SH19H0100H",
  "9D7C4BGIX59X0LCKBJAGARK05A626QX3FQ8SH0H000364BXD8XEPGIX59X0L06000094BXDOXEPGIX5EX0L9D7",
  "C5A2989021H08359068001023220BA0436A0CA0237A0238A5234A222C6522957433821422283H2323R22A7",
  "122A892293A4315304B4251240122930uWWYorgraqWWWWWWWWWW00aWWWWWWWWWWWWWXaWWWWWW00YWWeWeWW",
  "WWWWWYWoXWoWWa10YWYeWYWWWWWWWaXWXWmWtkm00Z//v//l/l/////+/v+xzsf//tT000964520B6"]
@[expose] def ext_bv_init_workspace : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_bv_read_u32, hint_bv_count_atoms,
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
   (("bv_eval_program", [i64], [.bool]), 576),
   (("bv_eval_node", [i64, i32], [.bool]), 544),
   (("bv_eval_ops_div_cpop", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_shift_mul", [i64, i32], [.bool]), 480),
   (("bv_eval_ops_core", [i64, i32], [.bool]), 352),
   (("bv_blast_cpop", [i64, i32, i32], [i32]), 400),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 304),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224),
   (("bv_blast_umod", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv", [i64, i32, i32, i32], [i32]), 416),
   (("bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32]), 400),
   (("bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32]), 224),
   (("bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32]), 272),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 208),
   (("bv_blast_clz", [i64, i32, i32], [i32]), 240),
   (("bv_blast_mul", [i64, i32, i32, i32], [i32]), 400),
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
   (("bv_blast_ult", [i64, i32, i32, i32], [i32]), 240),
   (("bv_blast_eq", [i64, i32, i32, i32], [i32]), 208),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176),
   (("bv_blast_xor", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_or", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_and", [i64, i32, i32, i32], [i32]), 224),
   (("bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32]), 208),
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
   (("bv_coi_mark", [i64, i32], []), 56),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_init", [i64, i64, i32, i64, i32, i32], []), 0),
   (("bv_hash_pair", [i32, i32], [i32]), 0),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_read_u32", [i64, i64], [i32]), 0)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core
