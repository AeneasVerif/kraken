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
  (.gpr (Reg64.r8)), (.slot 4 .w64), (.slot 7 .w64), (.slot 1 .w64), (.slot 8 .w64),
  (.slot 9 .w64), (.slot 10 .w64), (.slot 2 .w64), (.slot 3 .w64), (.slot 11 .w64),
  (.slot 5 .w64), (.slot 6 .w64), (.slot 12 .w64), (.slot 14 .w64), (.slot 13 .w64)]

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
  "208A622A18202A1205A0200AH22A1F2292000YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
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
  "bK261810051B061A0C0C05100F074F240F07210C0C01010H14090H07073G3H09090G0G0H0H0H0H0H060H06",
  "060H090H0G090H090G0G0H490703040H0H0G0G070H070G050502111H0H00100000010C1C011C0C00073G0C",
  "0F0F01010703070307030505021100100C100C100000077010001801051F0701070F1729240907200C0C00",
  "00001400010707303H0303000002020H0H02060H060601030G0003020300000H4102047C1329070C0G00G9",
  "0740A0001F07000709C00100010114D01000374DMJGAAK5L88DB3C9M7XQ3007GAAKMJ884DDB5L4320F7YE4",
  "83E4DGAAKMJ88DB5LQ0P2X81X8EX6CO3RF4HG9IEeYS40714D01000314D01000314D01000344Db0MbAN5L1F",
  "481008GAAK4Db0MbAN5L88DB29F8Z2213CGAAK4Db0MbAN5L88DBbD9bEFbREbPC4G30HCh240914D01000XI0",
  "20B3H431A38112281123730239A9239A82308341703474417034724170347C233714347273123572233762",
  "347043572741436C2C30234712347142733472234702334H636933C32A1435834A0207A122A20232A54348",
  "32A122806239AC223314303284C835934133832A0208A022A20232AB239AC230AF43A339A0203AK230A522",
  "10XF4339328C203A6235A0837A30C367341F203A5203A1223A022A90rXeWegmrbeamWWWWWWWWWWWWWWXxmW",
  "aXmZWWYYWgmWWWWWWXgWWWWWWWWWWWWWWZtWWeZWcWWaeK0mWWWXWWWWWWWWWWWammWYWWWWWWWWmWWWWWWWYW",
  "WWWWWWWWWWWWWWfXWWaWWWWW00fWWWWWWWWeWWWWmWWmWWYoWWWYeeWXaXYemWWWeWWbWWWWXWWWWgWYWWWbaW",
  "WWammWYeYYXY10aWWWWWWWWWWWWWWWWWWWWWWWvmWWWmWWXWamWWZaoWWWWWWiWvmWWWWWWWWWXpWWWXWWWWWW",
  "00d///b////////d///+l/+///oX///vll/ytzvk////l//rg///z////gtwl//aZ///o+//vlxvzxT000C645",
  "20B6"]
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
  "XQ741426241G010204051H0H0703333H0H3H0H0H03070H3H3303330H0H03070H3H3303330H0H03070H3H33",
  "03330F030517130307033H3303330F07A001000102559886E7K4B05F0036LG59H0N2M1881F6X21006LG59H",
  "0N2M1881F6X21006LG59H0N2M1881F6X21027LG59H0N2M188QF07X20017LG59H0N2M188QF07X20017LG59H",
  "0N2M188QF07X20017LG59H0N2M188QF07X20037LG59H0N2M188Z7F07X20040605704102334318309J22810",
  "22900ddZmWWXvuyWddZmWyykWZpnuWWamcW30eWWWWYaWWWWWWWWWWWWWWWWWWWaWWmn00aWWWYXYWWWWmWWWY",
  "WWWWeWWWXWoXWee40ZpnumXWyykaZpnumkkdYXvuyeWWWWW00/p///xzv///+////x////l///z+hz/llN0002",
  "3452"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : x64Isa.Hints := _decH #[
  "XU742A0B030503241F0405041133330103313101033131010331310G0105071132320G070H0405133G3G03",
  "0G3333030G3333030G333301030517123333010770010001055J06ANF598B05Q00066AJ08BNF78591G6XL1",
  "0066AJ08BNF78591G6XL1065J06ANF59YJH115Q1005J06ANF59YJH115Q1005J06ANF59YJH115Q1010A0270",
  "580090410B30zuWWzukydkZtWWWkyWWzukydkZtWWamWW30mWWnWWWWWWWWWWeeWWaWWWWWWWWWWXWWWn00eWW",
  "emWWWWWWWWXaaWWYmWWWWWWWWWqnXWW40kyWekydkZtXxmWWdkWekydkZtXxmWWWeW00d/d//kl////////ytp",
  "//ul////////+Yzy//N000054520B"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : x64Isa.Hints := _decH #[
  "C543418040A5F151B313F19072001A001044BA6DF85C194A102060B90610438200A0dkWduam30eWWWWXWX0",
  "0aWWYWWnW40ZtWZiWW00/p//x/+z/N000064520B6"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : x64Isa.Hints := _decH #[
  "H5404043444180002041F330F32540F3907400110010054B7A896C5D05U007A4BOON0NKM86C5DI1IE7A19A",
  "p010194BOONKM86C5DIE7AQ9109bG1040A0470080690B1023O430A08A7432931AN22800XumWyyWfWWim00m",
  "WWWWWWWYaWaI0eXWWWWaYWWmY90yWWkkWWWWWW00Z/dz////rx/+/v5000364520B6"]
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
  "G64441B042F3D0F3C242401310724190730010001046487EHBDP6O5K2A96XI2038487EHBD2DP6O5KK91A8Z",
  "21070205336308329311E233A2221142292C22939200A0XWkafvuYeW30aWWWWWWWWWn00YYYWemWWemW40Xd",
  "WWyyWWW00X/vxv/k///k//N000464520B6"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_eq : x64Isa.Hints := _decH #[
  "B643B042F330F32242408072001A0010357E49EB6C5D2A85P203060690B104332308S200A0eppmaW30eWWW",
  "WWn00anWWWmW40XvuWW00X/oz//+//N000164520B6"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_ult : x64Isa.Hints := _decH #[
  "E643B044F432405303F1F33240907200100010357C48EB5D6E2A95P205060680B105332309G2290F2290B2",
  "00A0pnuWfvuaW30mWWWWWWWWn00fWWWYmWWmW40XuyWWuuWW00Z/b///w//+//N000164520B6"]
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
  "E64180A030503240404051303090730010001041HD0100025HD7A4B5C68195Q10208008059061023E20BA0",
  "XWW30mWamWX00eXYgYW40m00l/dzxhx/N000064520B6"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : x64Isa.Hints := _decH #[
  "XT6434061F0H030517023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G",
  "023G0G3G010G051717023G0G3G023G0G3G010790010001046HF59J3C0IH68116XM1006HF59J3C0IH68116X",
  "M1006HF59J3C0IH68116XM1017HF59J3C0IH68L107XM0017HF59J3C0IH68L107XM0017HF59J3C0IH68L107",
  "XM0017HF59J3C0IH68L107XM0037HF59J3C0IH68ZI107XM0030605904102332308B22800ZpmyyWWXvukkWk",
  "kZpmZpmyyWyyddWWmm30aWWWWWYaWWWWWWWWWWWWWWWWWWWWWWWWX00YWWWWWnYWWWWWeWWWWYWWWWWmWWWWae",
  "bW40XzulkWXW+ydtWdtXzuXzulkWlkZxmWWW00/v////+zv/////l////x////+/////tlr/N00013452"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : x64Isa.Hints := _decH #[
  "XT6434061F030H0517023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G023G0G3G0G07023G0G3G",
  "023G0G3G010G051717023G0G3G023G0G3G010790010001046HF59I3C0JH68116XM1006HF59I3C0JH68116X",
  "M1006HF59I3C0JH68116XM1017HF59I3C0JH68L107XM0017HF59I3C0JH68L107XM0017HF59I3C0JH68L107",
  "XM0017HF59I3C0JH68L107XM0037HF59I3C0JH68ZI107XM0030605904102332308B22800ZpmyyWWXvukkWk",
  "kZpmZpmyyWyyddWWmm30aWWWWWYaWWWWWWWWWWWWWWWWWWWWWWWWX00YWWWWWnYWWWWWeWWWWYWWWWWmWWWWae",
  "bW40XzulkWXW+ydtWdtXzuXzulkWlkZxmWWW00/v////+zv/////l////x////+/////tlr/N00013452"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : x64Isa.Hints := _decH #[
  "XR6434061H0202380102051G0G0703333G0G3G0G0G03070G3G3303330G0G03070G3G3303330G0G03070G3G",
  "3303330F0G0517130307033G3303330F0790010001047HH59C0N8P2O16B1F7YA1007HH59C0N8P2O16B1F7Y",
  "A1007HH59C0N8P2O16B1F7YA1018HH59C0N8P2O16BRF08YA0018HH59C0N8P2O16BRF08YA0018HH59C0N8P2",
  "O16BRF08YA0018HH59C0N8P2O16BRF08YA0038HH59C0N8P2O16BZ8F08YA0030602904105332308H22800dd",
  "ZmWWXvuyWddZmWyykWZpnuWXumm30eWWWWYaWWWWWWWWWWWWWWWWWWWWWWX00aWWWYXYWWWWmWWWYWWWWeWWWX",
  "WmWbW40ZpnumXWyykaZpnumkkdYXvuyeW+WW00X/p///xzv///+////x////l///z+//r/N00013452"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : x64Isa.Hints := _decH #[
  "X754341104002H023205051G3303330G033G0G3G0G033G0G3G0G033G0G3G0F0G0517123303330F07400100",
  "01045B068F159KH1F5Q1005B068F159KH1F5Q1005B068F159KH1F5Q101060590410230yyWWkkZpmyyddWWy",
  "uam30mWWemWWWWWWWWWWeWXWX00eWWaeWWWWWWWWWXaWWnW40lkWadtXzulkZxmWkiWW00X/d//td/////////",
  "zt/+z/N00003452"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : x64Isa.Hints := _decH #[
  "Y36404043444060618093401000032042C0F3304000217020F0F32070F0F32050F0F321D3F312409070907",
  "07090C07172232240907041406000030192124051931240D07C00100010084B8L9N626K597D7J08dU0098P",
  "8JA6K9N8L4B7D7J198cS102E4BRMP8JAX1QX5P9N616K7D7J8LVKSO2C9EZ+G202E4BRMP8JAX1QX5P9N6K7D7",
  "J8LVKSOX890EX+G001I4BRMP8JAX9CXGIX1QXHRX5P9N6K7J8LVKX8SSOXE3XEE19Icdp0100J4BRMP8JAX9CX",
  "GIX1QXHRX5P9N6K7J8LVKX8SSOXI9XE3XEE12Jidp010A1JA0100015JA6K4BP89N1C5I1009P8JA6K9N8C8L4",
  "B7D7J2909jS2045JA6K4BP8ZDC10521016JA6K4BP8ZDCZME1D6210F083780B8041023063AC387319N200AD",
  "239A322810232A963393BA318923014635934A364422ABS22A2H22B702210XG2281A230A0nuWnnuWWWfuWW",
  "WWWWnxnuXuXuWWdWWkXWeXWWim00mWWWWWWYYeWWmaYaWmWWWWmWmWWXWWWWWYWWYaWaI0fWWbWWWfXamWeYXY",
  "WfWWWWeWeWaWmWXWYWYgWWmY90yWWu+WWWWyWWmWWWWzu+W+W+WWZmWcmWWWWWWW00//b//r///jzo//lxyv/b",
  "////l/l/t+//z/x/xh/+/v5000C64520B6"]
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
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288)]

@[expose] def hint_bv_blast_ushr : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ushr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288)]

@[expose] def hint_bv_blast_ashr : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_bv_blast_ashr : List (SigEntry × Nat) :=
  [(("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288)]

@[expose] def hint_bv_blast_mul : x64Isa.Hints := _decH #[
  "YJ644406193C041B303224080716340025213304040504113101310131013H010507113H07110G05113G0G",
  "3G0G013G0G3G0G013G0G3G0G013G0G3G0H010507113G0G3G0H073401220124051H313201240C071B07C001",
  "0001057DP4F4E7DI96L5A1C7Z81009D0DP4F4E7DI9MC5A6L189kG105A7DI9XA84F4EX9J6LDPXDS5A2CBAo1",
  "201B7DI9XA84F4EX9J6LDPXDS5AXIB1CBo1101C4F4EX9JI96LDP7DXIBXDSXNOXA85A1HCYoG100C7DXIBI9X",
  "A84F4EX9J6LDPXDSXNO5A1HCZa1100C7DXIBI9XA84F4EX9J6LDPXDSXNO5A1HCZa1106C4F4EX9JI96LDP7DX",
  "IBXNOXA8XDS5A0CYgG000C4F4EX9JI96LDP7DXIBXDSXNOXA85A1HCYoG100C4F4EX9JI96LDP7DXIBXDSXNOX",
  "A85A1HCYoG107E4F4EX9JI96LDP7DXIBaSRXNOaTIXA8XDS5A1CEeoG10S063030B800132389122303223032",
  "230822981233AE2230A237A0205A02230122136236A0229882321a5235A12230522160234A022861223042",
  "23032213322A4523170227112230522300mzuWacaWddWWddXvukkZpmWWZmWdZnuyWWZmcaWWnxmdeeW30mWm",
  "WWWYWWWaWWXWWWWWWWWWWWWnWWmWWWWWWamWWWWmWWWWWWn00eWfWWWXeWeYWWWqWWWWWWWWWWaWmWgWWWWWYo",
  "eWeeefWWWmYmW40kyWWZWWZxmYZxm+ydtXzuYWXuXZvy+kWWXuYWWWWzuZWWW00X//d/b///zl/lv//+Z/////",
  "/////p+l/X/////uhl/lllb//+/w//N000964520B6"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_clz : x64Isa.Hints := _decH #[
  "XU543406180504100202020030020H0H0H0030020H0H0H0030020H0H0H0031000507100202020031071002",
  "230420330401020124100202020D31240A071D077001B0010454CG85IBB69115K1005BB69G84C5I115I100",
  "5BB69G84C5I115I1058YBS4CG8Y8PY7R5IBB692AD8bG2019YBS4CG8Y8PY7R5IBB69YED1A9bG101BYBS4CG8",
  "Y8PY7R5IBB69YEOYJEYLK1ABXrG10C04049063323414202AYJ636133935A0221442301222A514318233122",
  "835232B22281F22B20XZmWaWdWiWkWWXuXuXuXuWWmm30YXWWWWWXWWWaWWaWWWWWWWWWWWX00XWoWWWeWmXWY",
  "WWYmWWWWWWWWgbW40XuWWWZmaWdWWeyWyWyWyWWWW00ly+h///l+/z/v//ul/t/t/t//Zr/N000764520B6"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_into : x64Isa.Hints := _decH #[
  "B84480410320031240F3907200100010479AH88K4B5E7C6D197ZL1030800C0680B902334317301V22710yf",
  "vuYWW30eWWWWWen00aWmWWeWW40kWyyWWW00/p+///l//N000264520B6"]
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
  "F744B04303A003F34240F5424240807200100010468I49GB7P6O5K2E86XP20A0204338347338329311H41A",
  "130A0221142292520BA0206A622835206AF230A0YafunZpmYWW30YWWWWWWWWWen00XaemXYWWWeWW40yWXvu",
  "WWW00d/ytk/zx///l//N000564520B6"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_udiv_umod : x64Isa.Hints := _decH #[
  "YV745406342424241905041H3H3H003H3H003H3H003H3G0H05071F3F3G07240G0122230F041F0F3F051G3H",
  "0H3H030G33033H030G33033H030G33033H000G05071H3G0G3G000724141H32320G041F0704050411310131",
  "0131013G010507113G07E001000109D4CENQ8TPNB7A6RX195IFQJTKD8U0Dah0000D4CEN7AKDQ86RX19NB5I",
  "FQJT8UTP1GDYf4100D4CEN7AKDQ86RX19NB5IFQJT8UTP1GDYf4106CFQ4CJTENYNV5INB7AQ8KDX198U0CYb0",
  "000N4CENYQGYQOQ8TPNB7A6RX19Z2FZ2LZ13Z1JYR1YRS5IFQJTYNV8UYUMKD10NXYWiC101K4CENYQO7AZ2LZ",
  "1JX19YRS5IFQJTYNVNB8UZ4EYUMKDQ8TP6R0KmeeC000K4CENYQOQ8TPNB7A6RX19Z2LZ1JYRS5IFQJTYNV8UZ",
  "4EYUMKD10KYac4100K4CENYQOQ8TPNB7A6RX19Z2LZ1JYRS5IFQJTYNV8UZ4EYUMKD10KYac4108L4CENYQOQ8",
  "TPNB7A6RX19Z2LZ1JYRS5IFQJTYNVKD8UZ4EYUMb930Laac4000L7AZ2LZ1JX19YRS5IYQOFQ4CJTENYNVNB8U",
  "Z4EYUMb93KDQ8TP6R1GLXWeZ11148FQ4CJTENYNVQ8KD7A08a00009FQ4CJTENYNVQ8KD7AX191G9a01009FQ4",
  "CJTENYNVQ8KD7AX191G9a010H04008063363E7359341823AA523BA023CA020BA3202A3205A9233AYB23DAA",
  "A38337139936832C9230AYG201A223115221102211G22890ZmWdZnuyWWWWXxmWaWkkWWkkZpmyyddWWkWcue",
  "XvuWZpnvuyykkWYenYWmW30XWWmWWWWWWWaXWWWYWeWWYWWWWWWWWWWWYWWWWWmWWeWWWWWWWWWWWWWWWWn00m",
  "WgWWWWWYqYWmWWmeaWWXeWWWWWWWWWWmWXWWmeWWbWWWWWWWWWXenYabWW40XuXZvy+kWWWWWzmWWWdtWadtXz",
  "ulkZxmWdmYeWWyyWnvuyykkddWWWWWWWW00/////+l/X/////utv+l/+/lp//yd/////////+//z/+/d//m///",
  "//////ykzxtr//N000F64520B6"]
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
  "H744B04203D003C24240H3F07242424190730010001046488KGB7I6P5O2A96XQ2037488KGB7I6P5OJ91A7X",
  "Q1090205338317348339321H2212422938230A0203A222849200A7200A0enWkafvuYWW30aWWWWWWWWWWen0",
  "0YWnYYWemWWeWW40XdWWyyWWW00/v+zxv/k///l//N000564520B6"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_cpop_layer : x64Isa.Hints := _decH #[
  "XP5D08020C0C092405050219290A0200042H0303030001010H0705041H3G3G0G0H3G3G0G0H3G3G0G0H3G3G",
  "000H05071H3G3G00070H0H0H1H00075001000105B4F4K88QAA8SO9DR2REDCP920BB4201C4F4K88QAA8SO9D",
  "R2REDCP9VB0C4001E4F4K88QAA8SO9DR2REDCVBP9X33X6110E4100E4F4K88QAA8SO9DR2REDCVBP9X33X611",
  "0E41070A3130570B8029001G22314223122231223093232AYS42312900ZtWWdkZtXxmzuWWWWWmWWc00meYW",
  "WXWWWWWWWWWWWeWWWYYWW00eWXWWWqWWWWWWWWWbYWWmWWbe00XWXxmYZtXxmzukyWWfWWWWWW80l/Z/y//+Z/",
  "////////nv/+///rlV000364520B6"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224)]

@[expose] def hint_bv_blast_cpop : x64Isa.Hints := _decH #[
  "YF5444061906080D00000005051D2403240D0100030411013H3H020702071H3H0H3H0H3H0H3G0H05070207",
  "1H3G0702074A0A0A0A0515123H3H020H3232020H3232020H323201020517123H3H01070B50A001B00109AS",
  "CX0P684F4EBOCBQKH9X3D0A4000DSCX0P68X3DX63X50H95A4F4EBOCBQK12Da4101FSCX0P68X3DX63X50H95",
  "AX82XA14F4EBOCBQK1GFq4100FSCX0P68X3DX63X50H95AX82XA14F4EBOCBQK1GFq410A5CB4EQK68H913581",
  "007684F4EBOCBQKH93CDA713038CB4F4EQAQK68H9Z33118X01008CB4F4EQAQK68H9Z33118X01008CB4F4EQ",
  "AQK68H9Z33118X010F06303059001522302232A0202A02230G233A1231A0206A02230122A3222303233AYV",
  "223022230022300duWWWkyWWdkZtXxmzuWWWWWdWWWykdZmWWXxmWYYWWXXW30eWWaeWWWWWWWWWXWaWmWWmWW",
  "WWWWeYWWWWWWWWWWX00aWWYaWWWWWWWWWemWWfWWfeWWWWWaXWWWeaaYmagW40ZiWWWdkWYZtXxmzukyWZWWWZ",
  "mWaldpvuWWWzmXWWWYWWW00X/////p//xp/////////k///W//Wd/////py///jttw/nh/N000464520B6"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 304),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : x64Isa.Hints := _decH #[
  "aM300000001C0C0C0A0B0B1F1F031F031F0B2B0606060606060606060606060F0903030333342F09030303",
  "330222342F09030303330222342F090303031F0D0303033321342023342123012234212301223421230122",
  "3421230122342F0D0303033334541F010101010D0D043600030303223H0H0H0107541G110222040504113H",
  "0H0H013H0H0H013H0H0H013H0H0F010507113H0H0F07700100010N4cAGcAKVBFA0400009cLD48cAGcAKVBF",
  "AN9cFFcFO20190201AcLD48cAGcAKVBFAN9cO1cFFcFO10A01033dC0VBFA0300006dC0VBFAN9dHGdN21F6X0",
  "1006dC0VBFAN9dHGdN21F6X010V04001053E20BA2204A4230AS22803231A0209AD22803231A0208A222A1E",
  "22803231A0208A222A1E22803231A1430A2A14207AF22A0D2280H2280H2280H2280N209AD431A0CA523233",
  "22A0D2308062C1280232R22900XmXuWWyZmkXuWXopXmWyWYWWpXpcWZciuivpXpcicivmvpXpcuWWcivmWvpc",
  "WZciWWWWWWmWaX10YWWeWWWWWWWWeWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmW",
  "WWW00XWWbWWWWWWWbaWaWXWWWaaWaWaWWWeWWXWWWaWWWmWWYWWaWWWWWmWWWYWWWWeWWgrgrgWWWW00mYyWnk",
  "butYyWWuWWmWkaWXiWWmYeXWciaWvmmZcYWiueXmmYfWmYWioWeXoeXWamWWWWWWWWaC0/y//m///////mt/t/",
  "y///tt/t/t///l//z///t//+///x//t////+////x////l//WWWWZ////V000364520B6"]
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
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 304),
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
  "XQ475600000A0G0G0G010101010303050F0701050101050108051H0905071H080703010H0F080805082F1G",
  "982402090910052323031908070209095001000105E9A7B4CGPX0OCLBJAIKG5D6KX31Q3SF19E0100F9A7B4",
  "CGPX0OCLBJAIKG5D6KX31Q3SFX481HF010464CXFRXGSGPXB9X0O06000094CXFRXGSGPXBEX0O9A7B5D29890",
  "21K060280B1063123190200A0234A0237A0238A822947228152328222722233AI2291O22A4122A7122A892",
  "2925436835142304B2240122920cWWWqrgrfbWWWWWWWWWWW00XWWWWWWWWWWWWWWoWWWWWWW00mWYWYWWWWWW",
  "WWmfWnWoWWa10mWoWWmWWWWWWXWeWmWmWtkm00//+l/x/x//////t+lj+zsf//tT000964520B6"]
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
   (("bv_blast_ashr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_ushr", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shl", [i64, i32, i32, i32, i32], [i32]), 304),
   (("bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32]), 288),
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
   (("bv_dimacs_write", [i64, i32], [.bool]), 208),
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
