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
  (.gpr (Reg64.r8)), (.slot 3 .w64), (.slot 7 .w64), (.slot 4 .w64), (.slot 8 .w64),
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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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
  "a00X/pb/xbTiwWaw200044520"]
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
  "bWWWd/VXWmwYXWmcoeWWyeWmdXaWWkXWeXWmWXuYWWXvWqmeeWdWeWWdx/w///uW000464520B6"]
@[expose] def ext_bv_validate_node : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_validate : x64Isa.Hints := _decH #[
  "R2607140007240446050B0A0A0C0A0D010101041615290703030315300100010A348QAJE030000648QAJEH",
  "DGBIC196010704041053A202A5202A020BA0206AF230AH22A00G0XYWmWWWWWW00mYYeWbWqf50eWWWcrmWWa",
  "00//t+lxxl/n+tbLeXmaamWkXewA00164520B6"]
@[expose] def ext_bv_validate : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_count_atoms", [i64, i32], [i64]), 48),
   (("bv_validate_node", [i64, i64, i32, i32, i32], [.bool]), 96)]

@[expose] def hint_bv_hash_pair : x64Isa.Hints := _decH #[
  "B2F0F03030001000001000000000000050Z/V00000"]
@[expose] def ext_bv_hash_pair : List (SigEntry × Nat) := []

@[expose] def hint_bv_aig_init : x64Isa.Hints := _decH #[
  "DBG2H0H04050005A002051730074000000012JH7110201002JH7110201002JH7110201000cWWrgrmWWggL0",
  "YWemWWWWaeWW00XWaeWWWXYaWW00YWaWWWmmXWW00y/td///yxp//VZWeuWWWZaiWW00000"]
@[expose] def ext_bv_aig_init : List (SigEntry × Nat) := []

@[expose] def hint_bv_mk_and : x64Isa.Hints := _decH #[
  "XF5406060606060006070003181H05010501050F01010F191G1B1023200607070036000102020718002501",
  "0505200220400100010A64ANHX29X0FX4GL8126X210084ANHX29X0FX4GL8X8IX6B2218b2201A4ANHX29X0F",
  "X4GL8X8IX6BX92XA10Ab200302003X9630731332C1833A2702312C20cZWcWWXuWcXgWWbWWW30XWWXaWWWWW",
  "WWWW00geWmYWomWWXamXbgK0ZXWWmaWiWZWWuWWWWW00X//////el+px+g///zs/WXgNtmXiaXrWWWYfW/+r80",
  "0444520"]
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
  "74606061003101010010001040204354318301122100232A00000L000d/+HXE00314"]
@[expose] def ext_bv_aig_ite : List (SigEntry × Nat) :=
  [(("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_lits_mark : x64Isa.Hints := _decH #["12000010000000700000"]
@[expose] def ext_bv_lits_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_release : x64Isa.Hints := _decH #["145100000000030804000dN80000"]
@[expose] def ext_bv_lits_release : List (SigEntry × Nat) := []

@[expose] def hint_bv_lits_alloc : x64Isa.Hints := _decH #[
  "B441000110107030107030310010001000aJ000nW40YeW00X/+j/NXoW80000"]
@[expose] def ext_bv_lits_alloc : List (SigEntry × Nat) := []

@[expose] def hint_bv_coi_mark : x64Isa.Hints := _decH #[
  "YG32061H0605041000700105071110070307032A190C0710002423010103030F14080F0707082G0F2B0808",
  "0G0G0F0D0B0F0B060D06060D080F0G080B080G0G0B44010307011703180G0B0708170G170B17B000000024",
  "724FAH530490004AH72534F10461004AH72534F1146105372AH4F0310015AH72X89X6AX9C105A1016XC0AH",
  "72X89X6AX9C06K0018AH72XC0X89X6AX9CXN3XL14F8GB8I4077XC0X89X6AAHX9CZ437207Y40028XC0X89X6",
  "AAHX9CZDB72ZCG08Y40017XC0X89X6AAHX9CZDB7207Y40000XWeYWYWmWWWWWWWvmWYWuuWqmWaWXgreWWH0m",
  "aXWeWeYWWWWWWWWYeeWYWWWYYWaWWWWWW00eYWmaWaXYWWXfWWWXaaWXWaWXXWYmWWWXg40maXWXWeWWWWWWWi",
  "uWWWeWWWeWYWeWWXWW00/lx+/t/tzx//vW///ytt/z/t/zy/ul///yhNmaXWeWeYaWWc/WWWZeeWYWeWYZWdmW",
  "WWZq800064520B6"]
@[expose] def ext_bv_coi_mark : List (SigEntry × Nat) := []

@[expose] def hint_bv_dec_len : x64Isa.Hints := _decH #[
  "A170001010420020101042001000101021000200000aW00YWH000Zx+TaX20000"]
@[expose] def ext_bv_dec_len : List (SigEntry × Nat) := []

@[expose] def hint_bv_lit_bytes : x64Isa.Hints := _decH #["610090F0F1000000000000X00dV000014"]
@[expose] def ext_bv_lit_bytes : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_dec : x64Isa.Hints := _decH #[
  "K3006010F02020F03030304230F01010F02020204200100010117022310203043133010223102210000XWW",
  "WW00mWaW40ZWWu00X+//t/NXWWeW80020"]
@[expose] def ext_bv_write_dec : List (SigEntry × Nat) := [(("bv_dec_len", [i32], [i64]), 0)]

@[expose] def hint_bv_write_lit : x64Isa.Hints := _decH #[
  "5340F130310101531F11100010402000d/R40000"]
@[expose] def ext_bv_write_lit : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_dimacs_hdr : x64Isa.Hints := _decH #[
  "38F101001C23090rA0000000l//V00010"]
@[expose] def ext_bv_write_dimacs_hdr : List (SigEntry × Nat) :=
  [(("bv_write_dec", [i64, i32], [i64]), 32)]

@[expose] def hint_bv_write_clause_end : x64Isa.Hints := _decH #["12F00020000000V00000"]
@[expose] def ext_bv_write_clause_end : List (SigEntry × Nat) := []

@[expose] def hint_bv_dimacs_write : x64Isa.Hints := _decH #[
  "bJ26101C051106190B0B0510080740242A0B0B0A0A011400010707002H012001010H0H0F0F00000F060006",
  "060G01000H010G010H0H0G4F07030401010H0H0703070H05050211100000100000010B1B0A1B0B00310B0A",
  "0A01010703070307030505021000100B100B1000006807401008000100051F0700070F1721242A0B0B0A0A",
  "0014000107070020012H0303000002020H0H02060H060601030G0003020300000H4102047B1A2B0A0GH807",
  "40A0001F07000709E00100010114D01000374DMJG9ACDK5L8I3BA87Z830074DG9ACDKMJ8I5L432E87Z4401",
  "8G9ACDKMJ8I4D5LR833208YI301D4DG9ACDKMJ8I5LR8QEP2X6AX4BO3401HGDZ440714D01000214D0100031",
  "4D01000344Db1MbBN5L1F481008G9ACDK4Db1MbBN5L8I28F8c22019G9ACDK4Db1MbBN5L8IbE81F9c2101CG",
  "9ACDK4Db1MbBN5L8IbE8bFFbQAbOB4G30HCc240814D01000O020B3H634833A381323751230A32284YE4369",
  "3171435832A3230A5432830AM2318A43593212230AN230A2230A32283B43A33950403A2A3622A4XV431930",
  "8C203A3837C36735A321F203A8223A022590begWYYqbfgXaWWWWWWWWWWWWWWZcWWeZZWWYWWWgmWWWWWWgmW",
  "WWWWWWWWWWWWciWWmccWWaeK0aWWWWWWWWWWWWWWWfXWWeWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWoYWWmWWWW",
  "00YeWWWWWWWYWWWWWWXWWWbaWWWammWaXYemWaWWWWXeWWWWWWWWqWaWWWgeWWWfXWWeYYXY10XWWWWWWWWWWW",
  "WWWWWWWWWWWXpWWWXWWXWamWWWvamWWWWWuXpWWWWWWWWWWZcWWWYWWWWW00X///vl///////v//////z///aZ",
  "///o+//tzvk//p////zgt//////+rlq//+ed///bz//lxvzxTcmWWWWWWWcWWWWWWYWWWxyWWWjXWWeYcnWWiW",
  "WWWYreWWWWWWXgmhWWXtuWWWwYWWmacYa200B64520B6"]
@[expose] def ext_bv_dimacs_write : List (SigEntry × Nat) :=
  [(("bv_lit_bytes", [i32], [i64]), 16),
   (("bv_dec_len", [i32], [i64]), 0),
   (("bv_write_dimacs_hdr", [i64, i32, i32], [i64]), 48),
   (("bv_write_lit", [i64, i32], [i64]), 48),
   (("bv_write_clause_end", [i64], [i64]), 0)]

@[expose] def hint_bv_slice_ok : x64Isa.Hints := _decH #[
  "B4000270426030102000500200100010149062538004E0000ZWP0e00ab00mWW00y/trVZWeg00000"]
@[expose] def ext_bv_slice_ok : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_extract : x64Isa.Hints := _decH #[
  "Y9742426241G010204051H0H07030323032H0H0H2H0H0H03070H0H2H0H230303230H0H03070H0H2H0H2303",
  "03230H0H03070H0H2H0H230303230F03051713030703032H0H230303230F07A001000102559886E7O4B05F",
  "0036MG59I0O2N1881F6X21006MG59I0O2N1881F6X21006MG59I0O2N1881F6X21027MG59I0O2N188RF07X20",
  "017MG59I0O2N188RF07X20017MG59I0O2N188RF07X20017MG59I0O2N188RF07X20037MG59I0O2N188Z8F07",
  "X20040605704102334318309K2281022900eWiicWWWZZXmWiicWXnmuWccZWWWfWiY30mWWWWaeWWWWWWWWWW",
  "WWWWWWWWWeWXXX00eWWWaYaWWWXWWWWaWWWWmWWWYXaYWmm40ddZnWYXvuyeddZnWyykaZpnumWWWWW00Z/d//",
  "/txp///z////t///+////xytx++/NuWWWeaiWWWYWWWWeWWWXWWWWaZeaXXW80023452"]
@[expose] def ext_bv_blast_extract : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_append : x64Isa.Hints := _decH #[
  "YI744A0B030503241F04050411012303230103032101210103032101210103032101210G01050711012202",
  "220G070H040513032G0G2G030G0G230323030G0G230323030G0G2303230103051712022303230107700100",
  "01055L06APF598B05Q00066AL08BPF78591G6XL10066AL08BPF78591G6XL1065L06APF59YLH115A1005L06",
  "APF59YLH115A1005L06APF59YLH115A1010A0270580090410B30aWZcWWZcXpWvmiuWWXpWWZcXpWvmiuWWoW",
  "YY30YWWYaWWWWWWWWWXXWWWmWWWWWWWWWWaWWXX00XWWXYWWWWWWWWWammWWgWWWWWWWWWYoaaWW40XxmXXxmz",
  "ukydkWWWzuXXxmzukydkWWWXWW00X/y//zv/////////o+l//X/////////uhtp//NZWWYcWWWWWWWWWjXmWW+",
  "WWWWWWWWWdqeiWW800054520B"]
@[expose] def ext_bv_blast_append : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_not : x64Isa.Hints := _decH #[
  "F544418040A2C2F15110B21012F19072001A001044CA6DG85C194A102060B90610439200A0eWiuWjmfY30m",
  "WWWWYWX00eWWaWXYW40dkWcuWW00Z/d//t/zx/NuWWeWYaW800064520B6"]
@[expose] def ext_bv_blast_not : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_not", [i32], [i32]), 0)]

@[expose] def hint_bv_blast_bin_bitwise : x64Isa.Hints := _decH #[
  "K5404043464180002041F0F230F0F22540F0F2907400110010054B7A896C5D05U007A4BQPP0POO86C5DK1K",
  "E7A19Ap010194BQPPOO86C5DKE7AS9109bG1040A0470080690B1023Q430A08A7432931AN22800YWcYWZZWX",
  "aeeim00YWWWWWWWWaaWaI0XWaWWWWmeWWmY90ZmWXvuWWWWWW00/y/t///+tl/+/v5ZWeWWWXemWXWcQ003645",
  "20B6"]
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
  "6642424242400100100010302043363193013287232A0aen3000nY4000X/kzxNnYa800314"]
@[expose] def ext_bv_full_adder_carry : List (SigEntry × Nat) :=
  [(("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_add : x64Isa.Hints := _decH #[
  "J64641B042F0F2D0F0F2C24240101210724180730010001046497EJBFI6P5O2A86XI2037497EJBFI6P5OM8",
  "1A7XI1070204336308329311G233A2221142292C22839200A0XWWaXmnccWfYY30mWmWWWWWWXX00eeeXYWWX",
  "YWW40ayWZpmWWW00l/dldzx//zx//NumuYaWWYaWW800464520B6"]
@[expose] def ext_bv_blast_add : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_eq : x64Isa.Hints := _decH #[
  "D645B042F0F230F0F22242408072001A0010357E49GB6C5D2A85P203060690B104332308U200A0XWXYiiWo",
  "Y30XWWWWWXX00oaWWYWW40ddWWW00l+ht//x//NXqeWWaWW800164520B6"]
@[expose] def ext_bv_blast_eq : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_beq", [i64, i32, i32], [i32]), 144),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80)]

@[expose] def hint_bv_blast_ult : x64Isa.Hints := _decH #[
  "I645B04102F1D23240530002F1F0F23240907200100010357C48GB5D6E2A95P205060680B105332309F229",
  "0I2290B200A0YWYicWXccWoY30YWWWWWWWWXX00XaWWWgWWYWW40dZmWZZWWW00/yt///h//x//NZeWWWqWWaW",
  "W800164520B6"]
@[expose] def ext_bv_blast_ult : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_full_adder_carry", [i64, i32, i32, i32], [i32]), 176)]

@[expose] def hint_bv_blast_get_lsb_d : x64Isa.Hints := _decH #[
  "6642710030320100100010548321338303319222301429128332230022120XcaY3080m40ZmW00l/+/NXW80",
  "040"]
@[expose] def ext_bv_blast_get_lsb_d : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0)]

@[expose] def hint_bv_copy_lits : x64Isa.Hints := _decH #[
  "XA500403222F050F051H0H2G0G2G0H0G0G2H0H2H0H0G0G2H0H2H0H0G0G2H0H2H0F0H05171H0H2G0G2G0F07",
  "4000000014719062531F4D1004719062531F4D1004719062531F4D1000ZcWWZcXpWvmiuWXs10YWWYaWWWWW",
  "WWWWWmW80XWWXYWWWWWWWWWaeW40XxmXXxmzukydkYWx00y//zv/////////pl/NZWWYcWWWWWWWWWimW80000"]
@[expose] def ext_bv_copy_lits : List (SigEntry × Nat) := []

@[expose] def hint_bv_blast_replicate : x64Isa.Hints := _decH #[
  "E64280A030503240404051303090730010001041ID0100025ID7A4B5C68195Q10208008059061023F20BA0",
  "aWWWWYWY30XWWfWWX00mYaqaW40XW00X/+lxstt/NXmafeeW800064520B6"]
@[expose] def ext_bv_blast_replicate : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_copy_lits", [i64, i32, i32, i32], []), 0)]

@[expose] def hint_bv_blast_rotl : x64Isa.Hints := _decH #[
  "YH6444061F0H03051702022G0G0G2G02022G0G0G2G0G0702022G0G0G2G02022G0G0G2G0G0702022G0G0G2G",
  "02022G0G0G2G0G0702022G0G0G2G02022G0G0G2G010G05171702022G0G0G2G02022G0G0G2G010790010001",
  "046IF59K3D0JH68116X21006IF59K3D0JH68116X21006IF59K3D0JH68116X21017IF59K3D0JH68M107X200",
  "17IF59K3D0JH68M107X20017IF59K3D0JH68M107X20017IF59K3D0JH68M107X20037IF59K3D0JH68ZJ107X",
  "20030605904102332308C22800eWccXnmWWZZWuuWuuccWccXnmXnmiiWXXY30eWWWWWaeWWWWWWWWWWWWWWWW",
  "WWWWWWWWX00aWWWWXYaWWWWWmWWWWaWWWWXWWWWWemgW40Zxm+yWYXzulkWlkZxmZxm+yW+ydtWWWW00Z/p///",
  "/zxp////+/////t////z/////k/h/NiWWWWYaiWWWWXWWWWWeWWWWYWWWWWnWqW80013452"]
@[expose] def ext_bv_blast_rotl : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_rotr : x64Isa.Hints := _decH #[
  "YH6444061F030H051702022G0G0G2G02022G0G0G2G0G0702022G0G0G2G02022G0G0G2G0G0702022G0G0G2G",
  "02022G0G0G2G0G0702022G0G0G2G02022G0G0G2G010G05171702022G0G0G2G02022G0G0G2G010790010001",
  "046IF59J3D0KH68116X21006IF59J3D0KH68116X21006IF59J3D0KH68116X21017IF59J3D0KH68M107X200",
  "17IF59J3D0KH68M107X20017IF59J3D0KH68M107X20017IF59J3D0KH68M107X20037IF59J3D0KH68ZJ107X",
  "20030605904102332308C22800eWccXnmWWZZWuuWuuccWccXnmXnmiiWXXY30eWWWWWaeWWWWWWWWWWWWWWWW",
  "WWWWWWWWX00aWWWWXYaWWWWWmWWWWaWWWWXWWWWWemgW40Zxm+yWYXzulkWlkZxmZxm+yW+ydtWWWW00Z/p///",
  "/zxp////+/////t////z/////k/h/NiWWWWYaiWWWWXWWWWWeWWWWYWWWWWnWqW80013452"]
@[expose] def ext_bv_blast_rotr : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_ashrc : x64Isa.Hints := _decH #[
  "YB6444061H020202280102051G0G07030323032G0G0G2G0G0G03070G0G2G0G230303230G0G03070G0G2G0G",
  "230303230G0G03070G0G2G0G230303230F0G051713030703032G0G230303230F0790010001047IH59D0O8Q",
  "2P16B1F7YA1007IH59D0O8Q2P16B1F7YA1007IH59D0O8Q2P16B1F7YA1018IH59D0O8Q2P16BSF08YA0018IH",
  "59D0O8Q2P16BSF08YA0018IH59D0O8Q2P16BSF08YA0018IH59D0O8Q2P16BSF08YA0038IH59D0O8Q2P16BZ9",
  "F08YA0030602904105332308I22800mWiicWWWZZXmWiicWXnmuWccZWWZXXY30mWWWWaeWWWWWWWWWWWWWWWW",
  "WWWWWWX00eWWWaYaWWWXWWWWaWWWWmWWWYXWWgW40ddZnWYXvuyeddZnWyykaZpnumXyWW00d/d///txp///z/",
  "///t///+////xz//h/NuWWWeaiWWWYWWWWeWWWXWWWWaYWWqW80013452"]
@[expose] def ext_bv_blast_ashrc : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_reverse : x64Isa.Hints := _decH #[
  "XJ54441104002H0202220502051G0G230303230G03032G0G0G2G0G03032G0G0G2G0G03032G0G0G2G0F0G05",
  "171202230303230F0740010001045C068G159LH1F5A1005C068G159LH1F5A1005C068G159LH1F5A1010605",
  "90410230XWZZWWXnmiiZZWuuWXnmfY30YWWXYWWWWWWWWWWWmWYWX00XWWWnWWWWWWWWWWaeWXYW40XzuWm+yd",
  "tXzulkYWyuWW00ly//+y//////////pl/zx/NZWWXZWWWWWWWWWWimWYaW80003452"]
@[expose] def ext_bv_blast_reverse : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0)]

@[expose] def hint_bv_blast_shift_var : x64Isa.Hints := _decH #[
  "YD640404346406061805340C00000037070F0H070H010123040A0001160702010101220701010122050F0F",
  "0F221F0F200021240B070A172704000022240A0406000000201B2124051A0A21240B07B0010001007496C9",
  "Q7B7L8J5807ZU009749R87L8JLD6C9Q1A7ZC102B49TMR8LDX4N9Q6C7L8JX1CUO1ABl0104K49TMR8LDXDHXD",
  "PXM1XMRX4N9QXL0XLK6C7L8JX1CX7AUOXI3XII1BKuym0100J49TMR8LDXDHXDPXMRX4N9QXLK6C7L8JX1CX7A",
  "UOXNBXI3XII12Jide01071LD010001849R87B7L8JLD6C9Q2A08cS2007LD6C49R8Z20Z2E9Q07Y20046LD6C4",
  "9R8Z23Z2E10621016LD6C49R8Z2EZMO1B6210H0A3880280690510430435C377P20BAD239A2231A623AAF43",
  "27228423315436834A5229AS22A1823030223094272213722281230AX1231A0aWWnmWnnmWWpWWWWWnpXmXm",
  "XmWWXmWWXmaXWaeeim00mWWWWWWoWWYemWWWWWWmWmWWWWWeaeWWeWWaaWaI0fWWbWWWfXWXaeWfWWWWeWeWbW",
  "aWaYaWeafeWWmY90yWWu+WWXuWWWWWzu+W+W+WWWyXWW+WWWWWWWW00X//b//r///jz/ztl/b////l/l/r/t/t",
  "vt/ltjl/+/v5wWWgWWWoYWYemWwWWWWmWmWgWeWeceWmeomWXWcQ00B64520B6"]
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
  "Z964640619002C04100B200022240807163400252101230404050411012101012101012101012H01050711",
  "012H071701050711012G0G0G2G0G01012G0G0G2G0G01012G0G0G2G0G01012G0G0G2G0H01050711012G0G0G",
  "2G0H07340122012405110H21012201240C071B07C0010001057FI4F4E7DK96L5A1C7Z81008FI4F4E7DK9OC",
  "5A6L188d8105A7DK9XC84F4EXBJ6LFIXFR5A2CBAo1201A7DK9XC84EXBJ6LFIXFR5AXKB1CAf1101C4F4EXBJ",
  "K96LFI7DXKBXFRXPPXC85A1HCYoG100C7DXKBK9XC84F4EXBJ6LFIXFRXPP5A1HCZa1100C7DXKBK9XC84F4EX",
  "BJ6LFIXFRXPP5A1HCZa1106C4F4EXBJK96LFI7DXKBXPPXC8XFR5A0CYgG000C4F4EXBJK96LFI7DXKBXFRXPP",
  "XC85A1HCYoG100C4F4EXBJK96LFI7DXKBXFRXPPXC85A1HCYoG107E4F4EXBJK96LFI7DXKBaVQXPPb0KXC8XF",
  "R5A1CEeoG10S063030B8001323892223042230322300233A4229872213B2230A237A0205A0223012213623",
  "6A0229852321a9235A12230522860234A022861223082213322A4523170227112230G22300YWWWWaciWXXn",
  "WXnmWXnmiiZZWuuWWWiWWuicZWWWiWumWYciWvXYY30aWaWWWWWWWXWWWeWWWWWWWWWWWYaWYWWWWWWWoWWWWY",
  "WWWWWWXX00YWYeWWWgWYWmWWbWWWWWWWWWWYnYWXeWWWWWgfWXXXXaWWYWgWW40ZtWWWuWW+yWm+ydtXzulkWe",
  "WdWaldpvuWWdWiWWWZtWiWWW00//v/vl///h/x+l//m//////////ujv/yd/////Xj/zzzyt//x/h//NcWcmWW",
  "WqWaXmWWlWWWWWWWWWWdocWZuWWWWW+oWYYYZeWWaWqWW800964520B6"]
@[expose] def ext_bv_blast_mul : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_release", [i64, i32], []), 0),
   (("bv_blast_add", [i64, i32, i32, i32], [i32]), 272),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_clz : x64Isa.Hints := _decH #[
  "Y554440618050410020202000020020H0H0H000020020H0H0H000020020H0H0H0000210005071002020200",
  "002107100224200023040102012405100202020D0D21240A071D077001B001045694CH85KCB11591005CB6",
  "9H84C5K115I1005CB69H84C5K115I1057694CH8Y9IY8Q5KCB2AD7X12018694CH8Y9IY8Q5KCBYED1A8X1101",
  "A694CH8Y9IY8Q5KCBYEPYJEYLO1AAf110C04049063323415202AYI433935A0221442301222A51431823312",
  "2836232B22281F22B20aWWYcWWaWcWuWuWWZWZWZWZWWXXY30aYWWWWWXWWWeWWeWWWWWWWWWWWX00YXaWWXeW",
  "mXWaWWbWWWWWWWWWqgW40ZmWWWZmiWkWWnuXuXuXuWWWW00X/vyt//zl+/z/p//m//l/l/l/+dh/NcZeWWYmXW",
  "YWiWWlWWmWmWmWXuqW800664520B6"]
@[expose] def ext_bv_blast_clz : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_into : x64Isa.Hints := _decH #[
  "E847804100022000021240F0F2907200100010479AK88O4B5E7C6D197ZL1030800C0680B902334317301X2",
  "22710XWcYiiWoYY30YWWWWWXXX00XWaWWYWWW40ZmddWWWW00ly/t//x///NZWeWWaWWW800264520B6"]
@[expose] def ext_bv_blast_ite_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_ite", [i64, i32, i32, i32], [i32]), 128)]

@[expose] def hint_bv_blast_ite_slice : x64Isa.Hints := _decH #[
  "2747410010001084A30336132934831722230422302235A122301233A0208A222A30XWYYY3080aWW4000l/",
  "t//NeWW80070"]
@[expose] def ext_bv_blast_ite_slice : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool]), 208),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_blast_sub_with_borrow : x64Isa.Hints := _decH #[
  "I747B0430002A00002F34240F0F4424240807200100010468K49JB7I6P5O2E86XP20A02043383473383293",
  "11K41A130A0221142292520BA0206A622835206AF230A0eWWnYiaeuuWoYY30mWWWWWWWWXXX00fYaWemWWYW",
  "WW40dWWkkWWWW00Z//bxt/k///x///NwaeWnWWWaWWW800564520B6"]
@[expose] def ext_bv_blast_sub_with_borrow : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_not", [i32], [i32]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_udiv_umod : x64Isa.Hints := _decH #[
  "ZS747406342424241905041H0H2H0H2H00002H0H2H00002H0H2H00002H0H2G0H05071F0F2F0F2G07240G01",
  "2223041F0F0F2F0F050S1G0G2H0H0H2H030G0G2303032H030G0G2303032H030G0G2303032H000G05071H0H",
  "2G0G0G2G000724141H0H2202220G041F0704050411012101012101012101012G01050711012G07E0010001",
  "09D4CGMS8VIPB7A6QX395KHNLTMD8U0Dah0000D4CGM7AMDS86QX39PB5KHNLT8UVI1GDYf4100D4CGM7AMDS8",
  "6QX39PB5KHNLT8UVI1GDYf4106CHN4CLTGMYPV5KPB7AS8MDX398U0CYb0000L4CGMYSGYSPS8VIPB7A6QX39Z",
  "33Z3JYT1YTR5KHNLTYPV8UZ0LMD1FLemi0101J4CGMYSP7AZ3JX39YTR5KHNLTYPVPB8UZ5EZ0LMDS8VI6Q0Je",
  "aa8000J4CGMYSPS8VIPB7A6QX39Z3JYTR5KHNLTYPV8UZ5EZ0LMD10JXYc0100J4CGMYSPS8VIPB7A6QX39Z3J",
  "YTR5KHNLTYPV8UZ5EZ0LMD10JXYc0108K4CGMYSPS8VIPB7A6QX39Z3JYTR5KHNLTYPVMD8UZ5EZ0LbC30KYYc",
  "0000K7AZ3JX39YTR5KYSPHN4CLTGMYPVPB8UZ5EZ0LbC3MDS8VI6Q1GKmaWH1048HN4CLTGMYPVS8MD7A08a00",
  "009HN4CLTGMYPVS8MD7AX391G9a01009HN4CLTGMYPVS8MD7AX391G9a010H04008063363D7359341A239A52",
  "3AA023BA020BA3202A3205A5233AYF23CA9837138936832C22303YP201A223115221102211G22880XWWWWW",
  "WuWXmuicWWWWWiuWXWZZWWZZWuuccXnmWWuWxXWccWWiiccZZXnmWfYaeYYY30eWaWWWWWWWXWeWWWmYWWWmWW",
  "WWWWWWWWWaWWWWYWWXWWWWWWWWWWWWWWWWXX00aWYmWWWWWrWmaWWaYXWWWgWWWWWWWWWWbWWYWYXWWWqWWWWW",
  "WWWWbYaemqWW40kWe+ldpmWWWWdiWWWXzuXXzulkZxm+yWmlWjmWZpmYddZpnvuyyWWWWWWWW00l/////p/ul/",
  "///+b+lp//txy///X//////////q//x/xy//+Z/////////nxtk+t//NiWdmWWWWXwXmiWWeaZWWW+WWWWWWWW",
  "WWhWWaWaZWWXyWWWWWWWWWkaenXeWW800E64520B6"]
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
  "K747B0420002D00002C24240F0F2007242424180730010001046498OJB7K6I5P2A86XQ2037498OJB7K6I5P",
  "M81A7XQ1090204338317348339321K2212422935201A22301322849200A7200A0XWWYaeZXYiiWoYY30XWWW",
  "XWWWWWWXXX00maemmYaWWYWWW40fuWddWWWW00l+ltk+lxt//x///NXmenXmaeWWaWWW800564520B6"]
@[expose] def ext_bv_blast_add_into : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_aig_xor", [i64, i32, i32], [i32]), 128),
   (("bv_mk_and", [i64, i32, i32], [i32]), 80),
   (("bv_aig_or", [i64, i32, i32], [i32]), 96)]

@[expose] def hint_bv_blast_cpop_layer : x64Isa.Hints := _decH #[
  "Y35D08020C0C092405050229390A0200042H0303030001010H0705041H0H2G0G2G0G0H0H2G0G2G0G0H0H2G",
  "0G2G0G0H0H2G0G2G000H05071H0H2G0G2G00070H0H0H1H00075001000105B4F4O88SAA8UP9DT2TEDCR920B",
  "B4201C4F4O88SAA8UP9DT2TEDCR9X1B0C4001E4F4O88SAA8UP9DT2TEDCX1BR9X53X8110E4100E4F4O88SAA",
  "8UP9DT2TEDCX1BR9X53X8110E41070A3130570B8029001H22315223122231223093232AYS42312900XamWW",
  "WiuWWvmiuciZcWWWWWYeaWc00YXWeWWaWWWWWWWWWWXWWWWaYWW00XWWaWWYmWWWWWWWWWqeWYWWWbe00aWdkW",
  "ekydkZtXxmWXaWWWWWW80l/yl/p//ul////////+dd/x///rlVZmWiWWdmWWWWWWWWXuuWaWWWgm000364520B", "6"]
@[expose] def ext_bv_blast_cpop_layer : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool]), 224)]

@[expose] def hint_bv_blast_cpop : x64Isa.Hints := _decH #[
  "YS5454061906080D00000005051D2403240D041101012H0H2H0H050S1H0H2H0H0H2H0H0H2H0H0H2G0H0507",
  "1H0H2G070207054A0A0A0A051512022H0H2H020H0H220222020H0H220222020H0H2202220102051712022H",
  "0H2H01070B2A20B001B001099TCX10684F4ECPDBROI9094000B68X4DI95ATCX104F4ECPDBRO12B9101C68X",
  "4DI95ATCX104F4ECPDBROX620C9000D68X4DI95ATCX10X62X814F4ECPDBRO1GD9100D68X4DI95ATCX10X62",
  "X814F4ECPDBRO1GD91075DB4ERO68I913581007684F4ECPDBROI93CDA713037DB4F4ERO68I9YV3117G1007",
  "DB4F4ERO68I9YV3117G1007DB4F4ERO68I9YV3117G10E06303059001622302232A0202A02230G233A1231A",
  "0206A02230122A322230YP223022230022300mjmWWWvmWWiuciZcXpWWWWWWZWWcZXmuWWiuWaaWWYYY30mWW",
  "emWWWWWWWWWYWeXXWWmWWWWWWYWWWWWWWWWX00eWWaeWWWWWWWWWnWWemmWgWWWWWYmWWYeebWeqW40cuWWWky",
  "WadkZtXxmzuWcWWWXuXZvy+kWediWWWWaWWW00d/////d//td////////+z//kkl/X/////wl//xllr/Yt/NuW",
  "WeuWWWWWWWWXYWWnnmW+WWWWWbmWWammgWzeW800464520B6"]
@[expose] def ext_bv_blast_cpop : List (SigEntry × Nat) :=
  [(("bv_slice_ok", [i64, i32, i32], [.bool]), 0),
   (("bv_lits_mark", [i64], [i32]), 0),
   (("bv_lits_alloc", [i64, i32], [i32]), 0),
   (("bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool]), 304),
   (("bv_lits_release", [i64, i32], []), 0)]

@[expose] def hint_bv_eval_ops_core : x64Isa.Hints := _decH #[
  "aS300000001D0D0D0308081F1F031F031F08280606060606060606060606060F0C030D0D33342F0C030D0D",
  "330222342F0C030D0D330222342F0C0303031F09030D0D3321342C23342C230122342C230122342C230122",
  "342C230122342F0A030D0D3334541D000000000C0C04360F03030321012202020807541G110C2204050411",
  "012H0H0H01012H0H0H01012H0H0H01012H0H0F01050711012H0H0F07700100010N3cAAV8FO0300007cLC4B",
  "cAAVEFON9cFD208702018cLC4BcAAVEFON9cO8cFD10801033dC0V8FO0300006dC0V8FON9dHGdN21F6X0100",
  "6dC0V8FON9dHGdN21F6X010V02023D23110200A2204A2206AX2232A0209A922117232A0208A222A2A22117",
  "232A0208A222A2A22117232A0200A022A2H2211D2211H2211H2211H2211H2211I22113200AE2305L225032",
  "211YF22110XmXmWWuZWiXmWXopXmWuWYWWpXpcWZciuivpXpcicivmvpXpcuWWcivmWvpcWZciWWWWWWmWaX10",
  "YWWeWWWWWWWWeWWWYWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWWW00XWWbWWWWWWW",
  "baWaWXWWWaaWaWaWWWeWWXWWWaWWWmWWYWWaWWWWWmWWWYWWWWeWWgrgrgWWWW00mYyWnkbutYyWWuWWmWkaWX",
  "iWWmYeXWciaWvmmZcYWiueXmmYfWmYWioWeXoeXWamWWWWWWWWaC0/y//m///////mt/t/y///tt/t/t///l//",
  "z///t//+///x//t////+////x////l//WWWWZ////VZWWlWWWWWWWleWeWZWWWeeWeWeWWWmWWYWWWeWWXWWWa",
  "WWeWWWWXWWWWaWWWWmWW////yWWWW000364520B6"]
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
  "WaC0lx//t//l/+//z//x///t///+////x////l/+WWWZ////VaWWeWWmWXWWYWWaWWWeWWWXWWWWaWWWWmWX//",
  "/yWWWW000264520B6"]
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
  "WWWaC0lx///l//z/yZ////VaWWWmWWYWZyWWWW000244520"]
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
  "/VYWWWeWWXWWWaWWWmWWWWWWd/////yWWWW000154520B"]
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
  "52B04152907200100010226B48192110102053010aeY80YWe4000Xv/lNcWm80003452"]
@[expose] def ext_bv_eval_program : List (SigEntry × Nat) :=
  [(("bv_eval_node", [i64, i32], [.bool]), 544)]

@[expose] def hint_bv_init_workspace : x64Isa.Hints := _decH #[
  "XP475600000D000000010101010808050H0701050101050F0311050709030107080F0F020303050H23109H",
  "2402090910052323031908070209095001000105HX439D7C4BGKX0ICLBJAGARK05A626QX3FQ8SH19H0100H",
  "9D7C4BGKX59X0ICLBJAGARK05A626QX3FQ8SH0H000364BXD8XEPGKX59X0I06000094BXDOXEPGKX5EX0I9D7",
  "C5A2989020H08359068001023220BA0436A0CA0237A0238A5234A222C6522957433821422283H2323R22A7",
  "122A892293A4315304B4251240122930uWWYorgraqWWWWWWWWWW00aWWWWWWWWWWWWWXaWWWWWW00YWWeWeWW",
  "WWWWWYWoXWoWWa10YWYeWYWWWWWWWaXWXWmWtkm00Z//v//l/l/////+/v+xzsf//tTcWWmWmWWWWWXWcXaYfs",
  "WWe200964520B6"]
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
