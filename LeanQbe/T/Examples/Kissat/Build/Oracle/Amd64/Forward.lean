module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rdi, Reg64.rbx, Reg64.rdx, Reg64.rax, Reg64.rcx, Reg64.r8, Reg64.rbp,
  Reg64.r12, Reg64.r13, Reg64.r15, Reg64.rsi, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r13), (.gpr Reg64.rbx), (.gpr Reg64.rcx), (.gpr Reg64.r8), (.gpr Reg64.rax),
  (.gpr Reg64.rdx), (.flag CondCode.nz), (.gpr Reg64.r15), (.gpr Reg64.rsi), (.flag CondCode.z),
  (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.rdi), (.flag CondCode.nc), (.gpr Reg64.r9),
  (.gpr Reg64.r12), (.slot 4 .w64), (.gpr Reg64.r14), (.slot 3 .w64), (.slot 2 .w64),
  (.slot 5 .w64), (.flag CondCode.le), (.slot 0 .w64), (.slot 6 .w64), (.slot 1 .w64),
  (.flag CondCode.g), (.slot 9 .w64), (.slot 7 .w64), (.slot 11 .w64), (.slot 10 .w64),
  (.slot 8 .w64), (.flag CondCode.l)]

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

@[expose] def hint_kissat_remove_duplicated_binaries : x64Isa.Hints := _decH #[
  "YO2000111213141526470738080908142A5401190B0B0A260A04060419490A0B5A0B0A05361B0A3C0A0A74",
  "0C050A2A040D3E160E5E160E5E160E5E160E25040D0A3416050A04250A0A040DA40E0D0A340A040418181F",
  "0A0F0AK001400100870919GB24HD3FIHJ1F80102BQ7D3B2X184HLF919G70FIHJ2CBB0200BQ7X18B24HLFD3",
  "70FIX3KHJ9G35CEB0302GXD1Q7X18B24HLFD370FIX3KHJ9GX8CXC4XGBX9E0GuW0002GXD1X8CX9EQ7X18B24",
  "HLFD370FIX3KHJ9GXGBXHB0GmW0002IXD1X8CX9EQ7X18B24HLFD370F5FIX3KH4HJ9GXGBXHB0IYWW0004FXD",
  "1Q7X18B24HLFD370FIX3KHJ9GX8CXC4XGB1EFuW0102FXD1YGEQ7X18B24HLFD370FIX3KHJ9GX8CXC40FmW00",
  "04DZ4C4HLFZ5BX18919GQ7B270D3FIHJ0D0000DZ4CX18D3B24HLFZ5B919GQ770FIHJ15D0100DD3B2Z4CX18",
  "4HLFZ5B919GQ770FIHJ15D0102ED3B2Z4CX184HLFZ5B919GQ770FIHJZ950E0001ED3B2Z4CX184HLFZ5B919",
  "GQ770FIHJZ950E0001ED3B2Z4CX184HLFZ5B919GQ770FIHJZ950E0001ED3B2Z4CX184HLFZ5B919GQ770FIH",
  "JZ950E0006D70919GB24HD3FIHJLFZ5BX18Z4CQ70D0000D4HLFZ5BX18Z4C919GQ7B270D3FIHJ14D0100D4H",
  "LFZ5BX18Z4C919GQ7B270D3FIHJ14D0105970919GB24HD3FIHJLF09000D0200142342A4323334K2354U224",
  "24423324572224A2224Q222432224E2224aD4305316242502611eF6XeWiWYrgsWWZWYuWZXkibvmtcYuWWZz",
  "mWvWZmWlmZcaWWiWpXqZpmwr90YYYWWaWeWWWWWnWYWWmWaWWmWYWWeWYaWWaeWeWYYWXWWmafXWWWWWWWWW00",
  "XXWWWYWbWWWWaemXaWgWYWWeWXWWaWnYWWYaWaaXXWWqWeYamnWYWmWXWW00nWaWmWWYYWXWWeXXWaaWmmYYWe",
  "eWXimWeWWmmXmWWWWWWWXWmXnWWW00yy///v/m////pklyt/X/x//l/z//t+juZzxt/ttzz/+t/lxs+z/x+//z",
  "//V0007627890A"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_forward_flush_large : x64Isa.Hints := _decH #[
  "X82F0F1B121641013505060C0A050A4308160A04040A2E0A1A040DA4080D0A340A0404151C0A04042A8000",
  "000001400100004B2407F9B1C401037407F9BECS5J1B21E701007S5B2407F9BECJ124E702048B2407F9BEC",
  "S5XEEJ10800008407F9BECS5XEEJ1B214801008407F9BECS5XEEJ1B21480101020912XA52XO6iWgWZWWrgr",
  "mWWuWfmWWyyb90XWaWXWYWWWWWaeXWWWYWWWW00mYWWmXeWWWXYaWmmXXaWWe00aeXWaWWWmmWeaWmWWieW00+",
  "/v/+lyd///yxt+Y/zyt//lV000042789"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_forward_dense_roundtrip : x64Isa.Hints := _decH #[
  "cU2H0H092929121714101B14046F0F35050613050C0A4308160A04040A03030A0A290A0L0A2L0A0A0A0A6E",
  "0A2A3308160A04040A03030A0A1A2C0A1645010A49140A49150D0A0A08040456030C3E083C030A0D0A6E08",
  "0A1C0A03085E0A0D0A38030A0D0A00031E0E1B06180A44060E0E180A400A0A0DS4050D0A740A26473H0505",
  "0704040D040C061A02080A0202080A22082808330308060C0624040E0D3903040604090C06230825050H04",
  "040D040C06100A0A02080A0202080A100A12072808330308060C062404000A0E0D39030406000A04000A09",
  "0C062308000A100AX3000000031410100006OBOM7H41I7G21F60100941KKG27HOBOMRNM0I73E4C90300A41",
  "KKG27HOBOMRNM0I7UC2EJA0201CX3F41KKG27HUCXC5M0I7OBOMRN2E4C0200FTIX3F41KKG27HUCXC5OBOMXD",
  "CRNXBGM0I72J4FaW020FEYKEYLFYLJ41KKG27HUCXC5M0I7OBOMRN14E01096ZCF4OI77HG2OM0600007OBOMZ",
  "CF7H4OI7G210701018OBOMZE0ZCF7H4OI7G211801009OBOMZE0ZCF7HZI54OI7G2119X01079a94OMZE0a21Z",
  "CF7H4OI7G228590200Aa94OBOMZE0a21ZCF7H4OI7G23J58A0301Ba94aO5aNJOMZE0a21ZCF7H4OI7G2383BB",
  "0303Ca94aO5aNJOMZE0a21ZCF7H4OI7G2b1B2C8C02279bV3a21OMZCF7Ha354OI7G21090100BbV3a21OMZCF",
  "7Ha354OI7G2c00c4B14BXW0100BbV3a21OMZCF7Ha35c00c4B4OI7G23E8CBa0326541OBOMZCFI70500007ZC",
  "F41I77HG2OBOM14701007ZCF41I77HG2OBOM14701040000000441OBOMZCF1040101741OBOMZCFe80eGHeC7",
  "07Z0000141010001841OBOMZCFe80eGHeC7eI508d0002B41OBOMZCFe80eGHeC7eJ7eI5eN4eOC0Bh0000B41",
  "OBOMZCFe80eGHeC7eJ7eI5eN4eOC0Bh0006G41OBOMZCFe80eGHeC7fG8f52eJ7fE3eI5f6Ef6JeOCeN40GZZ0",
  "006141010001741OBOMZCFe80eGHgC507Z0003A41OBOMZCFe80gDHgC5gH4eGHgIC0Ag0000A41OBOMZCFe80",
  "gDHgC5gH4eGHgIC0Ag0008E41OBOMZCFe80hE8h32gDHhC3gC5h47eGHgICgH40EYu000Q02021N2307023541",
  "2364C2324122B5343463341232CV2244722C5B42462C2E232C12324XC231202312XF22706232B1427032BX",
  "52270F2270XA22703422127004221270ZI232BF22B2D22C25XC6C52Y652g56ZF6aoWWWcWWWWWdWWWuWkimW",
  "WWWWWWWmWiWWWZmWcWZpaWWWWWWZtWgWkyWZttlk+zuWWyYWeaaWWWkWWyYXuWWWyZmWWdmXyZmWWWaWWWpWWz",
  "uWWcWWcWWWfmYXvurgpc10enWWnYWmWmeeWYWWWXYWWaemWWYWXYXWeaWWmWWWgWWnWWWWWWaWWeWWWWWWWWXW",
  "WmaWXWWaWWYWWWmWeWWWWWYWmaWXWWWXXWmYWWWeWYaYWeYWeXWWWWmWWWWWW00aWmWenWfWeaaWXaWWWmeYYa",
  "YaWWWWnWmaYWWfWWWXWeeaeWWYWYWWbWWWWWWWWmqWeYWmmWYqWXgWWeWbeWWeWneeYYWmXWWmmgXXWYaWXYne",
  "bXebWmmXWeWWWWae80YaWWWWXYWWencaWWWWWWWYWWWaeWWWnWYafnWWWWWWaXoWWWceWnopbcgimWWiWmWWXa",
  "WWcWWiWWeWWWiXqWWXmWiXWWWWWWWeXWWimWWWWWWWWaWmWWumWWWW00///p+l/cy/b/lpp/yp//+llxxpxt//",
  "/+j+/tv//a///z/lltl//x/v//m///////++p/lv++//wZ/zh+ld/qd//l+jdlvx+/z/+k/eyb/xt/zwzlrzlq",
  "kY/z/l////tlF0008627890A"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_reconnect_irredundant : x64Isa.Hints := _decH #[
  "Z924129206390707033F000C08050A6E0E050A16050A36180A361A020202020212190D323P12323P040A03",
  "02020F020H14380804040D0403061B0A0A02050A0202050A1B0A12052C0C3E0E0C06030D54040B0A0E0D39",
  "4905020D0B0A020B0A09030D550C0B0A1B0A020AF0000000038O6I412243020288O6I41UFP7Q3V0L4128X8",
  "10398O6I41UFP7Q3V0L4K2189X8100A8O6IL4UFQ3K2X0C41P7V015AO1044Y528O6I410400027Y5J8O6I41U",
  "FP7Q307YG0007Y5J8O6I41UFV0P707G0009Y5J858O6I41UFP7Q3V0149b01138Y5J8O6I41UFZ2HV0P71B8XG",
  "1104Y5J8O6I41040001AY5J8O6I41UFZ2HV0P7Z3BZ880AvG003DY5J8O6I41UFZ2HV0P7Z3BZ98Z88ZE3ZD40",
  "DXfG000DY5J8O6I41UFZ2HV0P7Z3BZ98Z88ZE3ZD40DXfG008HY5J8O6I41UFZ2HV0P7Z3BaACZV2Z98a8Ma05",
  "Z88ZE3ZD40HqfG00802021D23151233472233Y4432523332241YL230CYV23252YA51ZR6ZsWWWWWZuyWWZsW",
  "ZpaWWWWWWWXuWWWkyZtWeWWkWdWaZ+WkWml/A0YWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWWeWWWWfWWXWmWeW",
  "WWWWYWWW00XWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWWamWaWamWWmeeafWWmWXXWW00XoaWWWWWuaeWXoafnW",
  "WWWWWWWmyYWWYkWoWWWmYWXWWfoWceWWW00z/v/d//cy/b/tz+kl//a///px++y+z////o//t/s/+k/dltiZ+l",
  "/zz//V0004627890A"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_scan_literal : x64Isa.Hints := _decH #[
  "a36C17181E1E4404330309000A460401042A460F0404010D1D040401032A620F160D2H0F010H1504160916",
  "310A06243C39000A2P09000A0C3609000A00000001000C0D1434390454443904544439045444390452040D",
  "1A0A14343904520A0A7B090A090A5B0A5B0A0A2B0A023602060A360A460A680B050A1A040DA5080D0A350A",
  "040423M001400101COIIE4OGQ7NC78R6SAC5TE8T311CqG100DIEOIT3V0C77N8R6SAC5T4OE8GQ241Dr02046",
  "XR3IE4OGQ7NOI41FBU6G400CXR3IE4OGQ7NOIC78R6SAC5TE8414BUCXeG404IYE1YDFY2UXR3IE4OGQ7NOIC7",
  "8R6SAC5TE8Y1BYCHY520Icga0003IYEMYDFXR3IE4OGQ7NOIC78R6SAG5TE8Y2UY1BYCHY52205IcbY0210LE8",
  "YH5YEMYDFY1BY2UXR3C77N8RIE6SAG5TYR14OYIJYCHY52GQOI2K0Lkwe0229JZUCE8YH5YEMYDFY1BY2UXR3C",
  "77N8RIE6SAG5TYR14OGQOI12JXqm0110LZUCE8YH5YE0YEMYDFY1BY2HY2UXR3C77N8RIE6SAG5TYR14OGQOI1",
  "2LcoW0110JZUCE8YH5YEMYDFY1BY2UXR3C77N8RIE6SAG5TYR14OGQOI12JXqm0111KZUCE8YH5YEMYDFY1BY2",
  "UXR3C77N8RIE6SAG5TYR14OGQOIa020Knqm0001KZUCE8YH5YEMYDFY1BY2UXR3C77N8RIE6SAG5TYR14OGQOI",
  "a020Knqm0001KZUCE8YH5YEMYDFY1BY2UXR3C77N8RIE6SAG5TYR14OGQOIa020Knqm0001KZUCE8YH5YEMYDF",
  "Y1BY2UXR3C77N8RIE6SAG5TYR14OGQOIa020Knqm0004MZUCE8YH5YE0YEMYDFY1BY2HY2UXR3C77N8RIE6SAG",
  "5TYR14OGQOIc620MYcoW000H4e8U4C4Oe510400018e8U4Oe51XR3GQ7NOIIE1B8X01008XR3IEe8U4Oe51GQ7",
  "NOI25B8Y02028e8U4Oe51XR3eLBGQ7NOI08Y00009e8U4Oe51XR3eLBGQ7NOIIE159Y01009e8U4Oe51XR3eLB",
  "GQ7NOIIE159Y010R1231112241123AB3239C4222942376563343653B372273N22734414Z/////V3840414Z",
  "/////V384T2302223412632411Z/////V351X8235122211Z32214Q2214E221442383042143830414Z/////",
  "U384XU23850414Z/////U384XT224314259236422115X051052A51052hL6ysWZWWrgrmWWdmWWkWZmXmWdiW",
  "kuWWdiWZydkWWW/Xxu/Xxu/Xxu/XxmWWWWyWZWdkWdaamufmuWWdmXyWklgL0XWYWWWWWaeWWeaWeWXWXYWWaW",
  "WmeWWeWWmWYXWWaWWWaWWWaWWWaWWWWeoWeWaWWWWWWWWWWWWWWaWXWWWW00mXeWWWXYaWXaYmbaWmWnWWYWWg",
  "bWWbWWeWXemWYWWWYWWWYWWWYWWmWafWaqYeWYmfeWYmXWaeWYWWoWWW00eeXWaWWWmmWYmWWYWWmWmWZaWceW",
  "WZaWWiXdWWeZWfyZWfyZWfyZWfuXWWWaWWWWdWZWWmeWmWmXWmeaWcbW00///+lyd///yxp/ztw/qt+/+z//x/",
  "/hr//q//l/zkl/x///x///x///x/+//pj/odvl/w/jl/w/z/talxZ+x///V000C627890A"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : x64Isa.Hints := _decH #[
  "cT341B1H121F04110430160AB6053P0V050D24343P09030V05020A041404020402060D1535390555453905",
  "554539055545390554050D1A15353905540A190E55063434630A0E05020A36290432160902290604021906",
  "05070A260D123222422242224224020D1A1232240A041404020432060D1535390555453905554539055545",
  "390554050D1A15353905540A190429040276223206040A0523040A1D0909090D124E025E025E025E04020D",
  "0A1245040A19040034040B1F190904440400041B144A192801120D04190414040004082B144A192801120D",
  "04190414040004XA001400102BBHI14C4JDN757K585O9BFF2R0Bi02306BHI1X504C4JX4R06X4000CX504C4",
  "JDN9BI1X4RBH7K585OFF17CXo1110CBHI1X504C4JX4RDN7K585O9BFF252Cv42354Y62BHI1X5014481104Y6",
  "2BHI1X5014481104Y62BHI1X5014481125Y62BHI1X50Y9405O0015Y62BHI1X50Y9405O0015Y62BHI1X50Y9",
  "405O0015Y62BHI1X50Y9405O0035Y62BHI1X50aE405O0026BHI1X504C4JX4R06X4000C4C4JX50I1X4RFF7K",
  "585OBHDN9B17CiK111Db07X504C4JI1X4RBH9B585OFF7KDN1GDv3110Db07X504C4JDN9BI1X4RBH7K585OFF",
  "32E5DZa3372AX504JI1X4RBH9B5OFF7KDN273AY9210DbUGX504C4JI1X4RBH9B585OFF7KDN257Dv3231Fc25",
  "X504C4JI1X4RBH9B585OFF7KDNbUGc3712Fuv3111Fc25X504C4JI1X4RBH9B585OFF7KDNbUGc3712Fuv3115",
  "EX504C4JI1X4RcQ7BHcR39B585OFF7KDN14EXnH110EX504C4JI1X4RcQ7BHcR39B585OFF7KDN14EXnH110EX",
  "504C4JI1X4RcQ7BHcR39B585OFF7KDN14EXnH1184eM2BHI1X5014481104eM2BHI1X5014481104eM2BHI1X5",
  "014481125eM2BHI1X50eP405O0015eM2BHI1X50eP405O0015eM2BHI1X50eP405O0015eM2BHI1X50eP405O0",
  "035eM2BHI1X50gU405O003D4C4JX50I1X4RFF7K585OhG7BHDN9B0DyK001C4C4JX50I1X4RFF7K585OBHDN9B",
  "13CiK110D4C4JX50I1X4RFF7K585OhG7BHDN9B243DyK238DiG3BHI14C4JDN7K585O9BFFX4RX500Dci1000D",
  "iG3BH7K585OI1X4RX50FF4C4JDN9B14DcP110DiG3BH7K585OI1X4RX50FF4C4JDN9B14DcP11734C4JkOB143",
  "010034C4JkT403000434C4JlLB143010034C4JlQ403000X00431B3219235412235J4365374b82245522562",
  "234CD22666234CN2245143333053223302250023340203422243442122B112233342122B102212242122B1",
  "042122B1cR42122B1YM2245222573237492374A42B124552212Q2212M2212K22120YXXWWunjeWeYWXnYwmh",
  "mWmZmaWdmWZyln+dmWWWiWdWclmiWZydkWWduk+duk+duk+dukyWZmeWcyWWc+jyxvtWWWWWWWXuWuWljuZyWX",
  "+ZtWWZydlZydlZydlZydkWWYWWZtWWyZ/uhogL0eYaWYWWWWmaeWWWWWWWWWaWWmWWWWWWWWWeWeWYWWXWYWWm",
  "WaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWWfWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWWmWWmWXWWWWWWm",
  "WWWWW00XYWWWWWWWYaWWWWqWWWeYWWgWWWWWWWrgaWamXWWWmnWWeWYaWWmWWWmWWWmWWWmWamWWXWWXYWWWWW",
  "WWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWeWYeWWmaWWnWeWYmWW00eWWWeWWWYWWWWmWWYXmWWXuWWX",
  "eXWsYuhXeWWWcWZmWXmYWWiXdWYWuYlWuYlWuYlWuYkWWYWWYkWXYla+fypmWWWWWWWyWWWdWyXyWWcWpmXWiX",
  "dmiXdmiXdmiXdWWmWWWpmWaWpWXoW00l//xt/zx////tl/xt///+d///lv//X//////+mZp/o/z//++y//l/xp",
  "/+///+///+///+//o///y//zv///////yz+eyls/zx+f///l/kl/t/zv//l///l///l///l/vl/+gt/+n/l/w/",
  "//V0008627890A"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 152),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_forward_connect_subsumer : x64Isa.Hints := _decH #[
  "YM341B02174H160A543804560C0A1903440435050902050A460304042A460E0404030D130D040F09010F0C",
  "0A260A0H0412020D121E061A050C0A15050C0A331C25053B0B05060E0D52020F0D39490B140D04090E0D5B",
  "05B000000023405MHH21F362305409B5MHHC731FC5C3739409B5MHHC7PCU8N1OF139lC101B409B5MHHC7PC",
  "U8N1OFXN2XO5243BlC2040000002140010001440YP1YTH5M04E002740YU45MYTHZ42YP1Z6E07XC000740YU",
  "45MYTHZ42YP1Z6E07XC006B40a15ZL3YU4ZVB5MZNCYTHYP1Z6EZ420BjG00502091I230BaL22B0O22B0N22B",
  "05Y151052A51052YR6YeWdiWWaW+dWWkuWkjiWYWWWqaWWWWWXyWlWXvyeX+kibz50YWfXWWWWXWWeWWWXWWWW",
  "WW00nWmXWeaWWXaWWWXWaaYXWammWYWWmWaeWWmoWWXeW00ZaeWWWcXYWcencaWWWWWWWmWWWWWeaYXWWuqWWc",
  "dWWv00d////+j+/z/lp//yp///z/ttxz/s+fdvZ+u/tl/++h//zl/V0001627890A"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_collect_and_sort : x64Isa.Hints := _decH #[
  "aB231C1418140422063E0E0H3107000B040A6505040A16040A361B0A361A02020202021019020A0D020A16",
  "0H32323P09050A0256020B050A0H02020102020A1A020A0D020A0A020A24020A1D2D12A50C0D0A350A0C0C",
  "0D3E5E0A8E5E0A8E5E0A8E5E0A550E0D0A3E5E0A050A550A4E05010A354B0A010A3E0E0A010A2E0E010A0D",
  "4545454502050D0A45020AR0014001004C8FJ634F144010064F63C8FJAM8C32O560301BLO4F63T1OEU7C8F",
  "JAM8CPH10BXW8103CLO4F63T1OEU7C8FJAM8CPHK21BCXW8100DOEPHLO4F63T1K2V0C8FJU7AM8C14DX2108B",
  "LOY404F63T1OEU7C8FJAM8C1HBG111BLOY404F63C8FJAM8CT1OEYFH0BXe0000AY404F63C8FJAM8CLOU7T11",
  "BAm0110DLOY404F63T1OEYFHU7C8FJA4AM8C2B5DYG23C1ZV40100025a5263C8ZV4FJ0500005ZV4C8FJa526",
  "315501005ZV4C8FJa526315501035a52ZV4aQC63C80500005ZV4a5263aQCC815501005a5263aQCC8ZV4155",
  "01016a5263aQCC8ZV4aS50600016a5263aQCC8ZV4aS50600016a5263aQCC8ZV4aS50600016a5263aQCC8ZV",
  "4aS50600065ZV4a52aQC63C80500005a52ZV4aQC63C8215502213ZV4C8aQC0300005ZV4a52aQC63C811501",
  "053ZV4C8aQC12301003ZV4C8aQC123010702081823045232414130313aD4242251E2314XD22123Y551XN51",
  "e76yWXy+ldWWZWXuW+uWiW/WZwuWZydrv+Zwy/Xzklm+sWWiWYrgseuWcWWWWWWWWlmWkyWeWWeWWkWdWaZ+Wk",
  "WcgL0mWeWWWWWWeWaWXWWWmWeWaWWWmWXWWWWmWWWeWWWaWWWaWeWWWWYYaWeYWmaWWmWXWWWXXWeWWXWmWeWW",
  "WWWWWW00eWbWWWWWYaWYeWoWWeWaWYeWWgWWmWWWeWWWaWWWYWWaYWbWWWWXXYWanafYWWeWWomWWmoamWWmee",
  "afWWmWWmW00micZWWWfWWuWkeWaWZWXuWXWiZmucXuiZWycXmkWXWaWmWWYWWWYWWWWWaWXXmWYkWWWWWWmYWX",
  "WWfoWceWW00ld/m/////xmZul+h//d/p/vl//X/+////l///t///x//tv/m////zzx/sztjx//a/+e//++xs/+",
  "k/dltiZ+l/+//V0003627890A"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : x64Isa.Hints := _decH #[
  "c0292F144A19280B120D04191419171H4919481406040200001919590F0A06191929191518060DK2030D0A",
  "520A1404000A44041E29030A3F06030A223202020A0C0A030A24190C0A030A040C0A030A24063B0B003F07",
  "0E07020A6303020A16020A36130A361A04040404041216040A04190D040A333B040F040A2C190E0C16030C",
  "140A040A2C19070C16030C040A06040A243C04040A030A040A20190700160C00030A040A261A2D1F043A19",
  "280B120D04191406041218060DK4050D0A540A2604R001400102241500200003419F50143010034150E403",
  "00055VB41UOX4HX271F50100541X4HX27VBUO2F0502037XN041X4HX27VBUOXCF0700072UO4117201028Y9F",
  "UO41VBX4HX27YF5YH80800008Y9FVB41YH8YF5UOX4HX2712801008Y9FVB41YH8YF5UOX4HX271280105541X",
  "4HUOYF5YH810501007UO41VBX4HX27YF5YH820370203AUO41VBX4HX27ZP3a8FYF5YH8ZVE20CAY022A541X4",
  "HUOYF5YH834MC50301AbDM41X4HUObLFYF5YH8bECbH0bGB12AeG103BbDM41X4HUObLFYF5YH8bECbH0bGBbC",
  "413BeG100CbDM41X4HUObLFYF5YH8bECbH0bGBbC4bNE12CeG1098cS241X4HUOYF5dEBYH8dGF1M8b01048cS",
  "241X4HUObLFYF5YH8bGB2E38G228241fG7020002241fG7020000341fPFfG71430100341fG7fS4030004141",
  "010000341gI8gG21430100341gI8gG2143010D0409B021X6231402074N230BM22B0b62309Z322C06230CD2",
  "260A230AO230CK230A622411fI51XmZuWdxz++WbWmmWieqmiemWXYuWWkWWWahWWYbmZtWXWXWWXuWyWmluXu",
  "WmWWWYuWWkWXuXquXWlWW/ltxuWqememWZyemWZXZreaaWZYbr00XWWmWWWWWXWWWWaXYWXXWXWWWWmWWYWmWW",
  "aWWWaWWaWXWWWaYWXWWWWWWWXWWmWWmWWYWXWWWWaWYWWWWWWaXYXYamWWWWXWWeWWWWXWemW80mWgWWWWWamW",
  "XWWWnWWmnWoWWWfaWXaeWWYeWWYWWYgWoWWYXXWnaWYWWYWoWfaWfaWXaWoWWmYWXeWWWWWoWnWnYeaWnWWWYa",
  "WXWeWWaeW10eXWuicYWWWWWWaWWWWWWWWWeWWdWWWWXWWWWmXpWWWWWYWeWaWXceWvWWWWWWeWWdWWuWaeWWXW",
  "aZXmueWWWWWWWWiWaWXWWWWWWWXWWW00Zx+l/X/////o/xzx/+z/+kz+vxt/it/ztlk/xltlx//xh+x/vxyz+z",
  "mlv//x+f/at/at/yt+h/+/v/yd////+h+z+zxdt+z+//xt/z/k//tl/T0002627890A"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 392),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("kissat_forward_collect_and_sort", [i64], [i64]), 72),
   (("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_forward_check_clause", [i64, i32], [.bool]), 488),
   (("kissat_forward_connect_subsumer", [i64, i32], []), 296),
   (("kissat_forward_reconnect_irredundant", [i64], []), 328)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_remove_duplicated_binaries,
    hint_kissat_forward_flush_large, hint_kissat_forward_dense_roundtrip,
    hint_kissat_forward_reconnect_irredundant, hint_kissat_forward_scan_literal,
    hint_kissat_forward_check_clause, hint_kissat_forward_connect_subsumer,
    hint_kissat_forward_collect_and_sort, hint_kissat_forward_subsume_during_elimination]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward
