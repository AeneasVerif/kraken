module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r15, Reg64.rdi, Reg64.rbp, Reg64.rdx, Reg64.rax, Reg64.r9, Reg64.rcx, Reg64.r8,
  Reg64.rbx, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r13), (.gpr Reg64.rbp), (.gpr Reg64.rcx), (.gpr Reg64.r8), (.gpr Reg64.rax),
  (.gpr Reg64.rdx), (.flag CondCode.nz), (.gpr Reg64.r14), (.gpr Reg64.rsi), (.flag CondCode.z),
  (.flag CondCode.c), (.gpr Reg64.r9), (.gpr Reg64.rdi), (.gpr Reg64.rbx), (.flag CondCode.nc),
  (.gpr Reg64.r12), (.slot 4 .w64), (.gpr Reg64.r15), (.slot 3 .w64), (.slot 2 .w64),
  (.slot 5 .w64), (.flag CondCode.le), (.slot 0 .w64), (.slot 7 .w64), (.slot 6 .w64),
  (.slot 1 .w64), (.flag CondCode.g), (.slot 9 .w64), (.slot 8 .w64), (.slot 11 .w64),
  (.slot 10 .w64), (.flag CondCode.l)]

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
  "YP2000111213141526470738080908142A5B041901010A260A0B060B19490A015A010A0C36110A3D0A0A74",
  "0D0C0A2A040E0A3B160B5B160B5B160B5B160B25040E0A3416050A04250A04050EA40B0E0A340A04041818",
  "1F0A0F0AK001400100870919GB24HD3FIHJ1F80102BQ7D3B2X184HLF919G70FIHJ2CDB0200BQ7X18B24HLF",
  "D370FIX3KHJ9G3CD5B0302GXD4Q7X18B24HLFD370FIX3KHJ9GX8DXCBXG1X950GuW0002GXD4X8DX95Q7X18B",
  "24HLFD370FIX3KHJ9GXG1XH10GmW0002IXD4X8DX95Q7X18B24HLFD370FBFIX3KHCHJ9GXG1XH10IYWW0004F",
  "XD4Q7X18B24HLFD370FIX3KHJ9GX8DXCBXG115FuW0102FXD4YG5Q7X18B24HLFD370FIX3KHJ9GX8DXCB0FmW",
  "0005DZ4C4HLFZ5DX18919GQ7B270D3FIHJ0D0000DZ4CX18D3B24HLFZ5D919GQ770FIHJ15D0100DD3B2Z4CX",
  "184HLFZ5D919GQ770FIHJ15D0103ED3B2Z4CX184HLFZ5D919GQ770FIHJZA50E0001ED3B2Z4CX184HLFZ5D9",
  "19GQ770FIHJZA50E0001ED3B2Z4CX184HLFZ5D919GQ770FIHJZA50E0001ED3B2Z4CX184HLFZ5D919GQ770F",
  "IHJZA50E0006D70919GB24HD3FIHJLFZ5DX18Z4CQ70D0000D4HLFZ5DX18Z4C919GQ7B270D3FIHJ14D0100D",
  "4HLFZ5DX18Z4C919GQ7B270D3FIHJ14D0106970919GB24HD3FIHJLF09000D0200142342A4323334K2354U2",
  "2124425321572224A2224Q222442224F2224aI4306317242602710bWXmWgrguWWZWYuWZXkibvmtcYuWWWls",
  "WWvWZmWlmZcaWWiWpXqZpmwr90eeeWWmXWWWWWWnWYWWmWaWWmWYWWeWWemWWeeWeWYYWXWWmafXWWWWWWWWW0",
  "0aaWWWeWqWWWWaWmXaWgWYWWeWXWWaWgaeWWWaWaaXXWWqWeYamnWYWmWXWW00YaWmYWWWeYWXWWeXXWaaWmmY",
  "YWeXWWboWWeWWmmXmWWWWWWWXWmXnWWW00Zpp///d+Z////p+lyt/X/x//l/z//t/XtWltpt/ttzz/+t/lxs+z",
  "/x+//z//V00076829AB0"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_forward_flush_large : x64Isa.Hints := _decH #[
  "X82F0F1112164D0D3505060C0A050A4308160A04040A2B0A14080EA4080E0A340A0404151C0A04042A8000",
  "000001400100004B2407F911C401037407F91ECS5JDB21B701007S5B2407F91ECJD24B702048B2407F91EC",
  "S5XEBJD0800008407F91ECS5XEBJDB214801008407F91ECS5XEBJDB21480101020A11XA52XmXeWiWYrgsWW",
  "WuWfmWWyyb90aWmWaWeWWWWWaeXWWWYWWWW00YWeWYWbWWWWXWaWmmXXaWWe00nWaWmWWYWmWeaWmWWieW00Zx",
  "/d/v/m////y/t+Y/zyt//lV00004829A"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_forward_dense_roundtrip : x64Isa.Hints := _decH #[
  "cU2707092929121H14101114046F0F3505061305040A4308160A04040A03030A0A290A0L0A2L0A0A0A0A6B",
  "0A2A3308160A04040A03030A0A1A2C0A16450D0A49140A49150E0A0A08040456030C3B083C030A0E0A6B08",
  "0A1C0A03085B0A0E0A38030A0E0A00031B0B1106180A44060B0B180A400A0A0ES4050E0A740A264H370505",
  "0H04040E040C061A02080A0202080A22082808330308060C0625040B0E3903040604090C06230825050704",
  "040E040C06100A0A02080A0202080A100A120H2808330308060C062504000A0B0E39030406000A04000A09",
  "0C062308000A100AX30000000314D0100006O1OM774DIHG21F6010094DKKG277O1OMRNM0IH3B4C90300A4D",
  "KKG277O1OMRNM0IHUC2BJA0201CX3F4DKKG277UCXC5M0IHO1OMRN2B4C0200FTIX3F4DKKG277UCXC5O1OMXD",
  "ORNXBGM0IH2J4FaW020FEYKBYLFYLJ4DKKG277UCXC5M0IHO1OMRN14E01096ZCF4PIH77G2OM0600007O1OMZ",
  "CF774PIHG210701018O1OMZE0ZCF774PIHG21D801009O1OMZE0ZCF77ZI54PIHG21D9X01079a94OMZE0a2DZ",
  "CF774PIHG228590200Aa94O1OMZE0a2DZCF774PIHG23J58A0301Ba94aO5aNJOMZE0a2DZCF774PIHG23831B",
  "0303Ca94aO5aNJOMZE0a2DZCF774PIHG2b112C8C02079bV3a2DOMZCF77a354PIHG21090100BbV3a2DOMZCF",
  "77a354PIHG2c00c4114BXW0100BbV3a2DOMZCF77a35c00c414PIHG23B8CBa032654DO1OMZCFIH0500007ZC",
  "F4DIH77G2O1OM14701007ZCF4DIH77G2O1OM1470104000000044DO1OMZCF104010174DO1OMZCFe80eG7eCH",
  "07Z000014D01000184DO1OMZCFe80eG7eCHeI508d0002B4DO1OMZCFe80eG7eCHeJHeI5eN4eOC0Bh0000B4D",
  "O1OMZCFe80eG7eCHeJHeI5eN4eOC0Bh0006G4DO1OMZCFe80eG7eCHfG8f52eJHfE3eI5f6Bf6JeOCeN40GZZ0",
  "00614D01000174DO1OMZCFe80eG7gC507Z0003A4DO1OMZCFe80gD7gC5gH4eG7gIC0Ag0000A4DO1OMZCFe80",
  "gD7gC5gH4eG7gIC0Ag0008E4DO1OMZCFe80hE8h32gD7hC3gC5h4HeG7gICgH40EYu000S02081N2302023541",
  "2374C2324122C5123341436434712325V224472255B4247252522468232512324XC231802318XF22206232",
  "C1422032CX52220F2220XA22203428122004281220ZI232CF22C2D22522XP52Y652aoWWWcWWWWWdWWWuWki",
  "mWWWWWWWWmWiWWWZmWcWZpaWWWWWWZtWgWkyWZttlk+zuWWyYWeaaWWWkWWyYXuWWWyZmWWdmXyZmWWWaWWWpW",
  "WzuWWcWWcWWWfmYXvurgpc10enWWnYWmWmeeWYWWWXYWWaemWWYWXYXWeaWWmWWWgWWnWWWWWWaWWeWWWWWWWW",
  "XWWmaWXWWaWWYWWWmWeWWWWWYWmaWXWWWXXWmYWWWeWYaYWeYWeXWWWWmWWWWWW00aWmWenWfWeaaWXaWWWmeY",
  "YaYaWWWWnWmaYWWfWWWXWeeaeWWYWYWWbWWWWWWWWmqWeYWmmWYqWXgWWeWbeWWeWneeYYWmXWWmmgXXWYaWXY",
  "nebXebWmmXWeWWWWae80YaWWWWXYWWencaWWWWWWWYWWWaeWWWnWYafnWWWWWWaXoWWWceWnopbcgimWWiWmWW",
  "XaWWcWWiWWeWWWiXqWWXmWiXWWWWWWWeXWWimWWWWWWWWaWmWWumWWWW00///p+l/cy/b/lpp/yp//+llxxpxt",
  "///+j+/tv//a///z/lltl//x/v//m///////++p/lv++//wZ/zh+ld/qd//l+jdlvx+/z/+k/eyb/xt/zwzlrz",
  "lqkY/z/l////tlF00096829AB0"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_reconnect_irredundant : x64Isa.Hints := _decH #[
  "Z924129206390H0H033F000C08050A6B0B050A16050A36180A361A020202020212190E323Q12323Q040A03",
  "02020F020714380804040E040306110A0A02050A0202050A110A12052C0C3B0B0C06030E5504010A0B0E39",
  "4905020E010A02010A09030E550C010A110A020AF0000000038P6I4D2243020288P6I4DUFPHQ3V0L4128X8",
  "10398P6I4DUFPHQ3V0L4K2189X8100A8P6IL4UFQ3K2X0C4DPHV015AO1044Y528P6I4D0400027Y5J8P6I4DU",
  "FPHQ307YG0007Y5J8P6I4DUFV0PH07G0009Y5J858P6I4DUFPHQ3V0149b01038Y5J8P6I4DUFZ27V0PH118XG",
  "1004Y5J8P6I4D040001AY5J8P6I4DUFZ27V0PHZ31Z880AnG003DY5J8P6I4DUFZ27V0PHZ31Z98Z88ZE3ZD40",
  "DXXG000DY5J8P6I4DUFZ27V0PHZ31Z98Z88ZE3ZD40DXXG008HY5J8P6I4DUFZ27V0PHZ31aACZV2Z98a8Ma05",
  "Z88ZE3ZD40HqXG00802081D23161233472233Y4432623332241YL2305YV23261YA51ZsWWWWWZuyWWZsWZpa",
  "WWWWWWWXuWWWkyZtWeWWkWdWaZ+WkWml/A0YWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWWeWWWWfWWXWmWeWWWW",
  "WYWWW00XWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWWamWaWamWWmeeafWWmWXXWW00XoaWWWWWuaeWXoafnWWWW",
  "WWWWmyYWWYkWoWWWmYWXWWfoWceWWW00z/v/d//cy/b/tz+kl//a///px++y+z////o//t/s/+k/dltiZ+l/zz",
  "//V00046829AB0"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_scan_literal : x64Isa.Hints := _decH #[
  "a66214181B1B4404330309000A46040D042A460F04040D0E1E04040H032A6F00160E27000H070505041609",
  "163D0A06243439020A2Q09020A043609020A0F0F0F0D0F0C060A0E14343904544439045444390454443904",
  "52040E1A0A123439045F0A0A71090A090A510A510A0A210A0F360F060A360A460A6801050A1A040EA5080E",
  "0A350A040423M001400101COIIB4PGR7NCM8S6TA25UE8T31DCqG100DOIIB4PGR7NCM8S6TA25UE8T3V024DD",
  "qG2046XR3IB4PGR7NOI4H01O6G400CXR3IB4PGR7NOICM8S6TA25UE84H41OCXeG404IYEHYD0Y2OXR3IB4PGR",
  "7NOICM8S6TA25UE8Y11YC7Y5F0Icga0003IYEHYD0XR3IB4PGR7NOICM8S6TAG5UE8Y2OY11YC7Y5F2D5IcbY0",
  "200ME8YH5YEHYD0Y11Y2OXR3CCCM7N8SIB6TAG5UYRD4PGROIYIJYC7Y5F2K2MZnqm0209JZUCE8YH5YEHYD0Y",
  "11Y2OXR3CM7N8SIB6TAG5UYRD4PGROI1FJXqm0100KZUCE8YH5YEHYD0Y11Y27Y2OXR3CM7N8SIB6TAG5UYRD4",
  "PGROI1FKZfW0100JZUCE8YH5YEHYD0Y11Y2OXR3CM7N8SIB6TAG5UYRD4PGROI12JXqm0103KZUCE8YH5YEHYD",
  "0Y11Y2OXR3CM7N8SIB6TAG5UYRD4PGROIa220KXqm0001KZUCE8YH5YEHYD0Y11Y2OXR3CM7N8SIB6TAG5UYRD",
  "4PGROIa220KXqm0001KZUCE8YH5YEHYD0Y11Y2OXR3CM7N8SIB6TAG5UYRD4PGROIa220KXqm0001KZUCE8YH5",
  "YEHYD0Y11Y2OXR3CM7N8SIB6TAG5UYRD4PGROIa220KXqm0004LZUCE8YH5YEHYD0Y11Y27Y2OXR3CM7N8SIB6",
  "TAG5UYRD4PGROIc8F0LZfW000H4eAO4C4Pe7H0400018eAO4Pe7HXR3GR7NOIIB118X01008XR3IBeAO4Pe7HG",
  "R7NOI2518Y02028eAO4Pe7HXR3eN1GR7NOI08Y00009eAO4Pe7HXR3eN1GR7NOIIB159Y01009eAO4Pe7HXR3e",
  "N1GR7NOIIB159Y010R12376323AC323954630428922742387563343B331172293N22234414Z/////V36404",
  "14Z/////V364X023462632416Z/////V356X8235422241A2264YU2264Q2264E226442363042643630414Z/",
  "////U364XC2240H23690414Z/////U364XT224314269237422114X051052A51052XviWcWXgrhWWWlWWWyWd",
  "WZWWkuWzmWWkuWdukyWWX+Ztn+Ztn+Ztn+ZtWWWWWWyWZWdkWdaaWufmuWWdmXyWklgL0YWaWWWWWemWWmeWmW",
  "YWYaWWeWXWmWWmWXWWaYWWeWWWeWWWeWWWeWWaWWeoWeWaWWWWWWWWWWWWWWaWXWWWW00XWYmWWWYaeWYebWge",
  "XWXYWWaWWqgWWgWWmWYnWWaWWWaWWWaWWWaWXYmWafWaqYeWYmfeWYmXWaeWYWWoWWW00mmYWeWWXXWWbWWWaW",
  "XWXWWceWimWWceWWuYkWWmcWpucWpucWpucWpmWXWWWaWWWWdWZWWmeWmWmXWmeaWcbW00X///y/ul///vtd/x",
  "lr/flz/zx//t/+th//f/+//wy//t///t///t///t/yw//pj/odvl/w/jl/w/z/talxZ+x///V000C6829AB0"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : x64Isa.Hints := _decH #[
  "cU341117121F0D0D0D0430160AB6053Q0V050E24343Q09030V05020A041404020402060E15353905554539",
  "05554539055545390554050E1A15353905540A190B55063434630A0B05020A362904321609022906040219",
  "06050H0A260E123222422242224224020E1A1232240A041404020432060E15353905554539055545390555",
  "45390554050E1A15353905540A190429040276223206040A0523040A1E0909090E124B025B025B025B0402",
  "0E0A1245040A1904003404011F1909044404000411144A19280D120E041904140400040821144A19280D12",
  "0E04190414040004XA001400102BB7ID4C4JDO757K585P91FF2N0Bi02106B7IDX504C4JX4N06X0000CX504",
  "C4JDO91IDX4NB77K585PFF1HCXo0100CB7IDX504C4JX4NDO7K585P91FF252Cv02054Y62B7IDX5014401004",
  "Y62B7IDX5014401004Y62B7IDX5014401025Y62B7IDX50Y940500015Y62B7IDX50Y940500015Y62B7IDX50",
  "Y940500015Y62B7IDX50Y940500035Y62B7IDX50aE40500026B7IDX504C4JX4N06X0000C4C4JX50IDX4NFF",
  "7K585PB7DO911HCiG101Db0HX504C4JIDX4NB791585PFF7KDO1GDv0100Db0HX504C4JDO91IDX4NB77K585P",
  "FF32B5DZa0302AX504JIDX4NB7915PFF7KDO2H3AY8200DbUGX504C4JIDX4NB791585PFF7KDO25HDv0201Fc",
  "25X504C4JIDX4NB791585PFF7KDObUGc3H12Fv0101Fc25X504C4JIDX4NB791585PFF7KDObUGc3H12Fv0105",
  "EX504C4JIDX4NcQHB7cR391585PFF7KDO14EXmG100EX504C4JIDX4NcQHB7cR391585PFF7KDO14EXmG100EX",
  "504C4JIDX4NcQHB7cR391585PFF7KDO14EXmG1084eM2B7IDX5014401004eM2B7IDX5014401004eM2B7IDX5",
  "014401025eM2B7IDX50eP40500015eM2B7IDX50eP40500015eM2B7IDX50eP40500015eM2B7IDX50eP40500",
  "035eM2B7IDX50gU4050003D4C4JX50IDX4NFF7K585PhGHB7DO910DiG001C4C4JX50IDX4NFF7K585PB7DO91",
  "13CiG100D4C4JX50IDX4NFF7K585PhGHB7DO91243DiG208DiG3B7ID4C4JDO7K585P91FFX4NX500DYi0000D",
  "iG3B77K585PIDX4NX50FF4C4JDO9114DYO100DiG3B77K585PIDX4NX50FF4C4JDO9114DYO10734C4JkO1143",
  "010034C4JkT403000434C4JlL1143010034C4JlQ403000X10431C321C235432235E4366374b82245522662",
  "2345D227662345N2245143333063223302260023340203422243442122C112233342122C102212242122C1",
  "042122C1cQ42122C1042122C1YM2245222673237492374A42C124552212Q2212M2212K22120YXXWWunjeWe",
  "YWXnYwmhmWmZmaWdmWZyln+dmWWWiWdWclmiWZydkWWduk+duk+duk+dukyWZmeWcyWWc+jyxvtWWWWWWWXuWu",
  "WljuZyWX+ZtWWZydlZydlZydlZydkWWYWWZtWWyZ/uhmgL0eYaWYWWWWmaeWWWWWWWWWaWWmWWWWWWWWWeWeWW",
  "WWXWYWWmWaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWWfWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWWmWWmW",
  "XWWWWWWmWWWWW00XYWWWWWWWYaWWWWqWWWeYWWgWWWWWWWrgaWamXWWWmnWWeWYaWWmWWWmWWWmWWWmWamWWXW",
  "WXYWWWWWWWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWeWYeWWmaWWnWeWYmWW00eWWWeWWWYWWWWmWWYX",
  "mWWXuWWXeXWsYuhXeWWWcWZmWXmYWWiXdWYWuYlWuYlWuYlWuYkWWYWWYkWXYla+fypmWWWWWWWyWWWdWyXyWW",
  "cWpmXWiXdmiXdmiXdmiXdWWmWWWpmWaWpWXoW00l//xt/zx////tl/xt///+d///lv//X//////+mZp/o/z//+",
  "+y//l/xp/+///+///+///+//o///y//zv///////yz+eyls/zx+f///l/kl/t/zv//l///l///l///l/vl/+gt",
  "/+n/l/w///V00086829AB0"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 152),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_forward_connect_subsumer : x64Isa.Hints := _decH #[
  "YN34110H0H0H47160A543804560C0A1903440435050902050A460304042A460B0404030E130E040F090D0F",
  "0C0A260A070412020E121B061A050C0A15050C0A331C2505310105060B0E55020F0E394901140E04090B0E",
  "5105B000000023405MH72DF36200540915MH7CH3DFC5C303940915MH7CHPCU8NDOF139YC101B40915MH7CH",
  "PCU8NDOFXN2XO5243BYC2040000002140010001440YPDYT75M04C002740YU45MYT7Z42YPDZ6B07C000740Y",
  "U45MYT7Z42YPDZ6B07C006B40a15ZL3YU4ZV15MZNCYT7YPDZ6BZ420BbG005020A1I230CaL22C0O22C0N22C",
  "04Y151052A51052YeWdiWWaW+dWWkuWkjiWYWWWqaWWWWWXyWlWXvyeX+kiby50YWfXWWWWXWWeWWWXWWWWWW0",
  "0nWmXWeaWWXaWWWXWaaYXWammWYWWmWaeWWmoWWXeW00ZaeWWWcXYWcencaWWWWWWWmWWWWWeaYXWWuqWWcdWW",
  "v00d////+j+/z/lp//yp///z/ttxz/s+fdvZ+u/tl/++h//zl/V00016829AB0"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_collect_and_sort : x64Isa.Hints := _decH #[
  "aB231C1418140422063B0B073D0H0001040A6505040A16040A36110A361A02020202021019020A0E020A16",
  "0732323Q09050A02560201050A0702020D02020A1A020A0E020A0A020A24020A1E2E12A50C0E0A350A0C0C",
  "0E3B5B0A8B5B0A8B5B0A8B5B0A550B0E0A3B5B0A050A550A4B050D0A35410A0D0A3B0B0A0D0A2B0B0D0A0E",
  "4545454502050E0A45020AQ04C8FJ634F144010064F63C8FJAM8C32P560301BLP4F63TDOBUHC8FJAM8CP71",
  "0BXW8103CLP4F63TDOBUHC8FJAM8CP7K211CXW8100DOBP7LP4F63TDK2V0C8FJUHAM8C14DX2108BLPY404F6",
  "3TDOBUHC8FJAM8C17BG111BLPY404F63C8FJAM8CTDOBYF70BXe0000AY404F63C8FJAM8CLPUHTD11Am0100D",
  "LPY404F63TDOBYF7UHC8FJA4AM8C215DYG20C1ZV40100025a5263C8ZV4FJ0500005ZV4C8FJa52631550100",
  "5ZV4C8FJa526315501035a52ZV4aQC63C80500005ZV4a5263aQCC815501005a5263aQCC8ZV415501016a52",
  "63aQCC8ZV4aS50600016a5263aQCC8ZV4aS50600016a5263aQCC8ZV4aS50600016a5263aQCC8ZV4aS50600",
  "065ZV4a52aQC63C80500005a52ZV4aQC63C82D5502013ZV4C8aQC0300005ZV4a52aQC63C81D501053ZV4C8",
  "aQC12301003ZV4C8aQC123010702091823045232414130313aD4242261E2314XD22122Y551XN51yWXy+ldW",
  "WZWXuW+uWiW/WZwuWZydrv+Zwy/Xzklm+sWWiWYrgseuWcWWWWWWWWlmWkyWeWWeWWkWdWaZ+WkWcgL0mWeWWW",
  "WWWeWaWXWWWmWeWaWWWmWXWWWWmWWWeWWWaWWWaWeWWWWYYaWeYWmaWWmWXWWWXXWeWWXWmWeWWWWWWWW00eWb",
  "WWWWWYaWYeWoWWeWaWYeWWgWWmWWWeWWWaWWWYWWaYWbWWWWXXYWanafYWWeWWomWWmoamWWmeeafWWmWWmW00",
  "micZWWWfWWuWkeWaWZWXuWXWiZmucXuiZWycXmkWXWaWmWWYWWWYWWWWWaWXXmWYkWWWWWWmYWXWWfoWceWW00",
  "dd/m/////xmZul+h//d/p/vl//X/+////l///t///x//tv/m////zzx/sztjx//a/+e//++xs/+k/dltiZ+l/+",
  "//V00036829AB0"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : x64Isa.Hints := _decH #[
  "c1292F144A192801120E041914191H174919481406040200001919590F0A06191929191518060EK2030E0A",
  "520A1404000A44040B0B29030A3F06030A223202020A0C0A030A24190C0A030A040C0A030A24063101003F",
  "0H0B0H020A6303020A16020A36130A361A04040404041216040A04190E040A3331040F040A2C190B0C1603",
  "0C140A040A2C190H0C16030C040A06040A243C04040A030A040A20190H00160C00030A040A261A2E1F043A",
  "192801120E04191406041218060EK4050E0A540A2604R00140010224D5002000034D9F50143010034D50E4",
  "0300055V14DUPX47X2H1F5010054DX47X2HV1UP2F0502037XN04DX47X2HV1UPXCF0700072UP4D1H201028Y",
  "9FUP4DV1X47X2HYF5YH80800008Y9FV14DYH8YF5UPX47X2H12801008Y9FV14DYH8YF5UPX47X2H128010554",
  "DX47UPYF5YH810501007UP4DV1X47X2HYF5YH820370203AUP4DV1X47X2HZP3a8FYF5YH8ZVB20CAY020A54D",
  "X47UPYF5YH834MC50301AbDM4DX47UPbLFYF5YH8bECbH0bG112AeG103BbDM4DX47UPbLFYF5YH8bECbH0bG1",
  "bC413BeG100CbDM4DX47UPbLFYF5YH8bECbH0bG1bC4bNB12CeG1098cS24DX47UPYF5dE1YH8dGF1M8b01048",
  "cS24DX47UPbLFYF5YH8bG12B38G20824DfGH02000224DfGH02000034DfPFfGH143010034DfGHfS40300041",
  "4D01000034DgI8gG2143010034DgI8gG2143010D040AC081X6231402024N230CM22C0b6230AZ3225062305",
  "D2270A2300O2305K2300622411fI51XmZuWdxz++WbWmmWieqmiemWXYuWWkWWWahWWYbmZtWXWXWWXuWyWmlu",
  "XuWmWWWYuWWkWXuXmuXWlWW/ltxuWqememWZyemWZXZreaaWZYbr00XWWmWWWWWXWWWWaXYWXXWXWWWWmWWYWm",
  "WWaWWWaWWaWXWWWaYWXWWWWWWWXWWmWWmWWYWXWWWWaWYWWWWWWaXYXYamWWWWXWWeWWWWXWemW80mWgWWWWWa",
  "mWXWWWnWWmnWoWWWfaWXaeWWYeWWYWWYgWoWWYXXWnaWYWWYWoWfaWfaWXaWoWWmYWXeWWWWWoWnWnYeaWnWWW",
  "YaWXWeWWaeW10eXWuicYWWWWWWaWWWWWWWWWeWWdWWWWXWWWWmXpWWWWWYWeWaWXceWvWWWWWWeWWdWWuWaeWW",
  "XWaZXmueWWWWWWWWiWaWXWWWWWWWXWWW00Zx+l/X/////o/xzx/+z/+kz+vxt/it/ztlk/xltlx//xh+x/vxyz",
  "+zmlv//x+f/at/at/yt+h/+/v/yd////+h+z+zxdt+z+//xt/z/k//tl/T00026829AB0"]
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
