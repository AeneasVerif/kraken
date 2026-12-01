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
  (.slot 5 .w64), (.flag CondCode.le), (.slot 1 .w64), (.slot 6 .w64), (.slot 0 .w64),
  (.flag CondCode.g), (.slot 9 .w64), (.slot 7 .w64), (.slot 8 .w64), (.slot 11 .w64),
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
  "cM2707092929151B14121H14043A3201380806041C08030A430C160A02020A00030A0A290A0L0A2L0A0A0A",
  "0A6F0A2A330C160A02020A03030A0A1A240644021A49020D0E0A0A0C040456030D3B0C330D0A0E0A6B030A",
  "1C0A0D035B0A0E0A330B0A0E0A00034B16380A143C0A0A0ES4020E0A740A26473005050704040E040C061A",
  "02080A0202080A22082808330308060C0625040B0E3903040604090C06230825050004040E040C06110A0A",
  "02080A0202080A110A12072808330308060C062504010A0B0E39030406010A04010A090C062308010A110A",
  "X20000000384DKIG577OHRKMMIB3F248030074DOHSFIB77G5T207000294DKIG577OHRKMMIBU42F290201BX",
  "41KIG577U4XE8MMIB4DOHRK2F0B0200DX41KIG577U4XE8OHXFNRKXDGMMIB4D2F2Dm020FDYMFYN0KIG577U4",
  "XE8M1MMIB4DOHRK12D01076SF4OIJ77G5OH0600006OHSF774OIJG510601018OHZI4SFZE0774OIJG5128210",
  "08OHZE0ZK2SF4OIJ77G50800059a24OHZE0ZK277SF4OIJG52C8902009a24OHZE0ZK277SF4OIJG53M819030",
  "1Ba24aH8aGMOHZE0ZK277SF4OIJG533D1B0303Ca24aH8aGMOHZE0ZK277SF4OIJG5aQ12D3C02079bO3ZK2OH",
  "77SFZSD4OIJG51C90100BbO3bTBZK2OH77SFZSDbPC4OIJG514B2100CbO3ZK2OHSF4OIJ77G5ZSDbPCbTBbU4",
  "0CXW000444DOHSFIB0400006SF4DIB77G5OH14601006SF4DIB77G5OH1460104000000034DOHSF113010164",
  "DOHSFdQ1e20dU706XG00014D01000174DOHSFdQ1e20dU7e4507ZG002A4DOHSFdQ1e20dU7e57e45e94eAC0A",
  "bG000A4DOHSFdQ1e20dU7e57e45e94eAC0AbG006F4DOHSFdQ1e20dU7f28eN2e57f03e45eOBeOMeACe940FX",
  "nG00614D01000164DOHSFdQ1e20fU506XG00394DOHSFdQ1fV0fU5g34e20g4C09b000094DOHSFdQ1fV0fU5g",
  "34e20g4C09b0008D4DOHSFdQ1h08gL2fV0gU3fU5gM7e20g4Cg340DXi000I02081O233414354316J2263543",
  "67341O22616226472263H2276XF430832504308325XC231112311YS428025204280252ZI231CF22C1D2251",
  "2XU52Y652YfWWWZWWWWWZmWWiWdceWWWWWWWWeWcWWWXuWZWXvoWWWWWWXxmbWdkWXxxttlkyWWkadWyWWXuWZ",
  "medWWWZmkWWWlWkWWaWWWpWWzuWWcWWcWWWfmYWyyWrgpc10aemWenWeWeaaWXWWWWnWWYaeWWXWWnWmaYWWeW",
  "WWbWWemWWWWWYWWaWWWWWWWWWmWXWeWWmWWeWWYWXWWWWWWeXWeWWXWmYWWWWWWWYWeYWeXWWWWWWWmWWWW00Y",
  "WeWaemamaYYWWoWWWeaXXYXYWWWWemeYXWWamWWWmaaYaWWXWXWWYmWWWWWWWegWWmaWWgmWbeWXWWrWWXWYbW",
  "maWaWmgXXWYaWXYnebXebWmmXWaWWeWWae80XYWWWWWnWWaepYWWWWWWWXWWWYaWWWemXYaumWWWWWYWvWWWZa",
  "WevfopbceWWcWXWimWWuWXmWXWWWXmcmWWZWaWWWWWeXWWimWWWWWWWWaWmWWieWWWWW00X///v/d/pklo/tvv",
  "/+f///dtzzvzx////c/lxy//ol//+/ttxt//z/y//ul///////lf/+/t//el/rlvy/+m//z/vq+/t/t+/eyb/x",
  "t/zwzlrzlqkY/z/t//l//tlF00086829AB0"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_flush_binary_watches_impl", [i64], []), 264)]

@[expose] def hint_kissat_forward_reconnect_irredundant : x64Isa.Hints := _decH #[
  "Z724129506390H0H0C3F000803040A6B0B040A16041A36040A050404050515190E343P12323P040A0C0404",
  "0F040714380804040E040306110A0A02050A0202050A110A12052C0C3B0B0C06030E5504010A0B0E394904",
  "040E010A04010A09030E540C010A110A050AF0000000048M646I4D2524020288M6I4DUFPHQCV0L2158X810",
  "3AX08K58M6IL2UFQC4DPHV014AZ0100A8M6I4DUFPHQCV0L2XH4K50AX80024XV58M6I4D0400027XVJ8M6I4D",
  "UFPHQC07YG0007XVJ8M6I4DUFV0PH07G0009XVJ858M6I4DUFPHQCV0149b01038XVJ8M6I4DUFYS7V0PH118X",
  "G1004XVJ8M6I4D040001AXVJ8M6I4DUFYS7V0PHYT1Z280AnG003DXVJ8M6I4DUFYS7V0PHYT1Z38Z28Z83Z74",
  "0DXXG000DXVJ8M6I4DUFYS7V0PHYT1Z38Z28Z83Z740DXXG008HXVJ8M6I4DUFYS7V0PHYT1a4CZP2Z38a2OZQ",
  "5Z28Z83Z740HqXG00702081F4316334Y322C33226102323YK2305YV23231Y151diWWWWWdnuWWdiWdceWWWW",
  "WWWZmWWWzudkWmWWkWaZ+WkWml/A0aWenWWXYaXWWmaYYWWXWWWWnWWYaeWWWWWmWWWWoWWXWmWWWWWYWWW00Y",
  "WaWmWWnYWoWeYXXWWWoWWWeaXXYXYWWWWfWWeWfWWWmefWWmWXXWW00ZaeWWWWXmemWZaepYWWWWWWWXXuaWWa",
  "yXaWWXWYWWfoWceWWW00Xx/p+l/+jv+h/lxyy//+f///dtzzvzx////b//l/j/y+/liZ+l/zz//V00046829AB", "0"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_scan_literal : x64Isa.Hints := _decH #[
  "a66214181B1B4404330309000A46040D042A460F04040D0E1E04040H032A6F00160E27000H070505041609",
  "163D0A06243439020A2P09020A043609020A0F0F0F0D0F0C060A0E14343904544439045444390454443904",
  "52040E1A0A123439045F0A0A71090A090A510A510A0A210A0F360F060A360A460A6801050A1A040EA5080E",
  "0A350A040423M001400101COIIB4MGQ7RCO8S6TA25UE8T31DCqG100DOIIB4MGQ7RCO8S6TA25UE8T3V024DD",
  "qG2046XR3IB4MGQ7ROI4H01N6G400CXR3IB4MGQ7ROICO8S6TA25UE84H41NCXeG404IYEHYD0Y2NXR3IB4MGQ",
  "7ROICO8S6TA25UE8Y11YC7Y5F0Icga0003IYEHYD0XR3IB4MGQ7ROICO8S6TAG5UE8Y2NY11YC7Y5F2D5IcbY0",
  "200ME8YH5YEHYD0Y11Y2NXR3CCCO7R8SIB6TAG5UYRD4MGQOIYIJYC7Y5F2K2MZnqm0209JZUCE8YH5YEHYD0Y",
  "11Y2NXR3CO7R8SIB6TAG5UYRD4MGQOI1FJXqm0100KZUCE8YH5YEHYD0Y11Y27Y2NXR3CO7R8SIB6TAG5UYRD4",
  "MGQOI1FKZfW0100JZUCE8YH5YEHYD0Y11Y2NXR3CO7R8SIB6TAG5UYRD4MGQOI12JXqm0103KZUCE8YH5YEHYD",
  "0Y11Y2NXR3CO7R8SIB6TAG5UYRD4MGQOIa220KXqm0001KZUCE8YH5YEHYD0Y11Y2NXR3CO7R8SIB6TAG5UYRD",
  "4MGQOIa220KXqm0001KZUCE8YH5YEHYD0Y11Y2NXR3CO7R8SIB6TAG5UYRD4MGQOIa220KXqm0001KZUCE8YH5",
  "YEHYD0Y11Y2NXR3CO7R8SIB6TAG5UYRD4MGQOIa220KXqm0004LZUCE8YH5YEHYD0Y11Y27Y2NXR3CO7R8SIB6",
  "TAG5UYRD4MGQOIc8F0LZfW000H4eAN4C4Me7H0400018eAN4Me7HXR3GQ7ROIIB118X01008XR3IBeAN4Me7HG",
  "Q7ROI2518Y02028eAN4Me7HXR3eN1GQ7ROI08Y00009eAN4Me7HXR3eN1GQ7ROIIB159Y01009eAN4Me7HXR3e",
  "N1GQ7ROIIB159Y010R12376323AC323954630428922742387563343B331172293N22234414Z/////V36404",
  "14Z/////V364X023462632416Z/////V356X8235422241A2264YU2264Q2264E226442363042643630414Z/",
  "////U364XC2240H23690414Z/////U364XT224314269237422114X051052A51052XviWcWXgrhWWWlWWWyWd",
  "WZWWkuWzmWWkuWdukyWWX+Ztn+Ztn+Ztn+ZtWWWWWWyWZWdkWdaaWufmuWWdmXyWklgL0YWaWWWWWemWWmeWmW",
  "YWYaWWeWXWmWWmWXWWaYWWeWWWeWWWeWWWeWWaWWeoWeWaWWWWWWWWWWWWWWaWXWWWW00XWYmWWWYaeWYebWge",
  "XWXYWWaWWqgWWgWWmWYnWWaWWWaWWWaWWWaWXYmWafWaqYeWYmfeWYmXWaeWYWWoWWW00mmYWeWWXXWWbWWWaW",
  "XWXWWceWimWWceWWuYkWWmcWpucWpucWpucWpmWXWWWaWWWWdWZWWmeWmWmXWmeaWcbW00X///y/ul///vtd/x",
  "lr/flz/zx//t/+th//f/+//wy//t///t///t///t/yw//pj/odvl/w/jl/w/z/talxZ+x///V000C6829AB0"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : x64Isa.Hints := _decH #[
  "cU341117121F0D0D0D0430160AB6053P0V050E24343P09030V05020A041404020402060E15353905554539",
  "05554539055545390554050E1A15353905540A190B55063434630A0B05020A362904321609022906040219",
  "06050H0A260E123222422242224224020E1A1232240A041404020432060E15353905554539055545390555",
  "45390554050E1A15353905540A190429040276223206040A0523040A1E0909090E124B025B025B025B0402",
  "0E0A1245040A1904003404011F1909044404000411144A19280D120E041904140400040821144A19280D12",
  "0E04190414040004XA001400102BB7ID4C4JDN757K585M91FF2R0Bi02106B7IDX504C4JX4R06X0000CX504",
  "C4JDN91IDX4RB77K585MFF1HCXo0100CB7IDX504C4JX4RDN7K585M91FF252Cv02054Y62B7IDX5014401004",
  "Y62B7IDX5014401004Y62B7IDX5014401025Y62B7IDX50Y940500015Y62B7IDX50Y940500015Y62B7IDX50",
  "Y940500015Y62B7IDX50Y940500035Y62B7IDX50aE40500026B7IDX504C4JX4R06X0000C4C4JX50IDX4RFF",
  "7K585MB7DN911HCiG101Db0HX504C4JIDX4RB791585MFF7KDN1GDv0100Db0HX504C4JDN91IDX4RB77K585M",
  "FF32B5DZa0302AX504JIDX4RB7915MFF7KDN2H3AY8200DbUGX504C4JIDX4RB791585MFF7KDN25HDv0201Fc",
  "25X504C4JIDX4RB791585MFF7KDNbUGc3H12Fv0101Fc25X504C4JIDX4RB791585MFF7KDNbUGc3H12Fv0105",
  "EX504C4JIDX4RcQHB7cR391585MFF7KDN14EXmG100EX504C4JIDX4RcQHB7cR391585MFF7KDN14EXmG100EX",
  "504C4JIDX4RcQHB7cR391585MFF7KDN14EXmG1084eM2B7IDX5014401004eM2B7IDX5014401004eM2B7IDX5",
  "014401025eM2B7IDX50eP40500015eM2B7IDX50eP40500015eM2B7IDX50eP40500015eM2B7IDX50eP40500",
  "035eM2B7IDX50gU4050003D4C4JX50IDX4RFF7K585MhGHB7DN910DiG001C4C4JX50IDX4RFF7K585MB7DN91",
  "13CiG100D4C4JX50IDX4RFF7K585MhGHB7DN91243DiG208DiG3B7ID4C4JDN7K585M91FFX4RX500DYi0000D",
  "iG3B77K585MIDX4RX50FF4C4JDN9114DYO100DiG3B77K585MIDX4RX50FF4C4JDN9114DYO10734C4JkO1143",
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
  "5105B000000023405OH72DF36200540915OH7CH3DFC5C303940915OH7CHPCU8NDOF139YC101B40915OH7CH",
  "PCU8NDOFXN2XO5243BYC2040000002140010001440YPDYT75O04C002740YU45OYT7Z42YPDZ6B07C000740Y",
  "U45OYT7Z42YPDZ6B07C006B40a15ZL3YU4ZV15OZNCYT7YPDZ6BZ420BbG005020A1I230CaL22C0O22C0N22C",
  "04Y151052A51052YeWdiWWaW+dWWkuWkjiWYWWWqaWWWWWXyWlWXvyeX+kiby50YWfXWWWWXWWeWWWXWWWWWW0",
  "0nWmXWeaWWXaWWWXWaaYXWammWYWWmWaeWWmoWWXeW00ZaeWWWcXYWcencaWWWWWWWmWWWWWeaYXWWuqWWcdWW",
  "v00d////+j+/z/lp//yp///z/ttxz/s+fdvZ+u/tl/++h//zl/V00016829AB0"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_collect_and_sort : x64Isa.Hints := _decH #[
  "a9231C1418140425063B0B073D0H0F00020A6404020A16021A36020A05020205051019050A0E050A160732",
  "323P09050A0256070F050A0202020D02050A1A050A0E050A0A050A24050A1E2E12A50C0E0A350A0C0C0E3B",
  "5B0A8B5B0A8B5B0A8B5B0A550B0E0A3B5B0A050A550A4B050D0A35410A0D0A3B0B0A0D0A2B0B0D0A0E4545",
  "454502050E0A45020AQ04C8FI6341144010064163C8FIAO8C35M260301BLM4163TDOBUHC8FIAO8CP710BXW",
  "8103DVFK5OBP7LM4163TDC8FIUHAO8C12Da8100DLM4163TDOBUHC8FIAO8CP7XG2K50DXW8006BLMXU04163T",
  "DOBUHC8FIAO8C1JBG111BLMXU04163C8FIAO8CTDOBY9J0BXe0000AXU04163C8FIAO8CLMUHTD1FAm0100DLM",
  "XU04163TDOBY9JUHC8FIA4AO8C2F5DYG20C1ZP40100025ZV263C8ZP4FI0500005ZP4C8FIZV26315501005Z",
  "P4C8FIZV26315501035ZV2ZP4aKC63C80500005ZP4ZV263aKCC815501005ZV263aKCC8ZP415501016ZV263",
  "aKCC8ZP4aM50600016ZV263aKCC8ZP4aM50600016ZV263aKCC8ZP4aM50600016ZV263aKCC8ZP4aM5060006",
  "5ZP4ZV2aKC63C80500005ZV2ZP4aKC63C82D5502013ZP4C8aKC0300005ZP4ZV2aKC63C81D501053ZP4C8aK",
  "C12301003ZP4C8aKC123010902021823045233414160316Y5232B2232BXR4243261E2314XD22132XS51XN5",
  "1XuWZvy+kWWcWZmXzmWuX+WdrmWdulhpydrv+Zwy/XziWWuWbgrinmWiWWWWWWWW/WWzuWmWWmWWkWaZ+WkWcg",
  "L0XWWmWWWWWWmWeWYWWXWWmWeWWXWWYWWWXWWWWmWWWeWWWeWmWWWWaaeWmaXWeWXWWYWWWYYWmWWXWmWWWWWW",
  "WW00mWgWWWWWaeWamXaWWmWeWamWWqWXWWWWmWWWeWWWaWWeaWgWWWWYYaWfYeoaWWmWXbWWXXafWWWmefWWmW",
  "WmW00XWuicWWWoWXmWymWeWcWZmWYWudXmiZmucXuiZWyWYWeXWWWaWWWaWWWWWeWYZWWayWWWWWXWYWWfoWce",
  "WW00kl/X/////tWdm/yt/+l/d/o//+Z/z///+////l///t//lp/X////xxt/jxkxt/+f/yn//zztj/y+/liZ+l",
  "/+//V00046829AB0"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : x64Isa.Hints := _decH #[
  "c0292F144A192801120E041914191H175A06191928140604020000190F190F590F0F19191518060EK2030E",
  "0A520A1404000A44040B0B29030A3F06030A223202020A0C0A030A24190C0A030A040C0A030A2406310103",
  "3F0H000H020A6B0B020A16021A36020A04020204041216040A04190E040A3331040F040A2C190B0C16030C",
  "140A040A2C190H0C16030C040A06040A243C04040A030A040A20190H00160C00030A040A261A2E1F043A19",
  "2801120E04191406041218060EK4050E0A540A2604Q00140010224D5002000034D9F50143010034D50E403",
  "000554DX47X2HV1UM2F0502006X8FV14DUMX47X2H0600082UM4D1H201028X8FUM4DV1X47X2HYD5YF808000",
  "08X8FV14DYF8YD5UMX47X2H12801008X8FV14DYF8YD5UMX47X2H128010554DX47UMYD5YF810501007UM4DV",
  "1X47X2HYD5YF820370203AUM4DV1X47X2HZN3a6FYD5YF8ZTB20CAY020A54DX47UMYD5YF834OC50301AbBO4",
  "DX47UMbJFYD5YF8bCCbF3bE112AeG103CbL0bA4bBO4DX47UMbJFYD5YF8bCCbF3bE112CXY0100CbBO4DX47U",
  "MbJFYD5YF8bCCbF3bE1c62bA40CeG0078cK24DX47UMYD5d61YF8d8F1O8b01048cK24DX47UMbJFYD5YF8bE1",
  "2B38G20824Df8H02000224Df8H02000034DfHFf8H143010034Df8HfK403000414D01000034DgA8g8214301",
  "0034DgA8g82143010D040AC081X6231402024T230CO22C0aO230AYQ225062305D2270A2300O2305K230062",
  "2411f351XmZuWdxz++WbWmmWieqmiemWXYuWWkWWWahWWYbmZtWXWXWWWyWedyWyWeWWWXiWWdWWyWuiWmdmWl",
  "txzyWgaeW/XXWWcaeXreaaWZYbr00XWWmWWWWWXWWWWaXYWXXWXWWWWmWWYWmWWaWWWaWWaWXWWWYXWWWWWWWW",
  "mWeWWeWWXWWmWWWYWXWWWWWWYWnWWWWWWYWnYeWWWWXWemW80mWgWWWWWamWXWWWnWWmnWoWWWfaWXaeWWYeWW",
  "YWWYgWoWWXWmoWXWWXWfWaoWaoWWoWfWWeXWWqWWWWWfWemXWYYWWWenaWXWeWWaeW10eXWuicYWWWWWWaWWWW",
  "WWWWWeWWdWWWWXWWWWmXpWWWWWYWaWWpaWimWWWWWaWWZmWiWYaWWWmYXmuiaWWWWWZWWeWYWWWWWWWWXWWW00",
  "Zx+l/X/////o/xzx/+z/+kz+vxt/it/ztlk/xltlx//xh+x/vz++udy//z/a/oh/oh/+h/b//ly/+Z/////b/k",
  "/z/xxz//kzt/z/k//tl/T00026829AB0"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 392),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("kissat_forward_collect_and_sort", [i64], [i64]), 88),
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
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward
