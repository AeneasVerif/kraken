module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rdi, Reg64.rsi, Reg64.rcx, Reg64.rax, Reg64.rdx, Reg64.r9, Reg64.rbx,
  Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r15, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r13), (.gpr Reg64.rsi), (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.gpr Reg64.rax),
  (.gpr Reg64.rcx), (.flag CondCode.nz), (.gpr Reg64.r15), (.gpr Reg64.r8), (.flag CondCode.z),
  (.flag CondCode.c), (.gpr Reg64.rdx), (.gpr Reg64.r9), (.flag CondCode.nc), (.gpr Reg64.r12),
  (.slot 2 .w64), (.gpr Reg64.r14), (.slot 1 .w64), (.slot 0 .w64), (.gpr Reg64.rdi),
  (.slot 3 .w64), (.flag CondCode.le), (.slot 4 .w64), (.slot 6 .w64), (.slot 7 .w64),
  (.slot 5 .w64), (.flag CondCode.g), (.slot 9 .w64), (.slot 8 .w64), (.slot 11 .w64),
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
  "YP2000111213141526470738080908142A5B041901010A260A0B060B19490A015A010A0C36110A350A0A74",
  "050C0A2A040D0A3B160B5B160B5B160B5B160B25040D0A3416050A04250A04050DA40B0D0A340A04041814",
  "1E0A0E0AK001400100870919FB24GD3FHHI1E80102BQ7D3B2X184GLE919F70FHHI2CJB0200BQ7X18B24GLE",
  "D370FHX3KHI9F3C5JB0302GXD4Q7X18B24GLED370FHX3KHI9FX85XCBXG1X9J0GuW0002GXD4X85X9JQ7X18B",
  "24GLED370FHX3KHI9FXG1XH10GmW0002IXD4X85X9JQ7X18B24GLED370FCFHX3KHBHI9FXG1XH10IYWW0004F",
  "XD4Q7X18B24GLED370FHX3KHI9FX85XCBXG11JFuW0102FXD4YGJQ7X18B24GLED370FHX3KHI9FX85XCB0FmW",
  "0005DZ4C4GLEZ5JX18919FQ7B270D3FHHI0D0000DZ4CX18D3B24GLEZ5J919FQ770FHHI15D0100DD3B2Z4CX",
  "184GLEZ5J919FQ770FHHI15D0103ED3B2Z4CX184GLEZ5J919FQ770FHHIZA50E0001ED3B2Z4CX184GLEZ5J9",
  "19FQ770FHHIZA50E0001ED3B2Z4CX184GLEZ5J919FQ770FHHIZA50E0001ED3B2Z4CX184GLEZ5J919FQ770F",
  "HHIZA50E0006D70919FB24GD3FHHILEZ5JX18Z4CQ70D0000D4GLEZ5JX18Z4C919FQ7B270D3FHHI14D0100D",
  "4GLEZ5JX18Z4C919FQ7B270D3FHHI14D0106970919FB24GD3FHHILE09000C0200142322A4303314K2334U2",
  "2504426125372222A2222Q222242222F2222aL22220bWXmWgrguWWZWYuWZXkibvmtcYuWWWlsWWvWZmWlmZc",
  "aWWiWpXqZpmwr90eeemWmXWWWWWWnWYWWmWaWWmWYWWeWWemWWeeWeWYYWXWWmafXWWWWWWWWW00aaWWWeWqWW",
  "WWaWmXaWgWYWWeWXWWaWgaeWWWaWaaXXWWqWeYamnWYWmWXWW00YaWmYWWWeYWXWWeXXWaaWmmYYWeXWWboWWe",
  "WWmmXmWWWWWWWXWmXnWWW00Zpp///d+Z////p+lyt/X/x//l/z//t/XtWltpt/ttzz/+t/lxs+z/x+//z//V00",
  "056789A0B"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_forward_flush_large : x64Isa.Hints := _decH #[
  "X82E0E13151642023B0B060J0A0B0A4801160A04040A2C0A14010DA4010D0A340A04041B1J0A04042A8000",
  "000001400100004B5407E931J401037407E93EJSBJ2B51C701007SBB5407E93EJJ224C702048B5407E93EJ",
  "SBXECJ20800008407E93EJSBXECJ2B514801008407E93EJSBXECJ2B51480101020A11XA52XmXeWiWYrgsWW",
  "WuWfmWWyyb90aWmWaWeWWWWWaeXWWWYWWWW00YWeWYWbWWWWXWaWmmXXaWWe00nWaWmWWYWmWeaWmWWieW00Zx",
  "/d/v/m////y/t+Y/zyt//lV00004789A"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_forward_dense_roundtrip : x64Isa.Hints := _decH #[
  "cN2303092929101J14151714043A3C0C3B0B0604110B080A4801160A05050A0G080A0A290A0L0A2L0A0A0A",
  "0A620A2A3801160A05050A08080A0A1A240644051A49050E0D0A0A0B040456080C3E0B3C0B0A0D0A680C0A",
  "1J0A0B085C0A0D0A3C0B0A0D0A030B4816310A143C0A0A0D06S4050D0A740A264G300B0B0G04040D040J06",
  "1A05010A0505010A25012101380801060J062B040C0D3908040604090J0628012B0B0004040D040J06130A",
  "0A05010A0505010A130A150G2101380801060J062B04030A0C0D39080406030A04030A090J062801030A13",
  "0AX200000003B4E4HKMG0737IO7RNMKIJIF3254B0300A4E4HO7S2IJIF737IG0T50A0002C4E4HKMG0737IO7",
  "RNMKIJIFU4225C0201EX4CKMG0737IU4XEBMKIJIF4E4HO7RN22GE0200GX4CKMG0737IU4XEBO7XFORNXDPMK",
  "IJIF4E4H225GXW020FGYM2YNGKMG0737IU4XEBMCMKIJIF4E4HO7RN15G01077S24HIF737IG0O70700006O7S",
  "27I4HIFG013601018O7ZI4S2ZE37I4HIFG015821008O7ZE3ZK5S24HIF7IG00800059a24O7ZE3ZK57IS24HI",
  "FG02B1902009a24O7ZE3ZK57IS24HIFG03G1E90301Ba24aH1aGGO7ZE3ZK57IS24HIFG03CBEB0303Ca24aH1",
  "aGGO7ZE3ZK57IS24HIFG0aQE2J8C02079bOBZK5O77IS2ZSE4HIFG01C90100BbOBbT8ZK5O77IS2ZSEbPC4HI",
  "FG014B2100CbOBZK5O7S24HIF7IG0ZSEbPCbT8bU40CXW000464E4HO7S2IJIF0600009S24E4HIJIF737IG0O",
  "714901009S24E4HIJIF737IG0O71490105000000044E4HO7S2134010174E4HO7S2dR3e30dVG07Z000024E4",
  "H02000184E4HO7S2dR3e30dVGe5B08d0002B4E4HO7S2dR3e30dVGe6Ge5BeA4eBJ0Bh0000B4E4HO7S2dR3e3",
  "0dVGe6Ge5BeA4eBJ0Bh0006G4E4HO7S2dR3e30dVGf31eO5e6Gf18e5BePCePIeBJeA40GZZ000624E4H02000",
  "174E4HO7S2dR3e30fVB07Z0003A4E4HO7S2dR3g00fVBg44e30g5J0Ag0000A4E4HO7S2dR3g00fVBg44e30g5",
  "J0Ag0008E4E4HO7S2dR3h11gM5g00gV8fVBgNGe30g5Jg440EYu000M0431109122308E23216234414364333",
  "J22345437C352O22336223572234H22C7Y82280V2280R2280F2280X22280642912120429121204291212ZI",
  "2302F2220D22602XU52Y652oeWWWuWWWWWyWWZWXvoWWWWWWWWYWXmWWWkWWuWkimWWWWWWkyXeXxmWk+zzxxt",
  "WWWkadWyWWXuWZmedWWWZmkWWWlWkWWaWWWpWWzuWWcWWcWWWfmYWyyWrgpc10XYaWYaeYWYXXWWeWWWaeWWnY",
  "WWWeWaeaXWmWYWWWXWWYaWWWWWWmWXWWWWWWWWWWmWXWeWWmWWeWWYWXWWWWWWeXWeWWXWmYWWWWWWWYWeYWeX",
  "WWWWWWWmWWWW00mYWXYaXaXWmmWamWWYXWeememWWWYaYWmeWXaWWWaXXWnWWWeWeWWqWWWWWWWXegWWmaWWgm",
  "WbeWXWWrWWXWYbWmaWaWmgXXWYaWXYnebXebWmmXWaWWeWWae80emWWWWaeWXYaumWWWWWWWeWWWnWWWYaWenc",
  "aWWWWWWmceWWWvWYcgiqvfoWWWcWXWimWWuWXmWXWWWXmcmWWZWaWWWWWeXWWimWWWWWWWWaWmWWieWWWWW00l",
  "//+lv/yxpytz+kl/ol//vz/lklk////vtx+/d/yp///tzz+z///l/d/+Z///////ylf/+/t//el/rlvy/+m//z",
  "/vq+/t/t+/eyb/xt/zwzlrzlqkY/z/t//l//tlF00096789A0B"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_flush_binary_watches_impl", [i64], []), 264)]

@[expose] def hint_kissat_forward_reconnect_irredundant : x64Isa.Hints := _decH #[
  "Z7241595063907070J3E000108040A6C0C040A16041A36040A050505050515190D343Q15353Q040A0J0404",
  "0E040G14310104040D040806130A0A050B0A05050B0A130A150B2J0J3C0C0J06080D5J04030A0C0D394904",
  "040D030A04030A09080D540J030A130A050AF0000000048H646K4225B4020288H6K42UEP7QJV0LB158X810",
  "3AX01K58H6KLBUEQJ42P7V014AZ0100A8H6K42UEP7QJV0LBXH4K50AX80024XV58H6K420400027XVF8H6K42",
  "UEP7QJ07YG0007XVF8H6K42UEV0P707G0009XVF8B8H6K42UEP7QJV0149b01038XVF8H6K42UEYSGV0P7138X",
  "G1004XVF8H6K42040001AXVF8H6K42UEYSGV0P7YT3Z210AnG003DXVF8H6K42UEYSGV0P7YT3Z31Z21Z88Z74",
  "0DXXG000DXVF8H6K42UEYSGV0P7YT3Z31Z21Z88Z740DXXG008HXVF8H6K42UEYSGV0P7YT3a4JZP5Z31a2IZQ",
  "BZ21Z88Z740HqXG00802071D231312334XR23237224332251YL2306YV23231Y151diWWWWWdnuWWdiWdceWW",
  "WWWWWZmWWWzudkWmWWkWaZ+WkWml/A0aWenWWXYaXWWmaYYWWXWWWWnWWYaeWWWWWmWWWWoWWXWmWWWWWYWWW0",
  "0YWaWmWWnYWoWeYXXWWWoWWWeaXXYXYWWWWfWWeWfWWWmefWWmWXXWW00ZaeWWWWXmemWZaepYWWWWWWWXXuaW",
  "WayXaWWXWYWWfoWceWWW00Xx/p+l/+jv+h/lxyy//+f///dtzzvzx////b//l/j/y+/liZ+l/zz//V00046789",
  "A0B"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 200),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_scan_literal : x64Isa.Hints := _decH #[
  "a66B14151C1144043202090G0A46040C042A460E04040C0D1D040404022A640C160D27030E070C0C0J1609",
  "16380A062B3B390G0A2Q090G0A0B36090G0A0G0G0G080G0B060A0D1J3J390J5J4J390J5J4J390J5J4J390J",
  "540J0D1A0A143439045J0A0A70090A090A500A500A0A200A043604060A360A460A6B00030A140B0DAB080D",
  "0A3B0A040422M001400101COMI14HGR7OCI8S6TAB5UE5T21CCqG100DOMI14HGR7OCI8S6TAB5UE5T2VG24CD",
  "qG2046XR2I14HGR7OOM4E30K6G400CXR2I14HGR7OOMCI8S6TAP5UE54E30KCXeG404IYEEYD3Y2KXR2I14HGR",
  "7OOMCI8S6TAB5UE5Y10YC7Y540Icga0003IYEEYD3XR2I14HGR7OOMCI8S6TAP5UE5Y2KY10YC7Y542CGIcbY0",
  "200ME5YHCYEEYD3Y10Y2KXR2CJCI7O8SI16TAP5UYR84HGROMYIFYC7Y542NGMZnqm0209JZUBE5YHCYEEYD3Y",
  "10Y2KXR2CI7O8SI16TAP5UYR84HGROM1JJXqm0100KZUBE5YHCYEEYD3Y10Y2GY2KXR2CI7O8SI16TAP5UYR84",
  "HGROM1JKZfW0100JZUBE5YHCYEEYD3Y10Y2KXR2CI7O8SI16TAP5UYR84HGROM14JXqm0103KZUBE5YHCYEEYD",
  "3Y10Y2KXR2CI7O8SI16TAP5UYR84HGROMa240KXqm0001KZUBE5YHCYEEYD3Y10Y2KXR2CI7O8SI16TAP5UYR8",
  "4HGROMa240KXqm0001KZUBE5YHCYEEYD3Y10Y2KXR2CI7O8SI16TAP5UYR84HGROMa240KXqm0001KZUBE5YHC",
  "YEEYD3Y10Y2KXR2CI7O8SI16TAP5UYR84HGROMa240KXqm0004LZUBE5YHCYEEYD3Y10Y2GY2KXR2CI7O8SI16",
  "TAP5UYR84HGROMc8J0LZfW000H4eAK4J4He7E0400018eAK4He7EXR2GR7OOMI1108X01008XR2I1eAK4He7EG",
  "R7OOM2308Y02028eAK4He7EXR2eN0GR7OOM08Y00009eAK4He7EXR2eN0GR7OOMI11B9Y01009eAK4He7EXR2e",
  "N0GR7OOMI11B9Y010N123B532373323A2443042777834439638C311A22A4N22A44413Z/////V3330635511",
  "Z/////V331G2255I632115Z/////V365X8236522241aO2330023300414Z/////U334P2355I2250H2334041",
  "4Z/////U334XV224414239257422114X051052A51052dbmWuWbgriWWWlWWWyWdWZWWkuWzmWWkuWdukyWWX+",
  "Ztn+Ztn+Ztn+ZtWWWWWWyWZWdkWdaaWufmuWWdmXyWklgL0eWmWWWWWemWWmeWmWYWYaWWeWXWmWWmWXWWaYWW",
  "eWWWeWWWeWWWeWWaWWeoWeWaWWWWWWWWWWWWWWaWXWWWW00aWgWWWWYWeWYebWgeXWXYWWaWWqgWWgWWmWYnWW",
  "aWWWaWWWaWWWaWXYmWafWaqYeWYmfeWYmXWaeWYWWoWWW00YYWeXWWWaXWWbWWWaWXWXWWceWimWWceWWuYkWW",
  "mcWpucWpucWpucWpmWXWWWaWWWWdWZWWmeWmWmXWmeaWcbW00d///p/X////v/d/xlr/flz/zx//t/+th//f/+",
  "//wy//t///t///t///t/yw//pj/odvl/w/jl/w/z/talxZ+x///V000C6789A0B"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : x64Isa.Hints := _decH #[
  "cV341013151G020202043E160AB6053Q0V050D24343Q090B0V05080A041404050405060D1B3B390B5B4B39",
  "0B5B4B390B5B4B390B540B0D1A1B3B390B540A190C580634346B0A0C08050A362904351609052906040519",
  "060B070A260D153525452545254524050D1A1535240A041404050435060D1B3B390B5B4B390B5B4B390B5B",
  "4B390B540B0D1A1B3B390B540A190429040576253506040A0B28040A1D0909090D06154C055C055C055C04",
  "050D0A154B040A19040E3404031019090444040E0413144A192102150D04190414040E040123144A192102",
  "150D04190414040E04XA001400102BB3I24J4IDN7B7P515F90FG2OEBi02106B3I2X5E4J4IX4O06X0000CX5",
  "E4J4IDN90I2X4OB37P515FFG17CXo0100CB3I2X5E4J4IX4ODN7P515F90FG258Cv02054Y65B3I2X5E144010",
  "04Y65B3I2X5E14401004Y65B3I2X5E14401025Y65B3I2X5EY940500015Y65B3I2X5EY940500015Y65B3I2X",
  "5EY940500015Y65B3I2X5EY940500035Y65B3I2X5EaE40500026B3I2X5E4J4IX4O06X0000C4J4IX5EI2X4O",
  "FG7P515FB3DN9017CiG101Db07X5E4J4II2X4OB390515FFG7PDN1MDv0100Db07X5E4J4IDN90I2X4OB37P51",
  "5FFG35C8DZa0302AX5E4II2X4OB3905FFG7PDN278AY8200DbUMX5E4J4II2X4OB390515FFG7PDN2B7Dv0201",
  "Fc2BX5E4J4II2X4OB390515FFG7PDNbUMc3715Fv0101Fc2BX5E4J4II2X4OB390515FFG7PDNbUMc3715Fv01",
  "05EX5E4J4II2X4OcQ7B3cR890515FFG7PDN14EXmG100EX5E4J4II2X4OcQ7B3cR890515FFG7PDN14EXmG100",
  "EX5E4J4II2X4OcQ7B3cR890515FFG7PDN14EXmG1084eM5B3I2X5E14401004eM5B3I2X5E14401004eM5B3I2",
  "X5E14401025eM5B3I2X5EeP40500015eM5B3I2X5EeP40500015eM5B3I2X5EeP40500015eM5B3I2X5EeP405",
  "00035eM5B3I2X5EgU4050003D4J4IX5EI2X4OFG7P515FhG7B3DN900DiG001C4J4IX5EI2X4OFG7P515FB3DN",
  "9018CiG100D4J4IX5EI2X4OFG7P515FhG7B3DN90248DiG208DiG8B3I24J4IDN7P515F90FGX4OX5E0DYi000",
  "0DiG8B37P515FI2X4OX5EFG4J4IDN9014DYO100DiG8B37P515FI2X4OX5EFG4J4IDN9014DYO10834J4IkP31",
  "43010034J4IkU403000434J4IlM3143010034J4IlR403000X204322301C23543225522363B2374b8224552",
  "23622346D225662346N2245143353133225302231023340205422243442102221225334210222022102421",
  "022204210222cQ421022204210222YP2245222373237492374A422224552210Q2210M2210K22100meeWcah",
  "gWYWmWiesqYyWaWyXWXyWW/ZylnyWWWWiWdWclmiWZydkWWduk+duk+duk+dukyWZmeWcyWWc+jyxvtWWWWWWW",
  "XuWuWljuZyWX+ZtWWZydlZydlZydlZydkWWYWWZtWWyZ/uhmgL0YWnWWmWWWaXYWWWWWWWWWXWWaWWWWWWWWWW",
  "eWeWWWWXWYWWmWaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWWfWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWW",
  "mWWmWXWWWWWWmWWWWW00emWWWWWWWnWWWWbWWWYWmWYmWWWWWWYrgaWamXWWWmnWWeWYaWWmWWWmWWWmWWWmWa",
  "mWWXWWXYWWWWWWWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWeWYeWWmaWWnWeWYmWW00YWWWYWWWWmWWW",
  "aWWWmiWWWkWWWgWebmsYugWWWWcWZmWXmYWWiXdWYWuYlWuYlWuYlWuYkWWYWWYkWXYla+fypmWWWWWWWyWWWd",
  "WyXyWWcWpmXWiXdmiXdmiXdmiXdWWmWWWpmWaWpWXoW00Z//+z//k////zx/+z////n///x+l/ul//////umZp",
  "/o/z//++y//l/xp/+///+///+///+//o///y//zv///////yz+eyls/zx+f///l/kl/t/zv//l///l///l///l",
  "/vl/+gt/+n/l/w///V00086789A0B"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 152),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_forward_connect_subsumer : x64Isa.Hints := _decH #[
  "YN341E0707074G160A543104560J0A190844043B0B09050B0A460804042A460C0404080D180D0403090203",
  "0J0A260A0G0415050D151C061A0B0J0A1B0B0J0A381J2B0B33030B060C0D5B050E0D394903140D04090C0D",
  "530BB000000023405IHG223362005409E5IHGC7323J5C3039409E5IHGC7PJU1N2O3189YC101B409E5IHGC7",
  "PJU1N2O3XN5XOB248BYC2040000002140010001440YP2YTG5I04C002740YU45IYTGZ45YP2Z6C07C000740Y",
  "U45IYTGZ45YP2Z6C07C006B40a1BZL8YU4ZV35IZNJYTGYP2Z6CZ450BbG005020A1D2302aQ2220O2220N222",
  "04Y151052A51052YeWdiWWaW+dWWkuWkjiWYWWWqaWWWWWXyWlWXvyeX+kiby50YWfXWWWWXWWeWWWXWWWWWW0",
  "0nWmXWeaWWXaWWWXWaaYXWammWYWWmWaeWWmoWWXeW00ZaeWWWcXYWcencaWWWWWWWmWWWWWeaYXWWuqWWcdWW",
  "v00d////+j+/z/lp//yp///z/ttxz/s+fdvZ+u/tl/++h//zl/V00016789A0B"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_collect_and_sort : x64Isa.Hints := _decH #[
  "aB281J141114042B063C0C0G32070300050A6404050A16051A36050A0B05050B0B10190B0A0D0B0A160G35",
  "353Q090B0A05560G030B0A05050502050B0A1A0B0A0D0B0A0A0B0A240B0A1D2D15AB0J0D0A3B0A0J0J0D06",
  "3C5C0A8C5C0A8C5C0A8C5C0A5B0C0D0A3C5C0A0B0A5B0A4C0B020A3B430A020A3C0C0A020A2C0C020A0D06",
  "4B4B4B4B050B0D0A4B050AQ04C1FK684E144010064E68C1FKAI8J3BH560301BLH4E68T2OCU7C1FKAI8JPG1",
  "5BXW8103DV3KBOCPGLH4E68T2C1FKU7AI8J15Da8100DLH4E68T2OCU7C1FKAI8JPGXG5KB0DXW8006BLHXU04",
  "E68T2OCU7C1FKAI8J1FBG111BLHXU04E68C1FKAI8JT2OCY9F0BXe0000AXU04E68C1FKAI8JLHU7T213Am010",
  "0DLHXU04E68T2OCY9FU7C1FKA4AI8J23BDYG20C1ZP40100025ZV568C1ZP4FK0500005ZP4C1FKZV5681B501",
  "005ZP4C1FKZV5681B501035ZV5ZP4aKJ68C10500005ZP4ZV568aKJC11B501005ZV568aKJC1ZP41B501026Z",
  "V568aKJC1ZP4aNB0600016ZV568aKJC1ZP4aNB0600016ZV568aKJC1ZP4aNB0600016ZV568aKJC1ZP4aNB06",
  "00065ZP4ZV5aKJ68C10500005ZV5ZP4aKJ68C122B502013ZP4C1aKJ0300005ZP4ZV5aKJ68C112501053ZP4",
  "C1aKJ15301003ZP4C1aKJ153010902091823045233414130313Y5232022320XR4243231E2314XD22132XS5",
  "1XN51ZmWdpvyyWWXmWyWliWcWlmXziWX+Zwy/Xzklm+tdulhWWWuWbgrinmWiWWWWWWWW/WWzuWmWWmWWkWaZ+",
  "WkWcgL0YWXWWWWWWWaWYWWmWWeWaWYWWWeWWmWWWeWWWaWWWYWWWWeWmWWWWaaeWmaXWeWXWWYWWWYYWmWWXWm",
  "WWWWWWWW00XWWqWWWWWbYWXaWfWWaWYWXaWWbWWeWWWaWWWYWWWXWWXeaWgWWWWYYaWfYeoaWWmWXbWWXXafWW",
  "WmefWWmWWmW00YXmuiWWWamWiWdaWYWXmWyWWmcXuiZWycXmkZWudWWYWeXWWWaWWWaWWWWWeWYZWWayWWWWWX",
  "WYWWfoWceWW00y/+Z/////nuXyd/b//p/v/yt//m//l///t///x///z//ylp/X////xxt/jxkxt/+f/yn//zzt",
  "j/y+/liZ+l/+//V00046789A0B"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : x64Isa.Hints := _decH #[
  "c2292E144A192103150D04191419171G5A061919211406040500001903190359030319191B11060D06K508",
  "0D0A550A1404000A44040C0C29080A3306080A253505050A0J0A080A24190J0A080A040J0A080A25063303",
  "003E070J07040A6C0C040A16041A36040A05040405051J16050A04190D050A3533040E040A28190C081605",
  "08140A050A25190705160805050A06050A243504040A080A050A20190700160500080A050A261A2D1E043A",
  "192103150D04191406041511060D06K40B0D0A540A2604Q001400102242500200003429E50143010034250",
  "E4030005542X4GX27VEUH230502006X83VE42UHX4GX270600082UH4217201028X83UH42VEX4GX27YDBYF10",
  "800008X83VE42YF1YDBUHX4GX2715801008X83VE42YF1YDBUHX4GX271580106542X4GUHYDBYF110501007U",
  "H42VEX4GX27YDBYF120870203AUH42VEX4GX27ZO8a73YDBYF1ZUC20JAY020A542X4GUHYDBYF135I850301A",
  "bCI42X4GUHbKEYDBYF1bD8bG0bF31JAeG103CbMJbB5bCI42X4GUHbKEYDBYF1bD8bG0bF314CXY0100CbCI42",
  "X4GUHbKEYDBYF1bD8bG0bF3c74bB50CeG0078cLJ42X4GUHYDBd73YF1d9E1I8b01048cLJ42X4GUHbKEYDBYF",
  "1bF32C88G208242f97020002242f97020000342fIEf971430100342f97fL4030004142010000342gB1g951",
  "430100342gB1g95143010D040A2071X6231402094T2302O2220aR230AYQ226062306D22C0A230BO2306K23",
  "0B622411f651ZWdmWltxzyWXeaaWZYbaZYaWWesWWZmWWXYuWWniWzuWeWeWWdWYX/WdWYWWWWhWWXuWdWcZWa",
  "XyWZz+/lWWgaeW/XXWWcaeXreaaWZYbr00YWXWWWWWWWeWWWXWemWeeWeWWWaWWWmaWWXWWWXWWXWWeWWWmeWW",
  "WWWWWaWYWWYWWWeWaWWWWmWeWWWWWWYWnWWWWWWYWnYeWWWWXWemW80XWWqWWWWWbaWWeWWaeWaaeamWWYfWWf",
  "YWWWoWWWmWWomamWWeaamWeWWeYeXamXamWamYeWYWeWbWWWWWXfWemXWYYWWWenaWXWeWWaeW10mYXmuiaWWW",
  "WWWXWWWWWWWWWYWWXuWWWWeWWWaWiuWWWWWmXWWavWZaWWWWWXWWWyWZWWnWWWaWmicZXWWWWWWZWWeWYWWWWW",
  "WWWXWWW00dty/+Z/////mt+/k//tl/ptlskz/xb//jxxt+xzx+//+w/s/+lltsX/d//lvdyo/yo//o/vl/x/d/",
  "m/////yb/k/z/xxz//kzt/z/k//tl/T00026789A0B"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 376),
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
