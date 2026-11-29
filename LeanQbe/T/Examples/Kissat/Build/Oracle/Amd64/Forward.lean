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
  "YP2000111213141526470738080908142A5B041901010A260A0B060B19490A015A010A0C36110A350A0A0A",
  "74050C0A2A040D0A3B160B5B160B5B160B5B160B25040D0A341604250A0A040D0AA40B0D0A340A04041814",
  "1E0A0E0AL001400100870919FB24GD3FHHI1E80102BQ7D3B2X184GLE919F70FHHI2CJB0200BQ7X18B24GLE",
  "D370FHX3KHI9F3C5JB0302GXD4Q7X18B24GLED370FHX3KHI9FX85XCBXG1X9J0GuW0002GXD4X85X9JQ7X18B",
  "24GLED370FHX3KHI9FXG1XH10GmW0002IXD4X85X9JQ7X18B24GLED370FCFHX3KHBHI9FXG1XH10IYWW0004F",
  "XD4Q7X18B24GLED370FHX3KHI9FX85XCBXG11JFuW0102FXD4YGJQ7X18B24GLED370FHX3KHI9FX85XCB0FmW",
  "0005DZ5C4GLEZ6JX18919FQ7B270D3FHHI0D0000DD3B2Z5CX184GLEZ6J919FQ770FHHI15D0100DD3B2Z5CX",
  "184GLEZ6J919FQ770FHHI15D0103ED3B2Z5CX184GLEZ6J919FQ770FHHIZB50E0001ED3B2Z5CX184GLEZ6J9",
  "19FQ770FHHIZB50E0001ED3B2Z5CX184GLEZ6J919FQ770FHHIZB50E0001ED3B2Z5CX184GLEZ6J919FQ770F",
  "HHIZB50E0003ED3B2Z5CX184GLEZ6J919FQ770FHHIaJ50E0002D70919FB24GD3FHHILEZ6JX18Z5CQ70D000",
  "0D4GLEZ6JX18Z5C919FQ7B270D3FHHI14D0100D4GLEZ6JX18Z5C919FQ7B270D3FHHI14D0106970919FB24G",
  "D3FHHILE09000C0200142322A4303314K2334U22504426125372222A2222Q222252222F2222aJ22220YmWu",
  "WbgriWWWibmWcYyuhpXkibmWWW/iWWvWZmWlmZcaWWiWpXqZpmwr90aaaeWeWmWWWWWaeWmXWWeWXWWaWWmWWn",
  "WWWmeWeWYYWXWWmafXWWWWWWWWW00YYWWWaWgWWWWbYaWeWqWaWWmWYWWeWqemWWgaWaaXXWWqWeYamnWYWmWX",
  "WW00XYWeXWWWaWmWaWmYYWeeXXWaaWmYWWhaWWeWWmmXmWWWWWWWXWmXnWWW00Xvv///p/X////mxp/l+Z/t/+",
  "//x//l+ZkW/lZt/ttzz/+t/lxs+z/x+//z//V00056789A0B"]
@[expose] def ext_kissat_remove_duplicated_binaries : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_flush_large : x64Isa.Hints := _decH #[
  "X7200013151642023B0B060B0A4801160A04040A2C0A1A040D0AA4010D0A340A04041B1J0A04042A900000",
  "00014E0100004B5934E701J401015B5934E70EJ0500017934E70EJQBJ2B51C701007QBB5934E70EJJ224C7",
  "02048B5934E70EJQBXCCJ20800008934E70EJQBXCCJ2B514801008934E70EJQBXCCJ2B51480101020911X6",
  "52iWbWXmWgrguWWXmWpWWyyb90XWaWWmXWWWWWWemYWWWeWWW00mYWWeWqWWWWgaeXXWYaWWe00YaWmYWWWeXW",
  "WmeXWWieW00+/v//d+Z////Xtlyb/xt//lV00004789A"]
@[expose] def ext_kissat_forward_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 136)]

@[expose] def hint_kissat_forward_dense_roundtrip : x64Isa.Hints := _decH #[
  "cF2303092929101J14151714043A3C0C3B0B0604110B080A4801160A05050A0G080A0A290A0L0A2L0A0A0A",
  "0A620A2A3801160A05050A08080A0A1A240644051A49050E0D0A0A0B040456080C3E0B3C0B0A0D0A680C0A",
  "1J0A0B085C0A0D0A3C0B0A0D0A030B4816310A143C0A0A0D06S4050D0A740A26403G0B0B0004040D040J06",
  "1A05010A0505010A25012101380801060J062B040C0D3908040604090J0628012B0B0104040D0408061A05",
  "0J0A05050J0A250J2J0J30000J0608062B04030A0C0D3900040604090806200J030A230AX300000003B4E4",
  "HKMG0737IO7RNMKIJIF3254B0300A4E4HO7S2IJIF737IG0T50A0002C4E4HKMG0737IO7RNMKIJIFU4225C02",
  "01EX4CKMG0737IU4XEBMKIJIF4E4HO7RN22GE0200GX4CKMG0737IU4XEBO7XFORNXDPMKIJIF4E4H225GXW02",
  "0FGYM2YNGKMG0737IU4XEBMCMKIJIF4E4HO7RN15G01077S24HIF737IG0O70700006O7S27I4HIFG01360101",
  "8O7ZI4S2ZE37I4HIFG015821008O7ZE3ZK5S24HIF7IG00800059a24O7ZE3ZK57IS24HIFG02B1902009a24O",
  "7ZE3ZK57IS24HIFG03G1E90301Ba24aH1aGGO7ZE3ZK57IS24HIFG03CBEB0303Ca24aH1aGGO7ZE3ZK57IS24",
  "HIFG0aQE2J8C02079bOBZK5O77IS2ZSE4HIFG01C90100BbOBbT8ZK5O77IS2ZSEbPC4HIFG014B2100CbOBZK",
  "5O7S24HIF7IG0ZSEbPCbT8bU40CXW000464E4HO7S2IJIF0600009S24E4HIJIF737IG0O714901009S24E4HI",
  "JIF737IG0O71490105000000044E4HO7S2134010174E4HO7S2dR3e3GdV007Z000024E4H02000184E4HO7S2",
  "dR3e3GdV0e5B08d0002B4E4HO7S2dR3e3GdV0e60e5BeBJeA40Bh0000B4E4HO7S2dR3e3GdV0e60e5BeBJeA4",
  "0Bh0006G4E4HO7S2dR3e3GdV0f31eO5e60f18e5BePCePIeBJeA40GZZ000654E4HO7S2dR305000024E4H020",
  "00174E4HO7S2dR3e3GfVB07Z0002A4E4HO7S2dR3g01fVBg44e3Gg580Ag0000A4E4HO7S2dR3g01fVBg44e3G",
  "g580Ag0007F4E4HO7S2dR3gTJgI5g01gR0fVBgJCgJIe3Gg58g440Fau000P0431109122308E232162344143",
  "64333J22345437C352O22336223572234H22C7Y82280V2280R2280F2280X22280642912120429121204291",
  "212ZI2302F2220D2260Y92301F2210H22602XU52Y652oWeWWiWWWZmWWiWdceWWWWWWYWXmWWWkWWuWkimWWW",
  "WWWkyXeXxmWk+zzxxtWWWkadWyWWXuWZmedWWWZmkWWWlWkWWaWWWpWWzuWWcWWcWWWfmYWyyWrgpc10eXYWXY",
  "XWeaaWXWWWWmWXYmWWeWaeaXWmWYWWWXWWYaWWWWWWmWXWWWWWWWWWWmWXWeWWmWWeWWYWXWWWWWWeXWeWWXWm",
  "YWWWWWWWYWeYWeXWWWWWWWmWWWW00aWXWWnWmaYYWWoWWWYWmmemWWWYaYWmeWXaWWWaXXWnWWWeWeWWqWWWWW",
  "WWXegWWmaWWgmWbeWXWWrWWXWYbWmaWaWmgXXWYaWXYnebXebWmmXWaWWeWWae80aeWWWnWWaepYWWWWWWeWWW",
  "nWWWYaWencaWWWWWWmceWWWvWYcgiqvfoWWWcWXWimWWuWXmWXWWWXmcmWWZWaWWWWWeXWWimWWWWWWWWaWmWW",
  "ieWWWWW00l//p/y/+j+/tvv/+f///x++/k////vtx+/d/yp///tzz+z///l/d/+Z///////ylf/+/t//el/rlv",
  "y/+m//z/vq+/t/t+/eyb/xt/zwzlrzlqkY/z/t//l//tlF00096789A0B"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 184),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_flush_binary_watches_impl", [i64], []), 248)]

@[expose] def hint_kissat_forward_reconnect_irredundant : x64Isa.Hints := _decH #[
  "YV241595063907070J3E000108040A6C0C040A16041A36040A050505050515190D343Q15353Q040A0J0404",
  "0E040G14310104040D0405061A0B0J0A0B0B0J0A280C2J0J3B0B0J06050D5504030A0B0D394904040D0409",
  "050D540J030A130A050AG0000000048H646K4225B4020288H6K42UEP7QJV0LB158X8103AX01K58H6KLBUEQ",
  "J42P7V014AZ0100A8H6K42UEP7QJV0LBXH4K50AX80024XV58H6K420400027XVF8H6K42UEP7QJ07YG0007XV",
  "F8H6K42V0P7UE07Y00009XVF8B8H6K42UEP7QJV0149b01038XVF8H6K42YSGV0P7UE138aG1009XVF8H6K42Y",
  "SGV0P7UEYT309aG0004XVF8H6K42040001AXVF8H6K42YSGV0P7UEYT3Z210AqG002DXVF8H6K42YSGV0P7UEY",
  "T3Z31Z21Z85Z740DXaG000DXVF8H6K42YSGV0P7UEYT3Z31Z21Z85Z740DXaG007HXVF8H6K42YSGV0P7UEYT3",
  "a0JZL8Z31ZUIZMCZ21Z85Z740HqaG00802071D231312334XR23237224332251YD2305YO23231Y151ZsWWWW",
  "+dWWWzmWyvWWWWWWZmWWWzudkWmWWkWaZ+WkWml/A0aXWWmWWnWmYWmeeWWaWWWWWWaYWWWWWmWWWWoWWXWmWW",
  "WWWYWWW00YWmWeWWemeXWeaaWWYeWWWeYYXYWWWWfWWeWfWWWmefWWmWXXWW00XoaWWWcXYWWinYieWWWWWXXu",
  "aWWayXaWWXWYWWfoWceWWW00Xx+l/d//c/lz/lpp//vd///lxxzx////b//l/j/y+/liZ+l/zz//V00046789A",
  "0B"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 184),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_forward_scan_literal : x64Isa.Hints := _decH #[
  "a36B14151J1844043202090E0A46040J042A460C04040J0D1D040404022A640J160D2B030E0C0C0C011609",
  "163J0A062B3B392Q090B36090G0G0G0J0G0B060A0D1131390151413901514139015141390154010D1A0A14",
  "343904510A0A1G0A70090A090A500A500A0A200A043604060A360A460A6B00030A1A040D0AAB010D0A3B0A",
  "040422N001400101COPI847GR7OCK8S6TAB5UE5T21JCqG100DOPI847GR7OCK8S6TAB5UE5T2VE24JDqG2046",
  "XR2I847GR7OOP4E30H6G400CXR2I847GR7OOPCK8S6TAN5UE54E30HCXeG404IYEEYD3Y2HXR2I847GR7OOPCK",
  "8S6TAB5UE5Y10YCFY540Icga0003JYEEYD3XR2I847GR7OOPCK8S6TAN5UE5Y2HY10YCGYCFY542JCJkbY0200",
  "LE5YHCYEEYD3Y10Y2HXR2CK7O8SI86TAN5UYRJ47GROPYIIYCFY542MGLXuwe0201ME5YHCYEEYD3Y10Y2HXR2",
  "CK7O8SI86TAN5UYRJ47GROPYIIYCFY54YVG1MMXuwe0105JZOBE5YHCYEEYD3Y10Y2HXR2CK7O8SI86TAN5UYR",
  "J47GROP11JXqm0100KZOBE5YHCYEEYD3Y10Y2GY2HXR2CK7O8SI86TAN5UYRJ47GROP11KZfW0100JZOBE5YHC",
  "YEEYD3Y10Y2HXR2CK7O8SI86TAN5UYRJ47GROP14JXqm0103KZOBE5YHCYEEYD3Y10Y2HXR2CK7O8SI86TAN5U",
  "YRJ47GROPZS40KXqm0001KZOBE5YHCYEEYD3Y10Y2HXR2CK7O8SI86TAN5UYRJ47GROPZS40KXqm0001KZOBE5",
  "YHCYEEYD3Y10Y2HXR2CK7O8SI86TAN5UYRJ47GROPZS40KXqm0001KZOBE5YHCYEEYD3Y10Y2HXR2CK7O8SI86",
  "TAN5UYRJ47GROPZS40KXqm0004LZOBE5YHCYEEYD3Y10Y2GY2HXR2CK7O8SI86TAN5UYRJ47GROPc210LZfW00",
  "0I3e7H47e4E0300018e7H47e4EXR2GR7OOPI8108X01008XR2I8e7H47e4EGR7OOP2308Y02028e7H47e4EXR2",
  "eK0GR7OOP08Y00009e7H47e4EXR2eK0GR7OOPI81B9Y01009e7H47e4EXR2eK0GR7OOPI81B9Y010Q020B1023",
  "B5323733238C44334267763543913A2A22A5N22A54413Z/////V3130636512Z/////V312G43252564221A7",
  "22025630215Z/////V34582223J2345b02316023160414Z/////U314K224242365I2253H23140414Z/////",
  "U314Y02245142392574X051052A51052ZouWiWYrgsWWWZuWWdWXuWuWZsWdiWWZsWWX+ZtWWWlmzylmzylmzy",
  "lmzuWWWWZmcdkWdaaWufmuWWdmXyWklgL0aWeWWWWWYaWWaYWaWWmWnWWYWWeaWWeaWWeWXWmWYWWWYWWWYWWW",
  "YWWXWWWeYmmWWWWWWWWWWWWWaWXWWWW00YWbWWWWYnYWWoXeYoWeWemWXWWbYmWaYmWaWWqeWXWWWXWWWXWWWX",
  "WWeqWXaXeeWYmfeWYmXWaeWYWWoWWW00XXWaWmWWYWeWXeWWXWWeWeWXoWZaWWXoWWWcWpmWaXma+Xma+Xma+X",
  "mayWWeWWmWWdWZWWmeWmWmXWmeaWcbW00Z///v/m////ujv/+xzlwh/l/k//z//rw//pwl/t/+td/z///z///z",
  "///z//ct/ztyll/w/jl/w/z/talxZ+x///V000C6789A0B"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : x64Isa.Hints := _decH #[
  "cT341013151G020202043E160AB6053Q0V050D24343Q090B0V05080A041404050405060D1B3B390B5B4B39",
  "0B5B4B390B5B4B390B540B0D1A1B3B390B540A190C580634346B0A0C08050A362904351609052906040519",
  "060B070A260D153525452545254524050D1A1535240A041404050435060D1B3B390B5B4B390B5B4B390B5B",
  "4B390B540B0D1A1B3B390B540A1904290405762535060B28140A1D0909090D06154C055C055C055C04050D",
  "0A154B040A19040E3404031019090444040E0413144A192102150D04190414040E040123144A192102150D",
  "04190414040E04XB001400102BB3I24J4IDN7B7P515F90FG2OEBi02106B3I2X5E4J4IX4O06X0000CX5E4J4",
  "IDN90I2X4OB37P515FFG17CXo0100CB3I2X5E4J4IX4ODN7P515F90FG258Cv02054Y65B3I2X5E14401004Y6",
  "5B3I2X5E14401004Y65B3I2X5E14401025Y65B3I2X5EY940500015Y65B3I2X5EY940500015Y65B3I2X5EY9",
  "40500015Y65B3I2X5EY940500035Y65B3I2X5EaE40500026B3I2X5E4J4IX4O06X0000CFGI24J4IX5EX4O7P",
  "515FB3DN9017Cj0101Db07X5E4J4II2X4OB390515FFG7PDN1MDv0100Db07X5E4J4IDN90I2X4OB37P515FFG",
  "35C8DZa0302AX5E4II2X4OB3905FFG7PDN278AY8200DbUMX5E4J4II2X4OB390515FFG7PDN2B7Dv0201Fc2B",
  "X5E4J4II2X4OB390515FFG7PDNbUMc3715Fv0101Fc2BX5E4J4II2X4OB390515FFG7PDNbUMc3715Fv0105EX",
  "5E4J4II2X4OcQ7B3cR890515FFG7PDN14EXmG100EX5E4J4II2X4OcQ7B3cR890515FFG7PDN14EXmG100EX5E",
  "4J4II2X4OcQ7B3cR890515FFG7PDN14EXmG1084eM5B3I2X5E14401004eM5B3I2X5E14401004eM5B3I2X5E1",
  "4401025eM5B3I2X5EeP40500015eM5B3I2X5EeP40500015eM5B3I2X5EeP40500015eM5B3I2X5EeP4050003",
  "5eM5B3I2X5EgU4050003DFGhG7I24J4IX5EX4O7P515FB3DN900Dw0001C4J4IX5EI2X4OFG7P515FB3DN9018",
  "CiG100DFGhG7I24J4IX5EX4O7P515FB3DN90248Dw0201EFGhG7I24J4IX5EX4O7P515FB3DN90i0418Ew0106",
  "DiF8B3I24J4IDN7P515F90FGX4OX5E0DYi0000DiF8B37P515FI2X4OX5EFG4J4IDN9014DYO100DiF8B37P51",
  "5FI2X4OX5EFG4J4IDN9014DYO10834J4IkO3143010034J4IkT403000434J4IlL3143010034J4IlQ403000X",
  "204322301C23543225522363B2374b822455223622346D225662346N224514335313322530223102334020",
  "5422243442102221225334210222022102421022204210222cQ421022204210222YM224522237323749237",
  "4A422224552210Q2210M2210K22100YXXWWunjeWeYWXnYwmhmWmZmaWdmWZyln+dmWWWWudWclmiWZydkWWdu",
  "k+duk+duk+dukyWZmeWcyWWc+jyxvtWWWWWWWXuWuWljuZyWX+ZtWWZydlZydlZydlZydkWWYWWZtWWyZ/uhmg",
  "L0eYaWYWWWWmaeWWWWWWWWWaWWmWWWWWWWWWXWXWWWWXWYWWmWaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWW",
  "XWWWfWWWXWWWWWWnWWeWYaWWmWWWmWWWmWWWmWWmWXWWWWWWmWWWWW00XYWWWWWWWYaWWWWqWWWeYWWgWWWWWW",
  "WgremWmXWWWmnWWeWYaWWmWWWmWWWmWWWmWamWWXWWXYWWWWWWWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWe",
  "WWWeWYeWWmaWWnWeWYmWW00eWWWeWWWYWWWWmWWYXmWWXuWWXeXWsYuhXeWWWWiZmWXmYWWiXdWYWuYlWuYlWu",
  "YlWuYkWWYWWYkWXYla+fypmWWWWWWWyWWWdWyXyWWcWpmXWiXdmiXdmiXdmiXdWWmWWWpmWaWpWXoW00l//xt/",
  "zx////tl/xt///+d///lv//X///////YWkl+/z//++y//l/xp/+///+///+///+//o///y//zv///////yz+ey",
  "ls/zx+f///l/kl/t/zv//l///l///l///l/vl/+gt/+n/l/w///V00086789A0B"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 152),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_connect_subsumer : x64Isa.Hints := _decH #[
  "YL341E0707074G160A54310456190844043B0B09050B0A460804042A460C0404080D180D04030902032J0A",
  "260A0G0415050D151C061A0B0J0A1B0B0J0A381J2B0B33030B060C0D5B050E0D394903140D04090C0D530B",
  "C000000023405IHG223362005409EC75IHG323J5O3006409EC75IHGPJ2236O2029409EC75IHGPJU1N2O318",
  "9YO101B409EC75IHGPJU1N2O3XL5XMB248BYO2040000002140010001440YP2YTG5I04C002740YU45IYTGZ4",
  "5YP2Z6C07C000740YU45IYTGZ45YP2Z6C07C006B40a1BZL8YU4ZV35IZNJYTGYP2Z6CZ450BbG005020A1D23",
  "02aN2220O2220N22204XT51052A51052fWWzmWWmZuyWXxWXvrmWeWWYmmWWWWWZuW+WZpun+kiby50eXaeWWW",
  "WYWWmWWWaWWWWW00YaYWaXWmWWamWWWaWmmeaWoaWWaWXWWemWXYWWXeW00inWWWWuaeWvYaumWWWWWWYWWWWW",
  "WmeaYWXneWcdWWv00/////vtx/tz+l//ol///t++/lt+xpolodzn/k//zx//zl/V00016789A0B"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_forward_collect_and_sort : x64Isa.Hints := _decH #[
  "ZN281C1J111404250632020G3304070B040A6B0B040A16041A36040A050404050517190D160G34343Q0904",
  "56040B150A0G040403041A0D0A20150A1D2D15AB0J0D0A3B0A0J0J0D063C5C0A8C5C0A8C5C0A8C5C0A5B0C",
  "0D0A3C5C0A5B0A4C0B020A3C420A3B0B0A2B0B030A0D064B4B4B4B050B0D0A4B050AU04C1FF684E1440100",
  "64E68AJ8CC1FF350460301BL04E68C1FFT3O2AJ8CUHPG14BXX0103DV7K5O2PGL0T34E68AJ8CC1FFUH14DX8",
  "100DL04E68C1FFT3O2AJ8CUHPGXG4K50DXX00027XU74E68AJ8CC1FF1070102BL0XU74E68C1FFT3O2AJ8CUH",
  "1GBY0111BL0XU74E68AJ8CC1FFT3O2Y5G0BXe0000AXU74E68AJ8CC1FFL0UHT31BAm0100CL0XU74E68C1FFT",
  "3O2Y5GAJ8CUH2B5Cg0201DL0XU74E68T3O2Y5GAJ8CUHC1FFY751BDYG1061ZD40100025ZJ568C1ZD4FF0500",
  "005ZD4C1FFZJ5681B501005ZD4C1FFZJ5681B501035ZJ5a8JZD468C10500005ZJ568a8JC1ZD41B501005ZJ",
  "568a8JC1ZD41B501026ZJ568a8JC1ZD4aBB0600016ZJ568a8JC1ZD4aBB0600016ZJ568a8JC1ZD4aBB06000",
  "16ZJ568a8JC1ZD4aBB0600036ZJ568a8JC1ZD4cFB0600025ZJ5a8JZD468C10500005ZJ5a8JZD468C122B50",
  "2013ZD4C1a8J0300005ZJ5a8JZD468C113501006ZJ5a8JZD468C1d930600033ZD4C1a8J15301003ZD4C1a8",
  "J153010702091E2324C23148230552250YO2241XK22122XS51XB51XuWZvy+kWWWiZm+uWiWlm+sWW/Xzklm+",
  "tdulhpydrmWWiWYrgseuWZWWWWWduZtWYWmWWkWaZ+WkWcgL0XWWmWWWWWWYWXWaWWmWeWaWWaWWeWWWaWWWYW",
  "WWXWWWWaWeWWWWYYaWfaWWmWXWWWeoWWXWmWWWWWWWW00mWgWWWWWYnWWmYWWeWaWYWWYmWaWWWYWWWXWWWWmW",
  "WqYWbWWWWXXYWaoWWeWWqWWafWWWmefWWmWWmW00XWuicWWWXaXmkeWaWXmkWWeZWycXmkZWudXmiZmWXWaWmW",
  "WYWWWXWWaWWmuWpmWWWXWYWWfoWceWW00kl/X/////uy/+/x//d/p/x//ul/t///x///z///+//+dv/m////zz",
  "x/sx//cl+t//tj/y+/liZ+l/+//V00036789A0B"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : x64Isa.Hints := _decH #[
  "b82920144A19210E150D0419141917105A06191921140604050303190E190E590E0E19191511060D06KB08",
  "0D0A5B0A1404040A4B0B0J0J2933062C3B0B0B0A2C190C180A1E0A2B063303083E070G07040A6C0C040A16",
  "041A36040A0B0B0B0B0B1G160B190D383J0B030B0A2C19040C16080C1B0A28190408160J0806243804040A",
  "2J190C0J16080J1B0A1B0A261A2D1E043A192103150D05191406041511060D06K40B0D0A540A2604U00140",
  "0102242530200003429053143010034253E4030005542X40X27VGUH2E3502006X8EVG42X40X27UH0600082",
  "UH4210201028X8EYD5YF1X40X27UH42VG0800008X8EVG42YF1YD5X40X27UH1B801008X8EVG42YF1YD5X40X",
  "27UH1B801065YD5YF1X4042UH14501007YD5YF1X40X27UH42VG24E702018YD5YF1X40X27UH42VGZOE14801",
  "01AYD5YF1ZUJX40X27UH42VGZOEa53248Am0201BYD5YF1ZUJX40X27UH42VGZOEa53a8814Bm01045YD5YF14",
  "2X40UH3BIJ50301Ab2IYD5YF1b5342X40UHbAEb3Jb681BAq0103CbCGb1Bb2IbAEYD5YF1X40b3Jb68b5342U",
  "H14Ce8100Cb2IYD5YF1b5342X40UHbAEb3Jb68bT4b1B0Cq00026cBGYD5YF1X4042UH1C601038cBG42X40UH",
  "YD5cPJYF1cR3148b01028YD5YF1b53cBG42X40UHbAE2CB8a02019YD5YF1b53cBG42X40UHbAEdPB1C9a0104",
  "242eJ0020002242eJ0020000342eSEeJ01430100342eJ0eV4030004142010000342fL1fJ51430100342fL1",
  "fJ5143010904082071X6231402004T2302O2220a52304YI2240XS2306522411eG51iW+WX+/ltmWbWmmWieq",
  "miemWWesWyWYbmWniWzuaYWWXuWmluXuWmWWbmdWkcZWaXyWZz+/lWWgaeW/XXWWcaeXreaaWZYbr00eWaWWWW",
  "WWXWWWWaXYWXXWYYWWWmWWWWaWWXWWYWeWWaYWWWWWWWYYWmaWWWmWWWmWeWWWWWWYWnWWWWWWYWnYeWWWWXWe",
  "mW80aWYmWWWWWqmWXWWWnWWmnXXWWWeWaWWYWWWmWXeaWWYXXaWYWWYXXWeYWXWeWYWeWbWWWWWXfWemXWYYWW",
  "WenaWXWeWWaeW10YWecZXmmWWWWWWaWWWWWWWWWYWkWWWmWWaWiuWWWaWeWXceWvWWWWWmZmcWnWWWaWmicZXW",
  "WWWWWZWWeWYWWWWWWWWXWWW00+/p/ul////+Y/xzx/+z/+kzzy+z/l/ttlxzx+//zlt/pxzzmlv//xyy/lx/z/",
  "l/x/d/m/////yb/k/z/xxz//kzt/z/k//tl/T00026789A0B"]
@[expose] def ext_kissat_forward_subsume_during_elimination : List (SigEntry × Nat) :=
  [(("kissat_remove_duplicated_binaries", [i64], [.bool]), 328),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312),
   (("kissat_forward_collect_and_sort", [i64], [i64]), 72),
   (("kissat_forward_flush_large", [i64], []), 184),
   (("kissat_forward_check_clause", [i64, i32], [.bool]), 440),
   (("kissat_forward_connect_subsumer", [i64, i32], []), 280),
   (("kissat_forward_reconnect_irredundant", [i64], []), 312)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_remove_duplicated_binaries,
    hint_kissat_forward_flush_large, hint_kissat_forward_dense_roundtrip,
    hint_kissat_forward_reconnect_irredundant, hint_kissat_forward_scan_literal,
    hint_kissat_forward_check_clause, hint_kissat_forward_connect_subsumer,
    hint_kissat_forward_collect_and_sort, hint_kissat_forward_subsume_during_elimination]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_flush_binary_watches_impl", [i64], []), 248),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward
