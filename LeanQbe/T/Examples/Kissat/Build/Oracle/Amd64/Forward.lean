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
  (.slot 3 .w64), (.flag CondCode.le), (.slot 4 .w64), (.slot 5 .w64), (.flag CondCode.g),
  (.slot 6 .w64), (.slot 9 .w64), (.slot 10 .w64), (.slot 8 .w64), (.slot 12 .w64),
  (.slot 11 .w64), (.slot 7 .w64), (.flag CondCode.l)]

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

@[expose] def hint_kissat_remove_duplicated_binaries : x64Isa.Hints := _decH #[
  "Z02000111213141526470738080908142A5B041901010A260A0B060B19490A01014A0C0A0C0C26110A350A",
  "0A0A74050C0A2A040D0A3B160B0B4B160B0B4B160B0B4B160B0B15040D0A34160404150A0A040D0AA40B0D",
  "0A340A040418141E0A0E0AL001400100870919FB24GD3FHHI1E80102BQ7D3B2X184GLE919F70FHHI2CJB02",
  "00BQ7X18B24GLED370FHX3KHI9F3C5JB0302GXD4Q7X18B24GLED370FHX3KHI9FX85XCBXG1X9J0GeW0002GX",
  "D4X85X9JQ7X18B24GLED370FHX3KHI9FXG1XH10G0002IXD4X85X9JQ7X18B24GLED370FCFHX3KHBHI9FXG1X",
  "H10I0004FXD4Q7X18B24GLED370FHX3KHI9FX85XCBXG11JFeW0102FXD4YGJQ7X18B24GLED370FHX3KHI9FX",
  "85XCB0FmW0005DZ5C4GLEZ6JX18919FQ7B270D3FHHI0D0000DD3B2Z5CX184GLEZ6J919FQ770FHHI15D0100",
  "DD3B2Z5CX184GLEZ6J919FQ770FHHI15D0103ED3B2Z5CX184GLEZ6J919FQ770FHHIZB50E0001ED3B2Z5CX1",
  "84GLEZ6J919FQ770FHHIZB50E0001ED3B2Z5CX184GLEZ6J919FQ770FHHIZB50E0001ED3B2Z5CX184GLEZ6J",
  "919FQ770FHHIZB50E0003ED3B2Z5CX184GLEZ6J919FQ770FHHIaJ50E0002D70919FB24GD3FHHILEZ6JX18Z",
  "5CQ70D0000D4GLEZ6JX18Z5C919FQ7B270D3FHHI14D0100D4GLEZ6JX18Z5C919FQ7B270D3FHHI14D010697",
  "0919FB24GD3FHHILE09000C0200142322A4303314K2334U22504426125372222A2222Q222252222F2222aJ",
  "22220YmWuWbgriWWWebmWaYymhoXkebmWWW/iWWvWZWWlWZcaWWiWpXqZpmwr90aaaeWeWmWWWWWaeWmXWWeWX",
  "WWaWWmWWnWWWmeWeWYYWXWWmafXWWWWWWWWW00YYWWWaWgWWWWbYaWeWqWaWWmWYWWeWqemWWgaWaaXXWWqWeY",
  "amnWYWmWXWW00XYWeXWWWaWmWaWmYYWeeXXWaaWmYWWhaWWeWWmmXmWWWWWWWXWmXnWWW00Xvv///p/X////mx",
  "p/l+Z/t/+//x//l+ZkW/lZt/ttzz/+t/lxs+z/x+//z//V00056789A0B"]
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
  "aQ2B0B0929291513141B1G14043A310E3J0J0604180J0C0A4C08160A01010A000C0A0A290A0L0A2L0A0A0A",
  "0A670A2A3C08160A01010A0C0C0A0A1A240D06S4010D0A740A26433E0B0B0304040D040J061A05010A0505",
  "010A25012101380801060J062B040C0D3908040604090J0628011B0B0E04040D040J061A05010A0505010A",
  "25032101380801060J062B040C0D3908040604090J062801100AL000000038427BKFG5OGRMMHI337148030",
  "0742S7I37BG5OGT10700029427BKFG5OGRMMHI3U427190201BX4EKFG57BU4XEJMHI342OGRM270B0200DX4E",
  "KFG57BU4XEJOGXFNRMXDKMHI342271Dm020FDYM7YN0KFG57BU4XEJMEMHI342OGRM11D0107442OGS7I30400",
  "006S742I37BG5OG14601006S742I37BG5OG1460105342OGS71030101642OGS7aR0b3EaV306XG001742OGS7",
  "aR0b3EaV3b5B07XG001A42OGS7aR0b3EaV3b63b5BbBJbA40AXG000A42OGS7aR0b3EaV3b63b5BbBJbA40AXG",
  "005F42OGS7aR0b3EaV3c31bO5b63c18b5BbPCbPIbBJbA40FnG005442OGS7aR0040001642OGS7aR0b3EcUB0",
  "6G001942OGS7aR0cVEcUBd34b3Ed4J09a0000942OGS7aR0cVEcUBd34b3Ed4J09a0005D42OGS7aR0dS1dH5c",
  "VEdQ8cUBdI3b3Ed4Jd340DXa000D0207142305J232416344315250J22225435633CO22216222372222H226",
  "5b22302F2220D22602XU52Y652ZWWWWyWXmWyvWWWWWWWXmWWWkWWuWkimWWWWWdkWqWzuWdlk+zzxmWWaWWWp",
  "WWzuWWcWWcWWWfmYWyyWrgpc10eWWemeYXWWaWWWWWWmWWWWaeaXWmWYWWWWWWeWWWWWWeWWmWWWWWWWWWXWmY",
  "WWWWWWWYWeYWeXWWWWWWWmWWWW00aWWaeaXWmWYeWWXWeenWWWYaYWmeWXaWWWmaaemWWaWaWWgWWWWWWWWqWm",
  "gXXWYaWXYnebXebWmmXWaWWeWWae80XYWWWaeWnYieWWWWWmWWnWWWYaWencaWWWWWeZaWWWimXZbcgiqvWWWW",
  "WWeXWWimWWWWWWWWaWmWWieWWWWW00Z/p//pltz+l/vd//z/lkz///vtx+/d/yp//+/ttk///t/p//X///////",
  "+d+/eyb/xt/zwzlrzlqkY/z/t//l//tlF00076789A0B"]
@[expose] def ext_kissat_forward_dense_roundtrip : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 184),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_flush_binary_watches_impl", [i64], []), 264)]

@[expose] def hint_kissat_forward_reconnect_irredundant : x64Isa.Hints := _decH #[
  "Z1241595063907070J3E000108040A6C0C040A16041A36040A050505050515190D34042O1535052O040A0J",
  "04040E040G14310104040D0405061A0B0J0A0B0B0J0A280C2J0J3B0B0J06050D5504030A0B0D394904040D",
  "0409050D540J030A130A050AG0000000048H646K4225B4020288H6K42UEP7QJV0LB158X8103AX01K58H6KL",
  "BUEQJ42P7V014AZ0100A8H6K42UEP7QJV0LBXH4K50AX80024XV58H6K420400027XVF8H6K42UEP7QJ07YG00",
  "07XVF8H6K42V0P7UE07Y00009XVF8B8H6K42UEP7QJV0149b01038XVF8H6K42YSGV0P7UE138a01009XVF8H6",
  "K42YSGV0P7UEYT309a00004XVF8H6K42040001AXVF8H6K42YSGV0P7UEYT3Z210Aq0002DXVF8H6K42YSGV0P",
  "7UEYT3Z31Z21Z85Z740DXa0000DXVF8H6K42YSGV0P7UEYT3Z31Z21Z85Z740DXa0007HXVF8H6K42YSGV0P7U",
  "EYT3a0JZL8Z31ZUIZMCZ21Z85Z740Hqa000802071D231312334XR23237224332251YD2305YO23231Y151Zs",
  "WWWW+dWWWzmWyvWWWWWWZmWWWvuckWmWWkWaZ+WkWml/A0aXWWmWWnWmYWmeeWWaWWWWWWaYWWWWWmWWWWoWWX",
  "WmWWWWWYWWW00YWmWeWWemeXWeaaWWYeWWWeYYXYWWWWfWWeWfWWWmefWWmWXXWW00XoaWWWcXYWWinYieWWWW",
  "WXXuaWWayXaWWXWYWWfoWceWWW00Xx+l/d//c/lz/lpp//vd///lxxzx////b//l/j/y+/liZ+l/zz//V00046",
  "789A0B"]
@[expose] def ext_kissat_forward_reconnect_irredundant : List (SigEntry × Nat) :=
  [(("kissat_forward_flush_large", [i64], []), 184),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_forward_scan_literal : x64Isa.Hints := _decH #[
  "aL65141B1J120C3404330309000A46040J042A460C04040J0D1D040404032A640J160D250E000J0C0C0116",
  "0916380A062J3J0J292O090J0J26090J0J0J080J01060A0D1J3J0J290J0J4J0J3J0J290J0J4J0J3J0J290J",
  "0J4J0J3J0J290J0J440J0D1A0A1434042904044J0A0A110A7G090A090A5G0A5G0A0A2G0A04042604060A04",
  "260A460A6B0G0E0A1A040D0AAB010D0A3B0A040423N001400101DOPI247GQJRCM7R8S6TA55UEBT31JDXg01",
  "00EOPI247GQJRCM7R8S6TA55UEBT3V024JEXg02046XR3I247GQJROP40EGF60400DXR3I247GQJROPCM7R8S6",
  "TAV5UEB40EGFDYq0404JYE0YDEY2FXR3I247GQJROPCM7R8S6TA55UEBY1GYCKY540JirW0003JYE0YDEXR3I2",
  "47GQJROPCM7R8S6TAV5UEBY2FY1GYCKY542JCJigm0200MEBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV5UYR847G",
  "QJROPYIHYCKY542N1MZmwe0201NEBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV5UYR847GQJROPYIHYCKY54YV11N",
  "NZmwe0105KZO1EBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV5UYR847GQJROP1JKXqm0100KZO1EBYHCYE0YDEY1G",
  "Y2FXR3CM7R8SI26TAV5UYR847GQJROP1JKXqm0100KZO1EBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV5UYR847GQ",
  "JROP14KXqm0103LZO1EBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV5UYR847GQJROPZS40LXqm0001LZO1EBYHCYE",
  "0YDEY1GY2FXR3CM7R8SI26TAV5UYR847GQJROPZS40LXqm0001LZO1EBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV",
  "5UYR847GQJROPZS40LXqm0001LZO1EBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV5UYR847GQJROPZS40LXqm0004",
  "LZO1EBYHCYE0YDEY1GY2FXR3CM7R8SI26TAV5UYR847GQJROPc2J0LXqm000I3e7F47e400300018e7F47e40X",
  "R3GQJROPI21G801008XR3I2e7F47e40GQJROP2EG802028e7F47e40XR3eKGGQJROP0800009e7F47e40XR3eK",
  "GGQJROPI21B901009e7F47e40XR3eKGGQJROPI21B9010T020B1023A3323C54226A323447A3643A639138C3",
  "B2A2206N22064413Z/////V3230637312Z/////V322G4333237422CBD631213Z/////V3535230122234A23",
  "0184210351aK2243B2326023260414Z/////U32462243D224342373I2234H23240414Z/////U324Y022461",
  "423925A4X051052A51052ZouWiWYrgsWWWZuWWcWXmWuWZsWdiWWZsWWXyZdWWWlWvulWvulWvulWvuWWWWZWc",
  "ckWdaaWufmuWWdmXyWkkgL0aWeWWWWWYaWWaYWaWWmWnWWYWWeaWWeaWWeWXWmWYWWWYWWWYWWWYWWXWWWeYmm",
  "WWWWWWWWWWWWWaWXWWWW00YWbWWWWYnYWWoXeYoWeWemWXWWbYmWaYmWaWWqeWXWWWXWWWXWWWXWWeqWXaXeeW",
  "YmfeWYmXWaeWYWWoWWW00XXWaWmWWYWeWXeWWXWWeWeWXoWZaWWXoWWWcWpmWaXma+Xma+Xma+XmayWWeWWmWW",
  "dWZWWmeWmWmXWmeaWcaW00Z///v/m////ujv/+xzlwh/l/k//z//rw//pwl/t/+td/z///z///z///z//ct/zt",
  "yll/w/jl/w/z/talxZ+x///V000D6789A0B"]
@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_check_clause : x64Isa.Hints := _decH #[
  "e7341013151G010202043E160AB604042O0X0040D2838082O090C0X004050A041404050405060D1B3B0B29",
  "0B0B4B0B3B0B290B0B4B0B3B0B290B0B4B0B3B0B290B0B440B0D1A1B3B0B290B0B440A1907074506383808",
  "5C0A0705040A3629043516090529060405190601070A260D15350515053505150535051505350514050D1A",
  "153505140A041404050435060D1B3B0B290B0B4B0B3B0B290B0B4B0B3B0B290B0B4B0B3B0B290B0B440B0D",
  "1A1B3B0B290B0B440A190429040505662535060C28140A1D0909090D06154C05054C05054C05054C04050D",
  "0A1541040A19040E3404031019090444040E0413144A192102150D04190414040E040123144A192102150D",
  "04190414040E04XB001400102DB3I24J4IDV787NG5GP905B5KFG2SEDZW02006B3I2X5E4J4IX4S060000DX5",
  "E4J4IDV90I2X4SB37NGP5B5KFG14DZW0100DB3I2X5E4J4IX4SDV7NGP905B5KFG245DZW02054Y65B3I2X5E1",
  "4401004Y65B3I2X5E14401004Y65B3I2X5E14401025Y65B3I2X5EY940500015Y65B3I2X5EY940500015Y65",
  "B3I2X5EY940500015Y65B3I2X5EY940500035Y65B3I2X5EaE40500026B3I2X5E4J4IX4S060000DFGI24J4I",
  "X5EX4S7NGPB3DV905B5K17DcW0101Eb04X5E4J4II2X4SB3905B5KFG7NGPDV1MEu0100Fb0HX5E4J4ID1DV90",
  "I2X4SB37NGP5B5KFG3475FiW0302BX5E4II2X4SB3905KFG7NGPDV278BY0200EbUMX5E4J4II2X4SB3905B5K",
  "FG7NGPDV217Eu0201Gc21X5E4J4II2X4SB3905B5KFG7NGPDVbUMc3715Gu0101Gc21X5E4J4II2X4SB3905B5",
  "KFG7NGPDVbUMc3715Gu0105FX5E4J4II2X4ScQ7B3cR8905B5KFG7NGPDV14FXm0100FX5E4J4II2X4ScQ7B3c",
  "R8905B5KFG7NGPDV14FXm0100FX5E4J4II2X4ScQ7B3cR8905B5KFG7NGPDV14FXm01084eM5B3I2X5E144010",
  "04eM5B3I2X5E14401004eM5B3I2X5E14401025eM5B3I2X5EeP40500015eM5B3I2X5EeP40500015eM5B3I2X",
  "5EeP40500015eM5B3I2X5EeP40500035eM5B3I2X5EgU4050003EFGhG7I24J4IX5EX4S7NGPB3DV905B5K0Ei",
  "W0001D4J4IX5EI2X4SFG7NGPB3DV905B5K18DcW0100EFGhG7I24J4IX5EX4S7NGPB3DV905B5K248EiW0201F",
  "FGhG7I24J4IX5EX4S7NGPB3DV905B5Ki0418FiW0106EiF8B3I24J4IDV7NGP905B5KFGX4SX5E0EXm0000EiF",
  "8B37NGPI2X4SX5EFG4J4IDV905B5K14EiW0100EiF8B37NGPI2X4SX5EFG4J4IDV905B5K14EiW010834J4IkO",
  "3143010034J4IkT403000434J4IlL3143010034J4IlQ403000X206332301052C2354322C524362373B2384",
  "b84235226522C7123140234BK234BN42452361432231332222022310232402024222424421025312222342",
  "10253022102421025304210253cQ421025304210253YM4245236222283238492384A424525652210Q2210M",
  "2210K22100YXXWWunjeWeYWXnYwmhmWmZmaWdmWZulXydmWWWWudWclWiWZuckWWdmiydmiydmiydmiyWZmeWa",
  "yWWayfupndWWWWWWWXuWuWlfuZuWXyZdWWZuckZuckZuckZuckWWYWWZdWWuZ/uhmgL0eYaWYWWWWmaeWWWWWW",
  "WWWaWWmWWWWWWWWWXWXWWWWXWYWWmWaeWXWWWXWWWXWWWXWWXWWWYWWYaWWWWWWWWWXWWWfWWWXWWWWWWnWWeW",
  "YaWWmWWWmWWWmWWWmWWmWXWWWWWWmWWWWW00XYWWWWWWWYaWWWWqWWWeYWWgWWWWWWWgremWmXWWWmnWWeWYaW",
  "WmWWWmWWWmWWWmWamWWXWWXYWWWWWWWXXWmmeamXYWmWWWeWemWaWXYWWeWWWeWWWeWWWeWYeWWmaWWnWeWYmW",
  "W00eWWWeWWWYWWWWmWWYXmWWXuWWXeXWsYuhXeWWWWiZmWXmYWWiXdWYWuYlWuYlWuYlWuYkWWYWWYkWXYla+f",
  "ypmWWWWWWWyWWWdWyXyWWcWpmXWiXdmiXdmiXdmiXdWWmWWWpmWaWpWXoW00l//xt/zx////tl/xt///+d///l",
  "v//X///////YWkl+/z//++y//l/xp/+///+///+///+//o///y//zv///////yz+eyls/zx+f///l/kl/t/zv/",
  "/l///l///l///l/vl/+gt/+n/l/w///V00096789A0B"]
@[expose] def ext_kissat_forward_check_clause : List (SigEntry × Nat) :=
  [(("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]), 152),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_forward_connect_subsumer : x64Isa.Hints := _decH #[
  "YN341E0107074G160A543104044619080134043B0B09050B0A460804042A460C0404080D180D0403090203",
  "2J0A260A0G0415050D151C061A0B0J0A1B0B0J0A381J2B0B33030B060C0D5B050E0D394903140D04090C0D",
  "530BC000000023405IHG223362005409EC75IHG323J5O3006409EC75IHGPJ2236O2029409EC75IHGPJU1N2",
  "O3189YO101B409EC75IHGPJU1N2O3XL5XMB248BYO2040000002140010001440YP2YTG5I048002740YU45IY",
  "TGZ45YP2Z6C074000740YU45IYTGZ45YP2Z6C074006B40a1BZL8YU4ZV35IZNJYTGYP2Z6CZ450BXG005020A",
  "132302b12220O2220N22204XT51052A51052fWWzmWWmZuyWXxWXvrmWeWWYmmWWWWWZuW+WZpmnykiby50eXa",
  "eWWWWYWWmWWWaWWWWW00YaYWaXWmWWamWWWaWmmeaWoaWWaWXWWemWXYWWXeW00inWWWWuaeWvYaumWWWWWWYW",
  "WWWWWmeaYWXneWcdWWv00/////vtx/tz+l//ol///t++/lt+xpolodzn/k//zx//zl/V00016789A0B"]
@[expose] def ext_kissat_forward_connect_subsumer : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_forward_collect_and_sort : x64Isa.Hints := _decH #[
  "a5281C1E111404250632020B3304070J040A6J0J040A16041A36040A050404050517190D160B3535052O09",
  "050546050B140A04040403041A0D0A2G150A1D2D15AB0J0D0A3B0A0J0J0D063C1C3C0A0C7C1C3C0A0C7C1C",
  "3C0A0C7C1C3C0A0C4B0C0D0A3C1C3C0A0C4B0A4C0B020A3C0C3B0A032B0B0A2B0B020A0D064B4B4B4B050B",
  "0D0A4B050AU04C1FF6840144010064068AE8CC1FF35G460301BLG4068C1FFT3O2AE8CUHPB14BXX0103DV7K",
  "5O2PBLGT34068AE8CC1FFUH14DX8100DLG4068C1FFT3O2AE8CUHPBXG4K50DXX00027XU74068AE8CC1FF1G7",
  "0102BLGXU74068C1FFT3O2AE8CUH1IBY0101BLGXU74068AE8CC1FFT3O2Y5I0Be0000AXU74068AE8CC1FFLG",
  "UHT31BAm0100CLGXU74068C1FFT3O2Y5IAE8CUH2B4CY0201DLGXU74068T3O2Y5IAE8CUHC1FFY741BDG1061",
  "ZD40100025ZJ568C1ZD4FF0500005ZD4C1FFZJ5681B501005ZD4C1FFZJ5681B501035ZJ5a8JZD468C10500",
  "005ZJ568a8JC1ZD41B501005ZJ568a8JC1ZD41B501026ZJ568a8JC1ZD4aBB0600016ZJ568a8JC1ZD4aBB06",
  "00016ZJ568a8JC1ZD4aBB0600016ZJ568a8JC1ZD4aBB0600036ZJ568a8JC1ZD4cFB0600025ZJ5a8JZD468C",
  "10500005ZJ5a8JZD468C122B502013ZD4C1a8J0300005ZJ5a8JZD468C112501006ZJ5a8JZD468C1d920600",
  "033ZD4C1a8J15301003ZD4C1a8J1530109020A1E2324C23148230152210X3230522305XH2241XK22122XS5",
  "1XB51XuWZvy+kWWWiZWyuWiWlWysWW+XvklWytdmkhpudbmWWiWYrgseuWZWWWWWdmZdWYWmWWkWaZ+WkWcgL0",
  "XWWmWWWWWWYWXWaWWmWeWaWWaWWeWWWaWWWYWWWXWWWWaWeWWWWYYaWfaWWmWXWWWeoWWXWmWWWWWWWW00mWgW",
  "WWWWYnWWmYWWeWaWYWWYmWaWWWYWWWXWWWWmWWqYWbWWWWXXYWaoWWeWWqWWafWWWmefWWmWWmW00XWuicWWWX",
  "aXmkeWaWXmkWWeZWycXmkZWudXmiZmWXWaWmWWYWWWXWWaWWmuWpmWWWXWYWWfoWceWW00kl/X/////uy/+/x/",
  "/d/p/x//ul/t///x///z///+//+dv/m////zzx/sx//cl+t//tj/y+/liZ+l/+//V00036789A0B"]
@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_forward_subsume_during_elimination : x64Isa.Hints := _decH #[
  "b92920144A19210E150D0419141917105A06191921140604050303190E190E04490E0E19191511060D06KB",
  "080D0A5B0A1404040A4B0B0J0J2933062C3B0B0B0A2C190C180A1E0A2B063303083E070G07040A6C0C040A",
  "16041A36040A0B0B0B0B0B1G160B190D383J0B030B0A2C19040C16080C1B0A28190408160J080624380404",
  "0A2J190C0J16080J1B0A1B0A261A2D1E043A192103150D05191406041511060D06K40B0D0A540A2604U001",
  "400102242530200003429053143010034253E4030005542X40X27VGUH2E3502006X8EVG42X40X27UH06000",
  "82UH4210201028X8EYD5YF1X40X27UH42VG0800008X8EVG42YF1YD5X40X27UH1B801008X8EVG42YF1YD5X4",
  "0X27UH1B801065YD5YF1X4042UH14501007YD5YF1X40X27UH42VG24E702018YD5YF1X40X27UH42VGZOE148",
  "0101AYD5YF1ZUJX40X27UH42VGZOEa53248Am0201BYD5YF1ZUJX40X27UH42VGZOEa53a8814Bm01045YD5YF",
  "142X40UH3BIJ50301Ab2IYD5YF1b5342X40UHbAEb3Jb681BAq0103CbCGb1Bb2IbAEYD5YF1X40b3Jb68b534",
  "2UH14Ce8100Cb2IYD5YF1b5342X40UHbAEb3Jb68bT4b1B0Cq00026cBGYD5YF1X4042UH1C601038cBG42X40",
  "UHYD5cPJYF1cR3148X01028YD5YF1b53cBG42X40UHbAE2CB8a02019YD5YF1b53cBG42X40UHbAEdPB1C9a01",
  "04242eJ0020002242eJ0020000342eSEeJ01430100342eJ0eV4030004142010000342fL1fJ51430100342f",
  "L1fJ5143010904082071X6231402004T2302J2220aA2304YI2240XS2306522411eG51iW+WX+/ltmWbWmmWi",
  "eqmiemWWesWyWYbmWniWzuaYWWXuWmluXuWmWWbmdWkcZWaXyWZz+/lWWgaeW+XXWWcaeXreaaWZYbr00eWaWW",
  "WWWWXWWWWaXYWXXWYYWWWmWWWWaWWXWWYWeWWaYWWWWWWWYYWmaWWWmWWWmWeWWWWWWYWnWWWWWWYWnYeWWWWX",
  "WemW80aWYmWWWWWqmWXWWWnWWmnXXWWWeWaWWYWWWmWXeaWWYXXaWYWWYXXWeYWXWeWYWeWbWWWWWXfWemXWYY",
  "WWWenaWXWeWWaeW10YWecZXmmWWWWWWaWWWWWWWWWYWkWWWmWWaWiuWWWaWeWXceWvWWWWWmZmcWnWWWaWmicZ",
  "XWWWWWWZWWeWYWWWWWWWWXWWW00+/p/ul////+Y/xzx/+z/+kzzy+z/l/ttlxzx+//zlt/pxzzmlv//xyy/lx/",
  "z/l/x/d/m/////yb/k/z/xxz//kzt/z/k//tl/T00026789A0B"]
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
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward
