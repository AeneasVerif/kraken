module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r13, Reg64.rdi, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.rax, Reg64.rcx, Reg64.rdx,
  Reg64.r14, Reg64.r15, Reg64.rsi, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r12), (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.gpr Reg64.rcx),
  (.gpr Reg64.r9), (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.flag CondCode.nz), (.flag CondCode.nc),
  (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.r13), (.gpr Reg64.r14),
  (.gpr Reg64.r15), (.slot 6 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 5 .w64), (.slot 4 .w64), (.flag CondCode.z)]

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

@[expose] def hint_kissat_zero_tables_part1 : x64Isa.Hints := _decH #[
  "XM200011121314151617080908CA2BBB2BBB2BBB2A0B090CCA2A0C1A28141101080908AA02090C3A0C14AA",
  "01090C3A0C14AA01091C3A0CE0000000014D01000094D70L7J6H5F4D3B2911A9010094D70L7J6H5F4D3B29",
  "11A9010614D01000114D01000034DZJ1ZG41A3010034DZJ1ZG41A3010614D01000024DaB41A2010024DaB4",
  "1A201031b041A101001b041A101001b041A10101020015XB6M6M6M6U6XmWbgrimcWXgrhaXmWgrguWXecmbc",
  "zwqWYpkzggjxrfftkrbczwqWXgr90mYaWWWWYWaWWWWWmXWWWWWWmWmYWWWWWeWWWWWWWWWWWWWWWWWWWWeWW0",
  "0eXYWWWWXWYmWWWWeWqWWWWgeWeXWWWWWbWWWWWWWWWWWWWWWWWWWbaWW00mXWWWaWYWeWWXWWmYWWWeWWWWWW",
  "WimWWmWceWWWvWWWZaWWWimWWWWW00ddzv////y/ul////d+Z////Xl/ly/////m///////////////////mt/",
  "/V000042340"]
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : x64Isa.Hints := _decH #[
  "R2A1213151617101D1E1F14111A1A14111A1B080908X8A0B090CKA0C303X416GX24030000JX416GX24X0BX",
  "0HUISJQKOFI0X8LX6MMEKDG7E6C5A3821AJ0100JX416GX24X0HUISJQKOFI0X8BX8LX6MMEKDG7E6C5A3821A",
  "J010QP23651232512306123171233564351345Q22141221552210122111221212213M22141221552210122",
  "11122121221312216S22141221552210122111221212213722560bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgr",
  "gL0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWW00XWWWWWWWWgWWWWWWWWWWWWWWWYoWWWWWW00XWWWWWWWWWWWW",
  "WWWWWWWWWWW00/y////////X///////////////uh//////V00086234089"]
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : x64Isa.Hints := _decH #[
  "N14010102020A0303030C0A01010201030104010B010A0A000000000YqWcA0l/+/V00000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : x64Isa.Hints := _decH #[
  "XI3203030404050A0A0A010C0605151513131313131414141414141414141414141414141A120A1A1A1A1A",
  "1A1A1A111A011A11010230A0banaofaoaofaofaofaofaoeW000000aWWWWWmWWWWWWWWWWWWWWcA0////////",
  "//////////////z/V000112"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : x64Isa.Hints := _decH #[
  "361Y0202000XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW00d///",
  "/////////////////////////////////V00000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : x64Isa.Hints := _decH #[
  "XJ4A0904030C0503030C030A0A05040A0A04040C0A1A0305050406040101010C0705050605010503050404",
  "07040301010C0A0C0A103524B611A30101V2307000a40Y20XYqWcgWqnX00Xf//+//x/tvR0001223"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : x64Isa.Hints := _decH #[
  "61A090A0A0C0A00000000000YR00000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : x64Isa.Hints := _decH #[
  "81C0A040B0B090A0A1001A00100000001000ZxP00000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : x64Isa.Hints := _decH #[
  "YG5A0E1F040A0A030309030A0A0606040709070005050404020A0A0A010C0D021212151515151514141414",
  "14141414141414141414141A100A1A1A1A1A1A1A1A111A011A112A011A01111A011F0113171601N230A0fa",
  "nYenfafaofanaofaofaofaofaoWWWWW900000aeYaWXWWWWWaWWWWWWWWWWWWWWXomoW00X///////////////",
  "/////////////l/v+/V00016234089"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_state_impl : x64Isa.Hints := _decH #[
  "b266120105050A070A0D0D0D0C0A050507050D05010501050A050C010A050C0902070C0D07070C07010104",
  "02010102020C071702010D010E010F0F0F0C010D0D0E0D0F0D020D020D0101020C070C07020505010D010E",
  "0E0E0C0105050D050E050205020501050409020D010900000C00050E010901011E0E05050F0F0C090E0105",
  "0A0A0C00010D641A1512111617101D1E1F14131A1A14131A1B080908X8A0B090CKA0C7001A0010376B6LA6",
  "8KX6A70X751770102A6B6LA6YP78KZH4ZJ2ZKDZQ0X6A11A010176B6LA6YP78KZH4ZJ2301D703013bP3aRGb",
  "N4030000JbP3aRGbN4bLBbLHbJIbHJbFKbDFb70bTLbRMbBEb9Db57b36b11aV2aT51AJ0100JbP3aRGbN4bLH",
  "bJIbHJbFKbDFb70bTBbTLbRMbBEb9Db57b36b11aV2aT51AJ010T0A30B35704605101722215aT2215N23651",
  "2325123061231B1233564351345Q22141221552210122111221212213M2214122155221012211122121221",
  "312216S22141221552210122111221212213722561aC5XWWWW0bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgrgr",
  "WrWWWWWWWWWWWWWWWWWWWWWWWWWWWWWG0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWWWWWWWaWWWWWWWWWWWWWW",
  "WWWWaaWWWWWW20XWWWWWWWWgWWWWWWWWWWWWWWWYoWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWYYmmWWWW00XWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWuXrWWWXrWXomgqWcgWqnXWWbeWiq00d/y////////X///////////////uh////",
  "/////muv/zyxp//t/ul/+//x/tvwkl/z//V00086234089"]
@[expose] def ext_kissat_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 56),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 40)]

@[expose] def hint_kissat_init_state : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_init_state : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184)]

@[expose] def hint_kissat_init_workspace : x64Isa.Hints := _decH #[
  "55C0A0C0604100160010102027000e009040//5000012"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 184),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_deactivate_variable : x64Isa.Hints := _decH #[
  "ZE4A02091415483N1308030303011617151114010C040C2N2N2N0409030309230321092414092126111417",
  "0809030C3N052408040C24090607121A0A190C3820081101340419390A481A2009010F131E0D0E090C3822",
  "0204096A0A09270B0C22020C250C040A02392A2A0B0204091AD0000000164B8A9252C46106X800344B8A52",
  "9204400094B8A5292X61X06X84X27X4509YK00484B8A5292X61X06X84X2708YK00274B8A5292X61X06X840",
  "7YK00200000065Z21Z2JZ04Z0J4B05C0047Z21Z2JZ04Z0J4BZ97Z861A7C1107Z2JZ0J4BZ97Z86ZB2ZO01A7",
  "21185aLFZ2AZ2JZ0JaK116581008aLFZ2JZ0JaK1aN3aI0aQDb4K4E24684402AbB6aLFZ2JZ0JaK1aN3aI0aQ",
  "Db8Eb4K34A2A8327aN23167227192261XM2251E230AXN2261022510uWXpWZWucZWckWgWWiWjnvdWckYgWuW",
  "ZXuWYraiYcWepWWuXpWbgmWakdr10eYWWWWWWWWWWYWWWWWWWWWWXYWaYamWWWWWWWWWYWWWWWWWXXWmW00YWW",
  "eWaXWmYWmqWaWWXWYYWWmmqWaWnWYXYeWWXWWmWWaXWYafWWWWmmWW80iWWvWXWeYXWYYWWWWcWaueZeYYWWWW",
  "WXWeWWWWaWYWWXWeWWWamWWWWYWW00///v//iltz+/v++d/t//z/xx/+++d/t+aZhyfl//z/+///mz/vtX///+",
  "+/l/F00026234089"]
@[expose] def ext_kissat_deactivate_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_fresh_variable : x64Isa.Hints := _decH #[
  "XT311317101D1E121F1A14151A1A1A140604051505150514041A1AEA142C8814091201281A09040A0A2409",
  "0700031A0A190C381D081101340419390A481A404X46564BNK04200114B01000854BZ50X4656Z471A58110",
  "74BZ50X4656Z47Z63ZID1A7811D0202AM2305123351234512316123560232CN22511225212253122548225",
  "5P22500yWZWZikfuXdXaWiWpaewcopbrrgrgfYaegrgrgL0mWWWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWW00eWm",
  "mWaegWaWYaXXWWWaWWWWWWWWWWWWWWW00XmXcYWwWXWWWcWWWWWYWWWWWWWWWvpaWWWWW00Z////l++//tlZ/t",
  "/xtzz///t///////////////V00066234089"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_classify : x64Isa.Hints := _decH #[
  "C2A24090A0409381A110A0A2830000000014B141010224BE41A201000pWfmWD0Y00aWYXX0000lt/xzzV000",
  "00"]
@[expose] def ext_kissat_classify : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_zero_tables_part1,
    hint_kissat_zero_tables_part2, hint_kissat_fixed_bytes, hint_kissat_init_ptrs,
    hint_kissat_init_header, hint_kissat_calc_max_vars, hint_kissat_calc_extend_cap,
    hint_kissat_calc_scratch_cap, hint_kissat_init_arenas, hint_kissat_init_state_impl,
    hint_kissat_init_state, hint_kissat_init_workspace, hint_kissat_deactivate_variable,
    hint_kissat_init_fresh_variable, hint_kissat_classify]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
