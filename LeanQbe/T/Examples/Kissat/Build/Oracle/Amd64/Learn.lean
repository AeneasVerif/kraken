module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r13, Reg64.rdi, Reg64.rdx, Reg64.r15, Reg64.r14, Reg64.rcx, Reg64.rax, Reg64.r9,
  Reg64.r8, Reg64.rsi, Reg64.rbx, Reg64.rbp, Reg64.r12]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rcx),
  (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.rdx), (.gpr Reg64.rbx), (.gpr Reg64.r12),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.gpr Reg64.r15),
  (.gpr Reg64.r14), (.gpr Reg64.r9), (.gpr Reg64.r13), (.slot 3 .w64), (.slot 10 .w64),
  (.slot 11 .w64), (.slot 9 .w64), (.slot 2 .w64), (.slot 1 .w64), (.slot 5 .w64),
  (.slot 7 .w64), (.slot 4 .w64), (.slot 8 .w64), (.slot 6 .w64), (.flag CondCode.g),
  (.slot 0 .w64)]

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

@[expose] def hint_kissat_determine_new_level : x64Isa.Hints := _decH #[
  "73001000203240010010001000u1000X4000XyyN00000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : x64Isa.Hints := _decH #[
  "cE25102126070324380707095A3B0A3A0A0C04040B0C040D010D0E00040D00040D000441247A3D003C0E04",
  "303F0F3F040C03000419040F3C02040B40031304190313041003000002000609140B06040B0B0604260B2B",
  "0B36060B090B025B00040602314100000200010002500B0424121A010A0200240A1A0000123302130C291D",
  "0715181E1F0C691309032129030321A300682E003700350207050A012401040D08071001000203240A1303",
  "0910083019060903170000223602160A291F051B181E1C0A691609062129060621A300S00100010254GP7N",
  "865EH4AIJK5440054GN865P7EH5FDE305250784GP7N865XUIXVJEHY0K08400154GEHY0KXUIXVJ05000084G",
  "P7N865XUIXVJEHY0K1B84100C4GEHP7YBBYMEN865XUIXVJY0KYGDYCA13CXXG100C4GP7YBBYMEN865XUIXVJ",
  "YGDYCAEHY0K3C30CeO346G4GYMEP7N865XUIXVJY0KYGDEHZDFZDLZHCZHMYCAZP00GXieA001G4GYMEP7N865",
  "XUIXVJY0KYGDEHZDFZDLZHCZHMYCAZP00GXieA002FYME4GP7N865XUIXVJY0KYGDEHZDFZDLZHCZHMYCA0Fie",
  "900014G010001GYME4GP7N865XUIXVJY0KYGDEHZDFZDLZHCZHMYCAa5N0GXie9002JYME4GP7N865XUIXVJY0",
  "KYGDEHZDFZDLZHCZHMYCAa63a5NaBOaA00JYie9000JYME4GP7N865XUIXVJY0KYGDEHZDFZDLZHCZHMYCAa63",
  "a5NaBOaA00JYie9007OYME4GP7N865XUIXVJY0KYGDEHZDFZDLZHCZHMYCAb3BaOPa63b1QaP6aPRa5NaBOaA0",
  "0OYeie900A44GEHY0KXUI1A401020000003C4GY0BY0KdF8dHEcR0dJFdD5EHcPAdB7dAD0C0002A4GY0KdF8d",
  "HEcR0dJFdD5EHcPAdB70A000154GY0KdF8dHEcR005000274GfD5fC7f0EeT8f57fA507Z000244GfLDfN7fM8",
  "1A4010234GfLDfN713301010000003B4GfLDhA8hCEgL0hECh8BgI3gJ7h65h5F0B0002A4GfLDhA8hCEgL0hE",
  "Ch8BgI3gJ7h650A000154GfLDhA8hCEgL005000X502001P2332Q63A33B4395583A31613B6391583A31613B",
  "6391XP232732318N430934608272281290264B2356623720230926272281290E2309262722812906236142",
  "3420238232227542252163222312224H2226922650226312224A2227542252663222312224923092627228",
  "1290K223AA223A02219Y22223J22190ZiizweuccWe+urfceyuWtaWXmYWWuXvvsWZiizweuccWe+urfceymWu",
  "XXWXWWWkuWWWZuyWWWzmWyvWWWWWWWmmaa+WXuWWZpmZpp+XmWWWWWXvuWyuvL0YWWWWWWWWWWWWWWmYYWWWWW",
  "WWWWWWWaWaeWWYaYWeYXXWWWaWWWYWWagWWWWnWWaWWmeWWWWWWWaWmeaWWWWWWWWW00YWWeXXWWWWeYXWWWWm",
  "WYeXXYWWWWWWWWWWYWWeXXWWWWeYXWWXaeYWWaWWXYXWaXWmmWWYeWWWeYYXYWYWemWYaWgaWWWmWWWYaeaYWX",
  "WWWeXWY00aWWWWWWWWWYeWWXWWWWZWWWWWWWWWuuWWWaWWWWWWWWWYeWWXWWWWWWWWWWWWcemWWWuaeWWinYie",
  "WWWWWXWXWWekWWuWWXnuXnmWWWWWWWWWuyYiWW00X//////x/llzz////lxz/r/+/vvkXzwd/////////x/llz",
  "z////lxz/yytlx//t//yxz/tz+k///vd///lxxzx/v/kl/xnxhol/+////xtdpvWX///ly/xV000D6ABC043"]
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints := _decH #[
  "ZI301617131B1C1F1F0902093A5A5A5A2C0A02043B2C049E090E0C1205050A38111908040C02093737390B",
  "040C040A010C0411091B3C0C0B0B0407042S07040C4907042107040B0B0B080B090B3D041902093C5C5C5C",
  "2B0C02043C2B04460900042B0004100602A006020430040420362B0900L00000000BLF4GB7BHD37096JNHP",
  "FM5R0B0000BLF70964GB7BHD3JNHPFM5R1CB0100BLF70964GB7BHD3JNHPFM5R1CB01065LF7096D35R17501",
  "00BLF4GB7BHD37096JNHPFM5R2DBB0200CLF4GB7BHD3JNHPFM70965RY2D1BC0106HY3LLF4GBHD37096Y2DY",
  "N8YD5YETYI8JNY6EHPFM5R1AHhW0100HY3LLF4GBHD37096Y2DYN8YD5YETYI8JNY6EHPFM5R3ABCHhW0307EL",
  "F4GBHD3JNHPFM70965RY2DYN8YD5YET0EeW0000HY3LLF4GBHD3JNHPFM70965RY2DYN8YD5YETYI8Y6E17HZm",
  "W0109BLF4GBHD3JNHPFM70965RY2D0B00023D35RaT70300006aT7LF7096D35R1B601006aT7LF7096D35R1B",
  "601062D35R0200012D35R1B201002D35R2B0202032D35R10201002D35R10201072D35R102010G020015233",
  "A8235716348311369Y72321A2309422A3322A3322A3X222A3L2291B221482295622A3H22A3aH22960cuuWi",
  "WYrgsWWWiWiWcuWcztjxiWWWuWWWXmZuWuWZmWWWWXxmWWahmaXtuZiWZkxszsWWrgL0YWWYaWeWWWWWaeWmWo",
  "WWmWWWWWWWemWaWXWYWWmXWWWaaWeWWWaenWWmeWXWWeWWWWWWWaWW00XWWXYWbWWWWXWaWfWXWWgWWWWWWbae",
  "WYWWoXaWfWoWWoYeaoWWoaemWeaWWmWbWWWWWWYoWW00YeWWaWmWWYWmWaWaWYeXYipavaWWWWWaWWWWeWWXXu",
  "WWWWWfuXWWXoWWmWXaWncfoioWWWW00Zyd/zv/m////y/p/b/y//X//////mtd/x/+hyt/b+h/+xvdoh/+vtk/",
  "/dt/+l/m//////uh//V00076ABC043"]
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints := _decH #[
  "aA37161D0E1801023505002B120A23030F344C041000002808130200080102032400300000241020042920",
  "000024110919391A006104010131091919191A1501190924134601030606091A0333190A0906180303223A",
  "020A291B0C17151D1B0F691A090A21290A0A21A60360010001240A49000022330203291A0B1C1715160F69",
  "13090321290303B30061M00100010164G5TBDCE9677068000777964GE85TBDCE1C7Y0101A7796PB4GE8HCK",
  "55TBDCE10Ao4100A77964GE85TBDCEHCK5Q00Ag000364G5TBDCEXO877106810274GBDCEY0MXO8775T07400",
  "074GBDCEY0MXO8775T07400274GBDCEY0MXO8775T07400674GZ5TBDCEY0MXO8772057820064GXO877ZA0BD",
  "CE06X000284GZ5TBDCEY0MXO877ZB508800184GZ5TBDCEY0MXO877ZB5108810854GZA0CEXO87705400244G",
  "ZA0CEXO81644105C4GZA0CEbK5bMDb13bOBbI7aU6aV8bGCbFT0C4002B4GZA0CEbK5bMDb13bOBbI7aU6aV8b",
  "GC0B400164GZA0CEbK5bMDb1306400134GCEBD1A3210314G01000394GCEe37e55dG0e76e1CdVBdUA092002",
  "84GCEe37e55dG0e76e1CdVB0820090200192309Y12316XA2291D226002306N2291YS2301U22701XU5l////",
  "///////VXXmjntksXnmYdsbgfmyukWuYeWcuvxqnmiiWnzngoidcWbvWWdqiYWmeXaWWWdYWkeWuucWwiiXmWp",
  "YWvnuuZZWaL0XWaaWWWWWWWWWWeaWXXWWXWWWWWfWWWWWYWWmWWWWWWWWWeWaWXWWWW00YWWWWWWWYWeeWWWYY",
  "XWmWYeWWWWWWWaWWmYYWWWWmmeWWWaYWWmqmWmYfebamWWmonWWeYWmWWYmWWaWYWWmWYm00mWWWWWWWWoWWWW",
  "WWWWWWWWWeWWWWWWWWWamWWWWWWWuWWWmWWWWWWWWWWWWWYWWYWWXWXWWWWXeWemgeXfWW00X/x//////xx/ll",
  "///xxz+/yvl///////t++/xx///++/lzl/tx/+ks/+/xilrs//++uy//lv+l/vwp//p/x/+//w/V00026ABC04", "3"]
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_reduce_purge", [i64], [i64]), 1080),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 104)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_reduce_purge", [i64], [i64]), 1080)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
