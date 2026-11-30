module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r13, Reg64.rdi, Reg64.rdx, Reg64.r9, Reg64.r8, Reg64.rcx, Reg64.r14, Reg64.rax,
  Reg64.rsi, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rcx),
  (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.rdx), (.gpr Reg64.rbx), (.gpr Reg64.r12),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdi), (.gpr Reg64.r15), (.gpr Reg64.r9),
  (.gpr Reg64.r8), (.gpr Reg64.r14), (.gpr Reg64.r13), (.slot 3 .w64), (.slot 10 .w64),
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
  "cC25102126070324380707095A3B0A3A0A0104040B0C040D010D0E00040004000441247A3C003E0F04303D",
  "0D3D040E03000419040D3E02040B40031304190313041003000002000609140B06040B0B0604260B2B0B36",
  "060B090B025B00040602314100000200010002500B0424121A010A0200240A1A0000123302130E291C0715",
  "181F1D0E691309032129030321A300682F003700350207050A012401040C08071001000203240A13030910",
  "083019060903170000223602160A291D051B181F1E0A691609062129060621A300S00100010254GP7N865E",
  "H4AIJK5440054GN865P7EH5FDE305250784GP7N865XSIXTJEHXUK08400154GEHXUKXSIXTJ05000084GP7N8",
  "65XSIXTJEHXUK1B84100C4GEHP7Y9BYKFN865XSIXTJXUKYECYAA13CXXG100C4GP7Y9BYKFN865XSIXTJYECY",
  "AAEHXUK3E30CeO346G4GYKFP7N865XSIXTJXUKYECEHZBDZBLZFEZFMYAAZN00GXieA001G4GYKFP7N865XSIX",
  "TJXUKYECEHZBDZBLZFEZFMYAAZN00GXieA002FYKF4GP7N865XSIXTJXUKYECEHZBDZBLZFEZFMYAA0Fie9000",
  "14G010001GYKF4GP7N865XSIXTJXUKYECEHZBDZBLZFEZFMYAAa3N0GXie9002JYKF4GP7N865XSIXTJXUKYEC",
  "EHZBDZBLZFEZFMYAAa43a3Na9Oa800JYie9000JYKF4GP7N865XSIXTJXUKYECEHZBDZBLZFEZFMYAAa43a3Na",
  "9Oa800JYie9007OYKF4GP7N865XSIXTJXUKYECEHZBDZBLZFEZFMYAAb1BaMPa43aVQaN6aNRa3Na9Oa800OYe",
  "ie900A44GEHXUKXSI1A401020000003C4GXUBXUKdD8dFFcP0dHDdB5EHcNAd97d8C0C0002A4GXUKdD8dFFcP",
  "0dHDdB5EHcNAd970A000154GXUKdD8dFFcP005000274GfB5fA7eUFeR8f37f8507Z000244GfJCfL7fK81A40",
  "10234GfJCfL713301010000003B4GfJCh88hAFgJ0hCEh6BgG3gH7h45h3D0B0002A4GfJCh88hAFgJ0hCEh6B",
  "gG3gH7h450A000154GfJCh88hAFgJ005000X502001P2332Q63A33B4395483A61713B73914A1703A71513B5",
  "391XP232332314N430834708232241280274B2357623720230826232241280E23082623224128062361423",
  "420238232227542252163222312224H2226922750227312224A22275422527632223122249230826232241",
  "280K226AA226A02219Y22223J22190xZdkocXnmYdsbgfodcWbvWWiWmWcWkkjmWxZdkocXnmYdsbgfodaWcWe",
  "eWeWWZsWWWW+dWWWdiWdceWWWWWWaaXXdmWkWWWyyWyy/miWWWWWXvuWyuvL0mWWWWWWWWWWWWWaWmmWWWWWWW",
  "WWWWXWXYWWWnWmYWmeeWWXWWWWmWXYmWWWaeWXWWaYWWWWWWWXWaaaWWWWWWWWW00mWYWeeWWWYWmeWWWaWWoW",
  "eemWWWWWWWWWWmWYWeeWWWYWmeWWfYWmWXWWWemeXWeaaWWWoWWWYWmmemWmYaWWnWYnWWWaWWWWnYYYWXeWWe",
  "XWY00XWWWWWWWWWWoWWWeWWWWuWWWWWWWWccWWWXWWWWWWWWWWoWWWeWWWWWWWWWWWXoaWWWcXYWWZaepYWWWW",
  "WWeWeWYZmWcWWWikWiiWWWWWWWWWuyYiWW00l/////+/xx/ll///x+/lzl/t+khmlkn/////////+/xx/ll///",
  "x+/l/dbx+//z///c/lz/lpt//+f///x++/k/+lxp/+ykwyp//t///+zvvvWXl//ly/xV000D69AB06C"]
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints := _decH #[
  "ZI301617131B1E1D1D0902093A5A5A5A2E0A02043B2E049F090F0E1205050A38111908040E02093737390B",
  "040E040A010E0411091B3E0E0B0B0407042S07040E4907042107040B0B0B080B090B3C041902093E5E5E5E",
  "2B0E02043E2B04460900042B0004100602A006020430040420362B0900L00000000BLD4GB7BHD37096JNHP",
  "FM5R0B0000BLD70964GB7BHD3JNHPFM5R1EB0100BLD70964GB7BHD3JNHPFM5R1EB01065LD7096D35R17501",
  "00BLD4GB7BHD37096JNHPFM5R2CBB0200CLD4GB7BHD3JNHPFM70965RY2C1BC0106HY3LLD4GBHD37096Y2CY",
  "N8YD5YETYI8JNY6FHPFM5R1AHhW0100HY3LLD4GBHD37096Y2CYN8YD5YETYI8JNY6FHPFM5R3ABEHhW0307EL",
  "D4GBHD3JNHPFM70965RY2CYN8YD5YET0EeW0000HY3LLD4GBHD3JNHPFM70965RY2CYN8YD5YETYI8Y6F17HZm",
  "W0109BLD4GBHD3JNHPFM70965RY2C0B00023D35RaT70300006aT7LD7096D35R1B601006aT7LD7096D35R1B",
  "601062D35R0200012D35R1B201002D35R2B0202032D35R10201002D35R10201072D35R102010G020015233",
  "98235316344311368Y72321A2308422933229332293X22293L2281B22148228562293H2293aH22860cuuWi",
  "WYrgsWWWiWiWcuWcztjxiWWWuWWWXmZuWuWZmWWWWXxmWWahmaXtuZiWZkxszsWWrgL0YWWYaWeWWWWWaeWmWo",
  "WWmWWWWWWWemWaWXWYWWmXWWWaaWeWWWaenWWmeWXWWeWWWWWWWaWW00XWWXYWbWWWWXWaWfWXWWgWWWWWWbae",
  "WYWWoXaWfWoWWoYeaoWWoaemWeaWWmWbWWWWWWYoWW00YeWWaWmWWYWmWaWaWYeXYipavaWWWWWaWWWWeWWXXu",
  "WWWWWfuXWWXoWWmWXaWncfoioWWWW00Zyd/zv/m////y/p/b/y//X//////mtd/x/+hyt/b+h/+xvdoh/+vtk/",
  "/dt/+l/m//////uh//V000769AB06C"]
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints := _decH #[
  "aA37161C0F1801023505002B120A23030D344E041000002808130200080102032400300000241020042920",
  "000024110919391A006104010131091919191A1501190924134601030606091A0333190A0906180303223A",
  "020A291B0E17151C1B0D691A090A21290A0A21A60360010001240A49000022330203291A0B1E1715160D69",
  "13090321290303B30061M00100010164G5TBCCF9677068000777964GE85TBCCF1E7Y0101A7796PB4GE8HEK",
  "55TBCCF10Ao4100A77964GE85TBCCFHEK5Q00Ag000364G5TBCCFXO877106810274GBCCFY0MXO8775T07400",
  "074GBCCFY0MXO8775T07400274GBCCFY0MXO8775T07400674GZ5TBCCFY0MXO8772057820064GXO877ZA0BC",
  "CF06X000284GZ5TBCCFY0MXO877ZB508800184GZ5TBCCFY0MXO877ZB5108810854GZA0CFXO87705400244G",
  "ZA0CFXO81644105C4GZA0CFbK5bMCb13bOBbI7aU6aV8bGEbFT0C4002B4GZA0CFbK5bMCb13bOBbI7aU6aV8b",
  "GE0B400164GZA0CFbK5bMCb1306400134GCFBC1A3210314G01000394GCFe37e55dG0e76e1EdVBdUA092002",
  "84GCFe37e55dG0e76e1EdVB0820090200192308Y12317XA2281D227002307N2281YS2301U22301XU5l////",
  "///////VXXmjntksXnmYdsbgfmyukWuYeWcuvxqnmiiWnzngoidcWbvWWdqiYWmeXaWWWdYWkeWuucWwiiXmWp",
  "YWvnuuZZWaL0XWaaWWWWWWWWWWeaWXXWWXWWWWWfWWWWWYWWmWWWWWWWWWeWaWXWWWW00YWWWWWWWYWeeWWWYY",
  "XWmWYeWWWWWWWaWWmYYWWWWmmeWWWaYWWmqmWmYfebamWWmonWWeYWmWWYmWWaWYWWmWYm00mWWWWWWWWoWWWW",
  "WWWWWWWWWeWWWWWWWWWamWWWWWWWuWWWmWWWWWWWWWWWWWYWWYWWXWXWWWWXeWemgeXfWW00X/x//////xx/ll",
  "///xxz+/yvl///////t++/xx///++/lzl/tx/+ks/+/xilrs//++uy//lv+l/vwp//p/x/+//w/V000269AB06", "C"]
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_reduce", [i64, .bool], [i64]), 1192),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_reduce_purge", [i64], [i64]), 1064),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 104)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_reduce", [i64, .bool], [i64]), 1192),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_reduce_purge", [i64], [i64]), 1064)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
