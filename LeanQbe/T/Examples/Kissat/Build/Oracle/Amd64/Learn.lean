module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rsi, Reg64.r14, Reg64.rdi, Reg64.rdx, Reg64.r13, Reg64.r9, Reg64.rcx,
  Reg64.r8, Reg64.r15, Reg64.rbx, Reg64.rbp, Reg64.r12]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rsi),
  (.flag CondCode.c), (.gpr Reg64.rax), (.gpr Reg64.rbp), (.gpr Reg64.rdx), (.gpr Reg64.rbx),
  (.gpr Reg64.r12), (.flag CondCode.nz), (.gpr Reg64.r8), (.gpr Reg64.r15), (.gpr Reg64.r13),
  (.gpr Reg64.r9), (.gpr Reg64.rdi), (.gpr Reg64.r14), (.slot 4 .w64), (.slot 6 .w64),
  (.slot 10 .w64), (.slot 5 .w64), (.slot 7 .w64), (.slot 12 .w64), (.slot 8 .w64),
  (.slot 9 .w64), (.slot 13 .w64), (.slot 11 .w64), (.flag CondCode.g), (.slot 3 .w64),
  (.slot 1 .w64), (.slot 2 .w64), (.slot 0 .w64)]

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
  "7300100020324051001500101020010u1000X4000XyyN00000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : x64Isa.Hints := _decH #[
  "cC261521270800243908080A533B0333030104040B0C040D010D0E05040504050441247F33053B0D04353E",
  "0E3E040B0005041A040E350204074C0010041A00100417000000020C000A14000B0400000B04200B200030",
  "00000A0002500C040002314100000200010002500004241215010502002403130505123002100F2A1C0816",
  "191D1E0F6A100A00212A000021A005692D0538053602080603012401040C09081501050200240310000A15",
  "09351A070A0018050522370217032A1E061F191D1B036A170A07212A070721A005S00150010254GP8N966E",
  "H43IJK5440054GN966P8EH5FDE055250784GP8N966XSIXTJEHXUK08400154GEHXUKXSIXTJ05000084GP8N9",
  "66XSIXTJEHXUK1784100C4GEHP8Y97YKDN966XSIXTJXUKYE3YAF10CXXG100C4GP8Y97YKDN966XSIXTJYE3Y",
  "AFEHXUK3B05CeO346E4GYKDP8N966XSIXTJXUKYE3EHZBEZF5YAFZNC0EgeA001E4GYKDP8N966XSIXTJXUKYE",
  "3EHZBEZF5YAFZNC0EgeA002EYKD4GP8N966XSIXTJXUKYE3E7EHZBEZF5YAF0Eae900014G010001EYKD4GP8N",
  "966XSIXTJXUKYE3EHZBEZF5YAFa370Ege9002HYKD4GP8N966XSIXTJXUKYE3EHZBEZF5YAFa4La37a9Ma8C0H",
  "oe9000HYKD4GP8N966XSIXTJXUKYE3EHZBEZF5YAFa4La37a9Ma8C0Hoe9007NYKD4GP8N966XSIXTJXUKYE3E",
  "HZBEZF5YAFb1Bb1NaMOa4LaVPaN0aNQa37a9Ma8C0NXaYe900A44GEHXUKXSI13401020000003C4GXUBXUKdD",
  "9dFDcP5dHEdB6EHcN3d98d8C0C0002A4GXUKdD9dFDcP5dHEdB6EHcN3d980A000154GXUKdD9dFDcP5050002",
  "74GfB6fA8eUDeR9f38f8607Z000244GfJCfL8fK9134010234GfJCfL810301010000003B4GfJCh89hADgJ5h",
  "CBh6FgG0gH8h46h3E0B0002A4GfJCh89hADgJ5hCBh6FgG0gH8h460A000154GfJCh89hADgJ505000X602023",
  "P2344Q63653A6357483631013A03584A1003601713A7358YL830132633031308210262203231B237778301",
  "3263303130207018210262203231123C7C83013263303130207018210262203231663973B8287443872790",
  "23D73227C5227B3224412249A23876427B288A224414289297A227C5227B32244142992479830132633031",
  "30207018210262203231K2236A223602285Y22244J22850xZdkocXnmYdsbgfodcWbvWWiWmWcWkkjmWxZdko",
  "cXnmYdsbgfodaWcWeeWeWWZsWWWW+dWWWdiWdceWWWWWWaaXXdmWkWWWyyWyy/miWWWWWXvuWyuvL0mWWWWWWW",
  "WWWWWWaWmmWWWWWWWWWWWXWXWWWWnWWWWmeeWWXWWWWaWXWmWWWWWWXWWaYWWWWWWWXWaaaWWWWWWWWW00mWYW",
  "eeWWWYWmeWWWaWWoWeemWWWWWWWWWWmWYWeeWWWYWmeWWfYWmWXWWWemeXWeaaWWWoWWWYWmmemWmYaWWnWYnW",
  "WWaWWWWnYYYWXeWWeXWY00XWWWWWWWWWWoWWWeWWWWuWWWWWWWWccWWWXWWWWWWWWWWoWWWeWWWWWWWWWWWXoa",
  "WWWcXYWWZaepYWWWWWWeWeWYZmWcWWWikWiiWWWWWWWWWuyYiWW00l/////+/xx/ll///x+/lzl/t+khmlkn//",
  "///////+/xx/ll///x+/l/dbx+//z///c/lz/lpt//+f///x++/k/+lxp/+ykwyp//t///+zvvvWXl//ly/xV0",
  "00F6ABC529"]
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints := _decH #[
  "ZI351718101F1B1E1E0A020A335353532B0302043F2B049G0A0G0B1206060339111A09040B020A38383A0F",
  "040B0403010B04110A1F3B0B0F0F0408042R08040B4A08042108040F0F0F090F0A0F3C041A020A3B5B5B5B",
  "2F0B02043B2F04470A05042F0504150702A507020435040425372F0A05L00000000BLE4DB8BSD07597JKHH",
  "FT5I0B0000BLE75974DB8BSD0JKHHFT5I1BB0100BLE75974DB8BSD0JKHHFT5I1BB01065LE7597D05I18501",
  "00BLE4DB8BSD07597JKHHFT5I2CFB0200CLE4DB8BSD0JKHHFT75975IY2C1FC0106HY3ULE4DBSD07597Y2CY",
  "N9YD6YEVYI9JKY6GHHFT5I13HhW0100HY3ULE4DBSD07597Y2CYN9YD6YEVYI9JKY6GHHFT5I33FBHhW0307EL",
  "E4DBSD0JKHHFT75975IY2CYN9YD6YEV0EeW0000HY3ULE4DBSD0JKHHFT75975IY2CYN9YD6YEVYI9Y6G18HZm",
  "W0109BLE4DBSD0JKHHFT75975IY2C0B00023D05IaT80300006aT8LE7597D05I1F601006aT8LE7597D05I1F",
  "601062D05I0200012D05I1F201002D05I2F5202032D05I15201002D05I15201072D05I152010F020535233",
  "A8235616348313361YN22A3322A3322A314301323X022A3L2211B223482215622A3H22A3aH22160cuuWiWY",
  "rgsWWWiWiWcuWcztjxiWWWuWWWXmZuWuWZmWWWWXxmWWahmaXtuZiWZkxszsWWrgL0YWWYaWeWWWWWaeWmWoWW",
  "mWWWWWWWemWaWXWYWWmXWWWaaWeWWWaenWWmeWXWWeWWWWWWWaWW00XWWXYWbWWWWXWaWfWXWWgWWWWWWbaeWY",
  "WWoXaWfWoWWoYeaoWWoaemWeaWWmWbWWWWWWYoWW00YeWWaWmWWYWmWaWaWYeXYipavaWWWWWaWWWWeWWXXuWW",
  "WWWfuXWWXoWWmWXaWncfoioWWWW00Zyd/zv/m////y/p/b/y//X//////mtd/x/+hyt/b+h/+xvdoh/+vtk//d",
  "t/+l/m//////uh//V00076ABC529"]
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints := _decH #[
  "aH3817150C1G01023D0D052F020520000B34520320000E343604150505200015020G00010205240G350505",
  "241525042A25050524110A1A3A130D411101310A1A1A1A13160104111A0A241047010007070A1300301A03",
  "0A07130000223F020F2A160D1B1G1E180E6A1F0A0F212A0F0F21A7006501050124034A0505223002002A13",
  "0F1B1816170E6A100A00212A0000B00561M0015001016495UBVCC97780680007977849EG5UBVCC167Y0101",
  "9977849EG5UBVCCH6KD159g0100A977849EGH6KDPF5UBVCC350BAp03256495UBVCCY6T781G68102749BVCC",
  "YEGY6T785U074000749BVCCYEGY6T785U074002749BVCCYEGY6T785U074006549Y6T78BVCC155G100749BV",
  "CCZJDYEGY6T781674101849BVCCZJDYEGY6T78ZP6084001849BVCCZJDYEGY6T78ZP6158410A549aD5CCY6T",
  "78054002449aD5CCY6T1744105C49aD5CCc3Gc5VbG0c78c1BbD7bE3bVDbU60C4002B49aD5CCc3Gc5VbG0c7",
  "8c1BbD7bE3bVD0B4001649aD5CCc3Gc5VbG0064001349CCBV1332103149010003949CCeI8eK6dV5eM7eGBe",
  "EFeD3092002849CCeI8eK6dV5eM7eGBeEF08200C020C39230012321Y32317XQ220082252O2200Q2270X822",
  "21T2306XK2210X522001YD5l///////////VeiZijxrmiiWnzngoidcZmcWoWXsckzaiZZWaligqpXvmXkeWXz",
  "ZWmWYXWamWWdYWkeWuucWwiiXmWpYWukcXmyiZZWaL0eoWWWWWWWWWWWWYWWmWWWWWWWWWeXWWeWWWmWWW00mW",
  "WWWWWWmYYWWWWmmeaWWoWWWWWWWXWWaWmmWWWaaYWWWXWmWabafWYWfbWqeWWmonWWeYWmWWYmWWaWmWaXWWeW",
  "Ym00aWWWWWWWWamWWWWWWWWWWWWYWWWWWWWWWXaWWWWWWWcWWWaWWWWWWWWWWWWWWYWWYWWXWXWWWWXeWeYoWm",
  "baXfWW00l+//////++/xx///++/lt/ch///////z/tt++////ttx/h/z+//prtj/x/jn+tl/++uy//lv+l/vwp",
  "//p+//tz//l/w/V00036ABC529"]
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_reduce_purge", [i64], [i64]), 1032),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 104)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 232),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_reduce", [i64, .bool], [i64]), 1160),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_reduce_purge", [i64], [i64]), 1032)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
