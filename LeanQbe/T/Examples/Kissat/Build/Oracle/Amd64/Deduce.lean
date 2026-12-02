module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rax, Reg64.r9, Reg64.rcx, Reg64.rdx, Reg64.rdi, Reg64.rsi, Reg64.rbx,
  Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r9), (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r8), (.flag CondCode.nc),
  (.flag CondCode.z), (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.slot 2 .w64), (.gpr Reg64.r15), (.gpr Reg64.rbp),
  (.gpr Reg64.r14), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r13), (.slot 6 .w64),
  (.slot 3 .w64), (.slot 4 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 5 .w64),
  (.slot 9 .w64), (.slot 0 .w64), (.slot 1 .w64), (.slot 19 .w64), (.slot 17 .w64),
  (.slot 10 .w64), (.slot 20 .w64), (.slot 15 .w64), (.slot 11 .w64), (.slot 18 .w64),
  (.slot 16 .w64), (.slot 13 .w64), (.slot 21 .w64), (.slot 12 .w64), (.slot 14 .w64)]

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

@[expose] def hint_kissat_analyze_literal : x64Isa.Hints := _decH #[
  "I401112132302022421050637251816751214300120010300000025495ACBH3P105I004A230002321X1222",
  "0H22320ZnsgdcuqcZmiuwL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWWaWW00l//++//z/llnz//V00030"]
@[expose] def ext_kissat_analyze_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_analyze_reason : x64Isa.Hints := _decH #[
  "aC3517120A0126180C3D060D0106170203041E111A1F303000000602062G0G07020614020623150206032H",
  "0402061704308080805200040630520607060C020C45272702040G05010G21060131060102060C0C121H11",
  "1A1F2313121E1A10623G0202042A070106060C070106250106062E1205042A01060A01065A13111D1F2G02",
  "022421050637251816751214G001200105449ND6II8046001449I8ND6I2CG4C211849I8JCVBX41X6AND6I1",
  "38c4100A49I8JCVBX41X6AND6IX2EX8F2H2Ac422A7YF349I8ND6IJCVB07XO0009YF349I8JCVBX41X6AND6I",
  "129i81009YF349I8JCVBX41X6AND6I129i8107549ND6II8aAC05M001649ND6II8aACaBG06M001649ND6II8",
  "aACaL206M00314953JEKB10500A49bHLbJFbBMND6IbMNbDHI8bFO63JEKB1AXG6X08HcMCc5B49bHLbJFbBMN",
  "D6IbMNbDHI8c61c4KcBGbFOcHAc2J1EHXgc010501200105549dKAdQDdVGe7105I00QE2364T2320aK430531",
  "404250241XI2350123713238628393331346322V2207C22285226232209443313260433132632214643313",
  "46043313461221312214022122221312214022122221312214022120ZnsgdcuqcZmiuwrWWWWWWWWiWiWXmW",
  "WXmkbgsrgWWXuXmZWuuWWX+uWdxtxtxtxWWWcWYuXWXmWkgrWYWkfn40XWWeWWXXWYWYWWWWWWWWXWeWeWWYYW",
  "YemWWmWWWWWWWWWmmWYWXWaWYWWWWeeWWWW00mmWXWeebXWWWWWWWWmWaXeWmoXanaaWWWWWWWmaWaWWXXWXae",
  "WWgWWWWWWWWYefWXaWoYeXaWWWaanWYW90YWWWeWWWWaWWWWWWWWWWWaWaWWWWWWmdWWWWWWWWuWuWWWWWWWce",
  "XWvmvmvmvWWWYWWeWWWmWdWWWWiceW00///++//z/llnz///////+l/pzl++hysitt//////+/t/twtzz/ytd/",
  "/X////////vla/yt+fvlyt///tsj/v/D000A6789ABC"]
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : x64Isa.Hints := _decH #[
  "D23181A27020206243101061216400000001463AA8849040001463AA88491240101563AA8849K20500000a",
  "ecXaWcL0mYWWXWm00eXWYWme00YWWWW00ldz/x+/lV00000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : x64Isa.Hints := _decH #[
  "b14C1F0E323105074D1104320247090423330347020609040206161G04303A003006030802062222062702",
  "12061A02110104111907160903061909030639132909300009070904510100043545011204020501045109",
  "244330033307020608360A09010206294713025704113101514101514101514101520104061F3F0F520602",
  "0409000925090D0D37020A31091211150A38083202040208044305020303020439N00120010066P4HAF8CB",
  "E5E1Q6X111286P4HQDAF5EMQ8CBE198XL11096P4HQDAF5EMQ8CBES12929XL23794HY0G6P8CBEQDAF5EMQ18",
  "9j411094HQDAFY0G5EMQ6P8CBE32389ZI372A4HY0G6P8CBEQDAF5EMQYK80Az4001A4HY0G6P8CBEQDAF5EMQ",
  "YK80Az40029Y0G6P4H8CBEQDAF5EMQ09j200014H010001BY0G6P4H8CBEQDAF5EMQYK8Z3A0BXz2002EY0G6P",
  "4H8CBEQDAF5EMQZ42Z3AYK8ZCNZA10EZj2000EY0G6P4H8CBEQDAF5EMQZ42Z3AYK8ZCNZA10EZj2006IY0G6P",
  "4H8CBEQDAF5EMQa79ZRKZ42a5IZT3Z3AYK8ZCNZA10IXqj20078MQ5E4H8CBEY0GQD6P20A8c32309Y0G6P4H8",
  "CBEQDAFMQ5E421A99j24F48MQ5E4H8CBEY0GcBAQD198c3111BcC98CBEQDY0GcA0cJ3cBAMQ5E4H12Bz9110B",
  "cC98CBEQDY0GcA0cJ3cBAMQ5E4H12Bz91167MQ5E4H8CBEY0GcBA07Y30015MQ5E4H8CBE05300114H0100025",
  "4HfN1fJ9g785E125K10J040B60A5D23042231112313YP232402242R2355P2345422240236232255B2244O2",
  "244B2225B2244A221102240XF2240a522411bP6pnuWZmWddXgXuXuXWWW/dWWlpv+ldvy/dWX+fkWWkWZpmWe",
  "WdiWWaW+dWWkuWkjiWYWWWqaaaXmwWZpmaWWWldWdpmtWZt50XWWWYWWaWWWmWaWeeWWXWWWWWWWWWWWWeWWWY",
  "WWaWWWWWWWWWWWWWWWWWWWWWWWWWWWYWXWaaWeWWWWYWeWWWWWaWWWW00meXXWWYWWWeWYWaaWWWqWWWWWWWWW",
  "WXaWYWXWWYeWWmWWWWnWmXWeaWWXaWWWXWaaYXWWmYYWaWWWnXaamWXWWYWXeW00uaXmWZYmWWyW+WYWWZZmYX",
  "nycdmu+ZZmWcWcWWdWXnuWWWZaeWWWcXYWcencaWWWWWWWmWeWXWWXnuaWWWZZmXnmpWXo00l//+llzz//x///",
  "l/x/pp//+Z//////////yt/x/yukvl/+////+j+/z/lp//yp///z/ttxz/+lxv/ol/+zypo//zl/x/yl/V0007",
  "6789ABC"]
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : x64Isa.Hints := _decH #[
  "aR4H100F391307213A07020601470206050206250511130E5C420408000832023909090631170206010502",
  "06222206270212061101080812020412190716090306190903061309290910000907090722020004350212",
  "070205020722093202041213071601090611010906190D2101100001070307220230043502120702050307",
  "2201AD2A3A03190642020206170206371206371601020209091909N0012001004BF4G5F8H2DA4423084GF9",
  "A068H3BF5F8H2D28YA23984GXMCXGE8HBF5FX9AX8D128d0100B4GXMCXGE8HBF5FX9AX8DYA9XU0XF312Bt01",
  "0564GXMCXGE8HBF5F06X000184GBF5F8HXMCX9AXGEX8D08b400184GBF5F8HXMCX9AXGEX8D08b400284GXMC",
  "XGE8HBF5FZA8X9A08d000014G010001A4GXMCXGE8HBF5FZA8X9AX8DZ810A/0002C4GBF5F8HXMCZA8X9AXGE",
  "Z81X8DZIBZG20Cx4000C4GBF5F8HXMCZA8X9AXGEZ81X8DZIBZG20Cx4006G4GBF5F8HXMCZA8X9Aa89ZV3XGE",
  "a6KZ81a0JX8DZIBZG20GhZ400664GXMCXGE8HBF5F06X000014G01000184GXMCXGE8HBF5FX9AZA808d0002A",
  "4GXMCXGE8HBF5FZA8X9AbB3b920Ad0000A4GXMCXGE8HBF5FZA8X9AbB3b920Ad0006E4GXMCXGE8HBF5Fc11b",
  "O9bVBZA8bPDX9AbB3b920EYv000654GXMCXGE8HBF195010364GXMCXGE8HBFdI9126010074GXMCXGE8HBFdI",
  "9dG3117010I04096075ZN230602260O43143062424126012325D4314306242412605233532342322525225",
  "3D2223G2222522135431430624241260XE23223bT6Z66ZN51ZrgzyWWZmXuXW+akiapoWyZWWXWkWyXmWpWWa",
  "WWXefWWuWWeZmWcWYiWWmWWbXWeeZXqWWWsWkkXz+gWWWZuWkWt50eaWYaWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "aWWWWWWWWWWWWWWWWWWWWmWYWeeWaWmWWWWWWWWWnYWWmWWW00aYYXYeWmWWWWWWWWaeaWmeWWYeWWYWeeaYWW",
  "WXYXWaYWWfWWWeXXWmeWXWaaWYefWaWWWWWWqenaWfWYW00bWaWmWeWYYWcaWWWWWXYWWWYaWWnYXWWWWWWXWW",
  "WemWWWnWYaeaWWWWWWaWWmWYWWWWYXcbWeaWWWWWuWdWn00Z//////ptvxzxW+/////////plt+/d//vd//x/l",
  "ltx///yxz/tv//a///lzz+/l/y/tp/vdb/t//d//+tcyt/b/x/V00056789ABC"]
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_on_the_fly_subsume : x64Isa.Hints := _decH #[
  "V570512281700100031010017110701311701120702410701311709080601085000000030000001449C25A",
  "830440031490100014C25AF8830460000hmXZmYXkWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWXW50Xm",
  "WWWWWcWWYiWY00Z/+c//t//lx/+z//z/L00000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : x64Isa.Hints := _decH #[
  "mS8512012402051711020806100C3D060D0806170203041E11181F3A3A0A0A0602062G0G0702061402062A",
  "1502060A2H04020617043A8A8A8A520A04063A520607060C020C45272702040G05010G2106013106010206",
  "0C0C121H11181F2A0A020E080307623G02020428070106060C070106250106062E12050428010608010652",
  "18131G1D2A010124230506072508166501148113181G1D2A020224280506072503166502148113181G1D2A",
  "02022428050627250316650214720805111A131C101G2D12D50D2G0A010427073507080511030517010208",
  "161F023H060H08061702010402010308223202020608062E0E070806140806221508060220040806170438",
  "8888885208040638520607060E020E35171702040005010021060131060102060E0E02010803001E080201",
  "000E07623E03030422070106060807010625010606201305042E01060001065F00010E0H18020214210506",
  "072500166502146F0207022407060715070E0H051701051607050228170A1A0A33030A1718070828170812",
  "07024A070A2A170308060A080203080A070202062431010612161702571107011107010516070521170818",
  "08320208171207021207020203080A0702020624310106121603080A170202062431010612160G03080A17",
  "02020624320206111603080A17020206243202061116150203180A0702020624310106121603180A170202",
  "0624310106121613181A171502020206042431010612161502Y50012001001491010107349X2DT00320013",
  "49X2DT02CG32211749T0UCXABXF1XH8X2D137Y4100AUCXA3XAB49X2DXH8XF1XDEXJFT02H2AH22A6YQ349X2",
  "DT0UCXAB06K0008YQ349T0UCXABXF1XH8X2D128a81008YQ349T0UCXABXF1XH8X2D128a81074X2D49T0aLC0",
  "490015X2D49T0aLCaMG0590015X2D49T0aLCb020590031495AJENB10500949bSMbUFbMIX2Dc1KbOHT0bQL6",
  "AJENB19G6X09GcTCcCB49bSMbUFbMIX2Dc1KbOHT0cD1cBNcIGbQLcO8c9J1EGrY010A549dR2e1Ge6AeE305I",
  "003149010005549fA1fGGfLAfT805G008549gP1gVGh4AhC805G003249i80020002249iLR1G20110B49iLRi",
  "HSiFOiQTiD1iDJiNGiNBiJCi9U3823B0307D49jUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9U0DYW20001490",
  "10005G49kEHjFAk9FjUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9U0GmWM001G49kEHjFAk9FjUNjBDjVViLRi",
  "HSiFOiQTiDJiNBiJCjEGi9U2E0GmWM211K49k9FkALkMX0kP1kQ3kEHjFAjUNjBDjVViLRiHSiFOiQTiDJiNBi",
  "JCjEGi9U10KeWk4100M49k9FkALkMX0kP1kQ3kEHjFAjUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9UkOIkRK2",
  "M8MeWk422AJm1049kEHjFAk9FjUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9UkALkMX00JbWXC000Lm1049k9F",
  "kALkMX0kP1kQ3kEHjFAjUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9U12LmWy8100Lm1049k9FkALkMX0kP1kQ",
  "3kEHjFAjUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9U12LmWy8107H49kEHjFAk9FjUNjBDjVViLRiHSiFOiQT",
  "iDJiNBiJCjEGi9UnSE0HYmWM001I49kEHjFAk9FjUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9UnSEnT00IYmW",
  "M001I49kEHjFAk9FjUNjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9UnSEo420IYmWM003D49jUNjBDjVViLRiHSi",
  "FOiQTiDJiNBiJCjEGi9U58210EDYW2500N49oSX1oTKoPX2kEHjFAoVX3oQ0oQIk9FoRX4jUNjBDjVViLRiHSi",
  "FOiQTiDJiNBiJCjEGi9U68X5MX6X01NYWYXG6X09UpRLpAX049oSX1oTKoPX2kEHjFAoVX3oQ0oQIk9FoRX4jU",
  "NjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9UpB1p9X6pGEpM2p7X51MUjeWec010AH49jUNjBDjV3iLRiHSiFOiQ",
  "TiDJiNBiJCjEGi9UqPFqSEqV8r610HYgW2003E49jUNs0FjBDjVViLRiHSiFOiQTiDJiNBiJCjEGi9U12EaW21",
  "0A149010006349sO2sI1030002149010001449sO2sI1sR80480034uA3uCAuB84912401014uA3uCAuB84904",
  "00025uA3uCAuB849uK2050004649v02sEHsDEi9UjVV0600031490100084wE3wGAwF84912401014wE3wGAwF",
  "8490400025wE3wGAwF849wO20500024x23x4Ax384912401014x23x4Ax38490400025x23x4Ax3849xD20500",
  "024xO3xQAxP84911401014xO3xQAxP8490400025xO3xQAxP849y310500024yD3yFAyE84911401014yD3yFA",
  "yE8490400025yD3yFAyE849yO10500034z53z8Az784912401014z53z8Az78490400025z53z8Az7849zG205",
  "00024zQ3zTAzS84912401014zQ3zTAzS8490400025zQ3zTAzS849+62050002249i800200005+H3+LA+J849",
  "i8012501056+H3+LA+J849i80/2206000YMY12320aK430531204250221XH23460236112374363313543200",
  "8383331354320V2266C2207522423226844331324043313243221564331354043313541221312215022122",
  "22131221502212222131221502212dM23K1AC3A83273J23H0396333C22138422929AA224H72353022A5J23",
  "F012381523B3283443611B037BG2226V221772372YP630531634206250261224XA23L4023G102363023420",
  "23DB3A3I03C13733E23BBV222G763842242474222I123723421424B3221L543C03BB02218122170221E743",
  "C03E21221C022170221E0221B2221C022170221E0221BC2353I23F0X223F0423F0123F0O22659230532250",
  "0225002250022655221KZT230532250022500225052265L223KcF221J0XWaecYmWaYrWemiYeWfWemiYeWYW",
  "WnWuamWmXYXmfWXWWnWuamWmXYXmfWWWWXWamymsWeWaWpyWWnWuamWWWWWsWfuXWsWfXvXiWeWWWXWWaWWccv",
  "XpiecWZaeWWWWWWWWcWcWWuWWWudWWeWWWdWcWeaeWWX+uWdxtxtxtxWWWcWYuXWXmWkWWYWkfWmeWdWiZX/+s",
  "rgmWccvXpiecZWvnrguccvXpiecWZccrhWijoZcumiWcijgmWWWWWWWcWcWWuWWWudWWjgqWWZmZWcXnmWWZzm",
  "WltltltlsWWWiWbmYWZWWyrgWaWymfWipgL0emYWWWWXWWXWaWeYWWXWaWeYWWWYWeWmaWWaWmXWeWWYWeWmWW",
  "WaWmXWWWWWWWWWWWWWWWWWWWWYWeWmWWWWWWWWWWWWWWWWWWWWWWWWmaYWaWWWWWWXWmmWWWWWWWWmWaWWWmmX",
  "WXWWWWWWWaWWWWWWWWYemWWmWWWWWWWWWmmWYWXWaWYWWWeeWWWWWWYWaWWWWWWWWXWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWaWWWmmXWXWWWWWWWWYWmWmWWaaWWnWWXWWWWWWWWWXXWWaWYWeWaWWW",
  "WmmWWWWXWWW00eXWaXeWaWWmYWaXWmWmYWaXWmXXWaWeYXWYWeWmaYWXWaWeYXWYWeWmaYWWaWnWWXWqnWmYWW",
  "aXWaWeYXWWXXWXWWaXWXYWWYWqnWemgYneYWWWYaWWmefeeWWWWWWeWYWqWefWoeoYWXWWWYWmWmWWemXaeWWg",
  "WWWWWWWWYefWXaWoYeXaWWaanWYXaYXeYnWaWWWWWaWWWYaWWmeegYWWWWWWYaWWmefeeWWWWWWaeWXWmommWW",
  "WWWWWeWYWqWefWoeoYWXWWWWXWeWeWWYYWYemWWqWWWWWWWWamoWYeXaamYeWWWefYWaYemaW00YWWWWWWWWWa",
  "WWWWWWWaWWWWWWWWeWWWWWWWmWWWWWWWeWWWWWWWmWWWWWWWWYiWYWWWWWWiWWWWeWWWWWWWYWWWWWYWWauWaW",
  "WWWWWWWWWWWWeWWaWWWXWWWWWWWWWWYWYWWWWWWeZmWWWWWZWZWWWWWWWceXWvmvmvmvWWWYWWeWWWmWdWWWic",
  "eWWWWWWWXWWWWWWWWWWeWWaWWWWeWWWWWWeWWaWWWXWWWWWWWmWWeWWWYWWWWWWWWWWWYWYWWWWWWeZmWWWWWW",
  "XmXmWWWWWWWimYXpXpXpXoWWWaWWmWWXWWkWWWWuimWWWWW00x/dz/tzllt/+lx/tz+/+lx/tz+/zy/t/lxz/v",
  "/l+/tx/y/t/lxz/v/l+/tx//t+z//z+sz+/xt/ty/t/lxz//yj/z//tz/zx//x+sz/k/hwjlx///xt/+/lill/",
  "/////d/v+t/lb+hchx/z///x+/+/g/k/ytd//X////////vla/yt+fvlyt//tsj/vztuzlwz/t/////t///xt/",
  "+/llZx//////xt/+/lill//////tl/z++u+////////d/v+t/lb+hchx/z////z/l/lrlxx/vkl/+Z////////",
  "o+f/vlypo/vl///lix/pxklt/V000M6789ABC"]
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 344),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 328)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
