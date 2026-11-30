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
  (.slot 11 .w64), (.slot 12 .w64), (.slot 20 .w64), (.slot 15 .w64), (.slot 18 .w64),
  (.slot 16 .w64), (.slot 14 .w64), (.slot 21 .w64), (.slot 10 .w64), (.slot 13 .w64)]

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
  "aE3517120A012608080C3D060D0106170203041E111A1F303000000602062G0G0702061402062315020603",
  "2H040206170407308080805200040630520607060C020C45272702040G05010G21060131060102060C0C12",
  "1H111A1F2313121E1A10623G0202042A070106060C070106250106062E1205042A01060A01065A13111D1F",
  "2G02022421050637251816751214G001200105449ND6II8046001449I8ND6I2CG4C211849I8JCVBX41X6AN",
  "D6I138c4100A49I8JCVBX41X6AND6IX2EX8F2H2Ac420A7YF349I8ND6IJCVB07XO0009YF349I8JCVBX41X6A",
  "ND6I129i81009YF349I8JCVBX41X6AND6I129i8108549ND6II8aBC05M001649ND6II8aBCaCG06M001649ND",
  "6II8aBCaM206M00314953JEKB10500A49bILbKFbCMND6IbNNbEHI8bGO63JEKB1AXG608HcNCc6B49bILbKFb",
  "CMND6IbNNbEHI8c71c5KcCGbGOcIAc3J1EHXec010501200105549dLAdRDe0Ge8105I00Q12364V2320b2430",
  "531404250241XI2350123713238628393331346322V2207C22285226232209443313260433132632214643",
  "31346043313461221312214022122221312214022122221312214022120yjonvsbXmyZccreWWWWWWWZWZWW",
  "iWWWiZngrrgmWWkWiWuccWWWlsWX+z+z+z+uWWWcWYuXWXmWkgrWYWkXn40eWYWWWeeWmWmWWWWWWWWeYWYWWW",
  "mmWoaWWaWWWWWWWWWWmmWYWXWaWYWWWWeeWWWW00aaWWeYYXeeWWWWWWWaWXWgWaamfafXWWWWWWWaXWXWWWee",
  "WfYWWYmWWWWWWWWgefWXaWoYeXaWWWaanWYW90mWWYWWWWXWWWWWWWWWWWXWXWWWWWWaXuWWWWWWWcWcWWWWWW",
  "WXoWeciciciceWWWYWWeWWWmWdWWWWiceW00d///tt//lxxyll///////p/y/h/to/bpbz///////tz/z+r/ll",
  "/bv//ul////////Xla/yt+fvlyt///tsj/v/D000A6789ABC"]
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : x64Isa.Hints := _decH #[
  "D23181A27020206243101061216400000001463AA8849040001463AA88491240101563AA8849K20500000a",
  "ecXaWcL0mYWWXWm00eXWYWme00YWWWW00ldz/x+/lV00000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : x64Isa.Hints := _decH #[
  "b44C1F0E323105074D010104320247090423330347020609040206160G0G04303A00300603080206222206",
  "270212061A021101041119071609030619090306391329093000090709045A010004354501120402050104",
  "5109244330033307020608360A0901020629471302570407113101514101514101514101520104061F3F0F",
  "5206020409000925090D0D37020A31091211150A38083202040208044305020303020439N00120010066P4",
  "HAF8CBE5E1Q6X111286P4HQDAF5EMQ8CBE198XL11096P4HQDAF5EMQ8CBES12929XL21794HY0G6P8CBEQDAF",
  "5EMQ189j410094HQDAFY0G5EMQ6P8CBE32389ZI302A4HY0G6P8CBEQDAF5EMQYK80Aj4001A4HY0G6P8CBEQD",
  "AF5EMQYK80Aj40029Y0G6P4H8CBEQDAF5EMQ09j200014H010001BY0G6P4H8CBEQDAF5EMQYK8Z3A0BXj2002",
  "EY0G6P4H8CBEQDAF5EMQZ42Z3AYK8ZCKZA10EXj2000EY0G6P4H8CBEQDAF5EMQZ42Z3AYK8ZCKZA10EXj2006",
  "IY0G6P4H8CBEQDAF5EMQa79ZRJZ42a5NZT3Z3AYK8ZCKZA10Iqj20078MQ5E4H8CBEY0GQD6P20A8c32009Y0G",
  "6P4H8CBEQDAFMQ5E421A99j24048MQ5E4H8CBEY0GcBAQD198a3111BcC98CBEQDY0GcA0cJ3cBAMQ5E4H12Bu",
  "9100BcC98CBEQDY0GcA0cJ3cBAMQ5E4H12Bu91077MQ5E4H8CBEY0GcBA0730015MQ5E4H8CBE05300114H010",
  "00254HfO1fK9g885E125K10J040B60A5D23042231112313YP232402242L2345V2335422230235232254B22",
  "43O2243B2224B2243A221102240XF2240a822410aykWWyWXvugmkWkWeWWdvuWZy+lpv+ldvuWX+fkWWkWZpm",
  "WeWdiWWaW+dWWkuWkjiWYWWWqaaaXmwWZpmWWWWldWdpmdWZt50eWWWmWXWWWaWXWYYWWWeWWWWWWWWWWWWeWW",
  "WYWWaWWWWWWWWWWWWWWWWWWWWWWWWWWWYWXWaaWeWWWWYWeWWWWWaWWWW00aYWeeWWmWWYWWmXXWWWbWWWWWWW",
  "WWWWbaWYWXWWYeWWmWWWWnWmXWeaWWXaWWWXWaaYXWWmYYWaWWWnXaamWXWWYWXeW00cXWiWWuqWWdWdmWmWWu",
  "yWmilXnycdmuyWWcWcWWdWXnuWWWZaeWWWcXYWcencaWWWWWWWmWeWXWWXnuaWWWZZmXnmpWXo00Z///px/ll/",
  "+///x/+/yy///m///////////mt/x/yukvl/+////+j+/z/lp//yp///z/ttxz/+lxv/ol/+zypo//zl/x/yl/",
  "V00066789ABC"]
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : x64Isa.Hints := _decH #[
  "aQ4H100F39030307213A07020601470206050206250511130E5C4204080008320239090906311702060105",
  "02062222062702120611010808120204121907160903061909030613092909100009070907210200043502",
  "12070205020722093202041213071601090611010906190D21011000010703072102300435021207020503",
  "072201AD2A3A09110642020D06170D1637020601020201011202N0012001004BF4G5F8H2DA4420084GF9A0",
  "68H3BF5F8H2D28YA20984GXMCXGE8HBF5FX9AX8D128X0100B4GXMCXGE8HBF5FX9AX8DYA9XU0XF312BX0105",
  "64GXMCXGE8HBF5F06X000184GBF5F8HXMCX9AXGEX8D08400184GBF5F8HXMCX9AXGEX8D08400284GXMCXGE8",
  "HBF5FZA8X9A08Z000014G010001A4GXMCXGE8HBF5FZA8X9AX8DZ810Ap0002C4GBF5F8HXMCZA8X9AXGEZ81X",
  "8DZIBZG20Cf4000C4GBF5F8HXMCZA8X9AXGEZ81X8DZIBZG20Cf4006G4GBF5F8HXMCZA8X9Aa89ZV3XGEa6KZ",
  "81a0JX8DZIBZG20GZX400664GXMCXGE8HBF5F06X000014G01000184GXMCXGE8HBF5FX9AZA808b0002A4GXM",
  "CXGE8HBF5FZA8X9AbB3b920AZ0000A4GXMCXGE8HBF5FZA8X9AbB3b920AZ0006E4GXMCXGE8HBF5Fc11bO9bV",
  "BZA8bPDX9AbB3b920Ev000654GXMCXGE8HBF12501037dG9dI14GXMCXGE8HBF127010074GXMCXGE8HBFdV2d",
  "I107000I04096075ZN230602260N23250431430624241260F43143062424126052335323423225252253D2",
  "223G2222522135431430624241260XE23221iJ51dgrxuWWZmXW+akiapoWyZWWXWkWyXmWpWWaWWXefWWuWWe",
  "ZmWcWYiWWmWWbXWeeZXqWWWsWkkXz+gWWWZuWkWd50eaaWWWWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWW",
  "WWWWWWWWmWYWeeWaWmWWWWWWWWWnYWWmWWW00aYYeWmWWWWWWWWaeaWmeWWYeWWYWeeaYWWWXYXWaYWWfWWWeX",
  "XWmeWXWaaWYefWaWWWWWWqenaWfWYW00gWeWmWYYWcaWWWWWXYWWWYaWWnYXWWWWWWXWWWemWWWnWYaeaWWWWW",
  "WaWWmWYWWWWYXcbWeaWWWWWuWdWn00d//////dtxxW+/////////plt+/d//vd//x/lltx///yxz/tv//a///l",
  "zz+/l/y/tp/vdb/t//d//+tcyt/b/x/V00056789ABC"]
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
  "mU851201240205171102080600000C3D060D0806170203041E11181F3A3A0A0A0602062G0G070206140206",
  "2A1502060A2H0402061704073A8A8A8A520A04063A520607060C020C45272702040G05010G210601310601",
  "02060C0C121H11181F2A0A020E0803623G02020428070106060C070106250106062E120504280106080106",
  "5218131G1D2A010124230506072508166501148113181G1D2A020224280506072503166502148113181G1D",
  "2A02022428050627250316650214720805111A131C101G2D12D50D2G0A010427073507080511030517020F",
  "01160F0F0H3E060E01061700020401010300223202020608062H0H07080614080622150806022004080617",
  "0407388888885208040638520607060H020H35171702040005010021060131060102060H0H02010803001H",
  "0802000H03623H03030422070106060807010625010606201305042001060H01065F00010E0H1802021421",
  "0506072500166502146F0207022407060715070E0H051701051607050228170A1A0A33030A171807082817",
  "081207024A070A2A170308060A080203080A07020206243101061216170257110701110701051607052117",
  "081808320208171207021207020203080A0702020624310106121603080A170202062431010612160G0308",
  "0A1702020624310106121603080A17020206243101061216150203180A0702020624310106121603180A17",
  "02020624310106121613181A171502020206042431010612161502Y50012001001491010107349X2DT0032",
  "001349T0X2D2CG34211749T0UCXABXF1XH8X2D137Y4100A49T0UCXA3XABXF1XH8X2DXDEXJF2H2Aa420A6YQ",
  "349T0X2DUCXAB06O0008YQ349T0UCXABXF1XH8X2D128a81008YQ349T0UCXABXF1XH8X2D128a8108449X2DT",
  "0aMC04A001549X2DT0aMCaNG05A001549X2DT0aMCb1205A0031495AJEKB10500949bTMbVFbNIX2Dc2NbPHT",
  "0bRL6AJEKB19G608GcTCcCB49bTMbVFbNIX2Dc2NbPHT0cD1cBKcIGbRLcO8c9J1EGqY010A549dR2e1Ge6AeE",
  "305I003149010005549fA1fGGfLAfT805G008549gP1gVGh4AhC805G003249i80020002249iLR1G20100B49",
  "iLRiHSiFTiQUiD1iDJiNGiNBiJCi9V3823B0307D49jUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9V0DYW200",
  "0149010005G49kEEjFAk9FjUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9V0GmWM001G49kEEjFAk9FjUNjBDj",
  "VX0iLRiHSiFTiQUiDJiNBiJCjEGi9V2H0GmWM211K49k9FkALkMOkP1kQ3kEEjFAjUNjBDjVX0iLRiHSiFTiQU",
  "iDJiNBiJCjEGi9V10KeWk4100N49k9FkALkMOkP1kQ3kEEjFAjUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9V",
  "kOIkR0kRK2M8NeWk420AJm1049kEEjFAk9FjUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9VkALkMO0JbWXC00",
  "0Lm1049k9FkALkMOkP1kQ3kEEjFAjUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9V12LmWy8100Lm1049k9FkA",
  "LkMOkP1kQ3kEEjFAjUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9V12LmWy8108H49kEEjFAk9FjUNjBDjVX0i",
  "LRiHSiFTiQUiDJiNBiJCjEGi9VnTH0HYmWM001I49kEEjFAk9FjUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9",
  "VnTHnU00IYmWM001I49kEEjFAk9FjUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9VnTHo520IYmWM003D49jUN",
  "jBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9V583M10DYW2500N49oTX1oU2oUKoQX2kEEjFAp0X3oRIk9FoSX4jU",
  "NjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9V68X5MX6O1NYWYZ0608TpRLpAO49oTX1oUKoQX2kEEjFAp0X3oRI",
  "k9FoSX4jUNjBDjVX0iLRiHSiFTiQUiDJiNBiJCjEGi9VpB1p9X6pGHpM2p7X51MTcaWac010AH49jUNjBDjVX0",
  "iLRiHSiFTiQUiDJiNBiJCjEGi9VqPFqSEqV8r610HYgW2003E49jUNs0FjBDjVX0iLRiHSiFTiQUiDJiNBiJCj",
  "EGi9V12EaW210A149010006349sO2sI1030002149010001449sO2sI1sR80480034uA3uCAuB84912401014u",
  "A3uCAuB8490400025uA3uCAuB849uK2050004649v02sEHsDEi9VjVX00600031490100084wE3wGAwF849124",
  "01014wE3wGAwF8490400025wE3wGAwF849wO20500024x23x4Ax384912401014x23x4Ax38490400025x23x4",
  "Ax3849xD20500024xO3xQAxP84912401014xO3xQAxP8490400025xO3xQAxP849y320500024yD3yFAyE8491",
  "2401014yD3yFAyE8490400025yD3yFAyE849yO20500034z53z8Az784912401014z53z8Az78490400025z53",
  "z8Az7849zG20500024zQ3zTAzS84912401014zQ3zTAzS8490400025zQ3zTAzS849+62050002249i8002000",
  "05+H3+LA+J849i8012501056+H3+LA+J849i80/2206000YJXM2320b2430531204250221XH2356023611237",
  "418383331344320V2266C22075224232268443313240433132432214643313440433134412213122140221",
  "2222131221402212222131221402212d223K1UC3C83273J23H03B6333C22138422B29CA224H343F0353F22",
  "B51238AB23912236322342G22A6V221772372YS630531634206250261224XA23L4023G102342023EA023I0",
  "0A3633A13723DA390B2216J222G02384642442274224I12372342142493222L543A039202218122170221D",
  "743A03DA1221A022170221D022192221A022170221D0221932217YU2265923053225002250022500226552",
  "21KZT230532250022500225052265L223KcF221J0XWaecYmWaYrWemiYeWfWemiYeWYWWnWuamWmXYXmfWXWW",
  "nWuamWmXYXmfWWWWXWamymsWeWaWpyWWnWuamWWWWWsWfuXWsWfXvXiWeWWWXWWaWWccvXpiecWZaeWWWWWWWW",
  "cWcWWuWWWudWYWWWXuXmYXYWWWlsWX+z+z+z+uWWWcWYuXWXmWkWWYWkXWmeWdWiZX/+srgmWccvXpiecZWvnr",
  "guccvXpiecWZccrhWijoZcumiWcijgmWWWWWWWcWcWWuWWWudWZgrWWWyWuXmiiWWW/iWZzxzxzxzmWWWiWbmY",
  "WZWWyrgWaWyWfWipgL0emYWWWWXWWXWaWeYWWXWaWeYWWWYWeWmaWWaWmXWeWWYWeWmaWWaWmXWWWWWWWWWWWW",
  "WWWWWWWWYWeWmWWWWWWWWWWWWWWWWWWWWWWWWmaYWaWWWWWWXWmmWWWWWWWWmWaWWWmmXWXWWWWWWXWeWeWWae",
  "WoaWWaWWWWWWWWWWmmWYWXWaWYWWWeeWWWWWWYWaWWWWWWWWXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWmWaWWWmmXWXWWWWWWWWmaWaWWXXWWaeWWeWWWWWWWWWXXWWaWYWeWaWWWWmmWWWWXWWW00eXWa",
  "XeWaWWmYWaXWmWmYWaXWmXXWaWeYXWYWeWmaYWXWaWeYXWYWeWmaYWWaWnWWXWqnWmYWWaXWaWeYXWWXXWXWWa",
  "XWXYWWYWqnWemgYneYWWWYaWWmefeeWWWWWWeWYWqWefWoeoYWWWWWmaWaWWYaWfYWWYmWWWWWWWWgefWXaWoY",
  "eXaWWaanWYXaYXeYnWaWWWWWaWWWYaWWmeegYWWWWWWYaWWmefeeWWWWWWaeWXWmommWWWWWWWeWYWqWefWoeo",
  "YWWWWWWeYWYWWWmmWoaWWbWWWWWWWWWqmoWYeXaamYeWWWefYWaYemaW00YWWWWWWWWWaWWWWWWWaWWWWWWWWe",
  "WWWWWWWmWWWWWWWeWWWWWWWmWWWWWWWWYiWYWWWWWWiWWWWeWWWWWWWYWWWWWYWWauWaWWWWWWWWWWWWWeWWaW",
  "WWXWWWWWWWWWWYWYWWWWWWeZmWWWWWuWuWWWWWWXoWeciciciceWWWYWWeWWWmWdWWWiceWWWWWWWXWWWWWWWW",
  "WWeWWaWWWWeWWWWWWeWWaWWWXWWWWWWWmWWeWWWYWWWWWWWWWWWYWYWWWWWWeZmWWWWWWiWiWWWWWWWZaWmiui",
  "uiuimWWWaWWmWWXWWkWWWWuimWWWWW00x/dz/tzllt/+lx/tz+/+lx/tz+/zy/t/lxz/v/l+/tx/y/t/lxz/v/",
  "l+/tx//t+z//z+sz+/xt/ty/t/lxz//yj/z//tz/zx//x+sz/k/hwjlx///xt/+/lill//////d/v+t/lb+hch",
  "x////+/t/twtxt/bv//ul////////Xla/yt+fvlyt//tsj/vztuzlwz/t/////t///xt/+/llZx//////xt/+/",
  "lill//////tl/z++u+////////d/v+t/lb+hchx//////lx/xzh++/+hp//m////////+Y+f/vlypo/vl///li",
  "x/pxklt/V000M6789ABC"]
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
