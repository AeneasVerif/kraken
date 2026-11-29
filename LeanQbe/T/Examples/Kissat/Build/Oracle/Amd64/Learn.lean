module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r13, Reg64.rdi, Reg64.rdx, Reg64.r14, Reg64.rax, Reg64.r9, Reg64.r8, Reg64.rsi,
  Reg64.rcx, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rcx),
  (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.rdx), (.gpr Reg64.rbx), (.gpr Reg64.r12),
  (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.r9), (.gpr Reg64.r14), (.gpr Reg64.r8),
  (.gpr Reg64.r15), (.gpr Reg64.rdi), (.gpr Reg64.r13), (.slot 3 .w64), (.slot 10 .w64),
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

@[expose] def hint_full_det_new_level : x64Isa.Hints := _decH #[
  "73001000203240010010001000u1000X4000XyyNZZ80000"]
@[expose] def ext_full_det_new_level : List (SigEntry × Nat) := []

@[expose] def hint_full_one_lit_confl : x64Isa.Hints := _decH #[
  "cN25102126070324380707095A3B0A0A2A0A010404030B040C010C00010C010C4D0441247A3E0D0D2D0C04",
  "3B3B0B0B2B040D03000419040B3D02040F0F330F000F04190F000F0413030F0F020F000914000604000006",
  "0420062000360600090002500F04060231410F030203010F025F000424121A010A0200240A1A0000123302",
  "130F291E0715181C1D0F0F591309032129030321A300682C0000270000250207050A012401040E08071001",
  "000203240A1303091008082019060903170000223602160A291B051F181C1D0A0A591609062129060621A3",
  "00T00100010254GP7N865EH4FIJK54400565P74GN8EH5FC0ED58501665P74GN8EHVD4FC0B6840484GP7N86",
  "5Y0IY1JEHY2K08400154GEHY2KY0IY1J05000084GP7N865Y0IY1JEHY2K1F84100C4GEHP7YDFYOCN865Y0IY",
  "1JY2KYIEYEA13CXX0100C4GP7YDFYOCN865Y0IY1JYIEYEAEHY2K3D30CeG306G4GYOCP7N865Y0IY1JY2KYIE",
  "EHZFBZFLZJDZJMYEAZR30GXie8001G4GYOCP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAZR30GXie8002FYOC",
  "4GP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEA0Fie800014G010001GYOC4GP7N865Y0IY1JY2KYIEEHZFBZFL",
  "ZJDZJMYEAa7N0Gie8002JYOC4GP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAa83a7NaDOaCF0Jie8000JYOC4",
  "GP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAa83a7NaDOaCF0Jie8007OYOC4GP7N865Y0IY1JY2KYIEEHZFBZ",
  "FLZJDZJMYEAb50aQPa83b3QaR6aRRa7NaDOaCF0Oeie800A44GEHY2KY0I1A401020000003C4GY2BY2KdH8dJ",
  "CcT0dLDdF5EHcRAdD7dCE0C0002A4GY2KdH8dJCcT0dLDdF5EHcRAdD70A000154GY2KdH8dJCcT005000274G",
  "fF5fE7f2CeV8f77fC507Z000244GfNEfP7fO81A4010234GfNEfP713301010000003B4GfNEhC8hECgN0hGDh",
  "AFgK3gL7h85h7B0B0002A4GfNEhC8hECgN0hGDhAFgK3gL7h850A000154GfNEhC8hECgN005000X302001P23",
  "32X163A33B4395XP232532316N430734808252261270284A2358723740230726252261270E230726252261",
  "27062344443622240238232247542252463222312224H2226922150221312244A222754225216322231222",
  "49230726252261270K223AA223A02259Y22223J22590ZiizweuccWe+mrfceyuWsaWXmYWWuXnnsWZiizweuc",
  "cWe+mrfceymWuXXWXWWWkuWWWZuyWWWzmWyvWWWWWWWmWaWyWXuWWZZmZZp+XmWWWWXnuWyuvL0YWWWWWWWWWW",
  "WWWWmYYWWWWWWWWWWWWaWaeWWYaYWeYXXWWWaWWWYWWagWWWWnWWaWWmeWWWWWWWaWmWWWWWWWWWW00YWWeXXW",
  "WWWeYXWWWWmWYeXXYWWWWWWWWWWYWWeXXWWWWeYXWWXaeYWWaWWXYXWaXWmmWWYeWWWeYYXYWYWemWYaWgaWWW",
  "mWWWYaeWWXeWWeXWY00aWWWWWWWWWYeWWXWWWWZWWWWWWWWWuuWWWaWWWWWWWWWYeWWXWWWWWWWWWWWWcemWWW",
  "uaeWWinYieWWWWWXWXWWekWWyWWXnuXnuWWWWWWWWuyYiWW00X//////x/llzz////lxz/r/+/vvkXzwd/////",
  "////x/llzz////lxz/yytlx//t//yxz/tz+k///vd///lxxzx/v/kl/xnxhol/+////xtchWXl//ly/xVaWmmY",
  "YWWWWmaYWgWXWccn+YbuWWWWWWWWWaWmmYYWWWWmaYWZZemaWWeWWZaYWeYXnWWWcuWWWmaaYaWcWnmWakaqjm",
  "WXWWWWaevq/+mWWmZWa000C69AB03C"]
@[expose] def ext_full_one_lit_confl : List (SigEntry × Nat) :=
  [(("full_backtrack_ac_fid", [i64, i64], []), 184),
   (("full_wstack_defrag_m6", [i64], []), 136),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("full_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_full_eager_subsume : x64Isa.Hints := _decH #[
  "ZL301617131E1F1D1B0902093A0A4A0A4A0A4A0A1D0A02043F0F1D049C090C0D1208080A35111905040D02",
  "093A3A0A290F0407012D0411091D3D0D0A0A042S0D0D392107040F0F0F050F090F3D041902093D0D4D0D4D",
  "0D4D0D1F0D02043D0D1F044F0926100414000204A006020430040420362F0900O00000000BLB4GB7BND370",
  "96JHHMFE5R0B0000BLB70964GB7BND3JHHMFE5R1DB0100BLB70964GB7BND3JHHMFE5R1DB01065LB7096D35",
  "R1750100ALB4GBND37096JHHMFE5R2DFA0200BLB4GBND3JHHMFE70965RY2A1FB0106HY3LLB4GBND37096Y2",
  "TJHY6CHMFEYD8YN5YEPYI55R17HXmm0100HY3LLB4GBND37096Y2TJHY6CHMFEYD8YN5YEPYI55R37FDHXmm03",
  "01IY3LLB4GBND37096Y2TJHY6CHMFEYD8YN5YEPYI55RYUD27FIXmm0205ELB4GBND3JHHMFE70965RY2TYN5Y",
  "D8YEP0EeW0000HY3LLB4GBND3JHHMFE70965RY2TY6CYD8YN5YEPYI517HZaW0101IY3LLB4GBND3JHHMFE709",
  "65RY2TY6CYD8YN5YEPYI5ZJ70IZaW0005BLB4GBND3JHHMFE70965RY2T0B00023D35RaN70300006aN7LB709",
  "6D35R1F601006aN7LB7096D35R1F601062D35R0200012D35R16201002D35R260202003D35Rc0016301022D",
  "35R10201002D35R10201072D35R102010B0200152359A6336311367Y42306223212229572347Y622714221",
  "3L2270aJ22760ZiiWcWXgrhWWWXmuWfmWfwkpquWWXmWWWXnucWkWWWWXpmWWahmaXtuYiWYkpqzcWWrgL0XWW",
  "XYWaWWWWWXYWaXaWXWWWWWWWWnWWeWaWaWmmWWnWWWWWaenWWmeWXWWeWWWWWWWaWW00mWWnWYmWWWXenWYWYW",
  "WqWWWWWWgemWaWYYYWeeWYemmoWWoaemWeaWWmWbWWWWWWYoWW00XaWWYWeWWXWaWWmeWamYavcfoeWWWWWeWW",
  "WaWadWWWWWfuXWWXoWWmWXaWncfoioWWWW00X+Z/+y/ul///ycy/x/v/+Z//////Xkl/t/vxx/ll/xkkkh/+vt",
  "k//dt/+l/m//////uh//VXyWXZWdmWWWZvZWaWcWXyWWWWWW+nmWeWcaaWmmWannnqWXcenWWueWXmWlWWWWWW",
  "dqWW000769AB03C"]
@[expose] def ext_full_eager_subsume : List (SigEntry × Nat) := []

@[expose] def hint_full_learn_clause_m6 : x64Isa.Hints := _decH #[
  "aK371F1E0C1G010235050026120A23030B344D041000002G0G1002030G0100020324002003000024101300",
  "042910030000241109190C291A002C3104010131091919191A150119092410430100030309160000201906",
  "09031G000022360206291F0D17151E1F0B0B591609062129060621A30050010001240A1C29000022330203",
  "291A0F1D1715160B0B5913090321290303B30061M0010001016CC485TBE9F770610007779F48EGCC5TBE1D",
  "7G101A779FP648EGHDK5CC5TBE10Ac4100A779F48EGCC5TBEHDK5Q00AeG0036CC485TBEXOG771061102748",
  "BEY1MXOG77CC5T07X0000748BEY1MXOG77CC5T07X0002748BEY1MXOG77CC5T07X0006848Z6TBEZ9CY1MXOG",
  "77CC2A58a0200748ZBACCZ9CXOG77BE074002948Z6TBEZ9CY1MXOG77CCZC509a0001948Z6TBEZ9CY1MXOG7",
  "7CCZC5109a0108648ZBACCZ9CXOG77064002548ZBACCZ9CXOG1354105C48ZBACCbL5bNEb20bPFbJ7aV3b0G",
  "bHDbGT0C4002B48ZBACCbL5bNEb20bPFbJ7aV3b0GbHD0B4001648ZBACCbL5bNEb20064001348CCBE1A3210",
  "3148010003948CCe37e55dG0e76e1DdVFdUA092002848CCe37e55dG0e76e1DdVF08200B020B192307Y2231",
  "4XA2271D22400230402074M2271I2074Y92301U22501XU5l///////////VmucuxthWuuXZwYraukicWiXWWj",
  "nptfZWuuXZwYraukiWhYWWleuaXWmYeWWWgaWumXmmiWqueZWWpYWvnuuZZWaL0YWeeWWWWWWWWWWmeWYYWWYW",
  "WWWWoWWWWWaWXWWWWWWWWWWeWaWXWWWW00XWWWWWWWXWaaWWWXXWmeWXaWWWWWWWeWXWaaWWWXXWmWWWeaWXXf",
  "WXWaomgfWWXXbYWWmaXWWWamWWaWYWWmWYm00eWWWWWWWWfWWWWWWWWWWWWWmWWWWWWWWWfWWWWWWWXmWWXWWW",
  "WWWWWWWWWWWaWWaWWYWYWWWaXeWemgeXfWW00/z//////zz/tt///zz+/l+it///////lzz/tt///zz+/w//lt",
  "/yzj/z/su/hj//zznv/+/py//pop//p/x/+//w/VYWWWWWWYYWeeWWWYYXWmXpeWWWWWWWmYYWeeWWWYYXWbWW",
  "meWZYoWYWfdWqoWWYYkcWXWiZWWijiWWiWaWXWWbW000269AB03C"]
@[expose] def ext_full_learn_clause_m6 : List (SigEntry × Nat) :=
  [(("full_backtrack_ac_fid", [i64, i64], []), 184),
   (("full_wstack_defrag_m6", [i64], []), 136),
   (("full_reduce_m6", [i64, .bool], [i64]), 856),
   (("full_add_clause", [i64, i32, i32, .bool], [i64]), 312),
   (("full_reduce_purge_c0", [i64], [i64]), 728),
   (("full_eager_subsume", [i64, i64], []), 104)]

@[expose] def hints : List x64Isa.Hints := [hint_full_det_new_level, hint_full_one_lit_confl,
    hint_full_eager_subsume, hint_full_learn_clause_m6]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_backtrack_ac_fid", [i64, i64], []), 184),
   (("full_wstack_defrag_m6", [i64], []), 136),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("full_unwatch_large", [i64, i32, i32], []), 24),
   (("full_reduce_m6", [i64, .bool], [i64]), 856),
   (("full_add_clause", [i64, i32, i32, .bool], [i64]), 312),
   (("full_reduce_purge_c0", [i64], [i64]), 728)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
