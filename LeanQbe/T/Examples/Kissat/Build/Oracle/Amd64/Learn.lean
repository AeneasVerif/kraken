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
  "cC25102126070324380707095A3B0A3A0A010404030B040C010C00010C010C4D0441247A3E0D3D0C04303B",
  "0B3B040D03000419040B3D02040F430F1F04190F1F0413030F0F020F000914000604000006042006200036",
  "0600090002500F04060231410F030203010F025F000424121A010A0200240A1A0000123302130F291E0715",
  "181C1D0F691309032129030321A300682C003700350207050A012401040E08071001000203240A13030910",
  "083019060903170000223602160A291B051F181C1D0A691609062129060621A300T00100010254GP7N865E",
  "H4FIJK54400565P74GN8EH5FC0ED58501665P74GN8EHVD4FC0B6840484GP7N865Y0IY1JEHY2K08400154GE",
  "HY2KY0IY1J05000084GP7N865Y0IY1JEHY2K1F84100C4GEHP7YDFYOCN865Y0IY1JY2KYIEYEA13CXXG100C4",
  "GP7YDFYOCN865Y0IY1JYIEYEAEHY2K3D30CeO346G4GYOCP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAZR30G",
  "XieA001G4GYOCP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAZR30GXieA002FYOC4GP7N865Y0IY1JY2KYIEEH",
  "ZFBZFLZJDZJMYEA0Fie900014G010001GYOC4GP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAa7N0GXie9002J",
  "YOC4GP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAa83a7NaDOaCF0JYie9000JYOC4GP7N865Y0IY1JY2KYIEE",
  "HZFBZFLZJDZJMYEAa83a7NaDOaCF0JYie9007OYOC4GP7N865Y0IY1JY2KYIEEHZFBZFLZJDZJMYEAb50aQPa8",
  "3b3QaR6aRRa7NaDOaCF0OYeie900A44GEHY2KY0I1A401020000003C4GY2BY2KdH8dJCcT0dLDdF5EHcRAdD7",
  "dCE0C0002A4GY2KdH8dJCcT0dLDdF5EHcRAdD70A000154GY2KdH8dJCcT005000274GfF5fE7f2CeV8f77fC5",
  "07Z000244GfNEfP7fO81A4010234GfNEfP713301010000003B4GfNEhC8hECgN0hGDhAFgK3gL7h85h7B0B00",
  "02A4GfNEhC8hECgN0hGDhAFgK3gL7h850A000154GfNEhC8hECgN005000X302001P2332X163A33B4395XP23",
  "2532316N430734808252261270284A2358723740230726252261270E230726252261270623444436222402",
  "38232247542252463222312224H2226922150221312244A22275422521632223122249230726252261270K",
  "223AA223A02259Y22223J22590ZiizweuccWe+urfceyuWtaWXmYWWuXvvsWZiizweuccWe+urfceymWuXXWXW",
  "WWkuWWWZuyWWWzmWyvWWWWWWWmmaa+WXuWWZpmZpp+XmWWWWXvuWyuvL0YWWWWWWWWWWWWWWmYYWWWWWWWWWWW",
  "WaWaeWWYaYWeYXXWWWaWWWYWWagWWWWnWWaWWmeWWWWWWWaWmWWWWWWWWWW00YWWeXXWWWWeYXWWWWmWYeXXYW",
  "WWWWWWWWWYWWeXXWWWWeYXWWXaeYWWaWWXYXWaXWmmWWYeWWWeYYXYWYWemWYaWgaWWWmWWWYaeWWXeWWeXWY0",
  "0aWWWWWWWWWYeWWXWWWWZWWWWWWWWWuuWWWaWWWWWWWWWYeWWXWWWWWWWWWWWWcemWWWuaeWWinYieWWWWWXWX",
  "WWekWWuWWXnuXnmWWWWWWWWuyYiWW00X//////x/llzz////lxz/r/+/vvkXzwd/////////x/llzz////lxz/",
  "yytlx//t//yxz/tz+k///vd///lxxzx/v/kl/xnxhol/+////xtchWXl//ly/xV000D69AB03C"]
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 184),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints := _decH #[
  "Z9301617131E1F1D1B0902093A5A5A5A2D0A02043F2D049C090C0D1208080A35111905040D02093A3A390F",
  "0407012D0411091D3D0D0A0A042S0D492107040F0F0F050F090F3D041902093D5D5D5D2F0D02043D2F044F",
  "0926100414000204A006020430040420362F0900O00000000BLB4GB7BND37096JHHMFE5R0B0000BLB70964",
  "GB7BND3JHHMFE5R1DB0100BLB70964GB7BND3JHHMFE5R1DB01065LB7096D35R1750100ALB4GBND37096JHH",
  "MFE5R2DFA0200BLB4GBND3JHHMFE70965RY2A1FB0106HY3LLB4GBND37096Y2TJHY6CHMFEYD8YN5YEPYI55R",
  "17HXmm0100HY3LLB4GBND37096Y2TJHY6CHMFEYD8YN5YEPYI55R37FDHXmm0301IY3LLB4GBND37096Y2TJHY",
  "6CHMFEYD8YN5YEPYI55RYUD27FIXmm0205ELB4GBND3JHHMFE70965RY2TYN5YD8YEP0EeW0000HY3LLB4GBND",
  "3JHHMFE70965RY2TY6CYD8YN5YEPYI517HZaW0101IY3LLB4GBND3JHHMFE70965RY2TY6CYD8YN5YEPYI5ZJ7",
  "0IZaW0005BLB4GBND3JHHMFE70965RY2T0B00023D35RaN70300006aN7LB7096D35R1F601006aN7LB7096D3",
  "5R1F601062D35R0200012D35R16201002D35R260202003D35Rc0016301022D35R10201002D35R10201072D",
  "35R102010B0200152359A6336311367Y42306223212229572347Y6227142213L2270aJ22760ZiiWcWXgrhW",
  "WWXmuWjmWjxkxsuWWXmWWWXnycWkWWWWXxmWWahmaXtuZiWZkxszsWWrgL0XWWXYWaWWWWWXYWaXaWXWWWWWWW",
  "WnWWeWaWaWmmWWnWWWWWaenWWmeWXWWeWWWWWWWaWW00mWWnWYmWWWXenWYWYWWqWWWWWWgemWaWYYYWeeWYem",
  "moWWoaemWeaWWmWbWWWWWWYoWW00XaWWYWeWWXWaWWmeWamYavcfoeWWWWWeWWWaWadWWWWWfuXWWXoWWmWXaW",
  "ncfoioWWWW00X+Z/+y/ul///ycy/x/v/+Z//////Xkl/t/vxx/ll/xkkkh/+vtk//dt/+l/m//////uh//V000",
  "769AB03C"]
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints := _decH #[
  "aB37161E0C1801023505002F120A23030B344D041000002808100203080100020324003000002410200429",
  "20000024110919391A006104010131091919191A1501190924134601030606091A0333190A090618030322",
  "3A020A291F0D17151E1F0B691A090A21290A0A21A60360010001240A49000022330203291A0F1D1715160B",
  "6913090321290303B30061M00100010164G5TBECC9677068000777964GE85TBECC1D7Y0101A7796PF4GE8H",
  "DK55TBECC10Ao4100A77964GE85TBECCHDK5Q00Ag000364G5TBECCXO877106810274GBECCY1MXO8775T074",
  "00074GBECCY1MXO8775T07400274GBECCY1MXO8775T07400674GZ6TBECCY1MXO8772057820064GXO877ZB0",
  "BECC06X000284GZ6TBECCY1MXO877ZC508800184GZ6TBECCY1MXO877ZC5108810854GZB0CCXO8770540024",
  "4GZB0CCXO81644105C4GZB0CCbL5bNEb23bPFbJ7aV6b08bHDbGT0C4002B4GZB0CCbL5bNEb23bPFbJ7aV6b0",
  "8bHD0B400164GZB0CCbL5bNEb2306400134GCCBE1A3210314G01000394GCCe47e65dH0e86e2De0FdVA0920",
  "0284GCCe47e65dH0e86e2De0F0820090200192307Y22314XA2271D224002304N2271YS2301U22501XU5l//",
  "/////////VYZWxZkziZZWaligqpXvmyXmamWjnptfZWuuXZxYraukiWhoWWleuaXWmYeWWWkaWymXnmiXquuZW",
  "WpYWvnuuZZWaL0YWeeWWWWWWWWWWmeWYYWWYWWWWWoWWWWWaWXWWWWWWWWWWeWaWXWWWW00aWWWWWWWaWmmWWW",
  "aaYXWWamWWWWWWWeWXWaaWWWXXWmWWWeaWXXfWXWaomgfWWXXbYWWmaXWWWamWWaWYWWmWYm00XWWWWWWWWXaW",
  "WWWWWWWWWWWWmWWWWWWWWWfWWWWWWWXmWWXWWWWWWWWWWWWWWaWWaWWYWYWWWaXeWemgeXfWW00Z/t//////tt",
  "++////ttxz/vo////////lzz/tt///zz+/w//lt/yzj/z/su/hj//zznv/+/py//pop//p/x/+//w/V000269A",
  "B03C"]
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 184),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_reduce", [i64, .bool], [i64]), 872),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 312),
   (("kissat_reduce_purge", [i64], [i64]), 744),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 104)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 184),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_reduce", [i64, .bool], [i64]), 872),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 312),
   (("kissat_reduce_purge", [i64], [i64]), 744)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
