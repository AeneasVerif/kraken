module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  (Reg64.r14), (Reg64.rdi), (Reg64.rbx), (Reg64.rbp), (Reg64.r12), (Reg64.r13), (Reg64.rsi),
  (Reg64.r8), (Reg64.rdx), (Reg64.rax), (Reg64.rcx), (Reg64.r15), (Reg64.r9)]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag (CondCode.nc)), (.gpr (Reg64.rsi)), (.flag (CondCode.c)), (.gpr (Reg64.rcx)),
  (.gpr (Reg64.rax)), (.flag (CondCode.nz)), (.flag (CondCode.z)), (.gpr (Reg64.rdx)),
  (.gpr (Reg64.rdi)), (.gpr (Reg64.rbx)), (.gpr (Reg64.r12)), (.gpr (Reg64.rbp)),
  (.gpr (Reg64.r9)), (.gpr (Reg64.r8)), (.gpr (Reg64.r14)), (.gpr (Reg64.r13)),
  (.flag (CondCode.ge)), (.slot 1 .w64), (.slot 2 .w64), (.gpr (Reg64.r15)), (.slot 3 .w64),
  (.slot 0 .w64), (.flag (CondCode.l)), (.flag (CondCode.le)), (.slot 4 .w64),
  (.flag (CondCode.g)), (.slot 6 .w64), (.slot 5 .w64)]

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

@[expose] def hint_lcnf_alloc : x64Isa.Hints := _decH #[
  "X02001010203021405461305130556141302030203340514130203020317B3032250014001022488114201",
  "0124881142010024881274202033G448810300000cbxpoWWqkWWqZoXWpWm00mWWWWWWWWWWXWWWaWWW00eWW",
  "WWWoXWWoWmWaYaYaH0eWaWeWWWWWWWW40X/c////+hz/+h+//txtxsD00000"]
@[expose] def ext_lcnf_alloc : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_free_obj : x64Isa.Hints := _decH #[
  "X4350304060606060304140400040414000404030314000303041400040425020003022354300000001248",
  "51142010B1480100000Xxm+auWaWmXWXWYWW1000YbeYWaWaWmYr20eWWWWeXWWmYWWW00d/////xnlx/t/t+l",
  "uXR00000"]
@[expose] def ext_lcnf_free_obj : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_dec_ref_cold : x64Isa.Hints := _decH #[
  "X165191A06172B030406060403030111140404280544160C0D0600020C062713021560000000234EC9EA1F",
  "301005H74EC9EAKB2185020244EC9EAKB1F4010064EC9EAX58KBX312736020174EC9EAX58KBX31X8317701",
  "01020010ZWWWYuWfWWcWqN0eeWWfWeWWWWWWWW00aaWeaqaWmWWgWYX00XWWWWeWWWWYWW00ltp/loZt+//+Z/",
  "xzV0000523450"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : x64Isa.Hints := _decH #[
  "X135041604491B0615012C070406060407070D1D14040D2C05441601150126231702500000003348G9IB13",
  "301015M148G9IBPC2D450202548G9IBXACX8D23750201648G9IBXACX8DXD713601000ccXXiWamWZWXhmH0a",
  "aWWWWWWaWWW00eWmYYWeWWbWYaWX20YWWWaWWWWXWWWW00X/d+/xx/l//X/xt/zR0000223"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : x64Isa.Hints := _decH #[
  "XC4D0B0D0D0007000909190923170B25000547474747030700024703020B09060533160C0805020C070200",
  "020B724H44851BD04000044851BDH4134010044851BDH413401061H40100014H451XUBXV9040000551H4XU",
  "BXV9BD1750101651H4XUBXV9BDY2706000AC834130632733852260222834227212214422140221402214YI",
  "2319022910sWWXuWZvy+kWXncWW10fYWoYWWXWWmWWWWWWaWWWW00anWfXWbWmWgWWWWWYoWWWf00YWWWWXWea",
  "YWWWYWfW00d/oy/az/r+l/X/////uh///bV0005223"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : x64Isa.Hints := _decH #["12400010000000700000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : x64Isa.Hints := _decH #["12400010000000700000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : x64Isa.Hints := _decH #[
  "L260100040402031303130305100300B3070012430240014001022D47113201002D47113201002D4711320",
  "1038431A306022A1322600yWXgrhmWmaW00eWnWWWWWaaWW00aWemWWWXYYWW40iWeWWXmmWemG0dp/kl///yx",
  "x/vL00020"]
@[expose] def ext_lcnf_nat_alloc : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_bn_dec_nat : x64Isa.Hints := _decH #[
  "B360304070G060307070703100000000010Xe40q20bWW00Z/+dR00000"]
@[expose] def ext_bn_dec_nat : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_bn_require_scratch : x64Isa.Hints := _decH #["3342602000D000YG000XwV00000"]
@[expose] def ext_bn_require_scratch : List (SigEntry × Nat) := []

@[expose] def hint_bn_trim : x64Isa.Hints := _decH #[
  "6250435150335200140010214814101000ZmZG0YW20aXa10mWG0dtztT00000"]
@[expose] def ext_bn_trim : List (SigEntry × Nat) := []

@[expose] def hint_bn_copy : x64Isa.Hints := _decH #[
  "G350400040043434343040300124304024000000013674851143010036748511430100367485114301000k",
  "WWldpvuW00eWemWWWWWY20aWaeWWWWWn10aXWmeWe00Zp/td////+jT00000"]
@[expose] def ext_bn_copy : List (SigEntry × Nat) := []

@[expose] def hint_bn_zero : x64Isa.Hints := _decH #[
  "A25000400A403001234024000000012514814201002514814201002514814201000XmWbgriW00mYaWWWWX2",
  "0eXYWWWWeH0mXWWWaa00ddzv////cT00000"]
@[expose] def ext_bn_zero : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_from_limbs : x64Isa.Hints := _decH #[
  "7460603020304182001400101359744H03000504311026C2309020A90231A022A1000eG0aA0XW00l/tB000",
  "212"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : x64Isa.Hints := _decH #[
  "E56060306020404040203031508282001300101469845I4H04000706326311028L2309020A92231A022A14",
  "231A022A10uWWWW00aXWG0eYWqA0miW00X//lx+tB000312"]
@[expose] def ext_bn_int_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_len : x64Isa.Hints := _decH #[
  "62514040806041001400100090002000ZlR00000"]
@[expose] def ext_bn_nat_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_int_len : x64Isa.Hints := _decH #[
  "62514040806041001400100090002000ZlR00000"]
@[expose] def ext_bn_int_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_load_nat : x64Isa.Hints := _decH #[
  "63514040808061001400102723090229009040XW2000Xz/R00010"]
@[expose] def ext_bn_load_nat : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_load_int : x64Isa.Hints := _decH #[
  "G350404150417070807040806040303041001400102C4319308022800f1040aWW20XWeW00Z/d/xR00020"]
@[expose] def ext_bn_load_int : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_cmp_fixed : x64Isa.Hints := _decH #[
  "A3504430202150743020220014001032485114201000ZuWdG0XWW20XeWom1000dyl+u/T00000"]
@[expose] def ext_bn_cmp_fixed : List (SigEntry × Nat) := []

@[expose] def hint_bn_cmp : x64Isa.Hints := _decH #[
  "2620210014001030633A32831102309040A929000000K000X+700040"]
@[expose] def ext_bn_cmp : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_add : x64Isa.Hints := _decH #[
  "D520105222C12231C072402340140289A1172010064B5D89A16A782746020184B5D89A1D4C76A781C80101",
  "96A784B5D89A1D4ICC713901010A02704807603101A0XmccXm00YWWma00XWWeY40mYYWm00X/y//lxL00003",
  "234"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : x64Isa.Hints := _decH #[
  "D3521140403004D0D031402340130014001012675113201003675148234302000cWpWWC0eWWW20aWYW10YW",
  "WWW40l/p/x/T00000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : x64Isa.Hints := _decH #[
  "E5603050413070057021C17031402400140010166B79488D51A3146010156B79488D512345020186B79488",
  "D51J4M7I31C801010402A0380XYZWW00mWmWWG0eWeXW9000/d/lz/D0000223"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : x64Isa.Hints := _decH #[
  "A36040403005D0D03140220014001013675148234302000pW00eWW00aWX1000lp/zT00000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : x64Isa.Hints := _decH #[
  "Q5106060J0J052319030547070D110107010C070D0C0C04022A0240014001027788F4H9I5EDJ6B1A701018",
  "788F4H9I5EDJ6BGA1C80100A788F4H9I5EGADJK3J96B2C4A02040A31105701A0380060432630122210A229",
  "10mWXcWmW00eYWWWWWW00aXWWWaWeK0Y00/py///t/kN0003623450B"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : x64Isa.Hints := _decH #[
  "XV620J0203090J0B0510122312271E0103030327022312271E0103030327022312271E0103030327022312",
  "271E0103030324030012222312271E010303032402E00140010085A6C98FJE9GB7F8D148010085A6C98FJE",
  "9GB7F8D148010085A6C98FJE9GB7F8D148010295A6C98FJK4E9GB7F8D1390101A5A6C98FJK4E9GB7F8DP31",
  "7A0101A5A6C98FJK4E9GB7F8DX6713A0101A5A6C98FJK4E9GB7F8DXB317A0101A5A6C98FJK4E9GB7F8DXO7",
  "13A0101A5A6C98FJK4E9GB7F8DXT317A0101A5A6C98FJK4E9GB7F8DYA713A0101A7F8D5A6C98FJK4E9GBYF",
  "317A010395A6C98FJZ24E9GB7F8D1390101A7F8D5A6C98FJZ24E9GBZ7317A01010A05A04609101C0C80cWi",
  "ZWWWuXmiZWcXmiWucXmZWuWW00YWWXWeemWWaXWWWmaWWYWmWWeYWe00XWWWmaaeWWYWmWWeYWWXWeWWaXYa00",
  "YWaXWWaeWmaXWYWmaWeYWmXWeWW00Xy//+/ttd//x+///lx//z/l//tzvqH0000623450B"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : x64Isa.Hints := _decH #[
  "L5606010308080403004C1D03030402192918080929300140010238A596F133010078A596FB1E8774B2347",
  "02030A04705808A02603112308022800ZWZWWsWW00YWWWW00XWWaW90XYXWXWWa00d///y//t/D000142345"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : x64Isa.Hints := _decH #[
  "J500106080D0D005C0C17070C0C023A34041A0A300140010258BA1794H6A05000078BA1794H6AC8ED23470",
  "2040603702A04802311X02211623060kyWayW00mWWW00eWWe90mdiWmWY00X////d//lD00023234"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : x64Isa.Hints := _decH #[
  "X96606060604030704142J2B0303054C0703030402151G050403040700040F05431C03070402040F052590",
  "000000265B7A4K8D996E06000257A4K8I996E1B501007JH7A4K8I996EIL1F7010087AMJJH4K8IIL996E2FB",
  "80200ANFPB7AMJJH4K8IIL996E13A0100ANFPB7AMJJH4K8IIL996E234A0202APB7AMJJH4K8IILNF996E0A0",
  "003APB7AMJJH4K8IILNF996E274A02060802C04A00803642331B23275221304319303XT42722600XWWYuWW",
  "WWWWiWcWWW00eYWWWmWXWYWWWWWWf00aXYWWemWqnWWeWWWaL0eWWYWWWWXaWWWWW00ltzv//k/+sy//l///sL",
  "0004623450B"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_nat_pow : x64Isa.Hints := _decH #[
  "R360606160B10131J060203020A0A04040F0F155504022B05040225400140010864IOASFQHLLIJ3B196030",
  "184IIJSFOALLX29QHX0B1E801028X9BX8E4IOASFQHLLIJ1980106020269232132212G431930AD2009B2029",
  "0aWWWXeY00YWXWWmWWWWWW00XWemaeaWaqYaL0aWYWWYmWWW00l/z/c/plt/stxs50003623450B"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : x64Isa.Hints := _decH #[
  "J5000060606060209011A0A0J0J090E254M1515300140010254L6B845H7905000454LIFKAOEMJ2B9502070",
  "631630103802029J205962029A2039F202932029000XWaWWWWWWa00mYXWmWXeoK0gWWW00//+/xz+//nkwN0",
  "002623450B"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_lcnf_nat_arith : x64Isa.Hints := _decH #[
  "XG4620000D010114040D0D26060606060606061N041M041604061M0909361M0C0C16063N55160004210126",
  "070407070704200140010J24OY2402000O043180261436A341023290407929262337063090192921432927",
  "31235704319069020A9U233A0208912261022759233A020891226102275522618233A02089D23416202922",
  "3060mWWWWWWWWWWWWWWWWW00YWWWWWWWWWWWWWWWWWW00aWXfWWeXeWoWXaWWbgreWYH0uWXWWWWWWWYWWaWWW",
  "WWWWqm00l/t/yj//lzl+x/zszxmWWl/wT000712"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : x64Isa.Hints := _decH #[
  "YN46060606062000020C0D0C0C14040D0D213616030C0300000101000404042D0D3516030C03100004042D",
  "0D201603040707070704151101081633040403040404070403030303040227041514040517071401010107",
  "0604300140010E44KXQCXQHXS4040007173171010SA833132631A308023490407929482367063590C92941",
  "22761436734902309040792625633130831A322A13231C1234AA2329020690229202307F231C0634A33130",
  "8022C162329020690229202307S230852280I2308122800YXaYWWWXuYeWYWWWWWoWWWWWaWWWWWW00mWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWW20eeWeWWWYWmWaYWWgXaWWWnefWWWWqgL0iWWWmWuZauWWeWWWnWWWWYciWWWW",
  "qmWW00x//ll/l///x+//tx//Zzt//+jlj///utW100070"]
@[expose] def ext_lcnf_nat_bits : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_nat_slow : x64Isa.Hints := _decH #[
  "845021600021606063001400100448516773040003448516773040000000oWI0befe9000l/mlbl500000"]
@[expose] def ext_lcnf_nat_slow : List (SigEntry × Nat) :=
  [(("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 208),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208)]

@[expose] def hint_lcnf_int_conv : x64Isa.Hints := _decH #[
  "XD360606061600230706061D0101251001132703024404041504041604070G040G0M07040M040304046507",
  "022704200140010C2486702000H86321316308523390208912261G4321308323190228002339023197230A",
  "422A0X0430931A022A1122805228082308122800YWfimWWWXXWhWWWYWWWWW00nWWWWamWWWWWWWWWWWWX00e",
  "mWWWYeWYWWaWXaWWqYoL0mWWWXWmWWWcWWWWWXWWWW00d/k///tvjxx//p/zt/+duu100040"]
@[expose] def ext_lcnf_int_conv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_nat_len", [i64], [i64]), 0),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_dec_nat", [i64, i64], []), 128),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_int_addsub_cmp : x64Isa.Hints := _decH #[
  "XB60000201040101190F040423010904060605130704050404160M030N04060406040C0707060A06060616",
  "0P300140010294IJFQ9P1HBO3LOR45A09000215A141010E0833A3183210460202992309020391229012349",
  "02029A230602260X0430631A520A9220A922306020A9000aWWWW00XfgWWWaWYqWWWK0aWWWWWWWqm00l//yj",
  "g/xgtdwd//uN000542345"]
@[expose] def ext_lcnf_int_addsub_cmp : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32)]

@[expose] def hint_lcnf_int_muldiv : x64Isa.Hints := _decH #[
  "XD600002010E040101190F2109090406060E0E0E0B0B1M4606060606450511170101160417010116061606",
  "0E0E11300140010494IUQOKQRVEX1BKFP95O2319020654IUQX63OKQR05000I0833A3083463210202902039",
  "A2049123120202922332743602A124359306420490206912260O60A9223295342232954222334223295H23",
  "59060A922329500000XebWWWWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00d/zln/x/+x/rW/x/h//uN0007523",
  "450"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80)]

@[expose] def hint_lcnf_int_op : x64Isa.Hints := _decH #[
  "F460606060606060600021606060606200140010844851677304000000000bgmorgL000Z/////mW+gWW100",
  "000"]
@[expose] def ext_lcnf_int_op : List (SigEntry × Nat) :=
  [(("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2_inc_obj : x64Isa.Hints := _decH #[
  "715160304050203100000000080fX20amH000lokT00000"]
@[expose] def ext_r2_inc_obj : List (SigEntry × Nat) := []

@[expose] def hint_r2_dec_obj : x64Isa.Hints := _decH #[
  "82516030406000203100000000080XaX20omH000d+ekT00000"]
@[expose] def ext_r2_dec_obj : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_r2_mem_copy_bytes : x64Isa.Hints := _decH #[
  "G350400040023333333140300122314024000000013674851143010036748511430100367485114301000q",
  "WXjjjeW00eWnWWWWWY20aWemWWWWn10eWWWWe00Zp/kl///+jT00000"]
@[expose] def ext_r2_mem_copy_bytes : List (SigEntry × Nat) := []

@[expose] def hint_r2_cmp_byte_slices : x64Isa.Hints := _decH #[
  "I490C05040204140202004D020204020402043001400103351738903000065173899C486714601000XuWe0",
  "0eWWWW80aqWrW4000+/od+nzN000012"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : x64Isa.Hints := _decH #["00104096309000000000300010"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : x64Isa.Hints := _decH #[
  "430020404036430831622261122800Xe000050G0//H00020"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : x64Isa.Hints := _decH #[
  "P3F0B111406060205060200000400040007000028040600020F4001A001008484H597F8BA1C46708000364",
  "84H597F8BA117601081TA0100040202662311X52306020490K0XaWWWYWWaWa00omYWnXgoYo0000l+e/x+ji",
  "WxwxV000242345"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : x64Isa.Hints := _decH #[
  "224061001400103020215230902290010804000/N000112"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : x64Isa.Hints := _decH #["334010100010000000XV00000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : x64Isa.Hints := _decH #[
  "T3715141404000400341404341404341404341404030400123414040302400190010148948517713401004",
  "8948517713401004894851771340105263213063180402928142260B2212022120bmWWtYyhniWWq10eWXYW",
  "WWWWWWWmWG0aWWnWWWWWWWeeW80mWmYWeXWaaWW00dp/+y///////dl/F000312"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : x64Isa.Hints := _decH #[
  "954180D0D050702240410014001000cW50m00e00YW00Z/hV00000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : x64Isa.Hints := _decH #[
  "86C1403030507003310014001044231A52308222A1022800cW5000e00YW00d/hV00020"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : x64Isa.Hints := _decH #["35327030202308422800Q0000080/V00010"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : x64Isa.Hints := _decH #[
  "J46141D060507031603060706040604060406042001400101551A4CD7367050002F2306422600K0a20o100",
  "0Xnnh+xT00010"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_r2_alloc_array : x64Isa.Hints := _decH #[
  "430020404036430831622261122800Xe000050G0//H00020"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : x64Isa.Hints := _decH #[
  "S34031A140606020506020000040004000700004J053B1902060002047001E001008484I5F7H8LAAC46708",
  "000365F484I7H8LAA17601085TE4I5F7H8L0500007X0J5F4I7H8LAATE19701019X0J5F4I7H8LAAX29X5BTE",
  "0900021TE01000502056423191430A321X62009S22910XWucWWWWWWWWK0fWmYWWWWYWWaWa00aqeWWmYWnXg",
  "oYo0000Z/odd/+/x+jiWxwxV0003623450B"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : x64Isa.Hints := _decH #["334010100010000000XV00000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : x64Isa.Hints := _decH #[
  "B5C3515030234060600340620014001012549C02000702096K230902290323090229092309022900dWWZmY",
  "E0XWWmmae00meeeYaG0YWWXWW00X+/lllxsV00010"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : x64Isa.Hints := _decH #[
  "86C1403030507004110014001080430707A963213373083228002273023190229102316022610kW5000e00",
  "aW00X//hV00040"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : x64Isa.Hints := _decH #[
  "253330202308522800XQ00000G0/V00010"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_lcnf_array_pop : x64Isa.Hints := _decH #[
  "443060731100140010302311A2309022900y200080e00//F00020"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : x64Isa.Hints := _decH #[
  "A861607030000412805053001400100354488D030002354488D03000402096D431A30832280222A10XtWX7",
  "000eaWWbY80oWW00dlt//nxF00020"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_r2b_alloc_mpz : x64Isa.Hints := _decH #[
  "6300204042701036430631822281022600e000050mG0//H00020"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : x64Isa.Hints := _decH #[
  "6400000040428048630832A3162228022261122A20jfW0000L0aWY00l//+100030"]
@[expose] def ext_r2b_str_alloc_cap : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_utf8_len : x64Isa.Hints := _decH #["612040204020400000000000Y100000"]
@[expose] def ext_r2b_utf8_len : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_write : x64Isa.Hints := _decH #[
  "X3220202040404041404040414040404110101040404140404041101010404041101010110014001000mWm",
  "eWeaYW0000L000l/////////+100000"]
@[expose] def ext_r2b_utf8_write : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_step : x64Isa.Hints := _decH #[
  "K301404160306030100070400010601060401000410014001000X4000o10eWWW00+jgchT00000"]
@[expose] def ext_r2b_utf8_decode_step : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_cp : x64Isa.Hints := _decH #[
  "XI300804041603060306030601001303170711010404030304070701070401001303170704040303040704",
  "010013030404030410014001000mWWoWWWfaWWX00aWWWmWWWXYWW00YWWWeWWWWnao10XXWWaWmWWeWW00//v",
  "///d///+iohT00000"]
@[expose] def ext_r2b_utf8_decode_cp : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_str_alloc : x64Isa.Hints := _decH #["2300400000001000XT00000"]
@[expose] def ext_lcnf_str_alloc : List (SigEntry × Nat) :=
  [(("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_char_op : x64Isa.Hints := _decH #[
  "A3606071404160702000210014001000XW00aWWA0ooW50a00X+ex/H00000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : x64Isa.Hints := _decH #[
  "R4B0B1D1F04040A13000706030008082F01060D020100011F1801083001F0010184O59GA9BK7DFBDF40800",
  "0264O59GA9BK7DF116010C0404802696341327319020893229112272122724433A30812280022A3F205912",
  "301022100XWWWX90eWXYWW00aWWnaW00YW00Z//ht/+jp/V000542345"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : x64Isa.Hints := _decH #[
  "X1440B061A0A1D131C000400070404060E0008080F1301060D02010001131801080F3001900103A4K599B6",
  "FDAN7H3JCFDP40A000284K599B6FDAN7H3JC118010804058026M23318631A32C30812280142A12C2E20091",
  "2301022100eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf70004523450"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : x64Isa.Hints := _decH #[
  "N400614041D0D060606070317031604050703160406060610014001000aG080XgWaWWrW5000dyZts/+X/L0",
  "0000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_lcnf_string_pos_op : x64Isa.Hints := _decH #[
  "XR6B0B06060606060616090206240404050416090024041E020E050E140204050B00040F1902390A021118",
  "0E2400040604160A00071A0A0416090007300140010C4XJLXBEXKF4H1A401005XJLXBEXKF4HXHB2A950205",
  "0202AXV430931102029B2280120290aWWaXWWWWWWmecXWXmYWW10mWWWWWWWWWWWXW00YeWYeWWWeYXWWWWoW",
  "Wbagr80ZWWWWWWWWWWWYWWWmWWW00lxl/xkt//Zvzhr/+x+lntWWF0002523450"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_inc_obj", [i64], []), 0),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : x64Isa.Hints := _decH #[
  "D3B0B0F056E0E1902261416331640014001002485A192010044L5H8B9F2A94020202470020602046423011",
  "231412009020B9A22410oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V0002623450B"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : x64Isa.Hints := _decH #[
  "O3648080814000A1916211A161101012916310101081B19164001J0010024E5F24A2020024E5F3BA920303",
  "4QJ4E5FRA29B4020204056001N20B90bWebXXWYmX10mWWWWWWeWW00eWWeWYWaYW2000ll//l/x/tv/R00006",
  "23450B"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : x64Isa.Hints := _decH #[
  "X4370015140414040004002404240424042404240424042404240403040012240424040302400190010249",
  "9485177134010049948517713401004994851771340105463213063180402928142260C2212022120XoWWZ",
  "cciiuvWWam10YWWaeWWWWWWWWaWY00XWWYaWWWWWWWYYWX40YmWYbWgWqXeXWeW00Zy//xp///////vx/zN000",
  "312"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : x64Isa.Hints := _decH #[
  "D3620071116461919163A2B19164001F0010024J5E172010024J5E271202033HF4J5E29B30202040060B1G",
  "20590qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR0000623450B"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : x64Isa.Hints := _decH #[
  "834050B39352B2935200140010124E5F2A32020404056001C2049M2309022900bXmYmy10XWWWWWW80mWWeW",
  "W40mWWe00+///l//N0001523450"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : x64Isa.Hints := _decH #[
  "L460100160005160D03050C03000D10C3080012330250014001033B491670300053B4916713301003B4916",
  "713301003B49167133010866331318326022623228102281F230906290262281X92309022900uWZtkueWWX",
  "WW10eXYWWWWWaaafW00aWnWWWWmYYYaqI0eWnpceWXWWWW00X/p+y///+/uvxssR00040"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : x64Isa.Hints := _decH #[
  "Z8351B0B3503360B04051600200544444444030400024403020F451414150017171707171707171707171D",
  "07001217171D022B240D0C0D080C0C080D0D0404080D0D08040C0D05121404032507360A0405250D360704",
  "052A0623070404051125270408080D01110105H001B0010124E511B2010024E512B4202044NB4EQ9510400",
  "004NB4E51Q913401004NB4E51Q913401055XU1XULXTFQ94E23A502017Y5B4EQ9XU1XULY03Y641D701007Y5",
  "B4EQ9XU1XULY03Y641D701007Y5B4EQ9XU1XULY03Y641D701057Y1A4EQ9XU1XULY03XTF14701007Y1AY03X",
  "U1XULXTFQ94E2D77020154EQ9XU1XULXTF23A502016a934EQ9XU1XULXTF274602052b1A4E19201002b1A4E",
  "243202011bCB2131020F02001P230602029422600226002260XD43090696231A040392A18226002260ZF23",
  "0602039G2039I20390aWeWeWWYWZmWdWXWWWWWuWbWWXeqgbWWmnWWyWXy+ldWaWWyY90eWWWeWWWWYWWaWemW",
  "WWWYWWnWWWWWWWWeWmWeWWWWWWWWmWm00aWWmaYWXWXYWYWaeWWWWXWWemWWWWXXWaWeWbWWWWWXeqeWe20mWW",
  "WWWWWmWXWYWXWaWeWWmWeaYXWmWWWWWWWmaYXWWWWWaW00X/t/+/tx/zdzwlx/tl////y//kl////yz/t/d/m/",
  "////ykdf/lR0002523450"]
@[expose] def ext_lcnf_nat_to_str : List (SigEntry × Nat) :=
  [(("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hints : List x64Isa.Hints := [hint_lcnf_alloc, hint_lcnf_free_obj,
    hint_lcnf_dec_ref_cold, hint_lcnf_mark_persistent, hint_lcnf_clo_under, hint_rt_scratch,
    hint_rt_scratch_cap, hint_lcnf_nat_alloc, hint_bn_dec_nat, hint_bn_require_scratch,
    hint_bn_trim, hint_bn_copy, hint_bn_zero, hint_bn_nat_from_limbs, hint_bn_int_from_limbs,
    hint_bn_nat_len, hint_bn_int_len, hint_bn_load_nat, hint_bn_load_int, hint_bn_cmp_fixed,
    hint_bn_cmp, hint_bn_add, hint_bn_add_one, hint_bn_sub, hint_bn_sub_one, hint_bn_mul,
    hint_bn_bitwise, hint_bn_shl, hint_bn_shr, hint_bn_divmod, hint_bn_nat_pow, hint_bn_nat_gcd,
    hint_lcnf_nat_arith, hint_lcnf_nat_bits, hint_lcnf_nat_slow, hint_lcnf_int_conv,
    hint_lcnf_int_addsub_cmp, hint_lcnf_int_muldiv, hint_lcnf_int_op, hint_r2_inc_obj,
    hint_r2_dec_obj, hint_r2_mem_copy_bytes, hint_r2_cmp_byte_slices, hint_lcnf_oob,
    hint_r2_alloc_sarray, hint_r2_ensure_excl_ba, hint_lcnf_ba_empty, hint_lcnf_ba_mk_empty,
    hint_lcnf_ba_mk, hint_lcnf_ba_get, hint_lcnf_ba_set, hint_lcnf_ba_push, hint_lcnf_ba_cmp_op,
    hint_r2_alloc_array, hint_r2_ensure_excl_array, hint_lcnf_array_mk_empty,
    hint_lcnf_array_get, hint_lcnf_array_set, hint_lcnf_array_push, hint_lcnf_array_pop,
    hint_lcnf_array_swap, hint_r2b_alloc_mpz, hint_r2b_str_alloc_cap, hint_r2b_utf8_len,
    hint_r2b_utf8_write, hint_r2b_utf8_decode_step, hint_r2b_utf8_decode_cp,
    hint_lcnf_str_alloc, hint_lcnf_char_op, hint_lcnf_string_push, hint_lcnf_string_append,
    hint_lcnf_string_cmp_op, hint_lcnf_string_pos_op, hint_lcnf_string_to_list,
    hint_lcnf_string_mk, hint_lcnf_ba_data, hint_lcnf_array_mk, hint_lcnf_array_to_list,
    hint_lcnf_array_replicate, hint_lcnf_nat_to_str]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("lcnf_nat_to_str", [i64, i64], [i64]), 192),
   (("lcnf_array_replicate", [i64, i64, i64], [i64]), 176),
   (("lcnf_array_to_list", [i64, i64], [i64]), 192),
   (("lcnf_array_mk", [i64, i64], [i64]), 192),
   (("lcnf_ba_data", [i64, i64], [i64]), 176),
   (("lcnf_string_mk", [i64, i64], [i64]), 192),
   (("lcnf_string_to_list", [i64, i64], [i64]), 208),
   (("lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64]), 160),
   (("lcnf_string_cmp_op", [i64, i64, i64, i64], [i64]), 64),
   (("lcnf_string_append", [i64, i64, i64], [i64]), 208),
   (("lcnf_string_push", [i64, i64, i64], [i64]), 208),
   (("lcnf_char_op", [i64, i64, i64], [i64]), 64),
   (("lcnf_str_alloc", [i64, i64, i64], [i64]), 112),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("lcnf_array_swap", [i64, i64, i64, i64, i64], [i64]), 208),
   (("lcnf_array_pop", [i64, i64], [i64]), 208),
   (("lcnf_array_push", [i64, i64, i64], [i64]), 192),
   (("lcnf_array_set", [i64, i64, i64, i64, i64], [i64]), 224),
   (("lcnf_array_get", [i64, i64, i64, i64, i64], [i64]), 64),
   (("lcnf_array_mk_empty", [i64, i64], [i64]), 112),
   (("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64]), 24),
   (("lcnf_ba_push", [i64, i64, i64], [i64]), 176),
   (("lcnf_ba_set", [i64, i64, i64, i64, i64], [i64]), 192),
   (("lcnf_ba_get", [i64, i64, i64, i64], [i64]), 0),
   (("lcnf_ba_mk", [i64, i64], [i64]), 176),
   (("lcnf_ba_mk_empty", [i64, i64], [i64]), 112),
   (("lcnf_ba_empty", [i64], [i64]), 128),
   (("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_oob", [i64, i64], [i64]), 16),
   (("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_int_op", [i64, i64, i64, i64], [i64]), 272),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192),
   (("lcnf_nat_slow", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 208),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_int_len", [i64], [i64]), 0),
   (("bn_nat_len", [i64], [i64]), 0),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_zero", [i64, i64], []), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_dec_nat", [i64, i64], []), 128),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("rt_scratch_cap", [i64], [i64]), 0),
   (("rt_scratch", [i64], [i64]), 0),
   (("lcnf_clo_under", [i64, i64, i64], [i64]), 128),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("lcnf_dec_ref_cold", [i64, i64], []), 112),
   (("lcnf_free_obj", [i64, i64], []), 64),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

end LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle
