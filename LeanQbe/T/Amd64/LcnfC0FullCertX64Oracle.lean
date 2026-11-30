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
  (.gpr (Reg64.rdi)), (.gpr (Reg64.r12)), (.gpr (Reg64.r13)), (.gpr (Reg64.r8)),
  (.gpr (Reg64.rbx)), (.gpr (Reg64.r9)), (.gpr (Reg64.r14)), (.gpr (Reg64.rbp)),
  (.flag (CondCode.ge)), (.slot 1 .w64), (.slot 2 .w64), (.gpr (Reg64.r15)), (.slot 0 .w64),
  (.slot 5 .w64), (.slot 4 .w64), (.slot 3 .w64), (.flag (CondCode.l)), (.flag (CondCode.le)),
  (.flag (CondCode.g)), (.slot 6 .w64)]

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
  "X965191A061B2C030406060403030D1D140404210543160402080706000402020402080402062B04021550",
  "000000234EC9EA1F301005HB4EC9KCEA2D15020244EC9EAKC1F4010064EC9KCX3DEAX512B460201020010c",
  "WWWWWWYuWfWWcWqN0eaWYWmaWYWWWWWWWWW00aYWnWfYgXaWmWWgWYX00YWWWWWWWeWWWWYWW00ltv+y/avXyt",
  "+//+Z/xzV0000523450"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : x64Isa.Hints := _decH #[
  "X535041604481F0615012D030406060403030B1B14040B2D05441603020115030201262703024000000033",
  "4CG8IF17301015M14CG8IFPD2B45020254CG8X8BIFXAD27350201020210XnmWmXiWamWZWXhmH0aWWW00maW",
  "fWoWeWWbWYaWX20mWWWWaWWWWXWWWW00d+lt/b+h/l//X/xt/zR0000223"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : x64Isa.Hints := _decH #[
  "XI4B0F0B0B0007000C0C1C0C23170F25000547474747030700024703020F0C0605371603020D0805030202",
  "03020D030200020F624H44851BB04000044851BBH4134010044851BBH413401061H40100014H451XUFXVC0",
  "400005H451XUFXVCBB135010AC834130632733852260222834227212214422140221402214YT2319022910",
  "sWWXuWZvy+kWXncWW10oaXWeWmWWXWWmWWWWWWaWWWW00fYWoamfWbWmWgWWWWWYoWWWf00YWWWWXWeaYWWWYW",
  "fW00l/bv+folb/r+l/X/////uh///bV0005223"]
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
  "746060302030418200140010135C744H03000504311026C2309020A90231A022A1000eG0aA0XW00l/tB000",
  "212"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : x64Isa.Hints := _decH #[
  "E5606030602040404020303150828200130010146C845I4H04000706326311028L2309020A92231A022A14",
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
  "D520105222D12231D07240234014028CA1172010064F5B8CA169782746020184F5B8CA1D4C769781D80101",
  "969784F5B8CA1D4IDC713901010A02704807603101A0XmccXm00YWWma00XWWeY40mYYWm00X/y//lxL00003",
  "234"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : x64Isa.Hints := _decH #[
  "D3521140403004B0B031402340130014001012675113201003675148234302000cWpWWC0eWWW20aWYW10YW",
  "WWW40l/p/x/T00000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : x64Isa.Hints := _decH #[
  "E5603050413070057021D17031402400140010166F7C488B51A3146010156F7C488B512345020186F7C488",
  "B51J4M7I31D801010402A0380XYZWW00mWmWWG0eWeXW9000/d/lz/D0000223"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : x64Isa.Hints := _decH #[
  "A36040403005B0B03140220014001013675148234302000pW00eWW00aWX1000lp/zT00000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : x64Isa.Hints := _decH #[
  "Q5106060J0J040523180347070B110107010D070B0D0D0402290240014001029E4EK8A4H9I5EDJ7C6F1990",
  "1019EK8A4H9I5EDJ7C6FH91D90100BEK8A4H9I5EH9DJ7CL3K86F2D4B02040805702A03800604326311B230",
  "9222110mWXcXWW00eYWWWWWW00aXWWWWWmK0Y00/py////++N0003623450B"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : x64Isa.Hints := _decH #[
  "XV620J02030C0J0F0510122312271E0103030327022312271E0103030327022312271E0103030327022312",
  "271E0103030324030012222312271E010303032402E0014001008596D98FJECGF7A8B14801008596D98FJE",
  "CGF7A8B14801008596D98FJECGF7A8B14801029596D98FJK4ECGF7A8B1390101A596D98FJK4ECGF7A8BP31",
  "7A0101A596D98FJK4ECGF7A8BX6713A0101A596D98FJK4ECGF7A8BXB317A0101A596D98FJK4ECGF7A8BXO7",
  "13A0101A596D98FJK4ECGF7A8BXT317A0101A596D98FJK4ECGF7A8BYA713A0101A7A8B596D98FJK4ECGFYF",
  "317A01039596D98FJZ24ECGF7A8B1390101A7A8B596D98FJZ24ECGFZ7317A01010A05A04609101C0C80cWi",
  "ZWWWuXmiZWcXmiWucXmZWuWW00YWWXWeemWWaXWWWmaWWYWmWWeYWe00XWWWmaaeWWYWmWWeYWWXWeWWaXYa00",
  "YWaXWWaeWmaXWYWmaWeYWmXWeWW00Xy//+/ttd//x+///lx//z/l//tzvqH0000623450B"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : x64Isa.Hints := _decH #[
  "L5606010308080403004D1B030304021C2C18080C2C30014001023895C6A13301007895C6AB1E8774F2347",
  "02030A04705808A02603112308022800ZWZWWsWW00YWWWW00XWWaW90XYXWXWWa00d///y//t/D000142345"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : x64Isa.Hints := _decH #[
  "J500106080B0B005D0D17070D0D023934041909300140010258FA17C4H6905000078FA17C4H69C8EB23470",
  "2040603702A04802311X02211623060kyWayW00mWWW00eWWe90mdiWmWY00X////d//lD00023234"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : x64Isa.Hints := _decH #[
  "X966060606040307040B08142J2F03034D0703030402151G0504030407040A05431D03070402040A052590",
  "000000265F4L8B9C6E790600029J8JH4L8M9C6E79IBIK1F90100BLNJ8JH4L8M9C6E79IBIKKI1AB0100CJ8J",
  "HOJLN4L8MKI9C6E79IBIK2AFC0200ERFJ8JHOJLN4L8MKIPAIBIK9C6E7913E0100EPARFJ8JHOJLN4L8MKI9C",
  "6E79IBIK234E0202ERFJ8JHOJLN4L8MKIPA799C6EIBIK0E0003ERFJ8JHOJLN4L8MKIPA799C6EIBIK274E02",
  "0B0802C04A00803642351B23472230702311322A504339323P42112700421127004211270V42942620XWWY",
  "uWWWWWWuWuWWW00eYWWWmWYWaWWWWWWf00aXYWWeWXfYWWWWWWaL0eWWYWWWWYeWWWWW00ltzv//l/zjv///+/",
  "/sL0006623450B"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_nat_pow : x64Isa.Hints := _decH #[
  "R360606160F10131J06020302090904040A0A155504022F05040225400140010864IO9SAQHLKIJ3F1C6030",
  "184IIJSAO9LKX2CQHX0F1E801028X9FX8E4IO9SAQHLKIJ1C80106020269232132212G431930AD2009B2029",
  "0aWWWXeY00YWXWWmWWWWWW00XWemaeaWaqYaL0aWYWWYmWWW00l/z/c/plt/stxs50003623450B"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : x64Isa.Hints := _decH #[
  "J500006060606020C0119090J0J0C0E254O1515300140010254K6F845H7C05000454KIAK9OEMJ2FC502070",
  "631630103802029J205962029A2039F202932029000XWaWWWWWWa00mYXWmWXeoK0gWWW00//+/xz+//nkwN0",
  "002623450B"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_lcnf_nat_arith : x64Isa.Hints := _decH #[
  "XG4620000B010114040B0B26060606060606061P041O041604061O0C0C361O0D0D16063P55160004210126",
  "070407070704200140010J24MY2402000O043180261436A341023290407929262337063090192921432927",
  "31235704319069020A9U233A0208912261022759233A020891226102275522618233A02089D23416202922",
  "3060mWWWWWWWWWWWWWWWWW00YWWWWWWWWWWWWWWWWWW00aWXfWWeXeWoWXaWWbgreWYH0uWXWWWWWWWYWWaWWW",
  "WWWWqm00l/t/yj//lzl+x/zszxmWWl/wT000712"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 80),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : x64Isa.Hints := _decH #[
  "YN46060606062000020D0B0D0D14040B0B213616030D0300000101000404042B0B3516030D03100004042B",
  "0B201603040707070704151101081633040403040404070403030303040227041514040517071401010107",
  "0604300140010E44NXQDXQHXS4040007173171010SA833132631A308023490407929482367063590C92941",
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
  "XD360606061600230706061B0101251001132703024404041504041604070G040G0O07040O040304046507",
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
  "XB600002010401011C0A040423010C04060605130704050404160O030P04060406040D0707060906060616",
  "0Q300140010294IJAQCP1HFO3LMR459090002159141010E0833A3183210460202992309020391229012349",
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
  "XD600002010E0401011C0A210C0C0406060E0E0E0F0F1O4606060606450511170101160417010116061606",
  "0E0E11300140010494IURONQLVEX1FKAPC5M2319020654IURX63ONQL05000I0833A3083463210202902039",
  "A2049123120202922332743602A124359306420490206912260O60A9223295342232954222334223295H23",
  "59060A922329500000XebWWWWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00d/zln/x/+x/rW/x/h//uN0007523",
  "450"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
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
  "I4C0D05040204140202004B020204020402043001400103351738C030000651738C9D486714601000XuWe0",
  "0eWWWW80aqWrW4000+/od+nzN000012"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : x64Isa.Hints := _decH #["00104096309000000000300010"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : x64Isa.Hints := _decH #[
  "430020404036430831622261122800Xe000050G0//H00020"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : x64Isa.Hints := _decH #[
  "P3A0F111406060205060200000400040007000028040600020A40019001008484H5C7A8FA1C46708000364",
  "84H5C7A8FA117601081T90100040202662311X52306020490K0XaWWWYWWaWa00omYWnXgoYo0000l+e/x+ji",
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
  "T37151414040004003414043414043414043414040304001234140403024001C0010148C48517713401004",
  "8C485177134010048C4851771340105263213063180402928142260B2212022120bmWWtYyhniWWq10eWXYW",
  "WWWWWWWmWG0aWWnWWWWWWWeeW80mWmYWeXWaaWW00dp/+y///////dl/F000312"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : x64Isa.Hints := _decH #[
  "954180B0B050702240410014001000cW50m00e00YW00Z/hV00000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : x64Isa.Hints := _decH #[
  "86D1403030507003310014001044231A52308222A1022800cW5000e00YW00d/hV00020"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : x64Isa.Hints := _decH #["35327030202308422800Q0000080/V00010"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : x64Isa.Hints := _decH #[
  "J46141B060507031603060706040604060406042001400101551A4CB7367050002F2306422600K0a20o100",
  "0Xnnh+xT00010"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_r2_alloc_array : x64Isa.Hints := _decH #[
  "430020404036430831622261122800Xe000050G0//H00020"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : x64Isa.Hints := _decH #[
  "S340319140606020506020000040004000700004J053F1C02060002047001E001008484I5A7H8KA9C46708",
  "000365A484I7H8KA917601085TE4I5A7H8K0500007X0J5A4I7H8KA9TE1C701019X0J5A4I7H8KA9X2CX5FTE",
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
  "B5D3515030234060600340620014001012549D02000702096K230902290323090229092309022900dWWZmY",
  "E0XWWmmae00meeeYaG0YWWXWW00X+/lllxsV00010"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : x64Isa.Hints := _decH #[
  "86D1403030507004110014001080430707A963213373083228002273023190229102316022610kW5000e00",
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
  "A861607030000412805053001400100354488B030002354488B03000402096D431A30832280222A10XtWX7",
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
  "R4F0F1B1A04040913000706030008082A01060B020100011A1801083001A0010184M5CG99FK7DABBF40800",
  "0264M5CG99FK7DA116010C0404802696341327319020893229112272122724433A30812280022A3F205912",
  "301022100XWWWX90eWXYWW00aWWnaW00YW00Z//ht/+jp/V000542345"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : x64Isa.Hints := _decH #[
  "X1440F0619091B131D000400070404060E0008080A1301060B02010001131801080A3001C00103A4N5C9F6",
  "AD9N7H3JDFBP40A000284N5C9F6AD9N7H3JD118010804058026M23318631A32C30812280142A12C2E20091",
  "2301022100eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf70004523450"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : x64Isa.Hints := _decH #[
  "N400614041B0B060606070317031604050703160406060610014001000aG080XgWaWWrW5000dyZts/+X/L0",
  "0000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 8)]

@[expose] def hint_lcnf_string_pos_op : x64Isa.Hints := _decH #[
  "XR6F0F060606060606160C02062404040504160C0024041E020E050E140204050F00040A1C023C09021118",
  "0E240004060416090007190904160C0007300140010C4XJKXBEXKA4H19401005XJKXBEXKA4HXHF29C50205",
  "0202AXV430931102029B2280120290aWWaXWWWWWWmecXWXmYWW10mWWWWWWWWWWWXW00YeWYeWWWeYXWWWWoW",
  "Wbagr80ZWWWWWWWWWWWYWWWmWWW00lxl/xkt//Zvzhr/+x+lntWWF0002523450"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_inc_obj", [i64], []), 0),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : x64Isa.Hints := _decH #[
  "D3F0F0A056E0E1C0226141633164001400100248591C2010044K5H8F9A29C4020202470020602046423011",
  "231412009020B9A22410oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V0002623450B"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : x64Isa.Hints := _decH #[
  "O364808081400091C162119161101012C16310101081F1C164001J0010024E5A2492020024E5A3F9C20303",
  "4QJ4E5AR92CF4020204056001N20B90bWebXXWYmX10mWWWWWWeWW00eWWeWYWaYW2000ll//l/x/tv/R00006",
  "23450B"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : x64Isa.Hints := _decH #[
  "X43700151404140400040024042404240424042404240424042404030400122404240403024001C0010249",
  "C485177134010049C485177134010049C4851771340105463213063180402928142260C2212022120XoWWZ",
  "cciiuvWWam10YWWaeWWWWWWWWaWY00XWWYaWWWWWWWYYWX40YmWYbWgWqXeXWeW00Zy//xp///////vx/zN000",
  "312"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : x64Isa.Hints := _decH #[
  "D3620071116461C1C16392F1C164001A0010024J5E172010024J5E271202033HA4J5E2CF30202040060B1G",
  "20590qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR0000623450B"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : x64Isa.Hints := _decH #[
  "834050F3C352F2C35200140010124E5A2932020404056001C2049M2309022900bXmYmy10XWWWWWW80mWWeW",
  "W40mWWe00+///l//N0001523450"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : x64Isa.Hints := _decH #[
  "L460100160005160B03050D03000B10C3080012330250014001033B491670300053B4916713301003B4916",
  "713301003B49167133010866331318326022623228102281F230906290262281X92309022900uWZtkueWWX",
  "WW10eXYWWWWWaaafW00aWnWWWWmYYYaqI0eWnpceWXWWWW00X/p+y///+/uvxssR00040"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : x64Isa.Hints := _decH #[
  "Z8351F0F3503360F04051600200544444444030400024403020A451414150017171707171707171707171B",
  "07001217171B022F240B0D0B080D0D080B0B0404080B0B08040D0B0512140403250736090405250B360704",
  "05290623070404051125270408080B01110105H001F0010124E511F2010024E512F4202044NF4EQC510400",
  "004NF4E51QC13401004NF4E51QC13401055XU1XUKXTAQC4E239502017Y5F4EQCXU1XUKY03Y641B701007Y5",
  "F4EQCXU1XUKY03Y641B701007Y5F4EQCXU1XUKY03Y641B701057Y194EQCXU1XUKY03XTA14701007Y19Y03X",
  "U1XUKXTAQC4E2B77020154EQCXU1XUKXTA239502016a934EQCXU1XUKXTA274602052b194E1C201002b194E",
  "243202011bCF2131020F02001P230602029422600226002260XD43090696231A040392A18226002260ZF23",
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
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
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
