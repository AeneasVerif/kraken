module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rsi, Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.r13, Reg64.rax, Reg64.rcx,
  Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nz), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.r8), (.gpr Reg64.rsi),
  (.gpr Reg64.r12), (.gpr Reg64.r13), (.gpr Reg64.rbx), (.flag CondCode.z), (.gpr Reg64.r9),
  (.gpr Reg64.r15), (.gpr Reg64.r14), (.flag CondCode.g), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 1 .w64)]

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

@[expose] def hint_kissat_activate_literal : x64Isa.Hints := _decH #[
  "XP30010213241504431607040618191324240240001010002A0665030219142510020300002302060A0810",
  "001207351B05140433031232004510500000002581514CR6X1305A00100000084YJA8151YI610441107YJA",
  "8151YI6YK8Z0B4C1074111040010232O51V6XmXsdayWpmoWcWfrWiiqfYfmgwqYtXj10eWWWWWWWWWWWWWXWW",
  "WWWWWWWWWWWW00aWeeWYabWYWXYWemWWWWWaWWWWWYW80uWpXWjWWmWWZWWWWWWWWWWmWWWmWWW00////t/ll/",
  "xtn/x/zx/k//////t//+l/x/F000042045"]
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_parse_clause : x64Isa.Hints := _decH #[
  "ZU311A1B1620007D0D1803030E02200D0002040E120913130900190910091000230808230303002D050F04",
  "122G3502051323030317133303031713330303171333030317100302071323030317000710070520203H0D",
  "030706290307151029090A070D0D1D0003000022340204351B1618111A190E651405042D250404B400J001",
  "00010049A4C71BB34F94031099A4C71BBD6DIHJ595K2GF90213AMGNF4CBBD6DIHJ5K719A280A1201BMGNF4",
  "CBBD6DIHJ5K719AS810B11056YH471BB4CYIFYJ90610007YH4YIFYJ99A4C71BB107111079A4C71YH4YIFYJ",
  "9BB107811389A4C71YH4YIFYJ9BBYN008a800189A4C71YH4YIFYJ9BBYN008a800189A4C71YH4YIFYJ9BBYN",
  "008a800189A4C71YH4YIFYJ9BBYN008a800824C711B201104YH471BB4C2934123534C71b5B03400034C71b",
  "5B1A34114000000394CbK3cB1cDAbM0cF9c98c76c5B09200284CbK3cB1cDAbM0cF9c98c760820070202372",
  "30374336311D223022230K2327822621fQ6xZkziZZWaligrfukiWWWcWWcWXxWWYWeuWXYdYakaeyenmWWXnW",
  "iWWnYaammWcWaXywL0eXXWWWWWWWWWmeWWaWaWWWXWeWWeWeWWmWXWWYWWWmWWWWWWWWWWYWXWmWWWW00aWmmW",
  "WWYXWmWgaWYYWYgWXWmamWbWaWWeWWmWXWWgeWYWmWWWWWWXWemaXeWW00XWWWWWWWWXaWWWeWWWWWZWWZWWfm",
  "WWWWiWmWZmWdWWkWWuWWWmWYmWinoWWWWYWWWWW00///////tt++////xz+/xZp/xv/vZ/z+lo//m/t//l/+//",
  "z//Xl/xu///////ymk/tyl//V00046204589"]
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 64),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328)]

@[expose] def hint_kissat_tumble_finish : x64Isa.Hints := _decH #[
  "X63E0213140500000E101D00020002393D09193D09193D0918092D0800020738002D080700000E40000000",
  "23467EC40300004467EC4A319401004467EC4A310401000XWWciWWvXwZqdiWWnWb30eWWeWWWWWWWWXWWXW0",
  "0aWWbWWWWWWWWemWWm80YaWmeWeWmXaaWWWW00//tl/qz/x/t/l/cz/+bF00000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : x64Isa.Hints := _decH #[
  "YF30340713050205A00902073007954D0D30175G1D0D0D000D0B170G001D0D3017200713090607090D0017",
  "130D070007152E021319050205363D06163D06163D0618062D0800020738002D080700000EJ00100010024",
  "C5102000124C5102000044CB4E351104010044CB4E35110401062514C14201002514C3BGA2030024C5133B",
  "02030024C512BA202013514CXHA343G303005XFBXGG514CXHA0500063514CXVA343G3030934CYL45110301",
  "0034C51YL4103010334C51YL4103010624CYL402000144CYL4ZDEZI904000054CYL4ZDEZI9ZG3165010054",
  "CYL4ZDEZI9ZG3105010304001023ZG2306122700YWWiuWXoZqdekuWYnmWWaWWWXWYWWWaWWWWaWWd+gWuWbg",
  "riWXXL0mWWmWWWWWWWWWmWWefWmeWWWeWWWWYmWWmWWWWWeWmWWWWWee00eWWgWWWWWWWWgeaaaamWbWaWaWYW",
  "eXgWWeYmeWWaWgWWWWbaa00aeXWmWmXWYeWWWWWWWWWWWWWWWWWWWWWWWWWWWWeXWWWaWWW00X///k//fx/t/l",
  "+//Xlttps/dslt/p/Z/liZ//du/l//p/X////mttV0001520458"]
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 424),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_parse_dimacs_body : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1064)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
