module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rcx, Reg64.r8, Reg64.r9, Reg64.rdx, Reg64.rax, Reg64.rbx,
  Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbx), (.flag CondCode.z), (.flag CondCode.c), (.gpr Reg64.rsi), (.gpr Reg64.rax),
  (.gpr Reg64.rdi), (.gpr Reg64.rcx), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r8),
  (.gpr Reg64.r9), (.flag CondCode.nz), (.gpr Reg64.rbp), (.slot 2 .w64), (.slot 0 .w64),
  (.slot 5 .w64), (.slot 4 .w64), (.slot 6 .w64), (.slot 3 .w64), (.slot 1 .w64),
  (.flag CondCode.g), (.flag CondCode.l)]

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

@[expose] def hint_kissat_new_clause : x64Isa.Hints := _decH #[
  "eJ500102030415160502041407082508712909071A440A540A540A54080A07021A44080203180805031404",
  "0714190B12090A0219090A02391A29093909090B090754040A073141041407040104075409230808031404",
  "0714190B12090A0219090A02391A29093909090B090754040A073141041407040104075409910404180807",
  "151338083A0A0209220013020807A80907023802009808080306060314040714150B120509021505090235",
  "1929093A0A090B090B24040A073104140B0401040B2409130314040714150B120809021808090238192909",
  "3A0A090B050B24040A073104140B0401050B2409240608030335051B060536062B08063505140407191634",
  "0433030108220A16020407A408070234020AX500140010244C90537D16441024X364C907D0400006X364C9",
  "053X897D18681106X364C9053X897D18681145X364C907DYN50500002X3E4C0200017X364C907DYN5YJ3YM",
  "807Z0002AX364C907DYN5YO3YM8YJ3Z0FYU40Ac0000AX364C907DYN5YO3YM8YJ3Z0FYU40Ac0006EX364C90",
  "7DYN5ZR9ZFGYO3ZPHZHIYM8YJ3Z0FYU40EZe00073X364C7D0300003X364C900300017X364C7D90b23b48YN",
  "507XG002AX364C7Db53YN5b48bB490b23bDF0Af0000AX364C7Db53YN5b48bB490b23bDF0Af0006EX364C7D",
  "c89bSIb53c6HYN5bUGb4890b23bDFbB40EYo00071X360100055X364CdU5dO4eG00500007X364CdU5dO4eG0",
  "eAAeI318701007X364CdU5dO4eG0eAAeI3187010544CfO6fOE90046000000000164CfO6fOE90fM3fL806XM",
  "00294CfO6fOE90fP3fL8fV4fM3g1J09b600094CfO6fOE90fP3fL8fV4fM3g1J09b6006D4CfO6fOE90gS9gG5",
  "fP3gQDfL8gIIfM3g1JfV40DXi600624C9002000024C9002000154C90hN3fO6fOE05S00284C90hO3fO6fOEh",
  "U4hN3i0508YO00084C90hO3fO6fOEhU4hN3i0508YO006C4C90iR9iF8hO3iPJfO6fOEiHDhN3i05hU40Ct000",
  "6000000344CkP9kJ5lBA04000064CkP9kJ5lBAl53lD6146010064CkP9kJ5lBAl53lD6146010XS02001A232",
  "2B2232YQ23530430231124220211F4302311242202118234344373234023632233402235B2254B2243C225",
  "4B224552263522543430231124220211I2302122200222012353D230212220022208233344373233023633",
  "2235B22534234462244C2253B22455226452253323021222002220ZF2220A2302E222012311G2220823335",
  "23243223152233D2243G22415226382220XD23235231492212D2242M22626b76ZV6aL6YP6ZB6aN6yWiWYrg",
  "sWYcXvwmmyckYkXWWiWWaXuWZWXvrmWeWWYmmWXmWWmdWWiWdcsWXWWWgYWefaoyWiWYrgsWYcXvwmmXtdWWdi",
  "WWaW+dWWkuWkjiWYWWWqaXWWzmWWmZuyWXxWXvrmWeWWYmmmXyWW/ZylnyWudkcaXe10aWeWWWWWmWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWWWaWWWWWWWWWaWeWWWWWmWWWWWWaWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWXWWaWWWWWWWWWWWWWWW00YWbWWWWaeeeWWaWWWWWWWWWWnWmYXW",
  "WamWWWaWmmeaWWWYaYWeaWWoWWWWmYYXWmWWWWWWYWbWWWWaeeeWWaWYWWWWWWnWmXWeaWWXaWWWXWaaYXWWWW",
  "WYaYWaXWmWWamWWWaWmmeaWWmWYmWWWWWWaYWWWWeWK0aWmWWYYYWWumYWWWcWcWWWaeWWWemXYaumWWWWWWYW",
  "WWnWWWXYWaepYWWWWWWWeWWWWWWWaWmWWYYYWWumYWWWWWWZaeWWWcXYWcencaWWWWWWWmWWWinWWWWuaeWvYa",
  "umWWWWWWYWWWgWebmsYugXWZcYWaY00d//v/m////pldl//t//l/t////+j+/xy//ol///t++/lt///vtx/lp/",
  "+f///+/xxz+///////v/m////pldl//t/x/////+j+/z/lp//yp///z/ttxz/////vtx/tz+l//ol///t++/lt",
  "/+l/ul//////tx//+/Xk70008270"]
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_new_binary_clause_impl : x64Isa.Hints := _decH #[
  "bE430400070C070A0116140K190K0L0L1L010L161994070A030A34043A0A0A02361B040206010402060604",
  "0414130B1203090213030902331929093A0A090B090B24040A073106160B06010A0B260916060716140B12",
  "03090213030902391A23033404030B030B260604073104140B0401060B240334060339091B0A0936061B08",
  "0658080733070B13191C141A140A6B160B06212B0606B40444040733071B1319101313136B160B06212B06",
  "06B604N001400105A45H6EACC836850A0J4M90Ax4002645H6EACC836806X400354568CCA05005I00084550",
  "68XQAXE3X19CCA0148M1055456850CCYBD05M00014E01000064568YBDCC50Y9606XM00294568YBDCCA0Y96",
  "YD450YFI09b600094568YBDCCA0Y96YD450YFI09b6006D4568YBDCCZA9YU3A0Z8GY96Z0F50YFIYD40DXi60",
  "06345685003600014E0100014456850YBD04E0027456850CCYBDa96aB407M0007456850CCYBDa96aB407M0",
  "06B456850b63aQ9CCb4GYBDaSAaBIa960Bc6006000000394550dDJdFDcU8dH4dBCd99d7309200284550dDJ",
  "dFDcU8dH4dBCd99082001000000394568f8DfAIeO4fC3f60f49f2G09200284568f8DfAIeO4fC3f60f49082",
  "00X902078YU2326443013152421025112338D43013152421025182353523443223352235D2245G22435226",
  "55430131524210251A430131524210251F430131524210251D2336023463226352262G2262D22635226254",
  "30131524210251X1221022210O231612324XE222232221U23481232812338T2244H2283322224aK6Z76a86",
  "YM6ZijxrmiiWnzorgeyWWxZkziZZWaligredWfdXdXdYeWcWWYWyWXmWywuWaWWXeWWiWWaXuWZWXvrmWeWWYm",
  "WWWhWddW/+qWeWeqW10XWaaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWW",
  "WWWWWWXWWWYWeWWWWWWWWWYeWWW00mYYWWWWoXWWWWWWWWaWmmWWWYmeWWWWWWWWWWemeXWmWYeWWWYWeeaYWW",
  "WnWmYXWWamWWWaWmmeWXaamYWWWWWXgXbYXaG0aWWWWWWWWamWWWWWWXWWWWWWWWXaWWWWWWWWZWZWWWYaWWWa",
  "eWnYieWWWWWWXWWaeWWWemXYaumWWWWWWWWWWXWpYmkkWWWWWWW00l//////++/xx///+xz///////tt++////",
  "w/l//x/x/////c/lz+l/vd///x/lltx//+j+/xy//ol///t++/l/ypo/x//p//zhzrxyWV0006270"]
@[expose] def ext_kissat_new_binary_clause_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_new_binary_clause : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_new_binary_clause : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312)]

@[expose] def hint_kissat_assign_unit : x64Isa.Hints := _decH #[
  "R4B040427163K0L38071B18191A1818180A6B160B06212B0606B6045001400100245530220040000002945",
  "53X3IX5GA4X78X1DV9TF09200284553X3IX5GA4X78X1DV908200A5430131804210281V2355123351234512",
  "324S224552222B2254322231Y86ecuxthWuuXZxYrgeydfm30YWeeWWWWWWWWW80XWaaWWWWoXeYW40eWWWWWW",
  "WWfWWWWWWWW00l//////zz/tt///+xylx/N00060"]
@[expose] def ext_kissat_assign_unit : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_new_clause,
    hint_kissat_new_binary_clause_impl, hint_kissat_new_binary_clause, hint_kissat_assign_unit]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_backtrack", [i64, i64], []), 216)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause
