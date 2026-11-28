module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rax, Reg64.r9, Reg64.rcx, Reg64.rdx, Reg64.rdi, Reg64.rbx, Reg64.rbp,
  Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15, Reg64.rsi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r9), (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.r8), (.flag CondCode.nc),
  (.flag CondCode.z), (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rdx),
  (.gpr Reg64.rdi), (.gpr Reg64.rsi), (.slot 2 .w64), (.gpr Reg64.rbp), (.gpr Reg64.r12),
  (.gpr Reg64.r15), (.gpr Reg64.r14), (.gpr Reg64.r13), (.gpr Reg64.rbx), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 4 .w64), (.slot 3 .w64), (.slot 5 .w64), (.slot 13 .w64),
  (.slot 12 .w64), (.slot 7 .w64), (.slot 8 .w64), (.slot 14 .w64), (.slot 10 .w64),
  (.slot 11 .w64), (.slot 9 .w64), (.slot 6 .w64)]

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

@[expose] def hint_full_analyze_lit : x64Isa.Hints := _decH #[
  "I401112132302022421050637251816751214300120010300000025495ACBH3P105I004A230002321X1222",
  "0H22320ZnsgdcuqcZmiuwL0YWmmWWWW00mmWXWeebXWW00YWWWeWWWWaWW00l//++//z/llnz//VXXWWYWmmkY",
  "WW00030"]
@[expose] def ext_full_analyze_lit : List (SigEntry × Nat) := []

@[expose] def hint_full_analyze_rsn_m6_hdr : x64Isa.Hints := _decH #[
  "a23517120A01260C0C033D060D0106170E0E041F111A1G3232020206220207142315032H04100617040730",
  "00700070007000420004063000420607060H020H45272702040E05010E21060131060102060H0HC2330G0A",
  "0E0F1H0202142A050627010625010600166502144106210601060A13111C1D2H0202242105063725181675",
  "1214G0012001054ND496IIC0450014IC49ND6I2HE4C201849ICJBVEX41X6AND6I138c4100A49ICJBVEX41X",
  "6AND6IX2FX8G2H0Ac4200B49ICJBVEX41X6AND6IX2FX8GXB01HBc41067Y83IC49ND6IJBVE07XO0009Y8349",
  "ICJBVEX41X6AND6I129i81009Y8349ICJBVEX41X6AND6I129i81085ND496IICa4H0550016ND496IICa4Ha5",
  "E0650016ND496IICa4HaF20650035ND49686IIC115D107AND49686IICbF1bK3bNEbQHc1A0AoD0060120010",
  "5549d7AdDCdIHdQ105G00412314J2320aV2305022500dZiqkjneidWvnrgWWWiWxacjnWXmXminWy//mWWkWi",
  "WuccWWWlcWXyzyzyzyuWWWZWsaZWkgrWYWkXn40eaWeWWWWaXWYWWWWWWWWWeYWYWWWmmWoaWWaWWWWWWWWWWn",
  "WWYWnWeWWWeeWWWW00XXWWYWmmgYWWWWaYWaWemWYWoXabXWWWWWWaXWXWWWeeWfYWWYmWWWWWWWWgemmXWema",
  "WWWaanWYW90aWWWmWWWWeWWWWWWWWXWWWmWWWWWaWWkWWWWWcWcWWWWWWWXoWeciciciceWWWXWYWXWdWWWWic",
  "eW00X///zz//x++/Zx////pv/p/k//x+hytnz//////tz/z+r/ll/bv//ul////////Xkklz/c/t///tsj/v/D",
  "YYWWaXXWyaWWWWicWiWnWWaXqZekYWWWWWWeYWYXgWmmWwcWWdmWWWWWWWW+nnmYWvWeWWWefoWcWI00366789",
  "AB"]
@[expose] def ext_full_analyze_rsn_m6_hdr : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0)]

@[expose] def hint_full_clear_ana : x64Isa.Hints := _decH #[
  "D23181A27020206243101061216400000001463AA8849040001463AA88491240101563AA8849K20500000a",
  "ecXaWcL0mYWWXWm00eXWYWme00YWWWW00ldz/x+/lVuYWaXWm00000"]
@[expose] def ext_full_clear_ana : List (SigEntry × Nat) := []

@[expose] def hint_full_otfs_large : x64Isa.Hints := _decH #[
  "bF4F1D0E323105074C010104320202370304203000003703041206160H0H04303A00002006030802062211",
  "020627020102061A021101041119071609030619090306391329093000090709045A010004354501120402",
  "0501045109244238020222070A360901003306294713020247040711310101410131010141013101014101",
  "310101420104061D3D0D0D4206020409000925090C0C37020A31091211150A380832020402080443050203",
  "03020439P00120010066J4GAD5E8FBE1I6911286J4GQCAD5EMI8FBE138XL10096J4GQCAD5EMI8FBES12329",
  "XL202A6J4GQCAD5EMI8FBES1XB213AXL10494GXVHAD6J8FBEQC5EMI189k810094GQCADXVH5EMI6J8FBE323",
  "89ZI302A4GXVHAD6J8FBEQC5EMIYJ80Ak8001A4GXVHAD6J8FBEQC5EMIYJ80Ak80029XVHAD6J4G8FBEQC5EM",
  "I09k400014G010001BXVHAD6J4G8FBEQC5EMIYJ8Z2A0Bk4002EXVHAD6J4G8FBEQC5EMIZ32Z2AYJ8ZBKZ910",
  "Ek4000EXVHAD6J4G8FBEQC5EMIZ32Z2AYJ8ZBKZ910Ek4006IXVHAD6J4G8FBEQC5EMIa69ZQLZ32a4MZS3Z2A",
  "YJ8ZBKZ910Iak40078MI5E4G8FBEXVHQC6J20A8c32009XVHAD6J4G8FBEQCMI5E430919k4401AXVHAD6J4G8",
  "FBEQCMI5EbE33091Ak43028MI5E4G8FBEXVHcBAQC198a3101BcC98FBEQCXVHcA0cJ3cBAMI5E4G12Bu9100B",
  "cC98FBEQCXVHcA0cJ3cBAMI5E4G12Bu91077MI5E4G8FBEXVHcBA0730015MI5E4G8FBE05300114G01000254",
  "GfO1fK9g885E125K10J040BC095D23042231112313YM232402242L2345V2335422230235232254B2243O22",
  "43B2224B2243A221102240XC2240a822410YkdWWkWWyybedWdWaWWZuyWXykdnu+dZuyWW+atWWZmikWXWWzm",
  "WWmZuyWXxWXvrmWeWWYmmmWcXeWikWWWWkdWdZmdWZt50aWWWeWWmWWYWWmXXWWWaWWWWWWWWWWWWaWWWXWWYW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWeWaWmmXWWWWWmXWWWWWaWWWW00YXWaaWWeWWXWWeWmmWWYmWWWWWWWWWWYoW",
  "XWWmWXWWYWWWWYaYWaXWmWWamWWWaWmmeaWYWeeWmWWYaeemWXWWYWXeW00ZWmcWWigWWZmZuWeWWikWecdmu+",
  "ZZuikWWZWZWWXucdWWWWinWWWWuaeWvYaumWWWWWWYWXWWaWWcdWmWWZZmXnmpWXo00X///vz/tt//l//z//l+",
  "kl//ul//////////uh/z/+kZr//x////vtx/tz+l//ol///t++/lt/v/ld+f//xtdc//zl/x/yl/VcYWeeWWmW",
  "WYWWmXnmWWdmWWWWWWWWWWdqWYWXnygWWaWWWWceaWeYXmWWjmWWWeXXWmeWcWmuXsWWaeuvWWYmWaWZmW0006",
  "66789AB"]
@[expose] def ext_full_otfs_large : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 136),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("full_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_full_otfs_bin : x64Isa.Hints := _decH #[
  "aP4G180D33000007293A07090937051206250511130F5E4204080008320239090906311702060105020622",
  "11020627020102061101080812020412190716090306190903061309290910000907090721020004350212",
  "070205020722093202041213071601090611010906190C2101100001070307210230043502120702050307",
  "2201AC2A3A09110642020C06170C1637020601020201011202O0012001004BD4H5D8G2CA4420084HA86CH0",
  "F3BD5D8G2128YK20194HA86CH0F3BD5D8GK2119YK10684HXJEXDF8GBD5DX6AX5C128X0100B4HXJEXDF8GBD",
  "5DX6AX5CY79XR0XC312BX010564HXJEXDF8GBD5D06X000184HBD5D8GXJEX6AXDFX5C08400184HBD5D8GXJE",
  "X6AXDFX5C08400284HXJEXDF8GBD5DZ78X6A08X000014H010001A4HXJEXDF8GBD5DZ78X6AX5CZ510AX0002",
  "C4HBD5D8GXJEZ78X6AXDFZ51X5CZFBZD20C4000C4HBD5D8GXJEZ78X6AXDFZ51X5CZFBZD20C4006G4HBD5D8",
  "GXJEZ78X6Aa59ZS3XDFa3KZ51ZTLX5CZFBZD20GXW400664HXJEXDF8GBD5D06X000014H01000184HXJEXDF8",
  "GBD5DX6AZ7808X0002A4HXJEXDF8GBD5DZ78X6Ab83b620AX0000A4HXJEXDF8GBD5DZ78X6Ab83b620AX0006",
  "E4HXJEXDF8GBD5DbU1bL9bSBZ78bMCX6Ab83b620Ef000654HXJEXDF8GBD12501037dD9dF14HXJEXDF8GBD1",
  "27010074HXJEXDF8GBDdS2dF107000I0607408C065ZG230C022C0N23250431430C242412C0F431430C2424",
  "12C052335323423225252253D2223G2222522135431430C242412C0XE23221iC51Xwrk+WWWyWednZpXaymd",
  "WuWWeZmdWiWauWXWWWgYeWcWWYWyWXmWpWWaWWXeeYWWubWWWbmZpmllomWWdWkWd50YXXWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWWaWWmYYWXWaWWWWWWWWWaamYWWW00XWmoWaWWWWWWWWXYXWaYWWWoW",
  "WWmYYXWmWWWemeXWmWYeWWYWeeaYWWeXXWWoYeXWWWWWWbYYeXWYW00YmYWaWWmmXnWWWWWWemWWWnWWaemeWW",
  "WWWWeWWYaWWWaeWnYXWWWWWWXWWaWWmWWWWmfneYXWWWWXmdWn00X//////vz++udt////////yxz/tv//+f//",
  "+/xxz+////c/lz+l/vd//x/lltx//dzy/+fvlz//v///rvxlz/x/VcYXXdueWWWWWWWWZaYWecWWXsWWXWaaYX",
  "WWWWvWmYXmWcuWWaWmmeaWWuYZWXscmYWWcWWWgcamYWaW000566789AB"]
@[expose] def ext_full_otfs_bin : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 136),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("full_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_full_otfs_subsume : x64Isa.Hints := _decH #[
  "X15705122817001000310100171107010A2117011207024107010A21170908060108500000003000000144",
  "9C25A830440031490100014C2F85A830460000hWXZmYXiWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWX",
  "W50XmWWWWWcWWYiWY00Z/+c//t//lx/+z//z/LXvWWeWWmaWXYWWYWA0000"]
@[expose] def ext_full_otfs_subsume : List (SigEntry × Nat) := []

@[expose] def hint_full_deduce_1uip_m6_hdr : x64Isa.Hints := _decH #[
  "m685120124020517110208060C0C0A3D060D0806170E0E041F11181G3232020206220207142A150A2H0413",
  "061704073303730373037303420304063303420607060H020H45272702040E05010E21060131060102060H",
  "0H723A03080F0G1H02021428050627010625010603166502144106210601060218131H1C2A010124230506",
  "072508166501148113181H1C2A020224280506072503166502148113181H1C2A0202242805062725031665",
  "0214720805111A13101H1C2D12D50D2C0H010427073507080511030517010208160F0F0E3E060E08061702",
  "0104020103082230000006200007142215022G041806170407380878087808780842080406380842060706",
  "0G020G35171702040005010021060131060102060G0G123200080A031G0303142805062701062501060016",
  "6508144106210601060G00010E0F18020214210506072500166502146H0207022407060715070F0G051701",
  "051607050228170A1A0A33030A171807082817081207024A070A2A170308060A080203080A070202062431",
  "0106121617020147110701110701051607052117081808320208171207021207020203080A070202062431",
  "0106121603080A170202062431010612160C03080A1702020624310106121603080A170202062431010612",
  "16150203180A0702020624310106121603180A1702020624310106121613181A1715020202062431010612",
  "161502Y60012001001491010107349X2DTC0320013TC49X2D2HE34201749TCUIXAEXF1XH8X2D1A7Y410094",
  "9TCUIXAEXF1XH8XDFXJGX2D2H39e4200A49TCUIXAEXF1XH8XDFXJGX2DXM31HAe41066YJATC49X2DUIXAE06",
  "O0008YJA49TCUIXAEXF1XH8X2D128a81008YJA49TCUIXAEXF1XH8X2D128a8108449X2DTCaFH042001549X2",
  "DTCaFHaGE052001549X2DTCaFHaQ2052003349X2DTC1132107849X2DTCbL1bQAbTFc0Hc7808aI00B549dD2",
  "dJHdOAe0305G003149010005549eS1f2Hf7AfF805G008549gB1gHHgMAgU805G003249hQ0020002249i7N1C",
  "20100C49i7Ni3Oi1PiCQhV1hVLi9Ci9Bi50i5IhRR3823C0307D49jGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0C",
  "hRR0DYW2000149010005G49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR0GmWI001GjRF49k0Ej",
  "1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR2G0GmWK201K49jRFjSTk8UkB1kC3k0Ej1HjGKiTDjHSi7Ni3",
  "Oi1PiCQhVLi9Bi5Ij0ChRR10KeWg4100M49jRFjSTk8UkB1kC3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5I",
  "j0ChRRkAVkDM2G8MeWg4200N49jRFjSTk8UkB1kC3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRkAV",
  "kDMkF81GNeWg4106JlC0jRF49k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRjSTk8U0JbWX8000LlC0",
  "49jRFjSTk8UkB1kC3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR12LmWq8100LlC049jRFjSTk8UkB",
  "1kC3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR12LmWq8108H49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1P",
  "iCQhVLi9Bi5Ij0ChRRn8G0HmWI001I49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRn8Gn900Im",
  "WI001I49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRn8GnG20ImWI003G49k0Ej1HjRFjGKiTDj",
  "HSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR11GmWI107L49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR",
  "o51oA2oDVoGGoN80LXamWI00BH49jGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRpTGq0Eq38qA10HYYW2003E",
  "49jGKr4HiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR12EaW210A149010006349rS2rM1030002149010001449",
  "rS2rM1rV80480034tE3tGAtF84912401014tE3tGAtF8490400025tE3tGAtF849tO2050004649u42rIGrHFh",
  "RRjHS0600031490100084vI3vKAvJ84912401014vI3vKAvJ8490400025vI3vKAvJ849vS20500024w63w8Aw",
  "784912401014w63w8Aw78490400025w63w8Aw7849wH20500024wS3wUAwT84912401014wS3wUAwT84904000",
  "25wS3wUAwT849x720500024xH3xJAxI84912401014xH3xJAxI8490400025xH3xJAxI849xS20500034y93yC",
  "AyB84912401014y93yCAyB8490400025y93yCAyB849yK20500024yU3z1Az084912401014yU3z1Az0849040",
  "0025yU3z1Az0849zA2050002249hQ00200005zL3zPAzN849hQ012501025zL3zPAzN849hQ00500026zL3zPA",
  "zN849hQ0+5206000X3XE231CaR230502250h723E1UE3883273D63123C037C333C2213842C7298A224C343A",
  "0343422A4A23BB7221B5239354354361C2216ZP430535204250225XF2350O236CD22C5F22C6ZJ22C492305",
  "322500225002250022C45221EZT2305322500225002250022C4Q223EcF221D0mYaZXaWebgWnWuamWoWnWua",
  "mWaWXYXmfWXWYaZWoWYWXYXmfWXWYaZWoWWWWYWfXvXiWmWeXdmWXYXmfWWWWWXiWpmYXiWoZoYuWmWWWYWWeW",
  "WijoZcumiWcemWWWcWjoZcumWuWucemkWWWkWiWmemWWZvmWldldldlcWWWWubnWuZmWWmZmeaYWXuZWul/rrg",
  "qWXnseixYXmucijgsXnseixYXmWvnrguZZimvsaZWXpZgqWWWuXseixYWZWZWvYXv/WWWyWuXmiiWWW+iWZvxv",
  "xvxvmWWWcXiecWyrgWaWyWfWipgL0aeXWaXWYWWYWeWmaWWYWeWmaWWWaWmXWeWWeXWYWmWWaWmXWeWWeXWYWW",
  "WWWWWWWWWWWWWWWWWWaWmXWWWWWWWWWWWWWWWWWWWWWWWWXWeaWeWWWWWWYXXWWWWWaYWaWWWWYWmXWWWWWWWe",
  "YWYWWXYWanWWXWWWWWWWWWWaeWWmaeYWWYYWWWWWWWmXWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWmeWmWWWWeYWaWWWWWWWWmaWaWWXXWWaeWWeWWWWWWWWWXYWWaXYWmWWWmmWWWWXWWW00aWmYW",
  "mWeWXWaWeYXWXWaWeYXWYYWeWmaYWaWmXWeaWYWeWmaYWaWmXWeaWWeXYWWYXfYXWaWWeYWeWmaYWWYYWYWWeY",
  "WYaWWaXfYWnWqbYmaWWWaeWXWmommWWYXWYWaeWXWfWoYmmWWWaXWXWWWnWYemWWqWWWWWWWWYoaaWeYaXWWXX",
  "aeWmfWmgWqeXWWWWWXWWWWnWWaYYYmmWWWWWWnWWaYYgYWWWWWWXYWWeaaqaWWWWeaWeWnWWaXaYegYWWWWWeY",
  "WYWWWmmWoaWWbWWWWWWWWWqnXWYWnWeWWWefYWaYemaW00XWWWWWWWWWeWWWWWWWeWWWWWWWWmWWWWWWXWWWWW",
  "WWWmWWWWWWXWWWWWWWWWauWaWWWWWWuWWWWmWWWWWWWaWWWWWaWWfmWeWWWWWWWWWWWWWmWWeWWWYWWWWWWWWm",
  "WWeWWWWWYWWdWWWcWcWWWWWWWimYXpXpXpXoWWWWeWmWeXuWWZXoWWWWWWWWeWWWWWWWWWYWWXWWWWYWWWWWWY",
  "WWXWWWWeWWWWWWaWWYWWWWmWWWWWWWWYWWXWWWWWWeWWyWWWWiWiWWWWWWWZaWmiuiuiuimWWWYWaWYWkWWWWu",
  "imWWWWW00j/p+/x++/l/y/t/lxz/y/t/lxz/xv/l+/tx/p+/z/lt/v/l+/tx/p+/z/lt//lzx//xzjxz/tl/lv",
  "/l+/tx//ux/x//lx/xt//tzjx+z+tqw/t///tl/z++u+///vy/v/tl/z/b+hu+////tz/z+r+z/vkl/+Z/////",
  "///uhpp/lvtz//zzpl+lj+dh+tlz/////z///+z//txxu+//////+z//txxZx//////zx//ltsdt////dp/d+z",
  "//tytvlZx/////lx/xzh++/+hp//m////////+Yyy/x+j/l///lix/pxklt/VYWiXWaXXWmWZWeWmaYWZWeWma",
  "YWacWmXWeaWiXWYWmeWcWmXWeaWiXWYWmeWWmYaWWaYoaYWemWmcWmXWeaWWdaWaWWmaWaeWWeYoaXYXehbWeW",
  "WWemWYXXdXWWWcZWcWemWYWwXqdXWWWWeYWYXgXYWcnmWXyWWWWWWWWdqiiWmceYWWYYimXmoXuqXemYWWWWWY",
  "WWWXYWWeaadXWWWWWWXYWWeaayaWWWWWWYaWWmefueWWWWuiWuXYWWeZecmyaWWWWWmaWaYqXXWXqiWWlWWWWW",
  "WWWXzZZWaXoWmWWWmpaWianmeW000F66789AB"]
@[expose] def ext_full_deduce_1uip_m6_hdr : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0),
   (("full_otfs_large", [i64, i32, i32], [.bool]), 328),
   (("full_otfs_bin", [i64, i32, i32], [.bool]), 312)]

@[expose] def hints : List x64Isa.Hints := [hint_full_analyze_lit, hint_full_analyze_rsn_m6_hdr,
    hint_full_clear_ana, hint_full_otfs_large, hint_full_otfs_bin, hint_full_otfs_subsume,
    hint_full_deduce_1uip_m6_hdr]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("m6_hdr_init", [i64], []), 0),
   (("full_wstack_defrag_m6", [i64], []), 136),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("full_unwatch_large", [i64, i32, i32], []), 24)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
