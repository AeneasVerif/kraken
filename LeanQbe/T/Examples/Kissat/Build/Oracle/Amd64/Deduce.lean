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
  "ZT3517120A01260C0C033D060D0106170E0E041F111A1G3232020206220207142315032H04100617040730",
  "8080805200040630520607060H020H45272702040E05010E21060131060102060H0HC2330G0A0E0F1H0202",
  "142A050627010625010600166502144106210601060A13111C1D2H02022421050637251816751214G00120",
  "01054ND496IIC0450014IC49ND6I2HE4C211849ICJBVEX41X6AND6I138c4100A49ICJBVEX41X6AND6IX2FX",
  "8G2H0Ac4200B49ICJBVEX41X6AND6IX2FX8GXB01HBc41067Y83IC49ND6IJBVE07XO0009Y8349ICJBVEX41X",
  "6AND6I129i81009Y8349ICJBVEX41X6AND6I129i81085ND496IICa4H05L0016ND496IICa4Ha5E06L0016ND",
  "496IICa4HaF206L0035ND49686IIC115D107AND49686IICbF1bK3bNEbQHc1A0AoD00601200105549d7AdDC",
  "dIHdQ105I00412314J2320aV2305022500dZiqkjneidWvnrgWWWiWxacjnWXmXminWy//mWWkWiWuccWWWlsW",
  "X+z+z+z+uWWWZWsaZWkgrWYWkXn40eaWeWWWWaXWYWWWWWWWWWeYWYWWWmmWoaWWaWWWWWWWWWWnWWYWnWeWWW",
  "eeWWWW00XXWWYWmmgYWWWWaYWaWemWYWoXabXWWWWWWaXWXWWWeeWfYWWYmWWWWWWWWgemmXWemaWWWaanWYW9",
  "0aWWWmWWWWeWWWWWWWWXWWWmWWWWWaWWkWWWWWcWcWWWWWWWXoWeciciciceWWWXWYWXWdWWWWiceW00X///zz",
  "//x++/Zx////pv/p/k//x+hytnz//////tz/z+r/ll/bv//ul////////Xkklz/c/t///tsj/v/D000366789A", "B"]
@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reset_analyzed : x64Isa.Hints := _decH #[
  "D23181A27020206243101061216400000001463AA8849040001463AA88491240101563AA8849K20500000a",
  "ecXaWcL0mYWWXWm00eXWYWme00YWWWW00ldz/x+/lV00000"]
@[expose] def ext_kissat_reset_analyzed : List (SigEntry × Nat) := []

@[expose] def hint_kissat_large_on_the_fly_strengthen : x64Isa.Hints := _decH #[
  "b04E1D0F323105074C01010432024703042030004703041206160H0H04303A003006030802062222062702",
  "12061A021101041119071609030619090306391329093000090709045A0100043545011204020501045109",
  "2442380232070A36090100330629471302570407113101514101514101514101520104061D3D0D52060204",
  "09000925090C0C37020A31091211150A38083202040208044305020303020439P00120010066J4GAD8EBF5",
  "F1I6X111286J4GQCAD5FMI8EBF138XL11096J4GQCAD5FMI8EBFS12329XL212A6J4GQCAD5FMI8EBFS1XB213",
  "AXL11494GXVHAD6J8EBFQC5FMI189k810094GQCADXVH5FMI6J8EBF32389ZI302A4GXVHAD6J8EBFQC5FMIYJ",
  "80Ak8001A4GXVHAD6J8EBFQC5FMIYJ80Ak80029XVHAD6J4G8EBFQC5FMI09k400014G010001BXVHAD6J4G8E",
  "BFQC5FMIYJ8Z2A0BXk4002EXVHAD6J4G8EBFQC5FMIZ32Z2AYJ8ZBKZ910EXk4000EXVHAD6J4G8EBFQC5FMIZ",
  "32Z2AYJ8ZBKZ910EXk4006IXVHAD6J4G8EBFQC5FMIa69ZQLZ32a4MZS3Z2AYJ8ZBKZ910Iqk40078MI5F4G8E",
  "BFXVHQC6J20A8c32009XVHAD6J4G8EBFQCMI5F430919k4401AXVHAD6J4G8EBFQCMI5FbE33091Ak43028MI5",
  "F4G8EBFXVHcBAQC198a3111BcC98EBFQCXVHcA0cJ3cBAMI5F4G12Bu9100BcC98EBFQCXVHcA0cJ3cBAMI5F4",
  "G12Bu91077MI5F4G8EBFXVHcBA0730015MI5F4G8EBF05300114G01000254GfO1fK9g885F125K10J040AC09",
  "5D23042231112313YM232402242L2345V2335422230235232254B2243O2243B2224B2243A221102240XC22",
  "40a822410YkdWWkWWyybedWdWaWWZyyWX+ldvy/dpyyWW/atWWZmkkWXWWzmWWmZuyWXxWXvrmWeWWYmmmmcZe",
  "WkkWWWWldWdpmdWZt50aWWWeWWmWWYWWmXXWWWaWWWWWWWWWWWWaWWWXWWYWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "eWaWmmXWWWWWmXWWWWWaWWWW00YXWaaWWeWWXWWeWmmWWYmWWWWWWWWWWYoWXWWmWXWWYWWWWYaYWaXWmWWamW",
  "WWaWmmeaWYWeeWmWWYaeemWXWWYWXeW00ZWmcWWigWWZmZuWeWWikWecdmu+ZZuikWWZWZWWXucdWWWWinWWWW",
  "uaeWvYaumWWWWWWYWXWWaWWcdWmWWZZmXnmpWXo00X///vz/tt//l//z//l+kl//ul//////////uh/z/+kZr/",
  "/x////vtx/tz+l//ol///t++/lt/v/ld+f//xtdc//zl/x/yl/V000666789AB"]
@[expose] def ext_kissat_large_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_binary_on_the_fly_strengthen : x64Isa.Hints := _decH #[
  "aM4G180D33000007293A070947051206250511130F5E420408000832023909090631170206010502062222",
  "06270212061101080812020412190716090306190903061309290910000907090721020004350212070205",
  "020722093202041213071601090611010906190C21011000010703072102300435021207020503072201AC",
  "2A3A09110642020C06170C1637020601020201011202O0012001004BD4H5D8G2CA4420084HA86CH0F3BD5D",
  "8G2128YK20194HA86CH0F3BD5D8GK2119YK10684HXJEXDF8GBD5DX6AX5C128X0100B4HXJEXDF8GBD5DX6AX",
  "5CY79XR0XC312BX010564HXJEXDF8GBD5D06X000184HBD5D8GXJEX6AXDFX5C08400184HBD5D8GXJEX6AXDF",
  "X5C08400284HXJEXDF8GBD5DZ78X6A08Z000014H010001A4HXJEXDF8GBD5DZ78X6AX5CZ510Ap0002C4HBD5",
  "D8GXJEZ78X6AXDFZ51X5CZFBZD20Cf4000C4HBD5D8GXJEZ78X6AXDFZ51X5CZFBZD20Cf4006G4HBD5D8GXJE",
  "Z78X6Aa59ZS3XDFa3KZ51ZTLX5CZFBZD20GZX400664HXJEXDF8GBD5D06X000014H01000184HXJEXDF8GBD5",
  "DX6AZ7808b0002A4HXJEXDF8GBD5DZ78X6Ab83b620AZ0000A4HXJEXDF8GBD5DZ78X6Ab83b620AZ0006E4HX",
  "JEXDF8GBD5DbU1bL9bSBZ78bMCX6Ab83b620Ev000654HXJEXDF8GBD12501037dD9dF14HXJEXDF8GBD12701",
  "0074HXJEXDF8GBDdS2dF107000I0607408C065ZG230C022C0N23250431430C242412C0F431430C242412C0",
  "52335323423225252253D2223G2222522135431430C242412C0XE23221iC51Xwrk+WWWyWednZpXaymdWuWW",
  "eZmdWiWauWXWWWgYeWcWWYWyWXmWpWWaWWXeeYYWujWWWbmZpmllomWWdmkWd50YXXWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWXWWWWWWWWWWWWWWWWWWWWaWWmYYWXWaWWWWWWWWWaamYWWW00XWmoWaWWWWWWWWXYXWaYWWWoWWWmY",
  "YXWmWWWemeXWmWYeWWYWeeaYWWeXXWWoYeXWWWWWWbYYeXWYW00YmYWaWWmmXnWWWWWWemWWWnWWaemeWWWWWW",
  "eWWYaWWWaeWnYXWWWWWWXWWaWWmWWWWmfneYXWWWWXmdWn00X//////vz++udt////////yxz/tv//+f//+/xx",
  "z+////c/lz+l/vd//x/lltx//dzy/+fvlz//v///rvxlz/x/V000566789AB"]
@[expose] def ext_kissat_binary_on_the_fly_strengthen : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_on_the_fly_subsume : x64Isa.Hints := _decH #[
  "V570512281700100031010017110701311701120702410701311709080601085000000030000001449C25A",
  "830440031490100014C25AF8830460000hmXZmYXkWamymsG0XXWWeWWmaWXWWWWW00mmWaWWeYWWnWWXW50Xm",
  "WWWWWcWWYiWY00Z/+c//t//lx/+z//z/L00000"]
@[expose] def ext_kissat_on_the_fly_subsume : List (SigEntry × Nat) := []

@[expose] def hint_kissat_deduce_first_uip_clause : x64Isa.Hints := _decH #[
  "lR85120124020517110208060C0C0A3D060D0806170E0E041F11181G3232020206220207142A150A2H0413",
  "06170407338383835203040633520607060H020H45272702040E05010E21060131060102060H0H723A0308",
  "0F0G1H02021428050627010625010603166502144106210601060218131H1C2A0101242305060725081665",
  "01148113181H1C2A020224280506072503166502148113181H1C2A02022428050627250316650214720805",
  "111A13101H1C2D12D50D2C0H010427073507080511030517020F01160F0F0E3E060E010617020104020103",
  "022230000006200007142215022G041806170407388888885208040638520607060G020G35171702040005",
  "010021060131060102060G0G123200080A031G03031428050627010625010600166508144106210601060G",
  "00010E0F18020214210506072500166502146H0207022407060715070F0G051701051607050228170A1A0A",
  "33030A171807082817081207024A070A2A170308060A080203080A07020206243101061216170257110701",
  "110701051607052117081808320208171207021207020203080A0702020624310106121603080A17020206",
  "2431010612160C03080A1702020624310106121603080A17020206243101061216150203180A0702020624",
  "310106121603180A1702020624310106121613181A1715020202062431010612161502Y600120010014910",
  "10107349X2DTC0320013TC49X2D2HE34211749TCUIXAEXF1XH8X2D1A7Y4100949TCUIXAEXF1XH8XDFXJGX2",
  "D2H39e4200A49TCUIXAEXF1XH8XDFXJGX2DXM31HAe41066YJATC49X2DUIXAE06O0008YJA49TCUIXAEXF1XH",
  "8X2D128a81008YJA49TCUIXAEXF1XH8X2D128a8108449X2DTCaFH04A001549X2DTCaFHaGE05A001549X2DT",
  "CaFHaQ205A003349X2DTC1132107849X2DTCbL1bQAbTFc0Hc7808aI00B549dD2dJHdOAe0305I0031490100",
  "05549eS1f2Hf7AfF805G008549gB1gHHgMAgU805G003249hQ0020002249i7N1C20100C49i7Ni3Oi1PiCQhV",
  "1hVLi9Ci9Bi50i5IhRR3823C0307D49jGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR0DYW2000149010005G4",
  "9k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR0GmWM001GjRF49k0Ej1HjGKiTDjHSi7Ni3Oi1PiC",
  "QhVLi9Bi5Ij0ChRR2G0GmWS211K49jRFjSTk8UkB1kC3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR",
  "10KeWk4100N49jRFjSTk8UkB1kC3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRkAVkD2kDM2G8NeWk",
  "4200O49jRFjSTk8UkB1kC3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRkAVkD2kDMkF81GOeWk4106",
  "JlC0jRF49k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRjSTk8U0JbWXO000LlC049jRFjSTk8UkB1kC",
  "3k0Ej1HjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR12LmWy8100LlC049jRFjSTk8UkB1kC3k0Ej1HjGKiTD",
  "jHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR12LmWy8108H49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0Ch",
  "RRn8G0HYmWM001I49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRn8Gn900IYmWM001I49k0Ej1H",
  "jRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRn8GnG20IYmWM003G49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiC",
  "QhVLi9Bi5Ij0ChRR11GmWM107L49k0Ej1HjRFjGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRo51oA2oDVoGGo",
  "N80LXamWM00BH49jGKiTDjHSi7Ni3Oi1PiCQhVLi9Bi5Ij0ChRRpTGq0Eq38qA10HYgW2003E49jGKr4HiTDjH",
  "Si7Ni3Oi1PiCQhVLi9Bi5Ij0ChRR12EaW210A149010006349rS2rM1030002149010001449rS2rM1rV80480",
  "034tE3tGAtF84912401014tE3tGAtF8490400025tE3tGAtF849tO2050004649u42rIGrHFhRRjHS06000314",
  "90100084vI3vKAvJ84912401014vI3vKAvJ8490400025vI3vKAvJ849vS20500024w63w8Aw784912401014w",
  "63w8Aw78490400025w63w8Aw7849wH20500024wS3wUAwT84912401014wS3wUAwT8490400025wS3wUAwT849",
  "x720500024xH3xJAxI84912401014xH3xJAxI8490400025xH3xJAxI849xS20500034y93yCAyB8491240101",
  "4y93yCAyB8490400025y93yCAyB849yK20500024yU3z1Az084912401014yU3z1Az08490400025yU3z1Az08",
  "49zA2050002249hQ00200005zL3zPAzN849hQ012501025zL3zPAzN849hQ00500026zL3zPAzN849hQ0+5206",
  "000X3XE231CaR230502250h723E1UE3883273D63123C037C333C2213842C7298A224C343A0343F43BB2447",
  "221B523934236102351C2216ZP430535204250225XF2350O236CD22C5F22C6ZJ22C4923053225002250022",
  "50022C45221EZT2305322500225002250522C4L223EcF221D0mYaZXaWebgWnWuamWoWnWuamWaWXYXmfWXWY",
  "aZWoWYWXYXmfWXWYaZWoWWWWYWfXvXiWmWeXduWXYXmfWWWWWXiWpmYXiWoZoYuWmWWWYWWeWWijoZcumiWcem",
  "WWWcWjoZcumWuWucemkWWWkWiWmemWWZzmWltltltlsWWWWubnWuZmWWmZmeaYWXuZWul/rrgqWXnseixYXmuc",
  "ijgsXnseixYXmWvnrguZZimvsaZWXpZgqWWWuXseixYWZWZWvYXv/WWWyWuXmiiWWW/iWZzxzxzxzmWWWcXiec",
  "WyrgWaWyWfWipgL0aeXWaXWYWWYWeWmaWWYWeWmaWWWaWmXWeWWeXWYWmWWaWmXWeWWeXWYWWWWWWWWWWWWWWW",
  "WWWWWaWmXWWWWWWWWWWWWWWWWWWWWWWWWXWeaWeWWWWWWYXXWWWWWaYWaWWWWYWmXWWWWWWWeYWYWWXYWanWWX",
  "WWWWWWWWWWaeWWmaeYWWYYWWWWWWWmXWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "meWmWWWWeYWaWWWWWWWWmaWaWWXXWWaeWWeWWWWWWWWWXYWWaXYWmWWWmmWWWWXWWW00aWmYWmWeWXWaWeYXWX",
  "WaWeYXWYYWeWmaYWaWmXWeaWYWeWmaYWaWmXWeaWWeXYWWYXfYXWaWWeYWeWmaYWWYYWYWWeYWYaWWaXfYWnWq",
  "bYmaWWWaeWXWmommWWYXWYWaeWXWfWoYmmWWWaXWXWWWnWYemWWqWWWWWWWWYoaaWeYaXWWXXaeWmfWmgWqeXW",
  "WWWWXWWWWnWWaYYYmmWWWWWWnWWaYYgYWWWWWWXYWWeaaqaWWWWeaWeWnWWaXaYegYWWWWWeYWYWWWmmWoaWWb",
  "WWWWWWWWWqnXWYWnWeWWWefYWaYemaW00XWWWWWWWWWeWWWWWWWeWWWWWWWWmWWWWWWXWWWWWWWWmWWWWWWXWW",
  "WWWWWWWauWaWWWWWWuWWWWmWWWWWWWaWWWWWaWWfmWeWWWWWWWWWWWWWmWWeWWWYWWWWWWWWmWWeWWWWWYWWdW",
  "WWcWcWWWWWWWimYXpXpXpXoWWWWeWmWeXuWWZXoWWWWWWWWeWWWWWWWWWYWWXWWWWYWWWWWWYWWXWWWWeWWWWW",
  "WaWWYWWWWmWWWWWWWWYWWXWWWWWWeWWyWWWWiWiWWWWWWWZaWmiuiuiuimWWWYWaWYWkWWWWuimWWWWW00j/p+",
  "/x++/l/y/t/lxz/y/t/lxz/xv/l+/tx/p+/z/lt/v/l+/tx/p+/z/lt//lzx//xzjxz/tl/lv/l+/tx//ux/x/",
  "/lx/xt//tzjx+z+tqw/t///tl/z++u+///vy/v/tl/z/b+hu+////tz/z+r+z/vkl/+Z////////uhpp/lvtz/",
  "/zzpl+lj+dh+tlz/////z///+z//txxu+//////+z//txxZx//////zx//ltsdt////dp/d+z//tytvlZx////",
  "/lx/xzh++/+hp//m////////+Yyy/x+j/l///lix/pxklt/V000F66789AB"]
@[expose] def ext_kissat_deduce_first_uip_clause : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 328),
   (("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), 312)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_analyze_literal,
    hint_kissat_analyze_reason, hint_kissat_reset_analyzed,
    hint_kissat_large_on_the_fly_strengthen, hint_kissat_binary_on_the_fly_strengthen,
    hint_kissat_on_the_fly_subsume, hint_kissat_deduce_first_uip_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
