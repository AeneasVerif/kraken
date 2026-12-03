module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X8)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X20))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.slot 0 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 12 .w64),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.slot 8 .w64), (.slot 10 .w64), (.slot 11 .w64),
  (.slot 9 .w64), (.slot 6 .w64), (.slot 5 .w64), (.slot 7 .w64), (.slot 4 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.flag LeanQbe.T.Arm64.ArmCond.ge)]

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

@[expose] def _rLoc (cs : List Char) : Option (Loc armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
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

@[expose] def _rEntry (cs : List Char) : Entry armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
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

@[expose] def hint_kissat_lucky_order : armIsa.Hints := _decH #[
  "bP20111213141506170809070A0909070B0C07160C1B0B3D4D4D1D2E070C0F372B0F170G0H0B0E0F2I0I0E",
  "0D0A070F3B1A070F0E0E0C07070J0C1707770B0C0F370F060C1B0B1D0D0F270K1D0D0F2K0K1D0D0F2K0D1B",
  "0B0F2D070B0C0F4B0B0F070F27070F17070D0D0F2D4D0D0F2D4D0D0F2D4D0D0F2D1B070C0F37070F2D1B0F",
  "2F060C110171070C0F310F47070F010F2D0A010F0F010F2B010F16010A0F271C4B0A0F2107110F060C1707",
  "0103230323032301070C1F31010FX60010001006G581A2E460C31960100260A2020004781C3G560E4A2U91",
  "D701007G581U9A2E460C31D701007G581U9A2E460C317701055Y4G60C3A2U9050000B81C3Y6LY7MY5HG560",
  "E4Y4GA2U92K7B0201B81C3Y6LY7MY5HG560E4Y4GA2U92K7B0201C60G5Y9KY7MY5H81E4Y4GC3A2U9Y6L17C0",
  "105FC381YCIY6LYVJY7MY5HG560E4Y4GYREA2U9YQE0FmW0000FYQE81C3YCIY6LYVJY7MY5HG560E4Y4GYREA",
  "2U917F1100FYQE81C3YCIY6LYVJY7MY5HG560E4Y4GYREA2U91BF1105CC381A2YVJY7MY5HG560E4U9Y6LY4G",
  "0C0000EY6LYVJY7MY5HG58160E4Y4GYREC3YCIA2U917E0100EC381YCIY6LYVJY7MY5HG560E4Y4GYREA2U91",
  "7E0102GC381YCIY6LYVJY7MY5HG560E4Y4GYREA2U9ZM7ZOB0G0001GC381YCIY6LYVJY7MY5HG560E4Y4GYRE",
  "A2U9ZM7ZOB0G0001GC381YCIY6LYVJY7MY5HG560E4Y4GYREA2U9ZM7ZOB0G0001FC381YCIY6LYVJY7MY5HG5",
  "60E4Y4GYREA2U9ZM70F0006CC381A2YVJY7MY5HG560E4U9Y4GY6L1BC0100CC381A2YVJY7MY5HG560E4U9Y4",
  "GY6L1BC0102EC381A2YVJY7MY5HG560E4U9Y4GY6LbABbC71DE0111EC381A2YVJY7MY5HG560E4U9Y4GY6LbA",
  "BbC71DE0111EC381A2YVJY7MY5HG560E4U9Y4GY6LbABbC71DE0111EC381A2YVJY7MY5HG560E4U9Y4GY6LbA",
  "BbC71DE0113DC381A2YVJY7MY5HG560E4U9Y4GY6LcMB1DD01135A260C3U9Y4G0500005Y4G60C3A2U911501",
  "005Y4G60C3A2U917501053A260C31B301004A260C3U921B402083A260C3271302013A260C317301034A260",
  "C3eS11740103260A21120100260A21120100260A2112010402001YQ4312303X62201ZS2200BbO6B6B6B6P6",
  "cC6H6464646D6cWWiiiWWWXmZWcWWWiWWXmWuWiWYrgmWWWZWuWXmkcXuudZWWWXmWyWWuacXXmeiYWWXmWgrg",
  "WWWWWhWWWWWjmWjdpvuWWWWXXgL0aWemWWWWYaWamaWoaeWeYWYWWaWeWWWWXYaWeWmWaWWmWYWWeWfWYWWeWY",
  "WWmWaWXWWemXWWWWWgWWnWaWWWaWXWWWWWWXWWeeeW00YWaeWWWWfYWYeYWfYaWanaXaWYWbWWWWanYWaWgWYW",
  "WeWXWWaWWmXaWbWXWWeWYWWmXaeWqWWWWXWmemYeXWYWWqWWWWWanWaaaW00YWaaaaaWWWmXWYWWWaWWWmWeWa",
  "WmWWYWWWXWeXWmcYWueZXWeWWmWiWmeWYWWmWaWmWWmYWWWeWWWWXWWmWWamYaXWmgWWeWWWW00Xv/td////bv",
  "/xlx/jxp/oytyt/v/m////ozv/t/X/x//l/z//t/+lyt/m/z//l/x/+/ytd+Z////y+dc/xdz/ul+Z/////o+f",
  "pnt/V00020"]
@[expose] def ext_kissat_lucky_order : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky_scan : armIsa.Hints := _decH #[
  "a04N2K11141E1B09C6130323030F2D160D03030A030A030D03030D0I050F351I0D0D050C050J0C052J060H",
  "0J0G02020J024516050605050A2605052A3I0I0I0I2I0D2D0D1A0A020C0A030A3A061A0A120D0A0D0D050I",
  "0F3I1I050D0D0J0C0J0G0C0J2G0602000H01070G4316030603030A2603032A33030303230323031A0A070F",
  "C001000100B4OHEF45PBKD18NJB6QK99017B0101C4OHEF45PBKD18NJB6QK990X270C0005E4OXO3XORHEF45",
  "PBKD18NJB6QK990X270E6003M4OXO3XORHEF45PBKD18NJB6QK990X27YISYJTY4DYKJYHGY2IYGUYFH0MmWW6",
  "002L4OXO3XORHEF45PBKD18NJB6QK990X27YISYJTY4DYKJYHGY2IYGU0LmWW6001H4OXO3XORHEF45PBKD18N",
  "JB6QK990X27YISYJTY4D0H6004C4OHVFX05PBX1DX28NJX36QKX49MX2L13C0108C4OHEF45PBX1DX28NJX36Q",
  "KX49MX2L0C0003L4OHEF45PBX1DX28NJX36QKX49MX2LaNIb8Sb9TaQDbAGb7HaO5b6Ub520LeaW0002K4OHEF",
  "45PBKD18NJB6QK990X27aNIb8Sb9TaQDbAGb7HaO5b6U0KeaW0001G4OHEF45PBKD18NJB6QK990X27aNIb8Sb",
  "9TaQD0GaW000U04045061123C7XO227C02388X023A702399123B7U2279I227B3227A7G36235A37B3453233",
  "3C311300020D13G2262A52B72542322C32112009208122081620813G2262A52B72542322C3211200O22A51",
  "228802226X063B03A5391BC2B72542322C32112006C2B72542322C321120022279I227B3227A3C37B34532",
  "333C3113003436235A020813G2262A52B72542322C32112002ZQ6aE6ccWgeucWWYxWWuWWfuWWXWWWWWWWWu",
  "uXfZWuWWhiWXmWXdWWWWbmiX//or90eWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWW00aWWWqWWWWWYWWeYaWWYXYWWYWmWXfeXbYmWWWWWeWXWemWWaYaWWeWemeYWYWWWW00YWWWWWWWWW",
  "fWWeWeWWWWWWWWWWWWWeWWWWWWWWXaWWmWmWWWWWWmbWWWWW00Zp//+d/////x/llxt//xzx//u+//yilzru//",
  "////lzz/k///txt//Z/k/lx/x////V000D36E4"]
@[expose] def ext_kissat_lucky_scan : List (SigEntry × Nat) :=
  [(("kissat_lucky_order", [i64], [i64]), 32),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_analyze_core", [i64], [i64]), 1152),
   (("kissat_decision_rate_update", [i64], []), 64),
   (("kissat_backtrack", [i64, i64], []), 144)]

@[expose] def hint_kissat_lucky_polar : armIsa.Hints := _decH #[
  "aF2J0D141G1B1I17130N3X50202010X52K3202020X516020F2106110F22061F0202021201080C0O0O0K3H1",
  "A0C1A0C0C0C0H01080C0O61010F0O0F2X60X70O0F1A01010K010O0F0C2E010E0501050C3652160K02020A0",
  "1013202023B0B010801080B0F4E16020F03030F020F130103160301020F1K3202023B0B010801080B0F451",
  "6020F03030F020F1301031A0301020F290FG00100010076J40FI947DH7BG2E570200A6J40FI947DH7BGKNJ",
  "3DB3E59Aa0301DKNLEM540FI94BG6JJ3DBN97DH70D1002DLEM540FI94BG6JKNJ3DBN97DH712Da0113DLEM5",
  "40FI94BG6JKNJ3DBN97DH711Da0100DLEM56JJ3N9DB947DKN40FIBGH712De010EE6J40FI947DH7BGXS2KNJ",
  "3DBN9M5LE2MX3Ee0200HLEM56J40FI947DH7BGXS2KNJ3DBN9Y6HYJKYJL3MX3OHnW034802E50020076J40FI",
  "947DH7BG3E5970301AZREZS56JZT940FI947DH7BG0A000286J40FI947DH7BGZT92E580202AZS56JZT9947D",
  "H740FIBGa3K1EA0102BZS56JZT9947DH740FIBGa3KaOB212B0209AbIE6J40FI947DH7BGZT9c3B212A0207Z",
  "M8306150315325P2251043152B2523250232542251222521Y451YaWWXiWWXuyWYaWWXiWWXuyWXiWaWWWWaW",
  "cWZmWWWYWtWWWWZWXmYXxWWWgr90YeaWWmXWWWnWWWaWWmXWWWnWWWeaWaWWWXWWmWeWWWWWWWWWWWWmeWaWWW",
  "WXeWW00aYWWfWoWaemWWYWWfWoWaemWWaYWWeeWemWfeamWgXeqbWWgWWeaaYamWeWaWW00aWaWuqWWWWWWaWa",
  "WuqWWaWWWWWWWWWWXmXmWWWZaWWeXWWmWavWWWWW00Z/pvs/akh/tc///vs/akh/tc///tx//ll/kilalo//fz",
  "ktr//f/dlptxsXxd/t//V000326E"]
@[expose] def ext_kissat_lucky_polar : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky : armIsa.Hints := _decH #[
  "YF2006100610120X51A0A461A2A2A1B1311191DC00630160007070A070A0700070700040E0F3E1400000E0",
  "C0E0K0C0E2K06050J0I0G0K0K0H4E160E060E0E0A260E0E2A34040404240020001A0A02000X5B001000101",
  "14O01000114O01000414O101010114O101010264OX9DX79X1BX33X51126010174OX9DX79X1BX33X51XO207",
  "000474OX9DX79X1BX33X51XO2070003G4OX9DX79X1BX33X51XO2Y77Z1GZ2VYJ0Z3KZ0IYH4YVJYU50Gea000",
  "2F4OX9DX79X1BX33X51XO2Y77Z1GZ2VYJ0Z3KZ0IYH4YVJ0Fea0001B4OX9DX79X1BX33X51XO2Y77Z1GZ2VYJ",
  "00Ba000502061a7236BXJ2226BC35D34C3333283153074C2D52C42332822512701b46XWWWWWWZZWbaiZWWX",
  "jmWcWWayWWWWsW//wrWWWWYemWgWH0YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWefWWaYWa00XWWWgWWWWW",
  "XWWaXYWWWmemWXWXYXWYWWWWWaaamWYnWY40XWWWWWWWWWamWYWYWWWWWWYWWWWWWWWWWWWWWW00lyl//Z////",
  "/z/ttzx//+/k//ylzxz/x////ltts//uz/xN000716"]
@[expose] def ext_kissat_lucky : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_lucky_polar", [i64], [i64]), 48),
   (("kissat_lucky_scan", [i64, .bool, .bool], [i64]), 1296)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_lucky_order, hint_kissat_lucky_scan,
    hint_kissat_lucky_polar, hint_kissat_lucky]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_analyze_core", [i64], [i64]), 1152),
   (("kissat_decision_rate_update", [i64], []), 64),
   (("kissat_backtrack", [i64, i64], []), 144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
