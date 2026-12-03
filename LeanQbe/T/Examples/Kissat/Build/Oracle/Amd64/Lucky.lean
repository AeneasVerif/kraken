module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r15, Reg64.r12, Reg64.r9, Reg64.rdi, Reg64.rbx, Reg64.rbp, Reg64.r13, Reg64.r14,
  Reg64.rdx, Reg64.rsi, Reg64.rcx, Reg64.r8, Reg64.rax]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r13), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbp),
  (.gpr Reg64.r14), (.flag CondCode.nz), (.flag CondCode.nc), (.gpr Reg64.rbx),
  (.gpr Reg64.rax), (.flag CondCode.z), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.flag CondCode.c),
  (.gpr Reg64.r9), (.gpr Reg64.r12), (.gpr Reg64.r15), (.slot 0 .w64), (.slot 2 .w64),
  (.slot 3 .w64), (.slot 1 .w64), (.slot 5 .w64), (.slot 4 .w64), (.slot 16 .w64),
  (.slot 6 .w64), (.slot 7 .w64), (.slot 13 .w64), (.slot 14 .w64), (.slot 10 .w64),
  (.slot 9 .w64), (.slot 8 .w64), (.slot 12 .w64), (.slot 11 .w64), (.slot 15 .w64),
  (.flag CondCode.g), (.flag CondCode.ge)]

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

@[expose] def hint_kissat_lucky_order : x64Isa.Hints := _decH #[
  "b8201112131415062708090A0808090B070916076949491C2909070D392B0D190B0E0F0G0D2C0C0F0E0A09",
  "0D5A090D0F0F0709090G07AB0E070D3B0D06074E0E0D2B091E0E0D29091E0E0D29091E0E0D290B0E070D49",
  "090D0B0D2B0B0D3C0C0D2C4C0C0D2C4C0C0D2C4C0C0D2C1B0C070D39090D2C1B0D2D0607A109070D310D41",
  "010D090D3A090D0D090D2B090D161A0D29175A0D2109110D0607330929092909290309071D33030DX60019",
  "001006G581A2E460C31860100260A2020004781C3G560E4A2U81C701007G581U8A2E460C31C701007G581U",
  "8A2E460C31B701055Y4H60C3A2U8050000B81C3Y6IY7JY5KG560E4Y4HA2U82B9B0201B81C3Y6IY7JY5KG56",
  "0E4Y4HA2U82B9B0201C60G5Y9BY7JY5K81E4Y4HC3A2U8Y6I19C0105FC381YCCY6IYVGY7JY5KG560E4Y4HYR",
  "FA2U8YQF0FmW0000FYQF81C3YCCY6IYVGY7JY5KG560E4Y4HYRFA2U81BF1100FYQF81C3YCCY6IYVGY7JY5KG",
  "560E4Y4HYRFA2U81BF1105CC381A2YVGY7JY5KG560E4U8Y6IY4H0C0000EY6IYVGY7JY5KG58160E4Y4HYRFC",
  "3YCCA2U81BE0100EC381YCCY6IYVGY7JY5KG560E4Y4HYRFA2U81BE0102FC381YCCY6IYVGY7JY5KG560E4Y4",
  "HYRFA2U8ZMB0F0001FC381YCCY6IYVGY7JY5KG560E4Y4HYRFA2U8ZMB0F0001FC381YCCY6IYVGY7JY5KG560",
  "E4Y4HYRFA2U8ZMB0F0001FC381YCCY6IYVGY7JY5KG560E4Y4HYRFA2U8ZMB0F0006CC381A2YVGY7JY5KG560",
  "E4U8Y4HY6I1BC0100CC381A2YVGY7JY5KG560E4U8Y4HY6I1BC0102DC381A2YVGY7JY5KG560E4U8Y4HY6IbA",
  "B1CD0111DC381A2YVGY7JY5KG560E4U8Y4HY6IbAB1CD0111DC381A2YVGY7JY5KG560E4U8Y4HY6IbAB1CD01",
  "11DC381A2YVGY7JY5KG560E4U8Y4HY6IbAB1CD0113DC381A2YVGY7JY5KG560E4U8Y4HY6IcMB1CD01135A26",
  "0C3U8Y4H0500005Y4H60C3A2U811501005Y4H60C3A2U811501053A260C31B301004A260C3U829B402083A2",
  "60C3291302013A260C319301034A260C3eS11940103260A21320100260A21320100260A21320101YR83303",
  "21312303BbO6B6B6B6P6cC6H6464646D6cWWiiiiWWXmdWcWmWiWWZmWuWiWYrgsWWWZWuWXmkcXuudZWuWXmW",
  "yWWuacXXmeiZmWXmWgrguWWWWlWWWWWjmWjdpv+WWWWZXgL0aWemWWWWYaWamaWoaeWeYWYWWaWeWWWWXYaWeW",
  "mWaWWmWYWWeWfWYWWeWYWWmWaWXWWemXWWWWWgWWnWaWWWaWXWWWWWWXWWeeeW00YWaeWWWWfYWYeYWfYaWana",
  "XaWYWbWWWWanYWaWgWYWWeWXWWaWWmXaWbWXWWeWYWWmXaeWqWWWWXWmemYeXWYWWqWWWWWanWaaaW00YWaaaa",
  "aWWWmXWYWWWaWWWmWeWaWmWWYWWWXWeXWmcYWueZXWeWWmWiWmeWYWWmWaWmWWmYWWWeWWWWXWWmWWamYaXWmg",
  "WWeWWWW00Xv/td////bv/xlx/jxp/oytyt/v/m////ozv/t/X/x//l/z//t/+lyt/m/z//l/x/+/ytd+Z////y",
  "+dc/xdz/ul+Z/////o+fppt/V00046451670"]
@[expose] def ext_kissat_lucky_order : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky_scan : x64Isa.Hints := _decH #[
  "Z644231012111B0EC61C0C2C0C0D46012A020A02010C01020C1D3C120202171C070C012601010101010101",
  "660C060C1A260C0C2A9C025A0A01070A1A3A061A0A11020A0202091D3C11090202171C070C360E09090909",
  "0901560C060C1A260C0C2A9C025A0A030DC001900100B48HLFM5NBOD084JB6FKE9913B0101C48HLFM5NBOD",
  "084JB6FKE99X230C0005D48XOPHLFM5NBOD084JB6FKE99X230D2003L48XOPHLFM5NBOD084JB6FKE99X23YI",
  "QYJRY42YKSYHTY2UYGVYFX00L2002K48XOPHLFM5NBOD084JB6FKE99X23YIQYJRY42YKSYHTY2UYGV0K2001G",
  "48XOPHLFM5NBOD084JB6FKE99X23YIQYJRY420G2004C48HLFM5NBOD084JI6FKJ9KX2H12C0108C48HLFM5NB",
  "OD084JI6FKJ9KX2H0C0003L48HLFM5NBOD084JI6FKJ9KX2HaNUb8Rb9X1aQ2bAX0b7SaOTb6Qb5V0LaW0002K",
  "48HLFM5NBOD084JB6FKE99X23aNUb8Rb9X1aQ2bAX0b7SaOTb6Q0KaW0001G48HLFM5NBOD084JB6FKE99X23a",
  "NUb8Rb9X1aQ20GaW000XP04018043123G9O635934836AL22869228G423793238B02294142B729502288123",
  "889229742379023B9023C902399023D9023E9043A92978229AF22972229B342982BC32299222993229A722",
  "9E342972BD7832333231C30A0208C382322232C12A09208C2208C6208C382322232C12A0O22A4222356439",
  "C389C23DC023AC023EC023FC122A7743BC3C2B82322232C12A0222C8222AC082322232C12A0242992BD322",
  "9A2229A3229B7229F342982BE3832333231C30A4208C382322232C12A02ZQ6aE6XscjweucaWZwWXufWfvWW",
  "XWWWWmWWcuvtfZWumWliWZWoXdaWWidmiX//or90eWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWW00aWWWqWWWWWYWWeYaWWYXYWWYWmWXfeXbYmWWWWWeWXWemWWaYaWWeWemeYWYWWWW00",
  "YWWWWWWWWWfWWeWWWWWWWWWWWWWWWeWWWWWWWWXaWWmWWWWWWWWmbWWWWW00Zp//+d/////x/llxt//xzx//v+",
  "//yilzru//////lzz/k///txt//d/k/lx/x////V000H44516"]
@[expose] def ext_kissat_lucky_scan : List (SigEntry × Nat) :=
  [(("kissat_lucky_order", [i64], [i64]), 88),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_analyze_core", [i64], [i64]), 1304),
   (("kissat_decision_rate_update", [i64], []), 80),
   (("kissat_backtrack", [i64, i64], []), 216)]

@[expose] def hint_kissat_lucky_polar : x64Isa.Hints := _decH #[
  "a629081E131C101211043D0404090D6303090D16090D36130D361D090909140907070505431A071A070707",
  "030907073939090D090D2X20X3090D1903030903030D072F090F0905090736760B2A03030339093C0C0307",
  "03070C0D4316090D01010D090D2F01160103090D1B0B39093C0C030703070C0D4316090D01010D090D2501",
  "1A0103090D240DG00190010076K4GF09E78H2BI2FH70200A6K4GF09E78H2BIKLJ1DC3FHBA0301DKLLFMH4G",
  "F09EBI6KJ1DCNB78H20D0002DLFMH4GF09EBI6KKLJ1DCNB78H214D0103DLFMH4GF09EBI6KKLJ1DCNB78H21",
  "3D0100DLFMH6KJ1NBDC9E78KL4GF0BIH219D010EE6K4GF09E78H2BIXS4KLJ1DCNBMHLF295E0200GLFMH6K4",
  "GF09E78H2BIXS4KLJ1DCNBY6JY153OP9GmW034802F50020076K4GF09E78H2BI3F5470301AZRFZS56KZT44G",
  "F09E78H2BI0A000286K4GF09E78H2BIZT42F580202AZS56KZT49E78H24GF0BIa3B1FA0102BZS56KZT49E78",
  "H24GF0BIa3BaOC239B0209AbIF6K4GF09E78H2BIZT4c3C239A020D02003FA35532A31C130303741C130CYK",
  "233A761C036C37C0234CP22A60436A2A72237AB22C04230C0230CE22C21Y451YiWWXiWWXvuWYiWWXiWWXvu",
  "ZXyWaWWWWaWcWZmWWWYWtmWWWdWZmYX/WWWgr90YeaWWmXWWWnWWWaWWmXWWWnWWWeaWaWWWXWWmWeWWWWWWWW",
  "WWWWmeWaWWWWXeWW00aYWWfWoWaemWWYWWfWoWaemWWaYWWeeWemWfeamWgXeqbWWgWWeaaYamWeWaWW00aWaW",
  "uqWWWWWWaWaWuqWWaWWWWWWWWWWXuXmWWWZaWWeXWWmWavWWWWW00Z/pvs/akh/tc///vs/akh/tc///tx//ll",
  "/kl/alo//fzktr//f/dlptxsX/d/t//V00086451670"]
@[expose] def ext_kissat_lucky_polar : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky : x64Isa.Hints := _decH #[
  "XS3626390D1A0A461A2A2A1B11121913D656092A0C0A0C090C090C0E1D3E1C0909171C070C0E260E0E0E0E",
  "0E0E0E660C060C1A260C0C2A9C0C5A0A031DB0019001011480100011480100041481910101148191010264",
  "8X9LX7MX1BX31X521360101748X9LX7MX1BX31X52XO3070004748X9LX7MX1BX31X52XO3070003G48X9LX7M",
  "X1BX31X52XO3Y7OZ1VZ2QYJ9Z3TZ0UYHPYVX0YUS0Ga0002F48X9LX7MX1BX31X52XO3Y7OZ1VZ2QYJ9Z3TZ0U",
  "YHPYVX00Fa0001B48X9LX7MX1BX31X52XO3Y7OZ1VZ2QYJ90Ba000Q02043YF435A34CP236C32372022C4142",
  "262C5022B75237BA2362023A2023B202382023C2023D204392226822B9F22B62222A342B722B322B8222B8",
  "322B97222D342C622C7833332931830A482332922812A01b46XWmWWWWxZczaiZYWXzmWiYeaymWXm+X//wrW",
  "WWWYemWkXJ0YWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWefWWaYWa00XWWWgWWWWWXWWaXYWWWmemWXWXYXW",
  "YWWWWWaaamWYnWY40XWWWWWWWWWamWYWWWWWWWWYWWWWWWWWWWWWWWW00ly///Z/////z/ttzx//+/k//y/zxz",
  "/x////ltts//uz/xN000E14"]
@[expose] def ext_kissat_lucky : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_lucky_polar", [i64], [i64]), 120),
   (("kissat_lucky_scan", [i64, .bool, .bool], [i64]), 1480)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_lucky_order, hint_kissat_lucky_scan,
    hint_kissat_lucky_polar, hint_kissat_lucky]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_analyze_core", [i64], [i64]), 1304),
   (("kissat_decision_rate_update", [i64], []), 80),
   (("kissat_backtrack", [i64, i64], []), 216)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
