module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.r15, Reg64.r12, Reg64.r9, Reg64.rbx, Reg64.rbp, Reg64.r13, Reg64.r14,
  Reg64.rdx, Reg64.rsi, Reg64.rax, Reg64.rcx, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r13), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbp),
  (.gpr Reg64.r14), (.flag CondCode.nz), (.flag CondCode.nc), (.gpr Reg64.rbx),
  (.gpr Reg64.rax), (.flag CondCode.z), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.flag CondCode.c),
  (.gpr Reg64.r9), (.gpr Reg64.r12), (.gpr Reg64.r15), (.slot 0 .w64), (.slot 5 .w64),
  (.slot 3 .w64), (.slot 1 .w64), (.slot 4 .w64), (.slot 2 .w64), (.slot 8 .w64),
  (.slot 6 .w64), (.slot 7 .w64), (.flag CondCode.g), (.flag CondCode.ge)]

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
  "bD201112131415062708090A0808090B07091607066949491C2909070D392B0D190B0E0F0G0B0B0D2C0C0F",
  "0E0A090D5A090D0F0F0709090G07AB0E070D3B0D0607064E0E0D29091E0E0D29091E0E0D29091E0E0D290B",
  "0E070D4E0E0D0B0D290B0D3C0C0D2C4C0C0D2C4C0C0D2C4C0C0D2C1B0C070D39090D2C1B0D2D060706A109",
  "070D310D41010D090D3A090D0D090D2B090D161A0D29175A0D2B09110D0607390929092909290309071D39",
  "030DX60019001006G581A2E460C31860100260A2020004781C3G5E460A2U81C701007G581U8A2E460C31C7",
  "01007G581U8A2E460C31B701065Y5H60C3A2U8050000D81C3YAIY9JY6KG5E460Y8LY7MY5HA2U82B9D0201D",
  "81C3YAIY9JY6KG5E460Y8LY7MY5HA2U82B9D0201EYCBYAIY9JY6KG581E460C3Y5HY8LY7MA2U819E0105HC3",
  "81YFCZ2GYAIY9JY6KG5E460Y8LY7MY5HYUFA2U8YTF0HYWW0000HYTF81C3YFCZ2GYAIY9JY6KG5E460Y8LY7M",
  "Y5HYUFA2U81BH1100HYTF81C3YFCZ2GYAIY9JY6KG5E460Y8LY7MY5HYUFA2U81BH1106EC381A2Z2GYAIY9JY",
  "6KG5E460U8Y8LY7MY5H0E0000GZ2GYAIY9JY6KG581E460Y8LY7MY5HYUFC3YFCA2U81BG0100GC381YFCZ2GY",
  "AIY9JY6KG5E460Y8LY7MY5HYUFA2U81BG0104HC381YFCZ2GYAIY9JY6KG5E460Y8LY7MY5HYUFA2U8ZQB0H00",
  "01HC381YFCZ2GYAIY9JY6KG5E460Y8LY7MY5HYUFA2U8ZQB0H0001HC381YFCZ2GYAIY9JY6KG5E460Y8LY7MY",
  "5HYUFA2U8ZQB0H0001HC381YFCZ2GYAIY9JY6KG5E460Y8LY7MY5HYUFA2U8ZQB0H0006EC381A2Z2GYAIY9JY",
  "6KG5E460U8Y5HY8LY7M1BE0100EC381A2Z2GYAIY9JY6KG5E460U8Y5HY8LY7M1BE0103FC381A2Z2GYAIY9JY",
  "6KG5E460U8Y5HY8LY7MbEB1CF0101FC381A2Z2GYAIY9JY6KG5E460U8Y5HY8LY7MbEB1CF0101FC381A2Z2GY",
  "AIY9JY6KG5E460U8Y5HY8LY7MbEB1CF0101FC381A2Z2GYAIY9JY6KG5E460U8Y5HY8LY7MbEB1CF0103FC381",
  "A2Z2GYAIY9JY6KG5E460U8Y5HY8LY7McQB1CF01035A260C3U8Y5H0500005Y5H60C3A2U811501005Y5H60C3",
  "A2U811501063A260C31B301004A260C3U829B402083A260C3291302013A260C319301034A260C3f1119401",
  "03260A21320100260A21320100260A21320103YT230002330183503413223130uWXnnnmWWcWyWuYWXmWWkW",
  "ZWXmWgrguWWWXmiWWudZWyiZnmiWWcWZmWZWmuacXXmkWWWcWXgrhWWWWWlWWWWWZiWZfy+lmWWWWZXgL0mXYW",
  "WWWWemWoWmYenWXWeWeWWmXWWWWWWnYWaWeWYWWeWXWWaWXaWeWXWWeWYWWmWaWWWYWaWWWWWgWWnWWWWWXWWe",
  "WWWWWWXWWeeeW00eWnWWWWXaeWfWeXaemWoamamWeWqWWWWgenWYWbWXWWaWWmWYWWYWamWqWaWXWWeWYWYmXW",
  "YmWWWWXWmemYeXWWmWbWWWWWWqnWaaaW00eWmmmmmWWYWaWeWWWmWWYWXWWmYWWWeWWWWmaWmeZXWiaXmmaWWY",
  "WXmYXWWeWYWWmYWWWYWeWWXWWWWWXWWmWWXaWnWeaYmWWeWWWW00dd+y////ytd/j/lztkl+ho/o//d+Z////X",
  "ky/x/m/z//t/+//x//v/o/+Z/t/z//l/x/uiy/ul////y+dc/xdzh+Z/m/////+Y+fppt/V00066452671"]
@[expose] def ext_kissat_lucky_order : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky_scan : x64Isa.Hints := _decH #[
  "Z545291312111GD6190923030D460F2A090A090F090F030B1D391B0303171907090C260E01020E0E0E0C66",
  "0906091A2609092A99095A0A01070A1A3A061A0A11090A09030B1D39190B0303171C070C3602010E0E0E0E",
  "0F560C060C1A260C0C2A9B035A0A040DC001900100A48HLFJ5NBMDK85JG6H9014A0101B48HLFJ5NBMDK85J",
  "G6H90X240B0005C48XOFHLFJ5NBMDK85JG6H90X240C0003K48XOFHLFJ5NBMDK85JG6H90X24YIIYJOY43YKE",
  "YH2Y2BYG1YFP0K0002J48XOFHLFJ5NBMDK85JG6H90X24YIIYJOY43YKEYH2Y2BYG10J0001F48XOFHLFJ5NBM",
  "DK85JG6H90X24YIIYJOY430F0004B48HLFJ5NBMDK85JG6H90X2419B0108B48HLFJ5NBMDK85JG6H90X240B0",
  "003K48HLFJ5NBMDK85JG6H90X24aN9b8Ob9PaQ3bAEb7IaOBb61b520KYW0002J48HLFJ5NBMDK85JG6H90X24",
  "aN9b8Ob9PaQ3bAEb7IaOBb610JYW0001F48HLFJ5NBMDK85JG6H90X24aN9b8Ob9PaQ30FYW000P0204014308",
  "3890206AN834933831B32A32280B22A152292922B8922C3122A4K23730235302363S22C7M2286322B5XT22",
  "8322294K23530236302373X3228522285B2287322860XscjweucaWZwWXufWfvWWXWWWWmWWcuvtfZWumWliW",
  "ZWoXdaWWidmiX//wr90eWWWWWWWWWWWWmaeWWWWWWWWWWWWWWWWaWWWWWWWWYWnWWWWWWWWWWXWmaWWWWWW00a",
  "WWWqWWWWWYWWeYaWWYXYWWYWmWXfeXbYmWWWWWeWXWemWWaYaWWeWemeYWYWWWW00YWWWWWWWWWfWWeWWWWWWW",
  "WWWWWWWWeWWWWWWWWXaWWmWWWWWWWWmbWWWWW00Zp//+d/////x/llxt//xzx//v+//yilzru//////lzz/k//",
  "/txt//d/k/lx/x////V00096452671"]
@[expose] def ext_kissat_lucky_scan : List (SigEntry × Nat) :=
  [(("kissat_lucky_order", [i64], [i64]), 104),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_analyze_core", [i64], [i64]), 1352),
   (("kissat_decision_rate_update", [i64], []), 80),
   (("kissat_backtrack", [i64, i64], []), 216)]

@[expose] def hint_kissat_lucky_polar : x64Isa.Hints := _decH #[
  "a72F0910151C131813023D0202090D6E0E090D16091D36090D0209091902070708084G1A071A0707070G02",
  "07073232020D020D2Q0R020D120E0E020E020D072B020B040E04076D4609042A090B0B0B31013G0G0B070B",
  "070G0D4C16010D0B0B0D010D230B160B03010D140431013C0C030703070C0D4316010D0B0B0D010D220B1A",
  "0B02010D290909G00190010076F4HFO907JHMB52B470200A6F4HFO907JHMB5KIJ3DC3B41A0301DKILBM44H",
  "FO6F90B5J3DCN17JHM0D0002DLBM44HFO6F90B5KIJ3DCN17JHM19D0103DDCJ3LBM4N1907J6FKI4HFOB5HM1",
  "9D0100ELBM44HFO6F90B5KIJ3DCN17JHMXA90E000CE6F4HFO907JHMB5XM9KIJ3DCN1M4LB22EE0200GLBM46",
  "F4HFO907JHMB5XM9KIJ3DCN1Y0GXR83PN2GmW030896F4E4HFO907JH8HMB53329903002ZK3ZL2020001CZK3",
  "ZL26FZM94E4HFO907JH8HMB50C0002A6F4E4HFO907JH8HMB5ZM9232A0202DZL26FZM9907JH8HM4E4HFCFOB",
  "5ZU41GD0102DZL26FZM9907JH8HM4E4HFOB5ZU4aKG231D0209DbEG4E4HFO6F90B5ZM9bVC747JH8HM221D02",
  "0E04300030C23240236B1435833AYR61803783880231842348J2284022370437323862383F4230242T2296",
  "422C61XR51pWWWhWWWkkWWpWWWhWWWkkWiZuWeWWWWeWiWdWWWWaXlWWWWdWYX/WWWgr90XWWaWeWWaeWWXWWa",
  "WeWWaeWWWWWWgWWWYWXWWmWWWWWWWWWWWWmeWWWWXeWW00mWYeamXYaWWWmWYeamXYaWWWmaWXWmWnWWomfWWq",
  "YnegWWqWWeaamWeWaWW00XWXWcbWWWWWWXWXWcbWWWeWWWWWWWWWWZmZWWWWceWWmXWWavWWWWW00l/+jtvZo/",
  "zvt//+jtvZo/zvt//+/t/z+/+y/+e/b/+pwzlh/+p+lltsX/d/t//V00096452671"]
@[expose] def ext_kissat_lucky_polar : List (SigEntry × Nat) := []

@[expose] def hint_kissat_lucky : x64Isa.Hints := _decH #[
  "XS3626390D1A0A461A2A2A19101F1312D656032A090A0903090903021D31120303171107010B260C0E050G",
  "0C0C0B660106011A2601012A92035A0A041DB0019001011480100011480100041481910101148191010264",
  "8X9LX7JX1MX30X5F1460101748X9LX7JX1MX30X5FXO4070004748X9LX7JX1MX30X5FXO4070003G48X9LX7J",
  "X1MX30X5FXO4Y79Z1GZ2HYJ3Z3CZ05YH2YVEYUK0G0002F48X9LX7JX1MX30X5FXO4Y79Z1GZ2HYJ3Z3CZ05YH",
  "2YVE0F0001B48X9LX7JX1MX30X5FXO4Y79Z1GZ2HYJ30B000902040YF634833B32AK22829220312294L231C",
  "0230CS2201M22900XWmWWWWxZczaiZYWXzmWiYeaymWXm+X//wrWWWWYemWkXJ0YWWWWWWWWWWWWeYaWWWWWWW",
  "WWWaYWWWWWWWWefWWaYWa00XWWWgWWWWWXWWaXYWWWmemWXWXYXWYWWWWWaaamWYnWY40XWWWWWWWWWamWYWWW",
  "WWWWWYWWWWWWWWWWWWWWW00ly///Z/////z/ttzx//+/k//y/zxz/x////ltts//uz/xN00056452671"]
@[expose] def ext_kissat_lucky : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_lucky_polar", [i64], [i64]), 120),
   (("kissat_lucky_scan", [i64, .bool, .bool], [i64]), 1480)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_lucky_order, hint_kissat_lucky_scan,
    hint_kissat_lucky_polar, hint_kissat_lucky]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_analyze_core", [i64], [i64]), 1352),
   (("kissat_decision_rate_update", [i64], []), 80),
   (("kissat_backtrack", [i64, i64], []), 216)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
