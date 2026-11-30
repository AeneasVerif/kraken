module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rax, Reg64.rsi, Reg64.rdi, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14,
  Reg64.r15, Reg64.r9, Reg64.r8, Reg64.rcx, Reg64.rdx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.rax), (.gpr Reg64.rdx),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rcx), (.flag CondCode.c),
  (.gpr Reg64.r8), (.gpr Reg64.rbx), (.gpr Reg64.r12), (.gpr Reg64.rdi), (.gpr Reg64.r9),
  (.gpr Reg64.r13), (.gpr Reg64.rbp), (.gpr Reg64.r14), (.gpr Reg64.r15), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 7 .w64), (.slot 11 .w64),
  (.slot 8 .w64), (.slot 5 .w64), (.slot 6 .w64), (.slot 10 .w64), (.slot 0 .w64),
  (.slot 9 .w64), (.slot 15 .w64), (.slot 14 .w64), (.slot 16 .w64), (.slot 17 .w64),
  (.slot 19 .w64), (.slot 12 .w64)]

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

@[expose] def hint_kissat_minimize_mark : x64Isa.Hints := _decH #[
  "9500112331405160728200000002390C2G30340000ZvsoaYz30XWW00mqW80YWWWW00Z///++t/F00000"]
@[expose] def ext_kissat_minimize_mark : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_deduced_clause : x64Isa.Hints := _decH #[
  "bQ291A0707161807131212022B50100020070B070C02072C0D0C0E020501020100000401A20B010732070A",
  "0A02013C0C0C2C8C0C0C2C8C0C0C2C8C0C0C2C5B0C01073C0C0C2C5B07044D0C0D0B0A07013E0E0B2B3A0A",
  "0C0C5E0E0B2B3A0A0C0C5E0E0B2B3A0A0C0C5E0E0B2B3A0A0C0C200B01173E0E0B2B3A0A0C0C2007170017",
  "0D070D00070037072F0F0B5G0G0C2C012B0C0F090E0A076C090B07176C0E0B07070B014B4B4B4B020B0107",
  "4B02073A0A022C110B230300374E07S000000036H38A696HE8C62BC602006H38A696HE8C63BC2603026H3E",
  "8C6696HXII060002AXHE696HE8H3XIIXO0C68AXFD0A0000AXIIH38AXFDXHEXO0696HE8C612A0100AXIIH38",
  "AXFDXHEXO0696HE8C612A01059XIIXHEXO0696HC6YG2E8H30900009XHE696HYG2E8H3XIIXO0C61B901009X",
  "HE696HYG2E8H3XIIXO0C61B901047696HC6YG2E8H3XII0700009XIIXHEXO0696HC6YG2E8H32AB902026696",
  "HC6YG2E8H310601006696HC6YG2E8H310601006696HC6YG2E8H310601046H3E8C6696HXII12601018H3E8C",
  "6696HeDJeBKXII1280101AH3E8C6eL0eIDeE26HeDJeBKXII39EAA0300DeM9eOAeNEeL0eIDH3C6eE26HeDJe",
  "BKXIIE80D0002AeNEeE2eL06HeDJeBKXIIH3C6E81BA0100BeNEeL0eIDH3C6eE26HeDJeBKXIIE829BB02029",
  "eE2eL06HeDJeBKXIIC6H3E80900009eE2eL06HeDJeBKXIIH3C6E82EB902028eL06HeDJeBKXIIC6H3E81280",
  "1008eL06HeDJeBKXIIC6H3E812801054C6E8696H1E401007C6E8hLC696HhDEhGA127Y41007E8C6696HhDEh",
  "GAhM207X000822310XI2341eO43323213222222233Y62201X22201A22012hI51051ZcdZWiiWdWWldpvuWWZ",
  "uWXyWWvn+cWWWWWcXxZWWiZsdiZsdiZsdiZscWWZWW/iiWZznxznxznxznmWXmWgrguWWWWWWusigne50XWWmW",
  "aWWWWWWWWWWWWaWWYWWWWWWWWoWYYYWWWWaeWWWWWWWWWWWWWWWWWmWWeWWWeWWWWWWWWWWWWWWmXWWWWWaaeW",
  "aWWWWWWW00mWeWYWWYWXeWWWWWnYWWnWWeWWWWWfWXXXWWWWYaWWWWWWWWWWWWWWWWaeWYaWWWbWWWWWWWWWWW",
  "WXWeWqWWWWoYbWYWWWWWaYG0XYXfWbaWWWaXWmeWeWXeWWqWWeqooWWWWWYevfWYanopanopanopanooWXXWWZ",
  "baWmiquiquiquiqmiWmYWWWeWnWaWWgWbWWW00X+l/l/x//v/yd////+ju/+yl/kWd///jmbzy////xp//////",
  "//////////td/xp///m////////////z/d+Z///+hxqlvZ////neV00056045678"]
@[expose] def ext_kissat_sort_deduced_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_minimize_literal : x64Isa.Hints := _decH #[
  "ZF5G000001120518351C191E1D1A1202072737121613180808243F323E030201200514000C073007000B07",
  "15052705140202040A09070E000E030C20000001230505441425030707350A010301670505140202040A09",
  "070E000000012305054414250307073503016737141001400E019001200103C4B4HTDVL9G7MHKNNPORIEPA",
  "00CYW000524HTD1920100G4HTDVLXGQ9G7MHKNNPOXK8XKRXE6XEJRIXCSEP39A2G0300G4HTDVLXGQ9G7MHKN",
  "NPOXK8XKRXE6XEJRIXCSEP39A2G0307PXO94B4HTDXPAXRFVLXGQ9G7MHKNNPOXK8XKRXE6XEJRIXCSEPXV2YE",
  "CY43Y3EYJ00PzWWW000BKXO94HTDXRFVLXGQ9G7MHKNNPOXK8XKRXE6XEJRIZF0XCSEPXPA0KYWW000GKXO94H",
  "TDXPAXRFVLXGQ9G7MHKNNPOXK8XKRXE6XEJRIXCSEPaV00KmWW00074c594A4HTD1E4010KS23610E37534435",
  "038932A3BB313N233B7230A243AC391H2232C223472231L22A0222B3922C4622958221862242D2217XD22A",
  "0222B3A229582218K22472ZO5l///////////VYV5l///////////VXuYWWWWkyWyWXolWuWWWmWWWZtWWyWXo",
  "lWucWWWeXmaWyXZWzucYgmyiWbgqzY10XWWWnWWWWWWWWWWWqWWaWWWWWWWWWWWWWWqWWWYWWWamWWWWWWWWWW",
  "WXXYmWWWW00mWmemWXWXXWoYamgYWYWYmWWeWfXWoYamgYWWXWXeYfYXYeeWWeWWXWmmWWXWeG0uWWWWWceWaW",
  "WWWWWWWYWWWWXoWWaWWWWWWZoWXWWWWuiWXWimWuWWaWWWWWWW00Z+l+/k//z/yz+hxs/ex/xfw///l/az+hxs",
  "/ex//zqzlxixyxll//l//z+k///z/kV000D6045678"]
@[expose] def ext_kissat_minimize_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_lower_literal : x64Isa.Hints := _decH #[
  "34254141001200101C431330C0pT000Xa0040Z/ztV00020"]
@[expose] def ext_kissat_shrink_lower_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 160),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_block : x64Isa.Hints := _decH #[
  "Z86C19121E1B1E1D1F1G02074D0D8200079001320654050801350508023205100206073G070G0607154602",
  "0202470006003012040A02070A340A1000150A07050700002D06123A0A0A040435070107A002010730072F",
  "040061306D0704013696969662060117366207K001200100FRT885U4OC9KEAC63QSMNGMIBOVEX07X112FmW",
  "0100FRT8863KEC9AC4O5UQSMNGMIBOVEX07X1220FmW020275U4OC9KEAC63RT3A2F70300E5U4OC9KEAC63RT",
  "QSMNGMIBOVEX07X15ADGF8EeW05008XJD5U4OC9KEAC63RT1F80100GXJD5U4OC9KEAC63RTXIAQSMNGMIBOVE",
  "X07X12F8GXWW0210JXJD5U4OC9KEAC63RTXIAQSMNGMIBOVEX07X1XKGXLFXN018JXWW0108KXIAXJDY8F5U4O",
  "C9KEAC63RTYCIQSMNGMIBOVEX07X1YKPYH228GKqWW4205KY8F5U4OC9KEAC63RTYCIQSMNGMIBZ6X2OVEX07X",
  "1Z9QYKPZ5G46D8AKYeW1403NZA6ZBDY8F5U63RTYCI4OZ6X2Z9QYKPZ5GZDAKEC9OVEX07X1ACQSMNGMIB10Na",
  "We4111LY8F5U4OC9KEAC63RTYCIQSMNGMIBZ6X2OVEX07X1Z9QYKPZ5GZDA36D8LYeW13083aRAC9KE0300027",
  "aRA4OC9KEAC5UaTF0700008aRA4OC9KEAC5UaTF6310801008aRA4OC9KEAC5UaTF6310801065aRA4F4OC9KE",
  "1D501033aRAC9KE12301003aRAC9KE12301003aRAC9KE123010K92353143B4255623H11C3F13983G73863J",
  "B3E2Q2215X422BBC2288722B50436234A8436234A443A13CBD221A723D1722AH42372643I222JC221D3832",
  "B30931C333182B22902C1233XU222E0dzmWdzx+z/k/sWWW/sW/mcWuWbgriWWWWWWuWWamyWWkWWWWumZmakW",
  "WWX+iXuXtyuYrgL0YWWYaWWWWWWWWWXWmWWWWYWeWmWWWWWeWWWWWWWWWWWWWeWWWYWWWWWWWWWWWWXWWWWWWW",
  "00XWWXYWWWWWWWWWameWWaWXWaWgWWWWbbWWWWWaqeXWeeWWYWWXaeaXWbWYgWWeWmWWWmWW00amXWauYiXcWo",
  "WWWWoWWmYWeXWWWaWWWWmWeWWWWaWWdWeiWWZXmWcWWWWYaWWWmaeWWW00y//zv/////////o/d//t/z/p/X//",
  "//rrn////sdlz/ll//x//zplpz/r/vh//l+l//+///V000K6045678"]
@[expose] def ext_kissat_shrink_block : List (SigEntry × Nat) :=
  [(("kissat_shrink_lower_literal", [i64, i32, i32], [.bool]), 192),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_and_minimize_impl : x64Isa.Hints := _decH #[
  "ZC2A1F253707191D1G50000E0752023618080E27220245120207080E020107170732100707000707060202",
  "02070703070747460402072C02072314101402020701213606071217040104167206010722070106014320",
  "020607172202022002172303033502030740280603072FO0000000044B4H6A8F04000134B4H8F0300027MG",
  "KDI98F4B4H6A07000078F4B4HI9MGKD6A1E7010166A4B4H8FI9KD0600007MGKDI98F4B4H6A10701009MGKD",
  "XA6I98F4B4H6AX2028E94200BXGEMGKDI98F4B4H6AX20XA6XF80Bm00057XGEMGKDI98F4H6A107010C64B4H",
  "6AI98FKD1C6010066A4B4H8FI9KD2C2602036I9KD4B4HZDC8F0600019ZF36AZJ0ZDC4B4HI98FKD1290104A",
  "ZF36AZJ0ZDC4B4HI98FKDZT20A00028ZDC4B4H6AZF3I98FKD12801008ZDC4B4H6AZF3I98FKD128010644B4",
  "HZDC8F0400016KDI94B4HZDC8F0600006I9KD4B4HZDC8F226602026KDI94B4HZDC8F16601018KDbI0I9ZDC",
  "b964B4H8F12821008b96bK2KDI94B4HZDC8F0800027bK2KDI94B4HZDC8F2637020H02313J2231H22310223",
  "1XC23021222032231022314230212220422310223112220522310223112231022200ydhWXsWXuuZZWWZiWW",
  "WmWgrgWWWnWugWWqqWuWuZiWWWWWWWuWWWXZvmYyxWZbgmZnL0aWYWWeeWWXWeXWWWWWXYWeWWWYWWmXWWmWma",
  "WYWaWWmYWWeWaWWWaWWWWWa00YWWaYWXWWaaWWemaWqWWWWqnWaWmbXXWeWoWeWgYmXeYmWgXeWaWYWWWYWWWY",
  "mY00aWWoWWgeXfWWXaWWWWYWWWWWWWWeWWWWWWeWeWaWWeWWWWeWWaWWemWaeWXWWWWW00d///u//tx/z//tn/",
  "/k/p+Z///+Yy/t+/rzz/d+h/l/ew/ydul/Zzdlt/x///v///u/xV00026045678"]
@[expose] def ext_kissat_shrink_and_minimize_impl : List (SigEntry × Nat) :=
  [(("kissat_sort_deduced_clause", [i64], []), 88),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0),
   (("kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool]), 416),
   (("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 160)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_minimize_mark,
    hint_kissat_sort_deduced_clause, hint_kissat_minimize_literal,
    hint_kissat_shrink_lower_literal, hint_kissat_shrink_block,
    hint_kissat_shrink_and_minimize_impl]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize
