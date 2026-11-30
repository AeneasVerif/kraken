module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rdi, Reg64.rsi, Reg64.r8, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13,
  Reg64.r14, Reg64.r15, Reg64.rcx, Reg64.r9, Reg64.rdx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.rax), (.gpr Reg64.rdx),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rcx), (.flag CondCode.c),
  (.gpr Reg64.r8), (.gpr Reg64.rdi), (.gpr Reg64.rbp), (.gpr Reg64.r14), (.gpr Reg64.r9),
  (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r15), (.gpr Reg64.r13), (.slot 0 .w64),
  (.slot 3 .w64), (.slot 2 .w64), (.slot 1 .w64), (.slot 10 .w64), (.slot 7 .w64),
  (.slot 5 .w64), (.slot 6 .w64), (.slot 4 .w64), (.slot 11 .w64), (.slot 9 .w64),
  (.slot 8 .w64), (.slot 18 .w64), (.slot 16 .w64), (.slot 14 .w64), (.slot 12 .w64),
  (.slot 15 .w64), (.slot 19 .w64), (.slot 13 .w64)]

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
  "9500112331405160728200000002390C2G30300000ZvsoaYz30XWW00mqW80YWWWW00Z///++t/F00000"]
@[expose] def ext_kissat_minimize_mark : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_deduced_clause : x64Isa.Hints := _decH #[
  "bT291A0707161B071312120228521202220708070C00072C0D0C0E02050102010000040104A20801073207",
  "0A0A0201013C0C0C2C8C0C0C2C8C0C0C2C8C0C0C2C580C01073C0C0C2C5807044D0C0D080A07013E0E0828",
  "3A0A0C0C5E0E08283A0A0C0C5E0E08283A0A0C0C5E0E08283A0A0C0C200801173E0E08283A0A0C0C200717",
  "00170E070E00070037072909085F0F0C2C01280C090A0D0G076C090807176C090807070901074949494902",
  "0901074902073A0A022C110E230308374007S000000036696HH38AEBC628C602006H38A696HEBC638C0603",
  "026H3EBC6696HXII060002AXHE696HEBH3XIIXO0C68AXFD0A0000A696HXIIH38AXFDXHEXO0EBC612A0100A",
  "696HXIIH38AXFDXHEXO0EBC612A01069XIIXHEXO0696HC6YH2EBH30900009XHE696HYH2EBH3XIIXO0C6189",
  "01009XHE696HYH2EBH3XIIXO0C618901057696HC6YH2EBH3XII0700009XIIXHEXO0696HC6YH2EBH32A8902",
  "026696HC6YH2EBH310601006696HC6YH2EBH310601006696HC6YH2EBH310601046H3EBC6696HXII1260101",
  "8H3EBC6696HeFJeDKXII1280101AH3EBC6eN0eKEeG26HeFJeDKXII3ADGA0300DeOAeQGePDeN0eKEH3C6eG2",
  "6HeFJeDKXIIEB0D0002AePDeG2eN06HeFJeDKXIIH3C6EB18A0100BePDeN0eKEH3C6eG26HeFJeDKXIIEB298",
  "B02029eG2eN06HeFJeDKXIIC6H3EB0900009eG2eN06HeFJeDKXIIH3C6EB298902028eN06HeFJeDKXIIC6H3",
  "EB12801008eN06HeFJeDKXIIC6H3EB12801064C6EB696H10401007C6EBhOC696HhG0hJA127Y41007EBC669",
  "6HhG0hJAhP207X000B0200112301XG2330eT2310223223222122232Y6221052210V2210A22102hO51051Xp",
  "ZnmccWZmWdpvyyWWWdmWZuWXpZyiWWWWWiZscWWudikudikudikudiiWWcWX+uuWdxZtxZtxZtxZWWWiWYrgsW",
  "WWWWWWusigne50mWeWYWWWWWWWWWWWWaeWWaWWWWWWWXaWaaaWWWWemWWWWWWWWWWWWWWWWXWWWmWWWmWWWWWW",
  "WWWWWWWWaWeWWWWWaaeWaWWWWWWW00eWaWXWWXWWqWWWWWbYaWXYWWmWWWWWoWYYYWWWWaeWWWWWWWWWWWWWWW",
  "WemWaeWWWgWWWWWWWWWWWWXeYWbWWWWYoYbWYWWWWWaYG0nWqmYoWWWYWmeaWWmWYmWXeWWnfbaWWWWWanooWa",
  "fZbcfZbcfZbcfZbaWYYWWcgeXWvfmvfmvfmvfWZWaWmWWYWWnWaWWgWbWWW00/d/t/z//y/+Z/////mxn/zu/+",
  "yWl//+xWhxv////td////////////////kl/td///X////////////zlv/m////uhxqlvZ////neV000464567",
  "89"]
@[expose] def ext_kissat_sort_deduced_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_minimize_literal : x64Isa.Hints := _decH #[
  "ZF5F000001120518351C1E1A1D1G1202072737121613180808243B323G030201200514000C073007000907",
  "15052705140202040A0E070G000G030C20000001230505441425030707350A010301670505140202040A0E",
  "070G000000012305054414250307073503016737141001400A019001200103C494JTDVL9F7MHKNNPORPEQA",
  "00CYW000524JTD1E20100G4JTDVLXGR9F7MHKNNPOXK8XKHXE6XEIRPXCSEQ3EA2G0300G4JTDVLXGR9F7MHKN",
  "NPOXK8XKHXE6XEIRPXCSEQ3EA2G0307PXOE494JTDXPAXRBVLXGR9F7MHKNNPOXK8XKHXE6XEIRPXCSEQXV2YE",
  "CY43Y3GYJ00PzWWW000BKXOE4JTDXRBVLXGR9F7MHKNNPOXK8XKHXE6XEIRPZF0XCSEQXPA0KYWW000GKXOE4J",
  "TDXPAXRBVLXGR9F7MHKNNPOXK8XKHXE6XEIRPXCSEQaV00KmWW00074c5E4G4JTD1A4010N5437A321323B062",
  "313C83A734536435BN233A723032439C380H2221C221472212L2230222A3922C4622B68220562271D220AX",
  "D2230222A3A22C68220562211D22BA2ZO5l///////////VYV5l///////////VXuYWWWWkyWyWXolWuWWWmWW",
  "WZtWWyWXolWucWWWeXmaWyXZWzucYgmyiWbgqzY10XWWWnWWYWWWXaeWWWWWaWWWWWmWWWXaeWWWWWWYWWWamW",
  "WWWWWWWWWWXXYmWWWW00mWmemWXWXXWoYamgYWYWYmWWeWfXWoYamgYWWXWXeYfYXYeeWWeWWXWmmWWXWeG0uW",
  "WWWWceWaWWWWWWWWYWWWWXoWWaWWWWWWZoWXWWWWuiWXWimWuWWaWWWWWWW00Z+l+/k//z/yz+hxs/ex/xfw//",
  "/l/az+hxs/ex//zqzlxixyxll//l//z+k///z/kV000D6456789"]
@[expose] def ext_kissat_minimize_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_lower_literal : x64Isa.Hints := _decH #[
  "34254141001200101C431130C0pT000Xa0040Z/ztV00020"]
@[expose] def ext_kissat_shrink_lower_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 160),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_block : x64Isa.Hints := _decH #[
  "Z86C1E121A1D1A1G1B1F02074G0G8200079001320654050801350508023205100206073F070F0607154602",
  "0202470909023219040602070634061909150607050709092G0012360909040435070107A002010730072B",
  "040061306G0704013696969662060117366207K001200100FRT885U4OCEKAAC63QQMLGVIDOX0EX17X212Fm",
  "W0100FRT8863KACEAC4O5UQQMLGVIDOX0EX17X2220FmW020275U4OCEKAAC63RT3D2B70300E5U4OCEKAAC63",
  "RTQQMLGVIDOX0EX17X259GFB8EeW05008XJG5U4OCEKAAC63RT1B80100GXJG5U4OCEKAAC63RTXI9QQMLGVID",
  "OX0EX17X22B8GXWW0210JXJG5U4OCEKAAC63RTXI9QQMLGVIDOX0EX17X2XKFXLBXN018JXWW0108KXI9XJGY8",
  "B5U4OCEKAAC63RTYCNQQMLGVIDOX0EX17X2YKMYH228FKqWW4205KY8B5U4OCEKAAC63RTYCNQQMLGVIDZ6X3O",
  "X0EX17X2Z9RYKMZ5F40G86KYeW1403NZA0ZBGY8B5U63RTYCN4OZ6X3Z9RYKMZ5FZD6KACEOX0EX17X2ACQQML",
  "GVID12NaWe4111LY8B5U4OCEKAAC63RTYCNQQMLGVIDZ6X3OX0EX17X2Z9RYKMZ5FZD630G8LYeW13083aRDCE",
  "KA0300027aRD4OCEKAAC5UaTB0700008aRD4OCEKAAC5UaTB6310801008aRD4OCEKAAC5UaTB6310801065aR",
  "D4B4OCEKA1G501033aRDCEKA12301003aRDCEKA12301003aRDCEKA123010JB23E5623F01E3I03B93C83A73",
  "JA3G2361Q2206X422AE12353223727229A722A6E43903DAD2219723407223F42381643H121JC2208383323",
  "0B31C32A182232B02C12A2XU222G0dzmWdzx+z/k/sWWW/sW/mcWuWbgriWWWWWWuWWamyWWkWWWWumZmakWWW",
  "X+iXuXtyuYrgL0YWWYaWWWWWWWWWXWmWWWWYWeWmWWWWWeWWWWWWWWWWWWWWWWWYWWWWWWWWWWWWXWWWWWWW00",
  "XWWXYWWWWWWWWWameWWaWXWaWgWWWWbbWWWWWaqeXWeeWWYWWXaeaXWbWYgWWeWmWWWmWW00amXWauYiXcWoWW",
  "WWoWWmYWeXWWWaWWWWmWeWWWWaWWdWeiWWZXmWcWWWWYaWWWmaeWWW00y//zv/////////o/d//t/z/p/X////",
  "rrn////sdlz/ll//x//zplpz/r/vh//l+l//+///V000K6456789"]
@[expose] def ext_kissat_shrink_block : List (SigEntry × Nat) :=
  [(("kissat_shrink_lower_literal", [i64, i32, i32], [.bool]), 192),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_and_minimize_impl : x64Isa.Hints := _decH #[
  "ZC2F1G2537071E121650000A0752023618080A27220245120207080A0201071707301D07070D0707060202",
  "02070703070747460402072902072314101402020701213606071217040104167206010722070106014320",
  "020607172606062308172606063508060743200206072GO0000000034B6F8G03000124B8G0200026MKKHIE",
  "8G4B6F06000068G4BIEMKKH6F1A6010156F4B8GIEKH0500006MKKHIE8G4B6F1D60100AM0MKK3KHXA6IE8G4",
  "B6FX2D28AAG200AXGAMKKHIE8G4B6FX2DXA6XF80Ae00057XGAMKKHIE8G4B6F1D7010C54B6FIE8GKH195010",
  "056F4B8GIEKH292502035IEKH4BZD98G0500018ZF36FZJ0ZD94BIE8GKH12801049ZF36FZJ0ZD94BIE8GKHZ",
  "T20900027ZD94B6FZF3IE8GKH12701007ZD94B6FZF3IE8GKH127010634BZD98G0300015KHIE4BZD98G0500",
  "005IEKH4BZD98G226502025KHIE4BZD98G12501018K0KHbI3IEZD9b924B8G18841007b92bK8KHIE4BZD98G",
  "0700026bK8KHIE4BZD98G2266020502081S431A300K22A0122C1d522C00ydhWXsWXuuZZWWZiWWWmWgrgWWW",
  "nWugWWqqWuWuZiWWWWWWWuWWWXZvmYyxWZbgmZnL0aWYWWeeWWXWeXWWWWWXYWeWWWYWWmXWWmWmaWYWaWWmYW",
  "WeWaWWWaWWWWWa00YWWaYWXWWaaWWemaWqWWWWqnWaWmbXXWeWoWeWgYmXeYmWgXeWaWYWWWYWWWYmY00aWWoW",
  "WgeXfWWXaWWWWYWWWWWWWWeWWWWWWeWeWaWWeWWWWeWWaWWemWaeWXWWWWW00d///u//tx/z//tn//k/p+Z///",
  "+Yy/t+/rzz/d+h/l/ew/ydul/Zzdlt/x///v///u/xV00026456789"]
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
