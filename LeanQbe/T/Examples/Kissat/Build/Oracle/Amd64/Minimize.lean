module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rax, Reg64.rsi, Reg64.rdi, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13,
  Reg64.r15, Reg64.r9, Reg64.r8, Reg64.rcx, Reg64.rdx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.rax), (.gpr Reg64.rdx),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rcx), (.flag CondCode.c),
  (.gpr Reg64.r8), (.gpr Reg64.r14), (.gpr Reg64.r9), (.gpr Reg64.r12), (.gpr Reg64.rdi),
  (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.gpr Reg64.r13), (.gpr Reg64.r15), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 7 .w64), (.slot 11 .w64),
  (.slot 8 .w64), (.slot 5 .w64), (.slot 6 .w64), (.slot 10 .w64), (.slot 0 .w64),
  (.slot 9 .w64), (.slot 16 .w64), (.slot 15 .w64), (.slot 14 .w64), (.slot 17 .w64),
  (.slot 19 .w64), (.slot 12 .w64), (.slot 13 .w64)]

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
  "c2291A0707161B07131212022C50100020070C07080207280D0808020501020100000401A20C010732070A",
  "0A02013A0A0A2A8A0A0A2A8A0A0A2A8A0A0A2A5C0A01073A0A0A2A5C07044E0C0E0C0D07013C0C08283D0D",
  "0A0A5C0C08283D0D0A0A5C0C08283D0D0A0A5C0C08283D0D0A0A200C01173C0C08283D0D0A0A2007170017",
  "0F070F00070007075909085G0G0A2A01280A090D0E0C0707376A0C0807176A0C0807070C014C4C4C4C020C",
  "01074C02073E0E022A010223030037510823030C373D07S000000036H38A696HEBC62C8602306H38A696HE",
  "BC63C82603326H3EBC6696HXII060002AXH8696HEBH3XIIXO0C68AXFD0A0000AXIIH38AXFDXH8XO0696HEB",
  "C612A0100AXIIH38AXFDXH8XO0696HEBC612A01059XIIXH8XO0696HC6YG2EBH30900009XH8696HYG2EBH3X",
  "IIXO0C61C901009XH8696HYG2EBH3XIIXO0C61C901047696HC6YG2EBH3XII0700009XIIXH8XO0696HC6YG2",
  "EBH32DC902026696HC6YG2EBH310601006696HC6YG2EBH310601006696HC6YG2EBH310601046H3EBC6696H",
  "XII12601018H3EBC6696HeDJeBKXII1280101AeL0eIFH3C6eE26HeDJeBKXIIEB3DECA0300AeIFeL0H3EBC6",
  "eE26HeDJeBKXII3DECA0304BfNEeE2eL0696HeDJeBKXIIH3C6EB18B0100CfNEeL0eIFH3C6eE2696HeDJeBK",
  "XIIEB2C8C0202AeE2eL0696HeDJeBKXIIC6H3EB0A0000AeE2eL0696HeDJeBKXIIH3C6EB2C8A02029eL0696",
  "HeDJeBKXIIC6H3EB12901009eL0696HeDJeBKXIIC6H3EB12901054EBC6696H1D401006EBC6696HhIDhLE12",
  "6X01007EBC6696HhIDhLEhQA32307Z032722310XI2341eO43323213222222233XC2201022018cB6Q6J6J6J",
  "6S6XI51051cZnmidZWuuWkWW+ldpmWWdmWZuWWWvn+cWWWWWcXxZWWiZsdiZsdiZsdiZscWWZWW/iiWZznxznx",
  "znxznmWXmWgrguWWWWWWusigne50YWeWYWWWaWWWWWWWWWWWWeWWaWWYeWWWWWXWYYYWWWWaeWWWWWWWWWWWWW",
  "WWWWmWWeWWWeWWWWWWWWWWWWWWmXWWWWWaaeWaWWWWWWW00XWaWXWeWYWWaWYmWWWWXYaWXYWWnaWWWWWamXXX",
  "WWWWYaWWWWWWWWWWWWWWWWaeWYaWWWbWWWWWWWWWWWWXWeWqWWWWoYbWYWWWWWaYG0YWqmaXfWgeWWWeYXWmWm",
  "WYmWXeWWWeqooWWWWWYevfWYanopanopanopanooWXXWWZbaWmiquiquiquiqmiWmYWWWeWnWaWWgWbWWW00Zy",
  "/t/z/l/x//p/ul////yxn/zu/+zsWd///ombzy////xp////////////////td/xp///m////////////z/d+Z",
  "///+hxqlvZ////neV00056456708"]
@[expose] def ext_kissat_sort_deduced_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_minimize_literal : x64Isa.Hints := _decH #[
  "ZF5G000001120518351A1D1E1F1B12020727371216131808082439323E030201200514000A073007000C07",
  "15052705140202040B0D070E000E030A20000001230505441425030707350B010301670505140202040B0D",
  "070E000000012305054414250307073503016737141001400E019001200103C4C4HTFVL9G7MHKNNPORIEPA",
  "00CYW000524HTF1D20100G4HTFVLXGQ9G7MHKNNPOXK8XKRXE6XEJRIXCSEP3DB2G0300G4HTFVLXGQ9G7MHKN",
  "NPOXK8XKRXE6XEJRIXCSEP3DB2G0307PXOD4C4HTFXPBXR9VLXGQ9G7MHKNNPOXK8XKRXE6XEJRIXCSEPXV2YE",
  "AY43Y3EYJ00PzWWW000BKXOD4HTFXR9VLXGQ9G7MHKNNPOXK8XKRXE6XEJRIZF0XCSEPXPB0KYWW000GKXOD4H",
  "TFXPBXR9VLXGQ9G7MHKNNPOXK8XKRXE6XEJRIXCSEPaV00KmWW00074c5D4B4HTF1E4010KS23610E37634535",
  "438932A3BB313N233B7230A243AC391H2232C223472231L22A0222B3922C4622958221862252D2217XD22A",
  "0222B3A229582218K22572ZO5l///////////VYV5l///////////VXuYWWWWkyWyWXolWuWWWmWWWZtWWyWXo",
  "lWucWWWeXmaWyXZWzucYgmyiWbgqzY10XWWWnWWWWWWWWWWWqWWaWWWWWWWWWWWWWWqWWWYWWWamWWWWWWWWWW",
  "WXXYmWWWW00mWmemWXWXXWoYamgYWYWYmWWeWfXWoYamgYWWXWXeYfYXYeeWWeWWXWmmWWXWeG0uWWWWWceWaW",
  "WWWWWWWYWWWWXoWWaWWWWWWZoWXWWWWuiWXWimWuWWaWWWWWWW00Z+l+/k//z/yz+hxs/ex/xfw///l/az+hxs",
  "/ex//zqzlxixyxll//l//z+k///z/kV000D6456708"]
@[expose] def ext_kissat_minimize_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_lower_literal : x64Isa.Hints := _decH #[
  "34254141001200101C431330C0pT000Xa0040Z/ztV00020"]
@[expose] def ext_kissat_shrink_lower_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 160),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_block : x64Isa.Hints := _decH #[
  "Z26A1D121E1B1E1F191G02074F0F8200079901320654050801350508023205100209073B070B0907154002",
  "12044630120402073416061507050706062B0F19020238073F1404350701A002010730072G040061306F07",
  "04013696969662060117366207M001200100GRT885U4NCDKEAA63OVEX07X1QX2MMGX3IBIJ12GXW0100GRT8",
  "863KECDAA4N5UQX2MMGX3IBIJOVEX07X1220GXWW020275U4NCDKEAA63RT3B2G70340F5U4NCDKEAA63RTOVE",
  "X07X1QX2MMGX3IBIJ5FC0G8Fm05808XJC5U4NCDKEAA63RT1G80110HXJC5U4NCDKEAA63RTXIFOVEX07X1QX2",
  "MMGX3IBIJ2G8HYW0210KXJC5U4NCDKEAA63RTXIFOVEX07X1QX2MMGX3IBIJXK0XLGXN918KeYW0108LXJCY8G",
  "5U4NCDKEAA63RTXIFOVEX07X1YKOYCQQX2M6MMGX3IJYH229BLXWaW2225GY8G5U4NCDKEAA63RTYCQOVEX07X",
  "1QX2MMGX3IJ30C2GYW13008Y8G5U4NCDKEAA63RT1C81100LZ6SY8G5U4NCDKEAA63RTOVEX07X1Z92Z9LYKOY",
  "CQQX2MMGX3IJZ5I4FB98LXWYW3482OZBFZCBY8G5U4NCDKEAA63RTZ6SOVEX07X1Z9LYKOYCQQX2MMGX3IJZ5I",
  "ZE8ZD910OcWfW4111LY8G5U4NCDKEAA63RTZ6SOVEX07X1Z9LYKOYCQQX2MMGX3IJZ5IZE830C2LXmYe130A3a",
  "RBCDKE0300027aRB4NCDKEAA5UaTG07Y00008aRB4NCDKEAA5UaTG63108Y01008aRB4NCDKEAA5UaTG63108Y",
  "01055aRB494NCDKE1F501033aRBCDKE12301003aRBCDKE12301003aRBCDKE123010JA2336023D5623H11E3",
  "G13C83E03B73JB3F2383Q2218X422BDC22BB72208043523AA843523AA76371392346E2361622BH963IB23H",
  "2BJC22163630932C31A362902C22A192263XM222F1b46/sWW/tlxtzx+uWWZ+uZ+WuZWWrgrmWWWWWWcWWYey",
  "WXuWeWumZmakWWWX+iXuXtyuYrgL0eWWemWWWWWWWWWaYWWWWWeXWYWWWWWeWWWmWWWWWWWWWWYWWYWWWWWWWW",
  "WWWWXWWWWWWW00aWWaeWWWWWWWWWoXWWWmWaWmXeWWWXbWWWeWWXbaXWnWWXWWXaeaXWbWYgWWeWmWWWmWW00o",
  "WaWpWfmauYeWWWYeWYWeXWaWWWmWWWWWWYWWWWaWWyWiWWZXmWcWWWWYaWWWmaeWWW00Zp//td////////+hy/",
  "/+//t+lyd///zrn//d//zntz+z//z//zplpz/r/vh//l+l//+///V000K6456708"]
@[expose] def ext_kissat_shrink_block : List (SigEntry × Nat) :=
  [(("kissat_shrink_lower_literal", [i64, i32, i32], [.bool]), 192),
   (("kissat_minimize_mark", [i64, i32, i8], []), 0)]

@[expose] def hint_kissat_shrink_and_minimize_impl : x64Isa.Hints := _decH #[
  "ZP2E1F2537071D1B1G50000907520236180809072303030A25420207080C072202020A252201071707301C",
  "07070C070706020202070703070747460402072A0207231410140202070121360607121704010416720601",
  "07220701060143200206071726060620030726060635130726060635160740280206072FO0000000034C6E",
  "8F03000124C8F0200026KBID8FMG4H6E06000078F4C4HIDKBMG6E197010156E4H8FIDKB0500006KBID8FMG",
  "4H6E10601008KBID8FMG4H6EX20XA62898a02008KBID8FMG4H6EX20XA63A838a03077YD9KBID8FMG4H6E1C",
  "7010C54H6EID8FKB1A5010056E4H8FIDKB2A2502036IDKBZQA4C4H8F0600018ZS36Ea00ZQA4HID8FKB1280",
  "104AZS36Ea00ZQA4C4HID8FKBaA20A00027ZQA4H6EZS3ID8FKB12701007ZQA4H6EZS3ID8FKB127010644C4",
  "HZQA8F0400015KBIDZQA4H8F0500005IDKBZQA4H8F226502025KBIDZQA4H8F12501016bM2KBIDZQA4H8F13",
  "601007bM2KBIDZQA4H8FbV0167Y01046cN3KBIDZQA4H8F2266020AI231312231YD23021222092303122307",
  "22308223102220XE22310dXwuWjmWyiWkcXnmWXsWWWeWbgrWWWemibWWggWiWiXsWWWWWWWiWWWZXmXXmuYyx",
  "WZbgmZnL0YWXWWWmWaaWWWmaWmWWWWWnWaWWWXWWeWmWeWeYWXWYWWeXWeWaWWWYWWWaWWWWWa00mWXXWWmmWe",
  "WYYWWaeYWgWWWWgemYWeYmmmaWfWaWbXeWqXeWbWqaWYWYWXWWWYWWWYmY00XWWamWbaWYoWqmWWoWWWWXWWWW",
  "WWWWaWWWWWWaWaWYWWaWWWWaWWYWemWWaeWaeWXWWWWW00X///+d/zz/+k//l/xu//tlv/X////Xklx/lw++/p",
  "/b/t/qjl+Zyd/n+pt/vlx/z///v///u/xV00026456708"]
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
