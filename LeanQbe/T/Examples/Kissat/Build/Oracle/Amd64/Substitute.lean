module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rcx, Reg64.rbx, Reg64.rdi, Reg64.rdx, Reg64.rax, Reg64.rsi, Reg64.rbp,
  Reg64.r12, Reg64.r13, Reg64.r15, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.r8), (.gpr Reg64.r12), (.gpr Reg64.r15), (.gpr Reg64.rax),
  (.gpr Reg64.rbp), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.r9), (.flag CondCode.c),
  (.gpr Reg64.rdx), (.flag CondCode.z), (.gpr Reg64.rdi), (.flag CondCode.nc), (.gpr Reg64.rbx),
  (.slot 0 .w64), (.gpr Reg64.r14), (.slot 1 .w64), (.gpr Reg64.r13), (.slot 12 .w64),
  (.slot 2 .w64), (.slot 8 .w64), (.slot 9 .w64), (.slot 4 .w64), (.slot 16 .w64),
  (.slot 6 .w64), (.slot 3 .w64), (.slot 15 .w64), (.slot 7 .w64), (.slot 14 .w64),
  (.slot 13 .w64), (.slot 5 .w64), (.slot 11 .w64), (.slot 10 .w64), (.flag CondCode.l)]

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

@[expose] def hint_kissat_tarjan_pop_scc : x64Isa.Hints := _decH #[
  "X2501112131415260728090A0B2C27094A4A4B0604092D04090A1904094409040904194094EHFJ5F37GB1D",
  "2905H2I89eG200A4EHFJ5F37GB1D2905H6C24AAuG2022UI4E1C20100BUI4EV8HFJ5X37F37GB1D2902C4Bb0",
  "20406001023034B4305316Y12230M22100XjoeWXsWeWuWdozmiWiXgL0mmWeWmWmWWWWWWWmW00meeWamfWfe",
  "WWXWaWeW00mWWWYWWWWWWmamWWaWW00//+/dd/o/b/al//z/n/l/V0002627890A"]
@[expose] def ext_kissat_tarjan_pop_scc : List (SigEntry × Nat) := []

@[expose] def hint_kissat_determine_representatives : x64Isa.Hints := _decH #[
  "aG2101101A17141C1G13181E060D09040C0D080D0E0D040D04040D04040D04E4080D19791B3B0E04460E04",
  "041C444B0E0422041C4808493426080G0I04040404260I28090C0B28094C4C4B060I092D0I090C190I094I",
  "090I090C195606063C490C08241B0C040409060C56063B1C490606021C7I060C061E06040D4B08383B0838",
  "3B08383B0834080D19044B0C34090444J001400100CD7BA904571FJJGJHHKPLNML314C0100CD7BA904571F",
  "JJGJHHKPLNML314C010BC45FJD7BAJGJHHKPL71NML3902FEC0200590D7BA4571050002D45FJD7BAJGJHHKP",
  "L71NML390Y6E1FD0112G45FJD7BAJGJHH8HKPL71Y6ENMYMNL390YUO3FPIGXaW0313OYVFZ5Q45FJD7BAJHHK",
  "PL71Y6ENMYMNL3Z0Pa3Ra4SYUOa2TZUUa0Va1X0ZVG90242OqaW1200PYVFZ5Q45FJD7BAJHHKPL71Y6ENMYMN",
  "L3Z0Pa3Ra4SYUOa2TZUUa0Va1X0ZVG90Z8224CPmqaW1202IYVFZ5Q45FJD7BAJHHKPL71Y6ENMYMNL390YUOZ",
  "0PaF418IXaW1100RYVFZ5Q45FJD7BAJHHKPL71Y6ENMYMNL390YUOZ0PaFX1aG2a3Ra4Sa2TZUUa04a0Va1X0Z",
  "VG28IRaXaW120S5904571D7BA14501005904571D7BA14501005904571D7BA14501026904571dV4D7BA0600",
  "016904571dV4D7BA0600016904571dV4D7BA0600016904571dV4D7BA0600036904571f94D7BA06000X4020",
  "73E23106838239B3233C5YC4150305J223842345022B2122845229C483G530813036392335M4256234323B",
  "5023E5023F5063753593DBF23A5A225B52255B42BE25DH425G2BFL225F9220102201222010620115136532",
  "201322B2622011220142259J22B8X222BC5223252308023080XhWbmdWWbmdbmdbmdbmdWWWWbsvWWZwkW/WW",
  "YuXzuWWXsYWWjmYWcWXytiWWuWWjvy+pWnseWlWyekqWbgrgrmWWWWWWWrgr90YWWmYaWWmWWmWWmWWmWWaYWW",
  "WWXWWWeWYWWWaWYWWWWWaWWWWaWaWWWWWWXWWWWWWWWWWWWWWXYWYWWWWWWWYYYaefaWWW00XWWeXYWWeWWeWW",
  "eWWeYaYXWWWWmqWmbWXeaWYWXXYWWaYYWXaYeYgWWWeeWmWmYWWWXWWWWmXWnWXYWWWWWXXXXYaaoWWW00XWXW",
  "WXWWXWWXWWXWWWWWWeWWWuWWZWWWkWiuWWWYWWWWmWWWWWaXaWWeWWWeigWWWYWWXWWWWWXWWWWWWWWWWWWWWW",
  "W00//y//lzv//l//l//l//lvtxy///++t+/r/zZt/x/zzx//tvv/ytvlvZ///lZ+/+/x///z///+/z+z/zv///",
  "//+++avpoh///V000H627890A"]
@[expose] def ext_kissat_determine_representatives : List (SigEntry × Nat) := []

@[expose] def hint_kissat_substitute_eliminate_vars : x64Isa.Hints := _decH #[
  "Y33206371E091B261I121E665604040A20060C08010D043A0A0A08080808090A4B2X2180901090128083C0",
  "C000A0A0C00010C090A4B2X2110A08090809082404310104270990014001001450100003455I721E301054",
  "45MIO2QE1740101545MIO2QEX27050003745MIO2QEX27X94XD007Y0000B45MIO2QEX27X94XD0XFCXQHXNQX",
  "H11ABw0106545MIO2QEX27050000745MIO2QEX27YQCX94107X010B04096073Y423342231B0232B0434B2B1",
  "8431B2B4442422B1C232B62241XS2306322600ZWWkZWWZZuWWWdXmWcdmWXuWZWlX/gpWWc10YWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWnW00XWWWWWamaaWmWWWWYeeeXWWWmeWmYWWaeeW40cXYWWWuWWWZWnWWXmWWuWXqX",
  "WWWWWWY00Zy/////o/tt+/////vlllz//+dl+/x//tld/N000542789"]
@[expose] def ext_kissat_substitute_eliminate_vars : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72)]

@[expose] def hint_kissat_substitute_binaries : x64Isa.Hints := _decH #[
  "ZV361404101A1E15171226440437070B2C07040409640A1B0C0C09281B0C18081B090406040808210C0904",
  "06040406080914041B0904043I39097401000939040D3A160A5A160A5A160A5A160A20040D093416000904",
  "2009060D345454542A040D09342A0909040DA40A0D09340904041716371A0B1B0B160G091G090G090G09N0",
  "014001019AKCSE0ELGEI543M2KQ1G90102BVVI5GEX97M243ELQGAKCSKQ3IH1B0300DVVX97GECSAKI543QGX",
  "BPM2ELX8NKQ4IH01DYW0402JXDIXEHXKAVVX97GECSAKI543QGXBPM2ELX8NKQXG1XJ4XNC18JimW0111EXKAV",
  "VX97GECSAKI543QGXBPM2ELX8NKQ3IH1EaW0300JXEHXG1XKAVVX97GECSAKI543QGXBPXDIXT8M2X8NKQELXN",
  "C0JfeW0006IXEHXG1XKAVVX97GECSAKI543QGXBPM2ELX8NKQXDIXT80IamW0008EZL1X97ZJII5M243ZKHELQ",
  "GVVGEAKCSKQ0E0000EZJIZL1I5GEX97M243ZKHELQGVVAKCSKQ10E0100EI5GEZJIZL1X97M243ZKHELQGVVAK",
  "CSKQ10E0102FI5GEZJIZL1X97M243ZKHELQGVVAKCSKQZP00F0001FI5GEZJIZL1X97M243ZKHELQGVVAKCSKQ",
  "ZP00F0001FI5GEZJIZL1X97M243ZKHELQGVVAKCSKQZP00F0001FI5GEZJIZL1X97M243ZKHELQGVVAKCSKQZP",
  "00F0006EZL143ZJIZKHX97ELQGVVGEAKCSM2KQI50E0000EZL1X97ZJII5M243ZKHELQGVVGEAKCSKQ1AE0100",
  "EZL1X97ZJII5M243ZKHELQGVVGEAKCSKQ1AE0105E43AKCSELQGZJIM2KQGEI5ZKHX97ZL1VV0E0000E43ZJIZ",
  "KHX97ZL1ELQGVVGEAKCSM2KQI514E0100E43ZJIZKHX97ZL1ELQGVVGEAKCSM2KQI514E01069AKCSELGEI543",
  "M2KQQG090000AAKCSELQFZJI43M2KQGEI51GA010J020A3L8336384371325G224712355122C504365343041",
  "50315041B031BE2217XH41513159415131554254213U2215bK2215122188230022253F2200C22000eWsWqW",
  "cWXgrhWWXsWXtjxkxWWZWYuWZXkibvmtcYuWWZzmWhWXaWWWWuWWamXmYiWiddXrgqJ0eYYaWeWWWWWYWaWWWW",
  "WemWaWWWWWWWnWYWWmWaWWmWYWWeWYaWWaeWXaXYWnWWXYWYeaWWWWWWWWWW00aXXWWaooWaWXWYmWWWYaeWYm",
  "WWWWWYemXaWgWYWWeWXWWaWnYWWYaWWoWnWemWWneXWYaWeXWWYWWW40emYWeWWXXWWoWepavcfWWXWWeXXWaa",
  "WmmYYWeeWXimWWWWWWWWeeWWWWWmWaWaZYWWWW00dpyy//oux/t/y/ul///vtd/ul/////vklyt/X/x//l/z//",
  "t+juZzxt/+x+y/k//+zlz/xt/lz//x///N0009627890A"]
@[expose] def ext_kissat_substitute_binaries : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_substitute_clauses : x64Isa.Hints := _decH #[
  "Z83613151E1202240620000A310I070I0A0968080A09160A19360A0904040404041I1609340409361A3A0A",
  "09040936040924343408363B0709083A070924060D06173727472747274724070D091737240909094B0401",
  "0134040401040B1B271B273A1B0B1604091409H0014001015B5G2934GDE24C502005B5G2934GDE1I501019",
  "B5G2934GMCT1O0DEPQ1I9f0103BV7L4B5G293MCT1PQ4GO0DE1ABc0100BB5G2934GMCT1O0DEPQXGAL40Bf00",
  "04A93T1O0PQMCDE4GXUIB5G20AA000A93T1O0PQMCDEB5XUIG24G14AA106A93T1O0PQMCDE4GXUIB5G228AAA",
  "200A93T1O0PQMCDE4GXUIB5G227AAA204DXUIB5G2934GMCZQAZP8T1O0PQDEZRN0DXe0000D93ZRNT1O0PQMC",
  "ZQAZP8DE4GXUIB5G214DK100D93ZRNT1O0PQMCZQAZP8DE4GXUIB5G214DK1066XUIB5G2934GDE060000CXUI",
  "B5G2934GDEMCZQAZP8T1O0PQ0CYm00049XUIB5G2934GDEMCZQAZP80900029XUIB5G2934GDEMCZQAZP80900",
  "0702003T2334X92253YJ2345YD2253X3631330432B262312402B21XU51YWzmWiWmWWkWhmWXtWWjyxvtpkWW",
  "WXuWkkkyWZmWyZmkYWWXuWmluXuWvgJ0XWeWWWWXYWeWWWWXWYWmWXWWWWWWWWWYXWWeWWWWWWWWWWaWWWWaYW",
  "WWWWWWWW00maWaqWYWWmYWWWWmXeeWWqWWWWWWWXfWmWammWWXaXaWaYWqWWYXXaWYWWYWW40imWaWWaWdmXmW",
  "WpmYa+fypvdWWWWyWYYckWWmWkWmaWWaWeWXceWvWWW00+/t/sd/x/+/x///+/yld/+Z///////yb+l/o+///y",
  "pyt/px+t/pxzzmlv//x//N0005627890A"]
@[expose] def ext_kissat_substitute_clauses : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312)]

@[expose] def hint_kissat_substitute : x64Isa.Hints := _decH #[
  "H362B264B1B02261B1B26261B0B161B0I09500140010014E010003000000014E1I1010424EGI0200020202",
  "3R20750mYXWaWeahci30aWWWmeXaWnWWW80YfbaYWemmemem4000X//vjntx/k+/k/k/N000042789"]
@[expose] def ext_kissat_substitute : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_determine_representatives", [i64], [i64]), 184),
   (("kissat_substitute_eliminate_vars", [i64, i64], [.bool]), 1080),
   (("kissat_substitute_binaries", [i64], [.bool]), 440),
   (("kissat_substitute_clauses", [i64], [.bool]), 408),
   (("kissat_sparse_collect_impl", [i64], [i64]), 536),
   (("kissat_search_propagate", [i64], [i64]), 1000)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_tarjan_pop_scc,
    hint_kissat_determine_representatives, hint_kissat_substitute_eliminate_vars,
    hint_kissat_substitute_binaries, hint_kissat_substitute_clauses, hint_kissat_substitute]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_sparse_collect_impl", [i64], [i64]), 536)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute
