module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rcx, Reg64.rbx, Reg64.rdi, Reg64.rdx, Reg64.rax, Reg64.rsi, Reg64.rbp,
  Reg64.r12, Reg64.r13, Reg64.r15, Reg64.r8, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.r9), (.gpr Reg64.r12), (.gpr Reg64.r15), (.gpr Reg64.rax),
  (.gpr Reg64.rbp), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.flag CondCode.c),
  (.gpr Reg64.rdx), (.flag CondCode.z), (.gpr Reg64.rdi), (.flag CondCode.nc), (.gpr Reg64.rbx),
  (.slot 0 .w64), (.gpr Reg64.r14), (.slot 1 .w64), (.gpr Reg64.r13), (.slot 16 .w64),
  (.slot 5 .w64), (.slot 6 .w64), (.slot 12 .w64), (.slot 13 .w64), (.slot 2 .w64),
  (.slot 10 .w64), (.slot 15 .w64), (.slot 4 .w64), (.slot 8 .w64), (.slot 3 .w64),
  (.slot 14 .w64), (.slot 11 .w64), (.slot 9 .w64), (.slot 7 .w64), (.flag CondCode.l)]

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
  "aG2101101A1714131G1C1815060D09040C0D080D050D040D04040D04040D04E4080D19791B3B050C460504",
  "0C184C4B050422041C4808493C260I030I0G040404260G2C09080B28094C4C4B0602092D02090819020942",
  "090209021956060638490C08281B0C080809060C56063B18490606021C7I060C061506040D4B08383B0838",
  "3B08383B0834080D19044B0834090444J001400100DD7BA904E71FJJGJKH3HLPMNNLO14D0100DD7BA904E7",
  "1FJJGJKH3HLPMNNLO14D010BD4EFJD7BAJGJKH3HLPM71NNLO90245D0200590D7BA4E71050002E4EFJD7BAJ",
  "GJKH3HLPM71NNLO90Y6514E0112G4EFJD7BAJGJKH3HLPM71Y65NNYMPLO90YUQ3RSIGXaW0313OYVRZ5T4EFJ",
  "D7BAJKHLPM71Y65NNYMPLOZ0Sa3Ua4FYUQa2VZUX0a0Ia1HZV39024GOqaW1200PYVRZ5T4EFJD7BAJKHLPM71",
  "Y65NNYMPLOZ0Sa3Ua4FYUQa2VZUX0a0Ia1HZV390Z82248PmqaW1202IYVRZ5T4EFJD7BAJKHLPM71Y65NNYMP",
  "LO90YUQZ0SaF418IXaW1100RYVRZ5T4EFJD7BAJKHLPM71Y65NNYMPLO90YUQZ0SaFX1aGGa3Ua4Fa2VZUX0a0",
  "Ia14a1HZV3282RaXaW120S5904E71D7BA14501005904E71D7BA14501005904E71D7BA14501026904E71dV4",
  "D7BA0600016904E71dV4D7BA0600016904E71dV4D7BA0600016904E71dV4D7BA0600036904E71f94D7BA06",
  "000U02023C236A12350683C73DB3233G5Z022BCD228G4A3F33A53451B038B92335622B25430B2B29425823",
  "A12399223B5023E504305310F2375S42BB259H423F25EL225E942052A6042052A6242052A6082052A61513",
  "8532205A2205122054225DJ225CX2225GC23480XhWbmdWWbmdbmdbmdbmdWWWWbsvWWZwkW/WWYuXzuWWXsYW",
  "WjmYWcWXytiWWuWWjvy+pWnseWlWyekqWbgrgrmWWWWWWWrgr90YWWmYaWWmWWmWWmWWmWWaYWWWWXWWWeWYWW",
  "WaWYYaWWWaaWYWaWaWWWWWWXWWWWWWWWWWWWWWXYWYWWWWWWWYYYaefaWWW00XWWeXYWWeWWeWWeWWeYaYXWWW",
  "WmqWmbWXeaWYWXXYWWaYYWXaYeYgWWWeeWmWmYWWWXWWWWmXWnWXYWWWWWXXXXYaaoWWW00XWXWWXWWXWWXWWX",
  "WWWWWWeWWWuWWZWWWkWiuWWWYWWWWmWWWWWaXaWWeWWWeigWWWYWWXWWWWWXWWWWWWWWWWWWWWWW00//y//lzv",
  "//l//l//l//lvtxy///++t+/r/zZt/x/zzx//tvv/ytvlvZ///lZ+/+/x///z///+/z+z/zv/////+++avpoh/",
  "//V000H627890A"]
@[expose] def ext_kissat_determine_representatives : List (SigEntry × Nat) := []

@[expose] def hint_kissat_substitute_eliminate_vars : x64Isa.Hints := _decH #[
  "Y332063715091B26121G1I665604040C2A060008070D043C08080C01030C09084B2X213090709072101330",
  "30A00000A0C070A09004B2X218000C090C090C24043808072509900140010014E01000034E5I7215301054",
  "4EM2OGQI154010154EM2OGQIX2505000374EM2OGQIX25X94XDA07Y0000B4EM2OGQIX25X94XDAXF0XQCXNFX",
  "H718Bw010654EM2OGQIX2505000074EM2OGQIX25YQAX94177X010204096023Y623030ZWWkZWWZZuWWWdXmW",
  "cdmWXuWZWlX/gpWWc10YWWWWWWWWeXWWWWWWWWmYWWWWmXWWWWWWnW00XWWWWWamaaWmWWWWYeeeXWWWmeWmYW",
  "WaeeW40cXYWWWuWWWZWnWWXmWWuWXqXWWWWWWY00Zy/////o/tt+/////vlllz//+dl+/x//tld/N000162789",
  "0A"]
@[expose] def ext_kissat_substitute_eliminate_vars : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_search_propagate", [i64], [i64]), 1032),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72)]

@[expose] def hint_kissat_substitute_binaries : x64Isa.Hints := _decH #[
  "ZV361404101A1E15171226440437070B2C07040409640A1B0C0C09211B0C11011B090406040101280C0904",
  "06040406010914041B0904043I39097408000939040D3A160A5A160A5A160A5A160A20040D093416000904",
  "2009060D345454542A040D09342A0909040DA40A0D09340904041716371A0B1B0B160G091G090G090G09N0",
  "014001019AOCX1E0ESGEI543M2KT1G90102BVKI5GEX97M243ESQGAOCX1KT3IH8B0300DVKX97GECX1AOI543",
  "QGXBLM2ESX8RKT4IH08DYW0402JXDIXEHXKAVKX97GECX1AOI543QGXBLM2ESX8RKTXG8XJ4XNC11JimW0111E",
  "XKAVKX97GECX1AOI543QGXBLM2ESX8RKT3IH8EaW0300JXEHXG8XKAVKX97GECX1AOI543QGXBLXDIXT1M2X8R",
  "KTESXNC0JfeW0006IXEHXG8XKAVKX97GECX1AOI543QGXBLM2ESX8RKTXDIXT10IamW0008EZL8X97ZJII5M24",
  "3ZKHESQGVKGEAOCX1KT0E0000EZJIZL8I5GEX97M243ZKHESQGVKAOCX1KT10E0100EI5GEZJIZL8X97M243ZK",
  "HESQGVKAOCX1KT10E0102FI5GEZJIZL8X97M243ZKHESQGVKAOCX1KTZP00F0001FI5GEZJIZL8X97M243ZKHE",
  "SQGVKAOCX1KTZP00F0001FI5GEZJIZL8X97M243ZKHESQGVKAOCX1KTZP00F0001FI5GEZJIZL8X97M243ZKHE",
  "SQGVKAOCX1KTZP00F0006EZL843ZJIZKHX97ESQGVKGEAOCX1M2KTI50E0000EZL8X97ZJII5M243ZKHESQGVK",
  "GEAOCX1KT1AE0100EZL8X97ZJII5M243ZKHESQGVKGEAOCX1KT1AE0105E43AOCX1ESQGZJIM2KTGEI5ZKHX97",
  "ZL8VK0E0000E43ZJIZKHX97ZL8ESQGVKGEAOCX1M2KTI514E0100E43ZJIZKHX97ZL8ESQGVKGEAOCX1M2KTI5",
  "14E01069AOCX1ESGEI543M2KTQG090000AAOCX1ESQFZJI43M2KTGEI51GA010J020A3L8336384371325D235",
  "522247322B50436534304150315041C031CE2217XH41513159415131554254213U2215bK22151221882300",
  "22253F2200C22000eWsWqWcWXgrhWWXsWXtjxkxWWZWYuWZXkibvmtcYuWWZzmWhWXaWWWWuWWamXmYiWiddXr",
  "gqJ0eYYaWeWWWWWYWaWWWWWemWaWWWWWWWnWYWWmWaWWmWYWWeWYaWWaeWXaXYWnWWXYWYeaWWWWWWWWWW00aX",
  "XWWaooWaWXWYmWWWYaeWYmWWWWWYemXaWgWYWWeWXWWaWnYWWYaWWoWnWemWWneXWYaWeXWWYWWW40emYWeWWX",
  "XWWoWepavcfWWXWWeXXWaaWmmYYWeeWXimWWWWWWWWeeWWWWWmWaWaZYWWWW00dpyy//oux/t/y/ul///vtd/u",
  "l/////vklyt/X/x//l/z//t+juZzxt/+x+y/k//+zlz/xt/lz//x///N0009627890A"]
@[expose] def ext_kissat_substitute_binaries : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_substitute_clauses : x64Isa.Hints := _decH #[
  "Z73611121E1G0G2A06200004370305030409680804091604193604090A04040A0A131609340409361A3A0A",
  "09040936040924343408363B0A0908350A09360D061A3A2A4A2A4A2A4A240A0D091A3A240909094B040707",
  "34040407040B1B271B273A1B0B160A091A09H0014001017B2GG919H4C4FDE2AI702007B2GG919H4C4FDE13",
  "70101BB2GG919H4C4FT7O0DEMIPT13BXY0103DV5LAB2GG919HMIT7PT4C4FO0DE14Di0100DB2GG919H4C4FT",
  "7O0DEMIPTXG4LA0DXY0004C919HMIT7O0PTDE4C4FXU3B2GG0CX8000C919HMIT7O0PTDEB2XU3GG4C4F14CX8",
  "106C919HMIT7O0PTDE4C4FXU3B2GG285CX8200C919HMIT7O0PTDE4C4FXU3B2GG2A5CX8204EXU3B2GG919H4",
  "C4FMIZQ5ZP8T7O0PTDE0EbW0000E919HMIT7O0PTZQ5ZP8DE4C4FXU3B2GG14EX8100E919HMIT7O0PTZQ5ZP8",
  "DE4C4FXU3B2GG14EX81068XU3B2GG919H4C4FDE080000EXU3B2GG919H4C4FDEMIZQ5ZP8T7O0PT0EgW0004B",
  "XU3B2GG919H4C4FDEMIZQ5ZP80B0002BXU3B2GG919H4C4FDEMIZQ5ZP80B000A023035231CN2335X92253b1",
  "2253X3232B262C12302B2I2230122C1222301XU51YWzmWiWmWWkWhmWXtWWjyxvtpkWWmXuWkkkyWZmWyZmkY",
  "WWXuWmluXuWvgJ0XWeWWWWaYXWWWWWXWYWmWXWWWWWWWWWYXWWeWWWWWWWWWWaWWWWaYWWWWWWWWW00maWaqWY",
  "WWmYWWWWmXeeWWqWWWWWWWXfWmWammWWXaXaWaYWqWWYXXaWYWWYWW40imWaWWaWdmXmWWpmYa+fypvdWWWWyW",
  "YYckWWmWkWmaWWaWeWXceWvWWW00+/t/sd/x/+/x///+/yld/+Z///////yb+l/o+///ypyt/px+t/pxzzmlv/",
  "/x//N0004627890A"]
@[expose] def ext_kissat_substitute_clauses : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312)]

@[expose] def hint_kissat_substitute : x64Isa.Hints := _decH #[
  "H362B264B1B02261B1B26261B0B161B0I09500140010014E010003000000014E1I1010424EGI0200020202",
  "3R20750mYXWaWeahci30aWWWmeXaWnWWW80YfbaYWemmemem4000X//vjntx/k+/k/k/N000042789"]
@[expose] def ext_kissat_substitute : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_determine_representatives", [i64], [i64]), 184),
   (("kissat_substitute_eliminate_vars", [i64, i64], [.bool]), 1096),
   (("kissat_substitute_binaries", [i64], [.bool]), 440),
   (("kissat_substitute_clauses", [i64], [.bool]), 408),
   (("kissat_sparse_collect_impl", [i64], [i64]), 552),
   (("kissat_search_propagate", [i64], [i64]), 1032)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_tarjan_pop_scc,
    hint_kissat_determine_representatives, hint_kissat_substitute_eliminate_vars,
    hint_kissat_substitute_binaries, hint_kissat_substitute_clauses, hint_kissat_substitute]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_search_propagate", [i64], [i64]), 1032),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_sparse_collect_impl", [i64], [i64]), 552)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute
