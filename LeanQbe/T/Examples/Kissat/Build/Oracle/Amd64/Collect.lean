module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rdi, Reg64.rsi, Reg64.rax, Reg64.r8, Reg64.r13, Reg64.rbx, Reg64.rbp,
  Reg64.r12, Reg64.r15, Reg64.rcx, Reg64.rdx, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.flag CondCode.g), (.gpr Reg64.rdx), (.gpr Reg64.rax), (.gpr Reg64.rsi),
  (.gpr Reg64.r15), (.gpr Reg64.rdi), (.gpr Reg64.rcx), (.gpr Reg64.r9), (.flag CondCode.nz),
  (.flag CondCode.nc), (.flag CondCode.c), (.flag CondCode.l), (.gpr Reg64.rbx),
  (.gpr Reg64.r8), (.gpr Reg64.rbp), (.gpr Reg64.r13), (.gpr Reg64.r12), (.gpr Reg64.r14),
  (.slot 5 .w64), (.slot 3 .w64), (.slot 4 .w64), (.slot 6 .w64), (.slot 2 .w64),
  (.slot 1 .w64), (.slot 0 .w64), (.flag CondCode.ge), (.slot 7 .w64), (.slot 11 .w64),
  (.slot 10 .w64), (.slot 9 .w64), (.slot 12 .w64), (.slot 8 .w64)]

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

@[expose] def hint_kissat_collect_lit_rank : x64Isa.Hints := _decH #[
  "A6001023303023303030310013001000dXu7000X80XZWu10///yF00000"]
@[expose] def ext_kissat_collect_lit_rank : List (SigEntry × Nat) := []

@[expose] def hint_kissat_flush_binary_watches_range : x64Isa.Hints := _decH #[
  "ZF340415131617183303090A09A3020A0B330B2943033202000330210C12030B4D190E0B030B2F09030B0F",
  "0B030B5G030B0F0F0B0640210C1F0B300B030B0609030B06030B0F0B4G030B0F0B030B0609030B06030B13",
  "0E0AA30E0A0B330B0303121H0B0H0B130A0317070A030317070AH0A4I84A5NJCKE6ELG75MI80A0000A84I8",
  "4IA5NJCKE6ELG75M13A0100A84I84IA5NJCKE6ELG75M13A010614I010000A4I84A5NJCKE6ELG75MI81HA01",
  "02DXMNA5NJCK84G75M4IXHHI8E6ELXR21OD0104D4I84A5NJCKE6ELXHHY72XMNG75MI81GD0100EA5NJCK84Y",
  "72G75M4IXHHI8Y8PY6OELXMN23GE0209IYBGA5NJCK84Y72G75M4IXHHI8Y8PY6OELXMNYA3Z7FYED1EIcWW01",
  "05HYBGA5NJCK84Y72G75M4IXHHI8Y8PY6OELXMNYA3Z7F0HYWW0002IA5NJCK84Y72G75M4IXHHI8Y8PY6OELX",
  "MNYA3YBGYEDZ7F0IcWW0007HA5NJCK84Y72G75M4IXHHI8Y8PY6OELXMNYA3YBGYED0HYWW0007E4I84A5NJCK",
  "E6ELG75MI8XHHY72aPGXMN0E0000E4I84A5NJCKE6ELXHHY72aPGXMNG75MI813E0100E4I84A5NJCKE6ELXHH",
  "Y72aPGXMNG75MI813E0108000000014I01000T0200102362723416233322353XS232332243141303135413",
  "03132413031304131313041313130225222303E22149221472214C2214B2243M2210722147221462214722",
  "1082214922147221462214XD22320XWXXWWgWZWWrgrmWWWWWWWZcWWWWWZmWWilWWZsWWWuWbmWWikXvuiXmW",
  "grguWXwr90mWWWaaWXWYWWWWWXYWmYWYWWmmaWmeaWYXWaYWWeXWXWWWWYXWWWWWmXWWWWWWmWW00eWeaYYWWm",
  "XeWWWWeXWfXaXWWeeYefaYWemmYXWWamoWoeXWemmeWWmeWqWWWWgeWW00aeXWaWWWmaWWWWYWXYWWWWWWmWWW",
  "ZWWXoWeWeWWmWWWYWumWWmYWWWeWWWW00ll/ltvv/+lyd////dy/byty//ldvlbtx/a+/xy//och+Xlz/a+/l/",
  "+/d+Z////Xl//V00076678509"]
@[expose] def ext_kissat_flush_binary_watches_range : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_rewatch_clauses_range : x64Isa.Hints := _decH #[
  "bB4I1D1H6B4F0A353001033808033303030314043E3E30010E3E0E0E360606061B0208030B190233033633",
  "3C33300103380803330303034E3E3Q30010E3E0E0E3E0E0E0E1B0208030B1936033E33243602050703030A",
  "030E091B0E080B0E0E080B2E082E0E38080E090E0A5E03080A304003030A0300030A530E240403030A0307",
  "091B0E080B0E0E080B2E08270732020709020A56030F070B020A304003030A0300030A53070F070B2F070B",
  "Q0013001005CHAD8I4G6J175010174GCHAD8I6JOFK707X00018CHADT58IK7OF4G6J188X410294GK78IXJ4A",
  "DCH6JOFT5129i01009CHADXJ4T58IK7OF4G6J32839Y8300CCHADXJ4T58IK7OF4G6JXM3XL8XK21ECY810384",
  "GK78IXJ4ADCH6JOF08a000184GCHAD8I6JOFK7XJ4138X010094GCHAD8I6JOFK7XJ4Z0609X000294GCHAD8I",
  "6JOFK7XJ4Z06189X010294GCHAD8I6JOFK7XJ4Z0633289X0300D4GK78IXJ4ADZ06OFCH6Ja13a38a22a8E0D",
  "aY0002C4GK78IXJ4ADZ06OFCH6Ja13a38a221ECY0104C4GCHAD8I6JbKNOFbT5bR6bRObN4bNP0CZw000014G",
  "010001D4GCHAD8I6JbKNOFbT5bR6bRObN4bNPbS20Ddw0002G4GCHAD8I6JbKNOFbT5bR6bRObN4bNPbU7bS2c",
  "3Mc230Ghw0000G4GCHAD8I6JbKNOFbT5bR6bRObN4bNPbU7bS2c3Mc230Ghw0006L4GCHAD8I6JbKNOFbT5bR6",
  "bRObN4bNPcREcGKbU7cPRcH8cHLbS2c3Mc230LfZw000778ICHAD4G6JbKNOF07Y000014G010001BCHAD8I6J",
  "bKNOF4GbR6bROe1PbT50Bz0002ECHAD8I6JbKNOF4Ge24bT5e1Pe63bR6bROe7K0Ecn0000ECHAD8I6JbKNOF4",
  "Ge24bT5e1Pe63bR6bROe7K0Ecn0007ICHAD8I6JbKNOF4GeV7eKEe24eTLbT5eL8e1PbR6bROe7Ke630IXvX00",
  "0S040A2051C235BcC23023231122323A421122012364F4211220623344434C2C30237C3224652244522B3B",
  "22C4C22B3A22C652234522B36421122042302D233AS234B322A3522A0X02230D22B3522300XaWeWWdiWWWX",
  "ykWWWzmWyvWWWWWWWmWkuWWWZuyWXxWXvoWWWWWWXxdXvuWWXukXukdWZmyZtXxnudWWWZmyZtWWydWzukZ+L0",
  "mXYWWXYXWaXWmmWWaWWWYmWagWWYWWYaYWeYXWWWeWWWbWWemWWWWWWYaWWWWWWWmWWWWWWWWaWWaeWWWWWWWW",
  "WWWWYWWW00eWXWWWnWmYWmeeWWYeWWWeYYXYWWWWXYXWaXWmWWamWWWmaaYaWWWWWXYWWWWgWmWWWWWqWYWWWW",
  "YaWWWWqWWWWWbWXWaW00YWWeZaeWWWiYaYWinYieWWWWWXWWWcemWWWuaeWvYaumWWWWWYWvZWyuWWeucWeYZm",
  "nmiWpWfmeZmWWnmiWpoaiZWaucWW00l/d/y//+j+/x+/dd//vd///lxxzx////yxz/tz+l//ol//+/ttxt////",
  "/zvd///Z+/////+d/x////xol//+d/////n/z/t/V00096678509"]
@[expose] def ext_kissat_rewatch_clauses_range : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_rewatch_arena_impl : x64Isa.Hints := _decH #[
  "001020B2000000000300000"]
@[expose] def ext_kissat_rewatch_arena_impl : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hint_kissat_flush_binary_watches_impl : x64Isa.Hints := _decH #[
  "Z12808131I16171E3303090A09A3020A0B330B29430332020003302113302C1503020B4F19030B0D0D0B04",
  "40211D0B04402C100D0B300D0B030B0409030B04030B0D0B4G030B13040AA3040A0B330B000303121H0B0H",
  "0B130A0317070A030317070AK094O78D6DN9PBIMJF7HE090000978HE4OD6DN9PBIMJF71390100978HE4OD6",
  "DN9PBIMJF713901062434O02000094O78D6DN9PBIMJF7HE1H90102CXLKHE789PBIMJF7D6DNXGH4OXQ213C0",
  "102CXLKHE789PBIMJF7D6DNXGH4OXQ21LC0104CD6DNXGHXLKYG2F74O789PBIMJHE1GC0100EHEYE578YFMYD",
  "L9PBIMJYG2F7DNXGHXLK4O23GE8203IYJG9PBI78MJYG2F7DNXGHXLKYI34OYRDYMFYE5HEYFMYDL14IYiW010",
  "3IYJG9PBI78MJYG2F7DNXGHXLKYI34OYRDYMFYE5HEYFMYDL14IYiW0105HYJGHEYE578YFMYDL9PBIMJYG2F7",
  "DNXGHXLK4OYI3YRD0HYWWG000IHEYE578YFMYDL9PBIMJYG2F7DNXGHXLK4OYI3YJGYMFYRD0IcWW800AHHEYE",
  "578YFMYDL9PBIMJYG2F7DNXGHXLK4OYI3YJGYMF0HYWW8002D4O78D6DN9PBIMJF7HEXGHYG2aFGXLK0D0000D",
  "D6DNXGHaFGXLKYG2F74O789PBIMJHE13D0100DD6DNXGHaFGXLKYG2F74O789PBIMJHE13D0106C4O78D6DN9P",
  "BIMJF7HEXGHYG2aFG0C000300000002464O02000Q8231102321022B15230322353XS233382230541303436",
  "4130343222301412034204121342041313432225312363B2212G2220K2220S2212122115221262212G2212",
  "XF223392231H22110XWXXWWbWWWuWbgriWWWvmWWWWWWyWWilWWcdmWXiWWuyWikXvuiXmWgrguWXwr90mWWWa",
  "YWWWeWmWWWWWemWaaXWaWWXWWXWaeWmYXWWWWYWmXWWWWWmXWWWWWWmWW00eWeaYXWWYaWgWWWWYWeWYYWoYeX",
  "WoWmmYWeeXWoWeXXWWmmeWWmeWqWWWWgeWW00YWeWeXWWWaXWWemWWWWaWaWWWZWWWXmWWaWWWaWWYWumWWmYW",
  "WWeWWWW00ll/ltvy//xp/X////v/d/xv+hvlz+Z++/x/llz+h/lzz/++/l/+/d+Z////Xl//V00076678509"]
@[expose] def ext_kissat_flush_binary_watches_impl : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_flush_binary_watches : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_flush_binary_watches : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_impl", [i64], []), 264)]

@[expose] def hint_kissat_sparse_sweep_clause : x64Isa.Hints := _decH #[
  "c1631F121I1D0202040409070A165E066E066E066E03060A1B07165E030B070H0H251G0G09233304040B40",
  "040B3039010E0B04380E0B100000082D3H02020F0F0703030A131I091B060E0B16060E0B3E1G2606350506",
  "090I092203080A3005130903000I0925062603030A131G091B07020B1707020B37122E0E3I0I0E090G0922",
  "03380A300I130903000G092I0E7D03030A1857073E0E00032B0607070B030AA3020A0B330B06A33C000707",
  "1A320A02291E0D1F1H1G06086912090220290202B207Q001700101377K2M41331100377K2M41331100377K",
  "2M4133110544PCFAO6N1840100BE2YF5IDYCH4PCFAO6N77GIYIG28EBe0201FYK8E2YF5IDYCH4PCFAO6N77G",
  "IYLEYQ3YIGYR40Fqm0003EE2YF5IDYCH4PCFAO6N77GIYLEYK8YQ3YIG0Eae0009444ZUDa6Fa2H04E00014P0",
  "10001544a2Ha6FZUDa4205U002844a2Ha6Fa77a42aC3ZUDaEI08YM000844a2Ha6Fa77a42aC3ZUDaEI08YM0",
  "06C44a2Ha6Fb96aTEa77b75a42aVGZUDaEIaC30Cs6006144010000244ZUD022001444ZUDa2Ha6F04E00274",
  "4c56a6FcA3ZUDa2HcCG07XK000744c56a6FcA3ZUDa2HcCG07XK006B44d7EcR7c56d5Ia6FcT2ZUDa2HcCGcA",
  "30BjG009444eG8eBDf26040000644eG8eBDf26eSEf471360100644eG8eBDf26eSEf4713601070000003944",
  "g63gVHh1GgD7h26gTFgRDgQE092002844g63gVHh1GgD7h26gTFgRD08200O040820214232B522B2YD221244",
  "302313Y142312B292220C2220F230222220Y3230222220E23021222002220F23021222002220YB23021222",
  "002220Z02220342312B2B22200xZkziZZWalibfcZoWkvaohmXmWgrguWWuddwWkWkXmWWmdWkWuWkjiWYWWWq",
  "WmWiWWaXuWZWXvrmWeWWYmWkuWWdWWdZmXyWkWhWW/WWX/Z+dylmWWgL0mXWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWaWXWmeaWXeWWWWmWXYWWWWWWWWWWW00aWmmWWWeeaYmWWWWWeWqW",
  "WWWnXXWWWmWWWWYaYWeaWWXaWWWXWaaYXWWWWnWmYXWWamWWWaWmmeaWWWrYWWoeaYYWaWYWWeWWnWWWWWWWWn",
  "WW00XWWWWWWWWXaWWWWWWWeWWWWWmYWWWeeeWZYWeWWWWnWWWXYWWencaWWWWWWWmWWaeWWWemXYaumWWWWWWY",
  "WceWWZmWXWmWaWdWmeWgmWmrnhYsbeWgW00l//////tt++////lltu//////d+Z///+jyz//+/////vtx/lp//",
  "yp///z/ttxz///+j+/xy//ol///t++/lt//+Xv/+fltxx/t/x//d/+y///////+j//V00036678509"]
@[expose] def ext_kissat_sparse_sweep_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_rewatch_arena : x64Isa.Hints := _decH #["001020B2000000000300000"]
@[expose] def ext_kissat_rewatch_arena : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hint_kissat_move_redundant_pass2 : x64Isa.Hints := _decH #[
  "X76I12140H0H0918080E3202020F0707090A094424242403040A0B44030B1933030B2F1E160B0B0G603435",
  "G770300009COEP8DAI5G4N7K65GH1690101DAI5G8D4N7K65I6R2GHLECOSFEP0Dm0000FCOSFEP8DI6LER2U7",
  "K8AI5G4N7K65GH13FX0100FCOSFEP8DI6LER2U7K8AI5G4N7K65GH13FX0106CCOEP8DAI5G4N7K65I6R2GHLE",
  "0CYW00050806409B0520318630231B33A12323Y922A1922320mXaiZnWdWWivpmWWdWWL0mWXWaaWYWWWWWXW",
  "WWW00eWWmYYWXeWWWWqmWWe00aXmWWWaWWWWWapWY00Ztd/+/xv/yd///+Y///lV00046678509"]
@[expose] def ext_kissat_move_redundant_pass2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_buffered : x64Isa.Hints := _decH #[
  "a55516171F0B3E0E0I34040719090808090A094222222203020A0B42030B19091E3E02020B030B31030B2E",
  "0E00030B032I0I0D0B0808090A094222222203020A0B42030B190E0D0B091H320H0H0B030B31030B220200",
  "030B3E0D0B0I0E0D0B2607020H0H091E0E0D3404040F0808090A094727272703070A0B47030B1933030B2F",
  "1D120B0B0II047G434L6K2I54020077G954L6KDNB6FF3DPO70302DJO7G954L6KDNB6FFHDS7I4IPMI0DaW00",
  "01EJO7G954L6KHDS7IPMIDNQ4B6FFX180EXe0000FJO7G954L6KHDS7IPMIQ4X18LEDNB6FF13Fu0100FJO7G9",
  "54L6KHDS7IPMIQ4X18LEDNB6FF13Fu0107EJO7G954L6KHDS7IPMIDNQ4B6FFX1813EXe0108FIP7G954L6KHD",
  "S7JOZ18MIQ4DNB6FFLE0FXm0000FQ4IP7G954L6KHDS7JOMIZ18LEDNB6FF13Fm1100FQ4IP7G954L6KHDS7JO",
  "MIZ18LEDNB6FF13Fm1108DIP7G954L6KDNB6FFHDS7JOZ18MI0DaW0000FIP7G954L6KHDS7JOZ18MIQ4DNB6F",
  "FLE13FXm01094434Lb6I6K0400009b9ObAP7Gb86b6I4L6Kb75bCH1290101Db86b6I7G4L6Kb75bE2bN4bCHb",
  "HDb9ObOFbAP0Dm0000Fb9ObOFbAP7GbE2bHDbN4bQ8bGEb86b6I4L6Kb75bCH13FX0100Fb9ObOFbAP7GbE2bH",
  "DbN4bQ8bGEb86b6I4L6Kb75bCH13FX0106Cb9ObAP7Gb86b6I4L6Kb75bE2bN4bCHbHD0CYW000M0634105A03",
  "18432A33B16302140314F2230YH228282220A22340230002231XI22313223402314U22B2B2231422340231",
  "42223132234023146430B31AYB22A1922340YWanmkaWyWXpckWWWyWWWWWyWcWkWXuWWmZmWcivuWWWcWWiWy",
  "WZmXWdWWivpmWWYdWYL0YWWaWmmWeWWWWWaWWWWaWmWmWeWeWWXWYWXWWWWWWmeWXWWmWmWWaaWYWWWWWXXWWW",
  "W00XWWYWeeWbWWWWYoWWXWYWeWfWamamWenXWWqWWWWgeaWWoWfWfWWoYWXeWWWWqmqWWe00mcWWWWmWWWWWoi",
  "WeWWWiWoWYWWyWWWWWYWWWWWYWYWXaWaWXuWWWWaWWWWWaWpaW00ky//x/ld/m////uh//z/v/d/b/o/o//kjy",
  "/+Z////Xlp/+h/b/b/+xv/yd///+Y+t//lV00056678509"]
@[expose] def ext_kissat_move_redundant_buffered : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_clauses_to_end : x64Isa.Hints := _decH #[
  "N470B93030318060E040B102A0E2A0B534403040B13071740000000044D5F62871E4010044D5F628724E40",
  "20545F4D62871440101040720610nWaXzumuuWaluH0YWWWWWWeWWW00XWWWbXYaWWW40YWeauWWWWnce00d//",
  "y///qyxp///N0000267"]
@[expose] def ext_kissat_move_redundant_clauses_to_end : List (SigEntry × Nat) :=
  [(("kissat_move_redundant_buffered", [i64, i64, i64, i64], []), 88)]

@[expose] def hint_kissat_sparse_collect_impl : x64Isa.Hints := _decH #[
  "aD2H13171G1I2E2014090B270B62190B02030B080B200713190703030B373219070302030B2B720B253703",
  "040803030B6404040B19081B39030B080808080818190B07020B10000000040302027909183803030B070B",
  "31070B260600070B070919030319090307000E034F040F0B7B5B434E030E0B47A3020A0B330B800B1B434E",
  "030E0B47A30E0A0B330B291303T0013001008464O6HHSEIAT8UCG2458020496HM4EI464OHSAT8UCG235902",
  "008464O6HHSEIAT8UCG0800009464O6HHSEIAT8UCGM423890206A6HM4XD5EI464OHSAT8UCG13A0100B6HM4",
  "XD5EI464OHSAT8UCGXH30BXW0002C6HM4XD5EI464OHSAT8UCGXV2XO30CXW00024464O6HHS4FEKL40400546",
  "4OY7V6HHS6FEKLMX0506009464OY7V6HHSEIAT8UCG7DFEKLMX0907009464OY7V6HHSEIAT8UCG7DFEKLMX09",
  "0702JYBFYCEYDKYELYFMYGX0464OHS6HEIY7VYL5ATYAD8UCGYP7YH218JaaW0103MYR4YRNYS8YBFYCEYDKYE",
  "LYFMYGX0464OYL56HYADYP7HSEIYH2AT8UCGY7V13MoW0100LYBFYCEYDKYELYFMYGX0464OHS6HEIY7VYL5AT",
  "YAD8UCGYP7YH2ZD3YS80LaaW0009HYDKYFMZRNYGX04OY7V6HHSEIAT8UCGa74YBFYELYCEYL50HYWW0001KYD",
  "KYFMZRNYGX04OY7V6HHSEIAT8UCGa74YBFYELYCEYL5aA2a8JYAD17KgWW010ACZRNYGX04OY7V6HHSEIAT8UC",
  "Ga74YBF4EKLMC04035464OcDLcCKcAF0500008464OcDLcCKcAFcBE6HHS0800026464OcDLcCKcAF6H1E6010",
  "11d1713101001d1713101037dQX0464OY7VdLFdOLdNK070000AdQX0464OY7VdLFdOLdNKdME6HHS0A000584",
  "64OdOLdNKdLF6HdQX0Y7V1E801015dQX0464OY7VdLF0500006dQX0464OY7VdLFeI713601006dQX0464OY7V",
  "dLFeI7136010X102311C63B43AA393YK23C20222C1C2113391303433633830C211339130343363383E2353",
  "863223732355437222212237X0432C30402023N2240123530224002240H2219822CAS22361433A36332343",
  "522110221104240211082402111313830424021104240211X5223312234XG2211S223312234XA40A32381a",
  "L51iXmWgrgvgmWlkWmWiXmWgrgvgmWlkWmWWWWWeWaWWcWkWXuWtkWWWWeWWdWYX/WZsWWWWbxWWbWWWWh+WWn",
  "pgL0mXWWWWWWWmWWeXbWmXWWWWWWWmWWeXWWeWWWWmWmWeWeWWYWWWWWWWWWmeWWWWWWWWeWmWaWmaWmWWWXaa",
  "WW00meWqWWWWWWeWWaWmmeWqWWWWWWeWWaWmWaWWmWfWfWamamWfWWWrfYmWWeaamWeWWmmaWeWYWeYWfYmWmo",
  "YWW00mYWWWeWWYXcWWWWWmYWWWeWWYXcWWWWXWWWWWWWoWYWWyWZceWWuWWmXWWavWXoWWXWWvWmWWWWeXoWWW",
  "WW00Z+/d+Z//////d//t++/d+Z//////d//t+//tzw//j/b/o/o//j//+Wiw/+lltsX/d/+k/p/l/v/lx/Ww/+",
  "khx//V000E6678509"]
@[expose] def ext_kissat_sparse_collect_impl : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_range", [i64, i64], []), 264),
   (("kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64]), 312),
   (("kissat_move_redundant_clauses_to_end", [i64, i64, i64], []), 120),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hint_kissat_mark_reason_clauses_impl : x64Isa.Hints := _decH #[
  "R401D1H1G1E131F1I17072B3303030B39130B03020A22080202071B3000000018GE54MIEGCHKFAD4617801",
  "019GE54MIEGCHKFAD46T70900000XWcWYdWicgrgJ0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW00Zv//",
  "dllt/l///N0000567850"]
@[expose] def ext_kissat_mark_reason_clauses_impl : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sparse_collect : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_sparse_collect : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 536)]

@[expose] def hint_kissat_mark_reason_clauses : x64Isa.Hints := _decH #[
  "R401D1H1G1E131F1I17072B3303030B39130B03020A22080202071B3000000018GE54MIEGCHKFAD4617801",
  "019GE54MIEGCHKFAD46T70900000XWcWYdWicgrgJ0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW00Zv//",
  "dllt/l///N0000567850"]
@[expose] def ext_kissat_mark_reason_clauses : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_kissat_collect_lit_rank,
    hint_kissat_flush_binary_watches_range, hint_kissat_rewatch_clauses_range,
    hint_kissat_rewatch_arena_impl, hint_kissat_flush_binary_watches_impl,
    hint_kissat_flush_binary_watches, hint_kissat_sparse_sweep_clause,
    hint_kissat_rewatch_arena, hint_kissat_move_redundant_pass2,
    hint_kissat_move_redundant_buffered, hint_kissat_move_redundant_clauses_to_end,
    hint_kissat_sparse_collect_impl, hint_kissat_mark_reason_clauses_impl,
    hint_kissat_sparse_collect, hint_kissat_mark_reason_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect
