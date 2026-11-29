module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r14, Reg64.rdi, Reg64.rsi, Reg64.rax, Reg64.r8, Reg64.rbx, Reg64.rbp, Reg64.r12,
  Reg64.r13, Reg64.r15, Reg64.rcx, Reg64.rdx, Reg64.r9]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.g), (.flag CondCode.z), (.gpr Reg64.rdx), (.gpr Reg64.rax), (.gpr Reg64.rsi),
  (.gpr Reg64.r15), (.gpr Reg64.rdi), (.gpr Reg64.rcx), (.gpr Reg64.r9), (.flag CondCode.nz),
  (.flag CondCode.nc), (.flag CondCode.c), (.flag CondCode.l), (.gpr Reg64.rbp),
  (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r8), (.gpr Reg64.r13), (.gpr Reg64.r14),
  (.slot 5 .w64), (.slot 3 .w64), (.slot 4 .w64), (.slot 6 .w64), (.slot 2 .w64),
  (.slot 1 .w64), (.slot 0 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 11 .w64),
  (.slot 10 .w64), (.slot 9 .w64)]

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
  "A6001023303023303030310013001000kXu7000X80YcWu10///yF00000"]
@[expose] def ext_kissat_collect_lit_rank : List (SigEntry × Nat) := []

@[expose] def hint_kissat_flush_binary_watches_range : x64Isa.Hints := _decH #[
  "Z0340415131617183303090A09A3020A0B330B2943033202010331200C12030B4D19060B030B2E090E0B5F",
  "130B0E0E0B0641200C1E0B310B0609060E0B4F0E0B060906130B1B030A0BA30G0A0B330B0303121H0B0H0B",
  "130A0317070A030317070AJ0A4I84A5NJCKE6ELG75MI80A0000A84I84IA5NJCKE6ELG75M13A0100A84I84I",
  "A5NJCKE6ELG75M13A010614I010000A4I84A5NJCKE6ELG75MI81HA0102DXMN4IXHHI884A5NJCKG75ME6ELX",
  "R21OD0104D4I84A5NJCKE6ELXHHY72XMNG75MI81FD0100E4IXHHI8Y8P84Y6OA5NJCKG75MY72ELXMN23FE02",
  "02F4IXHHI8Y8P84Y6OA5NJCKG75MY72ELXMNYA31FF0105IYBF4IXHHI8Y8P84Y6OA5NJCKG75MY72ELXMNYA3",
  "Z4EYED16IcWW0105F4IXHHI8Y8P84Y6OA5NJCKG75MY72ELXMNYA31FF0100HYBF4IXHHI8Y8P84Y6OA5NJCKG",
  "75MY72ELXMNYA3Z4E0HYWW0002I4IXHHI8Y8P84Y6OA5NJCKG75MY72ELXMNYA3YBFYEDZ4E0IcWW0004H4IXH",
  "HI8Y8P84Y6OA5NJCKG75MY72ELXMNYA3YBFYED0HYWW0004E4I84A5NJCKE6ELG75MI8XHHY72aBFXMN0E0000",
  "E4I84A5NJCKE6ELXHHY72aBFXMNG75MI813E0100E4I84A5NJCKE6ELXHHY72aBFXMNG75MI813E0108000000",
  "014I01000L0200102362723416233322353XR2323422431413031354130313241303130413131304131313",
  "0225222303E2214N2214B2243M2210I2210M2214XE22320YWYYWWqWcWXgrhWWWWWWciWWWyWWZZuWWkuWuWb",
  "mWWikXvuiXmWgrguWXwr90XWWWWeeWYWaWWWWWXYWnWWXWeoXWWmeXWmWYaXWWWWYXWWWWWmXWWWWWWmWW00mW",
  "meaaWXWYmWWWXenWemWWmafWmYaaWmeWXYWoeXWemmeWWmeWqWWWWgeWW00emYWeWWXWaWWWeYaWWWaWWWWuWW",
  "cemeWWmWWWYWumWWmYWWWeWWWW00+/+/lpp/y/ul///ycy/k//+/tj+/vdt+/d/yh+Xlz/a+/l/+/d+Z////Xl",
  "//V00076567809"]
@[expose] def ext_kissat_flush_binary_watches_range : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 136)]

@[expose] def hint_kissat_rewatch_clauses_range : x64Isa.Hints := _decH #[
  "b84I1F1H236B4D0A333001033808033303030314043G3G30010G3G0G0G3G0G0G0G1B0608030B1903063G33",
  "300103380803330303034G3G30010G3G0G0G3G0G0G0G1B0608030B1903063G33243602050703030A030G09",
  "1B0G080B0G0G080B2G082G0G38080G090G0A5G03080A314103030A0301030A530G220403030A0307091B0G",
  "080B0G0G080B2G08270738080709080A56030D070B080A314103030A0301030A53070D070B2D070BO00130",
  "010074ECHAF8IF3FQ6J177010184ECHAF8IFQ6JRDN708Y00028CHAF8IN7RD4EFQ6J188G1029CHAFXM44EN7",
  "8IRDFQ6J169Y01009CHAFXM48IN7RD4EFQ6J36839X0300CCHAFXM48IN7RD4EFQ6JXP3XO8XN61GCX01039CH",
  "AFXM44EN78IRDFQ6J09Y00019CHAFXM44EN78IRDFQ6J189Y010294ECHAF8IFQ6JRDN7XM4169Y01009CHAFX",
  "M44EN78IRDFQ6J33689Y0300CCHAFXM44EN78IRDFQ6JZO3ZQ8ZP61GCY0104D4ECHAF8IFQ6Jb4NRDbD5bB6b",
  "BOb74b7P0Ddq000014E010001E4ECHAF8IFQ6Jb4NRDbD5bB6bBOb74b7PbC20Elq0002H4ECHAF8IFQ6Jb4NR",
  "DbD5bB6bBOb74b7PbE7bC2bJMbI30Htq0000H4ECHAF8IFQ6Jb4NRDbD5bB6bBOb74b7PbE7bC2bJMbI30Htq0",
  "006M4ECHAF8IFQ6Jb4NRDbD5bB6bBOb74b7PcBGc0KbE7c9Rc18c1LbC2bJMbI30Modq000784E8ICHAFFQ6Jb",
  "4NRD08a000014E010001CCHAF8IFQ6Jb4NRD4EbB6bBOdH2bD50CXw0002FCHAF8IFQ6Jb4NRD4EdI4bD5dH2d",
  "M3bB6bBOdN70FjY0000FCHAF8IFQ6Jb4NRD4EdI4bD5dH2dM3bB6bBOdN70FjY0007KCHAF8IFQ6Jb4NRD4EeF",
  "7e4GdI4eDLbD5e58e5PdH2bB6bBOdNKdM30KdYY000S040A2071F438335BbH2302323112232362364342112",
  "20H4211220623344434C2C30237C3224652244522B3B22C4C22B3A22C652234522B364211220X9233A4230",
  "C0234C322A3522A0M22C0N22C3522300YeWmWWkuWWWZuyWWXxWXvoWWWWWWXWWzmWWWdnuWZsWZpaWWWWWWZs",
  "kXuWWWyZmkyWyZmkydWWWZmkXxmWyZmkyZm/sL0XWYaWWYaYWeYXXWWWeWWWaWWeqWWaWWaeaWmaYWWWmWWWeW",
  "WnWWWWWWWnWWWWWWWWWWWWWWYaWWWWWWWWWWWWXWWWW00mWYWWXYXWaXWmmWWamWWWmaaYaWWWWYaYWeYXWWWf",
  "WWWXWeeaeWWWWWemWWWYmWWWWYmWWXYWWWWgWWWWWYmWmXWW00aWWmcemWWWuaeaWvYaumWWWWWYWWWinWWWXm",
  "emXoafnWWWWWWaXocWyWWaiXmYkaiXmYiZmWWnmcWfvaiXmYiXmWW00/+l/v//yxz/tz+kl//ol//+/ttxt///",
  "/vtx/lxy///a///z/lltl/////kf///u/////u///zvd///Z/////u/+/z//V000A6567809"]
@[expose] def ext_kissat_rewatch_clauses_range : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_rewatch_arena_impl : x64Isa.Hints := _decH #[
  "001020B2000000000300000"]
@[expose] def ext_kissat_rewatch_arena_impl : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hint_kissat_flush_binary_watches_impl : x64Isa.Hints := _decH #[
  "YU2808131516171G3303090A09A3020A0B330B29430332020103312013312C1304020B4D19030B0F0F0B04",
  "41201F0B04412C110F0B310F0B040904130B0F0B4E030B1B030A0BA3040A0B330B010303121H0B0H0B130A",
  "0317070A030317070AL094I78D6DN9OB5MJF7HG090000978HG4ID6DN9OB5MJF71390100978HG4ID6DN9OB5",
  "MJF7139010614I01000094I78D6DN9OB5MJF7HG1H90102CXLKHG789OB5MJF7D6DNXGH4IXQ213C0102CXLKH",
  "G789OB5MJF7D6DNXGH4IXQ21LC0104CD6DNXGHXLKYG2F74I789OB5MJHG1EC0100EHGYEP78YFMYDL9OB5MJY",
  "G2F7DNXGHXLK4I23EE8203IYJE9OB578MJYG2F7DNXGHXLKYI34IYRFYMDYEPHGYFMYDL14IYiW0103IYJE9OB",
  "578MJYG2F7DNXGHXLKYI34IYRFYMDYEPHGYFMYDL14IYiW0105HYJEHGYEP78YFMYDL9OB5MJYG2F7DNXGHXLK",
  "4IYI3YRF0HYWWG000JHGYE4YEP78YFMYDL9OB5MJYG2F7DNXGHXLK4IYI3YJEYMDYRF0JiWWG005FHGYEP78YF",
  "MYDL9OB5MJYG2F7DNXGHXLK4IYI31EF8103HHGYEP78YFMYDL9OB5MJYG2F7DNXGHXLK4IYI3YJEYMD0HYWW80",
  "02D4I78D6DN9OB5MJF7HGXGHYG2aCEXLK0D0000DD6DNXGHaCEXLKYG2F74I789OB5MJHG13D0100DD6DNXGHa",
  "CEXLKYG2F74I789OB5MJHG13D0106C4I78D6DN9OB5MJF7HGXGHYG2aCE0C0003000000014I01000L0200182",
  "3216231322353XR2333922315413034364130343222311412034204121342041313432227314362303B221",
  "2G2221K2221F2220K2212G2212XG22330mWmmWYmWWiWYrgsWWWciWWWWWyWWilWWcdmWXiWWuyWikXvuiXmWg",
  "rguWXwr90eWWWYXWWWaWeWWWWWYaWXXWemWXWWXWaeWmYXWWWWYWmXWWWWWmXWWWWWWmWW00aWaYXWmWXYWbWW",
  "WWYnYWWmmaeXWoWmmYWeeXWoWeXXWWmmeWWmeWqWWWWgeWW00XWaWaWmWWYWeWYaWWWaWaWWWZWWWXmWWaWWWa",
  "WWYWumWWmYWWWeWWWW00dt/txy+l/zv/m////ujv/++ltlz+Z++/x/llz+h/lzz/++/l/+/d+Z////Xl//V000",
  "76567809"]
@[expose] def ext_kissat_flush_binary_watches_impl : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 136)]

@[expose] def hint_kissat_flush_binary_watches : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_flush_binary_watches : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_impl", [i64], []), 248)]

@[expose] def hint_kissat_sparse_sweep_clause : x64Isa.Hints := _decH #[
  "c0631D121I1F0202040409070A165G066G066G066G03060A1B07165G030B070E0E251H0H09233304040B41",
  "040B313900043G180B1101010G2F3E02020D0D0703030A131I091B060G0B16060G0B3G1H2606350506090I",
  "092203080A3105130903010I0925062603030A131H091B07020B1707020B37122G0G3I0I0G090H09220338",
  "0A310I130903010H092I0G7F03030A1857073G0G01032B0607070B030A0BA3020A0B330B06A33C0107071A",
  "320A02291G0F1D1E1H06086912090221290202B207R001700101377K2M41331100377K2M41331100377K2M",
  "4133110544PCDAO6N1G40100BE2YF5IFYCE4PCDAO6N77YIHGI2G8Be0201FYKGE2YF5IFYCE4PCDAO6N77YL8",
  "YQ3YIHGIYR40Fom0003CE2YF5IFYCE4PCDAO6N77YIHGIYL81GCe0100ECDGIIFE2YF5YCE4PAO6N77YL8YKGY",
  "Q3YIH0Eam0008444ZTFa5Da1E04E00014P010001544a1Ea5DZTFa3205U002844a1Ea5Da67a32aB3ZTFaDI0",
  "8YM000844a1Ea5Da67a32aB3ZTFaDI08YM006C44a1Ea5Db86aSGa67b65a32aUHZTFaDIaB30Cs6006144010",
  "000244ZTF022001444ZTFa1Ea5D04E002744c46a5Dc93ZTFa1EcBH07XK000744c46a5Dc93ZTFa1EcBH07XK",
  "006B44d6GcQ7c46d4Ia5DcS2ZTFa1EcBHc930BjG009444eF8eAFf16040000644eF8eAFf16eRGf371360100",
  "644eF8eAFf16eRGf3713601080000003944g63gVEh1HgD7h26gTDgRFgQG092002844g63gVEh1HgD7h26gTD",
  "gRF08200O040720214232B522B2YD221244302313XU42312B292220C2220F230222220Y3230222220E2302",
  "1222002220F23021222002220YB23021222002220Z32220342312B2B22200xZkziZZWalibfcZoWkvaohmXm",
  "WgrguWWZWy/eXuXucWWYWyXuZWXvrmWeWWYmYWXmWWmdWWiWdcsWXWWWgWXxWWWkWdZmXyWkWhWW/WWX/Z+dyl",
  "mWWgL0mXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmWWmeaWXeWWWWmWX",
  "YWWWWWWWWWWW00aWmmWWWeeaYmWWWWWeWqWWWWgaaaWWYWWWWWemeXWmWWamWWWaWmmeaWWWYaYWeaWWoWWWWm",
  "YYXWmWWYqeWYeaYYWaWYWWeWWnWWWWWWWWnWW00XWWWWWWWWXaWWWWWWWeWWWWWmYWWWeXXWWieXWWWWYaWWWa",
  "eWXYaumWWWWWWYWWWnWWWXYWaepYWWWWWWWeWvWWWdWXWmWaWdWmeWgmWmrnhYsbeWgW00l//////tt++////l",
  "ltu//////d+Z////Xtpt//x/////c/lz+l//ol///t++/lt///vtx/lp/+f///+/xxz+///udd/vltxx/t/x//",
  "d/+y///////+j//V00036567809"]
@[expose] def ext_kissat_sparse_sweep_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_kissat_rewatch_arena : x64Isa.Hints := _decH #["001020B2000000000300000"]
@[expose] def ext_kissat_rewatch_arena : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hint_kissat_move_redundant_pass2 : x64Isa.Hints := _decH #[
  "X76I12140E0E0918080G3202020D0707090A094424242403040A0B44030B1933030B2D1G160B0B0H603435",
  "H770300009COEP8FAI5H4N7K65GE1690101DAI5H8F4N7K65I6R2GELGCOSDEP0Dm0000FCOSDEP8FI6LGR2U7",
  "K8AI5H4N7K65GE13FX0100FCOSDEP8FI6LGR2U7K8AI5H4N7K65GE13FX0106CCOEP8FAI5H4N7K65I6R2GELG",
  "0CYW00050805409B0820318630231B33A12323Y922A1922320mXaiZnWdWWivpmWWdWWL0mWXWaaWYWWWWWXW",
  "WWW00eWWmYYWXeWWWWqmWWe00aXmWWWaWWWWWapWY00Ztd/+/xv/yd///+Y///lV00046567809"]
@[expose] def ext_kissat_move_redundant_pass2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_buffered : x64Isa.Hints := _decH #[
  "ZN5H161D150B3G0G033F0F0719090808090A094222222203020A0B42030B1909133203030B302E0E010G0G",
  "0B230I0808090A094222222203020A0B42030B190309031E3E0H020B302E0E01330B0303240B2607020H0H",
  "091G0G0D3404040E0808090A094727272703070A0B47030B1933030B2E1D1F0B0B0IL047P434J6L2I54020",
  "087P9H9K4J6LDDB6F534IO80301A7P9H9K4J6LDDB6F5H4S72IOA0201DJO7P9H9K4J6LDDB6F5H4S7IIMN0Da",
  "W0001FJO7P9H9K4J6LH4S7IIMNDDB6F5X18QF0Fmm0000GJO7P9H9K4J6LH4S7IIMNQFX18LGDDB6F513GXm01",
  "00GJO7P9H9K4J6LH4S7IIMNQFX18LGDDB6F513GXm0107FJO7P9H9K4J6LH4S7IIMNDDB6F5X18QF1GFmm0101",
  "GJO7P9H9K4J6LH4S7IIMNDDB6F5X18QFY1G0Gmm0004FII7P9K4J6LH4S7JODDB6F5LGYR8MNQF0FuW0000FYR",
  "8MNQFII7P9K4J6LH4S7JOLGDDB6F513F6100FYR8MNQFII7P9K4J6LH4S7JOLGDDB6F513F6106CII7P9K4J6L",
  "DDB6F5H4S7J2JO0C0001FII7P9K4J6LH4S7JODDB6F5LGYR8MNQF13FuW0101GII7P9K4J6LH4S7JODDB6F5LG",
  "YR8MNQFZT30GuW00054434JaQI6L0400009aTOaU27PaS6aQI4J6LaR5b0H1F90101DaS6aQI7P4J6LaR5b2Fb",
  "B4b0Hb5DaTObCEaU20Dm0000FaTObCEaU27Pb2Fb5DbB4bE8b4GaS6aQI4J6LaR5b0H13FX0100FaTObCEaU27",
  "Pb2Fb5DbB4bE8b4GaS6aQI4J6LaR5b0H13FX0106CaTOaU27PaS6aQI4J6LaR5b2FbB4b0Hb5D0CYW000I0435",
  "1031123386430A34B14140314B2323XK2232XB22B1XG22321223104283313X042302B19428331332235723",
  "1A322A0XV22A072241922350aWfZWyeXuWZciyWWXuWWWWWyZZmdWWeXuWZciyWWXmWXnuZmXWdWWivpmWWYdW",
  "YL0aWWeXXWWmWWWWWeWWWWeWmXWeaWWWXWWmWWWWWeWYWmaYWWaaWYWWWWWXXWWWW00YWWaWmmWgWWWWbaWWYW",
  "aWeWmaYWWemmWgWWWWbaWXWeYXWWoYWXeWWWWqmqWWe00XWiWWWXWWWWWXauWmWWWifWmZmWWWWXWWWWWXWmWa",
  "meXuWWWWaWWWWWaWpaW00zv//t++l/X////mt//x/p/d+/tx//k+l/X////mt/y/lxz/+xv/yd///+Y+t//lV0",
  "0066567809"]
@[expose] def ext_kissat_move_redundant_buffered : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_clauses_to_end : x64Isa.Hints := _decH #[
  "N470B9G0G0G180603040B112A032A0B534403040B13071740000000044F5D6287134010044F5D628724340",
  "20545D4F62871440101040620510nWaXzumuuWaluH0YWWWWWWeWWW00XWWWbXYaWWW40YWeauWWWWnce00d//",
  "y///qyxp///N0000256"]
@[expose] def ext_kissat_move_redundant_clauses_to_end : List (SigEntry × Nat) :=
  [(("kissat_move_redundant_buffered", [i64, i64, i64, i64], []), 104)]

@[expose] def hint_kissat_sparse_collect_impl : x64Isa.Hints := _decH #[
  "ZT25131H16122G2114090B09270B62190B02030B080B210713190703030B373219070302030B2B720B2I37",
  "03040803030B6G0G030B19031B39030B080808080818190B07020B110101010G0302027909173307070B30",
  "2404010309190303080B19090307010E034D0G0D0B7B910B1B434E030E0B47A30G0A0B330B291303O00130",
  "01009474L65HKEOAH8NC6CP24I90204965M4EO4LHKAH8NC6CP23I9020084L65HKEOAH8NC6CP08000094L65",
  "HKEOAH8NC6CPM423890207A65M4XEIEO4LHKAH8NC6CP13A0100B65M4XEIEO4LHKAH8NC6CPXI30BXW0002C6",
  "5M4XEIEO4LHKAH8NC6CPY02XP30CXW000244LY8S65HK7DEMRQHT40700A4LY8S65HKE3EOAH8NC6CP7FDEMRQ",
  "TA070094LY8S65HKEOAH8NC6CP7FDEMRQT90702JYCDYDEYEMYFRYGQYHT4LHK65EOY8SYMIAHYBF8NC6CPYQ7",
  "YI218JaYW0103LYS4YT8YCDYDEYEMYFRYGQYHT4LYMI65YBFYQ7HKEOYI2AH8NC6CPY8S13Lam0100LYCDYDEY",
  "EMYFRYGQYHT4LHK65EOY8SYMIAHYBF8NC6CPYQ7YI2ZE3YT80LaYW0009IYEMYGQZSUYHT4LY8S65HKEOAH8NC",
  "6CPa8GYCDYFRYDEYMI0IaWW0001LYEMYGQZSUYHT4LY8S65HKEOAH8NC6CPa8GYCDYFRYDEYMIaB2a9JYBF18L",
  "qWW0101MYEMYGQZSUYHT4LY8S65HKEOAH8NC6CPa8GYCDYFRYDEYMIaB2a9JYBFaL80MqWW0007DZSUYHT4LY8",
  "S65HKEOAH8NC6CPa8GYCD4EMRQD04038cDT464LY8Sc7DcCHcARc9M080000BcDT464LY8Sc7DcCHcARc9Mc8E",
  "65HK0B000684LcARc9Mc7D65cDTY8ScCH1E801015cDT4LY8Sc7DcCH0500006cDT4LY8Sc7DcCHd571360100",
  "6cDT4LY8Sc7DcCHd57136010V7234102301022A43633431B323YN23B20423122B1A3601303733833A30C21",
  "03601A037A38A3AAB222402244123538224552245X2239C02043N2210123530221002210D2222X22238143",
  "6A383323733223132210062101313A3D2214X6223612237X82214240A323A1aO51iWuWbgrireWdtWeWZWWW",
  "WWWmWWeWcdWkWbxmWWWYWWXuWmluWzmWWWXkuWXeWWWY/mWWnpgL0eWmWWWWWWeWWaWfeYWWmWWYWXWYWmeWWm",
  "WWWWWWWWaYWWWWWWWWYWaWXWaXWaWWWWXaaWW00maWgWWWWWWaWWYWaaXWWeWXXWWoXWeaWYeWWbgeqWWYXXaW",
  "YWWaaXWYWWmYWmYeqWaaoYWW00eXWWWaWWXWpWWWWWWWYWWWWWWWoXWdWWvoWWcWWaWeWXceWimWWeWceaWWWW",
  "YWimWWWWW00d+/p/X//////p//x/ttz//lxry/+xz/lt/xl//mZct/pxzzmlv//pty/x/+lx+/uct/pshx//V0",
  "00C6567809"]
@[expose] def ext_kissat_sparse_collect_impl : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_range", [i64, i64], []), 248),
   (("kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64]), 296),
   (("kissat_move_redundant_clauses_to_end", [i64, i64, i64], []), 136),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 360)]

@[expose] def hint_kissat_mark_reason_clauses_impl : x64Isa.Hints := _decH #[
  "R411F1E1H1G131D1I17072B3303030B39130B03020A22080202071B3000000018GG54MIEHCEKDAF4617801",
  "019GG54MIEHCEKDAF46T70900000XWcWYdWicgrgJ0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW00Zv//",
  "dllt/l///N0000556780"]
@[expose] def ext_kissat_mark_reason_clauses_impl : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sparse_collect : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_sparse_collect : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 520)]

@[expose] def hint_kissat_mark_reason_clauses : x64Isa.Hints := _decH #[
  "R411F1E1H1G131D1I17072B3303030B39130B03020A22080202071B3000000018GG54MIEHCEKDAF4617801",
  "019GG54MIEHCEKDAF46T70900000XWcWYdWicgrgJ0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW00Zv//",
  "dllt/l///N0000556780"]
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
  [(("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect
