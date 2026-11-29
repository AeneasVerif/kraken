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
  (.gpr Reg64.rdx), (.flag CondCode.g), (.flag CondCode.z), (.gpr Reg64.rax), (.gpr Reg64.rsi),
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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_full_lit_rank_m6 : x64Isa.Hints := _decH #[
  "D3021020000230300002303030310013001000iXm6000X80YcWu10///yFZG0000"]
@[expose] def ext_full_lit_rank_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_sweep_bins_range_m6 : x64Isa.Hints := _decH #[
  "Z1340415131617183303090A09A3000A0B330B2943033000020332210C10030B4D19060B030B2E090E0B5F",
  "130B0E0E0B060632210C160B320B0609060E0B4F0E0B060906130B1B030A0BA30G0A0B330B0303101H0B0H",
  "0B130A0317070A030317070AJ0A4I84A5NJCKE6ELG75MI80A0000A84I84IA5NJCKE6ELG75M13A0100A84I8",
  "4IA5NJCKE6ELG75M13A010614I010000A4I84A5NJCKE6ELG75MI81HA0102DXMN4IXHHI884A5NJCKG75ME6E",
  "LXR01OD0104D4I84A5NJCKE6ELXHHY70XMNG75MI81FD0100E4IXHHI8Y8P84Y6OA5NJCKG75MY70ELXMN23FE",
  "0202F4IXHHI8Y8P84Y6OA5NJCKG75MY70ELXMNYA31FF0105IYBF4IXHHI8Y8P84Y6OA5NJCKG75MY70ELXMNY",
  "A3Z4EYED16IaWW0105F4IXHHI8Y8P84Y6OA5NJCKG75MY70ELXMNYA31FF0100HYBF4IXHHI8Y8P84Y6OA5NJC",
  "KG75MY70ELXMNYA3Z4E0H0002J4IXHHI8Y8GY8P84Y6OA5NJCKG75MY70ELXMNYA3YBFYEDZ4E0JaWW0004H4I",
  "XHHI8Y8P84Y6OA5NJCKG75MY70ELXMNYA3YBFYED0HYWW0004E4I84A5NJCKE6ELG75MI8XHHY70aBFXMN0E00",
  "00E4I84A5NJCKE6ELXHHY70aBFXMNG75MI813E0100E4I84A5NJCKE6ELXHHY70aBFXMNG75MI813E01080000",
  "00014I01000K0200102362723416233322353XR23234224314130313541303132413031304131313041313",
  "130225222303E2214N2214B2243M2240X92214XE22320YWYYWWqWcWXgrhWWWWWWciWWWyWWZZmWWkuWuWbmW",
  "WikXvuiXmWgrguWXwr90XWWWWeeWYWaWWWWWXYWnWWXWeoXWWmeXWmWYaXWWWWYXWWWWWmXWWWWWWmWW00mWme",
  "aaWXWYmWWWXenWemWWmafWmYaaWmeWXYWoeXWemmeWWmeWqWWWWgeWW00emYWeWWXWaWWWeYaWWWaWWWWuWWce",
  "meWWmWWWYWumWWmYWWWeWWWW00+/+/lpp/y/ul///ycy/k//+/tj+/vdt+/d/yh+Xlz/a+/l/+/d+Z////Xl//",
  "VXWXWmiiWZWdmWWWZvZWnWWXWeoXWcueXWuWZqX+mYWxXWmWXWuXyWWWW+mWW00076567809"]
@[expose] def ext_full_sweep_bins_range_m6 : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 136)]

@[expose] def hint_full_rewatch_range_m6 : x64Isa.Hints := _decH #[
  "bK4I1F1H236B4D0A3303210203032G0G03032303030314043838082102080828080808280808081B060G03",
  "0B1903063G3303210203032G0G0303230303034838082102080828080808280808081B060G030B1903063G",
  "33243600050703030A030G091B0G080B0G0G080B2G082G0G38080G090G0A5G03080A324203030A0302030A",
  "530G200403030A0307091B0G080B0G0G080B2G08270738080709080A56030D070B080A324203030A030203",
  "0A53070D070B2D070BO00130010074ECHAF8IF3FQ6J177010184ECHAF8IFQ6JRDN708Y00028CHAF8IN7RD4",
  "EFQ6J1G8G1029CHAFXM44EN78IRDFQ6J169Y01009CHAFXM48IN7RD4EFQ6J36G39X0300CCHAFXM48IN7RD4E",
  "FQ6JXP3XOGXN618CX01039CHAFXM44EN78IRDFQ6J09Y00019CHAFXM44EN78IRDFQ6J1G9Y010294ECHAF8IF",
  "Q6JRDN7XM4169Y01009CHAFXM44EN78IRDFQ6J336G9Y0300CCHAFXM44EN78IRDFQ6JZO3ZQGZP618CY0104D",
  "4ECHAF8IFQ6Jb4NRDbD5bB6bBOb74b7P0Ddq000014E010001E4ECHAF8IFQ6Jb4NRDbD5bB6bBOb74b7PbC00",
  "Edq0002H4ECHAF8IFQ6Jb4NRDbD5bB6bBOb74b7PbE7bC0bJMbI30Hdq0000H4ECHAF8IFQ6Jb4NRDbD5bB6bB",
  "Ob74b7PbE7bC0bJMbI30Hdq0006M4ECHAF8IFQ6Jb4NRDbD5bB6bBOb74b7PcBGc0KbE7c9Rc18c1LbC0bJMbI",
  "30MYdq000784E8ICHAFFQ6Jb4NRD08a000014E010001CCHAF8IFQ6Jb4NRD4EbB6bBOdH0bD50Cw0002FCHAF",
  "8IFQ6Jb4NRD4EdI4bD5dH0dM3bB6bBOdN70FiY0000FCHAF8IFQ6Jb4NRD4EdI4bD5dH0dM3bB6bBOdN70FiY0",
  "007KCHAF8IFQ6Jb4NRD4EeF7e4GdI4eDLbD5e58e5PdH0bB6bBOdNKdM30KcYY000S040A2071F438335BbH23",
  "0232311223236236434211220H4211220623344434C2C30237C3224652244522B3B22C4C22B3A22C652234",
  "522B364211220X9233A4230C0234C322A3522A0M22C0N22C3522300YeWmWWkuWWWZuyWWXxWXvoWWWWWWXWW",
  "zmWWWdnuWZsWZpaWWWWWWZskXuWWWuZWiyWuZWiydWWWZWiXpmWuZWiyZm/sL0XWYaWWYaYWeYXXWWWeWWWaWW",
  "eqWWaWWaeaWmaYWWWmWWWeWWnWWWWWWWnWWWWWWWWWWWWWWYaWWWWWWWWWWWWXWWWW00mWYWWXYXWaXWmmWWam",
  "WWWmaaYaWWWWYaYWeYXWWWfWWWXWeeaeWWWWWemWWWYmWWWWYmWWXYWWWWgWWWWWYmWmXWW00aWWmcemWWWuae",
  "aWvYaumWWWWWYWWWinWWWXmemXoafnWWWWWWaXocWyWWaiXmYkaiXmYiZmWWnmcWfvaiXmYiXmWW00/+l/v//y",
  "xz/tz+kl//ol//+/ttxt////vtx/lxy///a///z/lltl/////kf///u/////u///zvd///Z/////u/+/z//VXm",
  "WcWWZaYWeYXnmWWjmWWXWeeaeWWWWceaWmaZWWWxWWWYWmmemWWWWWnsWWWdWWWWWdWWWYcuWWWyWWWWWdWXWY",
  "WW00096567809"]
@[expose] def ext_full_rewatch_range_m6 : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_full_rewatch_arena_m6 : x64Isa.Hints := _decH #["001020B2000000000300000"]
@[expose] def ext_full_rewatch_arena_m6 : List (SigEntry × Nat) :=
  [(("full_rewatch_range_m6", [i64, i64, i64], [.bool]), 344)]

@[expose] def hint_full_sweep_bins_m6cf : x64Isa.Hints := _decH #[
  "Z02808131716171G3303090A09A3000A0B330B29430330000203322113322C1304000B4D19030B0F0F0B04",
  "043221150B0404322C12040B320F0B040904130B0F0B4E030B1B030A0BA3040A0B330B020303101H0B0H0B",
  "130A0317070A030317070AL094I78D6DK9NBPMMF7HG090000978HG4ID6DK9NBPMMF71390100978HG4ID6DK",
  "9NBPMMF7139010614I01000094I78D6DK9NBPMMF7HG1H90102DXLLHG789NB4BPMMF7D6DKXGH4IXQ013D010",
  "2CXLLHG789NBPMMF7D6DKXGH4IXQ01JC0104CD6DKXGHXLLYG0F74I789NBPMMHG1EC0100EHGYEO78YFRYDJ9",
  "NBPMMYG0F7DKXGHXLL4I23EE0203IYJE9NBP78MMYG0F7DKXGHXLLYI34IYRFYMDYEOHGYFRYDJ14IeW0103IY",
  "JE9NBP78MMYG0F7DKXGHXLLYI34IYRFYMDYEOHGYFRYDJ14IeW0105HYJEHGYEO78YFRYDJ9NBPMMYG0F7DKXG",
  "HXLL4IYI3YRF0H0000IHGYEO78YFRYDJ9NBPMMYG0F7DKXGHXLL4IYI3YJEYMDYRF0IYWW0005FHGYEO78YFRY",
  "DJ9NBPMMYG0F7DKXGHXLL4IYI31EF0103HHGYEO78YFRYDJ9NBPMMYG0F7DKXGHXLL4IYI3YJEYMD0HYWW0002",
  "D4I78D6DK9NBPMMF7HGXGHYG0aCEXLL0D0000DD6DKXGHaCEXLLYG0F74I789NBPMMHG13D0100DD6DKXGHaCE",
  "XLLYG0F74I789NBPMMHG13D0106C4I78D6DK9NBPMMF7HGXGHYG0aCE0C0003000000014I01000Q020018233",
  "10230A5232322363XR23434222042232541303536413035322232141503550415135504131353222741437",
  "2313B2213B221042222F221042222F2211K22137222182213XG22340mWmmWYmWWiWYrgsWWWciWWWWWyWWik",
  "WWcdWWXiWWuyWikXvuiXmWgrguWXwr90eWWWYXWWWaWeWWWWWYaWXXWemWXWWXWaeWmYXWWWWYWmXWWWWWmXWW",
  "WWWWmWW00aWaYXWmWXYWbWWWWYnYWWmmaeXWoWmmYWeeXWoWeXXWWmmeWWmeWqWWWWgeWW00XWaWaWmWWYWeWY",
  "aWWWaWaWWWZWWWXmWWaWWWaWWYWumWWmYWWWeWWWW00dt/txy+l/zv/m////ujv/++ltlz+Z++/x/llz+h/lzz",
  "/++/l/+/d+Z////Xl//VeWeaZXmWYcWlWWWWdocWXXmemYXyXXWaWmmYXqWmYYWXXWmWXWuXyWWWW+mWW00086",
  "567809"]
@[expose] def ext_full_sweep_bins_m6cf : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 136)]

@[expose] def hint_full_sweep_bins : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_sweep_bins : List (SigEntry × Nat) :=
  [(("full_sweep_bins_m6cf", [i64], []), 264)]

@[expose] def hint_full_sweep_copy : x64Isa.Hints := _decH #[
  "c7661D101I1F0000040409070A165G06065G06065G06065G03060A1B07165G030B070E0E251H0H092G3G04",
  "040B42040B320G29010433180B120202032F3E00000D0D0703030A131I091B060G0B16060G0B3G1H260635",
  "0506090I092003080A3205130903020I0925062603030A131H091B07000B1707000B37102G0G3I0I0G090H",
  "092003380A320I130903020H092I0G7F03030A181337073G0G02002B0607070B030A0BA3000A0B330B06A7",
  "072C0203031A300A00291G0F1D1E1H0608085910090022290000B003R001700101377K0M41331100377K0M",
  "41331100377K0M4133110544PCDAO6N1340100BE0YF5IFYCE4PCDAO6N77YIHGI238Be0201FYK3E0YF5IFYC",
  "E4PCDAO6N77YL8YQGYIHGIYR40FYm0003CE0YF5IFYCE4PCDAO6N77YIHGIYL813Ce0100ECDGIIFE0YF5YCE4",
  "PAO6N77YL8YK3YQGYIH0Eam0008444ZTFa5Da1E04A00014P010001544a1Ea5DZTFa3005A002844a1Ea5Da6",
  "7a30aB3ZTFaDI08Y2000844a1Ea5Da67a30aB3ZTFaDI08Y2006C44a1Ea5Db86aSGa67b65a30aUHZTFaDIaB",
  "30Co2006144010000244ZTF022001444ZTFa1Ea5D046002744c46a5Dc93ZTFa1EcBH07XG000744c46a5Dc9",
  "3ZTFa1EcBH07XG006B44d6GcQ7c46d4Ia5DcS0ZTFa1EcBHc930BiG009444eF8eAFf16040000644eF8eAFf1",
  "6eRGf371360100644eF8eAFf16eRGf3713601080000003944g67gVEh1HgD3h26gTDgRFgQG092002844g67g",
  "VEh1HgD3h26gTDgRF08200O040720214232B522B2YD223244302311XU42112B292220C2220F230222220Y3",
  "230222220E23021222002220F23021222002220YB23021222002220Z32220342112B2B22200xZkziZZWale",
  "bfcZoWivaohmXmWgrguWWZWyzeXuXucWWYWyXuZWXvrmWeWWYmYWXmWWmdWWiWdcsWXWWWgWXxWWWkWcZmXyWk",
  "WhWW/WWX+ZydulmWWgL0mXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWmW",
  "WmeaWXeWWWWmWXYWWWWWWWWWWW00aWmmWWWeeaYmWWWWWeWqWWWWgaaaWWYWWWWWemeXWmWWamWWWaWmmeaWWW",
  "YaYWeaWWoWWWWmYYXWmWWYqeWYeaYYWaWYWWeWWnWWWWWWWWnWW00XWWWWWWWWXaWWWWWWWeWWWWWmYWWWeXXW",
  "WieXWWWWYaWWWaeWXYaumWWWWWWYWWWnWWWXYWaepYWWWWWWWeWvWWWdWXWmWaWdWmeWgmWmrnhYsbeWgW00l/",
  "/////tt++////lltu//////d+Z////Xtpt//x/////c/lz+l//ol///t++/lt///vtx/lp/+f///+/xxz+///u",
  "dd/vltxx/t/x//d/+y///////+j//VeeXXWWWWmmedWWWWWWuXyWWWW+eieWWaWWWWWvWmYXmWWjmWWWeXXWme",
  "WWWceaWmiWXsWWWXWaaYXWWWduuWcmeaaWeWaWWuWXZWWWWWWWXoWW00036567809"]
@[expose] def ext_full_sweep_copy : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216)]

@[expose] def hint_full_rewatch_arena : x64Isa.Hints := _decH #["001020B2000000000300000"]
@[expose] def ext_full_rewatch_arena : List (SigEntry × Nat) :=
  [(("full_rewatch_range_m6", [i64, i64, i64], [.bool]), 344)]

@[expose] def hint_full_move_red_pass2_m6 : x64Isa.Hints := _decH #[
  "X76I10140E0E0918080G3000000D0707090A094424242403040A0B44030B1933030B2D1G160B0B0H603435",
  "H770300009COEP8FAI5H4N7K65GE1690101DAI5H8F4N7K65I6R0GELGCOSDEP0Dm0000FCOSDEP8FI6LGR0U7",
  "K8AI5H4N7K65GE13FX0100FCOSDEP8FI6LGR0U7K8AI5H4N7K65GE13FX0106CCOEP8FAI5H4N7K65I6R0GELG",
  "0CYW00050805409B0820318630231B33A12323Y922A1922320mXaiZnWdWWivpmWWdWWL0mWXWaaWYWWWWWXW",
  "WWW00eWWmYYWXeWWWWqmWWe00aXmWWWaWWWWWapWY00Ztd/+/xv/yd///+Y///lVeuWXWacWZuWWWXzWWWm000",
  "46567809"]
@[expose] def ext_full_move_red_pass2_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_move_red_end_buf_m6 : x64Isa.Hints := _decH #[
  "ZP5H161D150B3G0G033F0F0719090808090A094020202003000A0B40030B1909133003030B00212E0E020G",
  "0G0B230I0808090A094020202003000A0B40030B190309031E3E0H0H0B0E212E0E02330B0303240B260700",
  "0H0H091G0G0D3404040E0808090A094727272703070A0B47030B1933030B2E1D1F0B0B0IL047P434J6L2I5",
  "4020087P9H9K4J6LDDB6F534IO80301A7P9H9K4J6LDDB6F5H4S72IOA0201DJO7P9H9K4J6LDDB6F5H4S7IIM",
  "N0DaW0001FJO7P9H9K4J6LH4S7IIMNDDB6F5X18QF0Fmm0000GJO7P9H9K4J6LH4S7IIMNQFX18LGDDB6F513G",
  "Xm0100GJO7P9H9K4J6LH4S7IIMNQFX18LGDDB6F513GXm0107FJO7P9H9K4J6LH4S7IIMNDDB6F5X18QF1GFmm",
  "0101GJO7P9H9K4J6LH4S7IIMNDDB6F5X18QFY1G0Gmm0004FII7P9K4J6LH4S7JODDB6F5LGYR8MNQF0FuW000",
  "0FYR8MNQFII7P9K4J6LH4S7JOLGDDB6F513F6100FYR8MNQFII7P9K4J6LH4S7JOLGDDB6F513F6106CII7P9K",
  "4J6LDDB6F5H4S7J0JO0C0001FII7P9K4J6LH4S7JODDB6F5LGYR8MNQF13FuW0101GII7P9K4J6LH4S7JODDB6",
  "F5LGYR8MNQFZT30GuW00054434JaQI6L0400009aTOaU07PaS6aQI4J6LaR5b0H1F90101DaS6aQI7P4J6LaR5",
  "b2FbB4b0Hb5DaTObCEaU00Dm0000FaTObCEaU07Pb2Fb5DbB4bE8b4GaS6aQI4J6LaR5b0H13FX0100FaTObCE",
  "aU07Pb2Fb5DbB4bE8b4GaS6aQI4J6LaR5b0H13FX0106CaTOaU07PaS6aQI4J6LaR5b2FbB4b0Hb5D0CYW000I",
  "04351031123386430A34B14140314B2323XK2232XB22B1XG22321223104283313X042302B1942833133223",
  "57231A322A0XV22A072241922350aWfZWyeXuWZciyWWXuWWWWWyZZWdWWeXuWZciyWWXmWXnmZmXWdWWivpmW",
  "WYdWYL0aWWeXXWWmWWWWWeWWWWeWmXWeaWWWXWWmWWWWWeWYWmaYWWaaWYWWWWWXXWWWW00YWWaWmmWgWWWWba",
  "WWYWaWeWmaYWWemmWgWWWWbaWXWeYXWWoYWXeWWWWqmqWWe00XWiWWWXWWWWWXauWmWWWifWmZmWWWWXWWWWWX",
  "WmWameXuWWWWaWWWWWaWpaW00zv//t++l/X////mt//x/p/d+/tx//k+l/X////mt/y/lxz/+xv/yd///+Y+t/",
  "/lVYcWWeXXmW+WWWWleWWaWiWuXWeaWWnXmW+WWWWleWZWmaYWXacWZuWWWXzXeWWm00066567809"]
@[expose] def ext_full_move_red_end_buf_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_move_red_end_m6 : x64Isa.Hints := _decH #[
  "N470B9G0G0G180603040B122A032A0B534403040B13071740000000044F5D6087134010044F5D608724340",
  "20545D4F60871440101040620510nWaXzumuuWaluH0YWWWWWWeWWW00XWWWbXYaWWW40YWeauWWWWnce00d//",
  "y///qyxp///NZWWWhZaiWWW8000256"]
@[expose] def ext_full_move_red_end_m6 : List (SigEntry × Nat) :=
  [(("full_move_red_end_buf_m6", [i64, i64, i64, i64], []), 104)]

@[expose] def hint_full_arena_sweep_m6 : x64Isa.Hints := _decH #[
  "ZU25131H16102G2214090B09270B60190B00030B080B220713190703030B373019070300030B2B700B2I37",
  "03040803030B6G0G030B19031B39030B080808080818190B07000B120202020G0300007909173307070B03",
  "212404020309190303080B19090307020E034D0G0D0B7B920B1B434E030E0B47A30G0A0B330B291303O001",
  "3001009474L65HKEOAH8NC6CP24I90204965M4EO4LHKAH8NC6CP23I9020084L65HKEOAH8NC6CP08000094L",
  "65HKEOAH8NC6CPM423890207A65M4XEIEO4LHKAH8NC6CP13A0100B65M4XEIEO4LHKAH8NC6CPXI30BXW0002",
  "C65M4XEIEO4LHKAH8NC6CPY00XP30CXW000244LY8S65HK7DEMRQHT40700A4LY8S65HKE3EOAH8NC6CP7FDEM",
  "RQTA070094LY8S65HKEOAH8NC6CP7FDEMRQT90702JYCDYDEYEMYFRYGQYHT4LHK65EOY8SYMIAHYBF8NC6CPY",
  "Q7YI018JaYW0103LYS4YT8YCDYDEYEMYFRYGQYHT4LYMI65YBFYQ7HKEOYI0AH8NC6CPY8S13Lam0100LYCDYD",
  "EYEMYFRYGQYHT4LHK65EOY8SYMIAHYBF8NC6CPYQ7YI0ZE3YT80LaYW0009IYEMYGQZSUYHT4LY8S65HKEOAH8",
  "NC6CPa8GYCDYFRYDEYMI0IaWW0001LYEMYGQZSUYHT4LY8S65HKEOAH8NC6CPa8GYCDYFRYDEYMIaB0a9JYBF1",
  "8LaWW0101MYEMYGQZSUYHT4LY8S65HKEOAH8NC6CPa8GYCDYFRYDEYMIaB0a9JYBFaL80MaWW0007DZSUYHT4L",
  "Y8S65HKEOAH8NC6CPa8GYCD4EMRQD04038cDT464LY8Sc7DcCHcARc9M080000BcDT464LY8Sc7DcCHcARc9Mc",
  "8E65HK0B000684LcARc9Mc7D65cDTY8ScCH1E801015cDT4LY8Sc7DcCH0500006cDT4LY8Sc7DcCHd5713601",
  "006cDT4LY8Sc7DcCHd57136010V7234102301022A43633431B323YN23B20423122B1A3601303733833A30C",
  "2103601A037A38A3AAB222402244123538224552245X2239C02043N2210123530221002210D2222X222381",
  "436A383323733223132210062101313A3D2214X6223612237X82214240A323A1aO51iWuWbgrireWdtWeWZW",
  "WWWWWmWWeWccWkWbxmWWWYWWXuWmluWzmWWWXkuWXeWWWY/mWWnpgL0eWmWWWWWWeWWaWfeYWWmWWYWXWYWmeW",
  "WmWWWWWWWWaYWWWWWWWWYWaWXWaXWaWWWWXaaWW00maWgWWWWWWaWWYWaaXWWeWXXWWoXWeaWYeWWbgeqWWYXX",
  "aWYWWaaXWYWWmYWmYeqWaaoYWW00eXWWWaWWXWpWWWWWWWYWWWWWWWoXWdWWvoWWcWWaWeWXceWimWWeWceaWW",
  "WWYWimWWWWW00d+/p/X//////p//x/ttz//lxry/+xz/lt/xl//mZct/pxzzmlv//pty/x/+lx+/uct/pshx//",
  "VXWiW+WWWWWWiWWaWeeYWWmagZWXaYWmeWamWWlyveWiaYYlmcWWieZWaWXmaXWdveWifqaWW000C6567809"]
@[expose] def ext_full_arena_sweep_m6 : List (SigEntry × Nat) :=
  [(("full_sweep_bins_range_m6", [i64, i64], []), 248),
   (("full_sweep_copy", [i64, i64, i64, i32, .bool], [i64]), 296),
   (("full_move_red_end_m6", [i64, i64, i64], []), 136),
   (("full_rewatch_range_m6", [i64, i64, i64], [.bool]), 344)]

@[expose] def hint_full_mark_reasons_m6 : x64Isa.Hints := _decH #[
  "R421F1E1H1G131D1I17072B3303030B39130B03000A20080000071B3000000018GG54MIEHCEKDAF4617801",
  "019GG54MIEHCEKDAF46T70900000XWcWYdWicgrgJ0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW00Zv//",
  "dllt/l///NcWWummeWmWWW8000556780"]
@[expose] def ext_full_mark_reasons_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_arena_sweep : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_arena_sweep : List (SigEntry × Nat) :=
  [(("full_arena_sweep_m6", [i64], [i64]), 504)]

@[expose] def hint_full_mark_reasons : x64Isa.Hints := _decH #[
  "R421F1E1H1G131D1I17072B3303030B39130B03000A20080000071B3000000018GG54MIEHCEKDAF4617801",
  "019GG54MIEHCEKDAF46T70900000XWcWYdWicgrgJ0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW00Zv//",
  "dllt/l///NcWWummeWmWWW8000556780"]
@[expose] def ext_full_mark_reasons : List (SigEntry × Nat) := []

@[expose] def hints : List x64Isa.Hints := [hint_full_lit_rank_m6,
    hint_full_sweep_bins_range_m6, hint_full_rewatch_range_m6, hint_full_rewatch_arena_m6,
    hint_full_sweep_bins_m6cf, hint_full_sweep_bins, hint_full_sweep_copy,
    hint_full_rewatch_arena, hint_full_move_red_pass2_m6, hint_full_move_red_end_buf_m6,
    hint_full_move_red_end_m6, hint_full_arena_sweep_m6, hint_full_mark_reasons_m6,
    hint_full_arena_sweep, hint_full_mark_reasons]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 136),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 216)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect
