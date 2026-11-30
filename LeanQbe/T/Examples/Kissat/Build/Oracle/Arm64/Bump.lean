module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X7)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X26)))]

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

@[expose] def _rLoc (cs : List Char) : Option (Loc armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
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

@[expose] def _rEntry (cs : List Char) : Entry armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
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

@[expose] def hint_kissat_rescale_scores_impl : armIsa.Hints := _decH #[
  "H201102430405060728070512191A491B0740000000034C8160153010034C81602563020254CL8OD81601B",
  "5010202001M20210iWWWeWu50mWWWWXWW00eWYWeWmWG0aWWWWWe00/d/x/j+h+V00006345206"]
@[expose] def ext_kissat_rescale_scores_impl : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_rescale_scores : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_rescale_scores : List (SigEntry × Nat) :=
  [(("kissat_rescale_scores_impl", [i64], []), 80)]

@[expose] def hint_kissat_bump_variable : armIsa.Hints := _decH #[
  "YD25160A1E26130A0F06030G0H0A0G0A0F0F0F06060I06061G020606060A0G0I0G0I06030G060I060A060G",
  "0A060G060A060G060F4602030A1G1J0K26061E0A0723021L021E0E33030I0A2I0M524A5000000014655N49",
  "BE1F42103249Y1F020005649Y1FYAJ655NY8G166G110849Y1FYAJ655NY8GYPLYBK168G11502078XU831833",
  "73013290A0A1281273210292083183373013290A0A12812732102923X86151F6dWcyiZmYcXcgWeWWWWWWaW",
  "WWXj20YWWXWWWWWWWWWWYWWWWWWWWWWWWW00XWWWmXXWWemqWWnWWWWWWWWWaqWW80ZWYiaXqWYWYWWWWWWeWW",
  "ZWWWWW00Zz//+/zz//k+d/+z/+XolWc//otd/F00040"]
@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 80)]

@[expose] def hint_kissat_bump_score_increment : armIsa.Hints := _decH #[
  "2291A100000003020811230802280010X00G000+V00010"]
@[expose] def ext_kissat_bump_score_increment : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 80)]

@[expose] def hint_kissat_reassign_queue_stamps : armIsa.Hints := _decH #[
  "F261I1G1537070335050E032507250530000000048IAG6649335E40300449AG66D30400000YibWsWYL0XWW",
  "WfW00mWWam00aWWWWW00/+///o/V00000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : armIsa.Hints := _decH #[
  "XT36050M130H131E1L1J0G0G0G021G0H2G0G071G0G072G0G3G0G3G1I0G0M2I1I0M2G1G0G0M460A0616030K",
  "0I1637070E36060G0E16072606160J060H2505800000002849IL85KJ55GE76E308G004A49IL85KJ55GE76E",
  "3XHGXJI0AuG001849IL85KJ55GE76E308G001449IL85KJ040001449IL85KJ0400017YDKYEIYC349IL85KJ3",
  "E6G70300749IL85KJYEIYC3YHE0700000omXcYWsWYWmfcWmiYcWsfncWmueXgn10aWWmWWfWWYWWWWWWWWWWW",
  "WeWYYWWW00YWWeWWamWXWWmWXWWmWWWWaaXXWWa80eYWWWWWWWWYWWaWYWWWmYWWWWaWW00//x//l//o//z/+/",
  "/z/+/////mtzz//nF00000"]
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : armIsa.Hints := _decH #[
  "P5J0I0M5303072G13072J0J072J14030G4I0I072J1M2G0J0I0M60000000044966558E3JIK403017496655E",
  "KDICJ8E1G7010154966558EEK23G5020184966558EEKNGO3DI1J801018X634966558EXAIEKX7G1J8X01010",
  "20BC0XmucWucWuc00YWWYWmYW00YWaXWWXWeXW40meYWeYWeY00Zv/tz/dz/dz/J00000"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : armIsa.Hints := _decH #[
  "dU2413071G1E161J041I0A0L021L0K0J0M025909072916072K0K072I1406094606072K1M290K0J0M020205",
  "021925045909072519072K0K072K1409054606072K1M250K060M0J024K0K072L1L0F2L0K0L0I07290N0O34",
  "0303021303730I0A0433043I0I0I2K0K3I0I0I2K0K3I0I0I2K0K3I0I0I2K0K030I0A073I0I0I2K0K030703",
  "03032303020G4K0I03043I0K0K2L0F6I0K0K2L0F6I0K0K2L0F6I0K0K2L0F330I0A073I0K0K2L0P33072G53",
  "0363636309030A17530309070A023I0I072K3K0K0I0K3I0I072K3K0K0I0K3I0I072K3K0K0I0K3I0I072K3K",
  "0K0I0K090I0A073I0I072K3K0K0I0K09073J0L120K230I044G070A530363636309030A1753030907XH0000",
  "00044DEBG8355040000455DEBG831L401015PL55BG83DE3KJF503028PL55BG83DEX0FVJUK19801016PL55B",
  "G83DEX0F2I9602019PL55BG83DEX0FX99XA6VJ1I901019PL55XOIBG83DEXS6X0FXP91K9Y01053DEBG831J3",
  "01014DEBG83YEJ0400004BG83DEYEJ3K6I403017BG83DEYMIYL6YKKYEJ15701015DEYEJBG83YMI29550201",
  "8DEYEJBG83YMIYV5Z09YL61K801018DEYEJZE9BG83ZI6YMIZF51K8X01045F6HJ55DE491Q501007BG83DEF6",
  "HJ55492FI70200ABG83DEF6HJ5549a3Ia6Ka2F1LAe01026aQOaPNaO9aMQ55DE36JG60300455DEaR6aPN040",
  "0029aR6aSJaMQaTG55aO9aQOaPNDE0900009aQOaPNaO9aR6aSJaMQaTG55DE13901009aQOaPNaO9aR6aSJaM",
  "QaTG55DE1I901039aSJaR6aMQaTGaQOaPNaO955DE0900009aR6aSJaMQaTG55aO9aQOaPNDE13901009aR6aS",
  "JaMQaTG55aO9aQOaPNDE13901057aQOaPNaO9aMQ55DEaTG26J702019aSJaR6aMQaTG55aO9aQOaPNDE09000",
  "09aSJaR6aMQaTGaQOaPNaO955DE23I902019aSJaR6aMQaTG55aO9aQOaPNDE13901009aSJaR6aMQaTG55aO9",
  "aQOaPNDE1390105355DEaR61930100355DEaR61930100355DEaR619301043F655DE0300005BG83DE55F619",
  "501005BG83DE55F619501027BG83DE55hK9F6hNI1K7Y01017BG83DE55hK9F6i7I1K7Y01017BG83DE55hK9F",
  "6iNI1K7Y01017BG83DE55hK9F6j7I1K7Y01037BG83DE55jO9F6jRI1K7Y0102355DEF60300003F655DE1G30",
  "1006F6kEL55kAGkDJDE19601006F655DEkAGkDJkF9060003355DEF61930100355DEF61930100355DEF6193",
  "01000+WWlv/dylWWvmiWuWZcXmWWvmkXpWyZcXuciZWWW+WWlv/dylWWkccWXuuzuuzuuzuuuWWuXmWccWWikc",
  "dZZnnmWcWXgreWWYWZXmiWWXmucWucWucWiWWWWuiZWiZWiZWWWYbg40XWWemWWWWWWWeWaWmWmWWmXWWWaWWW",
  "eWWWmWWXWWXWWemWWWWWWWaWWWaWWWWWWWWWWWWWXWWWWeWWaWWWWWWWWWWYWaWWWWaaWeWWaWeWWWYWWYWmYW",
  "WWWeoWWXWWXWeXWamWWWW00mWaeWWWWWWYaWYWeWeWWeWqWWYWWWaWWWeWWWmXemWaeWWWWWWWYWWWYmWWWWWW",
  "WWWWWWWmWeWaWWYmWWWWWWWWWXWYmWWWYYWaWWYWaYWaXWWXWeXWaWaafWYWmWWmaWmYeYemWH0gWaYmgXebWW",
  "enaWeWrYWmYbemagnWerYWngaXWWWgWaYmgXebWWcYoWeugiugiugiugeWWeaqWYoWebcYpXfmqmWYWeWWXXmW",
  "WfWmaWWWmeYWeYWeYWaWWWWeaXWaXWaXWWWWWW00X+l/td//////xp/x/l/d//l+Z//x///t///l//+/ykl/td",
  "///////v///ul////////////+l/l/p//ul/////////y/ul///xxlp//x/pv/tz/dz/dz/t/tti/x+/p+/p+/",
  "xdxkbg500000"]
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : armIsa.Hints := _decH #[
  "fE390211181R1S1T1U1C101D090902090502050909020909090H190205393502041H14031J040J37050A29",
  "090907291212090909072602160H07052909020905060M3E0A0E050M0505090G0G160A3505050709072I02",
  "09071I0H090707090706250509070K09040909020905050904152909070419040909020509040609050819",
  "0H523D0D070C0729120C07090A0T25060A090503060H0A060A0909090505050E0E16020506090A05060506",
  "0906050903090A09050A0905090A090509093502030A050I0K16060E0A0723021J021E0E33030G0A2G0M52",
  "4A0C070C070C07091A0A92390907060725120607050A030H030E0L0J0G0G0G020G0H1G0G071G0G072G0G2G",
  "0G1G1I0G0M2I0I0M2G1G0G0M250A0515030K0I0537070E35050G0E05072505050J050H0607190906070607",
  "0607X00000000144BO0KUA1040001AERO0GS4BA1MCC8ITQDKU0A0000A4BO0KUA1ERGSMCC8ITQD0A0002A4B",
  "A1MCO0C8ERGSQDITKU0A0000AERO0GS4BA1MCC8ITQDKU0A0006C4BA1MCO0C8ERGSQDXR3XVJITKU1KC01007",
  "4BQDMCO0A1KUXR3070002E4BA1MCO0C8ERGSQDXR3XVJITKUY2KY4519E0101D4BA1MCO0C8ERGSQDXR3XVJIT",
  "KUY2K0D0000EERO0GSXR34BXVJY2KA1MCC8QDITKUYF90E000AFERO0GSXR34BXVJY2KZCEA1MCC8ZLGQDITKU",
  "19Fa010B44BO0KUA104000144BO0KUA104000064BQDMCO0A1KU196010444BO0KUA1040001000000114B010",
  "00054BbM8KUO0A11C5010694BbM8KUO0A1c0Cc4Dc3DcHT199a010374BbM8KUO0A1c0Ce69070005B4BbM8KU",
  "O0A1c0Ce69eCIc4Dc3DeB516Bm0110D4BbM8KUO0A1c0Ce69eCIc4Dc3DeB5ePJeDK16Dm01195bM84BKUO0A1",
  "0500015bM84BKUO0A11650107D4BbM8KUO0A1g86gTLgC9gUJgB9gSEgN5gR30Dm0004F4BbM8KUO0A1g86gTL",
  "gC9gUJgB9gSEgN5gR3hMGhOI0Fum0001D4BbM8KUO0A1g86gTLgC9gUJgB9gSEgN5gR30Dm000194BbM8KUO0A",
  "1g86gTLgC9gUJ0900019bM84BKUO0A1g86gTLgC9gUJ090001CiFKiGIiE3bM84BKUO0A1g86gTLgC9gUJ3E5G",
  "C0300CbM84BKUO0A1g86gTLgC9gUJiGIiE3iIE0C000302031Y42301020814eM51YD6151F6eWWcWXiWWYWZW",
  "ecWcWqcXmaaWWWWWsWZX/yWWWWWWWkWjuudWaiWmWWWWWWWWeWWWXmWbmWulnWWWWYWcWWWWWWZWWWaWiWZmWW",
  "WkWWZWXXmWmiXmXnWWWZtYWWWWWXgrgH0mmmWmWWmWWoWWWWWWWWWWWWWYWXYWWWmWeWWWWeeYYXWWWYWWWWWW",
  "WWWYWWWWWWWWWWWWWaWYWWWWWWYXWeWWWWmWeWXWeWmWmWaWYYWmeWYeeaYaXWaeWWWWWWWWaWmaaWWW00eeeW",
  "fWWeWWfWWaWeWWmWmWWWXXWnWYefWamYWWaaXXWoWWXWYYWWnXeWnWWWWWWWWWfeWYYeXaWmaWWXWmbWXWWema",
  "WWoamfWfWYWXXWeaWXaaYXYWmYaWWfXeWWmYWeYWWWW40aYWWWWWWWXWWYWYWWYWmWWWaWWWWWXWWWWWWWWWWc",
  "WaueZeWaWWWWWWWmWWcWWWWWWWWWeWWWeWWWWYWWWWWWXWWWWWaWXmcWucWWXWWWmWWaWmWWWWWXpWeWWWWWWW",
  "W00/ddd/b//l//b//t/l/+/+////yb+z/ulb/o/x//ttyy+h//z/xx/+zyl+z/yZa+Wj//bklxvlyt+/t/dz+/",
  "r/z//k/p/+ho/b/b/x/yz/Zt/zttxzx+/xtt/jzl/k/x/lx////N0001A345206DEFG"]
@[expose] def ext_kissat_bump_analyzed : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_rescale_scores_impl", [i64], []), 80),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_sort_bump_queue", [i64, i64], []), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_rescale_scores_impl,
    hint_kissat_rescale_scores, hint_kissat_bump_variable, hint_kissat_bump_score_increment,
    hint_kissat_reassign_queue_stamps, hint_kissat_move_to_front, hint_kissat_bump_queue_sift,
    hint_kissat_sort_bump_queue, hint_kissat_bump_analyzed]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_add_slow", [i64, i64], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 16)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump
