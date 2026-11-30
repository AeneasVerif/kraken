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
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X10)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X28))),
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
  "YD26150A15231E0A0F030G0E0H0A0E0A0F0F0F03030I03031E020303030A0E0I0E0I030G0E030I030A030E",
  "0A030E030A030E030F4502030A1G1J0K25051E0A0723021L021E0E33030I0A2I0M524A5000000014665N49",
  "B51F42103249Y1F020005649Y1FYAJ665NY8G156G110849Y1FYAJ665NY8GYPLYBK158G11502078XU831833",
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
  "F2E1I1G16370703360605032607260630000000048IAG6E49336540300449AG6ED30400000YibWsWYL0XWW",
  "WfW00mWWam00aWWWWW00/+///o/V00000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : armIsa.Hints := _decH #[
  "XT35060M130H131E1L1J0G0G0G021G0H2G0G071G0G072G0G3G0G3G1I0G0M2I1I0M2G1G0G0M450A05150G0K",
  "0I1537070E3505030E15072505150J050H2606800000002849IL86KJ56GE75E308G004A49IL86KJ56GE75E",
  "3XHGXJI0AuG001849IL86KJ56GE75E308G001449IL86KJ040001449IL86KJ0400017YDKYEIYCG49IL86KJ3",
  "E5370300749IL86KJYEIYCGYHE0700000omXcYWsWYWmfcWmiYcWsfncWmueXgn10aWWmWWfWWYWWWWWWWWWWW",
  "WeWYYWWW00YWWeWWamWXWWmWXWWmWWWWaaXXWWa80eYWWWWWWWWYWWaWYWWWmYWWWWaWW00//x//l//o//z/+/",
  "/z/+/////mtzz//nF00000"]
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : armIsa.Hints := _decH #[
  "P5K0G0M5303072J13072K0K072K14030J4G0G072K1M2K0K0G0M60000000044965568E3KGI403017496556E",
  "IDGCK8E1J7010154965568EEI23J5020184965568EEINJO3DG1K801018X634965568EXAGEIX7J1K8X01010",
  "20BC0XmucWucWuc00YWWYWmYW00YWaXWWXWeXW40meYWeYWeY00Zv/tz/dz/dz/J00000"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : armIsa.Hints := _decH #[
  "e92415071E1K131L041G0A0L021L0G0J0M025909072I13072G0G072G14030I4909072G1M2G0G0J0M020206",
  "021926045909072I19072G0G072G14090I4606072G1M2G0G060M0J024I0I072J1J0F2J0I0J0G0729340505",
  "021505750E0A0435041E0E0I0I0I2J0J3I0I0I2J0J3I0I0I2J0J3E0E0E2I0I050E0A073E0E0E2I0I050705",
  "05052505020G4I0E05041E0E0I0J0J2F0N6I0J0J2F0N6I0J0J2F0N6E0I0I2J0F350E0A073E0I0I2J0N3507",
  "2G15050E0E1G6G6G6E09050A17550509070A1G0G0J0J072L1I0I0L0L0J0L3J0J072L3L0L0J0L3J0J072L3L",
  "0L0J0L3G0G072J3J0J0G0J090G0A073G0G072I3I0I0G0I09073L0I120G250E044J070A15050E0E1G6G6G6E",
  "09050A1755050907XH000000044DKBE8556040000456DKBE851L401015PL56BE85DK3GJF503028PL56BE85",
  "DKX0FVJUG1I801016PL56BE85DKX0F23I602019PL56BE85DKX0FX9IXA3VJ1G901019PL56XO3BE85DKXS9X0",
  "FXPI1G9Y01053DKBE851J301014DKBE85YEJ0400004BE85DKYEJ3G63403017BE85DKYM3YL6YKGYEJ1I7010",
  "15DKYEJBE85YM329I502018DKYEJBE85YM3YVIZ09YL61G801018DKYEJZE9BE85ZI6YM3ZFI1G8X01045F3HL",
  "56DK491O501007BE85DKF3HL49562FG70200ABE85DKF3HL4956a3Ga6Ia2F1JAe01024aO9aMO56DK33LG403",
  "00356DKaP30300027aP3aQLaMOaRG56aO9DK0700007aO9aP3aQLaMOaRG56DK15701007aO9aP3aQLaMOaRG5",
  "6DK1E701037aO9aQLaP3aMOaRG56DK0700007aP3aQLaMOaRG56aO9DK15701007aP3aQLaMOaRG56aO9DK157",
  "01035aO9aMO56DKaRG23L502017aQLaP3aMOaRG56aO9DK0700007aO9aQLaP3aMOaRG56DK25E702017aQLaP",
  "3aMOaRG56aO9DK15701007aQLaP3aMOaRG56aO9DK1570103356DKaP31930100356DKaP31930100356DKaP3",
  "19301033F356DK0300005BE85DK56F319501005BE85DK56F319501018BE85DK56hH9F3hJGhKJ1L8a01019B",
  "E85DK56hH9hSIF3hJGi4J1L9e01019BE85DK56hH9hSIF3hJGiKJ1L9e01018BE85DK56hH9hSIF3j4G1J8a01",
  "037BE85DK56jL9F3jOG1I7Y0102356DKF30300003F356DK1J301006F3kBI56k7JkALDK19601006F356DKk7",
  "JkALkC9060003356DKF31930100356DKF31930100356DKF319301000+WWlv/dymWWvmiWuWZcXmWWvmkXpWy",
  "ZcXuWiWWWdmWZ+lv/aWWkccWXuuzuuzuuzuuWWiWuWZZWWcdZZnnuuWXmWgrgWWYWZXmiWWXmucWucWucWiWWW",
  "WuiZWiZWiZWWWYbg40XWWemWWWWWWWeWaWmWmWWmXWWWaWWWeWWWmWWXWWeWYaWWWWWWWaWWWaWWWWWWWWWWWW",
  "WmWWWaWWYWWWWWWWWWWmXWWWWXXWeWWaWeWWWYWWYWmYWWWWeoWWXWWXWeXWamWWWW00mWaeWWWWWWYaWYWeWe",
  "WWeWqWWYWWWaWWWeWWWmYaWXYWWWWWWWYWWWYmWWWWWWWWWWWWeWaWYWWXeWWWWWWWWWeWqWWWWmmaWWYWaYWa",
  "XWWXWeXWaWaafWYWmWWmaWmYeYemWH0gWaYmgXebWWenaWeWrYWmYbemagnWerYWngaXWWYmXWqYmgXeWcYoWe",
  "ugiugiugiugeWaYgWXfWaYpXfmqugeWmYWWWeiWWfWmaWWWmeYWeYWeYWaWWWWeaXWaXWaXWWWWWW00X+l/td/",
  "/////xp/x/l/d//l+Z//x///t///l//+/xp/zv///////v///ul////////////d/t/v//yd/////////d+Z//",
  "/++/p//x/pv/tz/dz/dz/t/tti/x+/p+/p+/xdxkbg500000"]
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : armIsa.Hints := _decH #[
  "fE3902111D1P1Q1R1S1C1018090902090602060909020909090H190206393602041H140E1J040J37060A29",
  "090907291212090909072502150H07062909020906050M330A03060M0606090G0G150A3606060709072I02",
  "09071I0H090707090705260609070K09040909020906060904162909070419040909020609040509060C19",
  "0H523I05070D0729120D07090A0826030A09060E030H0A030A0909090606060G0G13020603090A06030603",
  "090306090E090A09060A0906090A0906090936020E0A060J0L13030G0A072E021F021G0G3E0E0K0A2K0M52",
  "4A0D070D070D07091A0A92390907050726120507060A030H030E0L0J0G0G0G020G0H1G0G071G0G072G0G2G",
  "0G1G1I0G0M2I0I0M2G1G0G0M260A06160G0K0I0637070E3606030E06072606060J060H0507190905070507",
  "0507X00000000144BO0KSA1040001AEPO0GQ4BA1MCCDIRQ8KS0A0000A4BO0KSA1EPGQMCCDIRQ80A0002A4B",
  "A1MCO0CDEPGQQ8IRKS0A0000AEPO0GQ4BA1MCCDIRQ8KS0A0006C4BA1MCO0CDEPGQQ8XREXVJIRKS1KC01007",
  "4BQ8MCO0A1KSXRE070002E4BA1MCO0CDEPGQQ8XREXVJIRKSY2KY4619E0101D4BA1MCO0CDEPGQQ8XREXVJIR",
  "KSY2K0D0000EEPO0GQXRE4BXVJY2KA1MCCDQ8IRKSYF90E000AFEPO0GQXRE4BXVJY2KZC3A1MCCDZLGQ8IRKS",
  "19Fa010B44BO0KSA104000144BO0KSA104000064BQ8MCO0A1KS196010444BO0KSA1040001000000114B010",
  "00054BbMCKSO0A11D5010694BbMCKSO0A1c0Dc45c3IcH8199a010374BbMCKSO0A1c0De69070005B4BbMCKS",
  "O0A1c0De69eCJc45c3IeB613Bm0110D4BbMCKSO0A1c0De69eCJc45c3IeB6ePFeDL13Dm01195bMC4BKSO0A1",
  "0500015bMC4BKSO0A11550107D4BbMCKSO0A1g85gTLgC9gUJgB9gSEgN6gR30Dm0004F4BbMCKSO0A1g85gTL",
  "gC9gUJgB9gSEgN6gR3hMGhOI0Fum0001D4BbMCKSO0A1g85gTLgC9gUJgB9gSEgN6gR30Dm000194BbMCKSO0A",
  "1g85gTLgC9gUJ0900019bMC4BKSO0A1g85gTLgC9gUJ090001CiFKiGIiEGbMC4BKSO0A1g85gTLgC9gUJ3E63",
  "C0300CbMC4BKSO0A1g85gTLgC9gUJiGIiEGiIE0C000702031Y4230102081fK430931B042902B10430931B0",
  "42902B14eM51YD6151F6eWWcWXiWWYWZWecWcWqcXmaaWWWWWsWZX/yWWWWWWWkWjuudWaiWmWWWWWWWWeWWWX",
  "mWbmWulnWWWWYWcWWWWWWZWWWaWiWZmWWWkWWZWXXmWmiXmXnWWWZtYWWWWWXgrgH0mmmWmWWmWWoWWWWWWWWW",
  "WWWWYWXYWWWmWeWWWWeeYYXWWWYWWWWWWWWWYWWWWWWWWWWWWWaWYWWWWWWYXWeWWWWnWeWXWeWmWmWaWYYWme",
  "WYeeaYaXWaeWWWWWWWWaWmaaWWW00eeeWfWWeWWfWWaWeWWmWmWWWXXWnWYefWamYWWaaXXWoWWXWYYWWnXeWn",
  "WWWWWWWWWfeWYYeXaWmaWWXWmbWXWWemaWWoamfWfWYWXXWeaWXaaYXYWmYaWWfXeWWmYWeYWWWW40aYWWWWWW",
  "WXWWYWYWWYWmWWWaWWWWWXWWWWWWWWWWcWaueZeWaWWWWWWWmWWcWWWWWWWWWeWWWeWWWWYWWWWWWXWWWWWaWX",
  "mcWucWWXWWWmWWaWmWWWWWXpWeWWWWWWWW00/ddd/b//l//b//t/l/+/+////yb+z/ulb/o/x//ttyy+h//z/x",
  "x/+zyl+z/yZa+Wj//bklxvlyt+/t/dz+/r/z//k/p/+ho/b/b/x/yz/Zt/zttxzx+/xtt/jzl/k/x/lx////N0",
  "002A345206DEFG"]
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
