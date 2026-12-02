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
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X25)))]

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
  "G2E1I1G16073536060307071526072606300000000349AG6E1530110449AG6E8I3563403100pXeWYuYL0eW",
  "oWWW00aWfWWe00XWWWWWW00d/t/b//lV00000"]
@[expose] def ext_kissat_reassign_queue_stamps : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_to_front : armIsa.Hints := _decH #[
  "XS35060M130H131E1L1J1G0G021G0H2G0G071G0G072G0G3G0G3G1I0G0M2I1I0M2G1G0G0M450A05150G0K0I",
  "15073335050E070713150725052J050H2606800000002849IL86KJ56GE75E308G004A49IL86KJ56GE75E3X",
  "HGXJI0AuG001849IL86KJ56GE75E308G001449IL86KJ040001449IL86KJ040001649IL86KJYEIYCG136011",
  "0749IL86KJYEIYCGYDK335E703101Z96aqYfmmWYuYWmfcWmiYcWsfncWmuebgn10XWWaWoWWWWYWWWWWWWWWW",
  "WWeWYYWWW00mWYWfWWeWXWWmWXWWmWWWWaaXXWWa80YWmWWWWWWWWYWWaWYWWWmYWWWWaWW00d/+//x/b//l/z",
  "/+//z/+/////mtzz//nF00000"]
@[expose] def ext_kissat_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_queue_sift : armIsa.Hints := _decH #[
  "P5K0G0M5303072J13072K0K072K14030J4G0G072K1M2K0K0G0M60000000044965568E3KGI403017496556E",
  "IDGCK8E1J7011154965568EEI23J5022184965568EEINJO3DG1K8X01118X634965568EXAGEIX7J1K8b0111",
  "020BC0XmucWucWuc00YWWYWmYW00YWaXWWXWeXW40meYWeYWeY00Zv/tz/dz/dz/J00000"]
@[expose] def ext_kissat_bump_queue_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_bump_queue : armIsa.Hints := _decH #[
  "eE2415071E1F131I041G0A0J021J0G0K0M025909072I13072G0G072G14030I4909072G1M2G0G0K0M020206",
  "021926045909072I19072G0G072G14090I4606072G1M2G0G060M0K024K0K072J1J0L2J0K0J0G0729024505",
  "750G0A0435041G0G0K0K0K2J0J3K0K0K2J0J3K0K0K2J0J3G0G0G2K0K050G0A073G0G0G2K0K050705050525",
  "05024K0G05041G0G0K0J0J2L0N6K0J0J2L0N6K0J0J2L0N6G0K0K2J0L350G0A073G0K0K2J0L35072E040505",
  "0225050E0E1G6G6G6E09050A17550509070A1G0G0K0K072J1I0I0J0J0K0J3K0K072J3J0J0K0J3K0K072J3J",
  "0J0K0J3G0G072K3K0K0G0K090G0A073G0G072I3I0I0G0I09073L0K0209250E04520I250G043J070A15050E",
  "0E1G6G6G6E09050A1755050907XH000000044DFBE8556040000456DFBE851J401015PJ56BE85DF3GKL5030",
  "28PJ56BE85DFX0LVKUG1I801116PJ56BE85DFX0L23I602219PJ56BE85DFX0LX9IXA3VK1G9Y01119PJ56XO3",
  "BE85DFXS9X0LXPI1G9g01153DFBE851K301014DFBE85YEK0400004BE85DFYEK3G63403017BE85DFYM3YL6Y",
  "KGYEK1I701115DFYEKBE85YM329I502218DFYEKBE85YM3YVIZ09YL61G8X01118DFYEKZE9BE85ZI6YM3ZFI1",
  "G8b01145F3HI56DF491O501007BE85DFF3HI49562LG70200ABE85DFF3HI4956a3Ga6Ka2L1JAe0112256DF1",
  "I201004aO956aMODF33IE403017aQ3aRI56aO9aSEaMODF0700007aO9aQ3aRI56aSEaMODF15701007aO9aQ3",
  "aRI56aSEaMODF1G701037aO9aRIaQ3aMOaSE56DF0700007aQ3aRI56aO9aSEaMODF15701007aQ3aRI56aO9a",
  "SEaMODF15701035aO956DFaMOaSE2I3502017aRIaQ3aMOaSE56aO9DF0700007aO9aRIaQ3aMOaSE56DF25G7",
  "02217aRIaQ3aMOaSE56aO9DF15701007aRIaQ3aMOaSE56aO9DF1570105356DFg6I1930100356DFg6I19301",
  "00356DFg6I19301033F356DF0300005BE85DF56F319501005BE85DF56F319501018BE85DF56hI9F3hKGhLK",
  "1J8a01119BE85DF56hI9hTIF3hKGi5K1J9e01119BE85DF56hI9hTIF3hKGiLK1J9e01118BE85DF56hI9hTIF",
  "3j5G1K8a01137BE85DF56jM9F3jPG1I7Y0112356DFF30300003F356DF1J301005F356DFk8JkBL19501006F",
  "356k8JkBLkCKDF395E60305356DFF31930100356DFF31930100356DFF319301002kN6cF6dmWZ+lv/aWWcWu",
  "cWuZWWiucWWZcXuciZmiudWXmWWW+WWlv/dymWWWdZZWWyikyikyikyiWWcWuWZZWWcdZZnnuuWXmWgrgWYWZX",
  "miWWXmucWucWucWiWWWWuiZWiZWiZWWWYbg40eWYaWWWWWWWYWeXWWXWYWWYWaWWWmWWXWWWYWWWaWXWWemWWW",
  "WWWYYYWWWYWWWWWWWWWWWWWeWeWaWWYWWWWWWWWWWmXWWWWWWeWWaWeWWWYWWYWmYWWWWeoWWXWWXWeXWamWWW",
  "W00aWXYWWWWWWWnWaWmaWmXWWXWYmWWeWWWmWWXWWWYWemWaeWWWWWWXXXWWWXeWWWWWWWWWWWWaWaWYWWXeWW",
  "WWWWWWWeWqWWWWeaWWYWaYWaXWWXWeXWaWaafWYWmWWmaWmYeYemWH0YmXWqYmgXeWYYeYYeXWYqeYWerYWnga",
  "XYqeYbemaWWgWaYmgXebWuWZXfWaibcibcibcibaWYYgWXfWaYpXfmqugeWmYWWWeWWfWmaWWWmeYWeYWeYWaW",
  "WWWeaXWaXWaXWWWWWW00lp/zv//////+y/t+/t+/y//z/ul//l//+///z///x/kl/td//////zyy///yd/////",
  "///////p/t/v//yd/////////d+Z////lp//x/pv/tz/dz/dz/t/tti/x+/p+/p+/xdxkbg500000"]
@[expose] def ext_kissat_sort_bump_queue : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bump_analyzed : armIsa.Hints := _decH #[
  "fE3902111D1P1Q181R1C101S090902090602060909020909090H190206393602041H140E1J040J22060A49",
  "090907291212090909072502150H070629090606050M330A03060M06061G0G150A3909090706072I020607",
  "1I0H060707060705290906070K07060A090409090209060609041629090704190409090206090405090608",
  "190H523D0D070C0729120C07090A0S26050A090603050H0A050A0909090606060E0E15020605090A060506",
  "050905060903090A09060A0906090A090609093602030A060I0K15050E0A0723021J021E0E33030G0A2G0M",
  "524A0C070C070C07091A0A92390907050726120507060A030H030E0L0J1G0G020G0H1G0G071G0G072G0G2G",
  "0G1G1I0G0M2I0I0M2G1G0G0M260A06160G0K0I06073336060E070713060726061J060H0507190905070507",
  "0507X00000000144BO0KRA1040001AEPO0GQQS4BA1MCCDI8KR0A0000A4BO0KRA1EPGQQSMCCDI80A0002AEP",
  "O0GQQS4BA1MCCDI8KR0A0000AEPO0GQQS4BA1MCCDI8KR0A000674BQSMCO0A1KRXRE070000CEPO0GQQS4BXR",
  "EXVJA1MCCDI8KR26KC0202EEPO0GQQS4BXREXVJA1MCCDI8KRY6KY5619E0111DEPO0GQQS4BXREXVJA1MCCDI",
  "8KRY6K0D0000EEPO0GQQS4BXREXVJY6KA1MCCDI8YG9KR0EaW0009FEPO0GQQS4BXREXVJY6KZC3A1MCCDZLGI",
  "8KR16Fe011D44BO0KRA104000144BO0KRA104000064BQSMCO0A1KR196010444BO0KRA1040001000000114B",
  "01000054BbP8KRO0A11C5010694BbP8KRO0A1c3Cc7Dc6DcKS199a010374BbP8KRO0A1c3Ce99070005B4BbP",
  "8KRO0A1c3Ce99eFIc7Dc6DeE615Bm0110D4BbP8KRO0A1c3Ce99eFIc7Dc6DeE6eSJeGK15Dm01195bP84BKRO",
  "0A10500015bP84BKRO0A11550107DbP84BKRO0A1gB5h0LgF9h1JgE9gVEgQ6gU30Dm0004FbP84BKRO0A1gB5",
  "h0LgF9h1JgE9gVEgQ6gU3hPGhRI0Fum0001DbP84BKRO0A1gB5h0LgF9h1JgE9gVEgQ6gU30Dm00019bP84BKR",
  "O0A1gB5h0LgF9h1J0900019bP84BKRO0A1gB5h0LgF9h1J090001BbP84BKRO0A1gB5h0LgF9h1JiJIiHG13B0",
  "110CbP84BKRO0A1gB5h0LgF9h1JiJIiHGiIK336EC031302031Y42301020815eQ51YD6151F6d86XWWmuWWYu",
  "WXWXmaZWZWgZWuYYWYWWWhWXm/+WWWWWWWdWcyiZmYcWeWWWWWWWWaWWWWuWYuWidumWWWXWZWWWWWWWWiWWWm",
  "XmWkWeWXuWZWXXmWmiXmXnWWWZtYWWWWWXgrgH0YYYWYWWYWoWWWWWWWWWWWWWWWXWWnWWWeWaWWWWaaXXWmWW",
  "XWWWWWWWWWXWWWWWWWWWWWWWYWXWWWWWWXWmaWWWWemnXWWaXWYWYWWmWeeYWWYeeaYaXWWaWWWWWWWWaWmaaW",
  "WW00XXXWXaWXWfWWeWYWaWWeWeWWWWmmemXaamYeXWWYYWmmfWWWmXXWWemqWemWWWWWWWWaqWXXaWoWeYWWWm",
  "eYmWmWaeemmWYeoXaXaWeWaaXWWXaaYXYWmXYWWfXeWWmYWeYWWWW40meWWWWWWWWmWXWXWWXWeWWWYWWWWWWm",
  "WWWWWWWWWZWYiaXqWYWWWWWWWeWWZWWWWWWWWWaWWWaWWWWXWWWWWWWWaWWWWWmWcWuZWuWXWWWmWWaWmWWWWW",
  "XpWeWWWWWWWW00Zyyy/yt/z/b//l/x/t//l/l///+Y/k/ydo/vlz//xx+klb//+/zz//k+d/k/+XolWc//otdz",
  "yt+h/lx/p+/lw/+//tlkkl/vkhytyt/l/ptyl/zttxzx+/zxt/jzl/k/x/lx////N0001A345206DEFG"]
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
