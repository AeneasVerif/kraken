module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.ge),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.flag LeanQbe.T.Arm64.ArmCond.le)]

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

@[expose] def hint_kissat_count_occurrences : armIsa.Hints := _decH #[
  "R4001020202020230000314000526170102010328221702010106052001600103369M4N0216302004Q5105",
  "2C51052hWWsXXu10eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/V00000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_extended : armIsa.Hints := _decH #[
  "b4360716071607160A16071607060716190513070607371313160716070607161105130706075B1C1D0D86",
  "071E0E023F130G192606082H41010806082H06080206060F060607060E0I0J410106060G060K071A080509",
  "0205090902051A08090204090900003L0L00070K0G50060A080M0G0M0M0N033N030L060G0A08060A08030K",
  "0G5L000A081A082O02060O01052039090105170O082907190821071806060O0O0O1O0605M00160010024P5",
  "F02000334P5FHA163010134P5FHA03000234P5FHA03000524P5F02000424P5F02000224P5F02000544PY3B",
  "Y8DY5C1O401015Y3BY8DY5C4PYJO0500028Y3BY8DY5C4PYJOYQFYLEYM208b000074PYJOYQFY3BY8DY5CYLE",
  "0740009Y3BY8DY5C4PYJOYQFYLEYM2YV9169b010794PYJOYQFZVIa0JZUEY3BY8DY5C1A9S10014P010001B4",
  "PYJOYQFZVIa0JZUEY3BY8DY5Ca1Aa510BXWS003E4PYJOYQFZVIa0JZUEY3BY8DY5Ca1Aa61a51aBKaA60EYWS",
  "000E4PYJOYQFZVIa0JZUEY3BY8DY5Ca1Aa61a51aBKaA60EYWS008J4PYJOYQFZVIa0JZUEY3BY8DY5Ca1Ab70",
  "aV9aS2a61b5LaT4a51aBKaA60JYmWS00B4Y3BY8DY5C4P1O401135Y3BY8DY5C4PcQ619501006Y3BY8DY5C4P",
  "cQ6cP21160101040010231iR51uWiWmkuWWWWWZsWWWWWXuWWWZsWZmWWWWWWWWXuWWWWZWXuiZeYyWd/beYeb",
  "WWWYmWnWWXeWWWqWafYa10aWWaYWXWWWWWWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWmWYWaWWXWYeWWWWWXWWW",
  "WWWWWWWYaWWWWaWXWWWW80YWWYXXWnaWYWWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWeWXaYeWmmXaWWmWWWWWW",
  "WaqeaYafXWWXbYXWnWem40YWeWaWXceWWWWWXoaWWWWWuaeWXoafnWWWWWWWWmuWWmWWWWuWXWWimWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWW00/x/vxyz+zmkv//v/d//cy/b/tz+kl//a///px++y+z///l/ytvl++/zt/+////////",
  "sdltxtjz//znxz+z/k/N0000A24056789AB"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_enter_dense_mode : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960)]

@[expose] def hint_kissat_resume_sparse_nosort : armIsa.Hints := _decH #[
  "54303031303300160010014A01000224A7P02000202043420230XYWWW50XW00bWr0000l/r+nV0000224"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_search_propagate", [i64], [i64]), 864)]

@[expose] def hint_kissat_resume_sparse_mode : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_resume_sparse_nosort", [i64], [i64]), 896)]

@[expose] def hint_kissat_dense_propagate_literal : armIsa.Hints := _decH #[
  "aK2A14040A0Q1M2R191S1P01010101013L0L0LD83902170Q2T0U0T0109080V0V0X03017050001080K69090",
  "80108120H0301080N0G01080X0010100082303082103080101090G09020G0912070X0000K0N0T020V49170",
  "90709090327090949090909290121010808080831010Q2H0X100000K0G0K0N0G0K1N070F0T0X20U0V0N0X0",
  "4K170K070K0K0327090949090909290921010808080858B0016001020000000746AAX1LDM94MPKS1170100",
  "746AAX1LDM94MPKS1170107BXRU46AAX1LDM94MPKSYA0Y1VY2X00BXW00009XST46XRUAAX1LDM94MPKS2NX2",
  "90200EXRU46AAX1LDM94MPKSYA0Y1VY2X0XSTY60YDK3NX21EbW030GGXRU46AAX1LDM94MPKSZ9X2a0Na1TZJ",
  "1a22ZVKZU0ZTX00G0002FXRU46AAX1LDM94MPKSZ9X2a0Na1TZJ1a22ZVKZU00F000BHXK246AAX1LDM94MPKS",
  "bC1c1Uc2VbK0c3Nc0X2bVTbUFXJ90HYWe0002FXK246AAX1LDM94MPKSbC1c1Uc2VbK0c3Nc0X2bVT0Fe00010",
  "20410reWWWccWrmiWWbsWWmWWuWYqWWWZZWgucWWYxWWeWWXmWWWWWWXWXuWbuWcYid//Zmbfq20XWWXYaeWWW",
  "WWXWemWWWWWWWWWWnYaWWWWWWmaeWWWWWXWYWeWYWeWaWWWWWWWWWWWWWWWWW00mWWnYaWWWWWWmaeWWYYabYW",
  "WWenYWWWWWWeYaWWXXYWqXgaWXaaqYeWneWeWqWeWWWWWYX00YWWWWWWWWoWWWWmWWWWWWWXWWWWWWWWfWWWWe",
  "WWWWmWWWWWWueWvWYWaWWWfnWWW00Z+//+zxt////++/tl//xxtnu///kzx/////llxt//zzx+tzZt/ypodvl+",
  "jl/Z+t/l/////xzV00003240"]
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dense_propagate : armIsa.Hints := _decH #[
  "B2A36010506030103032106200160010024P6A020001020230uWWT0mXWm00me00eWW00d/uxlV0000224"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 32)]

@[expose] def hint_kissat_dense_propagate_unit : armIsa.Hints := _decH #[
  "Z936061P0E0Q2X31O1A1F010106060609093J0J0J18310D170Q220D0206060M17300K0761220H030908040",
  "G09080M06060006082303080M060600061811260X10318280606060202300000183601170Q2602060L0L0M",
  "17341K0708263H0G08493H0108080M060604060818C0016001026APLFJA4IHOBE06000074IHOBEX2JAPLFJ",
  "A197010074IHOBEX2JAPLFJA1970104BXGD4IHOBEX2JAPLFJAXQ0XJ6XKM0BXe0000B4IXGDHOBEX2JAPLFJA",
  "XQ0XJ6XKM24LBXe0200CXGD4IHOBEX2JAPLFJAXQ0XJ6XKMXRK34L9CXe030H00000005ZN0APLFJA4I125010",
  "05ZN0APLFJA4I12501049a52ZN0APLFJA4IaF4a8La9M09g0000Aa52ZN0APLFJA4IaF4a8La9MaHK11Ag0101",
  "040810530dkWXxWbvWiaueyWXWWZWmWWWWWWWWWXtWkeZXcYdWYqu90maWWmWWYWWaWWWWWWWWWmamWWYeWaWm",
  "WYWeWWWWWWWWWWWWWW00eYWWgeWXgWYmYWXeWmWWeYXeWXWWYqeWXaaqWYWmWgWaWWWXY00eWWXcWWfWWuaaWe",
  "YieWWWXWWWmWWXWWWWWpWcXXWYWpYmWW00X/lx//fl/zh/w/x/zl+///lxyl/z//wdl/ypod/x+//h/t///zxV",
  "0000824056789"]
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_dense_flush_units : armIsa.Hints := _decH #[
  "D2F1936050603210A160Q060603300160010024P6F192010024PB9020001020230ZWXL0XWem00ae00XWW00",
  "Xk//tlV00003240"]
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

@[expose] def hint_kissat_watch_large_clauses : armIsa.Hints := _decH #[
  "cH2J1P1F81050606043L0D000D09052K32020905170B082207120829071809090B0B0B1B130G090L090Q22",
  "21030H01340401310101041K6920030H0939090939090909150M0401081731013N313X13129030H0134040",
  "131010104793R20030H0939090939090909150M0401081739323E3O090E06060G060K07150102050101020",
  "5120004020201013L0L01070K0G51060M0G0M0M0N033N030L060G06030K0G5L012E0O06060G06040715010",
  "90501010905190200090901013K0K0107040G51060L0G0L0L0M033M030K060G0603040G5K014GT00000000",
  "4AF8P6J4I1A40101AAF8PM66JIARL4ISDJ1N41BAr0113AAF8PM66JIARL4ISDJ1N412Ar0100BAF8PM66JIAJ",
  "1RLN4T04ISD19BXc01046Y2BAF8P6J4IIA060003AAF8PYC2M66JIARL4ISDY2B14Ag4102B4IY2B6JIASDM6Z",
  "1K8PRLAFYC21MBXeG110BAF8PZ1KYC2M66JIARL4ISDY2B3M41Bq8300EAF8PZ1KYC2M66JIARL4ISDY2BZ41Z",
  "34Z2M19Eq8103A4IY2B6JIASDM6Z1K8PRLAF0AeG00194IY2B6JIASDAF8PM6Z1K119G100B4IY2B6JIASDM6Z",
  "1K8PaCNRLAF0BmG002B4IY2B6JIASDM6Z1K8PaCNRLAF14BmG102B4IY2B6JIASDM6Z1K8PaCNRLAF31M4BmG3",
  "00F4IY2B6JIASDM6Z1K8PaCNRLAFbD1bF4bEMbJ90FmmG002E4IY2B6JIASDM6Z1K8PaCNRLAFbD1bF4bEM19E",
  "mG10384IY2B6JIASDAF8PM608G00194IY2B6JIASDd2OAF8PcUE09fG00014I010001A4IY2B6JIASDd2OAF8P",
  "cUEd390AvG002D4IY2B6JIASDd2OAF8PcUEd4Ed39d9Kd860DXfG000D4IY2B6JIASDd2OAF8PcUEd4Ed39d9K",
  "d860DXfG006I4IY2B6JIASDd2OAF8PcUEe11dP2dM0d4EdVLdN4d39d9Kd860IXefG00714I0100019Y2BAF8P",
  "6J4IIAd2Of7ESD09k0002CY2BAF8P6J4IIAf8OSDf7Ed2OfD4fC60Cy0000CY2BAF8P6J4IIAf8OSDf7Ed2OfD",
  "4fC60Cy0006HY2BAF8P6J4IIAg51fT9fQ2f8Og3KSDfR0f7Ed2OfD4fC60HxW0001020531Y551aoWXxWWWWdW",
  "WWdiWdWWWWWWWWaWZsWWWWkWWWkuWkWWWWWWWWyydkWWWkZmcZnuXukWxmzuyZmWWZmyXtWZmyXsWWeWWcWZWa",
  "ZsWkWd+L0eWWemeXWeaWWXWWWWqWXYWWWmWWnWmYWmeWWYWWWXeWYaWWWWWWnWWWWWWWaWWWWWWWWYWWaeWWWW",
  "WWWWWWWWmfWWXWmWeWWWWWYWW00XWWWWWaeaWmaYWWWoWWWYWmmemWWWWemeXWeaWWXaWWWaXXWnWWWWWemWWW",
  "YmaWWWWWgWXWWWWYaWWWWqWWWWWqWeamWWmeeafWWmWXWW00vYWWWZWnWZaepYWWWWWWeWWXoaWWWcXYWcenca",
  "WWWWWWmiiZcWWYdXuYWmueydWfmauaXmWWnukWpWnukWocWWWmYWXWWfoWceWW00z/////plt+/tv//+f///x+",
  "+/k/////c/lz/lp//yp///tzz+z/////kf///u/t/////Z/z////xol//+d////+d/ds/+k/dltiZsl/z//V00",
  "00924056789A"]
@[expose] def ext_kissat_watch_large_clauses : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_extended, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_propagate_unit, hint_kissat_dense_flush_units,
    hint_kissat_watch_large_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
