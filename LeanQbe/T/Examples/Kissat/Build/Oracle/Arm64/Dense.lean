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
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.ge), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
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
  "aV360716071607160A16071607060716190513070607371313160716070607161105130706075B1C1D0D86",
  "071E0E023F130G192606082H41010806082H06080206060F060607060E0I0J410106060G0604071A080509",
  "0205090902051A080K02090K0K00003L0L0007040G59060A080K0G2K033K030L060G0A08060A0803040G5L",
  "000A081A082M09010M06052032020605170M182207060801060M0M0M1M0605M00160010024N5F02000334N",
  "5FHA163010134N5FHA03000234N5FHA03000524N5F02000424N5F02000224N5F02000544NY3BY8DY5C1M40",
  "1015Y3BY8DY5C4NYJM0500028Y3BY8DY5C4NYJMYQFYLEYM208b000074NYJMYQFY3BY8DY5CYLE0740009Y3B",
  "Y8DY5C4NYJMYQFYLEYM2YV9169b010794NYJMYQFZVIa0JZUEY3BY8DY5C1A9S10014N010001B4NYJMYQFZVI",
  "a0JZUEY3BY8DY5Ca1Aa510BXWS003E4NYJMYQFZVIa0JZUEY3BY8DY5Ca1Aa61a51aB4aA60EYWS000E4NYJMY",
  "QFZVIa0JZUEY3BY8DY5Ca1Aa61a51aB4aA60EYWS008I4NYJMYQFZVIa0JZUEY3BY8DY5Ca1Ab70aS2a61b5La",
  "T9a51aB4aA60IXeWS00B4Y3BY8DY5C4N1M401136cP9cQ1Y3BY8DY5C4N16601006Y3BY8DY5C4NdB6cQ10600",
  "01040010231iI51uWmkuWWWWWZsWWWWWXuiWWZsWZmWWWWWWWWXuWWWWZWXuiZeYyWd/beYebWWWYmWnWWXeWW",
  "WqWafYa10eWWaYWWWWWWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWmWYWaWWXWYeWWWWWXWWWWWWWWWWYaWWWWaW",
  "XWWWW80aWWYXXaWYWWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWeWXaYeWmmXaWWmWWWWWWWaqeaYafXWWXbYXWn",
  "Wem40aWeWXceWWWWWXoaWWWWWuaeWXoafnWWWWWWWWmuWWmWWWWuWXWWimWWWWWWWWWWWWWWWWWWWWWWWWWWW0",
  "0X/t/pxzzmkv//v/d//cy/b/tz+kl//a///px++y+z///l/ytvl++/zt/+////////sdltxtjz//znxz+z/k/N",
  "0000A24056789AB"]
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_enter_dense_mode : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 976)]

@[expose] def hint_kissat_resume_sparse_nosort : armIsa.Hints := _decH #[
  "54303031303300160010014A01000224A7N02000202043420230XYWWW50XW00bWr0000l/r+nV0000224"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_search_propagate", [i64], [i64]), 880)]

@[expose] def hint_kissat_resume_sparse_mode : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_resume_sparse_nosort", [i64], [i64]), 912)]

@[expose] def hint_kissat_dense_propagate_literal : armIsa.Hints := _decH #[
  "aK2A14040A0O1P2Q191R1N01010101013K0K0KD83902170O2S0T0S0109080U0U0V3017050001080L690908",
  "0108120H0301080X00G01080V010100082303082103080101090G09020G0912070V000L0X00S020U491709",
  "0709090327090949090909290121010808080831010O2H0X100000L0G0L0X00G0L1X0070F0S0X20T0U0X00",
  "V4L170L070L0L0327090949090909290921010808080858B0016001020000000746AAX1KDP94MNKR117010",
  "0746AAX1KDP94MNKR1170107BXRT46AAX1KDP94MNKRYA0Y1UY2V0BXW00009XSS46XRTAAX1KDP94MNKR2X0X",
  "290200EXRT46AAX1KDP94MNKRYA0Y1UY2VXSSY60YDL3X0X21EbW030GGXRT46AAX1KDP94MNKRZ9X2a0X0a1S",
  "ZJ1a22ZVLZU0ZTV0G0002FXRT46AAX1KDP94MNKRZ9X2a0X0a1SZJ1a22ZVLZU00F000BHXK246AAX1KDP94MN",
  "KRbC1c1Tc2UbK0c3X0c0X2bVSbUFXJ90HYWe0002FXK246AAX1KDP94MNKRbC1c1Tc2UbK0c3X0c0X2bVS0Fe0",
  "001020410reWWWccWrmiWWbsWWmWWuWYqWWWZZWgucWWYxWWeWWXmWWWWWWXWXuWbuWcYid//Zmbfq20XWWXYa",
  "eWWWWWXWemWWWWWWWWWWnYaWWWWWWmaeWWWWWXWYWeWYWeWaWWWWWWWWWWWWWWWWW00mWWnYaWWWWWWmaeWWYY",
  "abYWWWenYWWWWWWeYaWWXXYWqXgaWXaaqYeWneWeWqWeWWWWWYX00YWWWWWWWWoWWWWmWWWWWWWXWWWWWWWWfW",
  "WWWeWWWWmWWWWWWueWvWYWaWWWfnWWW00Z+//+zxt////++/tl//xxtnu///kzx/////llxt//zzx+tzZt/ypo",
  "dvl+jl/Z+t/l/////xzV00003240"]
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dense_propagate : armIsa.Hints := _decH #[
  "B2A36010506030103032106200160010024N6A020001020230uWWT0mXWm00me00eWW00d/uxlV0000224"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 32)]

@[expose] def hint_kissat_dense_propagate_unit : armIsa.Hints := _decH #[
  "Z936061N0E0O2X31M1A1I010106060609093J0J0J18310D170O260D060K0K0P17300L0761220H030908040",
  "G09080P06060006082303080P090900091811260X10318280606060202300000183601170O21020106060K",
  "17341L0708213H0G08493H0108080K060604060818C0016001026ANLIJA4FHMBE06000074FHMBEX2JANLIJ",
  "A197010074FHMBEX2JANLIJA1970104BXGD4FHMBEX2JANLIJAXQ0XJKXKP0BXe0000B4FXGDHMBEX2JANLIJA",
  "XQ0XJKXKP246BXe0200CXGD4FHMBEX2JANLIJAXQ0XJKXKPXRL3469CXe030H00000005ZN0ANLIJA4F125010",
  "05ZN0ANLIJA4F12501049a52ZN0ANLIJA4FaF4a86a9K09g0000Aa52ZN0ANLIJA4FaF4a86a9KaHL11Ag0101",
  "040810030dkWXxWbvWiaueyWXWWZWmWWWWWWWWWXtWkeZXcYdWYqu90maWWmWWYWWaWWWWWWWWWmaoWWYeWaWm",
  "WYWeWWWWWWWWWWWWWW00eYWWgeWXgWYmYWXeWmWWeYXeWXWWYqeWXaaqWYWmWgWaWWWXY00eWWXcWWfWWuaaWe",
  "YieWWWXWWWmWWXWWWWWpWcXXWYWpYmWW00X/lx//fl/zh/w/x/zl+///lxyl/z//wdl/ypod/x+//h/t///zxV",
  "0000824056789"]
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_dense_flush_units : armIsa.Hints := _decH #[
  "D2F1631050103210A110O060603300160010024N6F162010024NB6020001020230ZWXL0XWem00ae00XWW00",
  "Xk//tlV00003240"]
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

@[expose] def hint_kissat_watch_large_clauses : armIsa.Hints := _decH #[
  "cA2J1N1F81050L0L003K0D090D060524320206051706182207060809060606061B130G060K060O2226030H",
  "06390906360606091L6024030H0030000036060600150P09010817360636313X13129030H0130000131010",
  "100793Q24030H0939090939090909150P0001081736393E3M090E06060G02040715060105060601051K000",
  "10K0K06063L0L0607040G56020K0G2K033K030L060G0603040G5L062E0M06060G020007150601050606010",
  "51L09010L0L060634040607000G56020L0G2L033L0304060G0603000G54064GT000000004AF8N6J4I1A401",
  "01AAF8N6JIARK4ISDMLJ1N016AoG113BT9J1AF8N6JIARKN0ML4ISD16BXc0100BAF8N6JIARK4ISDMLJ1N0XE",
  "60BoG0026XSBAF8N6J4IIA060003AAF8NY626JIARK4ISDXSBML19Ab4102A4IXSB6JIASDYRL8NRKAFY621PA",
  "qG110AAF8NYRLY626JIARK4ISDXSB3P91Ag8300DAF8NYRLY626JIARK4ISDXSBYU1YT9YSP10Dg810394IXSB",
  "6JIASDYRL8NRKAF09aG00184IXSB6JIASDAF8NYRL118G100A4IXSB6JIASDYRL8Na66RKAF0AeG002A4IXSB6",
  "JIASDYRL8Na66RKAF10AeG102A4IXSB6JIASDYRL8Na66RKAF31P0AeG300E4IXSB6JIASDYRL8Na66RKAFb71",
  "b90b8PbD90EeeG002D4IXSB6JIASDYRL8Na66RKAFb71b90b8P19DeG10374IXSB6JIASDAF8N07G00194IXSB",
  "6JIASDcSMAF8NcOE09fG00014I010001A4IXSB6JIASDcSMAF8NcOEcT90AvG002D4IXSB6JIASDcSMAF8NcOE",
  "cUEcT9d34d220DXfG000D4IXSB6JIASDcSMAF8NcOEcUEcT9d34d220DXfG006H4IXSB6JIASDcSMAF8NcOEdR",
  "6dG0cUEdPLdH1cT9d34d220HqfG00714I0100019XSBAF8N6J4IIAcSMf1ESD09k0002CXSBAF8N6J4IIAf2MS",
  "Df1EcSMf70f620Cy0000CXSBAF8N6J4IIAf2MSDf1EcSMf70f620Cy0006GXSBAF8N6J4IIAfV6fK9f2MfT4SD",
  "fL1f1EcSMf70f620Gjm0001020531XS51faWZsWWWWkZWWkuWkWWWWWWWWeWdiWWWWycWWzmWyWWWWWWWXvuky",
  "WWWydWidZmZmyXtXxnudWWWdXuZkWdXuZiWWmWWcWaZsWkWd+L0mWWnWmYWmeWWYWWWXWWYaWWXWWXYXWaXWmW",
  "WaWWWYWWaeWWWWWXYWWWWWWWeWWWWWWWWaWWemWWWWWWWWWWWXWoWWXWmWWWWWYWW00YWWWWWemeXWeaWWXaWW",
  "WaXXWnWWWWWnWmYWmeWWYeWWWeYYXYWWWWWnWWWWbWeWWWWWqWYWWWWaeWWWXeWWWWXeWmfWWWmefWWmWXWW00",
  "XoaWWWcXYWcencaWWWWWWmWWZaeWWWiYaWinYieWWWWWXWuuciWWakZmaXXmnukWpWfmeZWWXZmyXcXZmyXaiW",
  "WXWYWWfoWceWW00Xx/////c/lz/lp//yp///tzz+z////+j+/x+/d//vd///lxxzx////+yp///n/l////+d/x",
  "////ta///yl////yl+lj/y+/liZsl/z//V0000924056789A"]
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
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_flush_binary_watches_impl", [i64], []), 96),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
