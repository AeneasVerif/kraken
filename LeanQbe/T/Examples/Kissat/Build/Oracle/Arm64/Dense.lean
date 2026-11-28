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
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.ge), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.flag LeanQbe.T.Arm64.ArmCond.le)]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_full_dense_occ_cnt_fid : armIsa.Hints := _decH #[
  "R4001020202020230000314000526170102010328221702010106052001600103369M4N0216302000hWWsX",
  "Xu10eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/VXtWfkWumW00000"]
@[expose] def ext_full_dense_occ_cnt_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_enter_dense_ex_fid : armIsa.Hints := _decH #[
  "aL360716071607160A16071607060716190513070607371313160716070607161105130706075B1C1D0D86",
  "071E0E023F130G192606082H4101082H06080206060F060607060E0I0J410106060G060907150200050202",
  "00051K0L040K0K000032020007090G59060A080K0G2K033K0302060G0603090G52000A082A081M09010M06",
  "052032020605170M182207060801060M0M0M1M0605O00160010024N5F02000334N5FHA163010134N5FHA03",
  "000234N5FHA03000524N5F02000424N5F02000224N5F02000544NY3BY8DY5C1M401015Y3BY8DY5C4NYJM05",
  "00028Y3BY8DY5C4NYJMYQFYLEYM208b000074NYJMYQFY3BY8DY5CYLE0740009Y3BY8DY5C4NYJMYQFYLEYM2",
  "YV9169b0102AY3BY8DY5C4NYJMYQFYLEYM2YV9Z860Ab000494NZTIZUJZSEYJMYQFY3BY8DY5C1A9X6100A4N",
  "ZTIZUJZSEYJMYQFY3BY8DY5CZVA0AX600014N010001B4NZTIZUJZSEYJMYQFY3BY8DY5CZVAa310BXX6002E4",
  "NZTIZUJZSEYJMYQFY3BY8DY5CZVAa41a31a99a860EZX6000E4NZTIZUJZSEYJMYQFY3BY8DY5CZVAa41a31a9",
  "9a860EZX6007I4NZTIZUJZSEYJMYQFY3BY8DY5CZVAb10aMLa41aV2aN4a31a99a860IXiX60094Y3BY8DY5C4",
  "N1M401136cF9cG1Y3BY8DY5C4N16601006Y3BY8DY5C4Nd16cG1060001040010230ZWYXxWWWWWWdiWWWWycW",
  "WXxWXuWWWWWWWdWWWWWcXuiZeYyWd/beYebWWWYmWnWWXeWWWqWafYa10XWWWmeWWWWWaWnWWXYXWaXWmmWWeW",
  "WWaWWeqWWWYWWmWmWXWYeWWWWWXWWWWWWWWWWYaWWWWaWXWWWW80mWWeaamWeWYWWmWWnWmYWmeeWWamWWWmaa",
  "YaWWXWWeeeWmmXaWWmWWWWWWWaqeaYafXWWXbYXWnWem40mXWWavWWWWWWZaeWWWiYaWWvYaumWWWWWYZWWYWW",
  "WWuWXWWimWWWWWWWWWWWWWWWWWWWWWWWWWWW00d+/+lltsXxd/v/+l/+j+/x+/dd//ol//+/ttxt//z//dll++",
  "/zt/+////////sdltxtjz//znxz+z/k/NXWXmmef+auWcWXmWXoXWaXWuuWWjmWWXWeeaeWWYWWummXXWYeWXW",
  "WWWWWWWfumeaeoYWWYkaYXYWnW8000A24056789AB"]
@[expose] def ext_full_enter_dense_ex_fid : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 96),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_arena_sweep_m6", [i64], [i64]), 384),
   (("full_sweep_bins_m6cf", [i64], []), 96),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_full_enter_dense : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_enter_dense : List (SigEntry × Nat) :=
  [(("full_enter_dense_ex_fid", [i64, .bool], [.bool]), 656)]

@[expose] def hint_full_rebuild_watches_nosort_fid : armIsa.Hints := _decH #[
  "54303031303300160010014A01000224A7N02000202043420230XYWWW50XW00bWr0000l/r+nVgXk0000224"]
@[expose] def ext_full_rebuild_watches_nosort_fid : List (SigEntry × Nat) :=
  [(("full_arena_sweep_m6", [i64], [i64]), 384),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560)]

@[expose] def hint_full_rebuild_watches : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_rebuild_watches : List (SigEntry × Nat) :=
  [(("full_rebuild_watches_nosort_fid", [i64], [i64]), 592)]

@[expose] def hint_full_m6_dense_prop_lit : armIsa.Hints := _decH #[
  "aG2A1O0O0A0P1K2Q191R1N01010101013S0S0SD83902170P2T0U0T0109080V0V0X03L17050L01080X16909",
  "08120H03000G21080X001010L082303082103080101020G02000G0210070X0040L0X10T000V42170207020",
  "20327020242020202220121010808080831010P2H0X20000040G040L0G041L070F0X10T0U0V0L0X0441704",
  "0704040327090949090909290921010808080858C0016001020000000746AAX1SDK9OMNKR1170100746AAX",
  "1SDK9OMNKR1170107BXRU46AAX1SDK9OMNKRYALY1VY2X00BXW00009XST46XRUAAX1SDK9OMNKR20990200EX",
  "RU46AAX1SDK9OMNKRYALY1VY2X0XSTYDX1Y6L3041EfW0300FXRU46AAX1SDK9OMNKRYALY1VY2X0XSTYDX1Y6",
  "LYG1204FfW020EGXRU46AAX1SDK9OMNKRZ79ZUX1ZVTZH1a00ZTLZS4ZRX00GYW0002FXRU46AAX1SDK9OMNKR",
  "Z79ZUX1ZVTZH1a00ZTLZS40FYW000BHXK246AAX1SDK9OMNKRbA1bVUc0VbI0c1LbUTbTX1bSFXJ90HYYe0002",
  "FXK246AAX1SDK9OMNKRbA1bVUc0VbI0c1LbUTbTX10FYe0001020410bgWWWXnmbiZWWXjmWaWWcWWrWWWWuuY",
  "sXmWWsuWYWWWiWWWWWWYXuWbuWcYid//Zmbfq20eWWenYWWWWWWeYaWWWWWWWWWWaenWWWWWWaXYWWWWWWeWmY",
  "WYWYWmWWWWWWWWWWWWWWWW00aWWaenWWWWWWaXYWWWmnXemWWYaemWWWWWYWnWWWeembWgnWXWneeWneWeWqWe",
  "WWWWWYX00mWWWWWWWamWWWaWWWWWWWWeWWWWWWWYeWWWYWWWWaWWWWWueWvWYWaWWWfnWWW00/t//tkz/////t",
  "tzx//++zykd//xtk/////xx+z///lk/r/ez/y+ill+jl/Z+t/l/////xzVeWWenYWWWWWeeYaWWXXYZnuWWaen",
  "WWWWWaaXYWWWmnWgWtYWZXpmmXomWyXeWmWWWWWaY00003240"]
@[expose] def ext_full_m6_dense_prop_lit : List (SigEntry × Nat) := []

@[expose] def hint_full_m6_dense_prop : armIsa.Hints := _decH #[
  "C2A3601050603010306032106200160010024N6A020001020230XmWWT0XWXWm00me00mWW00l/sxlVfam000",
  "0224"]
@[expose] def ext_full_m6_dense_prop : List (SigEntry × Nat) :=
  [(("full_m6_dense_prop_lit", [i64, i32], [.bool]), 32)]

@[expose] def hint_full_dense_prop_unit_m7 : armIsa.Hints := _decH #[
  "Z736061N0E0P2X31B1A1I010106060609093J0J0J18310D170P220D0206060O173L0K0761220H03000G290",
  "80O06060L06082303080O06060L061811260X20318280606060202300000183601170P21020106060K1734",
  "1L0708213H0G08493H0108080K060604060818D0016001026ANLIJA4FHBBE06000074FHBBEX2JANLIJA197",
  "010074FHBBEX2JANLIJA1970104BXGD4FHBBEX2JANLIJAXQLXJ6XKO0BXe0000B4FXGDHBBEX2JANLIJAXQLX",
  "J6XKO204BXe0200CXGD4FHBBEX2JANLIJAXQLXJ6XKOXRK3049CXe0302DXGD4FHBBEX2JANLIJAXQLXJ6XKOX",
  "RKXV9204DXe020E00000005ZN0ANLIJA4F12501005ZN0ANLIJA4F12501049a52ZN0ANLIJA4FaF4a86a9K09",
  "g0000Aa52ZN0ANLIJA4FaF4a86a9KaHL11Ag0101040810030zuWdiWtaXmpXZmWaWWiYWWWWWWWWWXtWkeZXc",
  "YdWYqu90YWmWYWWWeWWmWWWWWWWWYWoeWWfWWmYWWmXWWWWWWWWWWWWWW00XWeWXfWWbeWgWeWbWYWWXWebWWa",
  "WWgnWWeeqWYWmWgWaWWWXY00XWWWauWXaWZWmmXWfnWWWWaWWYWWWaWWWWpWcXXWYWpYmWW00dz/l/zb//rl/h",
  "/l/r/x//z/ln//t//ez//dct/x+//h/t///zxVYWmWYwWWgmWqWmWgWaWWYWmkWWeWWtYWWuveWaXWWqWeWWWY",
  "a0000824056789"]
@[expose] def ext_full_dense_prop_unit_m7 : List (SigEntry × Nat) :=
  [(("full_add_unit", [i64, i32], [.bool]), 128)]

@[expose] def hint_full_dense_flush_units_m7 : armIsa.Hints := _decH #[
  "D2F1631050103210A110P060603300160010024N6F162010024NB6020001020230ZWXL0XWem00ae00XWW00",
  "Xk//tlVnWWem00003240"]
@[expose] def ext_full_dense_flush_units_m7 : List (SigEntry × Nat) :=
  [(("full_dense_prop_unit_m7", [i64, i32], [.bool]), 208)]

@[expose] def hint_full_watch_large_clauses_fid : armIsa.Hints := _decH #[
  "c82J1N1I160C81050L0L003K0D090D060524320206051706182207060809060606061M130G060K060P2621",
  "0H0306390906360606091L60240H030030000036060600150O09010817063136210H030639090636060609",
  "70240H030030000036060600150O0901081706315E3B090E06060G02040715060105060601051K00010K0K",
  "06063L0L0607040G56020K0G2K033K030L060G0603040G5L062E0B06060G02000715060105060601051L09",
  "010L0L060634040607000G56020L0G2L033L0304060G0603000G54064GR000000005AI8N6JDC4A1F50101B",
  "4AVD6JLFPLAI8NDCM1UKQ016BXm2113CX09M1AI8N6JLFDCUKQ04AVDPL16CXi0100C4AVD6JLFPLAI8NDCM1U",
  "KQ0XH60CXm20027XVMAI8N6JDC4ALF07000384AXVM6JLFVDAI8NDC08G001AAI8N6JLFUK4AVDXVMDCPL19Ac",
  "G102AAI8NYUL4AVD6JLFUKXVMDC1OAaG110AAI8NYUL6JLFUK4AVDXVMDC3O91Ab0300DAI8NYUL6JLFUK4AVD",
  "XVMDCZ11Z09YVO10Db0103AAI8NYUL4AVD6JLFUKXVMDC0AaG001AAI8NYUL4AVD6JLFUKXVMDC19AaG10294A",
  "XVM6JLFVDAI8NDCYUL1O9G110AAI8NYUL4AVD6JLFUKXVMDC31O9AaG300DAI8NYUL4AVD6JLFUKXVMDCaU1b0",
  "9aVO10DaG104A4AXVM6JLFVDcEBAI8NDCcAE0AnG00014A010001B4AXVM6JLFVDcEBAI8NDCcAEcF90BXnG00",
  "2E4AXVM6JLFVDcEBAI8NDCcAEcGEcF9cL4cK20EZnG000E4AXVM6JLFVDcEBAI8NDCcAEcGEcF9cL4cK20EZnG",
  "006I4AXVM6JLFVDcEBAI8NDCcAEdD6d20cGEdBLd31cF9cL4cK20IXinG00714A010001AXVMAI8N6JDC4ALFc",
  "EBeJEVD0Ay0002DXVMAI8N6JDC4ALFeKBVDeJEcEBeP0eO20DXy0000DXVMAI8N6JDC4ALFeKBVDeJEcEBeP0e",
  "O20DXy0006HXVMAI8N6JDC4ALFfH6f69eKBfF4VDf71eJEcEBeP0eO20Hxm0001020430YfWWzmWWWZmuWZsWZ",
  "mWWWWWWWYWXxWWWWdXmWdiWdWWWWWWWWkxmkWWWkXuZkWyZmcydWWWdWyXtWdWyXsWWaWWXmXWzmZmX/oL0aWW",
  "aeaWmaYWWWmWWWeWWnWWWeWWemeXWeaWWXWWWWmWXYWWWWWWemWWWWWWWWWWWWWaeWWWWWWWWWWWWeamWWeaWW",
  "WWWWmWW00mWWWWYaYWeYXWWWfWWWXWeeaeWWWWaeaWmaYWWWoWWWYWmmemWWWWaeWWWXeWWWWYmWWYaWWWWqWW",
  "WWWqWaYeWWaYYeWaWWeWW00inWWWXmemXoafnWWWWWWaWWWvYWWWZWnWZaepYWWWWWWecfmcWWYdWyXcakXuYi",
  "ZWWXZmkWpXZmkWoZWWWeWmWYimXoWWW00k/////vtx/lxy///a///z/lltl////plt+/tv//+f///x++/k////",
  "/ta///yl////u///xol//+d////+d/pxl/dtxxWzp//l//VXWWWWWceaWmaZWWWxWWWYWmmemWWWWimeXWecWW",
  "XsWWWaXXWnWWWWWexWWWZmWWWWdWWWajmWWXuWWWWXuWiamWueaa/YiWWmWW0000A24056789AB"]
@[expose] def ext_full_watch_large_clauses_fid : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hints : List armIsa.Hints := [hint_full_dense_occ_cnt_fid,
    hint_full_enter_dense_ex_fid, hint_full_enter_dense, hint_full_rebuild_watches_nosort_fid,
    hint_full_rebuild_watches, hint_full_m6_dense_prop_lit, hint_full_m6_dense_prop,
    hint_full_dense_prop_unit_m7, hint_full_dense_flush_units_m7,
    hint_full_watch_large_clauses_fid]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 96),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_arena_sweep_m6", [i64], [i64]), 384),
   (("full_sweep_bins_m6cf", [i64], []), 96),
   (("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("full_add_unit", [i64, i32], [.bool]), 128)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
