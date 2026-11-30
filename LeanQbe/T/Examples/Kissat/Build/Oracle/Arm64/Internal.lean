module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X15))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 0 .w64),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.flag LeanQbe.T.Arm64.ArmCond.eq)]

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

@[expose] def hint_kissat_zero_tables_part1 : armIsa.Hints := _decH #[
  "Y72000111213141516170809084A0A0A3B0C0D0D0B0EBE2EBE2EBE2F0A090G4A0A0A5A2F0G1A1F081C1404",
  "0809081F0F7F0A090G3F0G141F0F7F0A090H3F0H1A1I0I7F0I091H3F0HE0000000014I01000094I70L7J6H",
  "5F4D3B2911F9010094I70L7J6H5F4D3B2911F9010614I01000114I01000034IZJ4ZGC1F3010034IZJ4ZGC1",
  "A3010614I01000024IaB41F2010024IaB41A201031b0A1F101001b0A1F101001b0A1F101000XmWbgrWmcWX",
  "greaXmWgrgWWXeYmbcyYqWYpkzggjxrfftkrWWyYqWXgr90mYaWWWWYWaWWWWWmXWWWWWWmWmYWWWWWeWWWWWW",
  "WWWWWWWWWWWWWWeWW00eXYWWWWXWYmWWWWeWqWWWWgeWeXWWWWWbWWWWWWWWWWWWWWWWWWWbaWW00mXWWWaWYW",
  "eWWXWWmYWWWeWWWWWWWimWWmWceWWWvWWWZaWWWimWWWWW00ddzv////y/ul////d+Z////Xl/ly/////m////",
  "///////////////mt//V00000"]
@[expose] def ext_kissat_zero_tables_part1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_zero_tables_part2 : armIsa.Hints := _decH #[
  "R2J141C1D1B111213151617101E1K1F1A1L1M080908X8I0N090GKI0G303X4A6JX2F030000IX4A6JX2FX0KU",
  "ES0Q7O6I2X8MX6LM5K3G1EBCDAC841II0100IX4A6JX2FX0KUES0Q7O6I2X8MX6LM5K3G1EBCDAC841II01000",
  "bmbgrjgwreWbgrjgwrjgrhgsrgWWrgrgrgL0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWW00XWWWWWWWWgWWWWW",
  "WWWWWWWWWWYoWWWWWW00XWWWWWWWWWWWWWWWWWWWWWWW00/y////////X///////////////uh//////V00004",
  "0123"]
@[expose] def ext_kissat_zero_tables_part2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_fixed_bytes : armIsa.Hints := _decH #[
  "N1A04040C0C0F0D0D0D0H0F04040C040D040A040I040F04000000000YqWcA0l/+/V00000"]
@[expose] def ext_kissat_fixed_bytes : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_ptrs : armIsa.Hints := _decH #[
  "XI310D0D0C0C0B0404040A0H0B0F1F1F1D1D1D1D1D1C1C1C1C1C1C1C1C1C1C1C1C1C1C1C14110414141414",
  "1414141A1F0A1F1A000banaofaoaofaofaofaofaoeW000000aWWWWWmWWWWWWWWWWWWWWcA0/////////////",
  "/////////z/V00000"]
@[expose] def ext_kissat_init_ptrs : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_header : armIsa.Hints := _decH #[
  "36AY0F0F000XgrgrgrgrgrYrgrgrgrgrgrgrgrgrgrgrgrgr500000eWWWWWWWWWWWWWWWWWWWWWWWWW00d///",
  "/////////////////////////////////V00000"]
@[expose] def ext_kissat_init_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_max_vars : armIsa.Hints := _decH #[
  "XJ4I09040D0G0H0D0D0H0D0I0I0B040I0I04040H0I1I0D0B0B0101040202020H040B0B010B020B0D0B0D0B",
  "040B0D0A0A0H0I0H0I1035F4C6A1I3010102045000a40Y20XYqWcgWynX00Xf//+//x/qvR0YWW0000"]
@[expose] def ext_kissat_calc_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_extend_cap : armIsa.Hints := _decH #[
  "61F090F0F0H0F00000000000YR00000"]
@[expose] def ext_kissat_calc_extend_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_calc_scratch_cap : armIsa.Hints := _decH #[
  "81H090F0I0I090I0I1001I001000000010G0Zw100000"]
@[expose] def ext_kissat_calc_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_arenas : armIsa.Hints := _decH #[
  "YG560617040C0C0D0D090D0C0C0B0B040409030501010C0C020404040A0H020F1F1F11111111111C1C1C1C",
  "1C1C1C1C1C1C1C1C1C1C1C141504141414141414141A1F0A1F1A2F0A1F0A1A1F0A170A1D131B000fanYenf",
  "afaofanaofaofaofaofaoWWWWW900000aeYaWXWWWWWaWWWWWWWWWWWWWWXomoW00X////////////////////",
  "////////l/v+/V0aa0000"]
@[expose] def ext_kissat_init_arenas : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_state_impl : armIsa.Hints := _decH #[
  "b26K1A0F0D0D0B0B0I0101010H0I0D0D0B0D010D0F0D0F0D0I0D0H0F0I0D0H090A0B0G0H0B0B0H0B0F0F04",
  "0A0F0F0A0A0H0L1L0A0B0B01010F0202020H0F0B0B010B020B0A0B0A0B0F0B0A0G0L0H0L0A0D0D0B0B0F01",
  "01010H0F0D0D0B0D010D0A0D0A0D0F0D04090A010F090D0D0H0D090B0F090F0F12020B0B03030H09020F0B",
  "0I0I0H0D0F0B641J1D1B111213151617101E1N1F1K141C1L1M080908X8I0A090GKI0G7001I0010366MAK8O",
  "X6I7JX7D1L6010296MAKYPL8OZH4ZJAZK1ZQDX6I1F9010166MAKYPL8OZH4ZJA3DFB603013bPCaRJbN40300",
  "00IbPCaRJbN4bLKbJFbHNbFEbD0b75bTMbRLbB7b96b53b32b11aVBaTD1II0100IbPCaRJbN4bLKbJFbHNbFE",
  "bD0b75bTMbRLbB7b96b53b32b11aVBaTD1II0101063040360271aC5XWWWW0bmbgrjgwreWbgrjgwrjgrhgsr",
  "gWWrgrgrgrWrWWWWWWWWWWWWWWWWWWWWWWWWWWWWWG0YWWWWWWWWmWWWWWWWWWWWWWWWWaWWWWWWWWWWWaWWWW",
  "WWWWWWWWWWWWWWaaWWWWWW20XWWWWWWWWgWWWWWWWWWWWWWWWYoWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWYYmmW",
  "WWW00XWWWWWWWWWWWWWWWWWWWWWWWWWWWuXrWeWXrWXomgqWcgWynXWWbeWiq00d/y////////X///////////",
  "////uh/////////muv/zaxp//t/ul/+//x/qvwkl/z//V0YWWWWWWWWW00140123"]
@[expose] def ext_kissat_init_state_impl : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_init_arenas", [i64, i64, i64, i64], []), 0),
   (("kissat_init_header", [i64, i64, i64, i64], []), 0),
   (("kissat_zero_tables_part1", [i64], []), 0)]

@[expose] def hint_kissat_init_state : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_init_state : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 48)]

@[expose] def hint_kissat_init_workspace : armIsa.Hints := _decH #[
  "55H0D0G0K041001K0010102007000e009040//5000010"]
@[expose] def ext_kissat_init_workspace : List (SigEntry × Nat) :=
  [(("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]), 48),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_deactivate_variable : armIsa.Hints := _decH #[
  "ZN440F0P1C1B2D18010B0B0Q1D080D0D0D0A1D1B121C1A0C0G0A0G110Q110Q110Q0A0P01010P21012C0P2A",
  "1A0P2C2C1D1A1B08090B0G210Q012E080E0G2A090D011B1F0F04090G2A08220814043A0A0C092C0P584109",
  "0A07151302030P0H2I0820040F0P6I0I0P2B0C0G24040G260H0F0I04395D03040F0PD0000000164I849F5F",
  "CC6A06X800344I845F9F04400094I845F9FX6CX0DX8AX2BX4209YK00484I845F9FX6CX0DX8AX2B08YK0027",
  "4I845F9FX6CX0DX8A07YK00200000063Z2EZ0E4I0320045Z2EZ0E4IZ91Z8D1F521107Z2EZ0E4IZ91Z8DZO2",
  "ZBB1F721184aL7Z2EZ0EaKA1D441108aL7Z2EZ0EaKAaN5aI1aQ2b40434FD84482AbBDaL7Z2EZ0EaKAaN5aI",
  "1aQ2b83b403FI4A93200yWXxWZWucZWccWgWWkWjuudWccWgWuWZWuWYraiYcWepWWeWnWbgmWaWbr10eYWWWW",
  "WWWWWWYWWWWWWWWWWXYWaYamWWWWWWWWWYWWWWWWWXXWmW00YWWeWaXWmYWmqWaWWXWYYWWmmqWaWnWYXYeWWX",
  "WWmWWaXWYafWWWWmmWW80iWWvWXWeYXWYYWWWWcWaueZeYYWWWWWXWeWWWWaWYWWXWeWWWamWWWWYWW00///v/",
  "/iltz+/v++d/t//z/xx/+++d/t+aZhyfl//z/+///mz/utX///++/l/F00000"]
@[expose] def ext_kissat_deactivate_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_init_fresh_variable : armIsa.Hints := _decH #[
  "Y43C1B111213151D1617101E1A141A1N0F040N1N0N1N0N14041A040AEA1A140H7A0814091D0C1A081A0904",
  "0A34090B02011A0A0C090G240813081C0C34040D092D0P585F0F404X4F5F4IN704200114I01000854IZ52X",
  "4F5FZ4B1A5811074IZ52X4F5FZ4BZI3Z611A78116R23073231602328R227012271822720aWZmZkcXuXZWaW",
  "kWnaegconbrrgrgXYaegrgrgL0mWWWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWW00eWmmWaegWaWYaXXWWWaWWWWW",
  "WWWWWWWWWW00XmXcYWwWXWWWcWWWWWYWWWWWWWWWvpaWWWWW00Z////l++//tlZ/t/xtzz///t////////////",
  "///V00030"]
@[expose] def ext_kissat_init_fresh_variable : List (SigEntry × Nat) := []

@[expose] def hint_kissat_classify : armIsa.Hints := _decH #[
  "J2F1A0A090F0A091F0F080F0F140F0F0A0A080I30000000014I1A1010224IEA1F20100050Y00aWYXX0000l",
  "t/xzzV00000"]
@[expose] def ext_kissat_classify : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_zero_tables_part1,
    hint_kissat_zero_tables_part2, hint_kissat_fixed_bytes, hint_kissat_init_ptrs,
    hint_kissat_init_header, hint_kissat_calc_max_vars, hint_kissat_calc_extend_cap,
    hint_kissat_calc_scratch_cap, hint_kissat_init_arenas, hint_kissat_init_state_impl,
    hint_kissat_init_state, hint_kissat_init_workspace, hint_kissat_deactivate_variable,
    hint_kissat_init_fresh_variable, hint_kissat_classify]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal
