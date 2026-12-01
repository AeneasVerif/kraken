module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rdi, Reg64.rsi, Reg64.rax, Reg64.rbx, Reg64.r8, Reg64.rdx, Reg64.r12,
  Reg64.r15, Reg64.r13, Reg64.r14, Reg64.rcx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rcx), (.gpr Reg64.rax),
  (.gpr Reg64.r9), (.flag CondCode.z), (.gpr Reg64.r8), (.gpr Reg64.rbx), (.flag CondCode.c),
  (.gpr Reg64.rdi), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r12), (.gpr Reg64.r15),
  (.flag CondCode.l), (.gpr Reg64.r13), (.slot 11 .w64), (.gpr Reg64.rbp), (.slot 1 .w64),
  (.slot 7 .w64), (.slot 2 .w64), (.slot 12 .w64), (.slot 8 .w64), (.slot 3 .w64),
  (.slot 13 .w64), (.slot 0 .w64), (.slot 10 .w64), (.slot 9 .w64), (.slot 6 .w64),
  (.slot 4 .w64), (.slot 5 .w64)]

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

@[expose] def hint_kissat_transitive_reduce_literal : x64Isa.Hints := _decH #[
  "b9403112131414043404350506070558592A01241604040B0B21080C2409016A070A4D0D3808080C094706",
  "1606060409040E110202060E07060709092F06091C09090C2C490407110E0E060C09040969013A09182A2A",
  "2A0904040B04073A0A3408060C093D0811090A0A090D0609190A0B6838383804080B096A04093404243A57",
  "3G090G090G090G090G0921094406110A09740C0G092C0G090G0919040BA40C0B093409050505440B04O001",
  "4001027QHX25G34I5JE2EK2E77G200DQHX25G34I5JE2EK6LX1MIN80LOX8P27GDaeG206IXPQ4IXFRY0S80IN",
  "QHX256LX1M5JLOG3XGGXOQX8PE2EK3ECDIXnm0300JY0S4I6LXGG5JG3XPQXFR80IEINE2EKLOXOQQHX25X1MX",
  "8P44C7AJimWG402KXPQ4IXFRY0S80IEINQHX256LX1M5JLOG3XGGXOQX8PYDTE2EK34CAKZZW0300KXPQ4IXFR",
  "Y0S80IEINQHX256LX1M5JLOG3XGGXOQX8PYDTE2EK24CKZZW0200OY6UY9VY0S4IYQ8YKD6LXGG5JYEAG3XPQX",
  "FR80IEINYDTEKLOXOQQHX25X1MX8P2C4OimWu0203RY6UXPQ4IXFRY0S80IEINQHX256LX1M5JLOG3XGGXOQX8",
  "PY9VYDTEKYQ8YKDYEAZ17YTCYU40RuccW000JJQHX25G34I5J6LX1MIN80LOE2EKaREXGGXF7XOQX8PXPQaTD0",
  "JZWYG000MXPQ4IXF7aTDY0CY0S80I4INQHX256LX1M5JLOG3aREXGGXOQX8PE2EK1AMuiW0102FQHX25G34I5J",
  "E2EK6LX1MIN80LOX8PaREXGG17FaeG101HQHX25G34I5J6LX1MIN80LOE2EKaREXGGXF7XOQX8P0HZWYG002MQ",
  "HX256L4IX1MIN805JLOG3aREXGGXFRXOQX8PbFUXPQbQVbG7bSCE2EK14MuaG100NQHX256L4IX1MIN80545JL",
  "OG3aREXGGXFRXOQX8PbFUXPQbQVbG7bSCE2EK1ANXmiG105MQHX25G34I5J6LX1MIN80LOE2EKaREXGGXFRXOQ",
  "X8PbFUXPQbQVbG7bSC0MZWYG000MQHX256L4IX1MIN805JLOG3aREXGGXFRXOQX8PbFUXPQbQVbG7bSCE2EK14",
  "MuaG100MQHX256L4IX1MIN805JLOG3aREXGGXFRXOQX8PbFUXPQbQVbG7bSCE2EK14MuaG10C34I5JeFE03200",
  "194I5JeFEeG7E2EKX25QHG31C921009X25G34I5JeFEeG7E2EKQH2GC9820784I5JeFEeG7E2EKX25QH082000",
  "94I5JeFEeG7E2EKX25QHG3149210094I5JeFEeG7E2EKX25QHG3149210XE020017231202372423834433321",
  "1M23B3163D43C5326M221C02271222880230322396023A5223A5023A522351G4365343J2227H2227922277",
  "222792228522271222702227B2227122273222762256B225A0225AN23A54226042343523540225AD225A62",
  "25AXP2235142642103225A0225A5226D02210XC229BYQ22313ZU5l///////////VXM5l///////////VYI52",
  "XuWhmWiWYrgsWWWXmX+uYcWWWWWWWcdvucZmZyWXvvv+WWWWXcWZpmWWvsWWWmWWWmWjpWXWZWWWmWWeuWy+cW",
  "XmcWbmX+/WkkgqT0YYWWaWeWWWWWnXWYWWYWWXXWmmmaWWWWWWYWWeWWWWWWmmaWWWWWWYeWWWWoWaYWWYWWXW",
  "aWaWWWnaWWWWWWXWWWWWaWWWWWWWW00XWWYWbWWWWaemmXWWXamammeeeYWWWWWWXWWbWWWWWaegYYWamWXWaW",
  "WXWfWYXWWXWWWqYqYoWWeooWmWWWamWeqeYYWWYWWWX00ZWaWmWWYYWWWmWseWYWWWWWWWWWuWWfmXiWmuuusY",
  "WWWmYWXnWmWeoWWWWWWYeWWnWWWWWWYeWWWeYigYWWmWWWmWYaWcaWW00Z//z//v/m////pkklyX+ys/s+lddd",
  "v//////y//m/////plfuh/s//z/t//z/j/vzf/z//+twdwXf/cwx+////s//kXlxx//x///zV000E64079A8"]
@[expose] def ext_kissat_transitive_reduce_literal : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_transitive_sort_candidates : x64Isa.Hints := _decH #[
  "X429121G10280304040B17070911140D093I3505351B1A233C0C3C19060B1B3E0904070701B000000015AG",
  "C0F8825Q17501006I45Q82AGC0F817601025AGC0F8825Q17501016AGC0F8825QQ70600007AGC0F8SDQ7825",
  "Q1E701019UEAGC0F8SDQ7825QX1I159e01019AGC0F8SDQ7825QUEX1I149e0100AAGC0F8825QQ7UEX1IXB5S",
  "D14Aa0101DXD4AGC0F8825QQ7UEX1IXEASDXH3XB51CDYe0102DXEAAGC0F8825QQ7UEX1IXB5SDXH3XD40DYe",
  "000232302722600XmaWXuyuXuyuWWWWwK0XWmXWYWWWWWWWWWXWWW00meWmfeWWWeWWWmemeW10mWWWuiWWuie",
  "aWWWW00+/d+/jl///l//+/kll/T000264079A8"]
@[expose] def ext_kissat_transitive_sort_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_transitive_reduction : x64Isa.Hints := _decH #[
  "XN411I142606062G1310014A0A060309360309240E03091B312116112I5136002606161116002606110D09",
  "160D09110D092D095D092404298001I001002485D0200048CO48KGILMQO0OJ5D1E80100A48AIO0OJMCMQKG",
  "5DCOIL2E3A02069CO48XFEKGILMQO0OJ5D0900012CO481I201008CO48XFEKGILMQO0OJ1D80104ACO48XFEK",
  "GILMQO0OJXLDXUI0Am000C04072041J23336231A0430B323Y82230122A1X222A1722A1722A1722A1P22332",
  "22330XoW/WWZWaWmYWWoeWXu/ienXqWWiWyWcXgWcq30eWWXWaWmYWWmWWYaYWXYaWWemWmWmWWWWWW80YWaWW",
  "WmYefXaqXaomYXWWnYYWaeWfWfWaWbeW40ZWWWWWWWWWWWWWWeYaWWWWWWaWaWYWWWWW00Z/x/p//+lvlbysdz",
  "su/xz/+zxx/td/b/a/t/rl/N000464079A8"]
@[expose] def ext_kissat_transitive_reduction : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_transitive_sort_candidates", [i64, i64], []), 72),
   (("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]), 456),
   (("kissat_search_propagate", [i64], [i64]), 1016),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_transitive_reduce_literal,
    hint_kissat_transitive_sort_candidates, hint_kissat_transitive_reduction]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_search_propagate", [i64], [i64]), 1016),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive
