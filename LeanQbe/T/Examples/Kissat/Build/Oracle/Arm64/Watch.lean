module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X14)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X7))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 2 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt)]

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

@[expose] def hint_kissat_vector_sift : armIsa.Hints := _decH #[
  "V400102530303030304030520000000000006030441010000000002200001023000000003475879301A303",
  "014475879DA23440221020010ZWZWWuWc00YWW00aWeWWWXWW40XXvWkeZo00dp/l/p/y//J00000"]
@[expose] def ext_kissat_vector_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_vector_radix_sort : armIsa.Hints := _decH #[
  "b46B0C0D100E1000700F0G0630063F0F0F0F0F0F0F0F0F2H0H3F0F0F0F0F0F0F0F0F2H0H3F0F0F0F0F0F0F",
  "0F0F2H0H3F0F0F0F0F0F0F0F0F2H0H000F0G053F0F0F0F0F0F0F0F0F2H0H00054H0H0I0F00063F0F0H0H0H",
  "0H0H0H0H2I0I0J0J5F0F0H0H0H0H0H0H0H2I0I0J0J5F0F0H0H0H0H0H0H0H2I0I0J0J5F0F0H0H0H0H0H0H0H",
  "2I0I0J0J200F0G053F0F0H0H0H0H0H0H0H2I0I0J0J20054F4F4F4F000F0G054F00050406G000000009CDBC",
  "AB79814758639A1490101A8179D44758CDBCAB639A0A0000ACDBCAB7981D44758639A10A0100ACDBCAB798",
  "1D44758639A1FA0103ACDBCAB798163D447589A0A0000A8179D44758CDBCAB639A10A0100A8179D44758CD",
  "BCAB639A10A0106ACDBCAB816379D447589A0A0000ACDBCAB798163D447589A20FA0201A9AD4815863CDBC",
  "AB79470A0000ACDBCAB816379D447589A10A0100ACDBCAB816379D447589A10A0106ACDBCAB79814758639",
  "AD40A0000A9AD4815863CDBCAB794710A0100A9AD4815863CDBCAB794710A01000XuWZvy+kWWcXmWuWcXmW",
  "zmiWdiZWXxWuWiWWWuWiWcWWiWdZWXuuWkcWZWWZWWrgqW00XXWWmWWWWWWoWWWWWmWWWWWWWWWWWWWWWWWWXa",
  "WWmWWWaWWWWWWWWWWWWWWWfWYWWWWY00mmWgWWWWWWXWWWWWgWWWWWWWWWWWWWWWWWWWYWWeWWWYmWWWWWWWWW",
  "WWWWWWmXeWWWX00XWeaYWWWYeskeXYeskiobppaniyvahdaWWWeWbpoWebppXiyuhdcYvvWWXWaWWWmG0kkl/X",
  "//////y/////X///////////////////v//d///ul//////////////+lyd///zP00000"]
@[expose] def ext_kissat_vector_radix_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_defrag_vectors_impl : armIsa.Hints := _decH #[
  "aV27061I0I171C180E6000000909340K05000F060A2001030503053K0G0903100002190309000G040E140A",
  "00020E53030303030309052A0A0A0A0A0A0609034A0A0000000002230A00020E0E030E192A06030E590909",
  "0909090A05200000000000060A094000040404040229000402030E030E03030909030309090E43030J0J0J",
  "0H0H34040E0F0F0H0H0E030G190309002020290A030G1503430A05030I0B05H0000000144DECC7G831AF40",
  "30054DECC7G8AI513AHF505055ECC7G84DXF10500045XF1G8ECC74D0500005XF1G8ECC74D14501016Y34XF",
  "1G8ECC74D3A0F603027Y34XF1G8ECC74DYAF293702255XF1G8ECC74D13501016XF1G8ECC74DZL3304F6030",
  "27XF1G8ECC74DZL3ZVF2A97022514D1I101005ECC7G84DXF12IB502018ECC7G84DXF1bKBbJIc24080001BE",
  "CC7G84DXF1bKBbJIc24bRJc5Fc7H1AB0100BECC7G84DXF1bKBbJIc24bRJc5Fc7H1AB0100BECC7G84DXF1bK",
  "BbJIc24bRJc5Fc7H1AB010502023cOA3343133053423260A2432312502242624A3343133053423260A2432",
  "312502242620fXWWWkWWZciWWWWZmZWWWWWWWuWuWcWXmWcWWWWiWiWZWWuWWWYYWWWWiWkWaYqH0YWeWYaWWW",
  "WWWXWWWWWWXXYWWWWWWmWYaWWafWWWWWWeWXaWWWWaXWmWWWWWWW00XWaWXYWWWWeWWmWWYWWWmnWYWWWWeWXY",
  "WYYamXWWWWaWWoWoWmYemeWXWWWeW40XWWWWWWqXnfWYneWWWekeZoWymWYWWWWadaXvWkeWWXWeWWWWaWcaWW",
  "W00Z//y/p/zv////dp+///x//+ki/x/y//d/yx/xxslz/+l/p/+v+u+/xkldzr///l/N00050"]
@[expose] def ext_kissat_defrag_vectors_impl : List (SigEntry × Nat) :=
  [(("kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], []), 0)]

@[expose] def hint_kissat_push_watch_slow : armIsa.Hints := _decH #[
  "a55L17070G0E0E170K170K17270G0711010G170711010G2M1N1O0P0P0P01013H0H0Q0K0K170705170E170O",
  "052K380Q07180K08022K3H0H0Q081A02280K0K380K0K3H0H1702070K0I0I07060I170705170E07070H0H27",
  "0O05070I05480F0F0B0B0E0G0E1A000A0J2J2J2J0A000G05470A05072K3Q07030G130373010G0533050707",
  "170303030IM0017001017797R8Q636S4T9L07V0027797R8Q636S4T9L187V1027797R8Q636S4T9L187V1008",
  "797R8Q636S4T9LO808V003G4TXPQXAM9LXOH797RXCN8Q636SXHPXJ1XEOXNHX880Gnx0002C4TXPQ8QXAM9LX",
  "HP797RXCN636SXEO0CXs400374TXPQY478QXAM9LXHP078001F797RXCN8Q636S4TXPQXEOXAM9LXHPXJ1XOHX",
  "NH0FmXR001G797RXCNYF78Q636S4TXPQXEOXAM9LXHPXJ1XOHXNH0GXWZJ00264TXPQYF7XAM9LXOH060003C4",
  "TXPQXAM9LXOH797RXCNYF78Q636S0CZp000254TXPQXAM9LXOH050002B797RXCN8Q636SXPQ4TXAM9LXHP3BH",
  "IBXR301D797RXCN8Q636SXPQ4TXAM9LXHPZRIXEO2BHDXR202F4TaHIaJ8aGHXAM9LXHPaLFXPQ797RXCN8Q63",
  "6S0Fzm0000G797RXCN8Q636SaGHaJ8aNBaLFaHIXPQ4TXAM9LXHP1AGXR100G797RXCN8Q636SaGHaJ8aNBaLF",
  "aHIXPQ4TXAM9LXHP14GXR10694TaHIaJ8aGHXAM9LXHPaLFXPQ09000184TaHIaJ8aGHbRQXAM9LXHP0800009",
  "4TaHIaJ8aGHbRQXAM9LXHPaLF139010094TaHIaJ8aGHbRQXAM9LXHPaLF19901050A3273110860950A3XI42",
  "72211X34272211ZG230B462722112B01cH6eWcWXgreWWZmuWkWWiiiWWWXWWWXWmWXWyWZmcYWZmuWmWZmueY",
  "XWXuYqWoWeeaeeW20YWaWWWWWYWaWmWaWWWWWWaWWWWeeWWeWXWWXWmWWaYaYWWaWWmmfWWWWeWWWWWYWa00XW",
  "YmWWWWmWYWeWYmWWWWYoWYWWaaWWaWWmeameWWYXYWWWYYWeeamWWWaWYXWXXWoG0ZWWYWeWWXWeXmeWWWeWWW",
  "WWWqWmWWYWmWaiWXmYWWnmemWWXmfWWaWWumWWWWWWWWWW80l//y/ul///+l/x/d/ul////uh/ud/tpolt/+/l",
  "s/Z//xyx///xv/lds////t/xz/zz+gV00037A8C9DEF"]
@[expose] def ext_kissat_push_watch_slow : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_push_watch_impl : armIsa.Hints := _decH #[
  "XK581A0A0G0E0E011A140E16000F0610000F061I1F1H0I0I00003J0J000E04022K33010I0G2I0K0K3I0K0K",
  "3J1802080K04022K3J01A001700101681796347589806N0025475863798105U001981IAG179634758K4980",
  "9YP000981IAG179634758K49809YP005747G1IA81X3F98X7I078001D47G1XF0X3F9881XDJ79X5H6358K4IA",
  "0DXt0002A47G1X3F9881XDJ79X5HXF0630ApG002647G1X3F9881XDJ06XG004747G1XF0X3F9881XDJ07Z000",
  "00kZWWXXuWdWiWWycWZmgWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYW",
  "WWuWZWaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00000"]
@[expose] def ext_kissat_push_watch_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_defrag_vectors : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_defrag_vectors : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_push_watch : armIsa.Hints := _decH #[
  "XK581A0A0G0E0E011A140E16000F0610000F061I1F1H0I0I00003J0J000E04022K33010I0G2I0K0K3I0K0K",
  "3J1802080K04022K3J01A001700101681796347589806N0025475863798105U001981IAG179634758K4980",
  "9YP000981IAG179634758K49809YP005747G1IA81X3F98X7I078001D47G1XF0X3F9881XDJ79X5H6358K4IA",
  "0DXt0002A47G1X3F9881XDJ79X5HXF0630ApG002647G1X3F9881XDJ06XG004747G1XF0X3F9881XDJ07Z000",
  "00kZWWXXuWdWiWWycWZmgWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cXYW",
  "WWuWZWaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00000"]
@[expose] def ext_kissat_push_watch : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_pop_watch : armIsa.Hints := _decH #[
  "X43819090G1F1109090904043A0A030K050910050H040409010G190979000G0539050H1803400000004547",
  "Q3DF78X1H050000747Q3DF78X1HPAX341970100747Q3DF78X1HPAX3411701000mXmWgrgWWWYWdWg20mXWWW",
  "WWWmWWWWW00eWqWWWWaWegWWWG0mYWWWeYYWWZYW80l//d+Z////p/ZZ//+V00000"]
@[expose] def ext_kissat_pop_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unwatch_large : armIsa.Hints := _decH #[
  "Y83819090G1E1H1901010100003I0I06041E00024A0K010A0A0102010301053A0K0105002A0A0K0105120A",
  "1E054303012A0G300A00000F1A130A0G2A0G01010000010325416I0I18089000000036H9T447FH78RI1160",
  "1018H9T447FH78RIX0063118a01037H9T447FH78RIXE3117Y01066H9T447FH78RI23160202647FH78RIH9T",
  "4231602006H9T447FH78RI313060302647FH78RIH9T423A60201647FH78RIH9T40600000adkdmWWWYeWWdm",
  "aWWiWcWWWZmYXuYo20aWYYWWWWWamXWWeWWXWWWWWWWW00YWXXWWWmWYemoWamaWmeXaeWWaG0pcYmXeWWXeWY",
  "mWWWaWYWWcXmWWumW80Z/////x/yy//+l/xk+f/o/t+llztl//sV00000"]
@[expose] def ext_kissat_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_binary : armIsa.Hints := _decH #[
  "X14909080203020K090K191A474102010801070707070731010105391E07090K071530017001043X18KAXD",
  "117311013X18KAXD117311000XiWyWZxwmW10aWWWWWWWWWWW00YYYWeWWWWWaqG0aYigXvuWW00/xvx/l/+l/",
  "/mWV00000"]
@[expose] def ext_kissat_has_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_remove_binary_watch : armIsa.Hints := _decH #[
  "XB3813030G1F190303030A0A3H0H0K010530031E050A0A000K151A000G6A3A3A3A030A0G056A03053H0H18",
  "08700000002647DF78PHF9R11360100747DF78PHF9R1641A7Y0101747DF78PHF9R1641A7Y0103647DF78PH",
  "F9R1060000647DF78PHF9R11360100647DF78PHF9R11360101020G11X352adWduWZpppyWWWWYiWdWg20aWW",
  "mWWWWWWemWWWWWWW00YWWgWWWWWYWemaWfWWWG0pWYuXXnnniXWWXWaWZYW80///v//X/////v/kit/j//+V00",
  "000"]
@[expose] def ext_kissat_remove_binary_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_delete_binary : armIsa.Hints := _decH #[
  "Z83819090G1F1109090909093H0H0K0A0534001E05090905040K0519040G6030303009000G056009053H0H",
  "19090319090G1F1109090909093H0H0K0A0534001E05090905040K0519040G6030303009000G056009053H",
  "0H190919013A0A1E080A0831011E0301180E08D00000000347635803600284763DF78PHF1RA58108a21008",
  "4763DF78PHF1RA58198a21058476358DF78PHF1RA08600084763DF78PHF1RA58198a210084763DF78PHF1R",
  "A58198a210634763580360028476358YTFYN3Z9HYV1ZBA10861008476358YTFYN3Z9HYV1ZBA19861058476",
  "358YTFYN3Z9HYV1ZBA0860008476358YTFYN3Z9HYV1ZBA19861008476358YTFYN3Z9HYV1ZBA19861002X35",
  "2ZJ52YYkXdaXXuX+WWyyy/WWWWWauWkWqaWmyW/WWkkklmWWWWYiWdWg20mWWWWWWWXWWaWWWWWWYYWmWWWWWW",
  "WWWWmWYWWWWWWXXWeWWWWWW00eWWWWWWWWmWYmWWWWWmXeeeWoWWXWWWWeWXeWWWWWeWqaaWfWWWG0dWZmWauW",
  "sWeiiihWeWWYWeWcaWmWYiWhWacccbmaWWXWaWZYW80/lt/x////+l/ul////+lzdXl+x//z////d/yd/////d",
  "+pmt/j//+V00000"]
@[expose] def ext_kissat_delete_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_prioritize_binaries : armIsa.Hints := _decH #[
  "XG2J0J1I10131B0E2707070A0A34040G06040558011E05210759052A052A0A0E0G0E18081141414107080G",
  "054807051H057001F001005FB9I7JB0D32FH502016FB9I7JB0D3IH1F601027HFFB9I7JIHD3B02A9702008H",
  "FFB9I7JIHB0V4D337A9803069HFFB9I7JIHXR9XTAD3B017901009HFFB9I7JIHXR9XTAD3B017901000dWWld",
  "pvWWWWuZsiWpWWdWWr90eaWYWWWWWWWmeXWWWmWWYWWWW00aYWXeWWWWWgeaWmWWXWYfWWYW00aaYXWWWYWeXo",
  "aWXWWZYWW00Zpv/yd/////Xlt+Zslb/xb//x/V00000"]
@[expose] def ext_kissat_prioritize_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_binary_watches : armIsa.Hints := _decH #["000000000000100000"]
@[expose] def ext_kissat_sort_binary_watches : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_ternary : armIsa.Hints := _decH #[
  "YE5H210E1A0A114B0305100E4005040B29051A0E4A05040B2K0U000E000U1C100A0A0A0107070B0B15210A",
  "1E02210D012A3I1E06010I0I055701240V0K050A0G0K040K0J040K0J040K0F050F052K0K60017001017I14",
  "76379589HGA24B7S23267963589HI1472AB672338XV0XTCY7BXRU7963589H1D8ZG1059YKDXV0XTCY7BXRU7",
  "963589H2AF9d0200AYKDXV0XTCY7BZ2IXRU7963589H3AF1Ak03000vmWbxZXcWWbWWZumWlYXzaD0aXWmWWYW",
  "WWWWWWWWmWWWWWWaWWWmWW00oWmfWXXgWXXeWWgWeWWWeWYYWWeeWX00emeWvXWYXZmWWXuWWdWWyW00/+x+/j",
  "aqzZ/zzl//h/l//nklxxv/ll/zV00000"]
@[expose] def ext_kissat_has_ternary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_factor_unwatch_large : armIsa.Hints := _decH #[
  "X63819090G0K14190101010A0A3F0F0K0115200A0K13000G6A3A3A3A030A0G056A03053F0F180860000000",
  "3647E478QFG9S11A60100747E478QFG9S1631A7Y0102647E478QFG9S1060000647E478QFG9S11360100647",
  "E478QFG9S113601000adWduWZpppyWWXmWyXe20aWWmWWWWWWeWaWWWW00YWWgWWWWWYWeYaWWYG0pWYuXXnnn",
  "iXWWmWieW80X///v//X/////v/lxt//wV00000"]
@[expose] def ext_kissat_factor_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_kissat_factor_flush_large : armIsa.Hints := _decH #[
  "XD2I0I1H1A1E1808080F0F39090E0005090543081E05210518030G180878040G0538050808080908000508",
  "0813058000000001470100004BA477I9H10401037477I9HE0S9JFBA11701007S9BA477I9HE0JF281702048",
  "BA477I9HE0S9XB1JF0800008477I9HE0S9XB1JFBA18801008477I9HE0S9XB1JFBA13801000YWWWXmWgrgWW",
  "WZWfmWWyWb90mYWWmXWWWWWWnWaWWYWWWW00eXWWeWqWWWWaWmYmXXaWWe00YaWmYWWWeYWXWWmWWieW00lly/",
  "/d+Z////p+/w/zyt//lV00000"]
@[expose] def ext_kissat_factor_flush_large : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_vector_sift,
    hint_kissat_vector_radix_sort, hint_kissat_defrag_vectors_impl, hint_kissat_push_watch_slow,
    hint_kissat_push_watch_impl, hint_kissat_defrag_vectors, hint_kissat_push_watch,
    hint_kissat_pop_watch, hint_kissat_unwatch_large, hint_kissat_has_binary,
    hint_kissat_remove_binary_watch, hint_kissat_delete_binary, hint_kissat_prioritize_binaries,
    hint_kissat_sort_binary_watches, hint_kissat_has_ternary, hint_kissat_factor_unwatch_large,
    hint_kissat_factor_flush_large]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch
