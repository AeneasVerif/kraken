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
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X7))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 2 .w64),
  (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X19))), (.flag LeanQbe.T.Arm64.ArmCond.gt)]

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
  "V400102530303030304030520000000000006030041010404040402200001023000000003475879301A303",
  "014475879DA23040221020010ZWZWWuWc00YWW00aWeWWWXWW40XXvWkeZo00dp/l/p/y//J00000"]
@[expose] def ext_kissat_vector_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_vector_radix_sort : armIsa.Hints := _decH #[
  "bB6B0C0D100E1000700F0G0630061F0F0H0H0H0H0H0H0H0H0H2I0I3H0H0H0H0H0H0H0H0H2I0I3H0H0H0H0H",
  "0H0H0H0H2I0I3F0F0F0F0F0F0F0F0F2H0H000F0G053F0F0F0F0F0F0F0F0F2H0H00054H0H0I0F00061F0F0H",
  "0H0I0I0I0I0I0I0I2J0J0K0K5H0H0I0I0I0I0I0I0I2J0J0K0K5H0H0I0I0I0I0I0I0I2J0J0K0K5F0F0H0H0H",
  "0H0H0H0H2I0I0J0J200F0G053F0F0H0H0H0H0H0H0H2I0I0J0J20051H0F0H0I4I4I4H000F0G054F00050406",
  "G000000009CDBCAB79814758639A1490101A8179D44758CDBCAB639A0A0000ACDBCAB7981D44758639A10A",
  "0100ACDBCAB7981D44758639A1FA0103ACDBCAB798163D447589A0A0000A8179D44758CDBCAB639A10A010",
  "0A8179D44758CDBCAB639A10A0106ACDBCAB816379D447589A0A0000ACDBCAB798163D447589A20FA0201A",
  "9AD4815863CDBCAB79470A0000ACDBCAB816379D447589A10A0100ACDBCAB816379D447589A10A0106ACDB",
  "CAB79814758639AD40A0000A9AD4815863CDBCAB794710A0100A9AD4815863CDBCAB794710A01000XuWZvy",
  "+WWWcXmWuWcXmWzmiWdiZWXxWuWWWWWuWiWcWWiWdZWXuuWkcWWWWZWWrgqW00XXWWmWWWWWWoWWWWWmWWWWWW",
  "WWWWWWWWWWWWXaWWmWWWaWWWWWWWWWWWWWWWfWYWWWWY00mmWgWWWWWWXWWWWWgWWWWWWWWWWWWWWWWWWWYWWe",
  "WWWYmWWWWWWWWWWWWWWWmXeWWWX00XWeaYWWWYeskeXYeskiobppaniyvahdaWWWeWbpoWebppXiyuhdcYvvWW",
  "XWaWWWmG0kkl/X//////y/////X///////////////////v//d///ul//////////////+lyd///zP00000"]
@[expose] def ext_kissat_vector_radix_sort : List (SigEntry × Nat) := []

@[expose] def hint_kissat_defrag_vectors_impl : armIsa.Hints := _decH #[
  "aV27061I0I171B180E6000000909340L05000F060A2001030503053L0G0903100002190309000G040E1400",
  "09020E5A0A0A0A0A0A030520000000000006030A490900000000022A0009020E0E030E192A06030E500000",
  "00000009052404040404040609004A0A040404040220040A02030E030E03030909030309090E43030J0J0J",
  "0H0H34040E0F0F0H0H0E030G190309002020290A030G1503430A05030I0K05H0000000144CEBC7G831AF40",
  "30054CEBC7G8AI513AHF505055EBC7G84CXF10500045XF1G8EBC74C0500005XF1G8EBC74C14501016Y34XF",
  "1G8EBC74C309F603027Y34XF1G8EBC74CYAF23A702255XF1G8EBC74C13501016XF1G8EBC74CZL334AF6030",
  "27XF1G8EBC74CZL3ZVF2907022514C1I101005EBC7G84CXF12IK502018EBC7G84CXF1bKKbJIc24080001BE",
  "BC7G84CXF1bKKbJIc24bRJc5Fc7H1AB0100BEBC7G84CXF1bKKbJIc24bRJc5Fc7H1AB0100BEBC7G84CXF1bK",
  "KbJIc24bRJc5Fc7H1AB010502023cOA3343133053423260A2432312502242624A3343133053423260A2432",
  "312502242620fXWWWkWWZciWWWWZmZWWWWWWWuWuWcWXmWcWWWWiWiWZWWuWWWYYWWWWiWkWaYqH0YWeWYaWWW",
  "WWWXWWWWWWXXYWWWWWWmWYaWWafWWWWWWeWXaWWWWaXWmWWWWWWW00XWaWXYWWWWeWWmWWYWWWmnWYWWWWeWXY",
  "WYYamXWWWWaWWoWoWmYemeWXWWWeW40XWWWWWWqXnfWYneWWWekeZoWymWYWWWWadaXvWkeWWXWeWWWWaWcaWW",
  "W00Z//y/p/zv////dp+///x//+ki/x/y//d/yx/xxslz/+l/p/+v+u+/xkldzr///l/N00050"]
@[expose] def ext_kissat_defrag_vectors_impl : List (SigEntry × Nat) :=
  [(("kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], []), 0)]

@[expose] def hint_kissat_push_watch_slow : armIsa.Hints := _decH #[
  "a75M17070G0E0E170L170L17270G0711010G170711010G2N1O1P0Q0Q0Q01013H0H0R0L0L170705170E170P",
  "052L380R07180L08022L3H0H0R081A0208080A0L0L3A0L0L3H0H1702070L0I0I08060I170705170E07070H",
  "0H270P05070I05480F0F0K0K0E0G0E1A000A0J2J2J2J0A000G05470A05072L3R07030G130373010G053305",
  "0707170303030IM0017001017797S8R636T4U9M07V0027797S8R636T4U9M187V1027797S8R636T4U9M187V",
  "1008797S8R636T4U9MO808V003G4UXPRXHQXAN9MXOH797SXCO8R636TXJ1XEPXNHX880Gps0002C4UXPR8RXH",
  "QXAN9M797SXCO636TXEP0CXs400374UXPRY478RXHQXAN9M078001F797SXCO8R636T4UXPRXEPXHQXAN9MXJ1",
  "XOHXNH0FmXR001G797SXCOYF78R636T4UXPRXEPXHQXAN9MXJ1XOHXNH0GXWZJ00274UXPRYF7XHQXAN9MXOH0",
  "70003E4UXPRXHQXAN9MXOH797SZ38XCOYF78R636T0Ekc000264UXPRXHQXAN9MXOH060002B797SXCO8R636T",
  "XPR4UXHQXAN9M3KHIBXR301D797SXCO8R636TXPR4UXHQXAN9MZRIXEP2KHDXR202F4UaHIaJ8aGHXHQXAN9Ma",
  "LFXPR797SXCO8R636T0Fzm0000G797SXCO8R636TaGHaJ8aNKaLFaHIXPR4UXHQXAN9M1AGXR100G797SXCO8R",
  "636TaGHaJ8aNKaLFaHIXPR4UXHQXAN9M14GXR10694UaHIaJ8aGHXHQXAN9MaLFXPR09000184UaHIaJ8aGHbR",
  "RXHQXAN9M08000094UaHIaJ8aGHbRRXHQXAN9MaLF139010094UaHIaJ8aGHbRRXHQXAN9MaLF19901050A327",
  "3010860950A3XI4272210X34272210ZG231B462722102B11cH6eWcWXgreWWZmuWkWWiiiWWWXWWWXWmWXWyW",
  "ZmWYWZmuWmWZmueYXWXuYqWoWeeaeeW20YWaWWWWWYWaWmWaWWWWWWaWWWWeeWWeWXWWXWmWWaYaYWWaWWmmfW",
  "WWWeWWWWWYWa00XWYmWWWWmWYWeWYmWWWWYoWYWWaaWWaWWmeameWWYXYWWWYYWeeamWWWaWYXWXXWoG0ZWWYW",
  "eWWXWeXmeWWWeWWWWWWqWmWWYWmWaiWXmYWWnmemWWXmfWWaWWumWWWWWWWWWW80l//y/ul///+l/x/d/ul///",
  "/uh/ud/tpolt/+/ls/Z//xyx///xv/lds////t/xz/zz+gV00037A8CD9EF"]
@[expose] def ext_kissat_push_watch_slow : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_push_watch_impl : armIsa.Hints := _decH #[
  "XM581A0A0G0E0E011A1F0E1600040610000406101H1I000004043J0J040E0F022L33010K0G0K0K0B0L0L3B",
  "0L0L3J1802080L0F022L3J01A001700101681796347589806N0025475863798105U001981IAG179634758K",
  "F9809YP000981IAG179634758KF9809YP005747G1IA81X70X3H98078001E47G1XF4X70X3H9881XDJ79X5I6",
  "358KFIA0EZk0002C47G1X70X3H9881XDJ79XUKX5IXF4630CYd0002747G1X70X3H9881XDJ07Z0004847G1XF",
  "4X70X3H9881XDJ08c00000kZWWXXuWdWWWWycWZmgWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWm",
  "WWmfWWWXWaaeWoG0cXYWWWuWZWaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00000"]
@[expose] def ext_kissat_push_watch_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_defrag_vectors : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_defrag_vectors : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_push_watch : armIsa.Hints := _decH #[
  "XM581A0A0G0E0E011A1F0E1600040610000406101H1I000004043J0J040E0F022L33010K0G0K0K0B0L0L3B",
  "0L0L3J1802080L0F022L3J01A001700101681796347589806N0025475863798105U001981IAG179634758K",
  "F9809YP000981IAG179634758KF9809YP005747G1IA81X70X3H98078001E47G1XF4X70X3H9881XDJ79X5I6",
  "358KFIA0EZk0002C47G1X70X3H9881XDJ79XUKX5IXF4630CYd0002747G1X70X3H9881XDJ07Z0004847G1XF",
  "4X70X3H9881XDJ08c00000kZWWXXuWdWWWWycWZmgWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWm",
  "WWmfWWWXWaaeWoG0cXYWWWuWZWaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gV00000"]
@[expose] def ext_kissat_push_watch : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_pop_watch : armIsa.Hints := _decH #[
  "X43819090G1F190H0H0H04043A0A030L050110050I040409010G190979000G0539050I1803400000004647",
  "Q3IHDF78X1I060000847Q3IHDF78X1IPAX341980100847Q3IHDF78X1IPAX3411801000mXmWgrgWWWYWdWg2",
  "0mXWWWWWWmWWWWW00eWqWWWWaWegWWWG0mYWWWeYYWWZYW80l//d+Z////p/ZZ//+V00000"]
@[expose] def ext_kissat_pop_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_unwatch_large : armIsa.Hints := _decH #[
  "Y83819090G1E1H190I0I0I00003J0J06041E00024A0L010A0A0102010301053A0L0105002A0A0L0105120A",
  "1E054303012A0G300A00000F1A130A0G2A0G01010000010325416J0J18089000000037H9T447KIFH78RJ11",
  "701019H9T447KIFH78RJX0063119e01038H9T447KIFH78RJXE3118a01067H9T447KIFH78RJ23170202747K",
  "IFH78RJH9T4231702007H9T447KIFH78RJ313070302747KIFH78RJH9T423A70201747KIFH78RJH9T407000",
  "00adkdmWWWYeWWdmaWWiWcWWWZmYXuYo20aWYYWWWWWamXWWeWWXWWWWWWWW00YWXXWWWmWYemoWamaWmeXaeW",
  "WaG0pcYmXeWWXeWYmWWWaWYWWcXmWWumW80Z/////x/yy//+l/xk+f/o/t+llztl//sV00000"]
@[expose] def ext_kissat_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_binary : armIsa.Hints := _decH #[
  "X14909080203020L090L191A474102010801070707070731010105391E07090L071530017001043X18KAXD",
  "117311013X18KAXD117311000XiWyWZxwmW10aWWWWWWWWWWW00YYYWeWWWWWaqG0aYigXvuWW00/xvx/l/+l/",
  "/mWV00000"]
@[expose] def ext_kissat_has_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_remove_binary_watch : armIsa.Hints := _decH #[
  "XD3813030G1F110H0H0H09093I0I0L0A0530031E050909000L1519000G49090030303003090G056903053I",
  "0I1808700000002747IHDF78PIF1RA1370100847IHDF78PIF1RA64198a0101847IHDF78PIF1RA64198a010",
  "3747IHDF78PIF1RA070000747IHDF78PIF1RA1370100747IHDF78PIF1RA1370101020G11X352adWduWZppm",
  "yWWWWYiWdWg20aWWmWWWWWWemWWWWWWW00YWWgWWWWWYWemaWfWWWG0pWYuXXnnniXWWXWaWZYW80///v//X//",
  "///v/kit/j//+V00000"]
@[expose] def ext_kissat_remove_binary_watch : List (SigEntry × Nat) := []

@[expose] def hint_kissat_delete_binary : armIsa.Hints := _decH #[
  "ZC3819090G1F1A0H0H0H09093I0I0L000534011E05090905040L0519040G41010434343409010G05610905",
  "3I0I19090319090G1F1A0H0H0H09093I0I0L000534011E05090905040L0519040G41010434343409010G05",
  "6109053I0I190919013A0A1E080A0831011E0301180E08D00000000347635803600294763IHDF78PIFAR05",
  "8119e210094763IHDF78PIFAR058199e21059476358IHDF78PIFAR009600094763IHDF78PIFAR058199e21",
  "0094763IHDF78PIFAR058199e210634763580360029476358Z2HYTFYN3Z9IYVAZB011961009476358Z2HYT",
  "FYN3Z9IYVAZB019961059476358Z2HYTFYN3Z9IYVAZB00960009476358Z2HYTFYN3Z9IYVAZB01996100947",
  "6358Z2HYTFYN3Z9IYVAZB019961002X352ZJ52YYkXdaXXuX+WWyyydWWWWWauWkWqaWmyW/WWkkkZmWWWWYiW",
  "dWg20mWWWWWWWXWWaWWWWWWYYWmWWWWWWWWWWmWYWWWWWWXXWeWWWWWW00eWWWWWWWWmWYmWWWWWmXeeeWoWWX",
  "WWWWeWXeWWWWWeWqaaWfWWWG0dWZmWauWsWeiiihWeWWYWeWcaWmWYiWhWacccbmaWWXWaWZYW80/lt/x////+",
  "l/ul////+lzdXl+x//z////d/yd/////d+pmt/j//+V00000"]
@[expose] def ext_kissat_delete_binary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_prioritize_binaries : armIsa.Hints := _decH #[
  "XH2J0J1I14191K0E2707070A0A30000G06000558031E05230751052A052A000E0G0E1308030A4A4A430708",
  "0G054807051H057001F001005FK9I7JB4D92FH502016FK9I7JB4D9IH1F601027HFFK9I7JIHD9B42A170200",
  "8HFFK9I7JIHB4V0D937A1803069HFFK9I7JIHXR1XT0D9B417901009HFFK9I7JIHXR1XT0D9B417901000dWW",
  "ldpuWWWWuZsiWpWWdWWr90eaWYWWWWWWWmeXWWWmWWYWWWW00aYWXeWWWWWgeaWmWWXWYfWWYW00aaYXWWWYWe",
  "XoaWXWWZYWW00Zpv/yd/////Xlt+Zslb/xb//x/V00000"]
@[expose] def ext_kissat_prioritize_binaries : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_binary_watches : armIsa.Hints := _decH #["000000000000100000"]
@[expose] def ext_kissat_sort_binary_watches : List (SigEntry × Nat) := []

@[expose] def hint_kissat_has_ternary : armIsa.Hints := _decH #[
  "YE5H210E1A0A114K0305100E4405000K29051A0E44050A0K2L0D000E000D1B100A0A0A0107070K0K15210A",
  "1E02210C012A3I1E06010I0I055701240V0L050A0G0L040L0J040L07070L0F050F052L0L60017001017I14",
  "76379589HGA20K7S23267963589HI1472AK672338XV0XTBY7KXRD7963589H1C8ZG1059YKCXV0XTBY7KXRD7",
  "963589H2AF9d0200AYKCXV0XTBY7KZ2IXRD7963589H3AF1Ak03000vmWbxZXcWWbWWZumWlYXzaD0aXWmWWYW",
  "WWWWWWWWmWWWWWWaWWWmWW00oWmfWXXgWXXeWWgWeWWWeWYYWWeeWX00emeWvXWYXZmWWXuWWdWWyW00/+x+/j",
  "aqzZ/zzl//h/l//nklxxv/ll/zV00000"]
@[expose] def ext_kissat_has_ternary : List (SigEntry × Nat) := []

@[expose] def hint_kissat_factor_unwatch_large : armIsa.Hints := _decH #[
  "X83819090G0L14110F0F0F09093H0H0L0A1520090L13000G49090030303003090G056903053H0H18086000",
  "00003747JFE478QHG1SA1970100847JFE478QHG1SA63198a0102747JFE478QHG1SA070000747JFE478QHG1",
  "SA1370100747JFE478QHG1SA13701000adWduWZppmyWWXmWyXe20aWWmWWWWWWeWaWWWW00YWWgWWWWWYWeYa",
  "WWYG0pWYuXXnnniXWWmWieW80X///v//X/////v/lxt//wV00000"]
@[expose] def ext_kissat_factor_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_kissat_factor_flush_large : armIsa.Hints := _decH #[
  "XD2J0J1I1A1E1404040H0H39090E0005090543081E05210518030G1808780F0G0538050808080908000508",
  "0813058000000001470100004BA477J9I10401038477J9IE0S9H4JHBA11801008S9BA477J9IE0H4JH28180",
  "2049BA477J9IE0S9XB1H4JH0900009477J9IE0S9XB1H4JHBA18901009477J9IE0S9XB1H4JHBA13901000YW",
  "WWXmWgrgWWWZWfmWWyWb90mYWWmXWWWWWWnWaWWYWWWW00eXWWeWqWWWWaWmYmXXaWWe00YaWmYWWWeYWXWWmW",
  "WieW00lly//d+Z////p+/w/zyt//lV00000"]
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
