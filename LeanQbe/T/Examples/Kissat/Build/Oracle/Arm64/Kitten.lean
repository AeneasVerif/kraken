module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X6)),
  (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X14)), (XRegOrSp.reg (XReg.X10))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.slot 0 .w64), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 1 .w64), (.slot 2 .w64), (.slot 3 .w64)]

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

@[expose] def hint_kitten_max_vars : armIsa.Hints := _decH #[
  "B100102030202020103000210012001000000050YG0XydH0X0000"]
@[expose] def ext_kitten_max_vars : List (SigEntry × Nat) := []

@[expose] def hint_kitten_add_ticks : armIsa.Hints := _decH #[
  "7330304010505050102001156100000X80uF00000"]
@[expose] def ext_kitten_add_ticks : List (SigEntry × Nat) := []

@[expose] def hint_kitten_init : armIsa.Hints := _decH #[
  "bU350001050405050501060006160708010115080810090A05080A1B1C0D051E05050E15080507050F0514",
  "0404740G0100440036220D040D0H0D0A0D0D020207225D0202020I0202020204020202020G020202020602",
  "0202020J0K01120202720A0108420801120202720A0108420801120202720A01084208014A3D3A320A0108",
  "4A0801020146063A3632060108460208014436343204010844080K02083202020G0G0H0H0H0E050K011202",
  "7204010832080K011202027204010842080K08X20000000025342162110435342K6153510035342K615351",
  "04CXM5X5B53X7CV9XGLXLFXEEX3AX8D42K60CYvT000CXEE53X3AV9X8D42K6XM5X5BX7CXGLXLF14CXsU110C",
  "XEE53X3AV9X8D42K6XM5X5BX7CXGLXLF1GCXsU1039XM5X5B53X7CV9XGLXLFXEEYMH09fT0019X5B53X7CV9X",
  "GLXLFXM5XEEYMH09gU001EXM5ZAIZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF0Ecs1000FXM5Z6DZAIZUJZF4",
  "ZP6XEEYMHV9ZKG53X5BX7CXGLXLF12Fji1100FXM5Z6DZAIZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF1AFji",
  "1104DXM5ZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF0DZh1000EXM5ZAIZUJZF4ZP6XEEYMHV9ZKG53X5BX7CX",
  "GLXLF12Ecs1100EXM5ZAIZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF1AEcs1104CXM5ZF4ZP6XEEYMHV9ZKG5",
  "3X5BX7CXGLXLF0CXrH000DXM5ZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF12DZh1100DXM5ZUJZF4ZP6XEEYM",
  "HV9ZKG53X5BX7CXGLXLF1ADZh1104BXM5ZF4XEEYMHV9ZKG53X5BX7CXGLXLF0BwP000CXM5ZF4ZP6XEEYMHV9",
  "ZKG53X5BX7CXGLXLF12CXrH100CXM5ZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF12CXrH104AXM5XEEYMHV9ZKG5",
  "3X5BX7CXGLXLF0AjD000BXM5ZF4XEEYMHV9ZKG53X5BX7CXGLXLF12BwP100BXM5ZF4XEEYMHV9ZKG53X5BX7C",
  "XGLXLF12BwP105AX5B53X7CV9XGLXLFXM5XEEYMHZKG0AgU000AXM5XEEYMHV9ZKG53X5BX7CXGLXLF12AjD10",
  "0AXM5XEEYMHV9ZKG53X5BX7CXGLXLF12AjD1068X5B53X7CV9XGLXLFf65f5E08YU0009f65f1GX5B53X7CV9X",
  "GLXLFf5E129ZP1009f65f1GX5B53X7CV9XGLXLFf5E149ZP1056X5B53X7CV9XGLXLF06U0008X5B53X7CV9XG",
  "LXLFf65f5E128YU1008X5B53X7CV9XGLXLFf65f5E148YU1050000003XP230002220kK22300yWYrgmWWZWWr",
  "gqWWWWyWWkWXvvvuWZmWkkkdWWWyWZpppmWkWXgreWWkWXgreWWkWXgreWWWWWWWrbbWWXfbWdWWrgqWWmneWW",
  "WWWWW10XWeWeWWWWWnWYWWWWWeWWXYaWaWWWWWYWXWWWWWWeeWeWWWWWaWaWWWWWaWaWWWWWaWaWWWWWeWWWWW",
  "WWWWWWWWYWYWWWWWWWWWWoWeWWW00qaWbWWWWYemXeWWWXaWWWnYWYmWWWWnWWqWWWWYaaWbWWWWXYWYmWWWXY",
  "WYmWWWXYWYmWWWXaWWWWWWWWeWWWWXWXeWWWWWWWWWfXbeWWK0iWmWWZWWXWaWWWmWzmiWWcWeuuuuWXmYdccZ",
  "XWWiWnnnnmWcWeWWXmWcWeWWXmWcWeWWXmXvzvzuWWWXuWWWWZWaWWWuWcWWWWWWWWg00Z/+tp/m////vklyd/",
  "//yt//+ju/ul///+y/+Z////vtn/m////zv/ul///zv/ul///zv/ul///zt////////l////y/yd///+Z//xtb",
  "zqlm+70a0010"]
@[expose] def ext_kitten_init : List (SigEntry × Nat) := []

@[expose] def hint_kitten_watch_clause : armIsa.Hints := _decH #[
  "X15G160A0A0D0A0A0A020G0G0G0G0A0A0A0A06060A360706030A0D0E6I0D3I630E35000kdykdyWyWWW5000",
  "00dZidZiWjtk+00d//////x////V00000"]
@[expose] def ext_kitten_watch_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_assign : armIsa.Hints := _decH #[
  "X1440G161A0A0A0D0A0A0A0A0E0A0A0A0A0A04040404042I6446150K05121K030202103QA9G530360001XR",
  "6YmYdfzpWWWX90mWWWWWWWW00eWWWWWWWW00ZWankkkk00cd/l////////V00000"]
@[expose] def ext_kitten_assign : List (SigEntry × Nat) := []

@[expose] def hint_kitten_add_clause : armIsa.Hints := _decH #[
  "b14A1G0K0K040404000G01560606000G0408140001040G040404010G000414071D040404040D1G1207071E",
  "140M0I160806060G060G0606060J020G090G010K166A060A66060A66060A6602060108166A020842120205",
  "00020202051302040G0G060G0G0G0D020202020G0G0G0G04040G1407040E0G060A6I063I660A3502020202",
  "05022307070314060A0A0A0A0E0E0E0E0E0G0G0G0G0G1I6544150K05151K02050290012001003536542032",
  "0014428A65532G444213353654214321078XTEXLD5365YG9XV4YDJY1I08b90009XTEXLD5365YG9XV4YDJY1",
  "IYHG129b91009XTEXLD5365YG9XV4YDJY1IYHG129b910500000023d7GcM3cG20360002bH51a46embWakpxa",
  "WWXWcWWkdykdyWmWWWaWahmX/WWdydydydyWWWWabWqXWWWXWWkWWW50XWWXWWWWWWWWWWWWWWWWWWWWWWYWWW",
  "WX00mWWWWWWWYmWWWWWWWWWWWWWWWWWWmWWqWWWWWWWWYmWWmmgWWeWWqXWWYWaG0cWfXvvuWWkWdZidZiWkzx",
  "uWbWWmWxmYZkZkZkZkWXleWWWXyWWgWWXcWaW00d/yl+////////u/////////x/////X//+l/+Z////////u/",
  "/+c/Z//lm+dyp/wlsV0aWWWWWWW0000"]
@[expose] def ext_kitten_add_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_move_to_front : armIsa.Hints := _decH #[
  "XC25011407140G0G0G0G0A0G0G0G0G060G0G0G0G0G040404040D341I0E2E0K1E0708080M4M340M55000515",
  "250760000000295342X0DRGM665HAX44X6I09j100495342X0DRGM665HAX44X6I09j100175342X0DRGM665H",
  "A07X100145342X0DRG04100135342X0D0310000YZYWokWXufuWWachmWWWa80mWaWWWWWWWXXXWWWWWWW00eW",
  "YWWmWYWYWqmmWWWWWX20XmWWcWWuWuWWWZWtdtdm00Z/l/x/+//x/x+c+//////yB00000"]
@[expose] def ext_kitten_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kitten_backtrack : armIsa.Hints := _decH #[
  "XB3A07151404040H040404040F0404040404050505050J1D0500362E493G053I012G3E1G000D060K450035",
  "0K40000000187AX0D5342KFFHUJP41687101253423ADE2137065342KFFHUJP44AD6E614B00XYanYWWfcikk",
  "ayYWWWYH0mWWWWWWXWWWWW00mWeWeWWXWWWWmWWWW40YaYcWiWyy+y00l+//l/f//z///+/////N00000"]
@[expose] def ext_kitten_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kitten_propagate : armIsa.Hints := _decH #[
  "aC2N1O01121305020P04040404050P0505050G0505050Q0202020E0202020R030S020S131T7U0N0U340K65",
  "360I330J0D2A07021K0V331F0309090A3B0X02C07011A230K014A2D0K03082K07070K03059O0K020T121K0",
  "502020K13030J0X00X005010303036702620K0K07070K050A9O0K020T121K0302020K13030J0C0C0501030",
  "3030K4J0C0C00520203010C0C0C800120010114X14NOTC10470BUQLX24X1MPHX3XCX4QGX2EXASX9LX6R4NO",
  "TCBX0470CXNNUQLX24X1MPHX3XCX4QGX2EXASX9LX6R4OTCJCY1430DXNNUQLX24X1MPHX3XCX4QGX2EXASX9L",
  "X6RXOU6OTCJH4DaY16X34RXUOXVTZ6X0YEJY2HY86XNNUQLX24X1MPHX3XCX4QGX2EXASX9LX6RY34Z5BY9IY4",
  "5XOUZ09YNVYK2Z9C23ARZtuaZ3200SXUOXVTZ6X0YEJY2HY86XNNUQLX24X1MPHX3XCX4QGX2EXASX9LX6RY34",
  "Z5BY9IY45XOUZ09YNVYK2Z9CYTF13SdtuaZ310AOXUOXVTZ6X0YEJY2HY86XNNUQLX24X1MPHX3XCX4QGX2EXA",
  "SX9LX6RXOUY34ZVAZ5BY9IY450OkuaZ300C02043D232242310N433130332231X52250Y022031225232231Y",
  "J225312262322317aV5l///////////V66H6Y05l///////////V66H6N6eWWWWYWWgXwzmWWWWydXxmWYWWgX",
  "wzmWWWXtWZeZdWtYZZpmdZomWWWWWg50aXWWWXWWWWWWeXXWWWWWWWWXWWWWWWeWYWWWWYWWWWWWWWWWWWWWWW",
  "WWW00YWmWWWmWWWWWbemmWWaWWWWWmWWWWWbfXaWXeXeWWWaeWWWmWWWWWWWWWG0gWWuWrmWWWmuamWWWWiZmv",
  "mrmWWWmuamWWWWpWXWXZcXWXXnmZXmXkzxpYW00+Z/x+yZ/+u+l///qk+///t/yZ/+u+l///qjyt/zlzl///tl",
  "//+/////////+V0004B789A4BCDEFG"]
@[expose] def ext_kitten_propagate : List (SigEntry × Nat) := []

@[expose] def hint_kitten_analyze_clause : armIsa.Hints := _decH #[
  "Y04J141G0G0G0G0B0G0G0G0G0G0G0G0G0G0G06060A060A06060606040D040D1C3E161I1F1H0K443G040K03",
  "083A0K03081917030809083I170803083F03080H0308301423IFH10370ALL8JGB42XF665X7DXDEQX2X9C4I",
  "FH3ArI477FXOFLL8JGB42XF665X7DXDEXQ3XPHXVGQX2X9CY7A1IFxh5114F230HX0231HXC22I0E22210dWWd",
  "WWbWZmWyXgteWWWWWL0eaWaWWeaWaWYWWWWWWWWWWW00aYWYgWaYeYeXaWaWWWWWWWW00ZWWZWWWWWmWkWWXWt",
  "qlkk00/pv/vh/tvlvlyt/t////////V00020"]
@[expose] def ext_kitten_analyze_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_analyze : armIsa.Hints := _decH #[
  "hQ3D1U12020202020202020B0202020205020202020O020202020T02020402040202020Q0U0V0R0V4F3A1G",
  "0K4334030K0208360K02081I1702080I083E170802083J02080902083X1160K27063204331K0G0K13070G0",
  "K0G07130709020A0A0A0A0C0A0A0A0A0P0A0A0A0A0A0D0D0E0D0E0D0D0D0D020E020E0N3I1A0J0H0K433G0",
  "30K02083D0K02081F1702080F083J170802083H02080X002083K0P0P1X10K01443G0G04343G0G04343G0G0",
  "4343G0G030401084234040308070X0016505350003040208210K12330G07020303030F0303030309030303",
  "0303020202020E160200342A4J35023D01253A150006040K4200120K0K430N08071615120M0A000K01146G",
  "040G64040G64040G640304010812640308420514030G02020A02020202030303030A0A0A0A0G0G0A1G070A",
  "0G0D0E0I6J0E3J6G0I350203050G240404040A0404220202020D0D0D0D0D0D0D03021D0245130K03131K05",
  "03030203050G24040404060404220202020A0A0A0A0A0A0A03021A0245130K03131K050303Q001200100A4",
  "SX2TO5TO9UXERXBQXFVELJB3EJ9AG300ETO7DO54SXQGXFVXOAX2TXKFELJB9UXERXBQ4EJ92EYgI407JXTJTO",
  "7DO54SXQGXFVXOAX2TXKFELJB9UXERXBQXV2XU9Y44YC61EJiar410684SX2TO5TO9UXERXBQXFV1P8G100B4S",
  "X2TO5TO9UXERXBQXFVELZDX1JB2G6BmG228CZK64SX2TO5TO9UXERXBQXFVELZDX1JB3JHGCXX1370LaNPaC9a",
  "ICZK64SELZDX1O5JBbGAZP4b9EbEIaSX2bANX2TTO9UXERXBQXFV4JHX02LaroA477QbLHaNPaC9aICZK64SEL",
  "ZDX1O5JBbGAZP4b9EbEIaSX2bANX2TTO9UXERXBQXFVbN2bMX0bSGc4D1JQXufhaL1179X2T4Sd9X1d8P9UTOX",
  "ERXBQXFV09K000A4Sd8PX2Td9X1O5TO9UXERXBQXFV13AY8100A4Sd8PX2Td9X1O5TO9UXERXBQXFV13AY8106",
  "A4Sd8Pf5X09Ud9X1TOX2TXERXBQXFV2I4AS200AX2Tf5X04Sd9X1d8P9UTOXERXBQXFV3342AXA302B4Sd8Pf5",
  "X09Ud9X1TOX2TXERXBQXFVfOI0BS002A4Sd8Pf5X09Ud9X1TOX2TXERXBQXFV0AS001Hg2GgP64Sd8Pf5X09Ud",
  "9X1TOX2TXERXBQXFVfOIgD9g8FgNEgI314HZJ101B4Sd8Pf5X09Ud9X1TOX2TXERXBQXFVfOI3G6ABS370F4Sd",
  "8Pf5X09Ud9X1TOX2TXERXBQXFVfOIgD9g8FgNEgI34G64AFS4B48d8P4SX2Tf5X0XERXBQXFV9U08a8000A4Sd",
  "8Pf5X09Ud9X1TOX2TXERXBQXFV1NAS10594Sd8PiI6X2Tf5X0XERiK5XBQiOA09gK000A4Sd8PiI6X2Tf5X0XE",
  "RiK5XBQiOAXFV13AgK100A4Sd8PiI6X2Tf5X0XERiK5XBQiOAXFV13AgK1053n92mN4d8P0320013oO2o64d8P",
  "032005020B382303b42250X62315XV22112sP6XS6bWaknWWWuXmWYmYdemWWiWuXu/nu/mYWWWWmtWZ+WWlul",
  "ululuWWgmWyWWmXWWapcddYkXWWWWWdeWWddWWWkyWWzukydkZtWWWWWWZmWZmWYmXuWkWbuWWWWWWeWXWbvuW",
  "mWWZmWZmWYmXuWkWtgqWWWWWWWL0XWWWWWWWWWWWWmWWWWWWWWWWWWWWWWWWWWWWYWWYWWWWWWWWWYWWWmWWWW",
  "WWeWWWWWWWmWWWWWWYemWWWWmWWeWWWWWWWWWWmWmaYWYWWaYWYWXWWWWWWWWWWWWYWaWWWWWaYWYWWaYWYWXW",
  "WWWWWWWWWWWW00mWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWXWWXeWWWWWWWWffWaeWeYWaWaWWWmWWWeWWWW",
  "eWXaeWWYaeWWbWWWWWWWWWYeWeYXWXbWYXaXaWoWYWWWWWWWXYXaYeWXYWYXWXbWYXaXaWoWYWWWWWWWWWW00c",
  "WfnseyuWWWWZWauxakiWyjmyjmXxtlWWXWXtWacycycycyWWWWWiWWWWWWWXYXZWcWkklkWZWWWZpWWWciWmiy",
  "ckZdXpWWWWWWXmWXmWWWWeWdWWehwdtdWWWWWWeuWWWWXmWXmWWWWeWdWXWWhwdtddd00Xyl+/////////+d/l",
  "///////////////l//////y//yd////////bb/td/lx/t/q//+////l////l/zta//xtd//m/////////vl/lv",
  "y/yr/xytyt+h/x///////zuztxl/zx/vy/yr/xytyt+h/x//////////V0002B789A4BCDEFG"]
@[expose] def ext_kitten_analyze : List (SigEntry × Nat) :=
  [(("kitten_move_to_front", [i64, i32], []), 0)]

@[expose] def hint_kitten_solve : armIsa.Hints := _decH #[
  "dH32000102030202020105000212071T020202020T1O120K1A070J0202020H020202020F02020202020303",
  "0303031D0900362E443G053I072G3E1G000D060K4200120K120K130302010B0B0U3K030303030X00303030",
  "303030303030X10O0O0O0O0O0V1N131S4P1R03080K2S0K432507070408050505040G060606060A0A0A0A0A",
  "0D0D0D0D0D05050505051E554G050K05121K03020213080K02070508022207350828042407350308170408",
  "0222073408280G2G07340308170K0207011525070308173202020303040403050G02020202060606060A06",
  "0606060603030303032D534G030K03131K02030213080K030723080KH00120010024Q5B12201034ST4QUO5",
  "B044002BX3AXQDST4QUO5BXEFX9HX5JXO3XJ216BJ1014ST4QUO5B3ADE443709ST4QUO5BXEFX9HX5JXO3XJ2",
  "4AD6E944B6CST4QZJUaPRaNPaCVZSX0aBOaENa6X1aGX2a1L22SCXf4203DSTaVS4QZJUaPRaNPaCVZSX0aBOa",
  "ENa6X1aGX2a1L0DYo8001DSTaVS4QZJUaPRaNPaCVZSX0aBOaENa6X1aGX2a1L14DYo8103GaVSST4QZJUaPRa",
  "NPaCVZSX0aBOaENa6X1aGX2a1LbVDbG4b530GXoo8004DSTaVS4QZJUaPRaNPaCVZSX0aBOaENa6X1aGX2a1L1",
  "5DYo8100DSTaVS4QZJUaPRaNPaCVZSX0aBOaENa6X1aGX2a1L253DYo8216DSTaVS4QZJUaPRaNPaCVZSX0aBO",
  "aENa6X1aGX2a1L14DYo8101ESTaVS4QZJUaPRaNPaCVZSX0aBOaENa6X1aGX2a1LdS5243EYo8216DSTaVS4QZ",
  "JUaPRaNPaCVZSX0aBOaENa6X1aGX2a1L14DYo8101ESTaVS4QZJUaPRaNPaCVZSX0aBOaENa6X1aGX2a1LeO41",
  "3EYo8106GaVSST4QZJUaPRaNPaCVZSX0aBOaENa6X1aGX2a1Lg26fJ5fH40GXoo8005040J10F3aQ2301N2311",
  "cU2210022013a76a56c26mWWWWWWWWWYmWkpsiWWWWWZmWZWWWWdZWWyiWWZnmWkcWWWWWYmWkpseWWWWWWcyW",
  "WWbzgWWWWXeXYWaWeWXavnvupmeWWWWmqXWWW10aaXWWXXWWWmWWWWWWWWWWWaWWWoYWWaWWWnXWWYWWWeWXXW",
  "WWmWWWWWWWWXWWWmWWWWWWWWWWWWWWWWWYWWWWWWWaWWWWWaWWWWW00YYWaWWmmWWeWWWWWWWWWWYYeWqfXWeY",
  "YXWemmaXXWmamWmmWWeWWWWWWWWWomWaXXWWWWWWWeWWeWmXWXWWWaWWWYWWWWYYWWeWWK0cWobvvvueXmWXmW",
  "WWZXmWicWWXmuWcZWWWWWWWWcWoZpppmWWWiWWWWWWkkklWXeWWWWWWWWemeuXmZppxmWXyWWg00l//xx/t/++",
  "+d/l//////////xvl+tjz/lxxz/k+/tzz+/s/+++d/l////////+e//tzz///////lull+/z/zd//t///x////",
  "xx//lm+70a002B789A4BCDEFG"]
@[expose] def ext_kitten_solve : List (SigEntry × Nat) :=
  [(("kitten_propagate", [i64], [i32]), 128),
   (("kitten_analyze", [i64, i32], [.bool]), 112)]

@[expose] def hint_kitten_flip_literal : armIsa.Hints := _decH #[
  "ZH35000105040505050104000515071X0050505050X0121G050A0404040E0E160K0601260K350705040404",
  "0V0202020I0202020X10G0G0S0G2A4K0J390H350F041K0K22070T020O341602023B0K22070102350K01220",
  "70115350K02082D070208270O3437026207220K3F06120204010606060390012001002534215211073X7E5",
  "3SX03F65323008X7E53SX0XUIY6GY5SY2X1XQV4ACF682412FYJ9YAAYPFX7E53SX0XUIY6GY5SY2X1XQVYKHY",
  "BCYFJYD60FgWJ002JYPFZ2TX7E53SX0YJ9YBCXUIY6GY5SY2X1YAAXQVZGBYKHYFJZ84Z4OZA60JlwX8002IYP",
  "FZ2TX7E53SX0YJ9YBCXUIY6GY5SY2X1YAAXQVZGBYKHYFJZ84Z4O225IdwX8200JYPFZ2TX7E53SX0YJ9YBCXU",
  "IY6GY5SY2X1YAAXQVZGBYKHYFJZ84Z4OZA612JlwX810AHYJ9YBCYPFZ2TX7E53SX0XUIY6GY5SY2X1YAAXQVa",
  "J5ZGBYKHYFJ0HZoX10001d26XmWYWcWdXukkWWiWkWZWdWWukbuWuakkWuWWWdZWeWqXWWW10XWWWWWWWWWWWm",
  "WmWWWWWaaYWWWaYWWWeWWWWWWWWWWWWWW00mmWWXWWefWfWXeYmYYXWWWYXeWWaWWWWmefWWWWeWWK0mYmmYWZ",
  "WyddWWaWdWXWZmWedWeWeWccWetk+ZWWZWXyWWg00l//mZ++///z//lb/b/zlw/xxz///xzl//t///+/lj////",
  "lm+70a0006789A4B"]
@[expose] def ext_kitten_flip_literal : List (SigEntry × Nat) := []

@[expose] def hint_kitten_add_live_clause : armIsa.Hints := _decH #[
  "dL440001040G040404010G0004140712040404040213151407140K1D07090404040C040404040B04040404",
  "0H040404040F1E04003A2I4G36043J07263I16000E0A0K4400340K440K040404040G0714160M0A1D080D0D",
  "030D0E0D0D0D0D05050E053I760A0D06060E060606060A0A0A0A0E0E0E0E0D0D0E1D070E0D0I0J096F0J3F",
  "6D093E161G070707050G160D0A0A0A0E0A0A0A0A0I0A0A0A0A0A05050505051J6546150K05151K03050307",
  "07030G160D0A0A0A0E0A0A0A0A0I0A0A0A0A0A03030303031J6346130K03131K0503032K35070705041G0A",
  "0606060D060606060E060606060605050505051I654G150K05151K0305031KD0000000035X26X342143310",
  "35T25X26X3X15V305U0005T25X26X3X15V305U0025T25X26X3X15V305U001CX9DY0ET25X26X3X15V3XKBXF",
  "CXB9XUFXPH1ACZR1015T25X26X3X15V33DEI5U370AT25X26X3X15V3XKBXFCXB9XUFXPH4DEAIAU4B81T2010",
  "0035T2dCAcRG535X205S0035T2eVAeEG656X305S0031T20100015T2gP6g84535X205S00C54320311aG2222",
  "S2211422K2XH2202b02303020132223072211Y2230302013222303g16Y16YI6YemWbWakpxaWWWXWZXWaWqW",
  "nwlimWWWaWWgWezdseWWWYWWqkdykdyWmWWWXkkkWWWmqWYfYanYWWfcikkayYWWWWaXYqXWWW10mWWWWWWmWW",
  "WWWWXWWWWWWWWWWWWW00XWWWmWWWWWWWWXeWYWWWYWWWWWWWWWbWWXWWWWWWWWWYgWWWWWWWWWWWWWWWWWWYYX",
  "WeWWmWeWeWWXWWWWmWWWWmaeWWeWWK0cWfXvvvuWWWWWWWWWuXaddddWWWWWWiWoZpppmWWWdYidYiWkzxuWYd",
  "cbzWWWkWWWWWWWWWYaYcWiWyy+yWWWXyWWg00X//zyl+/////////zl/x/n/x/////////nu/z/////////xh/",
  "//////x//////////uxz/l/+//l/f//z///+////+/tl//lm+70a0030"]
@[expose] def ext_kitten_add_live_clause : List (SigEntry × Nat) :=
  [(("kitten_propagate", [i64], [i32]), 128)]

@[expose] def hints : List armIsa.Hints := [hint_kitten_max_vars, hint_kitten_add_ticks,
    hint_kitten_init, hint_kitten_watch_clause, hint_kitten_assign, hint_kitten_add_clause,
    hint_kitten_move_to_front, hint_kitten_backtrack, hint_kitten_propagate,
    hint_kitten_analyze_clause, hint_kitten_analyze, hint_kitten_solve,
    hint_kitten_flip_literal, hint_kitten_add_live_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten
