module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X9)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X14))]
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
  "b6350001050405050501060006160708010115080810090A05080A1B1C0D051E2E15080507050F053G740G",
  "0100440036220D040D0H0D0A0D0D020207225D022I02022402022G02022602022J0K01120202720A010842",
  "08013A720A01084208013A720A01084208014A3D3A320A01084A0801020146063A36320601084602080144",
  "36343204010844080K020832022G0H2E050K0112027204010832080K01347204010842080K08X200000000",
  "25342162110435342K6153511035342K61535114CXM5X5B53X7CV9XGLXLFXEEX3AX8D42K60CYvT000CXEE5",
  "3X3AV9X8D42K6XM5X5BX7CXGLXLF14CXsU110CXEE53X3AV9X8D42K6XM5X5BX7CXGLXLF14CXsU1139XM5X5B",
  "53X7CV9XGLXLFXEEYMH09fT0019X5B53X7CV9XGLXLFXM5XEEYMH09gU001EXM5ZAIZUJZF4ZP6XEEYMHV9ZKG",
  "53X5BX7CXGLXLF0Ecs1000FXM5Z6DZAIZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF12Fji1110FXM5Z6DZAIZ",
  "UJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF1AFji1114DXM5ZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF0DZh10",
  "00EXM5ZAIZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF12Ecs1110EXM5ZAIZUJZF4ZP6XEEYMHV9ZKG53X5BX7",
  "CXGLXLF12Ecs1114CXM5ZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF0CXrH000DXM5ZUJZF4ZP6XEEYMHV9ZKG53X",
  "5BX7CXGLXLF12DZh1110DXM5ZUJZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF12DZh1114BXM5ZF4XEEYMHV9ZKG5",
  "3X5BX7CXGLXLF0BwP000CXM5ZF4ZP6XEEYMHV9ZKG53X5BX7CXGLXLF12CXrH110CXM5ZF4ZP6XEEYMHV9ZKG5",
  "3X5BX7CXGLXLF12CXrH114AXM5XEEYMHV9ZKG53X5BX7CXGLXLF0AjD000BXM5ZF4XEEYMHV9ZKG53X5BX7CXG",
  "LXLF12BwP110BXM5ZF4XEEYMHV9ZKG53X5BX7CXGLXLF12BwP115AX5B53X7CV9XGLXLFXM5XEEYMHZKG0AgU0",
  "00AXM5XEEYMHV9ZKG53X5BX7CXGLXLF12AjD110AXM5XEEYMHV9ZKG53X5BX7CXGLXLF12AjD1168X5B53X7CV",
  "9XGLXLFf65f5E08YU0009f65f1GX5B53X7CV9XGLXLFf5E129ZP1109f65f1GX5B53X7CV9XGLXLFf5E149ZP1",
  "156X5B53X7CV9XGLXLF06U0008X5B53X7CV9XGLXLFf65f5E128YU1108X5B53X7CV9XGLXLFf65f5E128YU11",
  "50000003XP230002220kK22301ZP6yWYrgpWWZWWrgqWWvmyWWkWXvvvuWZmWkkkdWWWyWZpppmWkWXgrfmWkW",
  "XgrfmWkWXgreWXnnnnmrbbWWXfbWdWWrgquWsneWWWWWWW10XWeWeWWWWWnWYWWWWWeWWXYaWaWWWWWYWXWWWW",
  "WWeeWeWWWWWaWaWWWWWaWaWWWWWaWaWWWWWeWWWWWWWWWWWWWYWYWWWWWWWWWWoWeWWW00qaWbWWWWYemXeWWW",
  "XaWWWnYWYmWWWWnWWqWWWWYaaWbWWWWXYWYmWWWXYWYmWWWXYWYmWWWXaWWWWWWWWeWWWWXWXeWWWWWWWWWfXb",
  "eWWK0iWmWWZWWXWaWWWmWzmiWWcWeuuuuWXmYdccZXWWiWnnnnmWcWeWWXmWcWeWWXmWcWeWWXmXvzvzuWWWXu",
  "WWWWZWaWWWuWcWWWWWWWWg00Z/+tp/m////vklyd///yt//+ju/ul///+y/+Z////vtn/m////zv/ul///zv/u",
  "l///zv/ul///zt////////l////y/yd///+Z//xtbzqlm+70a0010"]
@[expose] def ext_kitten_init : List (SigEntry × Nat) := []

@[expose] def hint_kitten_watch_clause : armIsa.Hints := _decH #[
  "P5G160A0A0D0A220G2G0A2A2A360706030A0D0E6I0D3I630E35000kdykdyWzsiu500000dZidZiWjtk+00d/",
  "/////x////V00000"]
@[expose] def ext_kitten_watch_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_assign : armIsa.Hints := _decH #[
  "P440G161A2D0A0A2E0A0A2A0404242I6446150K05121K030202103QA9G530360001XR6YmYdfzpiiij90mWW",
  "WWWWWW00eWWWWWWWW00ZWankkkk00cd/l////////V00000"]
@[expose] def ext_kitten_assign : List (SigEntry × Nat) := []

@[expose] def hint_kitten_add_clause : armIsa.Hints := _decH #[
  "aB4A1G0K0K040404000G01560606000G0408140001040G040404010G000414071D04042D1G1207071E140M",
  "0I160806060G060G062J290G010K166A060A66060A66060A6602060108166A020842120205000202020513",
  "02040G0G060G2D02220G2G2G1407040E0G060A6I063I660A35020225022307070314060A2A0E0E2E0G0G2G",
  "1I6544150K05151K020502900120010035365420320014428A65532G444233353654214321078XTEXLD536",
  "5YG9XV4YDJY1I08b90009XTEXLD5365YG9XV4YDJY1IYHG129b91109XTEXLD5365YG9XV4YDJY1IYHG129b91",
  "1500000023d7GcM3cG20360002bH51a46embWakpxbnnnWciWkdykdyWsvpWaWahmX/WWdydydydyWZiWabWrn",
  "WWWXWWkWWW50XWWXWWWWWWWWWWWWWWWWWWWWWWYWWWWX00mWWWWWWWYmWWWWWWWWWWWWWWWWWWmWWqWWWWWWWW",
  "YmWWmmgWWeWWqXWWYWaG0cWfXvvuWWkWdZidZiWkzxuWbWWmWxmYZkZkZkZkWXleWWWXyWWgWWXcWaW00d/yl+",
  "////////u/////////x/////X//+l/+Z////////u//+c/Z//lm+dyp/wlsV0aWWWWWWW0000"]
@[expose] def ext_kitten_add_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_move_to_front : armIsa.Hints := _decH #[
  "X425011407140G0G2A0G0G260G0G2I04042D341G0E2E0K1E0708080M4M340M550005152507600000002953",
  "42X0DRIM665HAX44X6G09j100495342X0DRIM665HAX44X6G09j100175342X0DRIM665HA07X100145342X0D",
  "RI04100135342X0D0310000YZYWokWXufuWWachsccca80mWaWWWWWWWXXXWWWWWWW00eWYWWmWYWYWqmmWWWW",
  "WX20XmWWcWWuWuWWWZWtdtdm00Z/l/x/+//x/x+c+//////yB00000"]
@[expose] def ext_kitten_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kitten_backtrack : armIsa.Hints := _decH #[
  "X33A0715142H04042F04042905052J1D0500362E443G053I012G3E1G000D060K4500350K40000000187AX0",
  "D5342KFFHUJP91687111253423ADE2137065342KFFHUJP94AD6E614F00XYanYWWfcikkayYuuuwH0mWWWWWW",
  "XWWWWW00mWeWeWWXWWWWmWWWW40YaYcWiWyy+y00l+//l/f//z///+/////N00000"]
@[expose] def ext_kitten_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kitten_propagate : armIsa.Hints := _decH #[
  "a02N1O01121305020P0P040404050P052G052Q022E022R2S0S121T7U0N0U340K65360I330J0D2A07021K0V",
  "331F290A3B0X02C07011A230K014A2D0K03082K07070K03059O0K020T121K0502020K13030J0X00X005010",
  "303036702620K0K07070K050A9O0K020T121K0302020K13030J0C0C05010303030K4J0C0C00520203010C0",
  "C0C800120011114X14NOTC10470BUQLX24X1MPHX3XCX4QGX2EXASX9LX6R4NOTCBX0470CXNNUQLX24X1MPHX",
  "3XCX4QGX2EXASX9LX6R4OTCJCY1430DXNNUQLX24X1MPHX3XCX4QGX2EXASX9LX6RXOU6OTCJH4DaY16XJ4RXU",
  "OXVTZ6X0YEJY2HY86XNNUQLX24X1MPHX3XCX4QGX2EXASX9LX6RY34Z5BY9IY45XOUZ09YNVYK2Z9C23ARZtua",
  "ZJ230SXUOXVTZ6X0YEJY2HY86XNNUQLX24X1MPHX3XCX4QGX2EXASX9LX6RY34Z5BY9IY45XOUZ09YNVYK2Z9C",
  "YTF13SdtuaZJ11AOXUOXVTZ6X0YEJY2HY86XNNUQLX24X1MPHX3XCX4QGX2EXASX9LX6RXOUY34ZVAZ5BY9IY4",
  "50OluaZJ00D02043H232502310I23064233332231X52270Y022031227232231YJ227312282322317aV5l//",
  "/////////V66H6Y05l///////////V66H6N6eWWWWYWWgXwzmWWWWydXxmWYWWgXwzmWWWXtWZeZdctYZZpmdZ",
  "opivpWWg50aXWWWXWWWWWWeXXWWWWWWWWXWWWWWWeWYWWWWYWWWWWWWWWWWWWWWWWWW00YWmWWWmWWWWWbemmW",
  "WaWWWWWmWWWWWbfXaWXeXeWWWaeWWWmWWWWWWWWWG0gWWuWrmWWWmuamWWWWiZmvmrmWWWmuamWWWWpWXWXZcX",
  "WXXnmZXmXkzxpYW00+Z/x+yZ/+u+l///qk+///t/yZ/+u+l///qjyt/zlzl///tl//+/////////+V0004B9AB",
  "C46D5EFG"]
@[expose] def ext_kitten_propagate : List (SigEntry × Nat) := []

@[expose] def hint_kitten_analyze_clause : armIsa.Hints := _decH #[
  "XM4J141G0G2B0G0G2G0G0G2G0G0G060G060G2G260D1C3E161I1F1H0K443G040K03083A0K03081917030809",
  "083I170803083F03080H0308301423IFH10370ALL8JGB42XF665X7DXDEQX2X9C4IFH3ArI4F7FXOFLL8JGB4",
  "2XF665X7DXDEXQ3XPHXVGQX2X9CY7A1IFxx5114F230H4231HY822I0E22210dWWdWWbWZmWyXgtfsWiiiL0ea",
  "WaWWeaWaWYWWWWWWWWWWW00aYWYgWaYeYeXaWaWWWWWWWW00ZWWZWWWWWmWkWWXWtqlkk00/pv/vh/tvlvlyt/",
  "t////////V00020"]
@[expose] def ext_kitten_analyze_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_analyze : armIsa.Hints := _decH #[
  "g63D1U122202022B02022502022O02022T0202040204022Q2R0V4F3A1G0K4334030K0208360K02081I1702",
  "080I083E170802083J02080902083X1160K27063204331K0G0K13070G0K0G07130709020A0A2C0A0A2P0A0",
  "A2A0A0A0D0A0D0A2A2D0E0N3I1A0J0H0K433G030K02083D0K02081F1702080F083J170802083H02080X002",
  "083K0P0P1X10K01443G0G04343G0G04343G0G04343G0G030401084234040308070X0016505350003040208",
  "210K12330G0702032F03032903032J02022E160200342A4335023D01253A150006040K4200120K0K430N08",
  "071615120M0A000K01146G040G64040G64040G640304010812640308420514030G02020A022203230A2A2A",
  "1G070A0G0D0E0I6J0E3J6G0I350203050G24042A040422022D0D0D0D0D0D0D320245130K03131K05030302",
  "03050G240426040422022A0A0A0A0A0A0A320245130K03131K050303Q001200100A4SX2TO5TO9UXERXBQXF",
  "VELJB3EJ9AG370ETO7DO54SXQGXFVXOAX2TXKFELJB9UXERXBQ4EJ92EYgI4F7JXTJTO7DO54SXQGXFVXOAX2T",
  "XKFELJB9UXERXBQXV2XU9Y44YC61EJlar511684SX2TO5TO9UXERXBQXFV1P8G110B4SX2TO5TO9UXERXBQXFV",
  "ELZDX1JB2G6BmG238CZK64SX2TO5TO9UXERXBQXFVELZDX1JB3JHGCXX1370LaNPaC9aICZK64SELZDX1O5JBb",
  "GAZP4b9EbEIaSX2bANX2TTO9UXERXBQXFV4JHX02LaroA4F7QbLHaNPaC9aICZK64SELZDX1O5JBbGAZP4b9Eb",
  "EIaSX2bANX2TTO9UXERXBQXFVbN2bMX0bSGc4D1JQXyfhaL1179X2T4Sd9X1d8P9UTOXERXBQXFV09S000A4Sd",
  "8PX2Td9X1O5TO9UXERXBQXFV13AYA110A4Sd8PX2Td9X1O5TO9UXERXBQXFV13AYA116A4Sd8Pf5X09Ud9X1TO",
  "X2TXERXBQXFV2I4AU230AX2Tf5X04Sd9X1d8P9UTOXERXBQXFV3342AXQ372B4Sd8Pf5X09Ud9X1TOX2TXERXB",
  "QXFVfOI0BXWU002A4Sd8Pf5X09Ud9X1TOX2TXERXBQXFV0AU001Hg2GgP64Sd8Pf5X09Ud9X1TOX2TXERXBQXF",
  "VfOIgD9g8FgNEgIJ14HaZR111B4Sd8Pf5X09Ud9X1TOX2TXERXBQXFVfOI3G6ABXWU370F4Sd8Pf5X09Ud9X1T",
  "OX2TXERXBQXFVfOIgD9g8FgNEgIJ4G64AFXWU4F48d8P4SX2Tf5X0XERXBQXFV9U08a9000A4Sd8Pf5X09Ud9X",
  "1TOX2TXERXBQXFV1NAU11594Sd8PiI6X2Tf5X0XERiK5XBQiOA09gM000A4Sd8PiI6X2Tf5X0XERiK5XBQiOAX",
  "FV13AgM110A4Sd8PiI6X2Tf5X0XERiK5XBQiOAXFV13AgM1153n92mN4d8P0360013oO2o64d8P03600502063",
  "82303b42270J2317YI22112sP6XS6bWaknuWiuvmWYmYdeyWciiuXu/nu/mYxciWmtWZ+WWlulululuWWgmWyW",
  "WmXWWapcddYkXiiiiWdeWWddWWWkyWWzukydkZtWWWWWWZmWZmWYmXuWkWbuxWcccWeWXWbvuWmWWZmWZmWYmX",
  "uWkWtgqxWcccccL0XWWWWWWWWWWWWmWWWWWWWWWWWWWWWWWWWWWWYWWYWWWWWWWWWYWWWmWWWWWWeWWWWWWWmW",
  "WWWWWYemWWWWmWWeWWWWWWWWWWmWmaYWYWWaYWYWXWWWWWWWWWWWWYWaWWWWWaYWYWWaYWYWXWWWWWWWWWWWWW",
  "00mWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWXWWXeWWWWWWWWffWaeWeYWaWaWWWmWWWeWWWWeWXaeWWYaeWW",
  "bWWWWWWWWWYeWeYXWXbWYXaXaWoWYWWWWWWWXYXaYeWXYWYXWXbWYXaXaWoWYWWWWWWWWWW00cWfnseyuWWWWZ",
  "WauxakiWyjmyjmXxtlWWXWXtWacycycycyWWWWWiWWWWWWWXYXZWcWkklkWZWWWZpWWWciWmiyckZdXpWWWWWW",
  "XmWXmWWWWeWdWWehwdtdWWWWWWeuWWWWXmWXmWWWWeWdWXWWhwdtddd00Xyl+/////////+d/l////////////",
  "///l//////y//yd////////bb/td/lx/t/q//+////l////l/zta//xtd//m/////////vl/lvy/yr/xytyt+h",
  "/x///////zuztxl/zx/vy/yr/xytyt+h/x//////////V0002B9ABC46D5EFG"]
@[expose] def ext_kitten_analyze : List (SigEntry × Nat) :=
  [(("kitten_move_to_front", [i64, i32], []), 0)]

@[expose] def hint_kitten_solve : armIsa.Hints := _decH #[
  "cF32000102030202020105000212071T02022T1O120K1A070J022H02022F0202220303291D0300362E443G",
  "053I072G3E1G000D060K4200120K120K130302010B0B0U3K03032X003032303032X10O0O2V0O1N131S4P1R",
  "03080K2S0K432507070408050505040G06260A0A2A0D0D2E0505251D554G050K05121K03020213080K0207",
  "05080222073508280424073503081704080222073408280G2G07340308170K020701152507030817320202",
  "0303040403050G022206062A0606260303232D534G030K03131K02030213080K030723080KH00120010024",
  "Q5B12201034ST4QUO5B044002BX3AXQDST4QUO5BXEFX9HX5JXO9XJ216BJ1114ST4QUO5B3ADE443709ST4QU",
  "O5BXEFX9HX5JXO9XJ24AD6E944F6CST4QZJUaPRaNPaCOZSX0aBVaENa6X1aGX2a1L22SCXf4203DSTaVS4QZJ",
  "UaPRaNPaCOZSX0aBVaENa6X1aGX2a1L0DYo8001DSTaVS4QZJUaPRaNPaCOZSX0aBVaENa6X1aGX2a1L14DYo8",
  "113GaVSST4QZJUaPRaNPaCOZSX0aBVaENa6X1aGX2a1LbVEbG4b530GXoo8004DSTaVS4QZJUaPRaNPaCOZSX0",
  "aBVaENa6X1aGX2a1L15DYo8110DSTaVS4QZJUaPRaNPaCOZSX0aBVaENa6X1aGX2a1L253DYo8236DSTaVS4QZ",
  "JUaPRaNPaCOZSX0aBVaENa6X1aGX2a1L14DYo8111ESTaVS4QZJUaPRaNPaCOZSX0aBVaENa6X1aGX2a1LdS52",
  "43Ego8236DSTaVS4QZJUaPRaNPaCOZSX0aBVaENa6X1aGX2a1L14DYo8111ESTaVS4QZJUaPRaNPaCOZSX0aBV",
  "aENa6X1aGX2a1LeO413Ego8116GaVSST4QZJUaPRaNPaCOZSX0aBVaENa6X1aGX2a1Lg26fJ5fH40GXoo80050",
  "40J10F3aQ2301N2311cU2210022013a76a56c26mWWWWWWWWWYmWkpsjnnnmWZmWZWWWWdZWWyiWWZnmWkcWWW",
  "WWYmWkpshZZZWWWcyWWWbzgiiiiXeXYWaWeWXavnvupmhZZZWmrnWWW10aaXWWXXWWWmWWWWWWWWWWWaWWWoYW",
  "WaWWWnXWWYWWWeWXXWWWmWWWWWWWWXWWWmWWWWWWWWWWWWWWWWWYWWWWWWWaWWWWWaWWWWW00YYWaWWmmWWeWW",
  "WWWWWWWWYYeWqfXWeYYXWemmaXXWmamWmmWWeWWWWWWWWWomWaXXWWWWWWWeWWeWmXWXWWWaWWWYWWWWYYWWeW",
  "WK0cWobvvvueXmWXmWWWZXmWicWWXmuWcZWWWWWWWWcWoZpppmWWWiWWWWWWkkklWXeWWWWWWWWemeuXmZppxm",
  "WXyWWg00l//xx/t/+++d/l//////////xvl+tjz/lxxz/k+/tzz+/s/+++d/l////////+e//tzz///////lul",
  "l+/z/zd//t///x////xx//lm+70a002B9ABC46D5EFG"]
@[expose] def ext_kitten_solve : List (SigEntry × Nat) :=
  [(("kitten_propagate", [i64], [i32]), 128),
   (("kitten_analyze", [i64, i32], [.bool]), 112)]

@[expose] def hint_kitten_flip_literal : armIsa.Hints := _decH #[
  "Z535000105040505050104000515071X005052X01215040A0G0G2E160K0601260K3407040G2V022I022X12",
  "S0G2A4K0J3F0H3209051K0K22070T020O341602023B0K22070102350K0122070115350K02082D070208270",
  "O3437026207220K390T150504010T0T0T0390012001002534215211073X7E53SX039T2323008X7E53SX0XU",
  "IY6GY5SY2X1XQV4AC9T82432FYJFYAAYP9X7E53SX0XUIY6GY5SY2X1XQVYKHYBCYFJYDT0FkWJ002JYP9Z2TX",
  "7E53SX0YJFYBCXUIY6GY5SY2X1YAAXQVZGBYKHYFJZ84Z4OZA60JlwZ8002IYP9Z2TX7E53SX0YJFYBCXUIY6G",
  "Y5SY2X1YAAXQVZGBYKHYFJZ84Z4O225IdwZ8230JYP9Z2TX7E53SX0YJFYBCXUIY6GY5SY2X1YAAXQVZGBYKHY",
  "FJZ84Z4OZA612JlwZ811AHYJFYBCYP9Z2TX7E53SX0XUIY6GY5SY2X1YAAXQVaJ5ZGBYKHYFJ0HZwX30001d26",
  "XmWYWcWdXukkWWiWkWZWdWWukbuWuakkWvsiudZWhWrnWWW10XWWWWWWWWWWWmWmWYWaWaaYWWWaYWWWeWWWWW",
  "WWWWWWWWW00mmWWXWWefWfWXeYmYYXWWWYXeWWaWWWWmefWWWWeWWK0mYmmYWZWyddWWaWdWXWZmWedWeWeWcc",
  "Wetk+ZWWZWXyWWg00l//mZ++///z//lb/b/zlw/xxz///xzl//t///+/lj////lm+70a00069ABC46"]
@[expose] def ext_kitten_flip_literal : List (SigEntry × Nat) := []

@[expose] def hint_kitten_add_live_clause : armIsa.Hints := _decH #[
  "c5440001040G040404010G000414071204042213151407140K1D0709042C04042B04042H04042F1E04003A",
  "2I4G36043J07263I16000E0A0K4400340K440K04042G0714160M0A1D080D0D030D0E0D2D2E0I3J760A0D06",
  "060E06260A2A0E2E2E1D070E0D0I0J096F0J3F6D093E161G070707050G160D0A2E0A0A2I0A0A2A0505251J",
  "6546150K05151K0305030707030G160D0A2E0A0A2I0A0A2A0303231J6346130K03131K0503032K35070705",
  "041G0A062D06062E0606260505251I654G150K05151K0305031KD0000000035X26X34214331035T25X26X3",
  "X15V305U0005T25X26X3X15V305U0025T25X26X3X15V305U001CX9DY0ET25X26X3X15V3XKBXFCXB9XUFXPH",
  "1ACZR1115T25X26X3X15V33DEI5U370AT25X26X3X15V3XKBXFCXB9XUFXPH4DEAIAU4F81T20100035T2dCAc",
  "RG535X205S0035T2eVAeEG656X305S0031T20100015T2gP6g84535X205S00B54320311aG2222S221142202",
  "cI2303020132223072211Y2230302013222303g16Y16YI6YemWbWakpxbnnnnWZXWaWqWnwliscccaWWgWezd",
  "shZZZYWWqkdykdyWsvpWXkkkjmWmqiYfYanYWWfcikkayYuuuuaXYrnWWW10mWWWWWWmWWWWWWXWWWWWWWWWWW",
  "WW00XWWWmWWWWWWWWXeWYWWWYWWWWWWWWWbWWXWWWWWWWWWYgWWWWWWWWWWWWWWWWWWYYXWeWWmWeWeWWXWWWW",
  "mWWWWmaeWWeWWK0cWfXvvvuWWWWWWWWWuXaddddWWWWWWiWoZpppmWWWdYidYiWkzxuWYdcbzWWWkWWWWWWWWW",
  "YaYcWiWyy+yWWWXyWWg00X//zyl+/////////zl/x/n/x/////////nu/z/////////xh///////x/////////",
  "/uxz/l/+//l/f//z///+////+/tl//lm+70a0030"]
@[expose] def ext_kitten_add_live_clause : List (SigEntry × Nat) :=
  [(("kitten_propagate", [i64], [i32]), 128)]

@[expose] def hints : List armIsa.Hints := [hint_kitten_max_vars, hint_kitten_add_ticks,
    hint_kitten_init, hint_kitten_watch_clause, hint_kitten_assign, hint_kitten_add_clause,
    hint_kitten_move_to_front, hint_kitten_backtrack, hint_kitten_propagate,
    hint_kitten_analyze_clause, hint_kitten_analyze, hint_kitten_solve,
    hint_kitten_flip_literal, hint_kitten_add_live_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten
