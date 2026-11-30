module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X9)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X4)),
  (XRegOrSp.reg (XReg.X11)), (XRegOrSp.reg (XReg.X15)), (XRegOrSp.reg (XReg.X10))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.slot 1 .w64), (.slot 2 .w64), (.slot 3 .w64),
  (.slot 0 .w64)]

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
  "c435000105040505050106000616070818080900090A04080A1B1C0D051E05050E1F080507050G05140404",
  "740H0100440036220D040D0I0D0A0D0D020207225D0202020J0202020204020202020H0202020206020202",
  "020K0L010L120202720A01084208010L120202720A01084208010L120202720A01084208010L4A3D3A320A",
  "01084A080102010146063A3632060108460208010L4436343204010844080L02083202020H0H0I0I0I0E05",
  "0L010L12027204010832080L010L1202027204010842080L08X2000000002534216211043K653421933100",
  "45342K6N9045002CXJ5X2B53X4CS9XDFXIGXBEX0AX5D42K60CYvT000CXBE53X0AS9X5D42K6XJ5X2BX4CXDF",
  "XIG14CXsU110CXBE53X0AS9X5D42K6XJ5X2BX4CXDFXIG1HCXsU1039XJ5X2B53X4CS9XDFXIGXBEYJI09fT00",
  "19X2B53X4CS9XDFXIGXJ5XBEYJI09gU001EXJ5Z7JZRKZC4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG0Ecs1000FXJ",
  "5Z3DZ7JZRKZC4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG12Fji1100FXJ5Z3DZ7JZRKZC4ZM6XBEYJIS9ZHH53X2BX",
  "4CXDFXIG1AFji1105DXJ5ZRKZC4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG0DZh1000EXJ5Z7JZRKZC4ZM6XBEYJIS",
  "9ZHH53X2BX4CXDFXIG12Ecs1100EXJ5Z7JZRKZC4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG1AEcs1105CXJ5ZC4ZM",
  "6XBEYJIS9ZHH53X2BX4CXDFXIG0CXrH000DXJ5ZRKZC4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG12DZh1100DXJ5Z",
  "RKZC4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG1ADZh1105BXJ5ZC4XBEYJIS9ZHH53X2BX4CXDFXIG0BwP000CXJ5Z",
  "C4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG12CXrH100CXJ5ZC4ZM6XBEYJIS9ZHH53X2BX4CXDFXIG12CXrH105AXJ",
  "5XBEYJIS9ZHH53X2BX4CXDFXIG0AjD000BXJ5ZC4XBEYJIS9ZHH53X2BX4CXDFXIG12BwP100BXJ5ZC4XBEYJI",
  "S9ZHH53X2BX4CXDFXIG12BwP106AX2B53X4CS9XDFXIGXJ5XBEYJIZHH0AgU000AXJ5XBEYJIS9ZHH53X2BX4C",
  "XDFXIG12AjD100AXJ5XBEYJIS9ZHH53X2BX4CXDFXIG12AjD1078X2B53X4CS9XDFXIGf95f8E08YU0009f95f",
  "4HX2B53X4CS9XDFXIGf8E129ZP1009f95f4HX2B53X4CS9XDFXIGf8E149ZP1066X2B53X4CS9XDFXIG06U000",
  "8X2B53X4CS9XDFXIGf95f8E128YU1008X2B53X4CS9XDFXIGf95f8E148YU10600000000dWWrgqWWWZWWrgqW",
  "WWWZmWXuWddddWWXuWdddZmWWXuWddddWWZmWgrgWWWkWXgreWWXuWbgrWWWWWWWWgoomWWqomZmWgrgWWeeqW",
  "WWWWW10eYWYWWWWWWnWYWWWWWXWWWaemWmWWWWWXWWmWWWWWWmmWmWWWWWXWXWWWWWWaWaWWWWWWmWmWWWWWaW",
  "WWWWWWWWWWWWXWXWWWWWWWWWWamWWW00bXWXeWWWWgemXeWWWWqmWWYaeWgWWWWXemWgWWWWWqeeWgWWWWXemW",
  "qWWWWbYWYmWWWWqeWgWWWWYoWWWWWWWWaWWWWWmWqWWWWWWWWWYfeWWK0ZWaWWWuWWXWaWWWmWZsXmWWuXZZZZ",
  "WWWuXZpZXmYWWuXZZZZWWXmYWWWiWWcWeWWXmWWuXWWWcWWy+y+yWWWWyWWWWXmYWWWiWZWWWWWWWg00//ry/y",
  "d////Xklyd///+Y///vtZ/X////ykl/X////+ZlZ/X////ykl+Z////nv/ul///+dd/X////ux////////t///",
  "/+l+Z////X//zxvilm+70a00012"]
@[expose] def ext_kitten_init : List (SigEntry × Nat) := []

@[expose] def hint_kitten_watch_clause : armIsa.Hints := _decH #[
  "X15H160A0A0D0A0A0A020H0H0H0H0A0A0A0A06060A360706030A0D0E6J0D3J630E35000kdykdyWyWWW5000",
  "00dZidZiWjtk+00d//////x////V00000"]
@[expose] def ext_kitten_watch_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_assign : armIsa.Hints := _decH #[
  "X1440H161A0A0A0D0A0A0A0A0E0A0A0A0A0A04040404042J6446150L05121L030202103QA9H530360001XR",
  "6YmYdfzpWWWX90mWWWWWWWW00eWWWWWWWW00ZWankkkk00cd/l////////V00000"]
@[expose] def ext_kitten_assign : List (SigEntry × Nat) := []

@[expose] def hint_kitten_add_clause : armIsa.Hints := _decH #[
  "b14A140L0L0H0H0H00040156060600040H08140001040H040404010H000414071D040404040D1H1207071E",
  "140M0J160806060H060H0606060K020H090H010L166A060A66060A66060A6602060108166A020842120205",
  "00020202051302040H0H060H0H0H0D020202020H0H0H0H04040H1407040E0H060A6J063J660A3502020202",
  "05022307070314060A0A0A0A0E0E0E0E0E0H0H0H0H0H1J6544150L05151L02050290012001003536542032",
  "0014428A655324H44213353654214321078XTEXLD5365YG9XV4YDKY1J08b90009XTEXLD5365YG9XV4YDKY1",
  "JYHH129b91009XTEXLD5365YG9XV4YDKY1JYHH129b910500000023d7HcM3cG20360002bH51a46embWakpxa",
  "WWXWcWWkdykdyWmWWWaWahmX/WWdydydydyWWWWabWqXWWWXWWkWWW50XWWXWWWWWWWWWWWWWWWWWWWWWWYWWW",
  "WX00mWWWWWWWYmWWWWWWWWWWWWWWWWWWmWWqWWWWWWWWYmWWmmgWWeWWqXWWYWaG0cWfXvvuWWkWdZidZiWkzx",
  "uWbWWmWxmYZkZkZkZkWXleWWWXyWWgWWXcWaW00d/yl+////////u/////////x/////X//+l/+Z////////u/",
  "/+c/Z//lm+dyp/wlsV0aWWWWWWW0000"]
@[expose] def ext_kitten_add_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_move_to_front : armIsa.Hints := _decH #[
  "XC25011407140H0H0H0H0A0H0H0H0H060H0H0H0H0H040404040D341J0E2E0L1E0708080M4M340M55000515",
  "250760000000295342X0DRHM665HAX44X6J09j100495342X0DRHM665HAX44X6J09j100175342X0DRHM665H",
  "A07X100145342X0DRH04100135342X0D0310000YZYWokWXufuWWachmWWWa80mWaWWWWWWWXXXWWWWWWW00eW",
  "YWWmWYWYWqmmWWWWWX20XmWWcWWuWuWWWZWtdtdm00Z/l/x/+//x/x+c+//////yB00000"]
@[expose] def ext_kitten_move_to_front : List (SigEntry × Nat) := []

@[expose] def hint_kitten_backtrack : armIsa.Hints := _decH #[
  "XB3A07151404040G040404040C0404040404050505050K1D0500362E493H053J012H3E1H000D060L450035",
  "0L40000000187AX0D5342KCFGUKP41687101253423ADE2137065342KCFGUKP44AD6E614B00XYanYWWfcikk",
  "ayYWWWYH0mWWWWWWXWWWWW00mWeWeWWXWWWWmWWWW40YaYcWiWyy+y00l+//l/f//z///+/////N00000"]
@[expose] def ext_kitten_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kitten_propagate : armIsa.Hints := _decH #[
  "aC2N1O01121305020P04040404050P0505050H0505050Q0202020E0202020R030S020S131I7T0N0T340L65",
  "360J330K0D2A07021L0U331C0309090A3B0V2F07011A230L014A2D0L03082L07070L03059O0L020I121L05",
  "02020L13030K0V0V05010303036702620L0L07070L050A9O0L020I121L0302020L13030K0F0F0501030303",
  "0L4K0F0F00520203010F0F0F800120010114X04NOIF10470BUQLX14X0MPHX2XCX3QHX2EXASX9X4X6R4NOIF",
  "BX0470CXNNUQLX14X0MPHX2XCX3QHX2EXASX9X4X6R4OIFKCY1430DXNNUQLX14X0MPHX2XCX3QHX2EXASX9X4",
  "X6RXOT6OIVKG4DaY16X34RXUOXVIZ6VYEKY2GY86XNNUQLX14X0MPHX2XCX3QHX2EXASX9X4X6RY34Z5BY9JY4",
  "5XOTZ09YNUYK2Z9F23ARZtuaZ3200SXUOXVIZ6VYEKY2GY86XNNUQLX14X0MPHX2XCX3QHX2EXASX9X4X6RY34",
  "Z5BY9JY45XOTZ09YNUYK2Z9FYTC13SdtuaZ310AOXUOXVIZ6VYEKY2GY86XNNUQLX14X0MPHX2XCX3QHX2EXAS",
  "X9X4X6RXOTY34ZVAZ5BY9JY450OkuaZ300C02034D232542310N433130432241X52260Y022031226232241Y",
  "J226312272322417aV5l///////////V66H6Y05l///////////V66H6N6eWWWWYWWgXwzmWWWWydXxmWYWWgX",
  "wzmWWWXtWZeZdWtYZZpmdZomWWWWWg50aXWWWXWWWWWWeXXWWWWWWWWXWWWWWWeWYWWWWYWWWWWWWWWWWWWWWW",
  "WWW00YWmWWWmWWWWWbemmWWaWWWWWmWWWWWbfXaWXeXeWWWaeWWWmWWWWWWWWWG0gWWuWrmWWWmuamWWWWiZmv",
  "mrmWWWmuamWWWWpWXWXZcXWXXnmZXmXkzxpYW00+Z/x+yZ/+u+l///qk+///t/yZ/+u+l///qjyt/zlzl///tl",
  "//+/////////+V0004B289A3BCDEFG"]
@[expose] def ext_kitten_propagate : List (SigEntry × Nat) := []

@[expose] def hint_kitten_analyze_clause : armIsa.Hints := _decH #[
  "Y04K141H0H0H0H0I0H0H0H0H0H0H0H0H0H0H06060A060A06060606040D040D1B3E161J1C1G0L443H040L03",
  "083A0L03081917030809083J170803083C03080G0308301423JCG10370ALX48KGI42XF665X7DXDEQX1X9B4",
  "JCG3ArI477FXOCLX48KGI42XF665X7DXDEXQ3XPGXVHQX1X9BY7A1JFxh5114F230HX0231HXC22I0E22510dW",
  "WdWWbWZmWyXgteWWWWWL0eaWaWWeaWaWYWWWWWWWWWWW00aYWYgWaYeYeXaWaWWWWWWWW00ZWWZWWWWWmWkWWX",
  "Wtqlkk00/pv/vh/tvlvlyt/t////////V00020"]
@[expose] def ext_kitten_analyze_clause : List (SigEntry × Nat) := []

@[expose] def hint_kitten_analyze : armIsa.Hints := _decH #[
  "hS3D1T12020202020202020I0202020205020202020O020202020F02020402040202020Q0T0U0R0U4C3A1H",
  "0L4334030L0208360L02081J1702080J083E170802083K02080902083X0160L27063204331L0H0L13070H0",
  "L0H07130709020A0A0A0A0B0A0A0A0A0P0A0A0A0A0A0D0D0E0D0E0D0D0D0D020E020E0N3J1A0K0G0L433H0",
  "30L02083D0L02081C1702080C083K170802083G02080V02083L0P0P1X00L010L443H0H04343H0H04343H0H",
  "04343H0H030401084234040308070V016505350003040208210L12330H07020303030C0303030309030303",
  "0303020202020E160200342A4K35023D01253A150006040L4200120L0L430N08071615120M0A000L010L14",
  "6H040H64040H64040H640304010812640308420514030H02020A02020202030303030A0A0A0A0H0H0A1H07",
  "0A0H0D0E0J6K0E3K6H0J350203050H240404040A0404220202020D0D0D0D0D0D0D03021D0245130L03131L",
  "0503030203050H24040404060404220202020A0A0A0A0A0A0A03021A0245130L03131L050303Q001200100",
  "A4SX2FO5TO9TXERXBQXFUEX4JI3EK9AG300ETO7DO54SXQHXFUXOAX2FXKCEX4JI9TXERXBQ4EK92EYgI407JX",
  "TKTO7DO54SXQHXFUXOAX2FXKCEX4JI9TXERXBQXV2XU9Y44YC61EJiar410684SX2FO5TO9TXERXBQXFU1P8G1",
  "00B4SX2FO5TO9TXERXBQXFUEX4ZDX0JI2H6BmG228CZK64SX2FO5TO9TXERXBQXFUEX4ZDX0JI3KGHCXX1370L",
  "aNPaC9aIBZK64SEX4ZDX0O5JIbGAZP4b9EbEJaSX1bANX2FTO9TXERXBQXFU4KGV2LaroA477QbLGaNPaC9aIB",
  "ZK64SEX4ZDX0O5JIbGAZP4b9EbEJaSX1bANX2FTO9TXERXBQXFUbN2bMVbSHc4D1KQXufhaL1179X2F4Sd9X0d",
  "8P9TTOXERXBQXFU09K000A4Sd8PX2Fd9X0O5TO9TXERXBQXFU13AY8100A4Sd8PX2Fd9X0O5TO9TXERXBQXFU1",
  "3AY8107A4Sd8Pf6V9Td9X0TOX2FXERXBQXFU2J4AS200AX2Ff6V4Sd9X0d8P9TTOXERXBQXFU3342AXA302B4S",
  "d8Pf6V9Td9X0TOX2FXERXBQXFUfPJ0BS002A4Sd8Pf6V9Td9X0TOX2FXERXBQXFU0AS001Hg3HgQ64Sd8Pf6V9",
  "Td9X0TOX2FXERXBQXFUfPJgE9g9CgOEgJ314HZJ101B4Sd8Pf6V9Td9X0TOX2FXERXBQXFUfPJ3H6ABS370F4S",
  "d8Pf6V9Td9X0TOX2FXERXBQXFUfPJgE9g9CgOEgJ34H64AFS4B48d8P4SX2Ff6VXERXBQXFU9T08a8000A4Sd8",
  "Pf6V9Td9X0TOX2FXERXBQXFU1NAS10594Sd8PiJ6X2Ff6VXERiL5XBQiPA09gK000A4Sd8PiJ6X2Ff6VXERiL5",
  "XBQiPAXFU13AgK100A4Sd8PiJ6X2Ff6VXERiL5XBQiPAXFU13AgK1063nB2mP4d8P0320013oQ2o84d8P03200",
  "5020B482304b42210X62316XV22112sV6XS6gWezYWWXmZWWbWaknWWWuXmZn/Zn/WaWWWXXkWdyWW/m/m/m/m",
  "WWYqWdWWaWeWXavnvupmeWWWWXwWWXvuWWZtWWdkZtXxmzuWWWWWWZmWZmWYmXuWkWbuWWWWWWeWXWbvuWmWWZ",
  "mWZmWYmXuWkWtgqWWWWWWWL0YWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWWWWWaWWaWWWWWWWWWWmWWaWWWWWWYW",
  "WWWWWWaWWWWWWWoaWWWWaWWYWWWWWWWWWWWmWmaYWYWWaYWYWXWWWWWWWWWWWWYWaWWWWWaYWYWWaYWYWXWWWW",
  "WWWWWWWWW00XWWWWWWWWWWWWmWWWWWWWWWWWWWWWWWWWWWWYWWYmWWWWWWWWggeXYWYWmXWXWWWaWWWYWWWWYW",
  "WfYWWWnYWWXeWWWWWWWWWgeWeYXWXbWYXaXaWoWYWWWWWWWXYXaYeWXYWYXWXbWYXaXaWoWYWWWWWWWWWW00iW",
  "pZinvmWWWWcWfnseyuXuxXuxWZtk+WWYWZkWejujujujuWWWWWZWWWWWWWWemeuXmZppxmWuWWWyuWWXpWaZdX",
  "pmvuiuWWWWWWXmWXmWWWWeWdWWehwdtdWWWWWWeuWWWWXmWXmWWWWeWdWXWWhwdtddd00Zu/z/////////yl+/",
  "//////////////+///////v//ul////////Xflzv/x+/z/zd//t///x////x//jvd/+zv//yd/////////Xl/l",
  "vy/yr/xytyt+h/x///////zuztxl/zx/vy/yr/xytyt+h/x//////////V0002B289A3BCDEFG"]
@[expose] def ext_kitten_analyze : List (SigEntry × Nat) :=
  [(("kitten_move_to_front", [i64, i32], []), 0)]

@[expose] def hint_kitten_solve : armIsa.Hints := _decH #[
  "d832000102030202020105000212071F020202020F1O120L1A070K0202020I020202020G020202020C0202",
  "0202021D0900362E443H053J072H3E1H000D060L4200120L120L130302010B0B0T3L030303030V03030303",
  "0R030303030X00O0O0O0O0O0U1N13154P33080L0S0L0L432507070408050505040H0606060A060606060D0",
  "60606060605050505051E554H050L05151L030503120705080222073508280424073503081704080222073",
  "408280H2H07340308170L0207011525070308173202020303040403050H02020202060606060A060606060",
  "603030303032D534H030L03131L0203021307H00120010024Q5B12201034SF4QUO5B044002BX3AXQDSF4QU",
  "O5BXEGX9IX5KXO2XJC16BJ1014SF4QUO5B3ADE443709SF4QUO5BXEGX9IX5KXO2XJC4AD6E944B6BSF4QaENZ",
  "JTaNPaCUZSVaBOa6X0aGX4a1R225BnC203CSFaUS4QaENZJTaNPaCUZSVaBOa6X0aGX4a1R0CXYO001CSFaUS4",
  "QaENZJTaNPaCUZSVaBOa6X0aGX4a1R14CXYO104FaUSSF4QaENZJTaNPaCUZSVaBOa6X0aGX4a1RbV6bG4b530",
  "FvYO002CSFaUS4QaENZJTaNPaCUZSVaBOa6X0aGX4a1R15CXYO100CSFaUS4QaENZJTaNPaCUZSVaBOa6X0aGX",
  "4a1R253CXYO216CSFaUS4QaENZJTaNPaCUZSVaBOa6X0aGX4a1R14CXYO101DSFaUS4QaENZJTaNPaCUZSVaBO",
  "a6X0aGX4a1RdP5243DXYO216CSFaUS4QaENZJTaNPaCUZSVaBOa6X0aGX4a1R14CXYO101DSFaUS4QaENZJTaN",
  "PaCUZSVaBOa6X0aGX4a1ReL413DXYO106FaUSSF4QaENZJTaNPaCUZSVaBOa6X0aGX4a1RfV6fG5fE40FvYO00",
  "3040J10F4bH2301cN22103a76a76bN6eWWWWWbWWzdiuWWWWWdWWcWWWWkcWXuuWWdZWWyiWWWgWXwkvWWWWWW",
  "WxmWWWbzgWWWWXeXYWaWeWXavnvupmeWWWWmqXWWW10XWWWWXWWWWWWWWWWWWeWWXaaWWeWWXYYWWaWWWmWWWY",
  "WWWWWWWWWaWWWmYYWWWWWWWWWWWWWWWYWWWWWWWaWWWWWaWWWWW00aWWWWmWWWWWWWWWWaamXeoYWmaaYWnXWe",
  "YYXWfWWWXWWWWWWWWWYgWWYXXWWWWWWWeWWeWmXWXWWWaWWWYWWWWYYWWeWWK0iXahpppmmZWWZWWWWcZWWuiW",
  "WZXmWicWWWWWWuYekkkkWWWXmWWWWWWkkklWXeWWWWWWWWemeuXmZppxmWXyWWg00d///t/yl+///////////t",
  "o/zkxx+/ttx+zz/lxxz/j/u/z/////////vZ/zhzz///////lull+/z/zd//t///x////xx//lm+70a001B289",
  "A3BCDEFG"]
@[expose] def ext_kitten_solve : List (SigEntry × Nat) :=
  [(("kitten_propagate", [i64], [i32]), 128),
   (("kitten_analyze", [i64, i32], [.bool]), 112)]

@[expose] def hint_kitten_flip_literal : armIsa.Hints := _decH #[
  "ZH35000105040505050104000515071V050505050V121H050A0404040E0E160L0601260L3507050404040U",
  "0202020J0202020X00H0H0S0H2A4L0K390G350C041L0L22070F020O341602023I0L22070102350L0122070",
  "115350L02082D070208270O3437026207220L3C06120204010606060390012001002534215211073X7E53S",
  "V3C65323008X7E53SVXUJY6HY5SY2X0XQU4ABC682412FYJ9YAAYPCX7E53SVXUJY6HY5SY2X0XQUYKGYBBYFK",
  "YD60FgWJ002JYPCZ2FX7E53SVYJ9YBBXUJY6HY5SY2X0YAAXQUZGIYKGYFKZ84Z4OZA60JlwX8002IYPCZ2FX7",
  "E53SVYJ9YBBXUJY6HY5SY2X0YAAXQUZGIYKGYFKZ84Z4O225IdwX8200JYPCZ2FX7E53SVYJ9YBBXUJY6HY5SY",
  "2X0YAAXQUZGIYKGYFKZ84Z4OZA612JlwX810AHYJ9YBBYPCZ2FX7E53SVXUJY6HY5SY2X0YAAXQUaJ5ZGIYKGY",
  "FK0HZoX10001d26XmWYWcWdXukkWWiWkWZWdWWukbuWuakkWuWWWdZWeWqXWWW10XWWWWWWWWWWWmWmWWWWWaa",
  "YWWWaYWWWeWWWWWWWWWWWWWW00mmWWXWWefWfWXeYmYYXWWWYXeWWaWWWWmefWWWWeWWK0mYmmYWZWyddWWaWd",
  "WXWZmWedWeWeWccWetk+ZWWZWXyWWg00l//mZ++///z//lb/b/zlw/xxz///xzl//t///+/lj////lm+70a000",
  "6289A3B"]
@[expose] def ext_kitten_flip_literal : List (SigEntry × Nat) := []

@[expose] def hint_kitten_add_live_clause : armIsa.Hints := _decH #[
  "dL440001040H040404010H0004140712040404040213151407140L1D07090404040B040404040I04040404",
  "0G040404040C1E04003A2J4H36043K07263J16000E0A0L4400340L440L040404040H0714160M0A1D080D0D",
  "030D0E0D0D0D0D05050E053J760A0D06060E060606060A0A0A0A0E0E0E0E0D0D0E1D070E0D0J0K096C0K3C",
  "6D093E161H070707050H160D0A0A0A0E0A0A0A0A0J0A0A0A0A0A05050505051K6546150L05151L03050307",
  "07030H160D0A0A0A0E0A0A0A0A0J0A0A0A0A0A03030303031K6346130L03131L0503032L35070705041H0A",
  "0606060D060606060E060606060605050505051J654H150L05151L0305031LD0000000035X16X242143310",
  "35T25X16X2X15V305U0005T25X16X2X15V305U0025T25X16X2X15V305U001CX9DY0ET25X16X2X15V3XKIXF",
  "BXB9XUCXPG1ACZR1015T25X16X2X15V33DEJ5U370AT25X16X2X15V3XKIXFBXB9XUCXPG4DEAJAU4B81T2010",
  "0035T2dCAcRH535X105S0035T2eVAeEH656X205S0031T20100015T2gP6g84535X105S00C34320311aI2252",
  "S2211422K2XH2202b02304020142224072211Y2230402014222403g16Y16YI6YemWbWakpxaWWWXWZXWaWqW",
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
