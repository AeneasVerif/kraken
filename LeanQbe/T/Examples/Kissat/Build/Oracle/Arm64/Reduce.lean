module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reduce

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X24)))]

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

@[expose] def hint_full_red_less : armIsa.Hints := _decH #[
  "B600031010203330435060610016001000Xvud7000XW00yyZ30d/ydVZuWZu00000"]
@[expose] def ext_full_red_less : List (SigEntry × Nat) := []

@[expose] def hint_full_red_sift : armIsa.Hints := _decH #[
  "X4410708340621293A0A3B0B020131093906040604312739093A0A0209390A3A0606110708400000000345",
  "5370317C303014455370DC14401027XF4455370XI1XL7DC167XG101020010XvuddjmZpmkkxW00YWWWWWWWW",
  "WWWWWe00aWWWXWWWWWWYWWWa40yyZZamXvuccfW00Zpyd/yd//vl/ul//pJiZuWZuWWcmWdmWWiC0000"]
@[expose] def ext_full_red_sift : List (SigEntry × Nat) := []

@[expose] def hint_full_sort_reds : armIsa.Hints := _decH #[
  "f32D1B140D0E0011080A021A00010802350620273C0C3909020030073706050605302137073C0C0207370C",
  "3C06061200010802030215230D350623273C0C3A0A020333073706050605332037073C0C0207370C3C0606",
  "130008090210050F0F0E05050G02393A0A392A0A0A09090A190A293H0H392H0H0H09090H1A0A293H0H392H",
  "0H0H09090H1A0A293H0H392H0H0H09090H1A07090G06393A0A392A0A0A09090A190706440474090G0D340D",
  "543404042I0I060A0D0H0906224A09040D0G023A3909092H2A0A3A3909092H2A0A3A3909092H2A0A3A3909",
  "092H2A0A04090G063A3909092H2A0A0406270D1J0F0G02443444344434443405040G06443405060G444444",
  "4405040G164405063H35050505053000000002112937070707073C0C0C070G223A06X30000000338BA4530",
  "300003538BA41A301014KA53A48B301H403025KA53A48BRH15501028KA53XT5A48BY00Y31RH168Z010528B",
  "A4192010138BA4Z390300003A48BZ3933013030148BZ39A4ZB1154010278BZ39aD5A4aG3aJ0ZB1167XG104",
  "6bLFbMEbO553bI08B0600007bLFbME53bI0A48BbO517701007bLFbME53bI0A48BbO517701054538BbMEbLF",
  "1C401006bO553bI0bMEbLF8B31C7603009fK1fLC53bO5fM7bI0bMEbLF8B0900009bO5fK1fLC53fM7bI0bME",
  "bLF8B14901009bO5fK1fLC53fM7bI0bMEbLF8B19901039fLCfK153bMEbLFfM7bO5bI08B2AH902009fK1fLC",
  "53bO5fM7bI0bMEbLF8B39AH903017bO553bI08BbMEbLFfM72C1702019fLCfK153bMEbLFfM7bO5bI08B0900",
  "009fLCfK153bMEbLFfM7bO5bI08B249902019fLCfK153bMEbLFfM7bO5bI08B14901009fLCfK153bMEbLFfM",
  "7bO5bI08B14901063538BkEF030000453kEF8BkCC1540100453kEF8BkCC15401053538BkEF15301003538B",
  "kEF15301003538BkEF15301043A48B531A301005A48B53n5An8H155G1006A48B53n5An8HnN0156G1000ZWi",
  "XudiWdWzmXuWXy+ldWWkyWXxvxvxvxmWWWXsdiWWjnxmxZtXsdkZikuWWcWWWuzmZWWrgqWWmZkkuWYWjvxYWj",
  "vxYWjvxYWjvxWWXWWWWyyZpsuXvuddjmWcWWWWWkkXvxiWyyZpsuWWWXWK0XWYWWWWWWWWWXWXYWWWWWWeWWeW",
  "WWWWWWWWWaaWWWWeWWWWWWWWWWWWWWWWWeWemWWWXWYWWWWWmWWWWWmWWWWWWWWWWWWWWWWWWWWWWWaWXWWWWW",
  "WWWWWWWWaWWWamYWWWWWWWWWWWWWYYeWWW00mXXWWWWaWWWWmWnWWWWWYaWWbWWWWWWWWWqYYWWWWbWWWWWWWW",
  "WWWWWWWWgaWaeWWWWmXeWWWWeWWWWWgWWWWWWWWWWWWWWWWWWWWXeWYYWWWWmWWWWWXWWWYYWYYeXWWWeWWWWW",
  "WmWWXXaXaY10XWaewYaXZeemWWWmaYXWWWcWWmueueueuWWWWWopaWmaqvmffpWopcXbceWWYWWWgimXWaWWWm",
  "WZjcaWXWjqumWjqumWjqumWjqumWYeWWWWkkXnoeWyyZZamWYWWWWWddWuvaWkkXnoeWWWWW00+lzy////t///",
  "+l+y/////xp//m////////+bvv////m////////////////Zp/taW//+lyd////d/////X////////////////",
  "////yl/vv+Z/+Z//yt/yd//vx/xxdzX//X//+h/+Z//yzpznuLXmYZWWWWeWWWXmXZWWWWWaiWWlWWWWWWWWXw",
  "ccWWWWlWWWWWWWWWWWWWWWWyiWex/WWXmZuWWWWuWWWWW+WWWWWWWWWWWWWWWWWWWWZmWccXyWXyWWZeWZuWWc",
  "aWaauY+WW+WWXqWXyWWZYiYkdA0000"]
@[expose] def ext_full_sort_reds : List (SigEntry × Nat) := []

@[expose] def hint_full_reduce_m6 : armIsa.Hints := _decH #[
  "gB340413040D0D150D120G00000405020J04310G010007050004020J0413250215021J021J150J1502150D",
  "130803030D250203150J131C191115171A1404150D350505062002150D05000G200004050D1K1L1A1H1F15",
  "0J020616040D2730120D00040D26251J01000401050D273303050D12040416210205060405040404040404",
  "06052640070C0407050D2B3909050D120416290205060404040404221J05020C09090C1J00000G020G0G05",
  "0D23110612050G05051D053G0404000G050104000G050104000G050104000G050105000G0404000D010501",
  "01010707060J12050G010400052005050505000505240D000G05050G0001040501221624301J0000003404",
  "000506150J1502150J150J111C190015170A1303150D350505062402150D05040G240403050D2J0J0J1J02",
  "1J120K0J0K1L0M0502051L0502051513030G05030G1502050514050503020NXC001K0010034N5OA3143010",
  "144NA35OB4154010044NA3B45O154010234NA35O35043030324N5O1P2010124N5O02000314N1K1010134N5",
  "OXLP1Q3010644NY6Q5OXLP040001AYL1YRAYJ9YHCYP7YF34NY6Q5OXLP14A0101BYL1YRAYJ9YHCYP7YF34NY",
  "6Q5OXLPZ240B000594NZRKZVAY6Q5Oa1HXLPZTLa3F1190104A4NZRKZVAY6Q5Oa1HXLPZTLa3Fa5511A01059",
  "4NZRKZVAY6Q5Oa1HXLPZTLa3F1490100AaR44NZRKY6Q5OZVAZTLa3Fa1HXLP0A0005Bb30b444NZRKZVAY6Q5",
  "Oa1HXLPZTLa3F15B0100B4NZRKZVAY6Q5Oa1HXLPZTLa3FbM5b440B000264NZRKZTLY6Q5OXLP1M6010094NZ",
  "RKZVAa1HY6Q5OXLPZTLa3F23190201DcB34NZRKZVAa1HY6Q5OXLPcG7ZTLa3FcF0cC114DYe0113FcHCcI4ZR",
  "KcC1cF0cB34NZVAa1HY6Q5OcG7ZTLa3FXLP15FYWG100FcB34NZRKZVAa1HY6Q5OXLPcG7ZTLa3FcF0cC1d35c",
  "I40FYe0002A4NZRKY6Q5OZVAZTLa3Fa1HXLPdG413Am0102EcB34NZRKZVAa1HY6Q5OXLPdG4cG7ZTLdL5a3Fc",
  "F00Egu0002C4NZRKY6Q5OZVAZTLa3Fa1HXLPdG4cB3cG70CYm0000EcB34NZRKZVAa1HY6Q5OXLPdG4cG7ZTLd",
  "L5a3FdU00Egu00064XLP4NY6Q5O04000184NZRKZTLY6Q5OeBMXLPeM3158010184NZRKZTLY6Q5OeBMXLPeM3",
  "20580200B4NZRKZTLY6Q5OeBMXLPeM3fI0fH4fL50B000374NZRKZTLY6Q5OeBMXLP117010284NZRKZTLY6Q5",
  "OeBMgT1XLP158010294NZRKZTLY6Q5OeBMgT1XLPh0509000224NY6Q1P2010034NY6QXLP0300023XLP4NY6Q",
  "0300049i80iDAi79i5CiC7i31XLP4NY6Q1390101Ai80iDAi79i5CiC7i31XLP4NY6QiK30A000534NY6QXLP0",
  "300074jRK4NjTMjSL0400014jRK4NjTMk2L0400013jRK4NjTM13301024jRK4NjTMkF3154010204023045iI",
  "20350gWYWWWWWWWWmWXmWmuZWoggnWemmWZmYzmYWWWWWWWXWWWWWWWWWWWWXmWWWXWWYaWWZWYXxWZXeWWWcW",
  "YXxWWsWWWYzmWWargWWuWeiXmfgrgaaWWenXWWWXXeWWWWWWWWH0aWXWXWWgWWWWWeWaaaYWWWWWWWWaWmWWeW",
  "aWWWWWWWWWeWWWWWWWWWXYWaWmaaWaemWWmeWWWWWWWWWXWmWWWWYWmWWWWWnaWWWaWYYYXWWWWWWWWWWWWeaW",
  "WeeWYWWWWnWW00YWYYYWWmWmWXWYoqWaWYYYXWYWWWaXYYWeWWaWYaWWfWWWWYbWYWWWWWWWWnWYYeoYWYaeWW",
  "eaamWeWYWWWWmeamWeXWeWeqWaeomWWYWXXXWmXWWWWmWWnYaaYXeaaWXWWYWemq00nWWWXWWWWWWWWWWfmWem",
  "WZeWWaWmWWhWeWWWWmXWWWmWWWWZWWWWmXWWavWXWWWXWYWWavWWYWWYWimWWWWWWWemWWWmWWWWWWWaWWWWWW",
  "WWWWWWWaWWW00dx/xxx/+/+/Zz/uud/n/vxxz/x///tzxx/d//t/xtucb//yZxn/xaaaaali+z/xxkxx/xtl+l",
  "ltsXxd/xx/y+/lsXxdz/l/ct/nke///u/yzz+/z///++/+yhttxyltt/rmdhXk+tVaWaaaWXWXWyYWdduWkWca",
  "aYWaWWWeYaaWuWWeWaedvwWWZyakWaxxxxxmpXYWaanaaWaemXmmef+auWaaWZXWmf+auYWmWveWkntWWWdWZY",
  "YXWYWWWXXWXZqeeaZmeeWgluq+nXe0000746789A2"]
@[expose] def ext_full_reduce_m6 : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 96),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("m6_hdr_recompute_tiers_mode", [i64, i64], []), 48),
   (("full_sort_reds", [i64, i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 0),
   (("f64u_div", [i64, i64], [i64]), 0),
   (("f64u_sub", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("full_arena_sweep_m6", [i64], [i64]), 384),
   (("full_compact", [i64], [i64]), 624),
   (("m6_hdr_init", [i64], []), 0)]

@[expose] def hint_full_reduce_purge_c0 : armIsa.Hints := _decH #[
  "YE250215021J02150J111C191015171A1303150D350505062402150D05040G240403050D1C330D20050105",
  "070D293505050D1205162702050601050505051108121J000303300003050G2J0J0J1J02D00150010014N0",
  "1000114N01000314N0100017O0UAM9KCS7I14N13701018O0UAM9KCS7I14NX5308000514N01000024NXUC14",
  "2010154NXUCY14Y60Y2315581136Y81Y234NXUCY14Y60156X010064NXUCY14Y60Y23YP506800244NXUCY14",
  "Z6504800414N010001020450mWkWemWWWuWmkuXmjWWiWacWuargrYWWX10XYaWWaYWWWWWaWYWXXXWmWWWWWW",
  "WWe80YoqXWWWnYWWYXXaWYWYWXWWmmmeWmWWWeXea40XcWWXWaWeWXceWmWWWaeWWWeWWWWWWWW00X/uudz//+",
  "zv/pxzzmkv/x/yl+k+/l+////lyltNdduYWWXYcWiaYYlncWaWZmXnXWmXWWWWmZme800014"]
@[expose] def ext_full_reduce_purge_c0 : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 96),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_arena_sweep_m6", [i64], [i64]), 384)]

@[expose] def hints : List armIsa.Hints := [hint_full_red_less, hint_full_red_sift,
    hint_full_sort_reds, hint_full_reduce_m6, hint_full_reduce_purge_c0]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 96),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("m6_hdr_recompute_tiers_mode", [i64, i64], []), 48),
   (("f64u_log10_u64", [i64], [i64]), 0),
   (("f64u_div", [i64, i64], [i64]), 0),
   (("f64u_sub", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 0),
   (("full_arena_sweep_m6", [i64], [i64]), 384),
   (("full_compact", [i64], [i64]), 624),
   (("m6_hdr_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reduce
