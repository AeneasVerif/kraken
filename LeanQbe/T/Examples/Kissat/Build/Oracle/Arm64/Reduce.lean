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
  (.gpr (XRegOrSp.reg (XReg.X10))), (.flag LeanQbe.T.Arm64.ArmCond.cs),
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

@[expose] def hint_kissat_reducible_less : armIsa.Hints := _decH #[
  "B600031010203330435060610016001000Xvud7000XW00yyZ30d/ydV00000"]
@[expose] def ext_kissat_reducible_less : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reducible_sift : armIsa.Hints := _decH #[
  "X4410708340621293A0A3B0B020131093906040604312739093A0A0209390A3A0606110708400000000345",
  "5370317C303014455370DC14401027XF4455370XI1XL7DC167XG101020010XvuddjmZpmkkxW00YWWWWWWWW",
  "WWWWWe00aWWWXWWWWWWYWWWa40yyZZamXvuccfW00Zpyd/yd//vl/ul//pJ00000"]
@[expose] def ext_kissat_reducible_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_reducibles : armIsa.Hints := _decH #[
  "f02D1C100D0E0411080B021B040108023506242739093A0A02043407370605060534213707390902073709",
  "3906061204010802030215230D3506232739093B0B02033307370605060533243707390902073709390606",
  "1304080A0211040F0F0E04043A3B0B3A2B0B0B0A0A0B1A0B2A3G0G3A2G0G0G0A0A0G1B0B2A3G0G3A2G0G0G",
  "0A0A0G1B0B2A3G0G3A2G0G0G0A0A0G1B050A0H063A3B0B3A2B0B0B0A0A0B1A05064505750A0H0D350D5535",
  "05052I0I060B0D0G0A0622000D4B0A050D3B3A0A0A2G2B0B3B3A0A0A2G2B0B3B3A0A0A2G2B0B3B3A0A0A2G",
  "2B0B050A0H06000D3B3A0A0A2G2B0B0506000D1J0F443444344434443405040H0644340506444444440504",
  "0H164405063G35050505053404040402112A3707070707390909070H223B06X20000000338CA0530300003",
  "538CA01B301014KB53A08C341G403025KB53A08CRG15501028KB53XT5A08CY04Y31RG168Z010528CA01A20",
  "10138CA0Z3A0300003A08CZ3A33413030148CZ3AA0ZB1154010278CZ3AaD5A0aG3aJ4ZB1167XG1046bLFbM",
  "EbO453bI18C0600007bLFbME53bI1A08CbO415701007bLFbME53bI1A08CbO415701034538CbMEbLF194010",
  "06bO4bMEbLF53bI18C3790603009fI7fJ9bMEbLFfK053bO4bI18C0900009bO4fI7fJ9bMEbLFfK053bI18C1",
  "5901009bO4fI7fJ9bMEbLFfK053bI18C1A901039bO4fJ9fI7bMEbLFfK053bI18C2BG902009fI7fJ9bMEbLF",
  "fK053bO4bI18C3ABG903039fJ9fI7bMEbLFfK053bO4bI18C0900009bO4fJ9fI7bMEbLFfK053bI18C25A902",
  "019fJ9fI7bMEbLFfK053bO4bI18C15901009fJ9fI7bMEbLFfK053bO4bI18C15901053538CkCF030000453k",
  "CF8CkA91540100453kCF8CkA915401033538CkCF15301003538CkCF15301003538CkCF15301033A08C531B",
  "301005A08C53n0Bn3G155G1006A08C53n0Bn3GnI4156G1000cWuZmkuWkXxWZmWZvy+kWdkWWzyzyzyzuWWZi",
  "kuWWXsdkZikycuzujnxWXmWWWikuXmWgrgWWeXtdiWXWcyznWcyznWcyznWcyzmXWWWWyyZpsuXvuddjmWcWWW",
  "WWkkXvxiWyyZpsuWWWXWK0YWaWWWWWWWWWYWYaWWWWWaWWaWWWWWWWWWYWWWWWeWWWWWWWWWWWWWWWWYWXWeWW",
  "WWmXWWWWWeWWWWWeWWWWWWWWWWWWWWWWWWWWWWaWXWWWWWWWWWWWWWaWWWamYWWWWWWWWWWWWWYYeWWW00XWYY",
  "WWWWeWWWXWXYWWWWWYWWYmWWWWWWWWXaWWWWaqWWWWWWWWWWWWWWWXWWoaWWWWeWqWWWWaWWWWWbWWWWWWWWWW",
  "WWWWWWWWWWWWYYWWWWmWWWWWXWWWYYWYYeXWWWeWWWWWWmWWXXaXaY10YWenqaeYcmnWWWXWeaYWWZWWeiaiai",
  "aiWWWXbceWYWopcXbciYgiuaqvWWmWWWbceWmYWWWeWXspYWWmcwieWcwieWcwieWcwieYeWWWWkkXnoeWyyZZ",
  "amWYWWWWWddWuvaWkkXnoeWWWWW00Xy/xv////l///y/zv/////v//ul///////zyp////oZ//////////////",
  "/y/+hoWl//d+Z////p/////m//////////////////////vv+Z/+Z//yt/yd//vx/xxdzX//X//+h/+Z//yzpz",
  "nuL00000"]
@[expose] def ext_kissat_sort_reducibles : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reduce : armIsa.Hints := _decH #[
  "gO340413040D0D150D120H00000405020J04310H010007050004020J0413250215021J021J150J1502150D",
  "130803030D250203150J131C191115171A1404150D350505062002150D05000H200004050D1K1L1A1G1F15",
  "0J020616040D2731120D01040D26251J00010400050D273303050D12040416200205060405040404040404",
  "0605610C07050C040D2B3909040D1205162902040605050505052200061J00060402070909071J00060101",
  "0H0200060H0H0006040D00062M000612050H05051D053H0404000H050104000H050104000H050104000H05",
  "0105000H0404000D01050101010707060J12050H010400052005050505000505240D000H05050H00010405",
  "01221624301J05060000003404000506150J1502150J150J111C190015170A1303150D350505062402150D",
  "05040H240403050D2J0J0J1J021J120K0J0K1L0M0502051L0502051513030H05030H150205051405050302",
  "0NXA001K0010034N5OA3143010144NA35OB4154010044NA3B45O154010234NA35O35043030324N5O1P2010",
  "124N5O02000314N1K1010134N5OXLP1Q3010644NY6Q5OXLP040001AYL1YRAYJ9YHCYP7YF34NY6Q5OXLP14A",
  "0101BYL1YRAYJ9YHCYP7YF34NY6Q5OXLPZ240B000594NZRKZVAY6Q5Oa1GXLPZTLa3F1090104A4NZRKZVAY6",
  "Q5Oa1GXLPZTLa3Fa5510A010594NZRKZVAY6Q5Oa1GXLPZTLa3F1490100AaR4ZRK4NZVAY6Q5OZTLa3Fa1GXL",
  "P0A0005Bb31b444NZRKZVAY6Q5Oa1GXLPZTLa3F15B0100B4NZRKZVAY6Q5Oa1GXLPZTLa3FbM5b440B000264",
  "NY6Q5OZRKZTLXLP1M601009ZRK4NZVAY6Q5OZTLa3Fa1GXLP2M090201DcAMZRK4NZVAY6Q5OcFCZTLa3Fa1Gc",
  "E1cB0XLP15DXY0113FcG7cH5ZRKcB0cE1cAM4NZVAa1GY6Q5OcFCZTLa3FXLP14FYWG100FcAMZRK4NZVAY6Q5",
  "OcFCZTLa3Fa1GcE1cB0XLPd24cH50FXY0006EcAM4NZRKZVAa1GY6Q5OXLPdF5cFCZTLdO4a3FcE10Egu0003C",
  "ZRK4NZVAY6Q5OZTLa3Fa1GXLPdF5cAMcFC0CYm0000EcAM4NZRKZVAa1GY6Q5OXLPdF5cFCZTLdO4a3Fe310EY",
  "u00094XLP4NY6Q5O04000184NY6Q5OZRKZTLeLMXLPf03158010184NY6Q5OZRKZTLeLMXLPf0320580200B4N",
  "Y6Q5OZRKZTLeLMXLPf03fS0fR4fV50B000374NY6Q5OZRKZTLeLMXLP117010284NY6Q5Oh71ZRKZTLeLMXLP1",
  "58010524NY6Q1P2010034NY6QXLP0300023XLP4NY6Q0300049iK0iPAiJ9iHCiO7iF1XLP4NY6Q1390101AiK",
  "0iPAiJ9iHCiO7iF1XLP4NY6Qj030A000534NY6QXLP0300074k7K4Nk9Mk8L0400014k7K4Nk9MkEL0400013k",
  "7K4Nk9M13301024k7K4Nk9MkR3154010204023045j82035EM6B616d951XP51YO59D5G458454452351P5XW0",
  "N5l/////////++D16gWYWWWWWWWWmWXmWmuZWoggnWemmWdWWhsWeWWWWWWWaWWWWWWWWWWWWiWWWWWWWaWWWm",
  "YWWXmXWzmXneWWWcWYXxWWsWWWYzmWWargWWuWeiXmfgrgaaWWenXWWWXXeWWWWWWWWH0aWXWXWWgWWWWWeWaa",
  "aYWWWWWWWWaWmWWeWWmWWWWWWWWXWWWWWWWWWWaeWmYanYeaWWmmYWWWeaWWWWWWWWWXWmWWWWYWmWWWWWnaWW",
  "WaWYYYXWWWWWWWWWWWWeaWWeeWYWWWWnWW00YWYYYWWmWmWXWYoqWaWYYYXWYWWWaXYYWeWWamWemWXaWWWWeq",
  "WeWWWWWWWYaWfXYenaYeWefXaWWaYYeWaWWWWWWmeamWeXWeWeqWaeomWWYWXXXWmXWWWWmWWnYaaYXeaaWXWW",
  "YWemq00nWWWXWWWWWWWWWWpWWXYWWjWWWmYWWXiXWWWWYWaWWaWWWWWWWWiWWWWWeWmWYimWmWWXWYWWavWWYW",
  "WYWimWWWWWWWemWWWmWWWWWWWaWWWWWWWWWWWWWaWWW00dx/xxx/+/+/Zz/uud/n/vxxz/x///tzxx/d//o//k",
  "/Wut//mlkd/immmmnzpxt/jzxkztxl/ljzt/dtxxWzp/yZ/y+/lsXxdz/l/ct/nke///u/yzz+/z///++/+yht",
  "txyltt/rmdhXk+tV0000746789A2"]
@[expose] def ext_kissat_reduce : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_sort_reducibles", [i64, i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_compact", [i64], [i64]), 944),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_purge : armIsa.Hints := _decH #[
  "YK250215021J02150J111C191015171A1303150D350505062402150D05040H240403050D1C340D27030003",
  "010D293303030D1203162102030600030303031008030H12030H1J030H070404300004030H2J0J0J1J02C0",
  "0150010014N01000114N01000314N0100017O0UAM9KCS7I14N13701018O0UAM9KCS7I14NX5308000514N01",
  "000024NXUC152010154NXUCY15Y67Y2413581136Y80Y244NXUCY15Y67136X010064NXUCY15Y67Y24YP3068",
  "00914N010001020451a451XWXuWYWeWWWWuWmkuXmjWWiWacWuargrYWWX10aYWWWWWaWYWXXXWmWWWWWWWWe8",
  "0bbeYWWXaamoWWYXXaWYWYWXWWmmmeWmWWWeXea40auWWWWXWaWeWXceWmWWWaeWWWeWWWWWWWW00Z/nmlx//z",
  "ts+v/pxzzmkv/x/yl+k+/l+////lyltN000014"]
@[expose] def ext_kissat_reduce_purge : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_reducible_less,
    hint_kissat_reducible_sift, hint_kissat_sort_reducibles, hint_kissat_reduce,
    hint_kissat_reduce_purge]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 880),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_compact", [i64], [i64]), 944),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reduce
