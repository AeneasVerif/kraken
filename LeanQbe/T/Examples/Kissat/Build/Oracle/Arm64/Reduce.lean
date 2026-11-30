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
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X14))),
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
  "f92D1C100D0E0411080B021B040108023506242739093A0A02043407370605060534213707390902073709",
  "3906061204010802030215230D3506232739093B0B02033307370605060533243707390902073709390606",
  "1304080A0211040F0F0E04040G023A3B0B3A2B0B0B0A0A0B1A0B2A3H0H3A2H0H0H0A0A0H1B0B2A3H0H3A2H",
  "0H0H0A0A0H1B0B2A3H0H3A2H0H0H0A0A0H1B050A0G063A3B0B3A2B0B0B0A0A0B1A05060I0J4505750A0G0D",
  "350D553505052K0K060B0D0H0A0622000D4B0A050D000D3B3A0A0A2H2B0B3B3A0A0A2H2B0B3B3A0A0A2H2B",
  "0B3B3A0A0A2H2B0B050A0G06000D3B3A0A0A2H2B0B0506000D1L0F0G02443444344434443405040G064434",
  "05060G4444444405040G164405063H35050505053404040402112A3707070707390909070G223B06X20000",
  "000338CA0530300003538CA01B301014KB53A08C341H403025KB53A08CRH15501028KB53XT5A08CY04Y31R",
  "H168Z010528CA01A2010138CA0Z3A0300003A08CZ3A33413030148CZ3AA0ZB1154010278CZ3AaD5A0aG3aJ",
  "4ZB1167XG1046bLFbMEbO453bI18C0600007bLFbME53bI1A08CbO415701007bLFbME53bI1A08CbO4157010",
  "54538CbMEbLF19401008bO453bMEbLFbI1fLJfKI8C379080300BfM7fN953bMEbLFfO0bO4bI1fLJfKI8C0B0",
  "000BbO4fM7fN953bMEbLFfO0bI1fLJfKI8C15B0100BbO4fM7fN953bMEbLFfO0bI1fLJfKI8C1AB0103BfN9f",
  "M753bMEbLFfO0fLJfKIbO4bI18C2BHB0200BfM7fN953bMEbLFfO0bO4bI1fLJfKI8C3ABHB0303BfN9fM753b",
  "MEbLFfO0bO4bI18CfLJfKI0B0000BfN9fM753bMEbLFfO0fLJfKIbO4bI18C25AB0201BfN9fM753bMEbLFfO0",
  "bO4bI18CfLJfKI15B0100BfN9fM753bMEbLFfO0bO4bI18CfLJfKI15B01083538CkIF030000453kIF8CkG91",
  "540100453kIF8CkG915401053538CkIF15301003538CkIF15301003538CkIF15301043A08C531B301005A0",
  "8C53n9BnCH155G1006A08C53n9BnCHnR4156G1000cWuZmkuWkXxWZmWZvy+kWWzuWZtptptptWWWWcuzmWWZi",
  "kycuzujnxmxZsWWWiWWWZZsWiWYrgmWWmZkkuWYWjvxYWjvxYWjvxYWjvxWWXWWWWyyZpsuXvuddjmWcWWWWWk",
  "kXvxiWyyZpsuWWWXWK0YWaWWWWWWWWWYWYaWWWWWWmWWmWWWWWWWWWWaWWWWWmWWWWWWWWWWWWWWWWYWmWeYWW",
  "WWaWeWWWWWmWWWWWmWWWWWWWWWWWWWWWWWWWWWWWaWXWWWWWWWWWWWWWaWWWamYWWWWWWWWWWWWWYYeWWW00XW",
  "YYWWWWeWWWXWXYWWWWWaeWWgWWWWWWWWXeYeWWWWfeWWWWWWWWWWWWWWWXWeWanWWWWYWbWWWWWeWWWWWgWWWW",
  "WWWWWWWWWWWWWWWWXeWYYWWWWmWWWWWXWWWYYWYYeXWWWeWWWWWWmWWXXaXaY10YWenqaeYcmnWWWXWeaYWWWi",
  "WXXmnmnmnmWWWWYgimWaXbciYgiuaqvmffoWWWaWWWXfoWaWmWWYWWZjcaWXWjqumWjqumWjqumWjqumWYeWWW",
  "WkkXnoeWyyZZamWYWWWWWddWuvaWkkXnoeWWWWW00Xy/xv////l///y/zv/////td//X////////yhvd////ad",
  "///////////////y/d/oymZ//v/m////td/////X////////////////////yl/vv+Z/+Z//yt/yd//vx/xxdz",
  "X//X//+h/+Z//yzpznuL00000"]
@[expose] def ext_kissat_sort_reducibles : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reduce : armIsa.Hints := _decH #[
  "gO340413040D0D150D120G00000405020L04310G010007050004020L0413250215021L021L150L1502150D",
  "130803030D250203150L131C191115171A1404150D350505062002150D05000G200004050D1M1N1A1H1F15",
  "0L020616040D2731120D01040D26251L00010400050D273303050D12040416200205060405040404040404",
  "0605610C07050C040D2B3909040D1205162902040605050505052200061L00060402070909071L00060101",
  "0G0200060G0G0006040D00062O000612050G05051D053G0404000G050104000G050104000G050104000G05",
  "0105000G0404000D01050101010707060L12050G010400052005050505000505240D000G05050G00010405",
  "01221624301L05060000003404000506150L1502150L150L111C190015170A1303150D350505062402150D",
  "05040G240403050D2L0L0L1L021L120M0L0M1N0O0502051N0502051513030G05030G150205051405050302",
  "0PXA001M0010034P5QA3143010144PA35QB4154010044PA3B45Q154010234PA35Q35043030324P5Q1R2010",
  "124P5Q02000314P1M1010134P5QXLR1S3010644PY6S5QXLR040001AYL1YRAYJ9YHCYP7YF34PY6S5QXLR14A",
  "0101BYL1YRAYJ9YHCYP7YF34PY6S5QXLRZ240B000594PZRMZVAY6S5Qa1HXLRZTNa3F1090104A4PZRMZVAY6",
  "S5Qa1HXLRZTNa3Fa5510A010594PZRMZVAY6S5Qa1HXLRZTNa3F1490100AaR4ZRM4PZVAY6S5QZTNa3Fa1HXL",
  "R0A0005Bb31b444PZRMZVAY6S5Qa1HXLRZTNa3F15B0100B4PZRMZVAY6S5Qa1HXLRZTNa3FbM5b440B000264",
  "PY6S5QZRMZTNXLR1O601009ZRM4PZVAY6S5QZTNa3Fa1HXLR2O090201DcAOZRM4PZVAY6S5QcFCZTNa3Fa1Hc",
  "E1cB0XLR15DXY0113FcG7cH5ZRMcB0cE1cAO4PZVAa1HY6S5QcFCZTNa3FXLR14FYWG100FcAOZRM4PZVAY6S5",
  "QcFCZTNa3Fa1HcE1cB0XLRd24cH50FXY0006EcAO4PZRMZVAa1HY6S5QXLRdF5cFCZTNdO4a3FcE10Egu0003C",
  "ZRM4PZVAY6S5QZTNa3Fa1HXLRdF5cAOcFC0CYm0000EcAO4PZRMZVAa1HY6S5QXLRdF5cFCZTNdO4a3Fe310EY",
  "u00094XLR4PY6S5Q04000184PY6S5QZRMZTNeLOXLRf03158010184PY6S5QZRMZTNeLOXLRf0320580200B4P",
  "Y6S5QZRMZTNeLOXLRf03fS0fR4fV50B000374PY6S5QZRMZTNeLOXLR117010284PY6S5Qh71ZRMZTNeLOXLR1",
  "58010524PY6S1R2010034PY6SXLR0300023XLR4PY6S0300049iK0iPAiJ9iHCiO7iF1XLR4PY6S1390101AiK",
  "0iPAiJ9iHCiO7iF1XLR4PY6Sj030A000534PY6SXLR0300074k7M4Pk9Ok8N0400014k7M4Pk9OkEN0400013k",
  "7M4Pk9O13301024k7M4Pk9OkR3154010204023045j82035EM6B616d951XP51YO59D5G458454452351P5XW0",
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
  "YK250215021L02150L111C191015171A1303150D350505062402150D05040G240403050D1C340D27030003",
  "010D293303030D1203162102030600030303031008030G12030G1L030G070404300004030G2L0L0L1L02C0",
  "0150010014P01000114P01000314P0100017O0UAM9KCS7I14P13701018O0UAM9KCS7I14PX5308000514P01",
  "000024PXUC152010154PXUCY15Y67Y2413581136Y80Y244PXUCY15Y67136X010064PXUCY15Y67Y24YP3068",
  "00914P010001020451a451XWXuWYWeWWWWuWmkuXmjWWiWacWuargrYWWX10aYWWWWWaWYWXXXWmWWWWWWWWe8",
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
