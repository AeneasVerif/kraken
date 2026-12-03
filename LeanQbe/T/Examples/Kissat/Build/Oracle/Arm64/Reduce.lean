module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reduce

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X24))]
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
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 0 .w64), (.gpr (XRegOrSp.reg (XReg.X24)))]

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
  "fD2D1C100D0E0411080B021B040108023506242739093A0A02043407370605060534213707390902073709",
  "3906061204010802030215230D3506232739093B0B02033307370605060533243707390902073709390606",
  "1304080A0211040F0F0E04041G090B3H0H3I0B0B0H0H0H0I0I0H0G050I2H3J0J3H2J0J0J0H0H0J1I0I2H3J",
  "0J3H2J0J0J0H0H0J1I0H293I0I392I0I0I09090I1H05090K06393B0B392B0B0B09090B150506450575090K",
  "0D350D553505052H0H060B0D0G090622000D4B09050D19090G3B0B0B2H2G0G3G3B0B0B2H2G0G3G3B0B0B2H",
  "2G0G3B3909092G2B0B05090K06000D3B3909092G2B0B0506000D1L0F100400013141314131403005040K06",
  "443405061004000141414005040K164405063G35050505053404040402112A3707070707390909070K223B",
  "06X20000000338CA0530300003538CA01B301014KB53A08C341G403025KB53A08CRG15501028KB53XT5A08",
  "CY04Y31RG168Z010528CA01A2010138CA0Z3A0300003A08CZ3A33413030148CZ3AA0ZB1154010278CZ3AaD",
  "5A0aG3aJ4ZB1167XG1046bLFbMEbO453bI18C0600007bLFbME53bI1A08CbO415701007bLFbME53bI1A08Cb",
  "O415701034538CbMEbLF1A401006bO4bMEbLF53bI18C37A0603009fI7fJAbMEbLFfK053bO4bI18C0900009",
  "bO4fI7fJAbMEbLFfK053bI18C15901009bO4fI7fJAbMEbLFfK053bI18C19901039bO4fJAfI7bMEbLFfK053",
  "bI18C2BG902009fI7fJAbMEbLFfK053bO4bI18C39BG903039fJAfI7bMEbLFfK053bO4bI18C0900009bO4fJ",
  "AfI7bMEbLFfK053bI18C259902019fJAfI7bMEbLFfK053bO4bI18C15901009fJAfI7bMEbLFfK053bO4bI18",
  "C15901053538CkCF030000453kCF8CkAA1540100453kCF8CkAA15401033538CkCF15301003538CkCF15301",
  "003538CkCF15301033A08C531B301005A08C53n0Bn3G155G1006A08C53n0Bn3GnI4156G1005dM6O6O6O6X0",
  "6cWuZmkuWkXxWZmWZvy+WWdkWWzyzyzyyWWWZikuWWXsdkZikycuzujnuWXmWWWikuXmWgrgWWeXtdiWXWcyzn",
  "WcyznWcyzmWWyyWXWWWWyyZpsuXvuddjmWcWWWWWkkXvxiWyyZpsuWWWXWK0YWaWWWWWWWWWYWYaWWWWWaWWaW",
  "WWWWWWWWYWWWWWeWWWWWWWWWWWWWWWWYWXWeWWWWmXWWWWWeWWWWWeWWWWWWWWWWWWWWWWWWWWWWaWXWWWWWWW",
  "WWWWWWaWWWamYWWWWWWWWWWWWWYYeWWW00XWYYWWWWeWWWXWXYWWWWWYWWYmWWWWWWWWXaWWWWaqWWWWWWWWWW",
  "WWWWWXWWoaWWWWeWqWWWWaWWWWWbWWWWWWWWWWWWWWWWWWWWWWYYWWWWmWWWWWXWWWYYWYYeXWWWeWWWWWWmWW",
  "XXaXaY10YWenqaeYcmnWWWXWeaYWWZWWeiaiaiaiWWWXbceWYWopcXbciYgiuaqvWWmWWWbceWmYWWWeWXspYW",
  "WmcwieWcwieWcwieWcwieYeWWWWkkXnoeWyyZZamWYWWWWWddWuvaWkkXnoeWWWWW00Xy/xv////l///y/zv//",
  "///v//ul///////zyp////oZ///////////////y/+hoWl//d+Z////p/////m//////////////////////vv",
  "+Z/+Z//yt/yd//vx/xxdzX//X//+h/+Z//yzpznuL00000"]
@[expose] def ext_kissat_sort_reducibles : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reduce : armIsa.Hints := _decH #[
  "gR34041C040D0D150D120K00000405020L04310K010007040005020L041C250215021L021L150L1502150D",
  "140804040D250203150L17191A11151C1B1404150D350505062002150D05000K200004050D1M1N101G1H14",
  "0L020616010D2C37120D07010D1706241L1505040D213505050D120506240214062502160505051506241L",
  "16046C0A09050A040D2B3101040D1205062102110624021605050505052207061L07060402010909011L07",
  "060C0C0K0207060K0K0706040D07062O070612050K05051D053K0404000K050104000K050104000K050104",
  "000K050105000K0404000D01050101010707060L12050K010400052005050505000505240D000K05050K00",
  "01040501221624301L05060000003404000506150L1502150L150L111C190015170A1303150D3505050624",
  "02150D05040K240403050D2L0L0L1L021L120P0L0M1N0O0502051N0502051513030K05030K150205051405",
  "0503020QXB001M0010034Q5RAC143010144QAC5RB4154010044QACB45R154010234QAC5R34053030324Q5R",
  "1P2010124Q5R02000314Q1M1010134Q5RXLP1S3010644QY6S5RXLP040001AYL1YRBYJAYH9YPCYF74QY6S5R",
  "XLP14A0101BYL1YRBYJAYH9YPCYF74QY6S5RXLPZ240B00059ZRMZV04QY6S5Ra1GXLPZTNa3H1590104AZRMZ",
  "V04QY6S5Ra1GXLPZTNa3Ha5415A01059ZRM4QZV0Y6S5RZTNa3Ha1GXLP1590100AaR7ZRMZV04QY6S5Ra1GXL",
  "PZTNa3H15A1102AaR7ZRMZV04QY6S5Ra1GXLPZTNa3H15A1113AaR7ZRMZV04QY6S5Ra1GXLPZTNa3H14A1100",
  "AaR7ZRMZV04QY6S5Ra1GXLPZTNa3H15A110664QY6S5RZRMZTNXLP1O601009ZRM4QZV0Y6S5RZTNa3Ha1GXLP",
  "2O790201DcIOZRM4QZV0Y6S5RcNAZTNa3Ha1GcMCcJ7XLP15DXY0113EcIOZRM4QZV0Y6S5RcNAZTNa3Ha1GcM",
  "CcJ7XLPcP511EXY0100FZRMcJ7cMCcIO4QZV0cP5cO9a1GY6S5RcNAZTNa3HXLP14FYW4108EcIO4QZRMZV0a1",
  "GY6S5RXLPdT5cNAZTNe64a3HcMC0Egu0003CZRM4QZV0Y6S5RZTNa3Ha1GXLPdT5cIOcNA0CYm0000EcIO4QZR",
  "MZV0a1GY6S5RXLPdT5cNAZTNe64a3HeHC0EYu00094XLP4QY6S5R04000184QY6S5RZRMZTNf3OXLPfE315801",
  "0184QY6S5RZRMZTNf3OXLPfE320580200B4QY6S5RZRMZTNf3OXLPfE3gA0g94gD50B000374QY6S5RZRMZTNf",
  "3OXLP117010284QY6S5RhL1ZRMZTNf3OXLP158010524QY6S1P2010034QXLPY6S0300023XLP4QY6S0300049",
  "j20j7Aj19iVCj67iT1XLP4QY6S1390101Aj20j7Aj19iVCj67iT1XLP4QY6SjE30A000534QXLPY6S0300074k",
  "LM4QkNOkMN0400014kLM4QkNOkSN0400013kLM4QkNO13301024kLM4QkNOl9315401050202372304Y12240h",
  "L2043ZP2240EM6B616dG51Y951YO59D5G458454452351P5XW0N5l/////////++D16YmWmWWWWWWWaWWiWacW",
  "uaooqeYaaWXuWYzmYWWWWWWWXWWWWWWWWWWWWZWWWWWWWXWWWaWmWWuWiWmkuWuqXiWWXmWuXWzmWsWWWYzmWW",
  "argWWuWeiXmfgrgaaWWenXWWWXXeWWWWWWWWH0XWWeWeWYmWWWWYWXXXWmWWWWWWWXWaWWYWWaWWWWWWWWWeWW",
  "WWWWWWWXYWaWnaeoXWWaaWmWWaYWXWWWWWWWaXWWeaWYWWWWWWmWWWWWnaWWWaWYYYXWWWWWWWWWWWWeaWWeeW",
  "YWWWWnWW00mWmmmWaWaWWeWqrWXWWmmmeWmWWXWemmYWWXaWYaWWfWWWWYbWYWWWWWWWWnWYeeoafWoWYYefWW",
  "YXXWnaWYWWWYWmWaYYXYeWaXWeWeqWaeomWWYWXXXWmXWWWWmWWnYaaYXeaaWXWWYWemq00aeWWWeWWWWWWWWW",
  "auWWemWZeWWaWmWWhWeWWWWmXWWXWWWWWWWWZWWWWWYWeWaWXceWeWWaWaWmWeWYimWYWWYWimWWWWWWWemWWW",
  "mWWWWWWWaWWWWWWWWWWWWWaWWW00X+/+++//t/tu/l+cX/yl+k+/l+///z/k+/v//yt/xtucb//yZxn/xaaaaa",
  "li+z/xlkxtj+x/xxlj/vxyz+zmkv/+Xx+/ptvxzxWzpz/l/ct/nke///u/yzz+/z///++/+yhttxyltt/rmdhX",
  "k+tV00016256789"]
@[expose] def ext_kissat_reduce : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("kissat_sort_reducibles", [i64, i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_compact", [i64], [i64]), 928),
   (("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_reduce_purge : armIsa.Hints := _decH #[
  "YN250215021L02150L111C191015171A1303150D350505062402150D05040K240403050D1C350D27040104",
  "000D293404040D1204062002100624021604040404041008040K12040K1L040K070505300005040K2L0L0L",
  "1L02C00150010014Q01000114Q01000314Q0100017O0UAM9KCS7I14Q13701018O0UAM9KCS7I14QX5308000",
  "514Q01000024QXUC132010154QXUCY13Y67Y25145811354QXUCY13Y67Y25105810064QXUCY13Y67Y25Y811",
  "46810B14Q010001020231aD51mWyWXWaWWWWuWiWmkuXmjWWiWacWuargrYWWX10aYWXWWWWWaWYWXXXWmWWWW",
  "WWWWe80YoqXWWWoYefWWYXXWnaWYWYWXWWmmmeWmWWWeXea40YiWWWWWmYWeWaWXceWmWWWaeWWWeWWWWWWWW0",
  "0X/uudz//+xxli/vxyz+zmkv/x/yl+k+/l+////lyltN000012"]
@[expose] def ext_kissat_reduce_purge : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_reducible_less,
    hint_kissat_reducible_sift, hint_kissat_sort_reducibles, hint_kissat_reduce,
    hint_kissat_reduce_purge]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 144),
   (("kissat_search_propagate", [i64], [i64]), 864),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 64),
   (("f64u_log10_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_sparse_collect_impl", [i64], [i64]), 384),
   (("kissat_compact", [i64], [i64]), 928),
   (("kissat_tiers_init", [i64], []), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reduce
