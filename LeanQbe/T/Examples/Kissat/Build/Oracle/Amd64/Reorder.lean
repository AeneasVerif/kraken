module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rbp, Reg64.rbx, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15, Reg64.rdi,
  Reg64.r9, Reg64.r8, Reg64.rsi, Reg64.rcx, Reg64.rax]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rax),
  (.gpr Reg64.rbx), (.gpr Reg64.r13), (.gpr Reg64.r12), (.gpr Reg64.r14), (.gpr Reg64.rdi),
  (.gpr Reg64.rsi), (.gpr Reg64.r9), (.gpr Reg64.rbp), (.gpr Reg64.r8), (.gpr Reg64.r15),
  (.gpr Reg64.rdx), (.slot 0 .w64), (.gpr Reg64.rcx), (.flag CondCode.nz), (.flag CondCode.g),
  (.slot 5 .w64), (.slot 13 .w64), (.slot 9 .w64), (.slot 6 .w64), (.slot 12 .w64),
  (.slot 11 .w64), (.slot 8 .w64), (.slot 2 .w64), (.slot 7 .w64), (.slot 3 .w64),
  (.slot 4 .w64), (.slot 16 .w64), (.slot 1 .w64), (.slot 10 .w64), (.slot 14 .w64)]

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

@[expose] def hint_kissat_reorder_sift : x64Isa.Hints := _decH #[
  "XE30012213141506070158392A2B3C2D020E0E0E0E000E0E0E0A02070E0B0D09022A72060D00060D02090A",
  "2026080140000000300000005F4H5D36E6F367G503017F4H5D36E6FQ8NG29A7X020BH2300O231002320023",
  "30143402010431020204320203043302041220102202022130iWWlzmWWWjxjxWbfG0aWWWWWWWWWW00aWmWW",
  "WYWWWWWWWYWY50aWWYemWWWananWWW00Z/p+ua//xWXX////v/vH00056213456"]
@[expose] def ext_kissat_reorder_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reorder_impl : x64Isa.Hints := _decH #[
  "wE2E031G191C1A1A141B1B15171D14160H0102030G010301030103A30G0112120G020C0C4909100G010H2G",
  "0G02012I0009015G0G0203022I000G0903021101090G0G0H490902091039010G09090A00010A010G0G0G09",
  "09090G0G1A0H0G0G0G09090A090A090G090A0G0A010A09010G090G0A0G090G0G59010G09090A00010A010G",
  "0G0G0909090G0G1A0H0G0G0G09090A090A090G090A0G0A010A09010G090G0A0G090G0G2G020G09090G0C02",
  "6C0C0C021H0G0G01123H0G02090G0G0G010909010909010H134H203G0G33030H020C01030C323C10030302",
  "02095H200009010A090309000109010A0A0A0A0A0A0303190H0A0909030A030A030A090A09030901090A01",
  "090A0903090A090929010A090309000109010A0A0A0A0A0A0303190H0A0909030A030A030A090A09030901",
  "090A01090A0903090A09093029010C090A03000103010C0C0C090C0C0909130H090909030C030C03090A0C",
  "09030901090C01090C090A090C090949010C090A03000103010C0C0C090C0C0909130H090909030C030C03",
  "090A0C09030901090C01090C090A090C09092G0203020G0209020H391301110C030A09000109010C0C0C03",
  "0C0C0303190H0303030G090C090E030A09030C03010309010309030C030903033103090A0C00010C010303",
  "0309090903031C0H0303030G090C090E030A09030C03010309010309030C030903033G022H0H6H0302290G",
  "0302110G0H1301120406090G09010H5C3G232339230203030303000A030303020G0A09030A022G72030900",
  "0309020A0920290C010H0H0H0H1C0G290012040603025A3G2323392302030303030008030303020G080903",
  "08022G72030900030302080320290G010101010H01020G09010C010G010A010A0G010G0G010GEG09011200",
  "59092H3C2C022C2G0C300A04022G0G4G0G210A0ADG160H6H0302290G0302110G0H130G03010H5E3C172G39",
  "150200020D080808000D080C08020D0G0C0549022G620002080C00080C02090G202G03010H0H1D0E29025E",
  "3A17283C150200020G0G0G0G000G0G0A0G0203080A054C022G620002070A000708020C0G202G030101013H",
  "132D0D291E0103090C0E00010E010303030909090A0A1E0H090E0E090A050A050E0C090E0A0E010E09010E",
  "090E0C0E090E033E0105070C2G0G11023H130H19093E0E11310G4H1G2H33XN001300100JX16V46E6F7JDKH",
  "AHL9MBNJOFP484QLRNBR7P5TD13J0100JX16V46E6F7JDKHAHL9MBNJOFP484QLRNBR7P5TD13J0108GBNJODK",
  "FP6E6F7JV4X16LR484QNBR7P5TD0G0000JBNJODKFP6E6F7JV4X16LR484QNBR7P5TDHAHL9M13J0102JBNJOD",
  "KFP6E6F7JV4X16LR484QNBR7P5TDHL9MXS30J0002MV4X167JY1CDKHL9MXS3484QY7SBNJOFP6E6FLRNBR7P5",
  "TDY6S19MYWWW0100MBNJODKFP6E6F7JV4X16LR484QNBR7P5TDHL9MXSTY6SY7SY1C293MmWW020AMV4ZGUX16",
  "7JY1CDKHL9MXS3484QY7SBNJOFP6E6FLRNBR7P5TD1GM0101NV4ZGUX167JY1CDKHL9MXS3484QY7SBNJOFP6E",
  "6FLRNBR7P5TDZIG0N000DNd7Cd7Vd897JDKHAHL9MXS3BNJOFP6E6F484QV4X16LRNBR7P5TD1GN0100MBNJOD",
  "KFP6E6F7JV4X16LR484QNBR7P5TDHAHL9MXS3dRGd890M0005CX16V46E6F484QNBFPR7P5TDDK0C0000GBNJO",
  "DKFP6E6F7JV4X16LR484QNBR7P5TD19G0101HBNJODKFP6E6F7JV4X16LR484QNBR7P5TDeF90H0005KBNJODK",
  "FP6E6F7JeF9f7TV4eGLX16f8X0LR484QNBR7P5TD1GK0102LBNJODKFP6E6F7JeF9f7TV4eGLX16f8X0LR484Q",
  "NBR7P5TDfDG0L0004NBNJODKFP6E6F7JeFMf7TV4eGLX16f8X0LR484QNBR7P5TDfDGfNX1fGC0NcWWW000IB6",
  "E6FNBFPV4484QR7P5TDDK0B0000CX16V46E6F484QNBFPR7P5TDDK1GC0101CX16V46F484QNBFPR7P5TDDKmL",
  "V13C01099484QR7P5TD6E6FNBDK1G90100B6E6FNBF9FP484QR7P5TDDK2G3B02049TDR7P54QqKX16E6FNBDK",
  "090001BqKGqKX1TDR7P5484Q6E6FNBDK0B0000BqKGqKX1484QR7P5TD6E6FNBDK1SB0103FqPSqKGqKX1484Q",
  "R7P5TD6E6FNBDKqU6qVJqT439CAF0302HqPSqKGqKX1484QR7P5TD6E6FNBDKqU6qVJqT4r9Cr6T2A9HXWW020",
  "79TDR7P54QqKX16E6FNBDK1390102EtCCTDR7P54QqKX16E6FNBDKtL6tM3tMTtK439G8E0301FtCCTDR7P54Q",
  "qKX16E6FNBDKtL6tMTtK4tTAtQS283FeW0206BTDR7P5484QqK3qKX16E6FNBDK1GB0100BTDR7P5484QqK3qK",
  "X16E6FNBDK1GB010C7qK3qKX1NB6E6F484Q2A470200ANBqKX16E6F484QDKTDR7P53A4GA0300FNBqK3qKX16",
  "E6F484Qx64xB9x5ADKTDx7GR7P51CF0101FNBqK3qKX1P56E6F484Qx64xB9x5ADKTDx7GR71CF01024qK3qKX",
  "1484Q2A4402015NBz36V4484Q1G5010096E6FNBF9FPz36V4484Q2G3902045zKG4Qz36V4NB0500015zKS4Qz",
  "36V4NB0500005zKSNBz36V44Q1V501016zPVzKSNBz36V44Q3F3A603029zPVzKSNBz36V44Q+3E+0AzUF437C",
  "59Y04028zPVzKSNBz36V44Q+3E+0A29G8Y02075zKS4Qz36V4NB1G501006XW9DzKS4Qz36V4NB3F39603019X",
  "W9DzKS4Qz36V4NBXWKEXWH9XWFF438A59Y04028XW9DzKS4Qz36V4NBXWKEXWH92CG8Y02076V4z36NBzKS484",
  "Q1G601019XYUVV4z36NBzKSXZ2DXZ1D484Q139Y01037XYUV484Qz36V4NBzKS070004BXYUV484Qz36V4NBzK",
  "SXaS7XZ2DXZ1DXaR51GBm0110EXYUVV4z36NBzKSXaS7XZ2DXZ1DXaR5XaTCXbA3XbAF484Q1GEa011eI02327",
  "12300923880239842371723B2383D93CA36B35CY2433A2A6F234C222AD6234CB22C43228D722C4122C4A23",
  "GB423EA343AB2BE623FA022BG1228G023EA0228EA23HA223IB823EA2228H043J828E063IA2BJ2AH0228I12",
  "3JBD22AF022BA022AF022BA0431934C040BC2CF0A2912C42722002BA0431934C040BC2CF0A2912C4272200",
  "2BA323FA022BG1228G023EA0228EA23HA223IB823EA2228H043J828E063IA2BJ2AH0228I123JBD22AF022B",
  "A022AF022BA0431934C040BC2CF0A2912C42722002BA0431934C040BC2CF0A2912C42722002BA7231AA43A",
  "9281B228912289O228952289B22B84229D5228B4239C7229C943A934C422C78236A122A662288122A62228",
  "D023EA022A6222C9423FAA23H8223GC923FC122CG043IC2CF063H82AI28G022CH023IAE22C9122C91431B3",
  "39022B9082002722B12930431B339022B9082002722B1293022C9423FAA23H8223GC923FC122CG043IC2CF",
  "063H82AI28G022CH023IAE22C9122C91431B339022B9082002722B12930431B339022B9082002722B12935",
  "22CEG2339B233C243FC2C30229FG22CE022A6022CE022A60231B022BE082002A62722B10231B022BE08200",
  "2A62722B1222CEG2339B233C243FC2C30229FG22CE022A6022CE022A60231B022BE082002A62722B10231B",
  "022BE082002A62722B1U431B34C040AC2C4F2339X022720227212272122720431B33A0409C2A3H233CU227",
  "2022721227212272022B112200X123EB5233B022C39235A1233C723F9622C52436C2CF3239A2631C348285",
  "022860637C28F2C40438C281023AC063BC2872C6163CC2882C4022CA043AC2CB083BC3882CC286142BF288",
  "0636B2812BA022BB022B7043882B9D431A2A5022C6022A80437A2A1022A60636C2A72C8022C1022C6422C4",
  "J233C3233CB22725234C823CB5435C2CC3237A2631C337274022750636C27C2C30438C2710239C063AC276",
  "2C5163BC2782C3022C90439C2CA083AC3872CB275142BC2780635B2712B9022BA022B6043872B7D431A2A4",
  "022C5022A80436A2A1022A50635C2A62C8022A1022A5422B3N227222272222724227232272322724227242",
  "2724227202272Y4229DXK227202200P233B5231B022C11231C2230BU234702357243672740434727502276",
  "222C4422B0X6230BI41C030CQ231B0234B0235B1436B2B10431B2B40434B2B5022B61225102254422B0X62",
  "30BC233B12272B231CXI227212272Q230C2aE51c951XiWXmXsdayWpmpWWWWWWWWeWWWYvmkWWZWWWX/iWWWW",
  "WtjkuXmWWZWWWX/iWWWWWtjkuWWWWZWdmegvgqqWqzWXunmnuvmWYrgrguWWWWWWWWWWXmWX/sWWWXtjtiWaZW",
  "WWWWuWW/xWWWWxsxsWWYWWWZWdmcWWWWWWWXWWWWWWWWWWWmWWWWsWWWWWWWWWWWWmWWWcWWWWWWWaWWWXoWWW",
  "WWWWaWWWWWWWWWWWaWWWWXn+WWsZmWWyyilWWWWWWdWWaZ+WWWWWWWWWXWWWWkWWWWWWWaWWWXvWkWWWWiWdWX",
  "mXmWfyWWWgrguWWWWbgrgr90mWWeWWWWWWWWWWWWWWWWWWWWWWWWeoWWWWmWXWWWWmWWWWWWeoWWWWmWXWWWWm",
  "WWWXaWWaWaWWWWWWWWWWWXWWWaWYWXWWWWWWWWWWWWWWYafWWWWWWmWWWWWWWWWWWnYamWWWWWeWWWWWWWfWWW",
  "WaWaWWWeWWWWWWWWWWWWWWWWWWWWWWWWWmnXWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWYWWXYeWXXWWWWWWWmeWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWYYWWmWWWWWanWWXaWWWWWXYYfWWWW",
  "W00eWWaWeeWYabWXWWWWWWWWWfeWWWmafWaWWgWWmWWWgWWWWmWafWaWWgWWmWWWgWWWWoWnYWYeXWWWWWWYWW",
  "WmWWYWXWYnWWWWWWmmmnYYfXYamYWWWWeWWWWWWWefWWenYeXWWWWaWWWWWWWamamnYWYeXeaWWWWWWWWXbWWW",
  "WWWWWWWomYWaeemmWWWWWWWWWomWWWWWWWWWWaqWaWWWWWWWWWaqWWWWWWWWWWaqWoYWanWaWnaWWmmXXWmeWe",
  "aafWWmXWWWWWWWWWXbWWWWWWWWWWWaqWYYWaXXWmfWXYXeYemWeoaWWWWmnXamWWWW00uWpXWjWWmXWWWWWmWW",
  "cWWWWWmWWWXWWWWXaWWWWWXaYeWmWWXWWWWXaWWWWWXaYeWWWWXWWmWWWWWWWWiWWeWmWuWmWmWWWWWWWWWWWW",
  "WWWWmWWfYWWWWoaoaWWXWWWWWeWWanWWWWfYfYWWWWWWXWWmWWWWWYWWWuWWWWWWXWWWiWWWWWWWWeWWWWXWWW",
  "iWWWYWWWWeWWZWWWWmWWWWeWWZWWWWWWWWeWWZWWWWWWaWWYWWeWieWXWWWWWmXWWWfoWWWWWWYWWWuWWWcWWW",
  "WeWWZWWWWuXcXWWaWWZWWWWmaWvWWYWWWWWWWWWWWWW00//l//t/ll/xtn/z//xa//j//bkl/+/ta/tWpZ/++W",
  "YZZ///+//ti/tWpZ/++WYZZ///+v+zv/vlz//////x//+p//v/z/wy//////llYivvbyxolxWp//iWad////la",
  "Zlcjxdzmf//sWYZ////slokzv/vlzlp//ip/zt/yrv//sf/+x/+gyx/tdYkl//sf/+x/+gy///zol/s//otdt/",
  "/zol/s//otd//zol/s//otcxx/oz/t+jt/++/zz+/kllttiZ+ly///ip/zt/yrv///zol/s//otdxx/tbym/b/",
  "zZzlxc//Yxp////Yiyo/////V000L6213456"]
@[expose] def ext_kissat_reorder_impl : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

@[expose] def hint_kissat_reorder : x64Isa.Hints := _decH #["14H1001300100030004000dN00000"]
@[expose] def ext_kissat_reorder : List (SigEntry × Nat) :=
  [(("kissat_reorder_impl", [i64], [i64]), 320)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_reorder_sift, hint_kissat_reorder_impl,
    hint_kissat_reorder]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_rescale_scores_impl", [i64], []), 96)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
