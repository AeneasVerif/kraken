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
  "wF2E031G191C1A1A141B1B15171D14160H0102030G010301030103A30G0112120G020C0C4909100G010H2G",
  "0G02012I0009015G0G0203022I000G0903021101090G0G0H490902091039010G09090A00010A010G0G0G09",
  "09090G0G1A0H0G0G0G09090A090A090G090A0G0A010A09010G090G0A0G090G0G59010G09090A00010A010G",
  "0G0G0909090G0G1A0H0G0G0G09090A090A090G090A0G0A010A09010G090G0A0G090G0G2G02090G0G090C02",
  "6C0C0C021H0G0G01023H2C3H120G0G0G0G010G0G010G0G010H134H203G0G33030H020C01030C323C100303",
  "0202095H200009010A090309000109010A0A0A0A0A0A0303190H0A0909030A030A030A090A09030901090A",
  "01090A0903090A090929010A090309000109010A0A0A0A0A0A0303190H0A0909030A030A030A090A090309",
  "01090A01090A0903090A09093029010C090A03000103010C0C0C090C0C0909130H090909030C030C03090A",
  "0C09030901090C01090C090A090C090949010C090A03000103010C0C0C090C0C0909130H090909030C030C",
  "03090A0C09030901090C01090C090A090C09092G0203020G0209020H391301110C030A09000109010C0C0C",
  "030C0C0303190H0303030G090C090E030A09030C03010309010309030C030903033103090A0C00010C0103",
  "030309090903031C0H0303030G090C090E030A09030C03010309010309030C030903033G022H0H6H030229",
  "0G0302110G0H1301120406090G09010H5C3G232339230203030303000A030303020G0A09030A022G720309",
  "000309020A0920290C010H0H0H0H1C0G290012040603025A3G2323392302030303030008030303020G0809",
  "0308022G72030900030302080320290G010101010H01020G09010C010G010A010A0G010G0G010GEG090112",
  "0059092H3C2C022C2G0C300A04022G0G4G0G210A0ADG160H6H0302290G0302110G0H130G03010H5E3C172G",
  "39150200020D080808000D080C08020D0G0C0549022G620002080C00080C02090G202G03010H0H1D0E2902",
  "5E3A17283C150200020G0G0G0G000G0G0A0G0203080A054C022G620002070A000708020C0G202G03010101",
  "3H132D0D291E0103090C0E00010E010303030909090A0A1E0H090E0E090A050A050E0C090E0A0E010E0901",
  "0E090E0C0E090E033E0105070C2G0G11023H130H19093E0E11310G4H1G2H33XN001300100JX16V46E6F7JD",
  "KHAHL9MBNJOFP484QLRNBR7P5TD13J0100JX16V46E6F7JDKHAHL9MBNJOFP484QLRNBR7P5TD13J0108GBNJO",
  "DKFP6E6F7JV4X16LR484QNBR7P5TD0G0000JBNJODKFP6E6F7JV4X16LR484QNBR7P5TDHAHL9M13J0102JBNJ",
  "ODKFP6E6F7JV4X16LR484QNBR7P5TDHL9MXS30J0002MV4X167JY1CDKHL9MXS3484QY7SBNJOFP6E6FLRNBR7",
  "P5TDY6S19MYWWW0100MBNJODKFP6E6F7JV4X16LR484QNBR7P5TDHL9MXSTY6SY7SY1C293MmWW020AMV4ZGUX",
  "167JY1CDKHL9MXS3484QY7SBNJOFP6E6FLRNBR7P5TD1GM0101NV4ZGUX167JY1CDKHL9MXS3484QY7SBNJOFP",
  "6E6FLRNBR7P5TDZIG0N000DKBNJODKFP6E6F7JV4X16LR484QNBR7P5TDHL9MXS3d8G19K0100N7JDKHAHL9MX",
  "S3d8Gd7Cd7VBNJOFP6E6F484QV4X16LRNBR7P5TD19N0107CX16V46E6F484QNBFPR7P5TDDK0C0000GBNJODK",
  "FP6E6F7JV4X16LR484QNBR7P5TD19G0101HBNJODKFP6E6F7JV4X16LR484QNBR7P5TDeL90H0005KBNJODKFP",
  "6E6F7JeL9fDTV4eMLX16fEX0LR484QNBR7P5TD1GK0102LBNJODKFP6E6F7JeL9fDTV4eMLX16fEX0LR484QNB",
  "R7P5TDfJG0L0004NBNJODKFP6E6F7JeLMfDTV4eMLX16fEX0LR484QNBR7P5TDfJGfTX1fMC0NcWWW000IB6E6",
  "FNBFPV4484QR7P5TDDK0B0000CX16V46E6F484QNBFPR7P5TDDK1GC0101CX16V46F484QNBFPR7P5TDDKmRV1",
  "3C01099484QR7P5TD6E6FNBDK1G90100B6E6FNBF9FP484QR7P5TDDK2G3B02049TDR7P54QqQX16E6FNBDK09",
  "0001BqQGqQX1TDR7P5484Q6E6FNBDK0B0000BqQGqQX1484QR7P5TD6E6FNBDK1SB0103FqVSqQGqQX1484QR7",
  "P5TD6E6FNBDKr46r5Jr3439CAF0302HqVSqQGqQX1484QR7P5TD6E6FNBDKr46r5Jr34rFCrCT2A9HXWW02079",
  "TDR7P54QqQX16E6FNBDK1390102EtICTDR7P54QqQX16E6FNBDKtR6tS3tSTtQ439G8E0301FtICTDR7P54QqQ",
  "X16E6FNBDKtR6tSTtQ4u3Au0S283FeW0206BTDR7P5484QqQ3qQX16E6FNBDK1GB0100BTDR7P5484QqQ3qQX1",
  "6E6FNBDK1GB010C7qQ3qQX1NB6E6F484Q2A470200ANBqQX16E6F484QDKTDR7P53A4GA0300FNBqQ3qQX16E6",
  "F484QxC4xH9xBADKTDxDGR7P51CF0101FNBqQ3qQX1P56E6F484QxC4xH9xBADKTDxDGR71CF01024qQ3qQX14",
  "84Q2A4402015NBz96V4484Q1G5010096E6FNBF9FPz96V4484Q2G3902045zQG4Qz96V4NB0500015zQS4Qz96",
  "V4NB0500005zQSNBz96V44Q1V501016zVVzQSNBz96V44Q3F3A603029zVVzQSNBz96V44Q+9E+6A+4F437C59",
  "Y04028zVVzQSNBz96V44Q+9E+6A29G8Y02075zQS4Qz96V4NB1G501006XWFDzQS4Qz96V4NB3F39603019XWF",
  "DzQS4Qz96V4NBXWQEXWN9XWLF438A59Y04028XWFDzQS4Qz96V4NBXWQEXWN92CG8Y02076V4z96NBzQS484Q1",
  "G601019XZ4VV4z96NBzQSXZ8DXZ7D484Q139Y01037XZ4V484Qz96V4NBzQS070004BXZ4V484Qz96V4NBzQSX",
  "b27XZ8DXZ7DXb151GBm0110EXZ4VV4z96NBzQSXb27XZ8DXZ7DXb15Xb3CXbG3XbGF484Q1GEa011eK0232712",
  "300923880239842371723B2383D93CA36B35CY2433A2A6F234C222AD6234CB22C43228D722C4122C4A23GB",
  "423EA343AB2BE623FA022BG1228G023EA0228EA23HA223IB823EA2228H043J828E063IA2BJ2AH0228I123J",
  "BD22AF022BA022AF022BA0431934C040BC2CF0A2912C42722002BA0431934C040BC2CF0A2912C42722002B",
  "A323FA022BG1228G023EA0228EA23HA223IB823EA2228H043J828E063IA2BJ2AH0228I123JBD22AF022BA0",
  "22AF022BA0431934C040BC2CF0A2912C42722002BA0431934C040BC2CF0A2912C42722002BA7231BA43A92",
  "81B2289A228972291A22895228952289B22B84229D5228B4239C7229C943A934C422C78236A122A6622881",
  "22A62228D023EA022A6222C9423FAA23H8223GC923FC122CG043IC2CF063H82AI28G022CH023IAE22C9122",
  "C91431B339022B9082002722B12930431B339022B9082002722B1293022C9423FAA23H8223GC923FC122CG",
  "043IC2CF063H82AI28G022CH023IAE22C9122C91431B339022B9082002722B12930431B339022B90820027",
  "22B1293522CEG2339B233C243FC2C30229FG22CE022A6022CE022A60231B022BE082002A62722B10231B02",
  "2BE082002A62722B1222CEG2339B233C243FC2C30229FG22CE022A6022CE022A60231B022BE082002A6272",
  "2B10231B022BE082002A62722B1U431B34C040AC2C4F2339X022720227212272122720431B33A0409C2A3H",
  "233CU2272022721227212272022B112200X123EB5233B022C39235A1233C723F9622C52436C2CF3239A263",
  "1C348285022860637C28F2C40438C281023AC063BC2872C6163CC2882C4022CA043AC2CB083BC3882CC286",
  "142BF2880636B2812BA022BB022B7043882B9D431A2A5022C6022A80437A2A1022A60636C2A72C8022C102",
  "2C6422C4J233C3233CB22725234C823CB5435C2CC3237A2631C337274022750636C27C2C30438C2710239C",
  "063AC2762C5163BC2782C3022C90439C2CA083AC3872CB275142BC2780635B2712B9022BA022B6043872B7",
  "D431A2A4022C5022A80436A2A1022A50635C2A62C8022A1022A5422B3N2272222722227242272322723227",
  "242272422724227202272Y4229DXK227202200P233B5231B022C11231C2230BU2347023572436727404347",
  "27502276222C4422B0X6230BI41C030CQ231B0234B0235B1436B2B10431B2B40434B2B5022B61225102254",
  "422B0X6230BC233B12272B231CXI227212272Q230C2aE51cI51sWWuWxZokWfufmWWWWWWWaWWWXiudWWXmWW",
  "W/sWWWWWhstiWuWWXmWWW/sWWWWWhstiWWWWXmZuabirggWgkmWyeueyiuWXgrgriWWWWWWWWWWWuWW/xWWWWx",
  "sxsWYXmWWWWiWWlzmWWWjxjxWWXWWWXmZuZWWWWWWWWmWWWWWWWWWWeWWWWhWWWWWWWWWWWWeWWWZWWWWWWWYW",
  "WWWvWWWWWWWYWWWWWWWWWWWYWWWWWu/WWhXuWWkkcdmWWWWWdYZmWaZ+WWWWWWWWWXWWWWkWWWWWWWaWWWXvWk",
  "WWWWiWdWXmXmWfyWWWgrguWWWWbgrgr90eWWaWWWWWWWWWWWWWWWWWWWWWWWWafWWWWeWWmWWWeWWWWWWafWWW",
  "WeWWmWWWeWWWWoWWYWYWWWWWWWWWWWWmWWYWXWWmWWWWWWWWWWWWWXYamWWWWWeWWWWWWWWWWWenYeWWWWWaWW",
  "WWWWWamWWWYWYWWWaWWWWWWWWWWWWWWWWWWWWWWWWWeemmWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWXWWWnaWWmmWWWWWWmeWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWYYWWmWWWWWanWWXaWW",
  "WWWXYYfWWWWW00aWWYWaaWXYYmWmWWWWWWWWaqWWWeYamYWWbWWeWWWbWWWWeWYamYWWbWWeWWWbWWWWfWenWX",
  "aWmWWWWWXWWWeWWXWWmXemWWWWWeeeenXamnYeXWWWWaWWWWWWWaamWaenaWmWWWYWWWWWWWYeYeenWXaWqYWW",
  "WWWWWWWomWWWWWWWWWfeXWYaaeeWWWWWWWWWfeWWWWWWWWWWYgWYWWWWWWWWWYgWWWWWWWWWWYgWfXWYemYWeo",
  "WWeeWmmeaWeaaYafWWmXWWWWWWWWWXbWWWWWWWWWWWaqWYYWaXXWmfWXYXeYemWeoaWWWWmnXamWWWW00iWfmm",
  "cmWeWmWWWWeWWZWWWWWeWWWWmWWWWoWWWWWWoXaWeWWWmWWWWoWWWWWWoXaWWWWWmWeWWWWWWWWcWWaWeWiWeW",
  "eWWWWWWWWWWWWWWWWeWWanWWWWfYfYWWWmWWWWaWWYemWWWananWWWWWWWmWeWWWWWXWWWiWWWWWWWmWWcWWWW",
  "WWWWaWWWWWmWWcWWWXWWWWaWWXmWWWeWWWWaWWXmWWWWWWWaWWXmWWWWWYWWXWWaWcaWWmWWWWeXWWmWWfoWWW",
  "WWWYWWWuWWWcWWWWeWWZWWWWuXcXWWaWWZWWWWmaWvWWYWWWWWWWWWWWWW00l/t//x/tt/zxu/+//zol/s//ot",
  "d//lxolxmfn//lWXXn////l/xslxmfn//lWXXn////i/ky/yt+//////z///f//y/+/zkl/////ttnciyo+jvd",
  "zmf//sWYZ////toXtpczp+ua//xWXX////xdvdky/yt+tv//sf/+x/+gy//xa//j//bkj/xpndd//xa//j//bk",
  "l//+vd/xl/vhpx//+vd/xl/vhp//+vd/xl/vhpjz/vk/x/cx//ll++/ltdlptxtiZ+ly///ip/zt/yrv///zol",
  "/s//otdxx/tbym/b/zZzlxc//Yxp////Yiyo/////V000L6213456"]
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
