module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rax, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15,
  Reg64.r8, Reg64.r9, Reg64.rsi, Reg64.rcx, Reg64.rdi]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.r8),
  (.gpr Reg64.r13), (.gpr Reg64.r15), (.gpr Reg64.r14), (.gpr Reg64.rbx), (.gpr Reg64.rdi),
  (.gpr Reg64.rax), (.gpr Reg64.rbp), (.gpr Reg64.r12), (.gpr Reg64.rcx), (.gpr Reg64.r9),
  (.gpr Reg64.rdx), (.slot 0 .w64), (.gpr Reg64.rsi), (.flag CondCode.nz), (.flag CondCode.g),
  (.slot 2 .w64), (.slot 4 .w64), (.slot 13 .w64), (.slot 11 .w64), (.slot 15 .w64),
  (.slot 14 .w64), (.slot 12 .w64), (.slot 6 .w64), (.slot 10 .w64), (.slot 8 .w64),
  (.slot 3 .w64), (.slot 5 .w64), (.slot 9 .w64), (.slot 7 .w64), (.slot 1 .w64)]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_full_reorder_sift_fid : x64Isa.Hints := _decH #[
  "XH3001221314150607015808292A2B0B2C2D020E0E0E0E000E0E0E0A02070B0C0D09022A0A620D06000D0B",
  "02090A2026070140000000300000005F4H5D36E6F367G503017F4H5D36E6FQ8NG29A7X020BH2300O231002",
  "32002330143402010431020204320203043302041221102212022130iWWlvmWWWjpjpWbfG0aWWWWWWWWWW0",
  "0aWmWWWYWWWWWWWYWY50aWWYemWWWananWWW00Z/p+ua//xWXX////v/vHiXdxWWa/++WWWWcWcE0056234567"]
@[expose] def ext_full_reorder_sift_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_reorder_queue_m7 : x64Isa.Hints := _decH #[
  "k32E03191C1D1G171A1B1B141615171A0H0102090C01090109010901A90C011212090208084C0C1009010H",
  "290902012I000G015909022I00090G1C0211010G09090H4909020G10092G192G1C02090G0C090902680809",
  "021H09123H09020C0C0C0C0C1C010H1C4H203C0C39090H020G01090G323G100808020209094H2000081820",
  "28381C0209020C0209020H3813015C022H0H6H2G0C190211090H1901120G0307090G010H57072C2A29092G",
  "290208080808000808080A020C080G090C022A0A62090900090G020C0A20290G010H0H0H0H1C0G23001209",
  "0G0302015A0A2G292909232902090909090008080809020G0803030G022909620808000803020G09202903",
  "01010101010H0102090G010301090107010709010909010901EC0G0112000H5G0G2H33230223290330070A",
  "0229094909210707DC1A0H6H2G0C1902110C0H1C0C05010H5C0C2G162D0D2E14020002090808080009090G",
  "0802050D0E04490225055200020E0G000E0G020905202C05010H0H190E2G02015C0C2G162D0D2E14020002",
  "080808080008080G0802060D0E04480225055200020E0G000E0G020805202C050101013H192606281G1E01",
  "0304052C0C11023H190H1G0G0G2E0E11310D4H1E2H39XQ001900100JX1AV76E6F737JDDDKHL9MBNJOFP4QL",
  "RNBR6P4T519J0100JX1AV76E6F737JDDDKHL9MBNJOFP4QLRNBR6P4T519J0109HBNJODDDKFP6E6F737JV7X1",
  "ALR4QNBR6P4T50H0000JBNJODDDKFP6E6F737JV7X1ALR4QNBR6P4T5HL9M1CJ0102LBNJODDDKFP6E6F737JV",
  "7X1ALR4QNBR6P4T5HL9MXTGXTS0L0002OV7X1A737JY28Y2T4QXTSY8UDDDKHL9MBNJOFP6E6FLRNBR6P4T5Y7",
  "U1GOeWWW0100OBNJODDDKFP6E6F737JV7X1ALR4QNBR6P4T5HL9MXTSY28Y2TY7UY8U2GCOaWWW0205PBNJODD",
  "DKFP6E6F737JV7X1ALR4QNBR6P4T5HL9MXTSY28Y2TY7UY8UYRC1GPaWWW0104OV7ZGVX1A737JY28Y2T4QXTS",
  "Y8UDDDKHL9MBNJOFP6E6FLRNBR6P4T51CO0101PV7ZGVX1A737JY28Y2T4QXTSY8UDDDKHL9MBNJOFP6E6FLRN",
  "BR6P4T5ZIC0P0003KBNJODDDKFP6E6F737JV7X1ALR4QNBR6P4T5HL9MXTS1CK0103Ma9GaAC737JDDDKHL9MX",
  "TSBNJOFP6E6F4QV7X1ALRNBR6P4T519M0100MBNJODDDKFP6E6F737JV7X1ALR4QNBR6P4T5HL9MXTSaR9aAC0",
  "M0003CX1AV76E6F4QNBFPR6P4T5DDDK0C0000HBNJODDDKFP6E6F737JV7X1ALR4QNBR6P4T519H0101IBNJOD",
  "DDKFP6E6F737JV7X1ALR4QNBR6P4T5bC90I0005LBNJODDDKFP6E6F737JbCX0c4SV7bDMX1Ac5LLR4QNBR6P4",
  "T51CL0102MBNJODDDKFP6E6F737JbCX0c4SV7bDMX1Ac5LLR4QNBR6P4T5cAC0M0004LBNJODKFP6F7JbCX0c4",
  "SV7bDMX1Ac5LLR4QNBR6P4T5cAX1cLVcDT0LXWWW0006BNBFP6E6FV74QR6P4T5DDDK0B0000CX1AV76E6F4QN",
  "BFPR6P4T5DDDK1CC0101CX1AV76F4QNBFPR6P4T5DDDKdMX119C010394Q6E6FR6P4T5NBDDDK1C90100BNBF8",
  "FP6E6F4QR6P4T5DDDK2C9B0201CNBF8FP6E6F4QR6P4T5DDDKe991CC0102AT5R6P44QeMV6E6FNBDDDK0A000",
  "1BeMCeMV6E6FR6P4T54QNBDDDK0B0000BeMCeMV4Q6E6FR6P4T5NBDDDK1UB0103GeRUeMCeMV4Q6E6FR6P4T5",
  "NBDDDKf0Tf17f1SeVJ39G3G0302GeRUeMV4Q6E6FR6P4T5NBDDDKf0Tf1SeVJfB7f832CAGmW0207A6E6FR6P4",
  "T54QNBeMVDDDK19A0102HhEC6E6FR6P4T54QNBeMVDDDKhNGhNX0hO3hORhM8hMU39A7H0302IhEC6E6FR6P4T",
  "54QNBeMVDDDKhNX0hO3hORhM8hMUi0AhT72G9IYWW0207AT5R6P44QeMV6E6FNBDDDK1CA0100AT5R6P44QeMV",
  "6E6FNBDDDK1CA010D5eMVNB6E6F4Q27A50200ANBeMV6E6F4QDDDKT5R6P437A9A0301ENBeMV6E6F4QlCAlHG",
  "lB7DDDKT5lD9R6P413E0101ENBeMVP46E6F4QlCAlHGlB7DDDKT5lD9R613E01024eMCeMV484Q27A402014NB",
  "n9AV74Q1C401008NBF8FP6E6Fn9AV74Q2C9802019NBF8FP6E6Fn9AV74QnC91C901026nPCnPJ4Qn9AV7NB06",
  "00016nP9nPJNB4Qn9AV70600006nP9nPJNBn9AV74Q1X1601016nUX1nPJNBn9AV74Q3F53603029nUX1nPJNB",
  "n9AV74Qo8Co53o3F48DE49Y04028nUX1nPJNBn9AV74Qo8Co532958Y02075nPJNB4Qn9AV71C501006qE9nPJ",
  "NB4Qn9AV73F53603029qE9nPJNB4Qn9AV7qQCqN3qLF46DE49Y04028qE9nPJNB4Qn9AV7qQCqN32858Y02075",
  "4Qn9AV7NBnPJ1C501016t4F4Qn9AV7NBnPJ060004At4F4Qn9AV7NBnPJtI4t86t76tH31CAe0100Dt4F484Qn",
  "9AV7NBnPJtI4t86t76tH3tJ5u091CDm010aT223000232852349823A4723D2123E3183CA3FB3B136CXK238B",
  "522AD0233C7235B122BB82218XG2391I431B371040A12170A2822C32942002B14431B371040A12170A2822",
  "C32942002B1622C622311822C1522C1X722ACA43BB2CE42371722AF943DA3814221AH435C2CC422C532391",
  "022CB0431B33A022BB122CB0431B33A022BB222A332219122B9082942002822B122219122B908294200282",
  "2B1U431B338122940431B32C12294022B112200522C6O239B5235102215322C6423510232A14382338722C",
  "232233222C8243A12C2023112437A2C3222C8122C7043BC2C1023CC023DC143EC2CB043BC2CC043CC2CD04",
  "3DC2CE142B72CB0637B2C12BC022BD122BA563B123221A7631A2182AB022A7023A1063B12A32110421A2A7",
  "022AB063BA2C32A11221B32212J235132351B22C6563A837A35172383623C12431128802321222C7222CA0",
  "22C1043312C8043B12C2023D1063E12C3211122CB043BC2CD043DC2CE043EC2C1142A82CB0638A2C22AD02",
  "2AE043B82A30221C5432C2C502311622CA022880633C2812C2063CC2872CB042C32880633C28C2C2063C82",
  "C728B022130421128CaM22C6322B9H22C6K22C602200M232B5231B022B10231B3230BU233C0234C2435121",
  "304331214222150221342210522A0X0230BI41B030BT231C0233C0234C1435C2C10431C2C30433C2C4022C",
  "51226102273422A0X6230BP2301122C62aD51YM51bmWcWcuypWYkYiWbpWyWWcWWWZyuWWWWXiwvmWiWWWuWW",
  "WlpWWWWWbphcWWWWWilWmrorfeXfwWZnZXZnpWWWrgrgsWWWWWWWWWWWWcWWdyuWWWcvsvmWYXmWWWWiWWlvmW",
  "WWjpjpWWXWWWWu+WuWWbmWWWWZXoWWcdmWYukWWZpnnyWWWWZmXW/mWWcXnWkWWWWcXuWiWiWYlWWWYrgsWWWW",
  "Wbgrgr90YWWXWWWWWWWWWWWWWWnaWWWXWWYWWWXWWWWYeWYamWWWaWWeWWWaWWWWfWWnWXWWWWWWWWeWWYWWWe",
  "WaWWeWWWWWWWWWXYaaoaenaWWWWWYWWWWWWWYeWWWenYeWWWWWaWWWWWWWamWWXYWYWWXWWWWaaeeWWWWWmmXa",
  "WWWafWWaaWWWWWeaWWWWWmWWWaWWYaWWmWWWWXaeWWfWWWWWXXYYfWWWWW00XWWWmXXWWemqWaWWXWeoWeWWqW",
  "XWWWWqWWWXaWXYeXWWYmWaWWWYmWWWamaemWmYWWWWWWaWWXWWWaWYWYqeWWWWWammmnYYfYaeoWeWWWXWWWWW",
  "WWXaamWaenaWmWWWYWWWWWWWYeYeenWXWbWmWmXYYaaWWaWYeeWoaWmYamWYYWaaWWaYYeWaWeWWYYWaXYWeeW",
  "emgWoaWYanWWWWamnXamWWWW00ZWYiaXqWYWaWWXWWWWYWWWWYeWWWWWYeamWaWWWeWWWWfWWWWWWfWoWWWWWa",
  "XWWWWWWWWWuWWmXWXmXWWaWWWWWWWWWWWWWWWWWYWWXaeWWWYeoemWWWmWWWWaWWYemWWWananWWWWWWWeYWWW",
  "WWWWWYWXWmWWWWmWWeWXWXnWWaWWWeWmWYimWWZWuXcXWWYWWuWWWaXWceWWmWWWWWWWWWWWWW00Z/z//+/zz/",
  "/k+d/t//z/kf/kXcd/zyWacd///yt/zxdzuau//tmWmu////sltkl+/x//////t//zd//p/x/wtd/////tllYi",
  "vvbvpkf/iYl/zmWm////ytoXtpczp+ua//xWXX////xdvdky/z/r+l+/zvupp//t/xll+ht+/vs//xx/tt/dtx",
  "xW/p/d//xx/tbvull/e/h+vt/usy////tYiyo/////VYWWXWYYWWnXuWeWWYWnsWn+vuWYZ/xvuWWWZeWYauYd",
  "xdWWel/ldWWWWfmenmXWaWWWWWWeWWYuWWiWaWbeuWWWWWemmzpccwcinsWpzmWYl/lWWWWZej+eivYiXdxWWa",
  "/++WWWWaucunZWYWgXmXWYcdiiWWeWammXqeXWcfWWaaWeeWueaa/WiWuWWaaWewcdmmWtWqXceWdfZWWWWezp",
  "ZjWWWWW000G6234567"]
@[expose] def ext_full_reorder_queue_m7 : List (SigEntry × Nat) :=
  [(("f64u_add", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("full_rescale_m6", [i64], []), 88)]

@[expose] def hint_full_reorder_m6 : x64Isa.Hints := _decH #["14H1001900100030004000dN80000"]
@[expose] def ext_full_reorder_m6 : List (SigEntry × Nat) :=
  [(("full_reorder_queue_m7", [i64], [i64]), 280)]

@[expose] def hints : List x64Isa.Hints := [hint_full_reorder_sift_fid,
    hint_full_reorder_queue_m7, hint_full_reorder_m6]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_add", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("full_rescale_m6", [i64], []), 88)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
