module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rdi, Reg64.rsi, Reg64.r8, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13,
  Reg64.r14, Reg64.r15, Reg64.rcx, Reg64.r9, Reg64.rdx]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.rax), (.gpr Reg64.rdx),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rcx), (.flag CondCode.c),
  (.gpr Reg64.r8), (.gpr Reg64.rdi), (.gpr Reg64.rbp), (.gpr Reg64.r14), (.gpr Reg64.r9),
  (.gpr Reg64.r12), (.gpr Reg64.rbx), (.flag CondCode.a), (.gpr Reg64.r15), (.gpr Reg64.r13),
  (.slot 0 .w64), (.slot 3 .w64), (.slot 2 .w64), (.slot 1 .w64), (.slot 9 .w64),
  (.slot 6 .w64), (.slot 4 .w64), (.slot 5 .w64), (.slot 10 .w64), (.slot 8 .w64),
  (.slot 7 .w64), (.slot 17 .w64), (.slot 11 .w64), (.slot 18 .w64), (.slot 14 .w64),
  (.slot 15 .w64), (.slot 16 .w64), (.slot 13 .w64)]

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

@[expose] def hint_kissat_minimize_mark : x64Isa.Hints := _decH #[
  "9500112331405160728200000002390C2G30300000ZvsoaYz30XWW00mqW80YWWWW00Z///++t/F00000"]
@[expose] def ext_kissat_minimize_mark : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sort_deduced_clause : x64Isa.Hints := _decH #[
  "bV291A0707161B071312120228521202220708070C00072C0D0C0E02050102010000040104A20801073207",
  "0A0A0208010F3C0C0C2C8C0C0C2C8C0C0C2C8C0C0C2C580C01073C0C0C2C5807044D0C0D080A0700013E0E",
  "08283A0A0C0C5E0E08283A0A0C0C5E0E08283A0A0C0C5E0E08283A0A0C0C200801173E0E08283A0A0C0C20",
  "071700170E070E00070037072909085G0G0C2C01280C090A0D0H076C090807176C09080707090107494949",
  "49020901074902073A0A022C110E230308374007S000000036696IH38AEBC628C602006H38A696IEBC638C",
  "0603026H3EBC6696IXIJ0600029XHE696IEBH3XO0C68AXFD0900009696IH38AXFDXHEXO0EBC61290100969",
  "6IH38AXFDXHEXO0EBC612901068696IXHEXO0C6YH2EBH30800008XHE696IYH2EBH3XO0C618801008XHE696",
  "IYH2EBH3XO0C618801056696IC6YH2EBH30600008696IXHEXO0C6YH2EBH32A8802026696IC6YH2EBH31060",
  "1006696IC6YH2EBH310601006696IC6YH2EBH310601046H3EBC6696IXIJ12601018H3EBC6696IeHKeFLXIJ",
  "1280101AH3EBC6eP0eMEeI26IeHKeFLXIJ3ADHA0300DeQAeSHeRDeP0eMEH3C6eI26IeHKeFLXIJEB0D0002A",
  "eRDeI2eP06IeHKeFLXIJH3C6EB18A0100BeRDeP0eMEH3C6eI26IeHKeFLXIJEB298B02029eI2eP06IeHKeFL",
  "XIJC6H3EB0900009eI2eP06IeHKeFLXIJH3C6EB298902028eP06IeHKeFLXIJC6H3EB12801008eP06IeHKeF",
  "LXIJC6H3EB12801064C6EB696I10401007C6EBhQC696IhI0hLA127Y41007EBC6696IhI0hLAhR207X000B02",
  "00112301XI2330eT2310223223222122232Y6221052210V2210A22102hQ51051cikcWuuWkWW+ldpmWWW+WW",
  "lWWcilnmWWWWXmkuuWZWznxWznxWznxWznmWWiWZznmWlsdlsdlsdlscWWWiWYrgsWWWWWWWusigne50YWXWWe",
  "WWWWWWWWWWWWnWWWmWWWWWWWamWmmmWWWXYWWWWWWWWWWWWWWWWWYWWXWWWXWWWWWWWWWWWWWWWaWeWWWWWaae",
  "WaWWWWWWW00XWWmWaWWaWYmWWWWWqemWaeWYWWWWWYeWeeeWWWWnWWWWWWWWWWWWWWWWXXWWemWWWqWWWWWWWW",
  "WWWWYmYWbWWWWYoYbWYWWWWWaYG0YaYoWgeWWWeYXWmWYWWgWWbWWYbaqmWWWWWocgeWnaiqvaiqvaiqvaiqmm",
  "aaWWiqmYXopXopXopXooWhWaWmWWYWWnWaWWgWbWWW00Zy/+//t//p/ul////+Zkd/tZ/xmX///xiXlld///+y",
  "////////////////yy//kl//+Z////////////wlv/m////uhxqlvZ////neV00046456789"]
@[expose] def ext_kissat_sort_deduced_clause : List (SigEntry × Nat) := []

@[expose] def hint_kissat_minimize_literal : x64Isa.Hints := _decH #[
  "aH5B00000112051935181C1E1C1D12020727371216131G0G0G543H333E0D03012005140009073007000907",
  "15052705110D4405000709940303040802070E090E0D0D2000000129050544142509070735080109016711",
  "0644050307098505110D4405000709940303040802070E0000000129050544142509070735090167110644",
  "05030709B7444616010344050007098E01H001200103B4ATCVM9B7NHLNOPPRJEQA00BXW000524ATC122010",
  "0E4ATCVMXGR9B7NHLNOPPXEKRJXKGXCSEQ3283E0300E4ATCVMXGR9B7NHLNOPPXEKRJXKGXCSEQ3283E0307O",
  "XR24ATCXS8XUHVMXGR9B7NHLNOPPXEKR6RJXKGXCSEQY23YHIY7DY6EY83YM00OheWW0004IXUH4ATCVMXGR9B",
  "7NHLNOPPXEKRJXKGXCSEQXR2XS8Y6E0IaWW0002KXUH4ATCVMXGR9B7NHLNOPPXEKRJXKGXCSEQXR2XS8Y6EY8",
  "3Z4D0KaWW0009IXR2XUH4AVMXGR9B7NHLNOPPTCXEKRJXKGa60XCSEQXS80ImW00095XR24ATCa70bC6050004",
  "IXUH4ATCVMXGR9B7NHLNOPPXEKRJXKGXCSEQXR2XS8Y6E0IaWW0002KXUH4ATCVMXGR9B7NHLNOPPXEKRJXKGX",
  "CSEQXR2XS8Y6EY83c2D0KaWW0009IXR24ATCXS8XUHVMXGR9B7NHLNOPPXEKRJXKGXCSEQcU00IaWW00085XR2",
  "4ATCcV0e2605000334ATCeO21E3010144ATCeO2eTE04000264ATCeO2eTEf36f5306000I020514236A323A0",
  "623117235B3227506396334343X5638C32A370H22A182301322A3YI2215822C462241D2269ZS2215822C4K",
  "22492aS5l///////////Vb05l///////////VdpiWXybukWWXyxWWlYWzuXuWZa+XmWWXXyxWWlYWWW+jmWdnW",
  "dkWXuWZa+XmiWWWm+jmWdnWiXWdWeudkX+YgmyiWbgqzY10mWWWWmWWWWeWWWWWaWWaWWWYemWWWWWeWWWWWaW",
  "WWWWWWWYWWXWWWWYemWWWWWWaWWWWWYWWWXaWWWWWWWWWWWWXXYmWWWW00eWWWagWmWmaWWWWXYmaYWYYXaafW",
  "qaWaWWWWXYmaqWWWWWneYWmWoYXaafWqaWWYWWWWWneYgWoemeoYWWYWWWXWmmWWXWeG0aWWWWuWWWWWXWWWWW",
  "imWeWWWWWWWWaWWXWWWWWWWWWmWWWWZaWWeWWWWWWdaWYWWWmWWWWWWcZWWeZaWWuWWaWWWWWWW00X/d///th+",
  "/+/t////zw/tx/vxyttj+nt/sp///zw/st////+zlx+/+fxyttj+nt//xf///+zlxh+xc/cxx//x///z+k///z",
  "/kV000B6456789"]
@[expose] def ext_kissat_minimize_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_shrink_lower_literal : x64Isa.Hints := _decH #[
  "I4203441431024405160720A1024405160720600120010134968930320020000002293L202000200000022",
  "93XD20200050203CB631C301323162102322C1242102C1M22320lcwemlZWlcwemlZWpP0aWWWWWWWaWWeW00",
  "YYmaWWWWYYmaXa00eWWWWWWWeWWWWWW00X////xw/t////xw/tztV00030"]
@[expose] def ext_kissat_shrink_lower_literal : List (SigEntry × Nat) :=
  [(("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 136)]

@[expose] def hint_kissat_shrink_block : x64Isa.Hints := _decH #[
  "ZT6C1612131G131E1D1H0E074D0D820007CD0132005405080135050802300512000D073207020D07154D00",
  "000047023D12040802070834081202150807050702022H0E024414210D4405020700910D4405020700B808",
  "0E04043507020107A002010730072B3432026100440508070C8E0704013090909062000117306207Q00120",
  "0100FRE88C6K35TAC6A4ROQEU7VMX0QX1GX2IG12FXW0100FRE886AK3C6AC4R5TQX1MX0GX2IGOQEU7V220Fm",
  "W02026C6K35TAC6A4R3H2B60300DC6K35TAC6A4ROQEU7VMX0QX1GX2IG5EH9B8De05007XMHC6K35TAC6A4R1",
  "B70100FXMHC6K35TAC6A4RXLEQX1MX0GX2IGOQEU7V2B8FmW0210IXMHC6K35TAC6A4RXLEOQEU7VMX0QX1GX2",
  "XN9XOBXQDIG18IXW0108KXLEXMHYBB5TAC6AYFN4RQX1M9MX0GX2C6IGYNSK3OQEU7VYK022PKuWW4205JYBB5",
  "TAC6AYFN4RQX1MX0GX2C6IGZ9X3ZCMYNSZ8PK3OQEU7V4EH28JeYW1400IZEHYBBC6K35TAC6A4RYFNOQEU7VM",
  "X0QX1GX2IGZF2ZDE0IYW2002MZDEZEHYBB5T6AYFN4RZ9X3K3C6OQEU7VZCMYNSZ8PZG8ACQX1MX0GX2IG1DMa",
  "a4111KYBB5TAC6AYFN4RQX1MX0GX2C6IGZ9X3ZCMYNSZ8PK3OQEU7VZG83EH2KeYW1308PZDEZEHYBB5TAC6AY",
  "FN4RQX1MX0GX2C6IGZ9X3ZCMYNSZ8PK3OQEU7VZG8ZR9ZROZOO0PnWeW4004PZDEZEHYBB5TAI6AYFN4RQX1MX",
  "0GX2CLIGZ9X3ZCMYNSZ8PKKOQEU7VZGJZR2ZROaTD0PXWeW4004PZDEZEHYBB5TAC6AYFN4RQX1MX0GX2C6IGZ",
  "9X3ZCMYNSZ8PK3OQEU7VZG8ZR9ZRObHD0PXWeW40033cBHC6K303000284RC6K3cBHAC505TcDB0800008cBHA",
  "C5TcDB6A4RC6K310801008cBHAC5TcDB6A4RC6K310801065494RC6K3cBH1E501016494RC6K3cBHdDE06000",
  "28494RC6K3cBHdDEdH2dP00800033cBHC6K312301003cBHC6K312301003cBHC6K3123010X10205C223IA72",
  "3GC623E41A3F73A63B03H2381T2208X4222G12363223707221E72268123503235034111351443923D69222",
  "9F222B42340663C021420IC2204322089830B31A32C333182B02A12C223314218204J22A4982B02A12C223",
  "3082B02A12C2233082B02A12C223322208C22286221422218T222H0dzmWdzx+z/k/sWWWdpiWXyhyukiXmWg",
  "rguWWWWWXyxWWlYXyxWWlYXdmiWWYekWWdWWWcaWyXZmWWWlpWluXtyuYrgL0YWWYaWWWWWWWWWXWmWWWWmWWW",
  "WWWmXWWWWWWeWWWWWWWWWWWWWWWWWmWWWamWWWWWWXWWWmWWWWWWWWWWWWXWWWWWWW00XWWXYWWWWWWWWWameW",
  "WWagWmWWmWeWqWWWWgbWWWWWWXYmaWWWXYmaYeWWYgaWmaaWWmWWfYXWeXeWomWYWWmWWWmWW00amXWauYiXcW",
  "oWWWWWaWWWWWeWaWmYWWWeXWWWmWWXWWWWWWXWWWWWWWaWWWWYWWZmZWWWuiWXmWWWWnWWWWmaeWWW00y//zv/",
  "////////o/d///th+//+//d+Z////Xrn/////zw/t///zw/txl//xZt+/tt/+///ixy/lzl+g//x/+l//+///V",
  "000J6456789"]
@[expose] def ext_kissat_shrink_block : List (SigEntry × Nat) :=
  [(("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 136)]

@[expose] def hint_kissat_shrink_and_minimize_impl : x64Isa.Hints := _decH #[
  "ZE2G1H2537071E121672021201064405000709830752023618080A27220245120207080A0201071707301D",
  "07070602020207070307074746042912071314001402020721360607121704010416720601072207010601",
  "4320020607172606062308172606063508060743200206072HT0000000034B6G8H03000124B8H0200026ML",
  "KIIE8H4B6G06000064BIE8HMLKI6G136010074BIE8HMLKI6GR307000294BIE8HMLKI6GR3X12X360900035I",
  "E6G4B8HKI0500006MLKIIE8H4B6G1D60100AM0MLK3KIY16IE8H4B6GXPD28AAG200AY7AMLKIIE8H4B6GXPDY",
  "16Y680Ae00057IE4BY7AMLKI8H6G1D701028IE4BY7AMLKI8H6GYUD08000854B6GIE8HKI19501005IE6G4B8",
  "HKI292502006IE6G4B8HKIZL219601025IEKI4Ba098H0500018a136Ga40a094BIE8HKI12801018a136Ga40",
  "a094BIE8HKI0800029a136Ga40a094BIE8HKIaD20900027a094B6Ga13IE8HKI12701007a094B6Ga13IE8HK",
  "I127010634Ba098H0300015KIIE4Ba098H0500005IEKI4Ba098H226502025KIIE4Ba098H12501018K0KIc2",
  "3IEa09bP24B8H18841007bP2c48KIIE4Ba098H0700026c48KIIE4Ba098H2266020502081U431A300XM22A0",
  "122C1cO22C00dXwuWjmWkcWuuWWxWWWaWYrgmWWaecYeWnWXmuZiWWWWWXmWWWYdpWbvsWZvsWW+YjrgmZnL0X",
  "WWmWYYWWWeYWeWWWWWemYWeYYWYWaWmWmaWYWeXWaWWmWeWWWeWWWWeWWWWWWWa00mWXWmWeWXXWWYaXWbWWWW",
  "baeXWaXXYXWYWeWgYmXeWWqYmWeWaWWWaWWWYbWeWWWYmY00XWWamWYoWgeWWfWWWWWmWWWWWWWYWWWWWWmeWa",
  "WWeWWWmWWeWWnWWemWWWYWWWWaWWWWW00X///+d/z+//l/zyl/xty/m////mtdz/tzzxy/x/l/ew/yd/+dwk/l",
  "/t///p///xr/l///u/xV00026456789"]
@[expose] def ext_kissat_shrink_and_minimize_impl : List (SigEntry × Nat) :=
  [(("kissat_sort_deduced_clause", [i64], []), 88),
   (("kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool]), 344),
   (("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), 136)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_minimize_mark,
    hint_kissat_sort_deduced_clause, hint_kissat_minimize_literal,
    hint_kissat_shrink_lower_literal, hint_kissat_shrink_block,
    hint_kissat_shrink_and_minimize_impl]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize
