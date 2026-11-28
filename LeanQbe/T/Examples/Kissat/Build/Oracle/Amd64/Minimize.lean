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

@[expose] def hint_full_min_mark : x64Isa.Hints := _decH #[
  "9500112331405160728200000002390C2G30300000ZvsoaYz30XWW00mqW80YWWWW00Z///++t/FXXeWG0000"]
@[expose] def ext_full_min_mark : List (SigEntry × Nat) := []

@[expose] def hint_full_sort_tmp : x64Isa.Hints := _decH #[
  "c9291A0707161B071312120228521202220708070C00072C0D0C0E02050102010000040104A20801073207",
  "0A0A0208010F3C0C0C2C0C7C0C0C2C0C7C0C0C2C0C7C0C0C2C0C480C01073C0C0C2C0C4807044D0C0D080A",
  "0700013E0E0828082A0A0C0C5E0E0828082A0A0C0C5E0E0828082A0A0C0C5E0E0828082A0A0C0C20080117",
  "3E0E0828082A0A0C0C20071700170E070E00070037072909085G0G0C2C01280C090A0D0H076C090807176C",
  "0908070709010749494949020901074902073A0A022C110E230308374007S000000036696IH38AEBC628C6",
  "02006H38A696IEBC638C0603026H3EBC6696IXIJ0600029XHE696IEBH3XO0C68AXFD0900009696IH38AXFD",
  "XHEXO0EBC612901009696IH38AXFDXHEXO0EBC612901068696IXHEXO0C6YH2EBH30800008XHE696IYH2EBH",
  "3XO0C618801008XHE696IYH2EBH3XO0C618801056696IC6YH2EBH30600008696IXHEXO0C6YH2EBH32A8802",
  "026696IC6YH2EBH310601006696IC6YH2EBH310601006696IC6YH2EBH310601046H3EBC6696IXIJ1260101",
  "8H3EBC6696IeHKeFLXIJ1280101AH3EBC6eP0eMEeI26IeHKeFLXIJ3ADHA0300DeQAeSHeRDeP0eMEH3C6eI2",
  "6IeHKeFLXIJEB0D0002AeRDeI2eP06IeHKeFLXIJH3C6EB18A0100BeRDeP0eMEH3C6eI26IeHKeFLXIJEB298",
  "B02029eI2eP06IeHKeFLXIJC6H3EB0900009eI2eP06IeHKeFLXIJH3C6EB298902028eP06IeHKeFLXIJC6H3",
  "EB12801008eP06IeHKeFLXIJC6H3EB12801064C6EB696I10401007C6EBhQC696IhI0hLA127Y41007EBC669",
  "6IhI0hLAhR207X000B0200112301XI2330eT2310223223222122232Y6221052210V2210A22102hQ51051ci",
  "kcWuuWkWW+ldpmWWW+WWlWWcilnmWWWWXmiuuWZWvnxWvnxWvnxWvnmWWiWZvnmWlcdlcdlcdlccWWWiWYrgsW",
  "WWWWWWusigne50YWXWWeWWWWWWWWWWWWnWWWmWWWWWWWamWmmmWWWXYWWWWWWWWWWWWWWWWWYWWXWWWXWWWWWW",
  "WWWWWWWWWaWeWWWWWaaeWaWWWWWWW00XWWmWaWWaWYmWWWWWqemWaeWYWWWWWYeWeeeWWWWnWWWWWWWWWWWWWW",
  "WWXXWWemWWWqWWWWWWWWWWWWYmYWbWWWWYoYbWYWWWWWaYG0YaYoWgeWWWeYXWmWYWWgWWbWWYbaqmWWWWWocg",
  "eWnaiqvaiqvaiqvaiqmmaaWWiqmYXopXopXopXooWhWaWmWWYWWnWaWWgWbWWW00Zy/+//t//p/ul////+Zkd/",
  "tZ/xmX///xiXlld///+y////////////////yy//kl//+Z////////////wlv/m////uhxqlvZ////neVZWXWW",
  "eWWiWdmWWWWXynuWeyWal+WWWap+mmuWWWXZWWWWWWWWWWWWWWWWZZWWnmWWXyWWWWWWWWWWWWbmcWlWWWWdqa",
  "hmcyWWWWkt00046456789"]
@[expose] def ext_full_sort_tmp : List (SigEntry × Nat) := []

@[expose] def hint_full_min_lit_dfs_m8 : x64Isa.Hints := _decH #[
  "aH5H00000112051935181C1E1C1D12020727371216131B0B0B543D333E0903012005140G00073G070G0007",
  "15052705110G4405000709940303040802070E000E09092000000129050544142509070735080109016711",
  "0644050307098505110G4405000709940303040802070E0000000129050544142509070735090167110644",
  "05030709B7444616010344050007098E01H001200103B4ATCVM9H7NHLNOPPRJEQA00B000524ATC1220100E",
  "4ATCVMXGR9H7NHLNOPPXEKRJXKBXCSEQ3283E0300E4ATCVMXGR9H7NHLNOPPXEKRJXKBXCSEQ3283E0307OXR",
  "24ATCXS8XUDVMXGR9H7NHLNOPPXEKR6RJXKBXCSEQY23YHIY79Y6EY83YMG0OgeWW0004IXUD4ATCVMXGR9H7N",
  "HLNOPPXEKRJXKBXCSEQXR2XS8Y6E0IaWW0002KXUD4ATCVMXGR9H7NHLNOPPXEKRJXKBXCSEQXR2XS8Y6EY83Z",
  "4G0KaWW0009IXR2XUD4AVMXGR9H7NHLNOPPTCXEKRJXKBa60XCSEQXS80I00095XR24ATCa70bC6050004IXUD",
  "4ATCVMXGR9H7NHLNOPPXEKRJXKBXCSEQXR2XS8Y6E0IaWW0002KXUD4ATCVMXGR9H7NHLNOPPXEKRJXKBXCSEQ",
  "XR2XS8Y6EY83c2G0KaWW0009IXR24ATCXS8XUDVMXGR9H7NHLNOPPXEKRJXKBXCSEQcU00I00085XR24ATCcV0",
  "e2605000334ATCeO21E3010144ATCeO2eTE04000264ATCeO2eTEf36f5306000I020514236A323A06231172",
  "35B3228506396334343X5638C32A370H22A182302322A3YI2215822C462241D2299ZS2215822C4K22492aS",
  "5l///////////Vb05l///////////VdpiWXybukWWXyxWWlYWzuXuWZa+XmWWXXyxWWlYWWW+jmWdnWdkWXuWZ",
  "a+XmiWWWm+jmWdnWiXWdWeudkX+YgmyiWbgqzY10mWWWWmWWWWeWWWWWaWWaWWWYemWWWWWeWWWWWaWWWWWWWW",
  "YWWXWWWWYemWWWWWWaWWWWWYWWWXaWWWWWWWWWWWWXXYmWWWW00eWWWagWmWmaWWWWXYmaYWYYXaafWqaWaWWW",
  "WXYmaqWWWWWneYWmWoYXaafWqaWWYWWWWWneYgWoemeoYWWYWWWXWmmWWXWeG0aWWWWuWWWWWXWWWWWimWeWWW",
  "WWWWWaWWXWWWWWWWWWmWWWWZaWWeWWWWWWdaWYWWWmWWWWWWcZWWeZaWWuWWaWWWWWWW00X/d///th+/+/t///",
  "/zw/tx/vxyttj+nt/sp///zw/st////+zlx+/+fxyttj+nt//xf///+zlxh+xc/cxx//x///z+k///z/kVuWWW",
  "eqXWXWeWWWWYbWeaWcaZeeoXkeWfiWWWYbWfeWWWWXYmaXWXsaZeeoXkeWWasWWWXYmaqXavWvaaWWaWWWYXnW",
  "WWYWn000B6456789"]
@[expose] def ext_full_min_lit_dfs_m8 : List (SigEntry × Nat) := []

@[expose] def hint_full_shrink_lower_m8 : x64Isa.Hints := _decH #[
  "I4203441431024405160720A1024405160720600120010134968930320020000002293L202000200000022",
  "93XD20200050203CB631C301323162102322C1242102C1M22320lcwemlZWlcwemlZWpP0aWWWWWWWaWWeW00",
  "YYmaWWWWYYmaXa00eWWWWWWWeWWWWWW00X////xw/t////xw/tztVabWeWWWWabWeYe00030"]
@[expose] def ext_full_shrink_lower_m8 : List (SigEntry × Nat) :=
  [(("full_min_lit_dfs_m8", [i64, i32, .bool, .bool], [.bool]), 136)]

@[expose] def hint_full_shrink_blk_bool_m8 : x64Isa.Hints := _decH #[
  "a56C1612131G131E1D1H0E074D0D0D720007CD01320000440508013505080202200512000D073207020D07",
  "154D00000047023D12040802070834081202150807050702022H0E024414210D4405020700910D44050207",
  "00B8080E04043507020107A002010730072B3432026100440508070C8E0704013000800080008000520001",
  "1730005207Q001200100FRE88C6K35TAC6A4ROQEU7VMX0QX1GX2IG12FXW0100FRE886AK3C6AC4R5TQX1MX0",
  "GX2IGOQEU7V220FmW02026C6K35TAC6A4R3H2B60300DC6K35TAC6A4ROQEU7VMX0QX1GX2IG5EH9B8De05007",
  "XMHC6K35TAC6A4R1B70100FXMHC6K35TAC6A4RXLEQX1MX0GX2IGOQEU7V2B8FmW0210IXMHC6K35TAC6A4RXL",
  "EOQEU7VMX0QX1GX2XN9XOBXQDIG18IXW0108KXLEXMHYBB5TAC6AYFN4RQX1M9MX0GX2C6IGYNSK3OQEU7VYK0",
  "22PKuWW4205JYBB5TAC6AYFN4RQX1MX0GX2C6IGZ9X3ZCMYNSZ8PK3OQEU7V4EH28JeWW1400IZEHYBBC6K35T",
  "AC6A4RYFNOQEU7VMX0QX1GX2IGZF2ZDE0IYW2002MZDEZEHYBB5T6AYFN4RZ9X3K3C6OQEU7VZCMYNSZ8PZG8A",
  "CQX1MX0GX2IG1DMaW4101KYBB5TAC6AYFN4RQX1MX0GX2C6IGZ9X3ZCMYNSZ8PK3OQEU7VZG83EH2KeWW1308P",
  "ZDEZEHYBB5TAC6AYFN4RQX1MX0GX2C6IGZ9X3ZCMYNSZ8PK3OQEU7VZG8ZR9ZROZOO0PXWWW4004PZDEZEHYBB",
  "5TAI6AYFN4RQX1MX0GX2CLIGZ9X3ZCMYNSZ8PKKOQEU7VZGJZR2ZROaTD0PXWWW4004PZDEZEHYBB5TAC6AYFN",
  "4RQX1MX0GX2C6IGZ9X3ZCMYNSZ8PK3OQEU7VZG8ZR9ZRObHD0PXWWW40033cBHC6K303000284RC6K3cBHAC50",
  "5TcDB0800008cBHAC5TcDB6A4RC6K310801008cBHAC5TcDB6A4RC6K310801065494RC6K3cBH1E501016494",
  "RC6K3cBHdDE0600028494RC6K3cBHdDEdH2dP00800033cBHC6K312301003cBHC6K312301003cBHC6K31230",
  "10X10205C223IA723GC623E41A3F73A63B03H2381T2208X4222G12363223707221E7226812350323503411",
  "1351443923D692229F222B42340663C021420IC2204322089830B31A32C333182B02A12C223314218204J2",
  "2A4982B02A12C2233082B02A12C2233082B02A12C223322208C22286221422218T222H0dvmWdvxyz+k/cWW",
  "WdpiWXyhyukiXmWgrguWWWWWXyxWWlYXyxWWlYXdmiWWYekWWdWWWcaWyXZWWWWlZWluXtuuYrgL0YWWYaWWWW",
  "WWWWWXWmWWWWmWWWWWWmXWWWWWWeWWWWWWWWWWWWWWWWWmWWWamWWWWWWXWWWmWWWWWWWWWWWWXWWWWWWW00XW",
  "WXYWWWWWWWWWameWWWagWmWWmWeWqWWWWgbWWWWWWXYmaWWWXYmaYeWWYgaWmaaWWmWWfYXWeXeWomWYWWmWWW",
  "mWW00amXWauYiXcWoWWWWWaWWWWWeWaWmYWWWeXWWWmWWXWWWWWWXWWWWWWWaWWWWYWWZmZWWWuiWXmWWWWnWW",
  "WWmaeWWW00y//zv/////////o/d///th+//+//d+Z////Xrn/////zw/t///zw/txl//xZt+/tt/+///ixy/lz",
  "l+g//x/+l//+///VZWWYcWWWWWWWWWjWuWWWeqXWWXWWuXyWWWW+gkWWWWWYbWeWWWYbWeamWWayeXWeeWXWWW",
  "paZWmYmXrWWaWXmWWXWWW000J6456789"]
@[expose] def ext_full_shrink_blk_bool_m8 : List (SigEntry × Nat) :=
  [(("full_min_lit_dfs_m8", [i64, i32, .bool, .bool], [.bool]), 136)]

@[expose] def hint_full_min_shrink_m6 : x64Isa.Hints := _decH #[
  "ZG2G1H2537071E12167202120106440500070983075202022618080A2722020235120207080A0201071707",
  "301D0707060202020707030707474604291207131400140202072136060712170401041672060107220701",
  "06014320020607172606062308172606063508060743200206072HT0000000034B6G8H03000124B8H02000",
  "26MLKIIE8H4B6G06000064BIE8HMLKI6G136010074BIE8HMLKI6GR307000294BIE8HMLKI6GR3X12X360900",
  "035IE6G4B8HKI0500006MLKIIE8H4B6G1D60100AM0MLK3KIY16IE8H4B6GXPD28AAG200AY7AMLKIIE8H4B6G",
  "XPDY16Y680Ae00057IE4BY7AMLKI8H6G1D701028IE4BY7AMLKI8H6GYUD08000854B6GIE8HKI19501005IE6",
  "G4B8HKI292502006IE6G4B8HKIZL219601025IEKI4Ba098H0500018a136Ga40a094BIE8HKI12801018a136",
  "Ga40a094BIE8HKI0800029a136Ga40a094BIE8HKIaD20900027a094B6Ga13IE8HKI12701007a094B6Ga13I",
  "E8HKI127010634Ba098H0300015KIIE4Ba098H0500005IEKI4Ba098H226502025KIIE4Ba098H12501018K0",
  "KIc23IEa09bP24B8H18841007bP2c48KIIE4Ba098H0700026c48KIIE4Ba098H2266020502081U431A300XM",
  "22A0122C1cO22C00dXwuWjmWkcWuuWWxWWWaWYrgmWWaecYeWnWXmuZiWWWWWXmWWWYdZWbnsWZvsWW+YjrgmZ",
  "nL0XWWmWYYWWWeYWeWWWWWemYWeYYWYWaWmWmaWYWeXWaWWmWeWWWeWWWWeWWWWWWWa00mWXWmWeWXXWWYaXWb",
  "WWWWbaeXWaXXYXWYWeWgYmXeWWqYmWeWaWWWaWWWYbWeWWWYmY00XWWamWYoWgeWWfWWWWWmWWWWWWWYWWWWWW",
  "meWaWWeWWWmWWeWWnWWemWWWYWWWWaWWWWW00X///+d/z+//l/zyl/xty/m////mtdz/tzzxy/x/l/ew/yd/+d",
  "wk/l/t///p///xr/l///u/xVXuWYXWWmWYZmWaeZWlWWWWleuYWeYYaZWaWmWtbWZuWXubnWmWeWWWiWWWagWm",
  "WWWdWa00026456789"]
@[expose] def ext_full_min_shrink_m6 : List (SigEntry × Nat) :=
  [(("full_sort_tmp", [i64], []), 88),
   (("full_shrink_blk_bool_m8", [i64, i64, i64, i32, i64], [.bool]), 344),
   (("full_min_lit_dfs_m8", [i64, i32, .bool, .bool], [.bool]), 136)]

@[expose] def hints : List x64Isa.Hints := [hint_full_min_mark, hint_full_sort_tmp,
    hint_full_min_lit_dfs_m8, hint_full_shrink_lower_m8, hint_full_shrink_blk_bool_m8,
    hint_full_min_shrink_m6]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize
