module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdx, Reg64.rcx, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15,
  Reg64.r8, Reg64.rdi, Reg64.rsi, Reg64.r9, Reg64.rax]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.z), (.flag CondCode.nc), (.flag CondCode.c), (.gpr Reg64.rbx),
  (.gpr Reg64.r13), (.gpr Reg64.r15), (.gpr Reg64.r14), (.gpr Reg64.rbp), (.gpr Reg64.rax),
  (.gpr Reg64.rcx), (.gpr Reg64.r9), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.gpr Reg64.r12),
  (.gpr Reg64.rdx), (.slot 0 .w64), (.gpr Reg64.rsi), (.flag CondCode.nz), (.flag CondCode.g),
  (.slot 2 .w64), (.slot 4 .w64), (.slot 13 .w64), (.slot 11 .w64), (.slot 15 .w64),
  (.slot 14 .w64), (.slot 12 .w64), (.slot 7 .w64), (.slot 10 .w64), (.slot 8 .w64),
  (.slot 5 .w64), (.slot 6 .w64), (.slot 9 .w64), (.slot 1 .w64), (.slot 3 .w64)]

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
  "XE30012213141506070158392A2B3C2D020E0E0E0E000E0E0E0A02070B0C0D0A0229720D0600070B020A0B",
  "2026070140000000300000005F4H5D36E6F367G503017F4H5D36E6FQ8NG2AB7X020BH2300O231002320023",
  "30143402010431020204320203043302041221102212022130iWWlzmWWWjxjxWbfG0aWWWWWWWWWW00aWmWW",
  "WYWWWWWWWYWY50aWWYemWWWananWWW00Z/p+ua//xWXX////v/vH00056234567"]
@[expose] def ext_kissat_reorder_sift : List (SigEntry × Nat) := []

@[expose] def hint_kissat_reorder_impl : x64Isa.Hints := _decH #[
  "jJ2E0C18191B1A13171D1D14161513170H0102080901080108010801A809011212080209094A091008010H",
  "280802012I000G015808022I00080G190211010G08080H4808020A1038481902080G090808026A0A08021H",
  "08123H0802090909090919010H194H20390938080H020G01080G323G100A0A0202085H2000081820283819",
  "020802090208020H3C1A0159022H0H6H2G09180211080H1801120G0A030809010H593G2A2C332802080808",
  "08000808080A02080C03080A022G72080C000808020A08202809010H0H0H0H1C092G0012090G0A0201593G",
  "282337280208080808000A080808020G03070803022G72080A00080A02030G20280901010101010H010208",
  "09010G0108010A010A08010808010801E90G0112000H59092H3G2G022G280G300A030228084808210A0AD9",
  "170H6H2G09180211090H19090B010H5E3C16293G14020002050808080005080C080205090G044802296200",
  "020G0C000G0C02080920290B010H0H150E2G02015E3C16293G140200020B0B0B0B000B0B0C0B0208090G04",
  "4B0228620002060G000C09020B092029080101013H1826062B1G1E010C040A290911023H150H1G0G3E0E11",
  "31094H192H38XQ001800100JX17V36E6F7C7JDBDKHL9MBNJOFP4QLRNDR6P4T518J0100JX17V36E6F7C7JDB",
  "DKHL9MBNJOFP4QLRNDR6P4T518J0109HBNJODBDKFP6E6F7C7JV3X17LR4QNDR6P4T50H0000JBNJODBDKFP6E",
  "6F7C7JV3X17LR4QNDR6P4T5HL9M19J0102LBNJODBDKFP6E6F7C7JV3X17LR4QNDR6P4T5HL9MXTGXTS0L0002",
  "NV3X177C7JY2T4QXTSY8UDBDKHL9MBNJOFP6E6FLRNDR6P4T5Y7A1GNaWWW0100NBNJODBDKFP6E6F7C7JV3X1",
  "7LR4QNDR6P4T5HL9MXTSY2TY7AY8U2G9NYWWW0205OBNJODBDKFP6E6F7C7JV3X17LR4QNDR6P4T5HL9MXTSY2",
  "TY7AY8UYR91GOYWWW0104NV3ZGVX177C7JY2T4QXTSY8UDBDKHL9MBNJOFP6E6FLRNDR6P4T519N0101OV3ZGV",
  "X177C7JY2T4QXTSY8UDBDKHL9MBNJOFP6E6FLRNDR6P4T5ZI90O0003KBNJODBDKFP6E6F7C7JV3X17LR4QNDR",
  "6P4T5HL9MXTS19K0103Ma9GaA97C7JDBDKHL9MXTSBNJOFP6E6F4QV3X17LRNDR6P4T518M0100MBNJODBDKFP",
  "6E6F7C7JV3X17LR4QNDR6P4T5HL9MXTSaR8aA90M0003CX17V36E6F4QNDFPR6P4T5DBDK0C0000HBNJODBDKF",
  "P6E6F7C7JV3X17LR4QNDR6P4T518H0101IBNJODBDKFP6E6F7C7JV3X17LR4QNDR6P4T5bC80I0005LBNJODBD",
  "KFP6E6F7C7JbCUc4SV3bDMX17c5LLR4QNDR6P4T519L0102MBNJODBDKFP6E6F7C7JbCUc4SV3bDMX17c5LLR4",
  "QNDR6P4T5cA90M0004LBNJODKFP6F7JbCUc4SV3bDMX17c5LLR4QNDR6P4T5cAX0cKVcDX10LXmWW0006BNDFP",
  "6E6FV34QR6P4T5DBDK0B0000CX17V36E6F4QNDFPR6P4T5DBDK19C0101CX17V36F4QNDFPR6P4T5DBDKdMX01",
  "8C010394Q6E6FR6P4T5NDDBDK1990100BNDFCFP6E6F4QR6P4T5DBDK298B0201CNDFCFP6E6F4QR6P4T5DBDK",
  "e9819C0102AT5R6P44QeMV6E6FNDDBDK0A0001BeMCeMV6E6FR6P4T54QNDDBDK0B0000BeMCeMV4Q6E6FR6P4",
  "T5NDDBDK1TB0103IeRTeMCeMV4Q6E6FR6P4T5NDDBDKf0Af0X1f13f1SeVGeVJ3897I0302JeRTeMCeMV4Q6E6",
  "FR6P4T5NDDBDKf0X1f13f1SeVGeVJfB9f872A8JaWW0207A6E6FR6P4T54QNDeMVDBDK18A0102HhEC6E6FR6P",
  "4T54QNDeMVDBDKhNGhNUhOAhORhM9hMT3837H0302HhEC6E6FR6P4T54QNDeMVDBDKhNUhOAhORhMTi09hTX02",
  "3GHXWW0207BT5R6P4484QeMV6E6FNDDBDK19B0100BT5R6P4484QeMV6E6FNDDBDK19B010D7eMCeMVND6E6F4",
  "84Q2A370200ANDeMV6E6F4QDBDKT5R6P43A38A0301FNDeMCeMV6E6F4QlC3lH9lBADBDKT5lD8R6P41GF0101",
  "FNDeMCeMVP46E6F4QlC3lH9lBADBDKT5lD8R61GF01024eMCeMV4B4Q2A3402014NDn97V34Q19401008NDFBF",
  "P6E6Fn97V34Q298802019NDFBFP6E6Fn97V34QnC819901026nP9nPJ4Qn97V3ND0600016nP8nPJND4Qn97V3",
  "0600006nP8nPJNDn97V34Q1X0601016nUX0nPJNDn97V34Q3FBA603029nUX0nPJNDn97V34Qo8Eo5Ao3F4B6G",
  "49Y04028nUX0nPJNDn97V34Qo8Eo5A2898Y02075nPJND4Qn97V319501006qE5nPJND4Qn97V33F8A603029q",
  "E5nPJND4Qn97V3qQEqNAqLF4C9G49Y04028qE5nPJND4Qn97V3qQEqNA2B98Y020754Qn97V3NDnPJ19501016",
  "t4F4Qn97V3NDnPJ060004At4F4Qn97V3NDnPJtI4t86t76tHC19Ae0110Dt4F4B4Qn97V3NDnPJtI4t86t76tH",
  "CtJAu0519Dm011aQ22300023284237902349022A7723A4723D2123E3163CB3F13BCXK2381522AD422B8023",
  "51122A5023611221B842CD218L22C5Q239C522C5C431133B022B3082822942002114431133B022B3082822",
  "94200211622172231C822B1522B1X722ACA43B12BE4236C722AF943DA38C422CAH435B2BC422B53239C022",
  "BB0431133A0221B122BB0431133A0221B222A3322C91221908294200282211222C91221908294200282211",
  "U431133B1229404311328122940221112200522C7O23915235C022C5322174235C2638233B32A723619428",
  "222632223243BC2C81431C2C6023AC023CC043DC2C1143EC2CA043AC2CC043CC2CD043DC2CE142C62AA022",
  "AC022AD0436C2A1022AB543A828272288022C60228A04318283022860636C2812CA0228302226O235C3235",
  "CB22C7563AB36A351E23BC243822B5343132B62432C2BA022B20633C2B82C1023CC023DC063EC2B32C2163",
  "FC2BC2C1022CD043DC2CE083EC3CB2CF2B2142A82BC022BD022BE022B3043222BB5438A2A5722BA022C802",
  "2B20433B2B6022B80638C2B32C2022C602238442C5231aI2297XA229702200M23215231102211023113230",
  "1U233C0234C2435C2C30433C2C4022C522293422C052210X02301I41C030CT231902339023491435929104",
  "31929304339294022951226102263422C0X62301P230C122972aD51YM51bmWcWcuypmYkYiWbpWyWWcWWWZ+",
  "uWWWWXkwzmWiWWWuWWWlxWWWWWbxhsWWWWWilWmrorfeXfwWZnZXZnpWWWrgrgsWWWWWWWWWWWWcWWd+uWWWcz",
  "szmWYXmWWWWiWWlzmWWWjxjxWWXWWWWu+WuWWbmWWWWZXoWWcduWYukWWZpnnyWWWWZmXW/mWWdXvWkWWWWcXu",
  "WiWiWYlWWWYrgsWWWWWbgrgr90YWWXWWWWWWWWWWWWWWnaWWWXWWYWWWXWWWWYeWYamWWWaWWeWWWaWWWWfWWn",
  "WXWWWWWWWWeWWYWWWeWaWWeWWWWWWWWWXYaaoaenaWWWWWYWWWWWWWYeWWWenYeWWWWWaWWWWWWWamWWXYWYWW",
  "XWWWWaaeeWWWWWmmXaWWWafWWaaWWWWWeaWWWWWmWWWaWWYaWWmWWWWXaeWWfWWWWWXXYYfWWWWW00XWWWmXXW",
  "WemqWaWWXWeoWeWWqWXWWWWqWWWXaWXYeXWWYmWaWWWYmWWWamaemWmYWWWWWWaWWXWWWaWYWYqeWWWWWammmn",
  "YYfYaeoWeWWWXWWWWWWWXaamWaenaWmWWWYWWWWWWWYeYeenWXWbWmWmXYYaaWWaWYeeWoaWmYamWYYWaaWWaY",
  "YeWaWeWWYYWaXYWeeWemgWoaWYanWWWWamnXamWWWW00ZWYiaXqWYWaWWXWWWWYWWWWYeWWWWWYeamWaWWWeWW",
  "WWfWWWWWWfWoWWWWWaXWWWWWWWWWuWWmXWXmXWWaWWWWWWWWWWWWWWWWWYWWXaeWWWYeoemWWWmWWWWaWWYemW",
  "WWananWWWWWWWeYWWWWWWWWYWXWmWWWWmWWeWXWXnWWaWWWeWmWYimWWZWuXcXWWYWWuWWWaXWceWWmWWWWWWW",
  "WWWWWW00Z/z//+/zz//k+d/t//z/kf/kXcd/zyWacd///yt/zxdzuau//tmWmu////sltkl+/x//////t//zd/",
  "/p/x/wtd/////tllYivvbvpkf/iYl/zmWm////ytoXtpczp+ua//xWXX////xdvdky/z/r+l+/zvupp//t/xll",
  "+ht+/vs//xx/tt/dtxxW/p/d//xx/tbvull/e/h+vt/usy////tYiyo/////V000H6234567"]
@[expose] def ext_kissat_reorder_impl : List (SigEntry × Nat) :=
  [(("f64u_add", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("kissat_rescale_scores_impl", [i64], []), 88)]

@[expose] def hint_kissat_reorder : x64Isa.Hints := _decH #["14H1001800100030004000dN00000"]
@[expose] def ext_kissat_reorder : List (SigEntry × Nat) :=
  [(("kissat_reorder_impl", [i64], [i64]), 280)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_reorder_sift, hint_kissat_reorder_impl,
    hint_kissat_reorder]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_add", [i64, i64], [i64]), 0),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("kissat_rescale_scores_impl", [i64], []), 88)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
