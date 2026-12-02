module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rcx, Reg64.r12, Reg64.rdx, Reg64.rbx, Reg64.r13, Reg64.r14, Reg64.rdi,
  Reg64.r15, Reg64.rsi, Reg64.rax, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[CondCode.z]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbx), (.gpr Reg64.r13), (.gpr Reg64.rax),
  (.gpr Reg64.r9), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.flag CondCode.nc), (.gpr Reg64.rsi), (.flag CondCode.g), (.gpr Reg64.r12), (.gpr Reg64.rbp),
  (.gpr Reg64.r15), (.flag CondCode.z), (.gpr Reg64.r14), (.slot 0 .w64), (.flag CondCode.l),
  (.slot 1 .w64), (.slot 2 .w64), (.slot 5 .w64), (.slot 7 .w64), (.slot 6 .w64),
  (.slot 3 .w64), (.slot 4 .w64), (.slot 22 .w64), (.slot 23 .w64), (.slot 10 .w64),
  (.slot 24 .w64), (.slot 25 .w64), (.slot 27 .w64), (.slot 15 .w64), (.slot 20 .w64),
  (.slot 12 .w64), (.slot 18 .w64), (.slot 16 .w64), (.slot 26 .w64), (.slot 19 .w64),
  (.slot 21 .w64), (.slot 14 .w64), (.slot 13 .w64), (.slot 17 .w64), (.slot 11 .w64),
  (.slot 8 .w64), (.slot 9 .w64), (.slot 30 .w64), (.slot 31 .w64), (.slot 29 .w64),
  (.slot 28 .w64), (.slot 32 .w64)]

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

@[expose] def hint_kissat_bve_collect_occurrences : x64Isa.Hints := _decH #[
  "T501112134404350505064708190A2704594A0A002B06043C0A042B06264001B0010001B001006R56D7EF3",
  "D2B124B642006R56D7EF3D2B124B64201040010230XmkWWudpyufmZpwL0XWmWWWeWWWWWWWWWW00meYmWaXe",
  "aWYmXWWW00uYWWiXmeeWmfne00+/lw//tzlt/w/z///V000044025"]
@[expose] def ext_kissat_bve_collect_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_generate_resolvent_pair : x64Isa.Hints := _decH #[
  "YM5F1815170B0219003D000E0924340900063C01390G00062G000601230006003C0G49013E010B09243409",
  "01063C0D390G01062G010600230106043C01390G2G0120290A091B2B2B3B2B3B2B3B210B0A061B2B210600",
  "147074HB8D5F77IH29F2347XG201A4HB8D5F77IH29FODGBQE230AjG20C34HB8D52043020274HB8D5YCEF7H",
  "2YEB2317X820E3a444Ha300300005a444Ha30B8D511501005a444Ha30B8D5115010302067B2301YF22100X",
  "WcuWZkjvtcuWWXmiZnuWcWZWXuyWkWdYXWyWZWXmWykWdWZnYL0YWWeWWWWWWWWeWWWWWWaWYWaWWWmWWWWWeW",
  "YWXWYWWWeWWWWW00XWWbWWWWWWWbaWWmqYWYWXaYgXWfWYWaWbWXWWoXbWmamXWYW00YiWndaypoiWWWuWWmWW",
  "ZWWWWeWWdWpWWWWWXmWWWaWWZmfmW00ly//m///////mt/++tx/v/ytvhz/b/x/t/n/y/+hyr+/o/z/x/V0001",
  "6402568"]
@[expose] def ext_kissat_generate_resolvent_pair : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_clauses : x64Isa.Hints := _decH #[
  "X25H14640419143E1964043101040E04040B010E06044G2J1504080608060155050D064001400100842BK5",
  "F9H606I73JL1D8dK101942BK5F9H606I73JLMD09dK002A42BK5F9H606I73MDXCEJL17AxK10908303051089",
  "0479231A3232AI22A15223132230X2229282230322300dcWWcdmWWkdubua/L0YWWWWWWWmYWWWWYWWWW00XW",
  "WWWfWeeXWWWWWeWeW00ZYaWWXmWXcWmWyWW00y////b/llz/////l/l/V00036402568"]
@[expose] def ext_kissat_bve_weaken_clauses : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 40),
   (("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_bve_commit_resolvents : x64Isa.Hints := _decH #[
  "b74E121D96180803040G0G0G0304070107060404AG1E0E2A153B2505062000190B00054B2505062000190B",
  "00054B2505062000190B00054B2505062000190B00040B0A06173B27070604062505190F0504060001143B",
  "0B04040A0407091F0606070806070708061F061807270735050709070A57040F06050A3G4G04040A0F0604",
  "0F060G040A54070F061F06340403046F301G0G040104062707190807040621011907012B130B06J0014001",
  "0064H8E8MA2CD6N1B6010284H8E8MA2CD6NROQ308a000284HA2CDP8Q38M6NRO118G10294H8MA2CD6NROQ3X",
  "KEXG109Y0000AXG1Q3A2CDXKEP84H8M6NRO14A2100AA2CDXKEP8XG1Q34H8M6NRO14AX0101BA2CDXKEP8XG1",
  "Q34H8M6NROXO40BX0001BA2CDXKEP8XG1Q34H8M6NROXO40BX0001BA2CDXKEP8XG1Q34H8M6NROXO40BX0001",
  "BA2CDXKEP8XG1Q34H8M6NROXO40BX000674H8MA2CD6NROQ307Y0000C4H8MA2CD6NROQ3aV0aVIb01b0KXKE1",
  "FCk010034HQ3XKE032001E4H8MA2CD6NROQ3aV0aVIb01b0KXKEb1Fb6B0Eek0003H4H8MA2CD6NROQ3aV0aVI",
  "b01b0KXKEb1Fb7BbB4b6BbCP0HXWk0000H4H8MA2CD6NROQ3aV0aVIb01b0KXKEb1Fb7BbB4b6BbCP0HXWk000",
  "8M4H8MA2CD6NROQ3aV0aVIb01b0KXKEb1Fc87bT8b7Bc6QbU5bULb6BbCPbB40MoWk000DA4H8E8MA2CD6NROQ",
  "3e80eD10Ay000L0206712350D2373D236AbB230302311L423021112337J4230211623275234B3227352272",
  "L22B2V22B3522A2K4230211G2205A436A30352230X1236A0mWcWfmWpWWdipaYuWWWkuWWWWWlZmWWkuWkimW",
  "WWWWWWdWWYiWZkWWXcWxuYiXtmauZlWfmcyXoYkzmWWWW/+L0YXWWWaWWeWWWWWWWnYWWYaeYWXWeaaWWYWWWX",
  "YWWaemWWWeWWmWWYWWWmWWWXWWWWYWWWWaWWWWWWWWWWWWWW00XWWWWYWWabWWWWWWeXWWXYaXaWmaYYWWXaWW",
  "WmeYYaYaWWaWWfWWXeWWeWWWWmWWWXWWWWYWWaWmWWWmbeXWW00eYWWmWXWWZaWWmWWWWcemWWWWZWnWWcenca",
  "WWWWWWWYZmWWaWXbWaWYWfiWaWouWeXbmWmYgWaWcimemWmWW00dy//+/xz/tn//////dy//yxpyt+/tvv//yp",
  "//+llxxpxt//pt/b//ydx/l//t+///lz//+/x//t+///+Xnlz//V00096402568"]
@[expose] def ext_kissat_bve_commit_resolvents : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_bve_extend_need : x64Isa.Hints := _decH #[
  "D4815092434194404040407110630017001004A5885B602714C2015A5885B60D1175C1000+hm50mWWWW00e",
  "WWmWG0ckXu00dd/+/+V00000"]
@[expose] def ext_kissat_bve_extend_need : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_unit : x64Isa.Hints := _decH #[
  "O4G340A1H1D191430195404370704020600020611042B0B04300140010234E5B5I03600074E5B5I73HDFH6",
  "F127YE10308309051083007XH2290022900ZaWWXu/bubeS0maWWWWWWW00eYWWWeWeY10XWWWauYWyWW00X//",
  "/dv///l/lxT00016402568"]
@[expose] def ext_kissat_bve_weaken_unit : List (SigEntry × Nat) :=
  [(("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eliminate_variable : x64Isa.Hints := _decH #[
  "hL34060B0H01000708051E121D13140414140404121D4404350505064807190A2704594A0A082106043C0A",
  "042106261H00000712130D4404350505064807190A2704594A0A082106043C0A042106261G0G0G0G0G0G09",
  "090400040A09051204194404040A0A27271947070808040608040619051227371947070808040608040614",
  "0G0G04040904090420170A070A1G0G0929500700202939414013C709670737080717082557073705071705",
  "0507090707090206030708311206050G0G000A060707060B0B070454240647070704041008060206070706",
  "02062J0G020608081A150A0529000B0404040401690509051G290505A50842060206020602065206740704",
  "04000E0E20062406290404060ACG0G1E11461G2B02140A041G04340A0G0B131004340431010736310E1906",
  "2104381G06080808310108060109060D01010A0H01350538040G080632041906050506020G0616050A6535",
  "353504050A066504063101210906010606010AA4010A06340631042B0B04XI001400101JAH4FNOVRX0S5TF",
  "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",
  "0094000A4FnDKnJ7n3Bn53n705TnIPNOn8L14AY0108BnSE4FnDKnJ7n3Bn53n705TnIPNOn8L0Ba0002GnSE4",
  "FnDKnJ7n3Bn53n70oSHoODp7IoT1p985TnIPNOn8L14GaW0100GnSE4FnDKnJ7n3Bn53n70oSHoODp7IoT1p98",
  "5TnIPNOn8L15GaW0105GnSE4FnDKnJ7n3Bn53n705TnIPNOn8LoSHoODp7IoT1p980Ga0000GnSE4FnDKnJ7n3",
  "Bn53n70oSHoODp7IoT1p985TnIPNOn8L14GaW0100GnSE4FnDKnJ7n3Bn53n70oSHoODp7IoT1p985TnIPNOn8",
  "L14GaW010864F5Tn3BnIPNOn8L06200084F5Tn3BnIPNOn8LnJ7n70148210084F5Tn3BnIPNOn8LnJ7n70148",
  "210YP02087323A9F23IA2235A123RA043PA2AA023MA123F412332443NA2AM463OB3K121M3836531C3073C3",
  "041A03GAX423G1141AZ/////V3GA041AZ/////V3GA123G1F23G1141AZ/////V3GA323G1E221NZ3221GYT23",
  "QAXP221G723J3B42AF29M5221042231J63L73E33D1E83BB39C387371123H41224HC22584221E5224H32219",
  "5630931332A0207A382902312A224H062902312A25223142290523472631330A2A222273D22C6C224H242A",
  "224H062902A224H062902A224H022A3682902312A224H062902312A22221F682902312A224H062902312A2",
  "H23TA023UA023VAA634A3S93X03062902312A2362902312A2262902312A29221X03221S1221T322146221V",
  "3221U6224H482902312A224H062902312A2382902312A224H062902312A2382902312A224H062902312A2K",
  "229O8221R4221PXF202AXE429M2AN8432A21642272623311231AY6230AYD22C0XV42A6212222A31xO52YkW",
  "viWuWbgriWWWWZXuX+WWyyy/WWWWWpWXvuWWWXuWbvmfmykkgXuXWWunjeXueeaaWWXmuuWWWWWWWWWxZjwuca",
  "WZxWWufWWiWWWWWlWcuWWWWWyWWWYdWZakWd/+ttppWZWyaWeWWWWqWWWWWZvkaWWWdouWXyoWWWWWWWWWiZmW",
  "cXy/cYiWy+gWWWudWWiZv+iauXvzeqrgW10eWmWWWWXYXWWWXWWaWWWWWWeeYWWWWWWWeYWWYWWaWWWWWWWWWW",
  "eYaWYWWWWWWWWaaWWWWamWeeeeWWWWWWmaeWWWWWXWWmWYWWWemWWWWXWWXWWeWYWWWWWWWWWWWWeWWWeWmWma",
  "WWWWmeWWWWnWmWWWWWWWeWfWWmaeaWWWYWWWWWWWWWWWWmeWWWaWWWWWWWWWWWWWWW00aWgWWWWenWqWWWmWYm",
  "WWWWYabXXWYeWWmbXWWXeWYmXWWWWaWWWWXYWXeWWWWWWmYYYWWWWeWaaaaWWWWWWeYaWWXXYWomfWXaWWaWWX",
  "YommWWoWWWWWWWWmWWWWaaWWWWWaWegXYWWXeeaWYWWemeWaWemXWaearYeoaYWqWXWgXWWqWeWWWWeaXeWYWq",
  "YWXeWmWWWWWWW40eWWeXWWWaaWWWWauWsWeiiihXWWWeXWWumeWWauWWmmWmWcaWWWWWWeWWWWWWWWWWaWXXZi",
  "WWWWWWWWXWWWWWWWWfWWWWWWWWWWWddWYWaeWWWkWWWWZmXWdWWWWXnmmWWeWWWWWWWmWWWWWWvudWWWXpmiWa",
  "yWWcWWWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqWWWWW00X/////p/X////cz+t//+l/ul////vtqyb/xl",
  "/+/qz//zl/w/z///+t/xt/zx/yl/////+dxuv////d/pppp/////llxt//zzx+e/b/yn//t//yuW+l/+hl////",
  "//+/////tt/////t/lhyx+tzldp/x//kld/t/k/z/tdsrxkxtx+t/z/hz/+t/l////ltzl/x+tx/zl+///////",
  "/7000X16402568"]
@[expose] def ext_kissat_eliminate_variable : List (SigEntry × Nat) :=
  [(("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool]), 88),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 856),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 920),
   (("kissat_generate_resolvent_pair", [i64, i32, i32, i32], [.bool]), 56),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool]), 120),
   (("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]), 440),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360)]

@[expose] def hint_kissat_eliminate_variable_score : x64Isa.Hints := _decH #[
  "YE222A0B11440438080G150806490104042649000404010A1B10440435050G1B0506490004042649080404",
  "000A1A010A0004040104291121010111270611060B0A00000B0707010007071A0704040460014001013624",
  "7AB113410156247ABQ5R82415420336247XI1103010156247XI1Y3BY45240502031Z34171010602049ZV23",
  "0A0203AD22A0022A0022A08X051052A51052X251052A51052wZfmWWXyWlWmy+mWdmXyYZpw60aWWWWWWWXWW",
  "eWWWWWWaWXWWWW00fYWWYWWYWWmWaaWWWeWYWWmmWW80ZWXeWWefWXWWeaYXWWigWXWmeaWXne00X/l/+bx//x",
  "/hvZ+u/tt///alxZ++///F000114"]
@[expose] def ext_kissat_eliminate_variable_score : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 32)]

@[expose] def hint_kissat_elim_heap_up : x64Isa.Hints := _decH #[
  "O421E000A0618170D24040A250E0E091B0B21010A3A4409343000000033F8ID6I14341007F8ID6ISEH7Q58",
  "2147410242303XK22300ZWZiycWZXom50XWWWWWWWWW00mXXWXWeWb00XWXaaYmfWmW00//+/zz/z/XonV0001",
  "3402"]
@[expose] def ext_kissat_elim_heap_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_down : x64Isa.Hints := _decH #[
  "X64E1F000A06141B0128080A2H0F0F00010A57070A2D050622020620060702053A272800010A3840000000",
  "33F4II6K18341008F4II6KHB8E53SFQH3018843029X28F4II6KHB8E53SFQH3725983050205932313L2301X",
  "K2231122100iWZcWcXmicWZXom50maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWmW00Z//v/+u/lxz/p/",
  "XonV00026402568"]
@[expose] def ext_kissat_elim_heap_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_push : x64Isa.Hints := _decH #[
  "Z442110H0A061F1D3B012000060A240E02040A06050D0021010A13040H09180827070A3A41093106060D0F",
  "0A0600030428080A1H0F0F04070A51010A2B050622020624060104053A212804070A3802000A0604050B21",
  "010A1D000309180827070A3A410931A001E001041X0E0100034X0EX55X706I11481008X0EX55X706IXGHX6",
  "DXE3X12118810415E01000545EYE0YGK6I184810085EYE0YGK6IYF3YADYPFYNH3478883029YV85EYE0YGK6",
  "IYF3YADYPFYNH31459G30745EaB4aDB6I114810085EaB4aDB6IaM3aC5aKDa72118810904009057C4303311",
  "42211A22A0XM2260R231AXQ2260122A1XN22600iWjpmuWeiWWXmWiuWucXmuWeiWWWWiWjpmuWeiWWiXnom50",
  "aWWWWWWWWWWWWWWWYWmWWWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWX",
  "eWWb00aWammgXWaWWWmWceWeYWmeXWaWWWWaWammgXWaWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x",
  "/tt/tuiX/yl//nV00026402568"]
@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 64)]

@[expose] def hint_kissat_elim_heap_pop : x64Isa.Hints := _decH #[
  "XN34100G0614010106012E09210106002D0F0A060013042B0B0A2H0F0F08040A51010A2507062202062806",
  "0108073A212B08040A3B04060460014001026EL7I47D4905B0610012EL7I0210055EL7IX20X5POK1B5H100",
  "AEL7IX20X5POKX43UDKEXFFXDH384BAH302BXLBEL7IX20X5POKX43UDKEXFFXDH3187BX23079230A12321G2",
  "311T233AXK2211122A3422120XmWiuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXeWmYWa",
  "YG0eWmWceWeYWmeXaYWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuV00046402568"]
@[expose] def ext_kissat_elim_heap_pop : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_collect_neighbors : x64Isa.Hints := _decH #[
  "Z1331F14111H1B101708052101063404380808064100190A21070105052932090620340409010606040601",
  "0606490106063G0106062G010606060106062E0106060101090601060649063G062G0606062E0626140619",
  "0A3060606031000A16343106A001E001002JKLP1E20100DDMN5NNM8MOLPJK73BL9F5DHIFH2E4DXWO200CDM",
  "NNMOLPJK73BL9F5DHIFHP41ECe4101DDMNNMOPQX78LPJK73BL9F5DHIFH2E7DXW4200EDMNNMOPQX78LPJK73",
  "BL9F5DHBHIFH2E7EXW4204HXL7DMNNMOPQX78LPJK73B0BL9F5DHIFHXV2XO52E1HXaW820X55aKEJBJKL0LP1",
  "1501005aKEJBJKL0LP11501005aKEJBJKL4LP115010B02029B23095C37B36C33731335132A8434A235Q229",
  "0XR2232B2291M2233X722A272291E22730XxWWkzxtkzmWWWZWWZWkW+WWWWWiWWWXmWkWXyWWWWkWZpWufmZp",
  "mWrgL0mWaeWWWWWWWemnWYXWaWeWeYWXWWaWaWXWWaWWeWaWWYWWWWWWWWaWWW00eWYaWWWWWWXaeemXeqYmbW",
  "bXeWqWYoYoWqmYoWbaYoWXeaWYmXWWYWWW00vWYcivpcimWWWXWWWWYWWWWWWWaWWWWWWYWWWWWWWdWXmeeWmf",
  "nWWWW00dd/xp//////ytdk/zktw/r/qjl+p/whwh+o/wh/qnwh/zlt/w/z//x///V00086402568"]
@[expose] def ext_kissat_elim_collect_neighbors : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate_variables : x64Isa.Hints := _decH #[
  "cE3H141E11181110090AA4070A06340634380EBA191G1G09031G19190G1304261G2B0D110A011G0D090AA4",
  "010A0634060941010G03063G030600130619391G1G1604010G06040D0006002D09200006012H040A06010B",
  "0728080A20040404000A57070A2B050623030624060704053A272804000A3804060D3G040A210009390131",
  "1G190G0401261G2B0D100A011G16090309094000060D060921190D06093G0D0609011D0609295006360106",
  "040600065G011A0G2G2914060004040A04090AK4000A065406090AK4000A0654062904X60014001008427H",
  "7P5T9XCDXDBEF8080000ABEF842J0H15T7H7P9XCDXD14A0100ABEF842J0H15T7H7P9XCDXD14A01054427H7",
  "P5T34FD403008427H7P5B5TXHE9XCDXD44FD080404842XHE9XC7H7P5TXRX3DXD1XA801049XHE429XC7H7P5",
  "TXRX3YDXADXD090000A42YE3XHE9XC7H7P5TXRX3YDXADXD14A0100AXHE429XC7H7P5TXRX3YDXADXDYG40A0",
  "004AYVD429XC7H7P5TXRX3YDXADXDXHE0A0000AYVDXHE429XC7H7P5TXRX3YDXADXD14A0100AYVDXHE429XC",
  "7H7P5TXRX3YDXADXD14A01059427H7P5TXRX3YDXA9XCDXDXHE1B90100BYVD429F9XC7H7P5TXRX3YDXADXDX",
  "HE2B3B02069427H7P5TXHE9XCDXDXRX3YDXA31F3903008427H7P5TXHE9XCDXDXRX321F802009427H7P5TXR",
  "X3XHE9XCDXDYDXA21F902009427H7P5TXHEXRX3YDXA9XCDXD2F3902009427H7P5TXHEXRX3YDXA9XCDXD2F3",
  "90205BaBFaC3425TXRX3YDXA7H7P9XCXHEDXD1DB0102EaBFaC3425TXRX3YDXA7P9XCXHEDXDaQOaLLaP4aM1",
  "0EXW0001CaBFaC3425TXRX3YDXA7P9XCXHEDXDaQOaLL0CXW0005FaBFaC3425TXRX3YDXA7P9XCXHEDXDaQOa",
  "LLbE1bG7b4N18FnW0100LaBFaCK425TXRX3YDXA7P9XCXHEDXDaQOaLLbE1bGXEb4NbFBbFIbAHb0DbQMbOQ34",
  "08LnW0302Mc08aBFaCK425TXRX3YDXA7P9XCXHEDXDaQOaLLbE1bGXEb4NbFBbFIbAHb0DbQMbOQ3745MXYW03",
  "0BDaBF425TdTL7H7P9XCDXDXRX3YDXAXHEaC3dUQ0D0000F42e44e4IaBF5TdTLaC3dUQ7H7P9XCDXDXRX3YDX",
  "AXHE11F0100EaBF425TdTL7H7P9XCDXDXRX3YDXAXHEaC3dUQe610E0006C425TdTL7H7P9XCeO3D4DXDXRX3Y",
  "DXAXHE2FDC020HAg4F427H7P5TXHE9XCDXDg31XRX30A0007142010001442gJ17H7P040000442gJ17H7P040",
  "007442gJ17H7P1440100442gJ17H7P1440105442gJ17H7P1440100442gJ17H7P144010X102047123368238",
  "1343BA3A9YA23C3023DAC44A03DAZ4209AL229A7232A32362E2373R235A023431439730902315N22A0E22A",
  "552251022510225122237622262226302263H223B8434132A9230AQ22A4XC229BC208AV229AT229A0ZWlWW",
  "/ltxuWW+WX+/ltmWWYWuuXWuWWWXWWWWWWWWXuWbmWZWWXXWWunWaXmycXmWXmWiuWucXmuWicWXmZWiWWYaem",
  "WWXuWiWZWWrgrmWYWXnYWXaWXYah+kjWiWYrgsWbgL0aWYWWWWWWaeWaWWWWWWeWmWYXaYWeWeaWmYWWeWaWWm",
  "WXWWYWmaWeYaWWWWWWWWWWWWWWWYWmWWWWWWWYWeWmWWnYWaXWXWWXWYWWWWWeeWmaeWWWWaenWWWWaWeWWWWX",
  "WW00YWXeWWWWWoaWYmWWWWXaWeXXWoXWaaaYWeXWWbWYoWgeWqmXegYWWXYXfWXXWoWWWWeWYWXWeaWmXWYmXW",
  "aWegaenXYWoWoWemXeWWWXaaWWYaWYfWoaemWWWYWbWWWWamW00XWaZXmueWWYWecZXmmWaWWWWWWWWYWWWWWW",
  "WWWWWeWWmWXWWWWWWeWWWWWaYWWeWmWceWeYWmeXaYWWuXWcWWWWWWWWWeWaWXWaWWWmWWWWmWWWWWWWWWWmWW",
  "aWmWWYWWW00Xtv/yd////+hp/ul////yszlzz+xz/pppx/dz//q/wh/fl+o/zlhxt/zxzj/zy+Z+///d/xZz/l",
  "t+lycWXr/t/lZtkzzv+h+f/klyd///yttl/xt/hj+xtk////v/m////o//V000E6402568"]
@[expose] def ext_kissat_eliminate_variables : List (SigEntry × Nat) :=
  [(("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 568),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("kissat_elim_heap_push", [i64, i64, i32], [i64]), 144),
   (("kissat_elim_collect_neighbors", [i64, i32], [i64]), 120),
   (("kissat_eliminate_variable", [i64, i32], [i64]), 1240)]

@[expose] def hint_kissat_has_elim_candidates : x64Isa.Hints := _decH #[
  "920111B09593G1904063001400100381AB601430101481AB60C40400000eylWL0XWYXWW00mnWmY00aXW00k",
  "kz+/xV00000"]
@[expose] def ext_kissat_has_elim_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate : x64Isa.Hints := _decH #[
  "YC3E14010404340424041A0417072106000A0404000B0B01040B4420111B0904593G19040604142904140A",
  "04040D0D1G1015090A09A1080A0631060G0441200A01000A39111B0101291G0G2904D0014001003427E5D1",
  "4301014427EOI5D0400014427EOI5D1B401023427EOI0300016427EOIXJ1XLBXH014601017427EOIXJ1XLB",
  "XH0XO40700064427EYJDYK40400006427EYJDYK4YP5YN011601006427EYJDYK4YP5YN01160106442ZK4ZJD",
  "7E1040102542ZK4ZJD7EZU01150101442ZK4ZJD7E04000704029047K230A5209AYB22100231A32211XN202",
  "A0XmXcWpWWwYWcWXgrhWWgWYcWWWnu+WgmsWWWWaXpm50aWWYWaWWWWWYWWWWeYWaYWWWWWWWWWWWWa00bWeWa",
  "YYWWXWYmWWWXfWmWWWXXYXWXWWWWWamWWWW00YWeWWXWWWWWWWWWWeYWWWWWqWWWYWX00lxr/l/txx/+y/ul//",
  "/yb+/ll/yzxz/z/////Y/+///V00023402"]
@[expose] def ext_kissat_eliminate : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_scale_delta", [i64, i64], [i64]), 48),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1112),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 568),
   (("kissat_eliminate_variables", [i64, i64], [i64]), 1416),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1048)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_bve_collect_occurrences,
    hint_kissat_generate_resolvent_pair, hint_kissat_bve_weaken_clauses,
    hint_kissat_bve_commit_resolvents, hint_kissat_bve_extend_need, hint_kissat_bve_weaken_unit,
    hint_kissat_eliminate_variable, hint_kissat_eliminate_variable_score,
    hint_kissat_elim_heap_up, hint_kissat_elim_heap_down, hint_kissat_elim_heap_push,
    hint_kissat_elim_heap_pop, hint_kissat_elim_collect_neighbors,
    hint_kissat_eliminate_variables, hint_kissat_has_elim_candidates, hint_kissat_eliminate]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 40),
   (("kissat_delete_binary", [i64, i32, i32], []), 24),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 856),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 920),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 568),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("kissat_scale_delta", [i64, i64], [i64]), 48),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1112),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1048)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate
