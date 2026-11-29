module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rcx, Reg64.r12, Reg64.rdx, Reg64.rbx, Reg64.r13, Reg64.rsi, Reg64.r14,
  Reg64.rdi, Reg64.r15, Reg64.rax, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[CondCode.z]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbx), (.gpr Reg64.r13), (.gpr Reg64.rax),
  (.gpr Reg64.r9), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.flag CondCode.nc), (.gpr Reg64.rsi), (.flag CondCode.g), (.gpr Reg64.r12), (.gpr Reg64.rbp),
  (.gpr Reg64.r15), (.flag CondCode.z), (.gpr Reg64.r14), (.slot 0 .w64), (.flag CondCode.l),
  (.slot 1 .w64), (.slot 2 .w64), (.slot 4 .w64), (.slot 6 .w64), (.slot 5 .w64),
  (.slot 3 .w64), (.slot 23 .w64), (.slot 25 .w64), (.slot 26 .w64), (.slot 7 .w64),
  (.slot 27 .w64), (.slot 29 .w64), (.slot 30 .w64), (.slot 24 .w64), (.slot 8 .w64),
  (.slot 15 .w64), (.slot 14 .w64), (.slot 22 .w64), (.slot 12 .w64), (.slot 28 .w64),
  (.slot 21 .w64), (.slot 11 .w64), (.slot 9 .w64), (.slot 10 .w64), (.slot 17 .w64),
  (.slot 16 .w64), (.slot 13 .w64), (.slot 18 .w64), (.slot 19 .w64), (.slot 20 .w64)]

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
  "YA5F181517020D19003E0003092434093C01390G2G012B1006003C0G490132010F092434093C0B390G2G0B",
  "201106043C01390G2G0120290A091B2B2B3B2B3B2B3B210B0A061B2B210600149074HB8D5F77IHD9F2B47X",
  "G201A4HB8D5F77IHD9FG2Q3OE2B0ArG201B4HB8D5F77IHD9FG2Q3OET01BBrG10834HB8D52043020274HB8D",
  "5F7HDY9FY722017YG20184HB8D5F7HDY9FY72YC1108YG10A3ZQ44HZP00300005ZQ44HZP0B8D511501005ZQ",
  "44HZP0B8D5115010304046078B2301Y422100eXsWWxpkjvsWWWiZWykWWucXuydWZnWmkWWucXuydWZnYL0mW",
  "YWWWWWWWWYWWWWWWaWWmmWXWWWWWaWaWWmmWXWWWWW00eWXeWWWWWWXfWWabWmYWWegXWmXWYWYmYWWegXWmXW",
  "YW00pWafvdaypWWWcWWaWWWiWWeWZmfmWWWWWiWWeWZmfmW00Z/d/yd//////yb//tr+/v//lhz+/z/x/u/v//",
  "lhz+/z/x/V00016402579"]
@[expose] def ext_kissat_generate_resolvent_pair : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_clauses : x64Isa.Hints := _decH #[
  "X25H14640419143E1964043101040E04040B010E06044G2J1504080608060155050D064001400100842BK5",
  "F9H606I73JL1D8dK101942BK5F9H606I73JLMD09dK002A42BK5F9H606I73MDXCEJL17AxK10908303051096",
  "0489231A3232AI22A15221132230X2226282230322300dcWWcdmWWkdubua/L0YWWWWWWWmYWWWWYWWWW00XW",
  "WWWfWeeXWWWWWeWeW00ZYaWWXmWXcWmWyWW00y////b/llz/////l/l/V00036402579"]
@[expose] def ext_kissat_bve_weaken_clauses : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 40),
   (("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_bve_commit_resolvents : x64Isa.Hints := _decH #[
  "aV4E121D96180803040G0G0G0301070407060101AG1E0E2A09153B2505062000190B00054B250506200019",
  "0B00054B2505062000190B00054B2505062000190B00040B0A06173B2707062101190B010406000F09143B",
  "0B04040A04010916070806070708062805270731010709070A57040F06010A3G4G04040A040G040A54070F",
  "061F06340403046F301G0G040104062707190807040621011907012B130B06L00140010064H8E8MA2CD6N1",
  "B6010284H8E8MA2CD6NROQ308a000284HA2CDP8Q38M6NRO1F8G10294HXKE8MA2CD6NROQ3XGF09a0000AA2C",
  "DXKEP8Q3XGF4H8M6NRO14AG100AA2CDXKEP8Q3XGF4H8M6NRO14AG102BA2CDXKEP8Q3XGF4H8M6NROXP40BG0",
  "01BA2CDXKEP8Q3XGF4H8M6NROXP40BG001BA2CDXKEP8Q3XGF4H8M6NROXP40BG001BA2CDXKEP8Q3XGF4H8M6",
  "NROXP40BG003BA2CDXKEP8Q3XGF4H8M6NROa940BG00274H8MA2CD6NROQ307Y0000B4HQ3XKEaU0aUIaVK8MA",
  "2CD6NRO1FBQ101B4HaUIaVKXKE8MA2CD6NROQ3b1F0Bm200034HQ3XKE032001D4HaU0aUIaVKXKE8MA2CD6NR",
  "OQ3b1Fb6B0DbW6002G4HaU0aUIaVKXKE8MA2CD6NROQ3b1Fb7BbB4b6BbC10GnW6000G4HaU0aUIaVKXKE8MA2",
  "CD6NROQ3b1Fb7BbB4b6BbC10GnW6007K4HaU0aUIaVKXKE8MA2CD6NROQ3b1Fc47bP8b7Bc2PbQ5b6BbCLbB40",
  "KbXW600BA4H8E8MA2CD6NROQ3e00e510Ay000H0207812340D23637235AbH230332319XF232102331322129",
  "2211S2211C221292211I2230F2204A2303522300aWXmYiWauWXxavWsWWWXxWWWWlZmWWkuWkimWWWWWXuWWX",
  "cWxmWWfmc+WpWjyXcWxuYiXtWXoYkzmWWWW/+L0meWWXWWYWWWWWWWeaeWWemeXWeaaWWYWWWXWWYbWWWWeWWm",
  "WWmWWaWWWWeWWWWmWWWXWWWWWWWWWWWWWWW00eWWWWmWXXeWWWWWaWaWWaeaWmaYYWWXaWWWaXXWnWWeaWWeWW",
  "gWWYWWWWaWWWWeWWWWmWWqWmWWWmbeXWW00YWmWaWWeWWvWWaWWWWWvYWWWZWnWWcencaWWWWWWmyWWWYWfeXW",
  "WmYhWXWasWYWfiWaWomWaWcimemWmWW00X/d//t+/lzyl/////p/p//plt+/tvv//yp///tzz+z//lpx/l//X+",
  "/x//z/t//x/l//t+//+d+///+Xnlz//V00076402579"]
@[expose] def ext_kissat_bve_commit_resolvents : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_bve_extend_need : x64Isa.Hints := _decH #[
  "D4815092434194404040407110630017001004A5885B602714C2015A5885B60D1175C1000+hm50mWWWW00e",
  "WWmWG0ckXu00dd/+/+V00000"]
@[expose] def ext_kissat_bve_extend_need : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_unit : x64Isa.Hints := _decH #[
  "M4G340A131H19143019540431010400020611042B0B04400140010234E5B5I03600074E5B5IHHF36F7D127",
  "Z610184E5B5IHHF36F7DK208Z600208306021093008XA22600imWXu/bubeS0YWWWWWWWW00XWWWWeWeY10aW",
  "WauYWyWW00d//y////l/lxT00016402579"]
@[expose] def ext_kissat_bve_weaken_unit : List (SigEntry × Nat) :=
  [(("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eliminate_variable : x64Isa.Hints := _decH #[
  "hD3406010007080502031D1H1F1414041414040412134404350505064708190A2704594A0A082106043C0A",
  "042106261H0H0H0712130F4404350505064708190A2704594A0A082106043C0A042106261G0G0G0G0G0G09",
  "090407040A09051204194404040A0A2727194707070708140619021H0925371945050808081406140G0G04",
  "040904090427180A080A1G0G0929570807272939414014I60707370807110B270957073708071708080709",
  "07070904070838170G0G0H0A0608080603030804095F2F0648080803031508060808080707062J0G08081A",
  "150A0529000B040404040B690509051G290505A50842065206520658440704040H0F0F2706140406290404",
  "060ACG0G1311461G2B02100A011G04340A0G0B141001340431010536310D1906062104371G060707073101",
  "07060109060301010A0H013808370F0G070632041906080806020G0616080A066838383804080A06680406",
  "3F0F210906010606010A06A4010A06340631042B0B04XM001400101KA0AK4ENQVRX0S5T9LFUHDEODPJMUVS",
  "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",
  "Hg8FgS44Ef1X9g4XBg0NeSXAHDCX2b11BX1UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1OgA",
  "2iC7j1XFj2XGiK8j3XEj0XCiVXDiUXH0X8am+WbW0002X7g63g7Hg8FgS44Ef1X9g4XBg0NeSXAHDCX2b11BX1",
  "UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1OgA2iC7j1XFj2XGiK8j3XEj0XCiVXD0X7am+Wb",
  "W0003R4Ef1X9g4XBg0NeSXAHDCX2b11BX1UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1O53H",
  "F42RXXyWg0501B4EFUkS35TX0SA0AKb11VRYUX6dEX70BhO003D4EFUkS35TX0SAKb11VRYUX6dEX7l6FUBUV0",
  "DbO00244EFUkS35T04800734Em53m1D11301003m1D4EmA10300049nA44E5Tn0BnFPNQn5LnG5n40094000A4",
  "EnAKnG5n0Bn2In405TnFPNQn5L14AY0109BnPD4EnAKnG5n0Bn2In405TnFPNQn5L0Ba0002GnPD4EnAKnG5n0",
  "Bn2In40oQHoM3p5FoR1p775TnFPNQn5L14GaW0100GnPD4EnAKnG5n0Bn2In40oQHoM3p5FoR1p775TnFPNQn5",
  "L18GaW0105GnPD4EnAKnG5n0Bn2In405TnFPNQn5LoQHoM3p5FoR1p770Ga0000GnPD4EnAKnG5n0Bn2In40oQ",
  "HoM3p5FoR1p775TnFPNQn5L14GaW0100GnPD4EnAKnG5n0Bn2In40oQHoM3p5FoR1p775TnFPNQn5L14GaW010",
  "964E5Tn0BnFPNQn5L06200084E5Tn0BnFPNQn5LnG5n40148210084E5Tn0BnFPNQn5LnG5n40148210Z20200",
  "8243MA37622313D23NA223FA123UA023TA023PA12354123R5463QA26N2AP4633B32121P383E934738C3O80",
  "41A03CAX423C1141AZ/////V3CA041AZ/////V3CA123C1F23C1141AZ/////V3CA323C1E226QZ322ACYQ23S",
  "AX4230144231210F226C723L80230112301842A426P5221342235E43B33911233C1221022210A223334361",
  "210043A835612231C2266422BB522655432A3010208A062A2210231G23DC462A22102310A3G53HA2A22102",
  "312226E2226GA22CNC22A2122A2122A2022AE362A221023122214362A2210231H23HA023IA023JA123G684",
  "3DA3K3062A2210231362A2210231262A22102319226K3226G1226H3226D6226J3226I462A2210231062A22",
  "10231062A2210231022A2722A2E2301422AR8223U4223T22231523010221062231D2301G202AXD426P2AQ8",
  "430A28N42321623311231AK2280822C0bV42AN212222A31x252XdWisWiWYrgsWWWWWcZmZyWXvvv+WWWWWau",
  "WkkWWWWkWXkiWfmykkgXuYWXnYwmZmmmeeWWZWnmWWWWWWWjnsziZYWXzmWiamZWWWWZuXsWWWWWkWWWnuXodW",
  "W//w++kiWiZmmXWWWWYmWWWWZvkWmWWdouWXyoWWWWWWWWWiZmWcXy/cYiWy+gWWWudWWiZv+iauXvzeqrgW10",
  "aWeWWWWWYaYWWWYWWeWWWWWWYYWmWWWWWWYWmWWmWWmWWWWWWWWWWmaeWaWWWWWWWWeeWWXWeaWmWWWWWWWeYa",
  "WWWWWXWeWYWWYaWWYWWYWWWYWWWWWXaWWWWWWWXWWWXWYWYWmWWWYWWWWWYaWWWWWWWWeWfWWmaeaWWWYWWWWW",
  "WWWWWWWmeWWWaWWWWWWWWWWWWWWW00YWbWWWWYnYXeWWXWWbWWWWWYnXeeeWoWWaXeeWWgWWgmXWWWWaWWWWYa",
  "WYmWWWWWXWaaaWWWaYWeWWWWWWWaXYWWWmnWqaWXWWXWWaXYomWWmWWWaWWWYWWWWWmmWWWWWmXXeaeWWbXWWY",
  "WYXYWWaWemXWaearYeoaYWqWXWgXWWqWeWWWWeaXeWYWqYWXeWmWWWWWWW40aWWaWmWWYWeWWWWfmXiWmuuusW",
  "eWWYWeWcaYWWXcWWaaWWmWcaWWWWWWmWWWWWWWWWWeWYYcuWWWWWWWmWWWWWWWamWWWWWWWWXvuWmWaeWWdWWW",
  "WyWmZmWWWWccYWWXWWWWWWWYWWWWWWvudWWWXpmiWayWWcWWWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqW",
  "WWWW00/////v/m////ujxzl//y//m/////ujzdXl+x//tzdl//h//Y/z///+t/tl/xt/u//////yltmp///pv/",
  "d//////ttzx//++z+dt/yl/z//tyuW//+x///t///x////++/////+/zzlplw/ry//x/xzv//t/k/z/tdsrxkx",
  "tx+t/z/hz/+t/l////ltzl/x+tx/zl+////////7000V6402579"]
@[expose] def ext_kissat_eliminate_variable : List (SigEntry × Nat) :=
  [(("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool]), 88),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 696),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 888),
   (("kissat_generate_resolvent_pair", [i64, i32, i32, i32], [.bool]), 56),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool]), 120),
   (("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]), 408),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312)]

@[expose] def hint_kissat_eliminate_variable_score : x64Isa.Hints := _decH #[
  "YE222A0B11440438080G150806490104042649000404010A1B10440435050G1B0506490004042649080404",
  "000A1A010A0004040104291121010111270611060B0A00000B0707010007071A0704040460014001013624",
  "7AB113410156247ABQ5R82415420336247XI1103010156247XI1Y3BY45240502031Z34171010602046ZV23",
  "0A0203AD22A0022A0022A08X051052A51052X251052A51052wZfmWWXyWlWmy+mWdmXyYZpw60aWWWWWWWXWW",
  "eWWWWWWaWXWWWW00fYWWYWWYWWmWaaWWWeWYWWmmWW80ZWXeWWefWXWWeaYXWWigWXWmeaWXne00X/l/+bx//x",
  "/hvZ+u/tt///alxZ++///F000114"]
@[expose] def ext_kissat_eliminate_variable_score : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 24)]

@[expose] def hint_kissat_elim_heap_up : x64Isa.Hints := _decH #[
  "O421E000A0618170D24040A250E0E091B0B21010A3A4409343000000033F8ID6I14341007F8ID6ISEH7Q58",
  "2147410242303XK22300ZWZiycWZXom50XWWWWWWWWW00mXXWXWeWb00XWXaaYmfWmW00//+/zz/z/XonV0001",
  "3402"]
@[expose] def ext_kissat_elim_heap_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_down : x64Isa.Hints := _decH #[
  "X64D1F000A06141B0128080A2H0F0F00010A57070A2205062E0E0620060702053A272800010A3840000000",
  "33F4II6K18341008F4II6KHB8D53SFQH3018843029X28F4II6KHB8D53SFQH3725983050205632313E2301X",
  "R2231122100iWZcWcXmicWZXom50maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWmW00Z//v/+u/lxz/p/",
  "XonV00026402579"]
@[expose] def ext_kissat_elim_heap_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_push : x64Isa.Hints := _decH #[
  "Z442110H0A061F133B012000060A240D02040A06050E0021010A13040H09180827070A3A4109310606030F",
  "0A06000B0428080A1H0F0F04070A51010A2205062E0E0624060102053A212804070A3802030A0604050021",
  "010A1E030309180827070A3A410931A001D001041X0D0100034X0DX55X706I11481008X0DX55X706IXGHX6",
  "EXE3X12118810415D01000545DYE0YGK6I184810085DYE0YGK6IYFBYA3YPFYNH3478883029YV85DYE0YGK6",
  "IYFBYA3YPFYNH31259G30745DaB4aD06I114810085DaB4aD06IaM3aC5aKEa72118810904026008C4303311",
  "42211A22A0XM2270R231AXQ2270122A1XN22700iWjpmuWeiWWXmWiuWucXmuWeiWWWWiWjpmuWeiWWiXnom50",
  "aWWWWWWWWWWWWWWWYWmWWWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWX",
  "eWWb00aWammgXWaWWWmWceWeYWmeXWaWWWWaWammgXWaWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x",
  "/tt/tuiX/yl//nV00026402579"]
@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 56)]

@[expose] def hint_kissat_elim_heap_pop : x64Isa.Hints := _decH #[
  "XN34100G0614010106012D0921010600230F0A060015042B0B0A2H0F0F08040A51010A2207062E0E062806",
  "0102073A212B08040A3B04060460014001026EK7I47D4905B0610012EK7I0210055EK7IX20X5POL1B5H100",
  "AEK7IX20X5POLX45U3KDXFFXDH384BAH302BXLBEK7IX20X5POLX45U3KDXFFXDH3127BX23085230A52311G2",
  "321M233AXR2212122A3422A1122A10XmWiuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXe",
  "WmYWaYG0eWmWceWeYWmeXaYWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuV00046402579"]
@[expose] def ext_kissat_elim_heap_pop : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_collect_neighbors : x64Isa.Hints := _decH #[
  "YF321F1B141D11131007082101063404350505064107190A2108010E0E293D0906273404090406493G2G06",
  "201106060101090601060649063G062G0606062006261406190A3B6B6B6B310B0A16343106B0010001002J",
  "3LI1020100DDMN8NNM7MOLIJ372BB9F5HHLFK204DXWO200DDMNNM7MOLIJ372BB9F5HHLFKP410DmC101FDMN",
  "NM7MOPPX75LIJ372BB9F5HHLFDFK208FYWC200FDMNNM7MOPPX75LIJ372BB9F5HHLFDFK208FYWC204HLIJ37",
  "2BB9F5HXOEXL8DMNNM7MOPPX75HLFKXVD201HYZX0202ILIJ372BB9F5HXOEXL8DMNNM7MOPPX75HLFKXVDY31",
  "10IYZX010N3a30J3LI11301003a30J3LI11301004a30J3L4LI114010B02076923127A36C35830332134A84",
  "33A2B4A2221N22A252221X6228082221XM22A0Y022A00zmWdkzxtkuWWWXmWXmdWlWWWWWZWcdZuWkWZpWufm",
  "ZpmWrgL0eWYaWWWWWWWaeemXWmYWaWaXWWmWammeYaWYWWWWWWWWaWWW00aWXYWWWWWWWoaaeWqgXeYmYmqWgW",
  "YeeaXYWXeaWYmXWWYWWW00imXZcivpceWWWWmWWWXWWWWWWWXWWXWWWdWXmeeWmfnWWWW00Zp/zv//////+hpt",
  "l+thzlw/wct/f/xlltyh/zlt/w/z//x///V00076402579"]
@[expose] def ext_kissat_elim_collect_neighbors : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate_variables : x64Isa.Hints := _decH #[
  "c63D141E11181110090A09A4070A06340634380EBA191G1G090F1G19190G1H04261G2B03110A041G03090A",
  "09A4010A0634060944040G3G002H0619391G1G1601070G0601030006002309200006072F010A06040B0727",
  "070A20010105010A50000A2D08062H0H062506000D083A202705010A37010603141G010A2007093900341G",
  "190G0H01261G2B03100A011G16090H090940000621193G01230609295006360006000600065G011A0G2G29",
  "14060004040A04090A09K4000A065406090A09K4000A0654062904X80014001008427D7K5X99TDXABEF808",
  "0000ABEF842J0H15X97D7K9TDXA14A0100ABEF842J0H15X97D7K9TDXA14A01064427D7K5X9343H40300842",
  "7D7K5B5X9XIE9TDXA443H080404842XIE9T7D7K5X9XSX6DXA1XE801049XIE429T7D7K5X9XSX6YEXEDXA090",
  "000A42YFHXIE9T7D7K5X9XSX6YEXEDXA14A0100AXIE429T7D7K5X9XSX6YEXEDXAYH40A0004A429T7D7KZ03",
  "5X9XSX6YEXEDXAXIE0A0000AZ03XIE429T7D7K5X9XSX6YEXEDXA14A0100AZ03XIE429T7D7K5X9XSX6YEXED",
  "XA14A01069427D7K5X9XSX6YEXE9TDXAXIE1B90100B429F9T7D7KZ035X9XSX6YEXEDXAXIE2BHB0201C429F",
  "9T7D7KZ035X9XSX6YEXEDXAXIEZPH1BC01039427D7K5X9XIE9TDXAXSX6YEXE314L903008427D7K5X9XIE9T",
  "DXAXSX6213802009427D7K5X9XIE9TDXAXSX6YEXE213902009427D7K5X9XIEXSX6YEXE9TDXA24L90200942",
  "7D7K5X9XIEXSX6YEXE9TDXA24L90205BaBL425X9XSX6YEXE7D7K9TXIEDXAaA413B0102EaBL425X9XSX6YEX",
  "E7K9TXIEDXAaA4aPNaKPaO1aL70EXW0001CaBL425X9XSX6YEXE7K9TXIEDXAaA4aPNaKP0CXW0005FaBL425X",
  "9XSX6YEXE7K9TXIEDXAaAIaPNaKPbD4bFXBb3X217FnW0100KaBL425X9XSX6YEXE7K9TXIEDXAaAIaPNaKPbD",
  "4bFXBb3X2bEBb9FaV3bPObNM3517KnW0302LbV7aBL425X9XSX6YEXE7K9TXIEDXAaAIaPNaKPbD4bFXBb3X2b",
  "EBb9FaV3bPObNM30D8LXYW030BDdBI427D7K9TDXA5X9dSFXSX6YEXEXIEaBLdTP0D0000E42e3HdBI5X9dSFa",
  "BLdTP7D7K9TDXAXSX6YEXEXIE11E0100EdBI427D7K9TDXA5X9dSFXSX6YEXEXIEaBLdTPe510E0006B427D7K",
  "9TeNHDXA5X9dSFXSX6YEXEXIE243B0202C427D7K9TeNHDXA5X9dSFXSX6YEXEXIEeR314C0109AfR3427D7K5",
  "X9XIE9TDXAfQ1XSX60A0009142010001442gA17D7K040000442gA17D7K040007442gA17D7K1440100442gA",
  "17D7K1440106442gA17D7K1440100442gA17D7K144010XA0204812312823913437A3B6YA23C3323DAC44A0",
  "3DAYV206A841A032AD226B4233162365E23833230AE23A89235112343X72215A22381221A022A0022A0022",
  "A0022A0022562222102221H22676230A0209A0233AX422A3122A0622A0141113210411132132219E2267B4",
  "11132104111321P226BX1226B0XmdmWltxzyWWXyWZz+/lWWWWmccWecWWWWWmWWWWWWXusXmWWmmWiemYWukZ",
  "WmWWuWciWiZWuiWcZWWuXmcWWXYaeWWdWuWcWXgrhWWWmWiemWfWWenY/ppeZWWrgrmWbgL0YWXWWWWWWWemWe",
  "WWWWWWYWaWWmfWmYWmaYWeXWWaWaYWmXWeYWaXYWWWWWWWWWWWWWWWXWeWWWWWWWXWaWeWWenWYWmeWYWaWWWW",
  "WYYWaXYWWWWfYaeWWWXWYWWWWWXWW00XWWqWWWWWbaeWbWWWWWXfWYWeeameXWeYXWaWmWYmYXWeWqbXWWWnWq",
  "mWmmfWWWWaWXWWmaYWeWmXeWmYWabYaemnWeaWnWYmWWWXfXWWWnWWoeanYaWWWWmXeWWWWqmW00mYXmuiaWWW",
  "aWmicZXWWXWWWWWWWWWWWWWWWWWWWWeYWmWWWWWaWWWWWYXWWaWeWZaWaXWeaWoXWWiWmZWWWWWWWWXWeWYWeW",
  "WXWWWWWaWWWWWWWWWWaWWXWaWWWmWWW00xy/+Z/////mtd/m/////ybth/lls/ly/dvz/p+//wlxz/l+trzx/+",
  "z+s/++lX/l//p/zn+/tx/d+ZWWw/x/tnxtk+y/lp+y/ul///ybzx/+z/wxlszxt///+lyd///+Y//V000E6402",
  "579"]
@[expose] def ext_kissat_eliminate_variables : List (SigEntry × Nat) :=
  [(("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 520),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312),
   (("kissat_elim_heap_push", [i64, i64, i32], [i64]), 136),
   (("kissat_elim_collect_neighbors", [i64, i32], [i64]), 104),
   (("kissat_eliminate_variable", [i64, i32], [i64]), 1192)]

@[expose] def hint_kissat_has_elim_candidates : x64Isa.Hints := _decH #[
  "920111B09593G1904063001400100381AB601430101481AB60C40400000eylWL0XWYXWW00mnWmY00aXW00k",
  "kz+/xV00000"]
@[expose] def ext_kissat_has_elim_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate : x64Isa.Hints := _decH #[
  "YC3E14010404340424041A0317072106000A0404000B0B01040B4420111B0904593G19040604142904140A",
  "03040D0D1G1015090A09A1080A0631060G0441200A01000A39111B0101291G0G2904D0014001003427E5D1",
  "4301014427EO35D0400014427EO35D1B401023427EO30300016427EO3XJ1XLBXH014601017427EO3XJ1XLB",
  "XH0XO40700064427EYJDYK40400006427EYJDYK4YP5YN011601006427EYJDYK4YP5YN01160106442ZK4ZJD",
  "7E1040102542ZK4ZJD7EZU01150101442ZK4ZJD7E04000404026048Z8230A22210XN202A0XmXcWpWWwYWcW",
  "XgrhWWgWYcWWWnu+WgmsWWWWaXpm50aWWYWaWWWWWYWWWWeYWaYWWWWWWWWWWWWa00bWeWaYYWWXWYmWWWXfWm",
  "WWWXXYXWXWWWWWamWWWW00YWeWWXWWWWWWWWWWeYWWWWWqWWWYWX00lxr/l/txx/+y/ul///yb+/ll/yzxz/z/",
  "////Y/+///V000144025"]
@[expose] def ext_kissat_eliminate : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 72),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("kissat_scale_delta", [i64, i64], [i64]), 40),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 808),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 520),
   (("kissat_eliminate_variables", [i64, i64], [i64]), 1368),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 744)]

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
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_assign_unit", [i64, i32], [.bool]), 232),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 696),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 888),
   (("kissat_defrag_vectors_impl", [i64], []), 136),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 312),
   (("f64u_mul", [i64, i64], [i64]), 24),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 520),
   (("kissat_nlogpown", [i64, i64], [i64]), 72),
   (("kissat_scale_delta", [i64, i64], [i64]), 40),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 808),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 744)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate
