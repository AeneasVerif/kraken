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
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbx), (.gpr Reg64.r13), (.gpr Reg64.rsi),
  (.gpr Reg64.rax), (.gpr Reg64.r9), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.r8),
  (.flag CondCode.nz), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.r12),
  (.gpr Reg64.rbp), (.gpr Reg64.r15), (.flag CondCode.z), (.gpr Reg64.r14), (.slot 0 .w64),
  (.flag CondCode.l), (.slot 1 .w64), (.slot 2 .w64), (.slot 4 .w64), (.slot 6 .w64),
  (.slot 5 .w64), (.slot 3 .w64), (.slot 23 .w64), (.slot 25 .w64), (.slot 26 .w64),
  (.slot 7 .w64), (.slot 27 .w64), (.slot 29 .w64), (.slot 30 .w64), (.slot 24 .w64),
  (.slot 8 .w64), (.slot 15 .w64), (.slot 14 .w64), (.slot 22 .w64), (.slot 12 .w64),
  (.slot 28 .w64), (.slot 21 .w64), (.slot 11 .w64), (.slot 9 .w64), (.slot 10 .w64),
  (.slot 17 .w64), (.slot 16 .w64), (.slot 13 .w64), (.slot 18 .w64), (.slot 19 .w64),
  (.slot 20 .w64)]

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

@[expose] def hint_kissat_bve_collect_occurrences : x64Isa.Hints := _decH #[
  "X0501112130435053606060748091A0B2805084A4B0B00240705052C0B052407274001400100014001006R",
  "66D7EF3D2B1254642006R66D7EF3D2B125464201040010230XmiWWudpuufmZpoL0XWmWWWeWWWWWWWWWW00m",
  "eYmWaXeaWYmXWWW00uYWWiXmeeWmfne00+/lw//tzlt/w/z///V000044025"]
@[expose] def ext_kissat_bve_collect_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_generate_resolvent_pair : x64Isa.Hints := _decH #[
  "YP5F191618020D1A003E00030A25350A052C01012A0G2G0124100700002C0G4A0132010F0A25350A052C04",
  "042A0G2G0420110705052C01012A0G2G01202A0B0A14240414042404140424041404240411040B07142404",
  "110700159074HB9D6F87IHD9F2457G201A4HB9D6F87IHD9FG2Q3OE240AmG201B4HB9D6F87IHD9FG2Q3OET0",
  "14BmG10834HB9D62053020274HB9D6F8HDY9FY722017Y020184HB9D6F8HDY9FY72YC1108Y010A3ZQ54HZP0",
  "0300005ZQ54HZP0B9D611501005ZQ54HZP0B9D6115010304046078B2301Y422100eXcWWpYifncWWWiZWuiW",
  "WucXmudWZnWmiWWucXmudWZnYL0mWYWWWWWWWWYWWWWWWaWWmmWXWWWWWaWaWWmmWXWWWWW00eWXeWWWWWWXfW",
  "WabWmYWWegXWmXWYWYmYWWegXWmXWYW00pWafvdaypWWWcWWaWWWiWWeWZmfmWWWWWiWWeWZmfmW00Z/d/yd//",
  "////yb//tr+/v//lhz+/z/x/u/v//lhz+/z/x/V00016402579"]
@[expose] def ext_kissat_generate_resolvent_pair : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_clauses : x64Isa.Hints := _decH #[
  "X55H1565051A15052E1A1E45053101050E050504010E0705053G2J1605090709070156060D074001500100",
  "842BK5F9H606I73JL1D8ZK101942BK5F9H606I73JLMD09ZK002A42BK5F9H606I73MDXCEJL18AZK10908303",
  "0510960489231A3232AI22A15221132230X2226282230322300dcWWcdWWWkdmbma/L0YWWWWWWWmYWWWWYWW",
  "WW00XWWWWfWeeXWWWWWeWeW00ZYaWWXmWXcWmWyWW00y////b/llz/////l/l/V00036402579"]
@[expose] def ext_kissat_bve_weaken_clauses : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 40),
   (("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_bve_commit_resolvents : x64Isa.Hints := _decH #[
  "b34E121D97190903050G0G0G0301080508070101AG0E050E2B0A163426060720001A040006063426060720",
  "001A040006063426060720001A040006063426060720001A040005040B07183428080721011A0401050700",
  "0F0A15340405050B05010A1708090708080907290628083101080A080B58050F07010B3G4G05050B050G05",
  "0B55080F071F07350503056F301G0G0501050728081A0908050721011A080124130407L00150010064H8E8",
  "MA2CD6N146010284H8E8MA2CD6NROQ308a000284HA2CDP9Q38M6NRO1F8G10294HXKE8MA2CD6NROQ3XGF09a",
  "0000AA2CDXKEP9Q3XGF4H8M6NRO15AG100AA2CDXKEP9Q3XGF4H8M6NRO15AG102BA2CDXKEP9Q3XGF4H8M6NR",
  "OXP50BG001BA2CDXKEP9Q3XGF4H8M6NROXP50BG001BA2CDXKEP9Q3XGF4H8M6NROXP50BG001BA2CDXKEP9Q3",
  "XGF4H8M6NROXP50BG003BA2CDXKEP9Q3XGF4H8M6NROa950BG00274H8MA2CD6NROQ307Y0000B4HQ3XKEaU0a",
  "UIaVK8MA2CD6NRO1FB2101B4HaUIaVKXKE8MA2CD6NROQ3b1F0Bm000034HQ3XKE032001D4HaU0aUIaVKXKE8",
  "MA2CD6NROQ3b1Fb640DbW0002G4HaU0aUIaVKXKE8MA2CD6NROQ3b1Fb74bB5b64bC10GnW0000G4HaU0aUIaV",
  "KXKE8MA2CD6NROQ3b1Fb74bB5b64bC10GnW0007K4HaU0aUIaVKXKE8MA2CD6NROQ3b1Fc48bP9b74c2PbQ6b6",
  "4bCLbB50KbXW000BA4H8E8MA2CD6NROQ3e00e510Ai000H0207812340D23637235AbH230332319XF2321023",
  "313221292211S2211C221292211I2230F2204A2303522300aWXmYiWauWXxavWsWWWXxWWWWlZmWWkuWkimWW",
  "WWWXuWWXcWxmWWfmcyWpWjuXcWxmYiXtWXmYkzmWWWW/+L0meWWXWWYWWWWWWWeaeWWemeXWeaaWWYWWWXWWYb",
  "WWWWeWWmWWmWWaWWWWeWWWWmWWWXWWWWWWWWWWWWWWW00eWWWWmWXXeWWWWWaWaWWaeaWmaYYWWXaWWWaXXWnW",
  "WeaWWeWWgWWYWWWWaWWWWeWWWWmWWqWmWWWmbeXWW00YWmWaWWeWWvWWaWWWWWvYWWWZWnWWcencaWWWWWWmyW",
  "WWYWfeXWWmYhWXWasWYWfiWaWomWaWcimemWmWW00X/d//t+/lzyl/////p/p//plt+/tvv//yp///tzz+z//l",
  "px/l//X+/x//z/t//x/l//t+//+d+///+Xnlz//V00076402579"]
@[expose] def ext_kissat_bve_commit_resolvents : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 216),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 296),
   (("kissat_assign_unit", [i64, i32], [.bool]), 232)]

@[expose] def hint_kissat_bve_extend_need : x64Isa.Hints := _decH #[
  "F49160A2505251A053505050508110730018001004A68954602814C2015A6895460D1185C1000yhW50mWWW",
  "W00eWWmWG0ckXu00dd/+/+V00000"]
@[expose] def ext_kissat_bve_extend_need : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_unit : x64Isa.Hints := _decH #[
  "O4G350B131H1A1505201A0045053101050002071105240405400150010234E545I03600074E545IHHF36F7",
  "D127Z610184E545IHHF36F7DK208Z600208306021093008XA22600imWXu+bmbeS0YWWWWWWWW00XWWWWeWeY",
  "10aWWauYWyWW00d//y////l/lxT00016402579"]
@[expose] def ext_kissat_bve_weaken_unit : List (SigEntry × Nat) :=
  [(("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eliminate_variable : x64Isa.Hints := _decH #[
  "i13507010008090602031D1H1F1515051515050512130135053606060748091A0B2805084A4B0B09210705",
  "052C0B052107271H0H0H0812130F0935053606060748091A0B2805084A4B0B09210705052C0B052107271G",
  "0G0G0G0G0G0A0A0508050B0A0612051A053505050B0B28281A08380808080915071A021H0A2606281A0836",
  "060909091507150G0G05050A050A0528190B090B1G0G0A2A58090819082A052A0535053515I70808082809",
  "081104280A580808280908180909080A08080A0508090929180G0G0H0B07090907030309050A5F2F074909",
  "0903031609070909090808072J0G09091B160B062A00040505050504045A060A061G2A0606A60942075207",
  "520759450805050H0F0F1808071505072A0505070BCG0G1311471G2402100B011G05350B0G041510013505",
  "31010637310D1A0707210501281G0708080831010807010A070301010B0H013909380F0G080732051A0709",
  "0907020G0717090B076939393905090B076905073F0F210A07010707010B07A5010B0735073105240405XM",
  "001500101KA0AK4ENQVRX0S5T9LFUHDEODPJMUVSX0BX1CX2QX3LX47X51X6KY0100OX0S4EHDA0AKXG6J4JMX",
  "43X22NQVR5T9LFUEODPUVSX0BX1CX2QX3LX47X5251OaW0200OX0S4EHDA0AKXG6J4JMX43X22NQVR5T9LFUEO",
  "DPUVSX0BX1CX2QX3LX47X5251OaW020BL4E5TNQVRX0SYUX6A0AK9LFUHDEODPJMUVSX0BX1CX2QX3LX47X511",
  "L2100QYUX6ZJ6Z1HA0AKZ7FZ63Z424ENQVRX0S5T9LFUHDEODPJMUVSX0BX1CX2QX3LX47X5251QaW0200QYUX",
  "6ZJ6Z1HA0AKZ7FZ63Z424ENQVRX0S5T9LFUHDEODPJMUVSX0BX1CX2QX3LX47X5251QaW020B64E5TNQVRX0Sb",
  "11062000M4E5TNQVRX0Sb11YUX6A0AK9LFUHDEODPJMUVSX0BX1CX2QX3LX47X50M2002Mb114EYUX6A0AKVR5",
  "T9LFUX0SHDEODPJMUVSX0BX1CX2QX3LX47X5NQ0MY0004Mb114EYUX6A0AKVR5T9LFUX0SHDEODPJMUVSX0BX1",
  "CX2QX3LX47X5NQ0MY0003MA0AKb11YUX64EVR5T9LFUX0SHDEODPJMUVSX0BX1CX2QX3LX47X5NQ1FMY0101Ob",
  "H2bF6b114EYUX6A0AKVR5T9LFUX0SHDEODPJMUVSX0BX1CX2QX3LX47X5NQ295Oe0203QbH2bF6b114EYU4YUX",
  "6A0AKVR5T9LFUX0SHDEODPJMUVSX0BX1CX2QX3LX47X5NQbV519Qm0102N4E5TX0SA0AKb11VRYUX6FUHDCX2B",
  "X1UVSX0JMQX3LX4NQ7X5EODP9LcIF19N2101PcMHcK2A0AKcIFb11YUX64EVR5T9LFUX0SHDEODPJMUVSX0BX1",
  "CX2QX3LX47X5NQ295Pm0201QcMHcK2A0AKcIFb11YUX64EVR5T9LFUX0SHDEODPJMUVSX0BX1CX2QX3LX47X5N",
  "QcP519Qm0102N4E5TX0SA0AKb11VRYUX6FUHDCX2BX1UVSX0JMQX3LX4dEX7NQ7X5EODP9L15N2100N4E5TX0S",
  "A0AKb11VRYUX6FUHDCX2BX1UVSX0JMQX3LX4dEX7NQ7X5EODP9L0N2002N4E5TX0SA0AKb11VRYUX6FUHDCX2B",
  "X1UVSX0JMQX3LX4dEX7NQ7X5EODP9L15N2102OFU4EHDCX2b11BX1UVSX0YUX6JMQX3LX4X0SA0AKVRdEX7NQ7",
  "X55TEODP9LdV50OmWW000184E5TX0SA0AKb11VRYUX608200264E5TX0SA0AKb1106200224E5T022002B4EFU",
  "5TX0SAKb11VRYUX6dEX7UVSX043HF8B4401MFU4EHDCX2b1IBX1UVSX0YUX6JMQX3LX4X0SAKVRdEX7NQ7X5eG",
  "X85TEODP0MmWW0003M4Ef1X9eSXAHDCX2b1IBX1UVSX0FUYUX6JMQX3LX4X0SAKVRdEX7NQ7X5eGX85T63HF85",
  "9MYWWW0602O4Ef1X9eSXAHDCX2b11BX1UVSX0FUYUX6JMQX3LX4X0SAKVRdEX7NQ7X5eGX85TfL4fLP53HF85O",
  "YWWW0500R4Ef1X9g4XBg0NeSXAHDCX2b11BX1UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1O",
  "53HF52RXWWWW0501X04Eg63g7Hg8Ff1X9g4XBg0NeSXAHDCX2b11BX1UVSX0FUYUX6fLPgA2JMQX3LX4X0SA0A",
  "KVRdEX7NQ7X5eGX85Tg1Og950X0mWWWW0000X0g63g7Hg8Fg95gA24Ef1X9g4XBg0NeSXAHDCX2b11BX1UVSX0",
  "FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1O0X0XWWWWW0002R4Ef1X9g4XBg0NeSXAHDCX2b11BX1",
  "UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1O53HF52RXWWWW0506X2NQQX3hGXChEXDLX4hBX",
  "Eh7HgS5gA2f1X9g4XBg0NeSXAHDCX2b11BX14EUVSX0FUYUX6fLPh48JM7X5eGX85TA0AKg1OX0SVRdEX73936",
  "X2aWWWW0301X3NQQX3hGXChEXDLX4hBXEh7HgS5gA2f1X9g4XBg0NeSXAHDCX2b11BX14EUVSX0FUYUX6fLPh4",
  "8JM7X5eGX85TA0AKg1OX0SVRdEX7hK613X3aWWWW0103X0g63g7Hg8FgS54Ef1X9g4XBg0NeSXAHDCX2b11BX1",
  "UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1OgA20X0mWWWW0006X8g63g7Hg8FgS54Ef1X9g4",
  "XBg0NeSXAHDCX2b11BX1UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1OgA2iC8j1XFj2XGiK9",
  "j3XEj0XCiVXDiUXH0X8amWWWW0002X7g63g7Hg8FgS54Ef1X9g4XBg0NeSXAHDCX2b11BX1UVSX0FUYUX6fLPJ",
  "MQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1OgA2iC8j1XFj2XGiK9j3XEj0XCiVXD0X7amWWWW0003R4Ef1X9g4X",
  "Bg0NeSXAHDCX2b11BX1UVSX0FUYUX6fLPJMQX3LX4X0SA0AKVRdEX7NQ7X5eGX85Tg1O53HF52RXWWWW0501B4",
  "EFUkS35TX0SA0AKb11VRYUX6dEX70B8003D4EFUkS35TX0SAKb11VRYUX6dEX7l6FU4UV0D800244EFUkS35T0",
  "4800734Em53m1D11301003m1D4EmA10300049nA54E5Tn04nFPNQn5LnG6n40094000A4EnAKnG6n04n2In405",
  "TnFPNQn5L15AY0109BnPD4EnAKnG6n04n2In405TnFPNQn5L0Ba0002GnPD4EnAKnG6n04n2In40oQHoM3p5Fo",
  "R1p785TnFPNQn5L15GaW0100GnPD4EnAKnG6n04n2In40oQHoM3p5FoR1p785TnFPNQn5L19GaW0105GnPD4En",
  "AKnG6n04n2In405TnFPNQn5LoQHoM3p5FoR1p780Ga0000GnPD4EnAKnG6n04n2In40oQHoM3p5FoR1p785TnF",
  "PNQn5L15GaW0100GnPD4EnAKnG6n04n2In40oQHoM3p5FoR1p785TnFPNQn5L15GaW010964E5Tn04nFPNQn5L",
  "06200084E5Tn04nFPNQn5LnG6n40158210084E5Tn04nFPNQn5LnG6n40158210Z402008243MA37622313D23",
  "NA223FA123UA023TA023PA12354123R50432126P343QA26N4233B383E934738C3O8041A03CAX423C1141AZ",
  "/////V3CA041AZ/////V3CA123C1F23C1141AZ/////V3CA323C1A226QZ722ACYQ23SAX4230144231210F22",
  "6C723L802301123015226P22214122A34439A235523BAE233C1221022210A223334361210043A835612231",
  "C2266422BB522655432A3010208A062A2210231G23DC462A22102310A3G53HA2A22102312226E2226GA22C",
  "NC22A2122A2122A2022AE362A221023122214362A2210231H23HA023IA023JA123G6843DA3K3062A221023",
  "1362A2210231262A22102319226K3226G1226H3226D6226J3226I462A2210231062A2210231062A2210231",
  "022A2722A2E2301422AR8223U4223T22231523010221062231D2301G202AXD426P2AQ8430A28N423216233",
  "11231AK2280822C0bV42AN212222A31x252XdWisWiWYrgsWWWWWcZmZyWXvvv+WWWWWauWkkWWWWkWXiiWfmy",
  "kkgXuYWXnYwmZmmmeeWWZWmmWWWWWWWjnsziZYWXzWWiamZWWWWZuXsWWWWWiWWWnmXocWW//wyyiiWaZmmXWW",
  "WWYmWWWWZniWmWWdYuWXuoWWWWWWWWWiZWWcXy+cYiWyygWWWucWWiZvyiauXvveqrgW10aWeWWWWWYaYWWWYW",
  "WeWWWWWWYYWmWWWWWWYWmWWmWWmWWWWWWWWWWmaeWaWWWWWWWWeeWWXWeaWmWWWWWWWeYaWWWWWXWeWYWWYaWW",
  "YWWYWWWYWWWWWXaWWWWWWWXWWWXWYWYWmWWWYWWWWWYaWWWWWWWWeWfWWmaeaWWWYWWWWWWWWWWWWmeWWWaWWW",
  "WWWWWWWWWWWW00YWbWWWWYnYXeWWXWWbWWWWWYnXeeeWoWWaXeeWWgWWgmXWWWWaWWWWYaWYmWWWWWXWaaaWWW",
  "aYWeWWWWWWWaXYWWWmnWqaWXWWXWWaXYomWWmWWWaWWWYWWWWWmmWWWWWmXXeaeWWbXWWYWYXYWWaWemXWaear",
  "YeoaYWqWXWgXWWqWeWWWWeaXeWYWqYWXeWmWWWWWWW40aWWaWmWWYWeWWWWfmXiWmuuusWeWWYWeWcaYWWXcWW",
  "aaWWmWcaWWWWWWmWWWWWWWWWWeWYYcuWWWWWWWmWWWWWWWamWWWWWWWWXvuWmWaeWWdWWWWyWmZmWWWWccYWWX",
  "WWWWWWWYWWWWWWvudWWWXpmiWayWWcWWWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqWWWWW00/////v/m//",
  "//ujxzl//y//m/////ujzdXl+x//tzdl//h//Y/z///+t/tl/xt/u//////yltmp///pv/d//////ttzx//++z",
  "+dt/yl/z//tyuW//+x///t///x////++/////+/zzlplw/ry//x/xzv//t/k/z/tdsrxkxtx+t/z/hz/+t/l//",
  "//ltzl/x+tx/zl+////////7000V6402579"]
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
  "YG222B041104350539090G1609074A010505274A000505010B141004350536060G1406074A000505274A09",
  "0505000B1B010B00050501052A112101011128071107040B0000040808010008081B080505056001500101",
  "36248A4113010156248A4Q6R92515020336248XI1103010156248XI1Y34Y46250502031Z35181010602046",
  "ZV230A0203AD22A0022A0022A08X051052A51052X251052A51052wZfmWWXyWlWmyymWdmXyYZpo60aWWWWWW",
  "WXWWeWWWWWWaWXWWWW00fYWWYWWYWWmWaaWWWeWYWWmmWW80ZWXeWWefWXWWeaYXWWigWXWmeaWXne00X/l/+b",
  "x//x/hvZ+u/tt///alxZ++///F000114"]
@[expose] def ext_kissat_eliminate_variable_score : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 24)]

@[expose] def hint_kissat_elim_heap_up : x64Isa.Hints := _decH #[
  "O421E000B0719180D25050B260E0E0A140421010B3B450A353000000033F9ID6I15341007F9ID6ISEH8Q68",
  "2157410242303XK22300ZWZiycWZXom50XWWWWWWWWW00mXXWXWeWb00XWXaaYmfWmW00//+/zz/z/XonV0001",
  "3402"]
@[expose] def ext_kissat_elim_heap_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_down : x64Isa.Hints := _decH #[
  "X64D1F000B0715140129090B2H0F0F00010B58080B2206072E0E0720070802063B282900010B3940000000",
  "33F5II6K19341008F5II6KH48D53SFQH3019843029X29F5II6KH48D53SFQH3826983050205632313E2301X",
  "R2231122100iWZcWcXmicWZXom50maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWmW00Z//v/+u/lxz/p/",
  "XonV00026402579"]
@[expose] def ext_kissat_elim_heap_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_push : x64Isa.Hints := _decH #[
  "Z442110H0B071F1334012000070B250D02050B07060E0021010B13050H0A190928080B3B410A310707030F",
  "0B0700040529090B1H0F0F05080B51010B2206072E0E0725070102063B212905080B3902030B0705060021",
  "010B1E03030A190928080B3B410A31A001D001041X0D0100034X0DX56X706I11481008X0DX56X706IXGHX6",
  "EXE3X12118810415D01000545DYE0YGK6I194810085DYE0YGK6IYF4YA3YPFYNH3589883029YV95DYE0YGK6",
  "IYF4YA3YPFYNH31269G30745DaB5aD06I114810085DaB5aD06IaM3aC6aKEa72118810904026008C4303311",
  "42211A22A0XM2270R231AXQ2270122A1XN22700iWjpmuWeiWWXmWiuWucXmuWeiWWWWiWjpmuWeiWWiXnom50",
  "aWWWWWWWWWWWWWWWYWmWWWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWX",
  "eWWb00aWammgXWaWWWmWceWeYWmeXWaWWWWaWammgXWaWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x",
  "/tt/tuiX/yl//nV00026402579"]
@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 56)]

@[expose] def hint_kissat_elim_heap_pop : x64Isa.Hints := _decH #[
  "XN35100G0715010107012D0A21010700230F0B0700160524040B2H0F0F09050B51010B2208072E0E072907",
  "0102083B212409050B3405070560015001026EK7I48D590540610012EK7I0210055EK7IX20X5POL145H100",
  "AEK7IX20X5POLX46U3KDXFFXDH3954AH302BXL4EK7IX20X5POLX46U3KDXFFXDH3128BX23085230A52311G2",
  "321M233AXR2212122A3422A1122A10XmWiuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXe",
  "WmYWaYG0eWmWceWeYWmeXaYWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuV00046402579"]
@[expose] def ext_kissat_elim_heap_pop : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_collect_neighbors : x64Isa.Hints := _decH #[
  "YK321F14151D111310080921010735053606060741081A0B2109010E0E2A3D0A072835050A05074A3G2G07",
  "2011070701010A070107074A073G072G07070720072715071A0B340454045404540421040B1735052107B0",
  "010001002J3LI1020100DDMN9NNM8MOLIJ372B49F5HHLFK205DXW0200DDMNNM8MOLIJ372B49F5HHLFKP510",
  "Dm0101FDMNNM8MOPPX76LIJ372B49F5HHLFDFK209FYW0200FDMNNM8MOPPX76LIJ372B49F5HHLFDFK209FYW",
  "0204HLIJ372B49F5HXOEXL9DMNNM8MOPPX76HLFKXVD201HYWX0202ILIJ372B49F5HXOEXL9DMNNM8MOPPX76",
  "HLFKXVDY3110IYWX010N3a30J3LI11301003a30J3LI11301004a30J3L5LI114010B02076923127A36C3583",
  "0332134A8433A2B4A2221N22A252221X6228082221XM22A0Y022A00vmWckvxdiuWWWXmWXmdWlWWWWWZWcdZ",
  "uWkWZpWufmZpmWrgL0eWYaWWWWWWWaeemXWmYWaWaXWWmWammeYaWYWWWWWWWWaWWW00aWXYWWWWWWWoaaeWqg",
  "XeYmYmqWgWYeeaXYWXeaWYmXWWYWWW00imXZcivpceWWWWmWWWXWWWWWWWXWWXWWWdWXmeeWmfnWWWW00Zp/zv",
  "//////+hptl+thzlw/wct/f/xlltyh/zlt/w/z//x///V00076402579"]
@[expose] def ext_kissat_elim_collect_neighbors : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate_variables : x64Isa.Hints := _decH #[
  "c63D151E111911100A0B0AA5080B07350735390EBB1A1G1G0A0F1G1A1A0G1H05271G2403110B051G030A0B",
  "0AA5010B0735070A45050G3G002H071A3A1G1G1701080G070103000700230A200007082F010B0705040828",
  "080B20010106010B50000B2D09072H0H072607000D093B202806010B38010703151G010B20080A3A00351G",
  "1A0G0H01271G2403100B011G170A0H0A0A400007211A3G0123070A2A5007370007000700075G011B0G2G2A",
  "15070005050B050A0B0AK5000B0755070A0B0AK5000B0755072A05X80015001008427D7K5X99TDXABEF908",
  "0000ABEF942J0H15X97D7K9TDXA15A0100ABEF942J0H15X97D7K9TDXA15A01064427D7K5X9353H40300842",
  "7D7K545X9XIE9TDXA453H080404842XIE9T7D7K5X9XSX6DXA1XE801049XIE429T7D7K5X9XSX6YEXEDXA090",
  "000A42YFHXIE9T7D7K5X9XSX6YEXEDXA15A0100AXIE429T7D7K5X9XSX6YEXEDXAYH50A0004A429T7D7KZ03",
  "5X9XSX6YEXEDXAXIE0A0000AZ03XIE429T7D7K5X9XSX6YEXEDXA15A0100AZ03XIE429T7D7K5X9XSX6YEXED",
  "XA15A01069427D7K5X9XSX6YEXE9TDXAXIE1490100B429F9T7D7KZ035X9XSX6YEXEDXAXIE24HB0201C429F",
  "9T7D7KZ035X9XSX6YEXEDXAXIEZPH14C01039427D7K5X9XIE9TDXAXSX6YEXE315L903008427D7K5X9XIE9T",
  "DXAXSX6213802009427D7K5X9XIE9TDXAXSX6YEXE213902009427D7K5X9XIEXSX6YEXE9TDXA25L90200942",
  "7D7K5X9XIEXSX6YEXE9TDXA25L90205BaBL425X9XSX6YEXE7D7K9TXIEDXAaA513B0102EaBL425X9XSX6YEX",
  "E7K9TXIEDXAaA5aPNaKPaO1aL80EXW0001CaBL425X9XSX6YEXE7K9TXIEDXAaA5aPNaKP0CXW0005FaBL425X",
  "9XSX6YEXE7K9TXIEDXAaAIaPNaKPbD5bFXBb3X218FnW0100KaBL425X9XSX6YEXE7K9TXIEDXAaAIaPNaKPbD",
  "5bFXBb3X2bE4b9FaV3bPObNM3618KnW0302LbV8aBL425X9XSX6YEXE7K9TXIEDXAaAIaPNaKPbD5bFXBb3X2b",
  "E4b9FaV3bPObNM30D9LXYW030BDdBI427D7K9TDXA5X9dSFXSX6YEXEXIEaBLdTP0D0000E42e3HdBI5X9dSFa",
  "BLdTP7D7K9TDXAXSX6YEXEXIE11E0100EdBI427D7K9TDXA5X9dSFXSX6YEXEXIEaBLdTPe510E0006B427D7K",
  "9TeNHDXA5X9dSFXSX6YEXEXIE253B0202C427D7K9TeNHDXA5X9dSFXSX6YEXEXIEeR315C0109AfR3427D7K5",
  "X9XIE9TDXAfQ1XSX60A0009142010001442gA17D7K040000442gA17D7K040007442gA17D7K1540100442gA",
  "17D7K1540106442gA17D7K1540100442gA17D7K154010XA0204812312823913437A3B6YA23C3323DAC44A0",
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
  "92011140A5A3G1A05073001500100381A4601530101481A460C50400000eylWL0XWYXWW00mnWmY00aXW00k",
  "kz+/xV00000"]
@[expose] def ext_kissat_has_elim_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate : x64Isa.Hints := _decH #[
  "YG3E150105051511051105051B0318082107000B050500040401050431052011140A055A3G1A050705152A",
  "05150B03050D0D1G10160A0B0AA1090B0731070G054110000B01000B3A111401012A1G0G2A05D001500100",
  "3427E5D15301014427EO35D0400014427EO35D14401023427EO30300016427EO3XJ1XL4XH015601017427E",
  "O3XJ1XL4XH0XO50700064427EYJDYK50400006427EYJDYK5YP6YN011601006427EYJDYK5YP6YN011601064",
  "42ZK5ZJD7E1040102542ZK5ZJD7EZU01150101442ZK5ZJD7E04000404026048Z8230A22210XN202A0XmXcW",
  "pWWgYWcWXgrhWWgWYcWWWnu+WgmoWWWWaWom50aWWYWaWWWWWYWWWWeYWaYWWWWWWWWWWWWa00bWeWaYYWWXWY",
  "mWWWXfWmWWWXXYXWXWWWWWamWWWW00YWeWWXWWWWWWWWWWeYWWWWWqWWWYWX00lxr/l/txx/+y/ul///yb+/ll",
  "/yzxz/z/////Y/+///V000144025"]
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
