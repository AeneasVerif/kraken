module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X29)), (XRegOrSp.reg (XReg.X28)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X6)), (XRegOrSp.reg (XReg.X5)),
  (XRegOrSp.reg (XReg.X13))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[LeanQbe.T.Arm64.ArmCond.eq]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.gpr (XRegOrSp.reg (XReg.X8))), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X1))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X11))), (.gpr (XRegOrSp.reg (XReg.X10))),
  (.gpr (XRegOrSp.reg (XReg.X12))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.flag LeanQbe.T.Arm64.ArmCond.lt),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 0 .w64),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.slot 1 .w64), (.slot 16 .w64), (.slot 4 .w64),
  (.slot 17 .w64), (.slot 10 .w64), (.slot 13 .w64), (.slot 18 .w64), (.slot 20 .w64),
  (.slot 6 .w64), (.slot 11 .w64), (.slot 19 .w64), (.slot 15 .w64), (.slot 12 .w64),
  (.slot 14 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 9 .w64), (.slot 5 .w64),
  (.slot 3 .w64), (.slot 2 .w64)]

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

@[expose] def hint_kissat_bve_collect_occurrences : armIsa.Hints := _decH #[
  "U50111213340404350505064007180920043718370A093B06043C093B06264001B0011001B001106R56D7E",
  "F3D2B124B642206R56D7EF3D2B124B642200XukWWyZoyufmZnwL0XWmWWWeWWWWWWWWWW00meYmWaXeaWYmXW",
  "WW00uYWWiXmeeWmfne00+/lw//tzlt/w/z///V00000"]
@[expose] def ext_kissat_bve_collect_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_generate_resolvent_pair : armIsa.Hints := _decH #[
  "YN5F1017120B03184G1H0H085D080506210C0I2I080J0506110J05063K05060D2B0C0J484H1101085B080E",
  "06250C0G2G080J0E06150J0E063D0E060E2B0C0D2D080J1B0J3D280A084E2E3E2E3E2E3E2B0E0A064E2B06",
  "0D1570744B0D7F27EH39F2KB7XG211A44B0D7F27EH39FOGGBRH2K5AjG23C344B0D72D530212744B0D7YCHF",
  "2H3YF12DE7X823E3a4544a3D0340005a4544a3DB0D71B541105a4544a3DB0D71B541100XWcyWZkjvtcyWWX",
  "uaXmuWdWXWWuiWkWtoXWiWZmWmWicWdWhvYL0YWWeWWWWWWWWeWWWWWWaWYWaWWWmWWWWWeWYWXWYWWWeWWWWW",
  "00XWWbWWWWWWWbaWWmqYWYWXaYgXWfWaWaWbWXWWoXbWmamYWYW00YiWndaypoiWWWuWWmWWZWWWWeWWcXpWWW",
  "WWXmWWWaWWZWvmW00ly//m///////mt/++tx/v/ytvhz/b/t/t/n/y/+hyr+/o/x/x/V00000"]
@[expose] def ext_kissat_generate_resolvent_pair : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_clauses : armIsa.Hints := _decH #[
  "X55L1M6N0N18143O18440404043B0B040O04040D0B0O0604340J2P1504070607060E55050Q064001400100",
  "74RBM5S9L6T7UJN1Q7ZK11184RBM5S9L6T7UJNMQ08dK00294RBM5S9L6T7UMQXCOJN109lK10108001023045",
  "0670dcWWcZmWWkXubua/L0YWWWWWWWmYWWWWYWWWW00XWWWWfWeeXWWWWWeWeW00ZYaWWXuWXcWmWyWW00y///",
  "/b/llz/////l/l/V00009689A0B42C"]
@[expose] def ext_kissat_bve_weaken_clauses : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 0),
   (("kissat_delete_binary", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_bve_commit_resolvents : armIsa.Hints := _decH #[
  "bK4N1R1Q9610000M0V0J0J0J0M040B0T0B0604040B0B8J040B040404000O0A471505062101180701053715",
  "0506210118070105371505062101180701053715050621011807010B070A06441707060B062E0E18040E0B",
  "060S0T4B0B04040A0401081L060X00E000X00E0E000X01L0617051E000032020008010A54040L060D0A030",
  "30D0J3D0J02040A0L06040L060J010A52000L061L06040414040M0414043O3L1J0J040B04062D0D180E0D0",
  "4062B0B180D0B2B1M0B06J00140010054U8NARCQ6X11B5010274U8NARCQ6X1RVQM07Y000284UARCQQM8N6X",
  "1RVP01T88102A4UQMXKX28NARCQ6X1RVXOOXGT0A2000DXGTQMARCQXOOXN04U8N6X1RVXKX22Y0X0D2Y0Y021",
  "BD2110FARCQXOOXN0XGTQM4U8N6X1RVXKX22Y0X0D2Y0Y022Y0X042Y0Y0E1BFX0111GARCQXOOXN0XGTQM4U8",
  "N6X1RVXKX2XQB2Y0X0D2Y0Y022Y0X042Y0Y0E0GYX0001GARCQXOOXN0XGTQM4U8N6X1RVXKX2XQB2Y0X0D2Y0",
  "Y022Y0X042Y0Y0E0GYX0001GARCQXOOXN0XGTQM4U8N6X1RVXKX2XQB2Y0X0D2Y0Y022Y0X042Y0Y0E0GYX000",
  "1GARCQXOOXN0XGTQM4U8N6X1RVXKX2XQB2Y0X0D2Y0Y022Y0X042Y0Y0E0GYX000674U8NARCQ6X1RVQM07Y00",
  "00B4UQMXKX28NARCQ6X1RVaNSaOTXOO1LBu211034UQMXKX2032001D4U8NARCQ6X1RVQMaNSaOTXOOaPLXKX2",
  "aTB0Dbk0003G4U8NARCQ6X1RVQMaNSaOTXOOaPLaUBb24XKX2aTBb310Gnk0000G4U8NARCQ6X1RVQMaNSaOTX",
  "OOaPLaUBb24XKX2aTBb310Gnk0008L4U8NARCQ6X1RVQMaNSaOTXOOaPLbV0bNEbK7aUBbT2bL5XKX2aTBb31b",
  "240LfXk000D94U8NARCQ6X1RVQMdVLe4B09k0004040D3007XQ230712250eQ22501eA6XWWiWpWXcWWkvWeaW",
  "WWWzmWWWWWkWWWWzmWyfWWWWWWWWkWWfmWhmWWpWhmauYyXcWtWfmbuWWYkyWWWWW/+L0aYWWWeWWmWWWWWWXY",
  "aWWaemaWYWmeeWWaWWWYaWWenWWWXWWYWWXWWWeWWWYWWWWmWWWaWWWWWWWWWWWWWW00YWWWWaWWegWWWWWWmY",
  "WWYaeYeXWeaaWWYeWWXWmaaeaeWWmWXaWWqWWaWWWXWWWWeWWWYWWmWmWWWmbeXWW00maWXWWYWWceWXWWWWWi",
  "nWWWWWcXYWWinYieWWWWWWWacWWWmXWmYWXWWuWeWcWYWXmWmWeWaWcimemWmWW00lv//z/tx/lZ/////+lv//",
  "vtdvlz/lpp//vd//y+/ttdtl/+k/yt/+Zz/t//lz//x/l/+/x/+/+///+Xnlz//V0001B689A0B42CED"]
@[expose] def ext_kissat_bve_commit_resolvents : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176)]

@[expose] def hint_kissat_bve_extend_need : armIsa.Hints := _decH #[
  "D47150824341844040000001E0630010001004A5875B6D20E4C2215A5875B6DDE105S1000+hm50mWWWW00e",
  "WWmWG0ckXu00dd/+/+V00000"]
@[expose] def ext_kissat_bve_extend_need : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_unit : armIsa.Hints := _decH #[
  "R4J141B0A1U1Q18143D18340404043000040R060D0R061B042S0S04300140010224O5S02200064O5S7MHQF",
  "U6L1R6X6111080A10B30450870ZaWWXudbubeK0maWWWWWWW00eYWWWeWeY10XWWWauYWyWW00X///dv///l/l",
  "xT00007689A0B4"]
@[expose] def ext_kissat_bve_weaken_unit : List (SigEntry × Nat) :=
  [(("kissat_delete_binary", [i64, i32, i32], []), 0)]

@[expose] def hint_kissat_eliminate_variable : armIsa.Hints := _decH #[
  "iP340X00H0U0D0E0S0N001O171V1I1X10X115110M021112340000350505064704180924003D183D0A093E0",
  "60D3C093E0626330411120D3E0000350505064704180924003718370A093E06003C093E06261J0J0J0J0J0",
  "J0808040D040A080017041844040E0A0A5D184D0D0E0E04060E04061800172D3D184D0D0E0E04060E04061",
  "40J0J0404080408042D1E090E091J0J08283404040D041D0414082408340434041MCD086404340D041K345",
  "40434000418040400080004080R060M0D043E1R06050J0J0T0A0X00G0G0X00S0305030H501006442202110",
  "7060R060404060R061D0P0J0R060D0D0E0A0E000A0E10080H0705010200034E180E080E0E0J280E0E4E0E0",
  "E0E2E0D24040R060R060R060R065D06740D04040T0O0O1D0D0614040614080404060494041J0J1O1D3B0X0",
  "0B0J2B0R140904040J04141D0A0J0H1K123Q0O0O3M0M01363G0318062E04301J060000003E0E00060G0806",
  "0G0E0E0A0F002X30E0E370R0J0706350D18060E0E06050J0616040A4E0E053535350D0E0A066E0D063R0R0",
  "4040E08060E060X0040A1D0D7D040A063D06040M1D042H0H041404XI001400101LAU4LNINX4VMX0X55B5X6",
  "FX7HOENDSJX89HBX9UXASXBCXCQX1LV7XD1RLapdH110PX0X54LHOAUXG5J3JX8X42X21NINX4VM5B5X6FX7EN",
  "DS9HBX9UXASXBCXCQX1LV7XD20EPYhkW9220PX0X54LHOAUXG5J3JX8X42X21NINX4VM5B5X6FX7ENDS9HBX9U",
  "XASXBCXCQX1LV7XD20EPYhkW922BM4L5B5X6NINX4VMX0X5YURAUFX7HOENDSJX89HBX9UXASXBCXCQX1LV7XD",
  "1QMfcl6110RYURZJ5Z13AUZ7DZ62Z414LNINX4VMX0X55B5X6FX7HOENDSJX89HBX9UXASXBCXCQX1LV7XD20E",
  "RfclW9220RYURZJ5Z13AUZ7DZ62Z414LNINX4VMX0X55B5X6FX7HOENDSJX89HBX9UXASXBCXCQX1LV7XD20ER",
  "fclW922B84L5B5X6NINX4VMX0X5b1Q08d6000N4L5B5X6NINX4VMX0X5b1QYURAUFX7HOENDSJX89HBX9UXASX",
  "BCXCQX1LV7XD0Noi/6002N4Lb1QYURAUX0X5VMFX7HOENDSJX85B5X69HBX9UXASXBCXCQX1LV7XDNINX40Nas",
  "vU004N4Lb1QYURAUX0X5VMFX7HOENDSJX85B5X69HBX9UXASXBCXCQX1LV7XDNINX40NasvU003Nb1QYURAU4L",
  "X0X5VMFX7HOENDSJX85B5X69HBX9UXASXBCXCQX1LV7XDNINX415NasvN101P4Lb1QYURbH7bF0AUX0X5VMFX7",
  "HOENDSJX85B5X69HBX9UXASXBCXCQX1LV7XDNINX42E4Poxd6226O4L5B5X6X0X5AUb1QVMYURFX7HOBX9CXCJ",
  "X8QX1LV7XDUXASXBNINX4ENDS9HcJ51EOZWZdU101QcJ5b1QYURcN7cL0AU4LX0X5VMFX7HOENDSJX85B5X69H",
  "BX9UXASXBCXCQX1LV7XDNINX42E4QXbsj6223O4L5B5X6X0X5AUb1QVMYURFX7HOBX9CXCJX8QX1LV7XDUXASX",
  "BNINX4dFXEENDS9H14OcWZdU100O4L5B5X6X0X5AUb1QVMYURFX7HOBX9CXCJX8QX1LV7XDUXASXBNINX4dFXE",
  "ENDS9H0OcWZdU002O4L5B5X6X0X5AUb1QVMYURFX7HOBX9CXCJX8QX1LV7XDUXASXBNINX4dFXEENDS9H1TOcW",
  "ZdU102PFX74LHOBX9YURb1QCXCJX8QX1LV7XD5B5X6AUUXASXBNINX4X0X5VMdFXEe0TENDS9H0PiukZO00184",
  "L5B5X6X0X5AUb1QVMYUR08dU00264L5B5X6X0X5AUb1Q06XU00234L5B5X6036002B4LFX75X6X0X5AUb1QVXF",
  "YURdFXEUXASXB4STN4BdS400C4LFX75B5X6X0X5AUb1QVMYURdFXEUXASXB3STOClS3000000001NFX74LHOBX",
  "9YURb1QCXCJX8QX1LV7XDeHXG5X6AUUXASXBNX4X0X5VMdFXEe0TENDS0NciiZO003O4LfHDfHXHHOBX9YURb1",
  "Qf2XIeTXJCXCJX8QX1LV7XDeHXG5X6AUUXASXBFX7NX4X0X5VXFdFXE6STN4MBOcZWpG6X02O4LfHXHHOBX9YU",
  "Rb1Qf2XIeTXJCXCJX8QX1LV7XDeHXG5X6AUUXASXBFX7NX4X0X5VXFdFXEfOX25STN4MOhXmfO500U4LfHXHHO",
  "BX9YUXKfOX2b1Qf2XIg6XLg2Kg2XMeTXJCXCfMXNJX8QX1LV7XDeHXG5B5X6AUUXASXBFX7NINX4X0X5VXFdFX",
  "E5STN7RUiZmahO5G2X34Lg7Sg8Tg9NfHXHHOBX9YUXKfOX2b1Qf2XIg6XLg2Kg2XMeTXJCXCfMXNJX8QX1LV7X",
  "DeHXG5B5X6AUUXASXBFX7NINX4X0X5VXFdFXEgBRgA70X3hWyXY+000AX5NINX4QX1hMHhL3LVhGGhCTgVMfHX",
  "HHOBX94LYUXKfOX2b1Qf2XIg6XLg2Kg2XMeTXJCXCfMXNgBRh95JX87XDeHXG5B5X6AUUXASXBFX7X0X5VXFdF",
  "XE3721X5XnugbwW0340X6NINX4QX1hMHhL3LVhGGhCTgVMfHXHHOBX94LYUXKfOX2b1Qf2XIg6XLg2Kg2XMeTX",
  "JCXCfMXNgBRh95JX87XDeHXG5B5X6AUUXASXBFX7X0X5VXFdFXEhP112X6bnugbwW010CXBg7Sg8Tg9NgVM4Lf",
  "HXHHOBX9YUXKfOX2b1Qf2XIg6XLg2Kg2XMeTXJCXCfMXNJX8QX1LV7XDeHXG5B5X6AUUXASXBFX7NINX4X0X5V",
  "XFdFXEgBRiF4j81j92iRDjA0j75j67j5H0XBXsXuYby0002XAg7Sg8Tg9NgVM4LfHXHHOBX9YUXKfOX2b1Qf2X",
  "Ig6XLg2Kg2XMeTXJCXCfMXNJX8QX1LV7XDeHXG5B5X6AUUXASXBFX7NINX4X0X5VXFdFXEgBRiF4j81j92iRDj",
  "A0j75j670XAXsXuYby0008A4LFX7l0S5X6X0X5AUb1QVMYURdFXE0AlO002D4LFX7l0S5X6X0X5AUb1QVMYURd",
  "FXEl9OUDUXA0DlO00244LFX7l0S5X604800734Lm8Om4Q1D301003m4Q4LmDD030004BnDO4L5B5X6n3HnIMnB",
  "QNINX4nJ1n720BS000C4LnDOnJ1n3Hn5Kn725B5X6nIMnBQNINX414Cc8108DnS34LnDOnJ1n3Hn5Kn725B5X6",
  "nIMnBQNINX40DiG002JnS34LnDOnJ1n3Hn5Kn72p0X3oSFoOGp7RoT0p975B5X6nIMnBQNINX41DJuWG100JnS",
  "34LnDOnJ1n3Hn5Kn72p0X3oSFoOGp7RoT0p975B5X6nIMnBQNINX41EJuWG105JnS34LnDOnJ1n3Hn5Kn725B5",
  "X6nIMnBQNINX4p0X3oSFoOGp7RoT0p970JiG000JnS34LnDOnJ1n3Hn5Kn72p0X3oSFoOGp7RoT0p975B5X6nI",
  "MnBQNINX41DJuWG100JnS34LnDOnJ1n3Hn5Kn72p0X3oSFoOGp7RoT0p975B5X6nIMnBQNINX41DJuWG10884L",
  "5B5X6n3HnIMnBQNINX408E000A4L5B5X6n3HnIMnBQNINX4nJ1n721DAE100A4L5B5X6n3HnIMnBQNINX4nJ1n",
  "7214AE10XV043450B7I231F923IG123GH323B7023HI423KJ363AK3613D3YE22IG5221GbS23J7X922548225",
  "4E23C7A225A223FA72377N43E3387023270221D8233L3635730523E163962542F102272022691223682277",
  "42215122J85226932270A2269062L32542F18227C3225B762F12L3254S226922269022690226972269062L",
  "32542F11225A72269062L32542F1V62L32542F1362L32542F1262L32542F1X5226942269062L32542F1322",
  "69062L32542F132269062L32542F162250C42542AF0223H8221K4223II227JS2097XE227G4lR6Z96eL52Y5",
  "6mmceWcWXgreWWWWWWkWlmWdddXuWWWWauWkcWWWWkWXkiYidZnwmgWWWcWZgWYYYXXWWWaYYWWWWWWWWWWuuY",
  "sXmWWsuWYWWWXWWWWWxuXiWWWWWdWWWWnuWzZmWd/+ppnnWXWaaWeWWWWqWWWWWZvkaWWWdoyWXyoWWWWWWWWW",
  "kZmWdWytcYiWykgiWWydWWkXvkiauXuzeqrgW10YWaWWWWWemeWWWeWXWWWWWWYYWmWWWWWWYWmWWmWXWWWWWW",
  "WWWWYWnWWmWWWWWWWXXWWWWXaWYYYYWWWWWWaXYWWWWWWeWaWWmWWYaWWWWWeWWeWYWWmWWWWWWWWWWWWeWWWe",
  "WmWmaWWWWmeWWWWnWmWWWWWWWeWfWWmaeaWWWYWWWWWWWWWWWWmeWWWaWWWWWWWWWWWWWWW00XWYmWWWYaebWW",
  "WaWWqWWWWWnXeeeWoWWaXeeWWgWWqWeWWWXWWWWWemWgWWWWWWaWmmmWWWYWXXXXWWWWWWYWnWWWeemaqYeWfW",
  "WXWWWeqqaWWamWWWWWWWWmWWWWaaWWWWWaWegXYWWXeeaWYWWemeWaWemXWaearYeoaYWqWXWgXWWqWeWWWWea",
  "XeWYWqYWXeWmWWWWWWW40YWWYWeWWXXWWWWXcWbmYZZZYueWWYWeWcaYWWXcWWaaWaWXneWWWWWYWWWWWWWWWW",
  "XWWeexWWWWWWWWWeWWWWWWWYeWWWYWWWWWWXvuWWXYWWWZmWWWe+WinyWWWWXnmmWWeWWWWWWWmWWWWWWvudWW",
  "WXpmiWayWWcWWWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqWWWWW00l////y/ul///vtlr///p/+Z////+j",
  "zdXl+x//tzdl//h/+t/l///r/+z//k//Z//////v++Yl///v/yyyy/////xx+z///lk/odvl/al/z///cWdp//",
  "owb//////+/////tt/////t/lhyx+tzldp/x//kld/t/k/z/tdsrxkxtx+t/z/hz/+t/l////ltzl/x+tx/zl+",
  "////////7000LB689A0B42CED"]
@[expose] def ext_kissat_eliminate_variable : List (SigEntry × Nat) :=
  [(("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool]), 64),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 592),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 784),
   (("kissat_generate_resolvent_pair", [i64, i32, i32, i32], [.bool]), 0),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool]), 80),
   (("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]), 304),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256)]

@[expose] def hint_kissat_eliminate_variable_score : armIsa.Hints := _decH #[
  "YM221D0A0B1E3D0D0D37070J15070X02E180E0D0D262018000D0D0E0A1B103D0D0D35050J11050X02B180B",
  "0D0D262718070D0D000A1A0E0A000B0B0E0B1D081424040414240X01D0X00E0A04040A0E0E0D0404041A04",
  "0B0B04600140010136244AB1E3410156244ABQ5R72DE5420336244XIE103010156244XIEY31Y452D050203",
  "1Z3B1410105020H5ZV2305E22500225002250AX051052A51052X251052A51052XC5l/////////++D16wZem",
  "WWXiWhWmykmWbmXiYZnw20aWWWWWWWXWWeWWWWWWaWXWWWW00fYWWYWWYWWmWaaWWWeWYWWmmWW80ZWZeWWefW",
  "XWWeaYXWWigWXWmeaWXne00X/lucbx//x/hvZ+u/tt///alxZ++///F00010"]
@[expose] def ext_kissat_eliminate_variable_score : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_elim_heap_up : armIsa.Hints := _decH #[
  "P45130D090610110H240409220303081E0E2B0B0927094408343000000033F0IH6D14341007F0IH6DS3Q2H",
  "18514741002XF6A6ZWZiicWZXom50XWWWWWWWWW00mXXWXWeWb00XWXaaYmfWmW00//+/zz/z/XonV00000"]
@[expose] def ext_kissat_elim_heap_up : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_down : armIsa.Hints := _decH #[
  "X5421K0D09061E1H0F2707092I0K0K0104095000092305062101062G0X00001053A5701040937400000003",
  "3FEIF6D17341008FEIF6DHH825BSKQI3147843029X27FEIF6DHH825BSKQI3015983102Y36C6iWZsWcXmicW",
  "ZXom50maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWmW00Z//v/+u/lxz/p/XonV00000"]
@[expose] def ext_kissat_elim_heap_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_push : armIsa.Hints := _decH #[
  "Z540170D0906151233072202060A2004020G0A0605030I2E0E091H0G0G08170720000921094E083E060X00",
  "H0F0A06020G0X32707091K0F0F0100095E0E092305062101062I0X00E01053A5701000937020G0A0605030",
  "I2E0E091H0G0G08170720000921094E083EA0014001041X040100034X04X55X7I6B1E481008X04X55X7I6B",
  "XGGXEHX63X121E88104154010005454YE2YGX36B1748100854YE2YGX36BYFGYAHYPFYNK3107883029YV754",
  "YE2YGX36BYFGYAHYPFYNK3E159G317454aB5aDI6B1E48100854aB5aDI6BaMGaKHaC3a721E8810G06017075",
  "053CG30734532331136J33I37K35H020G7142H5232122K7222J612270122I33225432211Y02211M2254022",
  "54XN2211K2254022546YA6A6Y96C6XE6A6iWjnmuWeiWWXmWkuWucXmuWeiWWWWiWjnmuWeiWWiXnom50aWWWW",
  "WWWWWWWWWWWYWmWWWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWXeWWb0",
  "0aWammgXWaWWWmWceWeYWmeXWaWWWWaWammgXWaWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x/tt/t",
  "uiX/yl//nV00080"]
@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 32)]

@[expose] def hint_kissat_elim_heap_pop : armIsa.Hints := _decH #[
  "XM3K1E0J061D0X30X3060025082F0F060E210I0A060D13042E0E092G0I0I0704095B0B092200062707062H",
  "0X00B07003A5E0704093E0X3060460014001126EX37K44DD9E5B0610012EX37K0210055EX37KX2DX5X2OF1",
  "E5H100AEX37KX2DX5X2OFX43U1K5XFIXDG374EAH302BXLEEX37KX2DX5X2OFX43U1K5XFIXDG3B70BX2312XQ",
  "2307XM22702Z36C6XmWkuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXeWmYWaYG0eWmWce",
  "WeYWmeXaYWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuV00010"]
@[expose] def ext_kissat_elim_heap_pop : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_collect_neighbors : armIsa.Hints := _decH #[
  "ZB321G1F1O1H1I1K1X30Q0M2D0D0X0240404300000064D0E18092D0E210418370108065404080D06060406",
  "0D060623180D060613030J0D0606130J0D0606060D0606250D06060D0D08060D060624180614040J06140J",
  "0606062506261R0X0180A1D0D0E6E6E6D3B0D0A16343B06A0015001002JKLX31520100BDONMMQLX3JK72BF",
  "9G5BHIFH25RBe4220CDONMMQLX3JK72BF9G5BHIFHPR15CYe4101DDONMMQPRX70LX3JK72BF9G5BHIFH254DX",
  "WC200DDONMMQPRX70LX3JK72BF9G5BHIFH254DXWC204GXLEDONMMQPRX70LX3JK72BF9G5BHIFHXV7Y0125DG",
  "oWO22X53aK5JKLX31B301003aK5JKLX31B301003aK5JKLX31B301000XxWWkzxtkyWWWWZWWXWYWsWWWWWiWW",
  "WWmWYWXiWWWWkWZoiufmZnmWrgL0mWaeWWWWWWWemnWYXWaWeWeYWXWWaWaWXWWaWWeWaWWaWWWWWWWWaWWW00",
  "eWYaWWWWWWXaeemXeqYmbWbXeWqWYoYoWqmYoWbaYoWYmaWYmXWWYWWW00vWYcivpcimWWWXWWWWYWWWWWWWaW",
  "WWWWWYWWWWWWWcWXmeeWmfnWWWW00dd/xp//////ytdk/zktw/r/qjl+p/whwh+o/wh/qnwh/w/t/w/z//x///",
  "V00004689A"]
@[expose] def ext_kissat_elim_collect_neighbors : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate_variables : armIsa.Hints := _decH #[
  "eD3Q141N1T101E1D080A1404740B0A0634062408300NAB0A0B080B0J0B0J080U1J0B080B080J1M041B0X00",
  "B0J2B0O1B090B0B0J0O080A1404740D0A063406084D0D0J0M060404040J0M060D1M06182408040J040J040",
  "X00I0D0J06040O0O060E22082X30X3060D230F0A060D0H0U2707092K0F0F010E095000092405062101062G",
  "0X00004053A57010E09370O060O1S0D0J04092D0E081E0E080D04041X11J0B080J0U0D1E0X00E0J2B0O140",
  "904040J040X0080M08084D0D060O060824180O06081E0E0J0O0608041O0608285E0X02B0X00B0X0040X00B",
  "0X04B0J0D040A0J140J1408140X00J04040A04080A14040E0E3E0E3E0E3E0E0B040A0634040B06080A1404",
  "0E0E3E0E3E0E3E0E0B040A0634040B06140804X600140010074R7Q5V9X2DTBNF00700009BNF04RJDHE5V7Q",
  "9X2DT14901009BNF04RJDHE5V7Q9X2DT1B9010534R7Q5V34OM3030064R7Q5VXHN9X2DT44OMB6040474RXHN",
  "9X27Q5VXRX4DT1XN701048XHN4R9X27Q5VXRX4YDXNDT08000094RYEMXHN9X27Q5VXRX4YDXNDT14901009XH",
  "N4R9X27Q5VXRX4YDXNDTYG40900049YVO4R9X27Q5VXRX4YDXNDTXHN0900009YVOXHN4R9X27Q5VXRX4YDXND",
  "T14901009YVOXHN4R9X27Q5VXRX4YDXNDT1D9010584R7Q5VXRX4YDXN9X2DTXHN1B80100AYVO4R9U9X27Q5V",
  "XRX4YDXNDTXHN2BMA020684R7Q5VXHN9X2DTXRX4YDXN3DBM8030074R7Q5VXHN9X2DTXRX42DO7020084R7Q5",
  "VXRX4XHN9X2DTYDXN2DO8020084R7Q5VXHNXRX4YDXN9X2DT2BM8020084R7Q5VXHNXRX4YDXN9X2DT2BM8020",
  "5AaCM4R5VXRX4YDXN7Q9X2XHNDTaBB1OA0112EaCM4R5VXRX4YDXN7Q9X2XHNDTaBBaQOaLIaP4aMD0EXW0001",
  "CaCM4R5VXRX4YDXN7Q9X2XHNDTaBBaQOaLI0CXW0005FaCM4R5VXRX4YDXN7Q9X2XHNDTaBBaQOaLIbEDbGUb4",
  "X317FnW0100KaCM4R5VXRX4YDXN7Q9X2XHNDTaBBaQOaLIbEDbGUb4X3bFHbA3b02bQFbOK31E7KnW0302Lc07",
  "aCM4R5VXRX4YDXN7Q9X2XHNDTaBBaQOaLIbEDbGUb4X3bFHbA3b02bQFbOK3045LXYW031BCdCS4R5VdTL7Q9X",
  "2DTXRX4YDXNXHNaCMdUX10C0000D4Re4UdCS5VdTLaCMdUX17Q9X2DTXRX4YDXNXHN1DD0100DdCS4R5VdTL7Q",
  "9X2DTXRX4YDXNXHNaCMdUX1e6D0D0006B4R5VdTL7Q9U9X2eOMDTXRX4YDXNXHN2BOB020H9g4O4R7Q5VXHN9X",
  "2DTg3DXRX409000714R01000134RgJD7Q03000034RgJD7Q03000734RgJD7Q1B3010034RgJD7Q1B3010534R",
  "gJD7Q1B3010034RgJD7Q1B3010F040E5067E2307XP2315F225112327C4470327Z42057aT2250920B7YV205",
  "7M2271A22722227142271422713Y16e26C6XWZWWdZnuWWWcWWkdZmWWWYWeeWWeWWWWWWWWWWWWWeWbmWZWWW",
  "WWWuWWWWWacWWWXmWkuWucXmuWicWXmZWiWWWWWWWWWWWiWZWWrgqWWWWXmWWWWWWWWZ+kbWiWYrgmWbgL0aWY",
  "WWWWWWaeWaWWWWWWeWmWYXaYWeWeaWmYWWeWaWWmWXWWYWmaWeYaWWWWWWWWWWWWWWWYWmWWWWWWWYWeWmWWnY",
  "WaXWXWWXWYWWWWWeeWmaeWWWWaenWWWWaWeWWWWXWW00YWXeWWWWWoaWYmWWWWXaWeXXWoXWaaaYWeXWWbWYoW",
  "geWqmXegYWWXYXfWXXWoWWWWeWYWXWeaWmXWYmXWaWegaenXYWoWoWemXeWWWXaaWWYaWYfWoaemWWWYWbWWWW",
  "amW00XWaZXmueWWYWecZXmmWaWWWWWWWWYWWWWWWWWWWWeWWmWXWWWWWWeWWWWWaYWWeWmWceWeYWmeXaYWWuX",
  "WcWWWWWWWWWeWaWXWaWWWmWWWWmWWWWWWWWWWmWWaWmWWYWWW00Xtv/yd////+hp/ul////ysnlzz+xz/pppx/",
  "dz//q/wh/fl+o/zlhxt/zxzj/zy+Z+///d/xZz/lt+lycWXr/t/lZtkzzv+h+f/klyd///yttl/xt/hj+xtkuW",
  "W/v/m////o//V0003B689A0B42CED"]
@[expose] def ext_kissat_eliminate_variables : List (SigEntry × Nat) :=
  [(("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("kissat_elim_heap_push", [i64, i64, i32], [i64]), 112),
   (("kissat_elim_collect_neighbors", [i64, i32], [i64]), 48),
   (("kissat_eliminate_variable", [i64, i32], [i64]), 1056)]

@[expose] def hint_kissat_has_elim_candidates : armIsa.Hints := _decH #[
  "D2E1017083B180D0D0D0J18040630014001003A7806E14301014A7806EC40400000eWhWL0XWYXWW00mnWmY",
  "00aXW00kkz+/xV00000"]
@[expose] def ext_kissat_has_elim_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate : armIsa.Hints := _decH #[
  "YU3O14060404141B041B04041A0414042D0X00B0A04040A0B0B0D040B3B042E101708043D180404040J180",
  "B060414140804140A04040Q0Q1J1710080A081D0D7D0E0A063D060J044B1D0D0A0B0D0A1B0B080B0B1E0B0",
  "B0D0D080D0J0J140804D00140010034R7O5Q143010144R7OOX25Q04000144R7OOX25Q1B4010234R7OOX203",
  "000164R7OOX2XL7XJ0XHE1B6010174R7OOX2XL7XJ0XHEXOB07000644R7OYJQYK404000064R7OYJQYK4YP0Y",
  "N71D6010064R7OYJQYK4YP0YN71E6010644RZK4ZJQ7O1D4010254RZK4ZJQ7OZUD1B5010144RZK4ZJQ7O040",
  "00704095067K230752057YB22500231732251XN2097356V5l/////////++D16mWWWWWWgYWcWXgreWWgWYYW",
  "WWmWsWgmoWWWWaWom50aWWYWaWWWWWYWWWWeYWaYWWWWWWWWWWWWa00bWeWaYYWWXWYmWWWXfWmWWWXXYXWXWW",
  "WWWamWWWW00YWeWWXWWWWWWWWWWeYWWWWXqWWWYWX00lxr/l/txx/+y/ul///yb+/ll/yzxz/z///yZY/+//yV",
  "0XWWWWWWWWWWWWWWWWWWWW0023689"]
@[expose] def ext_kissat_eliminate : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_scale_delta", [i64, i64], [i64]), 32),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_eliminate_variables", [i64, i64], [i64]), 1184),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_bve_collect_occurrences,
    hint_kissat_generate_resolvent_pair, hint_kissat_bve_weaken_clauses,
    hint_kissat_bve_commit_resolvents, hint_kissat_bve_extend_need, hint_kissat_bve_weaken_unit,
    hint_kissat_eliminate_variable, hint_kissat_eliminate_variable_score,
    hint_kissat_elim_heap_up, hint_kissat_elim_heap_down, hint_kissat_elim_heap_push,
    hint_kissat_elim_heap_pop, hint_kissat_elim_collect_neighbors,
    hint_kissat_eliminate_variables, hint_kissat_has_elim_candidates, hint_kissat_eliminate]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 0),
   (("kissat_delete_binary", [i64, i32, i32], []), 0),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 192),
   (("kissat_assign_unit", [i64, i32], [.bool]), 176),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 0),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 592),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 784),
   (("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 256),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 464),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("kissat_scale_delta", [i64, i64], [i64]), 32),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate
