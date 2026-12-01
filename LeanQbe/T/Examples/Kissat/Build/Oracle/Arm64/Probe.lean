module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 1 .w64), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 4 .w64)]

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

@[expose] def hint_kissat_probe_delta_ticks : armIsa.Hints := _decH #[
  "B2000010000120302020402200120010114201000262300022001D6XW00G080eW00zd/F00010"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : armIsa.Hints := _decH #[
  "j642021520020000020226000702074208091A0B1C02014D110D0E020D03120102010212011F02010G0G0H",
  "1I020302020E0402010202020102030E021I1F02010G0G2F02010G0G02011I1F02010G0G02011I1F02010G",
  "0G1I020102010212011F02010G0G0H1J001I02020E03010E0E0K02010202020102030E021I1F02010G0G2F",
  "02010G0G02011I1F02010G0G02011I1F02010G0G02011I1F02010G0G0C020D0D04220E04031E040E0E010K",
  "22011F02010G0G02010H0H020103002I1F02010G0G0L0C010I0M0302110E044D110D0E02031I0M031F0201",
  "0G0G0202010200010022011F0202010G0G1M1I0B0302021004020201020000020202010002030702001I03",
  "12011I1F0202010G0G1F0202010G0G2F0202010G0G22010200020200001I1F0202010G0G02020102000100",
  "22011F0202010G0G1B29100207071I0H0202030100000K020201020000020202010002030702001I031201",
  "1I1F0202010G0G1F0202010G0G2F0202010G0G22011I1F0202010G0G12000D0D04270E040320040000010K",
  "32011F0202010G0G0M02010B0909020103020000002I1F02010G0G023F2F2F0202010G0GXK00120010034G",
  "B556030001C4GM6B5X4BJNX3AX19X08VONP5QQR1MC0100D4GM6B5NP5QX5MQRX4BJNX19X08VOX3A1FD0100E",
  "4GM6X6CB5X4BJNX3AX19X08VONP5QX5MQR2E2E0202E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0000E4G",
  "M6B5JNX19X08VOX4BX3ANP5QX5MXLFQR0E0000E4GM6B5NP5QX5MXLFQRX4BJNX19X08VOX3A0E0006E4GM6B5",
  "NP5QX5MXLFQRX4BJNX3AX19X08VO0E0000E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0002E4GM6B5NP5Q",
  "X5MXLFQRX4BJNX3AX19X08VO0E0001E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0004E4GM6B5NP5QX5MX",
  "LFQRX4BJNX3AX19X08VO0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0004E4GM6B5NP5QX5MXLFQR",
  "X4BJNX3AX19X08VO0E0000E4GM6B5NP5QX5MXLFQRX4BJNX19X08VOX3A0E0000E4GM6B5NP5QX5MXLFQRX4BJ",
  "NX3AX19X08VO0E0006E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0000E4GM6B5NP5QX5MXLFQRX4BJNX3A",
  "X19X08VO0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0001E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X",
  "08VO0E0004E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO",
  "0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0003F4GM6B55QX5MXLFX4BJNX3AQRNPX19X08VOcFC1",
  "2F0100G4GM6B5cFCcIDNP5QX5MXLFQRX4BJNX3AX19X08VO22EG0203E4G5QX5MXLFB5M6X4BJNX3AX19X08VO",
  "NPQR0E0006E4GM6B55QX5MXLFX4BJNX3AX19X08VOQRNP0E0001F4GM6B55QX5MXLFX4BJNX3AX19X08VOQRdE",
  "HNP0F0003E4GB55QM6X4BJNX3AX19X08VONPQRX5MXLF1EE0100G4G5QX5MXLFdTCdSLB5M6X4BJNX3AX19X08",
  "VONPQR22EG020844GB5566F1M4010044GB56F5604000044GB5566F04000664GB5566FfFMfIB06000064GB5",
  "566FfFMfIB06000264GB5566FfFMfIB06000164GB5566FfFMfIB0600085h7M4GB5566F05000344GB5566F1",
  "M4010054GB5h7M6F560500005h7M4GB5566F05000674GB5566Fh7MiG9iOH07000074GB5566Fh7MiG9iOH07",
  "000374GB5566Fh7MiG9iOH07000174GB5566Fh7MiG9iOH07000844GB5566F04000454GB5566FkS21750100",
  "64GB556kS2kVD6F27E6020954GlRMB5566F05000174GlRMB5566Fm09lUB07000324GB502000C0401203002",
  "04072321A2310B6300345332i922037220312254R221212212P2212122128XC51Y851aR51ZK54YP51Z751b",
  "K51ZC54XXXWWWeWWWWWWWeaWWYWWWmWYWYWWYWWYWWaWaWWWWWWWWWWXgmWYXWWWWWXWWXWWaWWYWWaWaWWWWW",
  "WWXWWmWYXWWWWWYWWWhWeWWWWeWWWWWWeWWWWWWWWXWWWWmWWWeWWWaWWeWWWWWWWWWeWXWWWWWWXWWWWmWWWe",
  "WWeWWWWWWWWWWaWWWWWbmWnycXn20XWfaWfWWWWWemmWWWWWWWWWWWWWWWWWWWWWWWWWeWeYWWWaWeWWWWWWWW",
  "WWWWWWWWWWWWWWWWeWeYWWWYWmWWWeWWWWWWWWWWWWWWXaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWXWWmWWWWWWWW00mWWWWYWmWaWeWaWmWoWameWXWaeWXWWXWWYWemqWWaWWeefXW",
  "WWXWaWaXWWmYWaWYWWXWWYWemqWWYWWaaXaWXWaWaXWWmXaeWYWaqWYWmWmYWYWmXaWoXWWeYaWaXYWYWnWXWW",
  "YWmWYWXYYeeWWeYWaYeWeYaWaXYWYWWYWmWXWWnWoWXWeWmeeWXWWWWWW00XWWWWWWWWWWmWWWWWWWWWWWWWWW",
  "WWWWWXWWWWWYWWWWWWWWWWWWWWWkWWWWWWWWWWWWWWmWWWWWeWWWWWWWWWWWWWXXWWWWWWWWWWWWWWWWXWWWWW",
  "WWWWWWWWWWWWWWWWWWeWWWWmWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWaWWWWWWWWWmmWWWWyW00l+/////x+ylt",
  "/l/t+/+wls/l/z/tl/z//z//x/k+ty/t//lljz///z/t/tz/+/x/t/x//z//x/k+t+lx//ttzt/z/t/tz/+/yt",
  "a/w/ot/x+z+/x/x+/zq+xz//lxt/tzx/x+z/z//x+/dx/zxxll//lx/txl/lxt/tzx/x//x+/pz/+z+x/z/l+/",
  "lYlz//////V0mWWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWXWYW005B3416789ABCD"]
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_congruence", [i64, i64], [i64]), 832),
   (("kissat_forward_dense_roundtrip", [i64], []), 208),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896),
   (("kissat_substitute", [i64], [i64]), 960),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 960),
   (("kissat_vivify", [i64], [i64]), 1056),
   (("kissat_sweep", [i64, i64, i64], [i64]), 704),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 960),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 720),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_congruence", [i64, i64], [i64]), 832),
   (("kissat_forward_dense_roundtrip", [i64], []), 208),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896),
   (("kissat_substitute", [i64], [i64]), 960),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 960),
   (("kissat_vivify", [i64], [i64]), 1056),
   (("kissat_sweep", [i64, i64, i64], [i64]), 704),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 960),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 720),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe
