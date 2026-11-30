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
  (.slot 3 .w64), (.slot 4 .w64), (.slot 15 .w64), (.slot 19 .w64), (.slot 20 .w64),
  (.slot 21 .w64), (.slot 11 .w64), (.slot 23 .w64), (.slot 24 .w64), (.slot 17 .w64),
  (.slot 14 .w64), (.slot 13 .w64), (.slot 18 .w64), (.slot 12 .w64), (.slot 22 .w64),
  (.slot 10 .w64), (.slot 16 .w64), (.slot 9 .w64), (.slot 8 .w64), (.slot 26 .w64),
  (.slot 27 .w64), (.slot 25 .w64), (.slot 28 .w64)]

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
  "0479231A3232AI22A15221132230X2229282230322300dcWWcdmWWkdubua/L0YWWWWWWWmYWWWWYWWWW00XW",
  "WWWfWeeXWWWWWeWeW00ZYaWWXmWXcWmWyWW00y////b/llz/////l/l/V00036402568"]
@[expose] def ext_kissat_bve_weaken_clauses : List (SigEntry × Nat) :=
  [(("kissat_weaken_clause", [i64, i32, i32], [.bool]), 40),
   (("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_bve_commit_resolvents : x64Isa.Hints := _decH #[
  "b94E121D96180803040G0G0G0304070107060404AG1E0E2A09153B2505062000190B00054B250506200019",
  "0B00054B2505062000190B00054B2505062000190B00040B0A06173B27070604062505190F050406000109",
  "143B0B04040A0407091F0606070806070708061F061807270735050709070A57040F06050A3G4G04040A0F",
  "06040F060G040A54070F061F06340403046F301G0G040104062707190807040621011907012B130B06J001",
  "40010064H8E8MA2CD6N1B6010284H8E8MA2CD6NROQ308a000284HA2CDP8Q38M6NRO118G10294H8MA2CD6NR",
  "OQ3XKEXG109Y0000AQ3XG1A2CDXKEP84H8M6NRO14A1100AA2CDXKEP8Q3XG14H8M6NRO14AG102BA2CDXKEP8",
  "Q3XG14H8M6NROXP40BG001BA2CDXKEP8Q3XG14H8M6NROXP40BG001BA2CDXKEP8Q3XG14H8M6NROXP40BG001",
  "BA2CDXKEP8Q3XG14H8M6NROXP40BG00674H8MA2CD6NROQ307Y0000C4H8MA2CD6NROQ3b00b0Ib11b1KXKE1F",
  "Ck010134HQ3XKE032001E4H8MA2CD6NROQ3b00b0Ib11b1KXKEb3Fb8B0Eek0003H4H8MA2CD6NROQ3b00b0Ib",
  "11b1KXKEb3Fb9BbD4b8BbEP0HXWk0000H4H8MA2CD6NROQ3b00b0Ib11b1KXKEb3Fb9BbD4b8BbEP0HXWk0008",
  "M4H8MA2CD6NROQ3b00b0Ib11b1KXKEb3FcA7bV8b9Bc8Qc05c0Lb8BbEPbD40MoWk000DA4H8E8MA2CD6NROQ3",
  "eA0eF10Ay000K0206712350D23737236AbK230302311O423021112337J4230211623275234B3227352272L",
  "22B2V22B3522A2K4230211G2205A2303522300XWWiWpWXcWWkvcebmWWWzmWWWWW+dWWWzmWyvWWWWWWWWkWW",
  "WpWWxmWWfmc+WpWjyXcWxuYiXtWXoYkzmWWWW/+L0aYWWWeWWmWWWWWWXYaWWaemaWYWmeeWWaWWWYaWWenWWW",
  "WYWWaWWWmWWaWWWWeWWWWmWWWXWWWWWWWWWWWWWWW00YWWWWaWWegWWWWWWmYWWYaeYeXWeaaWWYeWWXWmaaea",
  "eWYXWWYeWWgWWYWWWWaWWWWeWWWWmWWqWmWWWmbeXWW00maWXWWYWWceWXWWWWWinWWWWWcXYWWinYieWWWWWW",
  "WadWWWXWWfeXWWmYhWXWasWYWfiWaWomWaWcimemWmWW00lv//z/tx/lZ/////+lv//vtdvlz/lpp//vd//y+/",
  "ttdtl/xyz/vl//X+/x//z/t//x/l//t+//+d+///+Xnlz//V00096402568"]
@[expose] def ext_kissat_bve_commit_resolvents : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 312),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_bve_extend_need : x64Isa.Hints := _decH #[
  "D4815092434194404040407110630017001004A5885B602714C2015A5885B60D1175C1000+hm50mWWWW00e",
  "WWmWG0ckXu00dd/+/+V00000"]
@[expose] def ext_kissat_bve_extend_need : List (SigEntry × Nat) := []

@[expose] def hint_kissat_bve_weaken_unit : x64Isa.Hints := _decH #[
  "O4G340A131H191430195404310104020600020611042B0B04300140010234E5B5I03600074E5B5I7DHHF36",
  "F127YE10308309021083007XH2290022900ZaWWXu/bubeS0maWWWWWWW00eYWWWeWeY10XWWWauYWyWW00X//",
  "/dv///l/lxT00016402568"]
@[expose] def ext_kissat_bve_weaken_unit : List (SigEntry × Nat) :=
  [(("kissat_delete_binary", [i64, i32, i32], []), 24)]

@[expose] def hint_kissat_eliminate_variable : x64Isa.Hints := _decH #[
  "hT3406010300070805021E1H1F14140414140404121H4404350505064807190A2704594A0A082106043C0A",
  "04210626130H0H07121F004404350505064807190A2704594A0A082106043C0A042106261G0G0G0G0G0G09",
  "090400040A09051204194404040A0A27271947070808040608040619051227371947070808040608040614",
  "0G0G04040904090420170A070A1G0G092950070020293941401FI6040434070414002B0954043408041408",
  "08040904040902060F0004311206040G0G080A060707060101070009020657270645050505051005060206",
  "07070704040602062J0G020607071A180A082900010B05000500690809081G290808A80742060206020602",
  "065744000404080202100006140406290404060ACG0G1311461G2B02100A011G04340A0G0H141001340431",
  "010736310319062104381G06080808310108060109060F01010A0401350538020G08063E0219060505060E",
  "0G06150E0A6535353504050A066504063101210906010606010A06A4010A06340631042H0H04XG00140010",
  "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",
  "FQnL7n5Hn7Ln905B5PnKONRnAM14Bc0109CnU34DnFQnL7n5Hn7Ln905B5PnKONRnAM0Ci0002HnU34DnFQnL7",
  "n5Hn7Ln90oUIoQFp9KoV1pB85B5PnKONRnAM12HiW0100HnU34DnFQnL7n5Hn7Ln90oUIoQFp9KoV1pB85B5Pn",
  "KONRnAM15HiW0105HnU34DnFQnL7n5Hn7Ln905B5PnKONRnAMoUIoQFp9KoV1pB80Hi0000HnU34DnFQnL7n5H",
  "n7Ln90oUIoQFp9KoV1pB85B5PnKONRnAM14HiW0100HnU34DnFQnL7n5Hn7Ln90oUIoQFp9KoV1pB85B5PnKON",
  "RnAM14HiW010974D5B5Pn5HnKONRnAM07600094D5B5Pn5HnKONRnAMnL7n90149610094D5B5Pn5HnKONRnAM",
  "nL7n90149610YU04339027223IAG23FA223EA123OA023NA023JA123L4123B6483KA3012AF21J4632B3H323",
  "F363D831C347041A03CAX423C1141AZ/////V3CA041AZ/////V3CA123C1F23C1141AZ/////V3CA323C1E22",
  "AK4221KYU221CYV23MAX92293822936221C682AL37A1A03AA023G3B42AB29J5221142232EC39335127L377",
  "1703A7123271229322293A22124636931330A022930429338CC221042239922A1A229302293A2237523877",
  "62932A837A062932A837A043732932227DD22BF423AB742A837A042A837A722AD62293022932221B622930",
  "2293I23S3023QB123R3823P90229332293222939223S5221PA221R3221QB22930229332293022933229302",
  "293C42A721L8227O4223NXF200AXD42AJ21K8432A27F42351623611234AJ22C2822B2XB431430AYF22C112",
  "2A0Y042AF215222A61xU52ayXouXmWgrguWWWWWukWlmWdddduWWWWXcWZpmWWWZmWhpWaukddbWyXWWunjeXu",
  "eeaaWWXmeeWWWWWWWcuxksXnWW+uWcYeWZWWWWWWlWcuWWWWWWdWWWWnuXodWW//w++kiWiZmmXWWWWYmWWWWW",
  "lbuaWWWdouWXyoWWWWWWWWWiZmWcXy/cYiWy+gWWWudWWiZv+iauXvzeqrgW10mXWWWWWWemeWWWeWXWWWWWWW",
  "mmaWWWWWWWmaWWaWWaWWWWWWWWWWeYaWYWWWWWWWWaaWWWmWYYYYWWWWWWaXYWWWWWWeWaWWYWWWemWmWWWWeW",
  "WeWYWWWWWXaWWWWWWWXWWWXWYWYWmWWWYXWWWWWnWmWWWWWWWeWfWWmaeaWWWYWWWWWWWWWWWWmeWWWaWWWWWW",
  "WWWWWWWWW00eWqWWWWgaebWWWaWWqWWWWWaWgYYWamWXWgYWWYmWWeWmWWWYWWWWXYWXeWWWWWWmYYYWWWWXXX",
  "XWWWWWWYWnWWWeemaqYeWXaWWaWWfWeqqaWWamWWWaWWWYWWWWWmmWWWWWmXXeaeWWbXWmWeWWWmeWaWemXWae",
  "arYeoaYWqWXWgXWWqWeWWWWeaXeWYWqYWXeWmWWWWWWW40mWWmYWWWeXWWWWXcWbmYZZZYuYWWWmYWXnWmWWfm",
  "WXXWWeWZYWWWWWWeWWWWWWWWWWaWXXZiWWWWWWWeWWWWWWWYeWWWWWWWWWWWddWYWWXYWWWZmWWWWyWmZmWWWW",
  "ccYWWXWWWWWWWYWWWWWWZdWyWWWXpmiWayWWcWWWWWWWcWmWZWiYYWaYigWiWWiXWWcWuaaWeauqWWWWW00Z//",
  "///d+Z////Xtlr///p/+Z/////p/fuh/s//z/fx//w//vl+////h/xt/zx/yl/////+dxuf////yyyy/////xx",
  "+z///lk/odvl/yn//t//b/cWdp//ox///t///x////++/////+/zzlplw/ry+l/l/Xkld/t/k/z/tdsrxkxtx+",
  "t/z/hz/+t/l////ltzl/x+tx/zl+////////7000T6402568"]
@[expose] def ext_kissat_eliminate_variable : List (SigEntry × Nat) :=
  [(("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool]), 88),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 72),
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 792),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 904),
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
  "X64D1F000A06141B0128080A2H0F0F00010A57070A2205062E0E0620060702053A272800010A3840000000",
  "33F4II6K18341008F4II6KHB8D53SFQH3018843029X28F4II6KHB8D53SFQH3725983050205932313E2301X",
  "R2231122100iWZcWcXmicWZXom50maWWWWWWW00YWWmWeYXWaWeWb00aWXoWYWmaYWfWmW00Z//v/+u/lxz/p/",
  "XonV00026402568"]
@[expose] def ext_kissat_elim_heap_down : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_heap_push : x64Isa.Hints := _decH #[
  "Z442110H0A061F133B012000060A240D02040A06050E0021010A13040H09180827070A3A4109310606030F",
  "0A06000B0428080A1H0F0F04070A51010A2205062E0E0624060102053A212804070A3802030A0604050021",
  "010A1E030309180827070A3A410931A001D001041X0D0100034X0DX55X706I11481008X0DX55X706IXGHX6",
  "EXE3X12118810415D01000545DYE0YGK6I184810085DYE0YGK6IYFBYA3YPFYNH3478883029YV85DYE0YGK6",
  "IYFBYA3YPFYNH31259G30745DaB4aD06I114810085DaB4aD06IaM3aC5aKEa72118810904029007C4303311",
  "42211A22A0XM2260R231AXQ2260122A1XN22600iWjpmuWeiWWXmWiuWucXmuWeiWWWWiWjpmuWeiWWiXnom50",
  "aWWWWWWWWWWWWWWWYWmWWWWWWYWWWaWWWWWWWWWWWWWW00YWaaWaYWbWWWeWYWXWeaWmYWbXeWWYWaaWaYWbWX",
  "eWWb00aWammgXWaWWWmWceWeYWmeXWaWWWWaWammgXWaWWaauWW00///x/tt/tuiX///d/xZz/lt+luiXyl//x",
  "/tt/tuiX/yl//nV00026402568"]
@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 64)]

@[expose] def hint_kissat_elim_heap_pop : x64Isa.Hints := _decH #[
  "XN34100G0614010106012D0921010600230F0A060015042B0B0A2H0F0F08040A51010A2207062E0E062806",
  "0102073A212B08040A3B04060460014001026EK7I47D4905B0610012EK7I0210055EK7IX20X5POL1B5H100",
  "AEK7IX20X5POLX45U3KDXFFXDH384BAH302BXLBEK7IX20X5POLX45U3KDXFFXDH3127BX23085230A52311G2",
  "321M233AXR2212122A3422A1122A10XmWiuWucXmuWiceWuXmcWe50YWmWWWWWWWXWaWeW00eWYWXWeaWmXWXe",
  "WmYWaYG0eWmWceWeYWmeXaYWWiWmZWW00+///d/xZz/lt+lyceWw/x/tuV00046402568"]
@[expose] def ext_kissat_elim_heap_pop : List (SigEntry × Nat) := []

@[expose] def hint_kissat_elim_collect_neighbors : x64Isa.Hints := _decH #[
  "Z1331F14111H1B101708052101063404380808064100190A21070105052932090620340409010606040601",
  "0606490106063G0106062G010606060106062E0106060101090601060649063G062G0606062E0626140619",
  "0A3060606031000A16343106A001E001002JKLP1E20100DDMN5NNM8MOLPJK73BL9F5DHIFH2E4DXWO200CDM",
  "NNMOLPJK73BL9F5DHIFHP41ECe4101DDMNNMOPQX78LPJK73BL9F5DHIFH2E7DXW4200EDMNNMOPQX78LPJK73",
  "BL9F5DHBHIFH2E7EXW4204HXL7DMNNMOPQX78LPJK73B0BL9F5DHIFHXV2XO52E1HXaW820X54aKEJ0JKLP114",
  "01004aKEJ0JKLP11401005aKEJBJKL4LP115010C02029B23095C37B36C33731335132A8434A235Q2290XR2",
  "232B2291M2233X722A272291E2273Y022A30XxWWkzxtkzmWWWZWWZWkW+WWWWWiWWWXmWkWXyWWWWkWZpWufm",
  "ZpmWrgL0mWaeWWWWWWWemnWYXWaWeWeYWXWWaWaWXWWaWWeWaWWYWWWWWWWWaWWW00eWYaWWWWWWXaeemXeqYm",
  "bWbXeWqWYoYoWqmYoWbaYoWXeaWYmXWWYWWW00vWYcivpcimWWWXWWWWYWWWWWWWaWWWWWWYWWWWWWWdWXmeeW",
  "mfnWWWW00dd/xp//////ytdk/zktw/r/qjl+p/whwh+o/wh/qnwh/zlt/w/z//x///V00086402568"]
@[expose] def ext_kissat_elim_collect_neighbors : List (SigEntry × Nat) := []

@[expose] def hint_kissat_eliminate_variables : x64Isa.Hints := _decH #[
  "cJ33141E11181110090A09A4070A06340634380EBA191G1G090F1G19190G1H04261G2B0D110A041G0D090A",
  "09A4010A0634060941010G0H063G0H06001H0619391G1G1601070G06010D0006002309200006072F040A06",
  "010B0728080A20040404000A57070A2D05062H0H062406070D053A272804000A3801060D141G010A200709",
  "3900341G190G0H01261G2B0D100A011G16090H09094000060D060921190D06093G0D0609011D0609295006",
  "360006000600065G011A0G2G2914060004040A04090A09K4000A065406090A09K4000A0654062904X60014",
  "00100842737K5V9X8DXBBEF8080000ABEF842J0H15V737K9X8DXB14A0100ABEF842J0H15V737K9X8DXB14A",
  "0106442737K5V34DH40300842737K5B5VXIE9X8DXB44DH080404842XIE9X8737K5VXSX6DXB1X4801049XIE",
  "429X8737K5VXSX6YEX4DXB090000A42YFHXIE9X8737K5VXSX6YEX4DXB14A0100AXIE429X8737K5VXSX6YEX",
  "4DXBYH40A0004AZ0D429X8737K5VXSX6YEX4DXBXIE0A0000AZ0DXIE429X8737K5VXSX6YEX4DXB14A0100AZ",
  "0DXIE429X8737K5VXSX6YEX4DXB14A0106942737K5VXSX6YEX49X8DXBXIE1B90100BZ0D429F9X8737K5VXS",
  "X6YEX4DXBXIE2BHB0206942737K5VXIE9X8DXBXSX6YEX4314L90300842737K5VXIE9X8DXBXSX621D802009",
  "42737K5VXIE9X8DXBXSX6YEX421D90200942737K5VXIEXSX6YEX49X8DXB24L90200942737K5VXIEXSX6YEX",
  "49X8DXB24L90205BaEL425VXSX6YEX4737K9X8XIEDXBaD41DB0102EaEL425VXSX6YEX47K9X8XIEDXBaD4aS",
  "OaNPaR1aO70EXW0001CaEL425VXSX6YEX47K9X8XIEDXBaD4aSOaNP0CXW0005FaEL425VXSX6YEX47K9X8XIE",
  "DXBaDIaSOaNPbG1bI7b6N18FnW0100KaEL425VXSX6YEX47K9X8XIEDXBaDIaSOaNPbG1bIXAb6NbHBbCFb23b",
  "SMbQQ3408KnW0302Lc28aEL425VXSX6YEX47K9X8XIEDXBaDIaSOaNPbG1bIXAb6NbHBbCFb23bSMbQQ37D5LX",
  "YW030BDdEI425VdVF737K9X8DXBXSX6YEX4XIEaELe0P0D0000E42e6HdEI5VdVFaELe0P737K9X8DXBXSX6YE",
  "X4XIE11E0100EdEI425VdVF737K9X8DXBXSX6YEX4XIEaELe0Pe810E0006D425VdVF737K9B9X8eQHD1DXBXS",
  "X6YEX4XIE24DD020HAg6D42737K5VXIE9X8DXBg51XSX60A0009142010001442gL1737K040000442gL1737K",
  "040007442gL1737K1440100442gL1737K1440106442gL1737K1440100442gL1737K144010XD02047123158",
  "2381343AA3B9YA23C3323DAC44A03DAZ7209A741A032AD229B4233162362E23733230AN235A0234312397X",
  "722A5A2237222A0022A0022A0022A0022262225102251H229A6230A0208A0233AX422A3122A0622A014111",
  "32104111321C413132304131323C411132104111321B4111321041113219411132104111321P229BX1229B",
  "0cW+WX+/ltmWWdmWltxzyWWWYWuuXWuWWWWYWWWWWWWWZmWhWWcWWYYWXnYWeZXuiYWWZWWvmXmiZXmWuiWZWc",
  "WuWWaenWWWZmWuWcWXgrhWWWmWiemWfWWenY/ppeZWWrgrmWbgL0eWaWWWWWWXYWXWWWWWWWeWmWYXaYWeYWme",
  "XWaWWmWeWXWWYWWaXWeWmaeWWWWWWWWWWWWWWWaXWWWWWWWWaWmXWWXYaWeYWYWWYWaWWWWWYYWaXYWWWWfYae",
  "WWWXWYWWWWWXWW00aWYmWWWWWqnWWqWWWWWbaWeXXWoXWaXWeaWmYWWgWbaWqmXfWYmqaWWYaYoWYYXaWWWWmW",
  "aWYWmeXWYWbWYWeWmqenYYaXaXaWnWYmWWWXfXWWWnWWoeanYaWWWWmXeWWWWqmW00YWecZXmmWWWmYXmuiaWW",
  "aWWWWWWWWWWWWWWWWWWWWWmWXWWYWWWWWWmWWWWWeaWWmXWWimWmaXWmYeaWXmYWiWWWWWWWWWmWeWYWeWWXWW",
  "WWWaWWWWWWWWWWaWWXWaWWWmWWW00Zlp/ul////+Yy/+Z/////mszlzz+xz/py/dt+lx//f/qt+o/zb/w+ttl/",
  "xtwx/xvydz//+l/sdx+/ly/uiWZh/l++dkzxxpytyp+y/ul///ybzx/+z/wxlszxt///+lyd///+Y//V000E64",
  "02568"]
@[expose] def ext_kissat_eliminate_variables : List (SigEntry × Nat) :=
  [(("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 568),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("kissat_elim_heap_push", [i64, i64, i32], [i64]), 144),
   (("kissat_elim_collect_neighbors", [i64, i32], [i64]), 120),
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
  "7E1040102542ZK4ZJD7EZU01150101442ZK4ZJD7E04000404029047Z8230A22210XN202A0XmXcWpWWwYWcW",
  "XgrhWWgWYcWWWnu+WgmsWWWWaXpm50aWWYWaWWWWWYWWWWeYWaYWWWWWWWWWWWWa00bWeWaYYWWXWYmWWWXfWm",
  "WWWXXYXWXWWWWWamWWWW00YWeWWXWWWWWWWWWWeYWWWWWqWWWYWX00lxr/l/txx/+y/ul///yb+/ll/yzxz/z/",
  "////Y/+///V000144025"]
@[expose] def ext_kissat_eliminate : List (SigEntry × Nat) :=
  [(("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_scale_delta", [i64, i64], [i64]), 48),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1144),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 568),
   (("kissat_eliminate_variables", [i64, i64], [i64]), 1368),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1080)]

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
   (("kissat_find_gates_fallback", [i64, i32, i32, i32], []), 792),
   (("kissat_find_gates", [i64, i32, i32, i32], []), 904),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("kissat_forward_subsume_during_elimination", [i64, i64], [i64]), 568),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("kissat_scale_delta", [i64, i64], [i64]), 48),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1144),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1080)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate
