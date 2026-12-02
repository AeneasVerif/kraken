module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X19)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X3)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X8)),
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X11)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.flag LeanQbe.T.Arm64.ArmCond.cs),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.ge), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X26))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X28))), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.slot 0 .w64), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.slot 4 .w64), (.slot 5 .w64)]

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

@[expose] def hint_kissat_collect_lit_rank : armIsa.Hints := _decH #[
  "B500102033000033000000010010001000dXu3000X80XZmy10///yF00000"]
@[expose] def ext_kissat_collect_lit_rank : List (SigEntry × Nat) := []

@[expose] def hint_kissat_flush_binary_watches_range : armIsa.Hints := _decH #[
  "ZS34041516171819131A0B0C0D0C1303730A0D0E330E2C1F0F0F0G0G3H0H01032301220I1H0J0E4A1C0K0E",
  "030E2L0C030E0L0E030E5M030E0K0K0E0N3N01220I1K0E2N010O030E0A0C030E0A030E0K0E4M030E0K0O03",
  "0E0A0C030E0A030E1E030D1303730K0D0E330E0303030H030P0E0P0E160D0613030D060613030DH094084A",
  "5NBC6E7G85QI9090000984I940A5NBC6E7G85Q1390100984I940A5NBC6E7G85Q1A9010614001000094084A",
  "5NBC6E7G85QI91P90102DXMGA5NBC684G85Q40XHPI9E7XKFXRH1RD0104D4084A5NBC6E7XHPY7HXKFXMGG85",
  "QI91MD0100FA5NBC684Y7HG85Q40XHPY8JI9Y6RE7XKFXMG23MFm0209JYBMA5NBC684Y7HG85Q40XHPY8JI9Y",
  "6RE7XKFXMGYA3Z7KYEA1NJiXW0105IYBMA5NBC684Y7HG85Q40XHPY8JI9Y6RE7XKFXMGYA3Z7K0IaXW0002JA",
  "5NBC684Y7HG85Q40XHPY8JI9Y6RE7XKFXMGYA3YBMYEAZ7K0JiWm0007IA5NBC684Y7HG85Q40XHPY8JI9Y6RE",
  "7XKFXMGYA3YBMYEA0IaWm0007E4084A5NBC6E7G85QI9XHPY7HaPMXKFXMG0E0000E4084A5NBC6E7XHPY7HaP",
  "MXKFXMGG85QI913E0100E4084A5NBC6E7XHPY7HaPMXKFXMGG85QI91AE01070000000140010001020011f46",
  "eWeeWWWWuWbgrWWWWWWWWZcWWWWWXmWWidWWZsWWWuWbmWWicXuWiXmWgrgWWXgr90aWWWXXWWeWmWWWWXYWmY",
  "WYWWmmaWmeaWYXWaYWWeXWXWWWWYXWWWWWmXWWWWWWmWW00YWYXWmmWaWgWWWWenWfXaXWWeeYefaYWemmYXWW",
  "amoWoeXWemmeWWmeWqWWWWgeWW00XYWeXWWWaaWWWWYWXYWWWWWWmWWWZmWXoWeWeWWmWWWZWumWWmYWWWeWWW",
  "W00Zx/xz+kl/p/X////cy/byty//ldvlbtx/a+/xy//och+Xlz/a+/l/+/d+Z////Xl//V0000523450"]
@[expose] def ext_kissat_flush_binary_watches_range : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_rewatch_clauses_range : armIsa.Hints := _decH #[
  "bM4Q1G1L6E470D3620010200340400300000041M0M096K2801020K3K0K0K3000000K1O0P040H0E1C300030",
  "363I362H010206340406360606047K3S2801020K3K0K0K3606060K1O0P040H0E1C30363T2U3V030X00U000",
  "00D00080C1O060A0O06060A0O2H0K1A06063404060C080D5000090D09090P013P0104000D0001080D54062",
  "U0600000D00040C1O030A0O03030A0O2K081H0A0A39090A0C040D5000070A0E030D03030P013P0109000D0",
  "001040D590A070A0E270A0EQ0010001005CLAG8Q4B6X11A5010174BCLAG8Q6X1O7KA07X00018CLAGT68QKA",
  "O74B6X1148X4102A4BKA8QXK9XJMAGCL6X1O7T61PAu0110ACLAGXK9T68QKAO74BXJM6X13P4HAY8350DCLAG",
  "XK9T68QKAO74BXJM6X1XNHXM4XLP1KDbY810394BKA8QXK9XJMAGCL6X1O709e000194BCLAG8Q6X1O7KAXK9X",
  "JM1H9X0110A4BCLAG8Q6X1O7KAXK9XJMYV00AX0002A4BCLAG8Q6X1O7KAXK9XJMYV014AX0102A4BCLAG8Q6X",
  "1O7KAXK9XJMYV03HP4AX0330E4BKA8QXK9XJMAGYV0O7CL6X1a0Ha24a1Pa6K0Eja0002D4BKA8QXK9XJMAGYV",
  "0O7CL6X1a0Ha24a1P1KDba0104A4BCLAG8Q6X1bHTO7bQX0bOVbKU0A+000014B010001B4BCLAG8Q6X1bHTO7",
  "bQX0bOVbKUbP30BX+0002E4BCLAG8Q6X1bHTO7bQX0bOVbKUbRUbP3c08bV00EY+0000E4BCLAG8Q6X1bHTO7b",
  "QX0bOVbKUbRUbP3c08bV00EY+0006J4BCLAG8Q6X1bHTO7bQX0bOVbKUcO6cGAcDHbRUcM4cEKbP3c08bV00JY",
  "m+000778QCLAG4B6X1bHTO707Y000014B010001ACLAG8Q6X1bHTO74BbOVdUUbQX00Az0002DCLAG8Q6X1bHT",
  "O74BdV6bQX0dUUe30bOVe440DYv0000DCLAG8Q6X1bHTO74BdV6bQX0dUUe30bOVe440DYv0007ICLAG8Q6X1b",
  "HTO74BeSAeKHeHKdV6eQ9bQX0eI8dUUbOVe44e300IXsX0001060670810592eN6ZM6amXWWWzmWWWZmWWWZsW",
  "ZnaWWWWWWYWXxWWWWdWWWdiWdYeWWWWWWdiydkWWWkZmcZnuXukWxmzuyZmWWZmyXtWWydWjukZ+L0YWaeWWae",
  "aWmaYYWWWmWWWgWWneWWeWWemeXWeaWWXWWWWqWXYWWWWWWWnWWWWWWWaWWWWWWWWYWWaeWWWWWWWWWWWWYWWW",
  "00XWWaWWYaYWeYXXWWWfWWWXWeeaeWWWWaeaWmaYWWWoWWWYWmmemWWWWWemWWWYmaWWWWWgWXWWWWYaWWWWqW",
  "WWWWbWXWaW00eWXWinWWWXmemeXoafnWWWWWWaWWWvYWWWZWnWZaepYWWWWWWeZaiZcWWYdXuYWmueydWfmaua",
  "XmWWnukWpYakZmaucWW00X/y//p//vtx/lxyy///a///z/lltl////plt+/tv//+f///x++/k//////kf///u/",
  "t/////Z/z////xol//+d/////n/z/t/V0000A23450ABCD6"]
@[expose] def ext_kissat_rewatch_clauses_range : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_rewatch_arena_impl : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_rewatch_arena_impl : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_kissat_flush_binary_watches_impl : armIsa.Hints := _decH #[
  "ZG28081J1N1L1K141613070C0D0C160676030D0E360E2C1F0F0F0G0G3A0A01062601221626012I150B0A0E",
  "4H1C060E03030E0M3M0122130E0M3M012I11030E2M01030O060E030C060E03060E030E4P060E1E060D1606",
  "760H0D0E360E010606060A06090E090E160D0613030D060613030DK0840789JBNDLM7FKH4080000878H440",
  "9JBNDLM7FK1680100878H4409JBNDLM7FK1380106140010000840789JBNDLM7FKH41980102CXLGH4789JBN",
  "M7FKXJFDLXG940XQA16C0102CXLGH4789JBNM7FKXJFDLXG940XQA1RC0104CXJFDLXG9XLGYGAFK40789JBNM",
  "7H41PC0100FYE5H478YFBYDR9JBNM7YGAFKXJFDLXG9XLG4026PF9203JYJP9JBN78M7YGAFKXJFDLXG9XLGYI",
  "640YR3YMHYE5H4YFBYDR1MJbuW0103JYJP9JBN78M7YGAFKXJFDLXG9XLGYI640YR3YMHYE5H4YFBYDR1MJbuW",
  "0105IYJPYE5H478YFBYDR9JBNM7YGAFKXJFDLXG9XLG40YI6YR30IaWWI000JYE5H478YFBYDR9JBNM7YGAFKX",
  "JFDLXG9XLG40YI6YJPYMHYR30JiWW900AIYE5H478YFBYDR9JBNM7YGAFKXJFDLXG9XLG40YI6YJPYMH0IaWW9",
  "002D40789JBNDLM7FKH4XG9YGAaFPXJFXLG0D0000DXJFDLXG9aFPXLGYGAFK40789JBNM7H416D0100DXJFDL",
  "XG9aFPXLGYGAFK40789JBNM7H413D0105B40789JBNDLM7FKH4XG9YGAaFP0B000300000001400100001eG6e",
  "WeeWWWWWcWXgreWWWvmWWWWWWiWWidWWcZmWXiWWuiWicXuWiXmWgrgWWXgr90aWWWXWmWWYWaWWWWWemWaaXW",
  "aWWXWWXWaeWmYXWWWWYWmXWWWWWmXWWWWWWmWW00YWYXWmeWWnWYmWWWYaeWYYWoYeXWoWmmYWeeXWoWeXXWWm",
  "meWWmeWqWWWWgeWW00mYWYWeWWXXWWemWWWWaWaWWWZmWWXuWWaWWWcWWZWumWWmYWWWeWWWW00Zx/xz+ld/+y",
  "/ul///vtd/xv+hvlz+Z++/x/llz+h/lzz/++/l/+/d+Z////Xl//V000042345"]
@[expose] def ext_kissat_flush_binary_watches_impl : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48)]

@[expose] def hint_kissat_flush_binary_watches : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_flush_binary_watches : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_impl", [i64], []), 96)]

@[expose] def hint_kissat_sparse_sweep_clause : armIsa.Hints := _decH #[
  "d16R151F1N140303030606060C0A0D5H0H4K0H4K0H4K000H0D1E0A5H000E0A060P061J0P16060M0C5H0808",
  "0E2911080E2801280C02060E3K060E1101010A2A3903030K0K080A0A0D1A1N0C1O0H040O1H0H040O3P1M14",
  "0H0H35050H0C0N0C2A0A0J0D2J0105130C03010N0C250H2603030D1A1P0C1O030H0O13030H0O3814130H0H",
  "3M0M0H0C0P0C2A0A16060N0D2N010M160C06010P0C2M0H160626060406060D19182P03033K0K01061A0E06",
  "180E030D1303730H0D0E330E06160673260I0106060A0D1A1H0D0A1H0C1K0814191P0H0M4A1C1A0C0A1A01",
  "2C0A0A4A0A1A0A2A062606Q001A0010137AL3O6103111037AL3O6103111037AL3O61031115540C5YBX2AR6",
  "31K50110CEFY7JI4Y8P40C5YBX2AR637AGNYCM2K6Cm0231GYEKEFY7JI4Y8P40C5YBX2AR637AGNYF6YJHYCM",
  "YK80GXjW1003FEFY7JI4Y8P40C5YBX2AR637AGNYF6YEKYJHYCM0Fkm0009640ZMX3ZUKZUX2ZQ9ZQX406XU00",
  "014X5010001740ZQ9ZQX4ZUKZUX2ZMX3ZS307ZU002A40ZQ9ZQX4ZUKZUX2ZV8ZS3a4AZMX3a6N0AgU000A40Z",
  "Q9ZQX4ZUKZUX2ZV8ZS3a4AZMX3a6N0AgU006F40ZQ9ZQX4ZUKZUX2b1HaP4aLPZV8aV5ZS3aNMZMX3a6Na4A0F",
  "bmU006140010000240ZMX3022001640ZMX3ZQ9ZQX4ZUKZUX206XU002940bT6ZUKZUX2c2AZMX3ZQ9ZQX4c4P",
  "09dC000940bT6ZUKZUX2c2AZMX3ZQ9ZQX4c4P09dC006E40cVHcN3cJ8bT6cTMZUKZUX2cL4ZMX3ZQ9ZQX4c4P",
  "c2A0EZt0009540eDPe89e34eQ6050000740eDPe89e34eQ6eKKeS81370100740eDPe89e34eQ6eKKeS81A701",
  "070000003940fU3gN9gPPg56gQHgL4gJ8gIK092002840fU3gN9gPPg56gQHgL4gJ808200TYM2311Y1221142",
  "33E3231F023289230902079162902F12E3F230902079162902F12E3Y3230902079162902F12E3E23090207",
  "90229002290F2309020790229002290YB230902079022900229062212YP2290322114cS6ZB6a26YM6iierm",
  "iaWnjmraegWWxaofYWcWXgreWXXWyjeWeWecWWYWiWeZWXurmWeWWYmYWXmWWmZWWiWdYsWXWWWgWXxWWWyWWu",
  "iWhWZmYeWZuWW+dnylWWWgL0YWaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWmWeaYXWWgWWWWYWWnWWWWWWWWWW00mYYWWWXXWmgWWWWWXWYmWWWYaaaWWYWWWWWemeXWmWWamWWWaWmmeaW",
  "WWYaYWeaWWoWWWWmYYXWmWWYqeWaoXWmmXWXWWXWWemWWWWWYaWW00aWWWWWWWWamWWWWYWXWWWWWYWeWWXXXW",
  "WieXWWWWYaWWWaeWXYaumWWWWWWYWWWnWWWXYWaepYWWWWWWWeWvWWWiWWeaWXWXmaXWWeWeZWucXWXsW00X//",
  "////++/xx///zz+/Z/////y/ul///vtnt//x/////c/lz+l//ol///t++/lt///vtx/lp/+f///+/xxz+///ud",
  "d/ohz++/z/z//y//kl/////vt//V00040"]
@[expose] def ext_kissat_sparse_sweep_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_kissat_rewatch_arena : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_rewatch_arena : List (SigEntry × Nat) :=
  [(("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_kissat_move_redundant_pass2 : armIsa.Hints := _decH #[
  "XB60171G0A0A0C1J0M0F3909090R0N0N0C0D0C1804080P2P2P280K080D0E480K0E1C3K0K0E2R0J0F150E0O",
  "066034L567X50300009C7EG8HA0564L7X563GA1590101FA0568H4L7X563I5R9LFGAJJC7SREGKM0Fe0000GC",
  "7SREGKM8HI5LFR9UNA0564L7X563GAJJ1KGY0100GC7SREGKM8HI5LFR9UNA0564L7X563GAJJ1KGY0106DC7E",
  "G8HA0564L7X563I5R9LFGAJJ0DXW00030204952308YQ22801YK6mXWiZnWdWWivmWWWdWWL0mWXWaaWYWWWWW",
  "XWWWW00eWWmYYWXeWWWWqmWWe00aXmWWWaWWWWWapWY00Ztd/+/xv/yd///+Y///lV00013234"]
@[expose] def ext_kissat_move_redundant_pass2 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_buffered : armIsa.Hints := _decH #[
  "aD5R1F1G150E39090J3N0N081C0C0M0M0C0D0C1K040K0P2P2P2K0H0K0D0E4K0H0E1C0C5K04040E0H0E320H",
  "0E2K0K010H0E002J00060E0M0M0C0D0C1K040K0P2P2P2K0H0K0D0E4K0H0E1C03060E0C5K04040E0H0E320H",
  "0E2K0K010H0E33060E0J03060E260L0G0R0R0C150P0J3404040F0M0M0C0D0C1K080K0929292K0H0K0D0E4K",
  "0H0E1C3H0H0E2F050J1N0E0E00I037A4B672033020077A9R4B67DGBFF5360370302CJ37A9R4B67DGBFF5H6",
  "S8I0MJ0CYW0001EJ37A9R4B67H6S8I0MJDGQNBFF5X1M0EXe0000FJ37A9R4B67H6S8I0MJQNX1ML9DGBFF51H",
  "Fu0100FJ37A9R4B67H6S8I0MJQNX1ML9DGBFF51HFu0107EJ37A9R4B67H6S8I0MJDGQNBFF5X1M1HEXe0118F",
  "I07A9R4B67H6S8J3Z1MMJQNDGBFF5L90FXm0000FQNI07A9R4B67H6S8J3MJZ1ML9DGBFF51HFm1100FQNI07A",
  "9R4B67H6S8J3MJZ1ML9DGBFF51HFm1108DI07A9R4B67DGBFF5H6S8J3Z1MMJ0DaW0000FI07A9R4B67H6S8J3",
  "Z1MMJQNDGBFF5L91HFXm011934Bb60670300009b9LbAG7Ab86b604B67b73bCR1N90101Fb86b607A4B67b73",
  "bENbN4bHJbCRbF5b9LbOFbAGbGP0Fe0000Gb9LbOFbAGbGP7AbENbHJbN4bQMb86b604B67b73bCRbF51HGY01",
  "00Gb9LbOFbAGbGP7AbENbHJbN4bQMb86b604B67b73bCRbF51HGY0106Db9LbAG7Ab86b604B67b73bENbN4bH",
  "JbCRbF50DXW0001060370590912ZM6cF6YWaXmkaWyWXpcWWWWyWWWWWyWcWkWXyWWmZmWciuWWWWcWWiWyWZu",
  "XWdWWivmWWWYdWYL0YWWaWmmWeWWWWWaWWWWaWmWmWeWeWWXWYWXWWWWWWmeWXWWmWmWWaaWYWWWWWXXWWWW00",
  "XWWYWeeWbWWWWYoWWXWYWeWfWamamWenXWWqWWWWgeaWWoWfWfWWoYWXeWWWWqmqWWe00mcWWWWmWWWWWoiWeW",
  "WWiWoWYWWyWWWWWYWWWWWYWYWXaWaWfuWWWWaWWWWWaWpaW00ky//x/ld/m////uh//z/v/d/b/o/o//kjy/+Z",
  "////Xlp/+h/b/b/+xv/yd///+Y+t//lV000042345"]
@[expose] def ext_kissat_move_redundant_buffered : List (SigEntry × Nat) := []

@[expose] def hint_kissat_move_redundant_clauses_to_end : armIsa.Hints := _decH #[
  "S4A0E583H0H0H1C080K060E11160X60K160X60E5H2K0K060H060E160A1A40000000044054638A1K4010044",
  "054638A26K4020545440638A1640101020G11J6nWaWjumeeWakuH0YWWWWWWeWWW00XWWWbXYaWWW40YWeauW",
  "WWWnce00d//y///qihol//N00000"]
@[expose] def ext_kissat_move_redundant_clauses_to_end : List (SigEntry × Nat) :=
  [(("kissat_move_redundant_buffered", [i64, i64, i64, i64], []), 48)]

@[expose] def hint_kissat_sparse_collect_impl : armIsa.Hints := _decH #[
  "aV2L1N151B1Q100H1001160C0E230O2A301C0O00000O0K0E2103101C0300000E333A1C03000A000E2E7P0O",
  "2X03A08090K08000O243808000O1C0K0E230C140E200C1E0K0K0K0K0K191C0O0A0P0O11010101000J0P0P7",
  "C040C4K08080E0A0E320A0E2K0K010A0E070C1C0J0J1C0C0X70T010U0X14700070E7E5E4026060U000U0E4",
  "3100070060D0O300O70010E1E4023030U000U0E4H1A0A7A000D0O3A0O100C1000T001000100A4V6LHHHX8E",
  "QA5AX48N8X3CB26TA0204B6LM6EQ4VHHHX8A5AX48N8X3CB20TB0200A4V6LHHHX8EQA5AX48N8X3CB0A0000B",
  "4V6LHHHX8EQA5AX48N8X3CBM620KB0206C6LM6XDTEQ4VHHHX8A5AX48N8X3CB10C0100D6LM6XDTEQ4VHHHX8",
  "A5AX48N8X3CBXH00DaW0002E6LM6XDTEQ4VHHHX8A5AX48N8X3CBXVAXO00EaW000244V6LHHHX847UTX14040",
  "044VY7X96LHX867UTX1X7B40600B4VY7X96LHHHX8EQA5AX48N8X3CB7G7UTX1X7MB0700B4VY7X96LHHHX8EQ",
  "A5AX48N8X3CB7G7UTX1X7MB0702LYB7YCUYDTYEX1YFX7YGM4VHHHX86LEQY7X9YLX0A5AX4YAG8N8X3CBYPAY",
  "HP1KLmaW0113MYB7YCUYDTYEX1YFX7YGM4VHHHX86LEQY7X9YLX0A5AX4YAG8N8X3CBYPAYHPYSK14MmaW0100",
  "NYB7YCUYDTYEX1YFX7YGM4VYLX06LYAGYPAHHHX8EQYHPYSKYR9A5AX48N8X3CBY7X910NXa010BKYDTYFX7a1",
  "9YGM4VY7X96LHHHX8EQA5AX48N8X3CBaD0YB7YEX1YCUYLX00KnWW0001OYDTYFX7a19YGM4VY7X96LHHHX8EQ",
  "A5AX48N8X3CBaD0YB7YEX1YCUYLX0aGPaEJYAGaP41AOYnWW011AFa19YGM4VY7X96LHHHX8EQA5AX48N8X3CB",
  "aD0YB74UTX1X7FeW040344VcJX1cITcG704000084VcJX1cITcG7cHU6LHHHX808000254VcJX1cITcG76L1U5",
  "01011d7310101001d7316101036e0B4VY7X9dR7dUX1dTT0600009e0B4VY7X9dR7dUX1dTTdSU6LHX8090005",
  "74VdUX1dTTdR76Le0BY7X91U701014e0B4VY7X9dR70400005e0B4VY7X9dR7eOH1A501005e0B4VY7X9dR7eO",
  "H105010H020C93232H1233I6234JYK235102215262J42I32H2Y9431K30EOA2E02K12J42I32H23A2E02K12J",
  "42I32H20A2E02K12J42I32H2Y4A2E02K12J42I32H2082E02J42I32H2022K1022J4YR22J4Y620192aU51YI6",
  "YWuWbgrWreWXtWeWYWuWbgrWreWXtWeWWWWWaWYWWZWdWWyWhtWWWWaWWZWXmYXxWZsWWWWbxWWbWWWWhsWWmn",
  "gL0eWmWWWWWWeWWaWomeWmWWWWWWeWWaWmWaWWWWeWeWaWaWWXWWWWWWWWWmeWaWWWWWWWWeWmWaWmaWmWWWXa",
  "aWW00eaWgWWWWWWaWWYWeeaWgWWWWWWaWWYWeWYWWeWamamYeYeWemWWgqneWWeaaYamWeWWmmaWeWYWeYWfYm",
  "WmoYWW00eXWWWaWWXWpWWWWWeXWWWaWWXWpWWWWWmWWWWWWfWXWYiWXpaWWiWWeXWWmWavWXoWWXWWvWmWWWWe",
  "XoWWWWW00X/lp/X//////p//x/llp/X//////p//x/l/x+zl/s/o/vlvl/k///Wcjl/dlptxsXxd/+k/p/l/v/",
  "lx/Ww/+khx//V0006B23450ABCD6L"]
@[expose] def ext_kissat_sparse_collect_impl : List (SigEntry × Nat) :=
  [(("kissat_flush_binary_watches_range", [i64, i64], []), 96),
   (("kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64]), 192),
   (("kissat_move_redundant_clauses_to_end", [i64, i64, i64], []), 64),
   (("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool]), 240)]

@[expose] def hint_kissat_mark_reason_clauses_impl : armIsa.Hints := _decH #[
  "V3301141P1M1K13191N1A0A130O3303030E2H0C130O030H0D2H080H0H0A030O3000000018GK56MNEMCPK9A",
  "4401A801019GK56MNEMCPK9A440TA0900000cWYZWiYgrgH0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW",
  "00Zu//dllt/l///N00000"]
@[expose] def ext_kissat_mark_reason_clauses_impl : List (SigEntry × Nat) := []

@[expose] def hint_kissat_sparse_collect : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_sparse_collect : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 384)]

@[expose] def hint_kissat_mark_reason_clauses : armIsa.Hints := _decH #[
  "V3301141P1M1K13191N1A0A130O3303030E2H0C130O030H0D2H080H0H0A030O3000000018GK56MNEMCPK9A",
  "4401A801019GK56MNEMCPK9A440TA0900000cWYZWiYgrgH0aWWmmmeWWWWW00YWWeeeaWeWWW40YaWWWaWWWW",
  "00Zu//dllt/l///N00000"]
@[expose] def ext_kissat_mark_reason_clauses : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_kissat_collect_lit_rank,
    hint_kissat_flush_binary_watches_range, hint_kissat_rewatch_clauses_range,
    hint_kissat_rewatch_arena_impl, hint_kissat_flush_binary_watches_impl,
    hint_kissat_flush_binary_watches, hint_kissat_sparse_sweep_clause,
    hint_kissat_rewatch_arena, hint_kissat_move_redundant_pass2,
    hint_kissat_move_redundant_buffered, hint_kissat_move_redundant_clauses_to_end,
    hint_kissat_sparse_collect_impl, hint_kissat_mark_reason_clauses_impl,
    hint_kissat_sparse_collect, hint_kissat_mark_reason_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_defrag_vectors_impl", [i64], []), 48),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect
