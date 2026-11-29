module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X1))),
  ((XRegOrSp.reg (XReg.X19))), ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X21))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X23))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X25))),
  ((XRegOrSp.reg (XReg.X26))), ((XRegOrSp.reg (XReg.X6)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X2)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.flag (LeanQbe.T.Arm64.ArmCond.cc)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X23)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.flag (LeanQbe.T.Arm64.ArmCond.hi)), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X27)))), (.slot 0 .w64),
  (.slot 2 .w64), (.slot 1 .w64), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.slot 5 .w64), (.slot 8 .w64), (.slot 6 .w64),
  (.slot 3 .w64)]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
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

@[expose] def hint_bv_write_u32_le : armIsa.Hints := _decH #[
  "C30010202120202120202130301040010120XXX000000YYY10///V00000"]
@[expose] def ext_bv_write_u32_le : List (SigEntry × Nat) := []

@[expose] def hint_bv_check_miter_root : armIsa.Hints := _decH #[
  "L4404040204000002150210000215021000040410061001000108020310204102301322204230222220423",
  "022222000000XWaW00omYWgO0y/z/t/VZWYWeW0001234"]
@[expose] def ext_bv_check_miter_root : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0)]

@[expose] def hint_bv_eval_miter_with_retry : armIsa.Hints := _decH #[
  "G37040807297A0907062A062B0C040407600140010045D4E6F9814401015B46F985D4E0500005B45D4E6F9",
  "81A501005B45D4E6F981A5010355D4E6F98B4050001060560320710eWbgrW00eWYaWmWWWW00aaWYWgWWWW8",
  "0XWWWWXWWWW00dqd/v/X////DhuWcW+WWWWI000534578"]
@[expose] def ext_bv_eval_miter_with_retry : List (SigEntry × Nat) :=
  [(("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 160),
   (("bv_eval_program", [i64], [.bool]), 560)]

@[expose] def hint_bv_bitblast_to_amit : armIsa.Hints := _decH #[
  "YM6G0G000C000C05000C000F0F00062H0E1G100000001F0F0F100000000010000E021E180202022D1I0J06",
  "0I0I0K0K080202020G061L05113F0E0E0203030E0F0F0D0C121E2J3I0L053333071F0201330F01330D0C00",
  "0050010001046849L4D7E6H520600098Y7MXP884Y3KY48XKNXLOQH080000BY7MXP884Y3KY48XKNXLOQHY0I",
  "YBLXUJ1DBXe01028Y7MXP884Z0EZ7IZ8LZ3JY3K1D8YG1070A09A04B0700C6031XN20815431832102081I23",
  "02X32211322120kZmWyyZsqWWXuYWWWXeWWWnXWWWWWW00eWWWWWXWWWmWWWWWWWWWWWWWWWfWWYW00aWWWaWW",
  "mWWeWWWeXeWeWWWWWWeWaWnf50dXuWiiXoWWmayWWZcWXWYgaiWWYmeaG0d//p///t/+///d///lzl/d//////",
  "l/p+jaLiWWWeWXWWWuWWWmYmWuWWWWWWmWiXoxA003A34578DEF9C"]
@[expose] def ext_bv_bitblast_to_amit : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 608),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_write_u32_le", [i64, i64, i32], []), 0)]

@[expose] def hint_bv_solve_bytes_art : armIsa.Hints := _decH #[
  "ZR6G0G0G000C000C000C00010100062A0900061G121101220G120202021P0P020101011000020112120202",
  "0222110Q060102010Q0700000B0R06001Q790Q0706290642122112022G192R3S0510071Q3T3T0Q0T3U3U0Q",
  "0T3U3U0T0U3Q3Q0Q0T3U3U0T0U3Q3Q0Q0T3U3U0T0U3Q3Q0A0Q071C101Q3T3T0Q0T3U3U0A0C10700100010G",
  "DY1PYI064737NX1VXSX0XTX1QAQX2Y32Y81YGR0DZW0000DY1PYI064737NX1VXSX0XTX1QAQX2Y32Y81YGR19",
  "DZW0100DY1PYI064737NX1VXSX0XTX1QAQX2Y32Y81YGR19DZW01048YI064737NY1PZL9ZSSZOR1A8c01008Y",
  "I064737NY1PZL9ZSSZOR1A8c01008YI064737NY1PZL9ZSSZOR1A8c010V08320046060031H23102434A30B5",
  "42B02010433B2A43230A322B352352E43123412222112362022260237102227023620226112381020G1022",
  "B3B2214122A052262XL430131G0202102210322B32422526632268022G162262022620XxmzuWWdkZtXxmzu",
  "kydkZtXxmWdjYYqorWaWYrgmWWWbWWWXXZbWWWWWW00XWWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWWWYWeWWWWWW",
  "WWWWWWWWWWXaWWW00mWWWWYaWWWWWWWWWWWWWWWWWWmmWeWWWWXWbWWWWfYXWWWWWWeWfWWmfaL0zukuWYZtXx",
  "WzukudkZsXxmzmWZaWeWWWWWWmWWWWfmWaWfaiXWWWWgao00X///+l////xp/////////////////+k//l////",
  "y/m////avy//////l/j/+kaoLXmWWWWaiWWWWWWWWWWWWWWWWWXnWWmWWWWZWlWWWWxcZWWWWWWmWoWXnxjA00",
  "9234"]
@[expose] def ext_bv_solve_bytes_art : List (SigEntry × Nat) :=
  [(("bv_validate", [i64, i64], [.bool]), 160),
   (("bv_check_miter_root", [i64], [.bool]), 32),
   (("bv_eval_miter_with_retry", [i64, i64, i64], [i64]), 608),
   (("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 608)]

@[expose] def hint_arisca_check_amit_bytes : armIsa.Hints := _decH #[
  "YE6G0G0G0615000C000C000C153G070K0J01070I0I00010101050101010A060D0E1Q7P0Q07062P06411011",
  "0101220202210G0G0K051E0E021E1A0938000008040C00051004100710180E2214000610700100010E9XDD",
  "6M7O4FX2IPJOKQ0XEE0900009PJOKXDDQ0XEE6M7O4FX2I1P901009PJOKXDDQ0XEE6M7O4FX2I1P901055XDD",
  "6M7O4FX2I0500007XDD6M7O4FX2IPJYLK147Y01025XDD6M7O4FX2I14501050807A03B042051J4310306320",
  "F1020D1Z320810ZWWWWWZmWWWmeaorWaWYrgmWWWWWWWWe00eWWWWWmWWWWWWWWWWYWeWWWWWWWWWWWWW00aWW",
  "aWeeWWWaqWWWWWXWbWWWWaYWegYfaoL0XWWWWWvuYWWYXmWWWWWmWWWYnzaWWaoW00////n//t/ld///st////",
  "/y/m////px/dZxaowLkWWeWmuWWWfeWWWWWZWlWWWWiaWuyaxjbA002834578DEF"]
@[expose] def ext_arisca_check_amit_bytes : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 608)]

@[expose] def hints : List armIsa.Hints := [hint_bv_write_u32_le, hint_bv_check_miter_root,
    hint_bv_eval_miter_with_retry, hint_bv_bitblast_to_amit, hint_bv_solve_bytes_art,
    hint_arisca_check_amit_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("bv_read_u32", [i64, i64], [i32]), 0),
   (("bv_init_workspace", [i64, i64, i64, i64], [.bool]), 160),
   (("bv_eval_program", [i64], [.bool]), 560),
   (("bv_validate", [i64, i64], [.bool]), 160),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 608)]

end LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Art
