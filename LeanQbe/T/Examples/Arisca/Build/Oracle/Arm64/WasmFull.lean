module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X6))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X4))),
  ((XRegOrSp.reg (XReg.X5))), ((XRegOrSp.reg (XReg.X9))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X13))), ((XRegOrSp.reg (XReg.X14))),
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X11))), ((XRegOrSp.reg (XReg.X12))),
  ((XRegOrSp.reg (XReg.X15))), ((XRegOrSp.reg (XReg.X7))), ((XRegOrSp.reg (XReg.X8))),
  ((XRegOrSp.reg (XReg.X2)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.eq)), (.flag (LeanQbe.T.Arm64.ArmCond.cs)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X5)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X3)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X1)))), (.gpr ((XRegOrSp.reg (XReg.X14)))),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.slot 9 .w64), (.slot 10 .w64), (.slot 17 .w64),
  (.slot 14 .w64), (.slot 16 .w64), (.slot 18 .w64), (.slot 12 .w64), (.slot 11 .w64),
  (.slot 15 .w64)]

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

@[expose] def hint_arisca_full_solve_and_check_aig : armIsa.Hints := _decH #[
  "bP6000000102030202020405060704181917121A01020B020C0D001D050001051D020100000C020B0B0202",
  "05021E1F0003010G03050H0B0B0B050E050E0E010E050B0B0I0B0B0B0B0B0E0B0E0D011G0H0G0J0H0H0H1J",
  "0H0H0H1J0H0H0H1J0B0H01031H0H1J0B030G0D015E0E4H0E4H0E4H0B0E01035E0B030B0G3G050D050K050G",
  "030I0F1D127F0201052F051F1F6D011702120B173B173B17320F02010312370F030D1601124702074B0207",
  "4B02074B0F0201131612470F0316H001600108DX1AN46K7FP8L6VGVLT7R9MM5IX6C0D+100JJYLNXS2YAOYH",
  "PY0F6K7QX1AP8XLCL6VLT7R9XQRXMSMMN4Y7H0Jka1000KX1AXS2Y7TXLCN4YTEYLNYAOYHPY0F6K7QP8L6VLT",
  "7R9XQRXMSMM1BKZmY1100KX1AXS2Y7TXLCN4YTEYLNYAOYHPY0F6K7QP8L6VLT7R9XQRXMSMM1BKZmY1105IXL",
  "CX1AL6VLT7R9XQRXMSMMN4P8YLNXS2YAOYHPY0F6K7Q0IYXQ000JYLNXS2YAOYHPY0F6K7QX1AZVGP8XLCL6VL",
  "T7R9XQRXMSMMN41BJya1100JYLNXS2YAOYHPY0F6K7QX1AZVGP8XLCL6VLT7R9XQRXMSMMN41BJya110BDX1AL",
  "6bJIbFKXLCN4P8VLT7R9XQRXMSMM0Dy1000DXLCX1AL6VLT7R9XQRXMSMMbJIbFKN4P81FDXQ100DXLCX1AL6V",
  "LT7R9XQRXMSMMbJIbFKN4P81FDXQ1035L6bJIbFKX1AP80580007X1AL6bJIbFKXLCN4P81F711007X1AL6bJI",
  "bFKXLCN4P81F711055L6bJIbFKX1AP81F581005L6bJIbFKX1AP81F581005L6bJIbFKX1AP81F5810S040010",
  "12O23A36239202249X823B21225A123C2323I6B224B443E03F7823G582289B23H9Z6229E0225G0K33A34B3",
  "0138337C31D32E3623D635F0600F0512F50226D6222G1229E222261436935F0406129H1I2A32B42102382C",
  "72962F52D12E2X2226A3222B3226C522690XyWWZulXydmWWZmWZqzdemWgrfaWmWgrgWWWWWW+WW+dnylWWWm",
  "WXWmeWWWWWWWWWWWYmWWWYWWXWWgrWWW00XWWYaWWWWWWWWYWWmWWWWWWWWWWWeXWWWWWWWWWmWaWWWWWWWWmW",
  "eWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW00mWXYWWWWWWWmnWWgWWWWWWfWWWWaWqWWWYYfgWeWYmWWWWWYeeWb",
  "WWWWWYeWWWaYebbeYWgXambggXWWXWoL0aWXWeXWaWmWWWWXWWWWWWWWWWWWWYWWWWXWWWWYWeZWucXWWWWWma",
  "YXWWWWWWWeZWmWWqWWmWWWWeWWWqe00X/////+l/zv//////+ky//X//////b////p+Z///xuXh/d/ul/////v",
  "ld/m/////vl///qvWWXlv/hzs/nheX//yygL000J0"]
@[expose] def ext_arisca_full_solve_and_check_aig : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624)]

@[expose] def hint_arisca_full_solve_and_check_bytes : armIsa.Hints := _decH #[
  "XA50000007030707070B050F020I1E1800010603147B0401052B05370707050605061I1I2I2I2I2I1I0702",
  "40016001087P85G6KK2JFLINE0700007P85G6KK2JFLINE1B701007P85G6KK2JFLINE1B7010402049Y2A32E",
  "33434F31230622260222210XgrgqmWXeXWWrgqWXeWW00eWmYWWWWWWWWW00YeWWeXeWWWaqWeaL0eWWWWXYWW",
  "WWaWWWYWWbY00d///////vd//dyd///ot/dYL00050"]
@[expose] def ext_arisca_full_solve_and_check_bytes : List (SigEntry × Nat) :=
  [(("ar_parse_aig", [i64, i64, i64], [.bool]), 96),
   (("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]), 30880)]

@[expose] def hints : List armIsa.Hints := [hint_arisca_full_solve_and_check_aig,
    hint_arisca_full_solve_and_check_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720),
   (("ar_rd32", [i64], [i32]), 0),
   (("arisca_check_aig", [i64, i64, i64], [.bool]), 624),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 96)]

end LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmFull
