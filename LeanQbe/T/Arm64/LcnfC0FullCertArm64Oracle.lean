module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  ((XRegOrSp.reg (XReg.X22))), ((XRegOrSp.reg (XReg.X0))), ((XRegOrSp.reg (XReg.X19))),
  ((XRegOrSp.reg (XReg.X20))), ((XRegOrSp.reg (XReg.X21))), ((XRegOrSp.reg (XReg.X6))),
  ((XRegOrSp.reg (XReg.X1))), ((XRegOrSp.reg (XReg.X3))), ((XRegOrSp.reg (XReg.X5))),
  ((XRegOrSp.reg (XReg.X2))), ((XRegOrSp.reg (XReg.X4))), ((XRegOrSp.reg (XReg.X9))),
  ((XRegOrSp.reg (XReg.X14))), ((XRegOrSp.reg (XReg.X13))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X27))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X25))),
  ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X16))), ((XRegOrSp.reg (XReg.X7)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.flag (LeanQbe.T.Arm64.ArmCond.eq)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X20)))), (.gpr ((XRegOrSp.reg (XReg.X7)))),
  (.gpr ((XRegOrSp.reg (XReg.X8)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X21)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.flag (LeanQbe.T.Arm64.ArmCond.ge)), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.gt)),
  (.gpr ((XRegOrSp.reg (XReg.X11)))), (.gpr ((XRegOrSp.reg (XReg.X10)))),
  (.gpr ((XRegOrSp.reg (XReg.X12)))), (.gpr ((XRegOrSp.reg (XReg.X13)))),
  (.gpr ((XRegOrSp.reg (XReg.X14)))), (.flag (LeanQbe.T.Arm64.ArmCond.ls)),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X24)))),
  (.gpr ((XRegOrSp.reg (XReg.X25)))), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X27)))), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.lt)), (.slot 0 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.le)),
  (.slot 5 .w64), (.slot 4 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 6 .w64)]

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

@[expose] def hint_lcnf_alloc : armIsa.Hints := _decH #[
  "XO200102030103040105360716051605160808170108060609060906060106080501080606090609061101",
  "06061601010601020601010A0609500180010224A82182010124A8211201003C44A82281302033G14A8203",
  "00000YWWWWWWWWYXWnWW00mWWWWWWWWWWXWWWaWWW00eWWWWWoXWWoWmWaYaYaH0eWaWeWWWWWWWW40X/W////",
  "+hz/+h+//txtxsD00000"]
@[expose] def ext_lcnf_alloc : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_free_obj : armIsa.Hints := _decH #[
  "XE350206070707070206160600060616000606020216000202061600060625030002031208260206020106",
  "060A010130000000124A51162010B14A0100000YaeWaWmXWXWYWW1000YbeYWaWaWmYr20eWWWWeXWemYWeW0",
  "0d/////xnlx/t/t+luXR00000"]
@[expose] def ext_lcnf_free_obj : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_dec_ref_cold : armIsa.Hints := _decH #[
  "X62A0606150A0B0A0C071821020607070302020D1D1A0A0D2E0546170F040700030F072812091560000000",
  "234GCBEC1H301005H84GCBECK12DE5020244GCBECK11H4010064GCBECX5EK1X3D2826020174GCBECX5EK1X",
  "3DX821870101020011R6ZWWWYuWfWWcWWG0eeWWfWeWWWWWWWW00aaWeaqaWmWWgWYX00XWWWWeXWYWYWW00lt",
  "p/loZt+//mZ/xzV000042340"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : armIsa.Hints := _decH #[
  "X835061706040606060E060I0715082D020107070302020F1F11010F2D0541170815080808072612095000",
  "0000344AGEIIC416401016M84AGEIIC4PD2F16020264AGEIIC4XADX8F2626020174AGEIIC4XADX8FXD2167",
  "01001X46cWXXiWamWZWWWWH0aaWWWWWWaWWW00eWmYYWeWWbWYaWX20YWWWaWmXWXWWWW00X/d+/xx/l/uX/xt",
  "/zR00000"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : armIsa.Hints := _decH #[
  "XC420402020006000808180828160425000548484848060800094806090E0D070536170F0405030F080900",
  "030E724HA4F51B204000044F51B2HA164010044F51B2HA16401061HA0100014HA51XUEXVD040000551HAXU",
  "EXVDB21850101651HAXUEXVDB2Y2806000D02051BC36530632735833934A022A4422602229302285322721",
  "2256422560225602256YI2311022110sWWXuWZvy+kWXncWW10fYWoYWWXWWmWWWWWWaWWWW00anWfXWbWmWgW",
  "WWWWYoWWWf00YWWWWXWeaYWWWYWfW80d/oy/az/r+l/X/////uh///bV00070"]
@[expose] def ext_lcnf_clo_under : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_rt_scratch : armIsa.Hints := _decH #["21A0A00000000000700000"]
@[expose] def ext_rt_scratch : List (SigEntry × Nat) := []

@[expose] def hint_rt_scratch_cap : armIsa.Hints := _decH #["21A0A00000000000700000"]
@[expose] def ext_rt_scratch_cap : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_nat_alloc : armIsa.Hints := _decH #[
  "O2701000606030216061606051006001606067206001942094001A001022DA7112201002DA7112201002DA",
  "7112201038431730602261322600yWXgreWWmaW00eWnWWWWWaaWW00aWemWWWXYYWW40iWeWWXmmWemG0dp/k",
  "l///yxx/vL00020"]
@[expose] def ext_lcnf_nat_alloc : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_bn_dec_nat : armIsa.Hints := _decH #[
  "B370206080J070208080802100000000010Xe40q20bWW00Z/+dR00000"]
@[expose] def ext_bn_dec_nat : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_bn_require_scratch : armIsa.Hints := _decH #[
  "62606020207090000000YG000XwV00000"]
@[expose] def ext_bn_require_scratch : List (SigEntry × Nat) := []

@[expose] def hint_bn_trim : armIsa.Hints := _decH #[
  "8250A2605150621052001A001021421A10101020710XmXG0YW20aXa10mWG0dtztT00000"]
@[expose] def ext_bn_trim : List (SigEntry × Nat) := []

@[expose] def hint_bn_copy : armIsa.Hints := _decH #[
  "G350200020048484848020800194802094000000013664A5112301003664A5112301003664A5112301000k",
  "WWldpvuW00eWemWWWWWY20aWaeWWWWWn10aXWmeWe00Zp/td////+jT00000"]
@[expose] def ext_bn_copy : List (SigEntry × Nat) := []

@[expose] def hint_bn_zero : armIsa.Hints := _decH #[
  "C2500060016067206001932094000000012514A12201002514A12201002514A12201000XmWbgrWW00mYaWW",
  "WWX20eXYWWWWeH0mXWWWaa00ddzv////cT00000"]
@[expose] def ext_bn_zero : List (SigEntry × Nat) := []

@[expose] def hint_bn_nat_from_limbs : armIsa.Hints := _decH #[
  "747070603060A122001A0010135K7A4L030006043213165226162301020910232902292000eG0aA0XW00l/",
  "tB00030"]
@[expose] def ext_bn_nat_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_int_from_limbs : armIsa.Hints := _decH #[
  "G57070207030A0A020302021501010101200120010146L8A5M4K040009063363113295229202263E230104",
  "07126322317022714231702271000aXWG0eYWqA0miW00X//lx+tB00040"]
@[expose] def ext_bn_int_from_limbs : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_len : armIsa.Hints := _decH #[
  "6251A0A0A070A1001A001000900020a00ZlR00000"]
@[expose] def ext_bn_nat_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_int_len : armIsa.Hints := _decH #[
  "6251A0A0A070A1001A001000900020a00ZlR00000"]
@[expose] def ext_bn_int_len : List (SigEntry × Nat) := []

@[expose] def hint_bn_load_nat : armIsa.Hints := _decH #[
  "63516060A0A071001A00102723090229009040XW2000Xz/R00010"]
@[expose] def ext_bn_load_nat : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_load_int : armIsa.Hints := _decH #[
  "G350606150616060A060A0A070N06060A1001A00104923192230902290022111K6f1040aWW20XWeWG0Zmd/",
  "xR00020"]
@[expose] def ext_bn_load_int : List (SigEntry × Nat) := [(("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_cmp_fixed : armIsa.Hints := _decH #[
  "C3504221803091506221803092001A001032514A14201000YuWbG0XWW20XeWom1000dyl+u/T00000"]
@[expose] def ext_bn_cmp_fixed : List (SigEntry × Nat) := []

@[expose] def hint_bn_cmp : armIsa.Hints := _decH #[
  "263091001A0010306337329311023010407121000000K000X+700040"]
@[expose] def ext_bn_cmp : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_add : armIsa.Hints := _decH #[
  "D590105292F192D1F0E24093A0140288A11E2010064A5I88A166722E46020184A5I88A1D4CE66721F80101",
  "966724A5I88A1D4IFCE1D90101020B60XmccXm00YWWma00XWWeY40mYYWm00X/y//lxL00000"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : armIsa.Hints := _decH #[
  "D35211202080044040812093A013001A00101266511820100366514A282302000cWpWWC0eWWW20aWYW10YW",
  "WWW40l/p/x/T00000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : armIsa.Hints := _decH #[
  "E570F05041F0D005E091F1E0D14094001A00101666724A8851AF1460101566724A88512D450201866724A8",
  "851J4MEID1F801000XYZWW00mWmWWG0eWeXW9000/d/lz/D00000"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : armIsa.Hints := _decH #[
  "A370202080054040812092001A00101366514A282302000pW00eWW00aWX1000lp/zT00000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : armIsa.Hints := _decH #[
  "Q5107070808052D1O0D054E0E0I1P0P0E0P000F0F0E0F04092Q094001A001027728A4R915SD8661Q701018",
  "728A4R915SD866GQ1F80100A728A4R915SGQD8KDJO662F4A0207060C60D101A0C30732134D35633C319022",
  "C31227022212462D4265291F11V6mWXcWmW00eYWWWWWW00aXWWWaWeK0Y00/pyul/t/kN00060"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : armIsa.Hints := _decH #[
  "XV630Q090D040Q0I0510192D192E1P0O0D0D0D2E092D192E1P0O0D0D0D2E092D192E1P0O0D0D0D2E092D19",
  "2E1P0O0D0D0D2F0D0019292D192E1P0O0D0D0D2F09E001A00100851669AFQE4GI72881F80100851669AFQE",
  "4GI72881F80100851669AFQE4GI72881F80102951669AFQKFE4GI72881D90101A51669AFQKFE4GI7288PD1",
  "EA0101A51669AFQKFE4GI7288X6E1DA0101A51669AFQKFE4GI7288XBD1EA0101A51669AFQKFE4GI7288XOE",
  "1DA0101A51669AFQKFE4GI7288XTD1EA0101A51669AFQKFE4GI7288YAE1DA0101A728851669AFQKFE4GIYF",
  "D1EA0103951669AFQZ2FE4GI72881D90101A728851669AFQZ2FE4GIZ7D1EA0101040510180cWiZWWWuXmiZ",
  "WcXmiWucXmZWuWW00YWWXWeemWWaXWWWmaWWYWmWWeYWe00XWWWmaaeWWYWmWWeYWWXWeWWaXYa00YWaXWWaeW",
  "maXWYWmaWeYWmXWeWW00Xy//+/ttd//x+///lx//z/l//tzvqH00000"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : armIsa.Hints := _decH #[
  "L57070I0D0P0P060D004F1E0D0D04091121160601213001A0010248C5B616L1D4010088C5B616LBIEP724A",
  "2D4802070832903A02606914311307022702221102262S2262222620ZWZWWsWW00YWWWW00XWWaW90XYXWXW",
  "Wa00d///y//t/D0003223"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : armIsa.Hints := _decH #[
  "L5T0107080I0I002F1F0E0E1F0F0E0F09363606160P3001A0010258AA1724P6605000078AA1724P66C8EI2",
  "D470202040E101AX843113060kyWaeW00mWWW00eWWe90mdiWmWY00X////d//lD00020"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : armIsa.Hints := _decH #[
  "X9670707070A01060A1U2V2C0202054F0D02020409151J050602060D00060G054214020D0F09020G052590",
  "000000265X07H4X18X29B6X306000257H4X18X29B6X31X0501007JU7H4X18X29B6X3IX01G7010087HMVJU4",
  "X18X2IX09B6X32GC80200ANGPC7HMVJU4X18X2IX09B6X312A0100ANGPC7HMVJU4X18X2IX09B6X3224A0202",
  "APC7HMVJU4X18X2IX0NG9B6X30A0003APC7HMVJU4X18X2IX0NG9B6X32DFA02010C0280FA0470G90H60I10X",
  "WWYuWWWWWWiWcWWW00eYWWWmWXWYWWWWWWf00aXYWWemWqnWWeWWWaL0eWWYWWWWXaYWWWW00ltzv//k/+sy//",
  "l///sL0000A2340GJHKFI"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_nat_pow : armIsa.Hints := _decH #[
  "T370707170C10010X0010V07030X0090H0H0U0U0G0G155502032C050103254001A0010864X2OHSGQULX0IV",
  "3C1B6030184X2IVSGOHLX0X2BQUX0C1X3801028X9CX8X34X2OHSGQULX0IV1B80103040260F1XC20G1B2021",
  "0aWWWWWY00YWXWWmWWWWWW00XWemaeaWaqYaL0aWYWWYmWWW00l/z/c/plt/stxs5000092340GJHKF"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : armIsa.Hints := _decH #[
  "J500007070707090B011H0H0V0V0B0X3254X415153001A0010254X56C8A5K7B05000454X5IGKHOX3MV2CB5",
  "02090631630103902021J200162021A2031F2021020912202102091000XWaWWWWWWa00mYXWmWXeoK0gWWW0",
  "0//+/xz+//nkwN000262340GJ"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_lcnf_nat_arith : armIsa.Hints := _decH #[
  "XG4720000804041101080827070707070707071X60A1X40A170A071X40404371X4040417073X65517000A2",
  "6062706070606060A2001A0010J24X7Y2A02000U023291637731635104331061040A12636234A043012631",
  "43362A41236A0432109104071261U23470208112292022A602318823470208112292022A65229242091323",
  "4702081220913209162351623010206102210023191ZM5l///////////VmWWWWWWWWWWWWWWWWW00YWWWWWW",
  "WWWWWWWWWWWW00aWXfWWeXeWoWXaWWbgreWYH0uWXWWWWWWWYWWaWWWWWWWqm00idt/yj//lzl+x/zszxmWWl/",
  "wT00080"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : armIsa.Hints := _decH #[
  "YN47070707072000090F040F0F180804042137170204020000080800010101280835170204021000010128",
  "0820170200060606060A1511010A17310A0A010A0A0A06070A0A0A0A0A03260A151A0A051606100A0A0A0A",
  "070A3001A0010E44MXQ4XQKXS1040007172161010X0A8331326317309043410A1040812A48236806351051",
  "2A4122861436834A02301040A1262120913633130931702061222713231812347A40613260209102262023",
  "0A02091E231806347331309040612816406132602091022620230A02091R230952290I2309122903a56T5l",
  "///////////V06YXaYWWWXuYeWYWWWWWoWWWWWaWWWWWW00mWWWWWWWWWWWWWWWWWWWWWWWWWWWWW20eeWeWWW",
  "YWmWaYWWgXaWWWnefWWWWqgL0iWaWmWuZauWWkWWWnWWWWYciWWWWqmWW00wZ/ll/iZ//x++Xtx//Zzt//+jlj",
  "///utW100070"]
@[expose] def ext_lcnf_nat_bits : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_nat_slow : armIsa.Hints := _decH #[
  "845031700031707073001A0010044A51667204000344A516672040000000oWI0befe9000l/mlbl500000"]
@[expose] def ext_lcnf_nat_slow : List (SigEntry × Nat) :=
  [(("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 208),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208)]

@[expose] def hint_lcnf_int_conv : armIsa.Hints := _decH #[
  "XH370707071700260207071701012510021226010316061A0A0A150A0A170A060J0A0J0X4060A0X4010102",
  "022101250603260A2001A0010C24A6602000J8632131630902071440A133A0207112261G43213090206122",
  "3160229002331023117230642260X0430731602261122905229082309122901P6YWfWmWWWXXWeWWWYWWWWW",
  "00nWWWWamWWWWWWWWWWWWX00emWWWYeWYWWaWXaWWqYoL0mWWWXWmWmmcWWWWWXWWWW00d/k///tvjxx//p/zt",
  "y+duu100040"]
@[expose] def ext_lcnf_int_conv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_nat_len", [i64], [i64]), 0),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_dec_nat", [i64, i64], []), 128),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_int_addsub_cmp : armIsa.Hints := _decH #[
  "XB600009010A01011B0B0A0A22010B0A07070515010A050A0A170X4010X60A070A070A050404070H070707",
  "170N3001A0010294MJKQBP1HCO2LX7RA5H09000215H1A1010E083473293310460202192301020311221014",
  "35131202021A230602260X04306327520712207122306020711XK600aWWWW00XfgWWWaWYqWWWK0aWWWXWWW",
  "qm00l//yjgpxgtawd//uN00063234"]
@[expose] def ext_lcnf_int_addsub_cmp : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_int_muldiv : armIsa.Hints := _decH #[
  "XD60000901060201011B01210B0B0A07070606060C0C1X4470707070745051117010117021701011707170",
  "70C0C113001A00104A4X8UX9OX7QXAV6VLX1CKX5PB5XB221A020664X8UX9X62OBOX7QXA06000R083573193",
  "66341020210203192329020411430633202021223521229632272143892730232914371316420410406129",
  "2142612920221652215420715222564071217322174222534225217F2292123710607122521700000XebWW",
  "WWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00d/zlnvxp+x/rW/x/h//uN00093234"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_int_op : armIsa.Hints := _decH #[
  "F4707070707070707000317070707072001A0010844A51667204000000000bgmorgL000Z/////mW+gWW100",
  "000"]
@[expose] def ext_lcnf_int_op : List (SigEntry × Nat) :=
  [(("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192)]

@[expose] def hint_r2_inc_obj : armIsa.Hints := _decH #[
  "715170601050306100000000080fX20amH000lokT00000"]
@[expose] def ext_r2_inc_obj : List (SigEntry × Nat) := []

@[expose] def hint_r2_dec_obj : armIsa.Hints := _decH #[
  "82517020607000302100000000080XaX20omH000d+ekT00000"]
@[expose] def ext_r2_dec_obj : List (SigEntry × Nat) :=
  [(("lcnf_dec_ref_cold", [i64, i64], []), 112)]

@[expose] def hint_r2_mem_copy_bytes : armIsa.Hints := _decH #[
  "G350200020028383838120800192812094000000013664A5112301003664A5112301003664A5112301000q",
  "WXjjjeW00eWnWWWWWY20aWemWWWWn10eWWWWe00Zp/kl///+jT00000"]
@[expose] def ext_r2_mem_copy_bytes : List (SigEntry × Nat) := []

@[expose] def hint_r2_cmp_byte_slices : armIsa.Hints := _decH #[
  "K4E0D050A030A0804030900241F030908090A030A3001A00103351728E030000651728E9D664A18601000X",
  "eWW00eWWWW80aqWrW4000+/od+nzN00000"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : armIsa.Hints := _decH #["001080L101606L301000000000300010"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : armIsa.Hints := _decH #[
  "430090202036430931622261122900Xe000050G0//H00020"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : armIsa.Hints := _decH #[
  "P310C11160707030507030000060006000600002A060700030A4001H0010084A4L5B7K8CA1C66208000364",
  "A4L5B7K8CA116601081TH010006040790262231632321X5230602041A22110K0XaWWWYWWaWa00omYWnXgoY",
  "o0000l+e/x+jiWxwxV00033234"]
@[expose] def ext_r2_ensure_excl_ba : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_empty : armIsa.Hints := _decH #[
  "3110A071001A001050209102316323290230104210261000804000/N00030"]
@[expose] def ext_lcnf_ba_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64)]

@[expose] def hint_lcnf_ba_mk_empty : armIsa.Hints := _decH #["335010100010000040XJ00000"]
@[expose] def ext_lcnf_ba_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_ba_mk : armIsa.Hints := _decH #[
  "T36151212020002003818083818083818083818080208001938180802094001B0010148B4A517612401004",
  "8B4A5176124010048B4A51761240105263213063190402129142260B2212022120bmWWtYyhniWWq10eWXYW",
  "WWWWWWWmWG0aWWnWWWWWWWeeW80emWnYaenYaaXW00dp/+y///////dl/F000312"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : armIsa.Hints := _decH #[
  "95A1508080506092A0A1001A001000cW50m00e00YWG0Z/gF00000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : armIsa.Hints := _decH #[
  "864150F0F05060T321001A00103A430931722271022900cW5000e00YWG0d/gF00020"]
@[expose] def ext_lcnf_ba_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_push : armIsa.Hints := _decH #["35126010202309422900Q0000080/V00010"]
@[expose] def ext_lcnf_ba_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160)]

@[expose] def hint_lcnf_ba_cmp_op : armIsa.Hints := _decH #[
  "J4718140705060217060702070A070A070A070A2001A00101551A8C47266050002F2306422600K0a20o100",
  "0Xnnh+xT00010"]
@[expose] def ext_lcnf_ba_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0)]

@[expose] def hint_r2_alloc_array : armIsa.Hints := _decH #[
  "430090202036430931622261122900Xe000050G0//H00020"]
@[expose] def ext_r2_alloc_array : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_array : armIsa.Hints := _decH #[
  "S360X01H160707030507030000060006000600004V053C1B090700030A7001X30010084A4K5G7X58X0AHC6",
  "6108000365G4A4K7X58X0AH16601085TX34K5G7X58X00500007X0V5G4K7X58X0AHTX31B701019X0V5G4K7X",
  "58X0AHX2BX5CTX30900021TX3010005040060694230912311X620G1S22100XWucWWWWWWWWK0fWmYWWWWYWW",
  "aWa00aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV000272340GJH"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : armIsa.Hints := _decH #["335010100010000040XJ00000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : armIsa.Hints := _decH #[
  "C542F051502093A0707003A072001A0010125A94020007060L101606LK2301022103230102210923010221",
  "00dWWZmY60XWWmmae00meeeYaG0YWWXWW00X+/lllxsV00010"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : armIsa.Hints := _decH #[
  "864150F0F05060T411001A00108040M10169632M3373093229002273023110221102311022110kW5000e00",
  "aWG0X//gF00040"]
@[expose] def ext_lcnf_array_set : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_push : armIsa.Hints := _decH #[
  "251310202309522900XQ00000G0/V00010"]
@[expose] def ext_lcnf_array_push : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_lcnf_array_pop : armIsa.Hints := _decH #[
  "4410702311001A0010304091319A2301022100y200080e00//F00020"]
@[expose] def ext_lcnf_array_pop : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_swap : armIsa.Hints := _decH #[
  "B61171706020T0T412805053001A0010035A448803000235A448803000404081016D431730932290222710",
  "XtWX5000eaWWbY80oWW00dlt//nxF00020"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_r2b_alloc_mpz : armIsa.Hints := _decH #[
  "6300302022601036430631922291022600e000050mG0//H00020"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : armIsa.Hints := _decH #[
  "6400T0008082804863093273162229022261122720jfW0000L0aWY00l//+100030"]
@[expose] def ext_r2b_str_alloc_cap : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_utf8_len : armIsa.Hints := _decH #["613010301030100000000000Y100000"]
@[expose] def ext_r2b_utf8_len : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_write : armIsa.Hints := _decH #[
  "X323030306060606160606061606060611010106060616060606110101060606110101011001A001000mWm",
  "eWeaYW0000L0XWWmmWeaY00l/////////+100000"]
@[expose] def ext_r2b_utf8_write : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_step : armIsa.Hints := _decH #[
  "K3T1A0A170207020100060A00010701070A01000A1001A001000X4000o10eWWW00+jgchT00000"]
@[expose] def ext_r2b_utf8_decode_step : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_cp : armIsa.Hints := _decH #[
  "XI3T020A0A1708070807080701001101160612020A0A01010A060602060A0100110116060A0A01010A060A",
  "010011010A0A010A1001A00101020710mWWoWWWfaWWX00aWWWmWWWXYWW00YWWWeWWWWnao10XXWWaWmWWeWW",
  "00//v///d///+iohT00000"]
@[expose] def ext_r2b_utf8_decode_cp : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_str_alloc : armIsa.Hints := _decH #["2300800000001000XT00000"]
@[expose] def ext_lcnf_str_alloc : List (SigEntry × Nat) :=
  [(("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_char_op : armIsa.Hints := _decH #[
  "A3707061A0A17060300031001A001000XW00aWWA0ooW50a00X+ex/H00000"]
@[expose] def ext_lcnf_char_op : List (SigEntry × Nat) := [(("r2b_utf8_len", [i64], [i64]), 0)]

@[expose] def hint_lcnf_string_push : armIsa.Hints := _decH #[
  "R4C0C141208080H1100060701000A0A2A01070403010001121A010A3001B0010184X75BGH9CK6DMB4F8080",
  "00264X75BGH9CK6DM116010E040490269833735132831A02091322A1122821228244346309122900226402",
  "273C22731230112311022110XWWWX90eWXYWW00aWWnaW00YW00Z//ht/+jp/V00063234"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : armIsa.Hints := _decH #[
  "X1410C071H0H181214000100060F0F070D000A0A0G1201070803010001121A010A0G3001B00103A4X85B9C",
  "6GDHN6H2J4F8PF0A000284X85B9C6GDHN6H2J4118010904009026M23418831732833M30912290022M30427",
  "1282E230112311022110eWWWbf10YWWaeWWW00XWWYaamW80YWW00d//wz//vtmbf7000542340"]
@[expose] def ext_lcnf_string_append : List (SigEntry × Nat) :=
  [(("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_cmp_op : armIsa.Hints := _decH #[
  "N40071808140407070706021602170A050602170A0707071001A001000aG080XgWaWWrW5000dyZts/+X/L0",
  "0000"]
@[expose] def ext_lcnf_string_cmp_op : List (SigEntry × Nat) :=
  [(("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_pos_op : armIsa.Hints := _decH #[
  "XR6C0C070707070707170B03072A0A0A050A170B0T2A0A1103010501110301050C00020G1B093B0H09111A",
  "0G2A0T0A070A170H0T061H0H0A170B0T063001A0010C4XJKXBX5XKG4L1H401005XJKXBX5XKG4LXHC2HB502",
  "0802027XM2306422603431732104021290B229112021022900aWWaXWWWWWWmecXWXmYWW10mWWWWWWWWWWWX",
  "W00YeWYeWWWeYXWWWWoWWbagr80ZWWYWWWWWWWWYWWWmWWW00lxl/xkt//Zvzhr/+x+lntWWF000342340"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_inc_obj", [i64], []), 0),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : armIsa.Hints := _decH #[
  "D3C0C0G056X30X31B09271A1731174001A0010024X05U1B2010044X05U8C9G2HB4020202A600203040K60H",
  "1820G1020J10oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V000082340GJHK"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : armIsa.Hints := _decH #[
  "O374A0A0A1A000H1B17211H171101012B173101010A1C1B174001V0010024X35G2AH2020024X35G3CHB203",
  "034QV4X35GRH2BC40202040060G1N20J10bWebXXWYmX10mWWWWWWeWW00eWWeWYWaYW20XWWaWWWWa00ll//l",
  "/x/tv/R000062340GJ"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : armIsa.Hints := _decH #[
  "X43600151202120200020028082808280828082808280828082808020800192808280802094001B0010249",
  "B4A5176124010049B4A5176124010049B4A51761240105463213063190402129142260C2212022120XoWWZ",
  "cciiuvWWam10YWWaeWWWWWWWWaWY00XWWYaWWWWWWWYYWX40YmWYbWgWqXeXWeW00Zy//xp///////vx/zN000",
  "312"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : armIsa.Hints := _decH #[
  "D3720061117471B1B173H2C1B174001G0010024V5X3162010024V5X3261202033HG4V5X32BC30202040G60",
  "J1G20010qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR000062340GJ"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : armIsa.Hints := _decH #[
  "83A050C3B352C2B352001A0010124X35G2H620204040060G1C2041M2301022100bXmYmy10XWWWWWW80mWWe",
  "WW40mWWe00+///l//N000152340G"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : armIsa.Hints := _decH #[
  "L470100170005170408050F080T0410C208001932095001A001033BA91660300053BA916612301003BA916",
  "612301003BA916612301090207156337319326022623229102291F230106210262291X92301022100uWZtk",
  "ueWWXWW10eXYWWWWWaaafW00aWnWWWWmYYYaqI0eWnpceWXWWWW00X/p+y///+/uvxssR00040"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : armIsa.Hints := _decH #[
  "ZB351C0C350228070C06051700200546464646020600094602090I451A1415001616160616160616160616",
  "18060019161618092D28040F040E0F0F0E040408080E04040E080F040519180802250628070C080525042F",
  "07060805210726020808051A25220A08080401110105H001C0010124H511C2010024H512C6202044NC4HQB",
  "510400004NC4H51QB12401004NC4H51QB12401055XU1XUX5XTIQB4H22C502017Y5C4HQBXU1XUX5Y02Y6418",
  "701007Y5C4HQBXU1XUX5Y02Y6418701007Y5C4HQBXU1XUX5Y02Y6418701057Y1C4HQBXU1XUX5Y02XTI1870",
  "1008Y1CY02XU1XUX5XTIQB4H2Y0AA2468020154HQBXU1XUX5XTI22C502016a924HQBXU1XUX5XTI26860205",
  "2b114H1B201002b114H286202011bCC2161020J02041P230602021422600226002260XC232B04301061022",
  "B252317040312718226002260ZF230602031F23060203132260E20310aWeWeWWYWXmWZWXWWWWWuWbWWXeqg",
  "bWWmnWWyWXy+ldWaWWiY90eWWWeWWWWYWWaWemWWWWYWWnWWWWWWWWeWmWeWWWWWWWWmWm00aWWmaYWXWXYWYW",
  "aeWWWWXWWemWWWWXXWaWeWbWWWWWXeqeWe20mWWWWWWWmWXWYWXWaaeWWmWeaYXWmWWWWWWWmaYXWWWWWaW00X",
  "/t/+/tx/zdzwlx/tl////y//kl////yz/t/d/m/////ykdf/lR0mWXWWWWWWWWWWWYWmWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWW0033234"]
@[expose] def ext_lcnf_nat_to_str : List (SigEntry × Nat) :=
  [(("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hints : List armIsa.Hints := [hint_lcnf_alloc, hint_lcnf_free_obj,
    hint_lcnf_dec_ref_cold, hint_lcnf_mark_persistent, hint_lcnf_clo_under, hint_rt_scratch,
    hint_rt_scratch_cap, hint_lcnf_nat_alloc, hint_bn_dec_nat, hint_bn_require_scratch,
    hint_bn_trim, hint_bn_copy, hint_bn_zero, hint_bn_nat_from_limbs, hint_bn_int_from_limbs,
    hint_bn_nat_len, hint_bn_int_len, hint_bn_load_nat, hint_bn_load_int, hint_bn_cmp_fixed,
    hint_bn_cmp, hint_bn_add, hint_bn_add_one, hint_bn_sub, hint_bn_sub_one, hint_bn_mul,
    hint_bn_bitwise, hint_bn_shl, hint_bn_shr, hint_bn_divmod, hint_bn_nat_pow, hint_bn_nat_gcd,
    hint_lcnf_nat_arith, hint_lcnf_nat_bits, hint_lcnf_nat_slow, hint_lcnf_int_conv,
    hint_lcnf_int_addsub_cmp, hint_lcnf_int_muldiv, hint_lcnf_int_op, hint_r2_inc_obj,
    hint_r2_dec_obj, hint_r2_mem_copy_bytes, hint_r2_cmp_byte_slices, hint_lcnf_oob,
    hint_r2_alloc_sarray, hint_r2_ensure_excl_ba, hint_lcnf_ba_empty, hint_lcnf_ba_mk_empty,
    hint_lcnf_ba_mk, hint_lcnf_ba_get, hint_lcnf_ba_set, hint_lcnf_ba_push, hint_lcnf_ba_cmp_op,
    hint_r2_alloc_array, hint_r2_ensure_excl_array, hint_lcnf_array_mk_empty,
    hint_lcnf_array_get, hint_lcnf_array_set, hint_lcnf_array_push, hint_lcnf_array_pop,
    hint_lcnf_array_swap, hint_r2b_alloc_mpz, hint_r2b_str_alloc_cap, hint_r2b_utf8_len,
    hint_r2b_utf8_write, hint_r2b_utf8_decode_step, hint_r2b_utf8_decode_cp,
    hint_lcnf_str_alloc, hint_lcnf_char_op, hint_lcnf_string_push, hint_lcnf_string_append,
    hint_lcnf_string_cmp_op, hint_lcnf_string_pos_op, hint_lcnf_string_to_list,
    hint_lcnf_string_mk, hint_lcnf_ba_data, hint_lcnf_array_mk, hint_lcnf_array_to_list,
    hint_lcnf_array_replicate, hint_lcnf_nat_to_str]

@[expose] def ext : List (SigEntry × Nat) := []

@[expose] def allExt : List (SigEntry × Nat) :=
  [(("lcnf_nat_to_str", [i64, i64], [i64]), 192),
   (("lcnf_array_replicate", [i64, i64, i64], [i64]), 176),
   (("lcnf_array_to_list", [i64, i64], [i64]), 192),
   (("lcnf_array_mk", [i64, i64], [i64]), 192),
   (("lcnf_ba_data", [i64, i64], [i64]), 176),
   (("lcnf_string_mk", [i64, i64], [i64]), 192),
   (("lcnf_string_to_list", [i64, i64], [i64]), 208),
   (("lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64]), 160),
   (("lcnf_string_cmp_op", [i64, i64, i64, i64], [i64]), 64),
   (("lcnf_string_append", [i64, i64, i64], [i64]), 208),
   (("lcnf_string_push", [i64, i64, i64], [i64]), 208),
   (("lcnf_char_op", [i64, i64, i64], [i64]), 64),
   (("lcnf_str_alloc", [i64, i64, i64], [i64]), 112),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2b_alloc_mpz", [i64, i64, i64], [i64]), 96),
   (("lcnf_array_swap", [i64, i64, i64, i64, i64], [i64]), 208),
   (("lcnf_array_pop", [i64, i64], [i64]), 208),
   (("lcnf_array_push", [i64, i64, i64], [i64]), 192),
   (("lcnf_array_set", [i64, i64, i64, i64, i64], [i64]), 224),
   (("lcnf_array_get", [i64, i64, i64, i64, i64], [i64]), 64),
   (("lcnf_array_mk_empty", [i64, i64], [i64]), 112),
   (("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176),
   (("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64]), 16),
   (("lcnf_ba_push", [i64, i64, i64], [i64]), 176),
   (("lcnf_ba_set", [i64, i64, i64, i64, i64], [i64]), 192),
   (("lcnf_ba_get", [i64, i64, i64, i64], [i64]), 0),
   (("lcnf_ba_mk", [i64, i64], [i64]), 176),
   (("lcnf_ba_mk_empty", [i64, i64], [i64]), 112),
   (("lcnf_ba_empty", [i64], [i64]), 128),
   (("r2_ensure_excl_ba", [i64, i64, i64], [i64]), 160),
   (("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("lcnf_oob", [i64, i64], [i64]), 16),
   (("r2_cmp_byte_slices", [i64, i64, i64, i64], [i64]), 0),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_int_op", [i64, i64, i64, i64], [i64]), 272),
   (("lcnf_int_muldiv", [i64, i64, i64, i64], [i64]), 256),
   (("lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_int_conv", [i64, i64, i64], [i64]), 192),
   (("lcnf_nat_slow", [i64, i64, i64, i64], [i64]), 224),
   (("lcnf_nat_bits", [i64, i64, i64, i64], [i64]), 192),
   (("lcnf_nat_arith", [i64, i64, i64, i64], [i64]), 208),
   (("bn_nat_gcd", [i64, i64, i64], [i64]), 208),
   (("bn_nat_pow", [i64, i64, i64], [i64]), 208),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 96),
   (("bn_shr", [i64, i64, i64, i64, i64], [i64]), 32),
   (("bn_shl", [i64, i64, i64, i64, i64], [i64]), 48),
   (("bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_add_one", [i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_int_len", [i64], [i64]), 0),
   (("bn_nat_len", [i64], [i64]), 0),
   (("bn_int_from_limbs", [i64, i64, i64, i64], [i64]), 144),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_zero", [i64, i64], []), 0),
   (("bn_copy", [i64, i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_dec_nat", [i64, i64], []), 128),
   (("lcnf_nat_alloc", [i64, i64], [i64]), 96),
   (("rt_scratch_cap", [i64], [i64]), 0),
   (("rt_scratch", [i64], [i64]), 0),
   (("lcnf_clo_under", [i64, i64, i64], [i64]), 128),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("lcnf_dec_ref_cold", [i64, i64], []), 112),
   (("lcnf_free_obj", [i64, i64], []), 64),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

end LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle
