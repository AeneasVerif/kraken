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
  ((XRegOrSp.reg (XReg.X15))), ((XRegOrSp.reg (XReg.X14))), ((XRegOrSp.reg (XReg.X10))),
  ((XRegOrSp.reg (XReg.X29))), ((XRegOrSp.reg (XReg.X23))), ((XRegOrSp.reg (XReg.X27))),
  ((XRegOrSp.reg (XReg.X24))), ((XRegOrSp.reg (XReg.X25))), ((XRegOrSp.reg (XReg.X26))),
  ((XRegOrSp.reg (XReg.X28))), ((XRegOrSp.reg (XReg.X16))), ((XRegOrSp.reg (XReg.X7)))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.flag (LeanQbe.T.Arm64.ArmCond.cs)), (.gpr ((XRegOrSp.reg (XReg.X1)))),
  (.gpr ((XRegOrSp.reg (XReg.X3)))), (.flag (LeanQbe.T.Arm64.ArmCond.cc)),
  (.gpr ((XRegOrSp.reg (XReg.X5)))), (.flag (LeanQbe.T.Arm64.ArmCond.ne)),
  (.gpr ((XRegOrSp.reg (XReg.X2)))), (.flag (LeanQbe.T.Arm64.ArmCond.eq)),
  (.gpr ((XRegOrSp.reg (XReg.X4)))), (.flag (LeanQbe.T.Arm64.ArmCond.hi)),
  (.gpr ((XRegOrSp.reg (XReg.X0)))), (.gpr ((XRegOrSp.reg (XReg.X20)))),
  (.gpr ((XRegOrSp.reg (XReg.X21)))), (.gpr ((XRegOrSp.reg (XReg.X6)))),
  (.gpr ((XRegOrSp.reg (XReg.X7)))), (.gpr ((XRegOrSp.reg (XReg.X8)))),
  (.gpr ((XRegOrSp.reg (XReg.X22)))), (.gpr ((XRegOrSp.reg (XReg.X19)))),
  (.gpr ((XRegOrSp.reg (XReg.X9)))), (.flag (LeanQbe.T.Arm64.ArmCond.ge)), (.slot 1 .w64),
  (.slot 2 .w64), (.slot 3 .w64), (.flag (LeanQbe.T.Arm64.ArmCond.gt)),
  (.gpr ((XRegOrSp.reg (XReg.X13)))), (.gpr ((XRegOrSp.reg (XReg.X11)))),
  (.gpr ((XRegOrSp.reg (XReg.X10)))), (.gpr ((XRegOrSp.reg (XReg.X12)))),
  (.gpr ((XRegOrSp.reg (XReg.X14)))), (.gpr ((XRegOrSp.reg (XReg.X15)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.ls)), (.gpr ((XRegOrSp.reg (XReg.X25)))),
  (.gpr ((XRegOrSp.reg (XReg.X26)))), (.gpr ((XRegOrSp.reg (XReg.X28)))),
  (.gpr ((XRegOrSp.reg (XReg.X24)))), (.gpr ((XRegOrSp.reg (XReg.X27)))), (.slot 0 .w64),
  (.gpr ((XRegOrSp.reg (XReg.X29)))), (.gpr ((XRegOrSp.reg (XReg.X23)))),
  (.flag (LeanQbe.T.Arm64.ArmCond.lt)), (.flag (LeanQbe.T.Arm64.ArmCond.le)), (.slot 5 .w64),
  (.slot 4 .w64), (.slot 8 .w64), (.slot 7 .w64), (.slot 6 .w64)]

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
  "XE2A0606150A0B0A0C071421020607070302020D1D1A0A0D2E05421706090F08070006090306090F060907",
  "2406091550000000234GCBEC1H301005H44GCBK1EC2DE5020244GCBECK11H4010064GCBK1X3DECX5E24660",
  "201020011R6cWWWWWWYuWfWWcWWG0eaWYWmaWYWWWWWWWWW00aYWnWfYgXaWmWWgWYX00YWWWWWWWeXWYWYWW0",
  "0ltv+y/avXyt+//mZ/xzV000042340"]
@[expose] def ext_lcnf_dec_ref_cold : List (SigEntry × Nat) :=
  [(("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_mark_persistent : armIsa.Hints := _decH #[
  "XC350617060E0606060F060I0715082D0601070703060604141101042D0541170609081506090808080722",
  "060940000000344AGFIICE12401016M84AGFIICEPD2416020264AGFX84IICEXAD226602001X46XmWWmXiWa",
  "mWZWWWWH0aWWW00maWfWoWeWWbWYaWX20mWWWWaWmXWXWWWW00d+lt/b+h/l/uX/xt/zR00000"]
@[expose] def ext_lcnf_mark_persistent : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_clo_under : armIsa.Hints := _decH #[
  "XI420402020006000808180828160425000548484848060800094806090F0E0705381706090D0405060903",
  "06090D060900030F624HA4D51B204000044D51B2HA164010044D51B2HA16401061HA0100014HA51XUFXVE0",
  "400005HA51XUFXVEB2165010D02051BC36530632735833934A022A44226022293022853227212256422560",
  "225602256YT2311022110sWWXuWZvy+kWXncWW10oaXWeWmWWXWWmWWWWWWaWWWW00fYWoamfWbWmWgWWWWWYo",
  "WWWf00YWWWWXWeaYWWWYWfW80l/bv+folb/r+l/X/////uh///bV00070"]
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
  "D590105292D192E1D0F24093A0140288A11F2010064A5I88A166722F46020184A5I88A1D4CF66721D80101",
  "966724A5I88A1D4IDCF1E90101020B60XmccXm00YWWma00XWWeY40mYYWm00X/y//lxL00000"]
@[expose] def ext_bn_add : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_add_one : armIsa.Hints := _decH #[
  "D35211202080044040812093A013001A00101266511820100366514A282302000cWpWWC0eWWW20aWYW10YW",
  "WWW40l/p/x/T00000"]
@[expose] def ext_bn_add_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub : armIsa.Hints := _decH #[
  "E570D05041D0E005F091D1F0E14094001A00101666724A8851AD1460101566724A88512E450201866724A8",
  "851J4MFIE1D801000XYZWW00mWmWWG0eWeXW9000/d/lz/D00000"]
@[expose] def ext_bn_sub : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_sub_one : armIsa.Hints := _decH #[
  "A370202080054040812092001A00101366514A282302000pW00eWW00aWX1000lp/zT00000"]
@[expose] def ext_bn_sub_one : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_mul : armIsa.Hints := _decH #[
  "Q51070708080O052E1P0E4F0F0I1Q0Q0F0Q000D0D0F0D04092R094001A001028EO8A4S915TD872661R8010",
  "19EO8A4S915TD87266HR1D90100BEO8A4S915THRD872LEKP662D4B0207060C60D101A0C32134D35633C307",
  "319022C31227022212562D4265291E11V6mWXcXWW00eYWWWWWW00aXWWWWWmK0Y00/pyul//++N00060"]
@[expose] def ext_bn_mul : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_bitwise : armIsa.Hints := _decH #[
  "XV630R090E040R0I0510192E192F1Q0P0E0E0E2F092E192F1Q0P0E0E0E2F092E192F1Q0P0E0E0E2F092E19",
  "2F1Q0P0E0E0E2D0E0019292E192F1Q0P0E0E0E2D09E001A00100851669AFRE4GI72881D80100851669AFRE",
  "4GI72881D80100851669AFRE4GI72881D80102951669AFRKDE4GI72881E90101A51669AFRKDE4GI7288PE1",
  "FA0101A51669AFRKDE4GI7288X6F1EA0101A51669AFRKDE4GI7288XBE1FA0101A51669AFRKDE4GI7288XOF",
  "1EA0101A51669AFRKDE4GI7288XTE1FA0101A51669AFRKDE4GI7288YAF1EA0101A728851669AFRKDE4GIYF",
  "E1FA0103951669AFRZ2DE4GI72881E90101A728851669AFRZ2DE4GIZ7E1FA0101040510180cWiZWWWuXmiZ",
  "WcXmiWucXmZWuWW00YWWXWeemWWaXWWWmaWWYWmWWeYWe00XWWWmaaeWWYWmWWeYWWXWeWWaXYa00YWaXWWaeW",
  "maXWYWmaWeYWmXWeWW00Xy//+/ttd//x+///lx//z/l//tzvqH00000"]
@[expose] def ext_bn_bitwise : List (SigEntry × Nat) := [(("bn_trim", [i64, i64], [i64]), 0)]

@[expose] def hint_bn_shl : armIsa.Hints := _decH #[
  "L57070I0E0Q0Q060E004D1F0E0E04091121160601213001A0010248B5H616L1E4010088B5H616LBIEQ724A",
  "2E4802070832903A02606914311307022702221102262S2262222620ZWZWWsWW00YWWWW00XWWaW90XYXWXW",
  "Wa00d///y//t/D0003223"]
@[expose] def ext_bn_shl : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_shr : armIsa.Hints := _decH #[
  "L5U0107080I0I002D1D0F0F1D0D0F0D09363606160Q3001A0010258AA1724Q6605000078AA1724Q66C8EI2",
  "E470202040E101AX843113060kyWaeW00mWWW00eWWe90mdiWmWY00X////d//lD00020"]
@[expose] def ext_bn_shr : List (SigEntry × Nat) :=
  [(("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_divmod : armIsa.Hints := _decH #[
  "X9670707070A01060A0V0X01X12X22B0E0E4D020E0E0409151J0506020603060G054214020E0D09020G052",
  "590000000265X34X48X59H6X67C0600027JX04X48X59H6X67CIV1X3701009LX1JX04X48X59H6X67CIVKX31",
  "G90100AJX0OX2LX14X48X5KX39H6X67CIV2GBA0200CRBJX0OX2LX14X48X5KX3PGIV9H6X67C1EC0100CPGRB",
  "JX0OX2LX14X48X5KX39H6X67CIV2E4C0202CRBJX0OX2LX14X48X5KX3PG7C9H6X6IV0C0003CRBJX0OX2LX14",
  "X48X5KX3PG7C9H6X6IV2EDC02030A0280FA0470G90H642301J22100XWWYuWWWWWWuWuWWW00eYWWWmWYWaWW",
  "WWWWf00aXYWWeWXfYWWWWWWaL0eWWYWWWWYeeWWWW00ltzv/xklzjv///+//sL0001B2340GIJKHLF"]
@[expose] def ext_bn_divmod : List (SigEntry × Nat) :=
  [(("bn_zero", [i64, i64], []), 0),
   (("bn_cmp_fixed", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_bn_nat_pow : armIsa.Hints := _decH #[
  "T370707170B10010V010X207030V090C0C0X00X00G0G155502032B050103254001A0010864X3OCSGQX0LVI",
  "X23B1H6030184X3IX2SGOCLVX2HQX0X0B1X6801028X9BX8X64X3OCSGQX0LVIX21H80103040260H1XC20G1B",
  "20210aWWWWWY00YWXWWmWWWWWW00XWemaeaWaqYaL0aWYWWYmWWW00l/z/c/plt/stxs5000092340GIJKH"]
@[expose] def ext_bn_nat_pow : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_bn_nat_gcd : armIsa.Hints := _decH #[
  "J500007070707090H011C0C0X20X20H0X6254X715153001A0010254X46B8A5K7H05000454X4IGKCOX6MX22",
  "BH502090631630103902021J200162021A2031F2021020912202102091000XWaWWWWWWa00mYXWmWXeoK0gW",
  "WW00//+/xz+//nkwN000262340GI"]
@[expose] def ext_bn_nat_gcd : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_trim", [i64, i64], [i64]), 0),
   (("bn_copy", [i64, i64, i64], []), 0)]

@[expose] def hint_lcnf_nat_arith : armIsa.Hints := _decH #[
  "XG4720000804041101080827070707070707071X80A1X70A170A071X70404371X7040417073X85517000A2",
  "6062706070606060A2001A0010J24X9Y2A02000U023291637731635104331061040A12636234A043012631",
  "43362A41236A0432109104071261U23470208112292022A602318823470208112292022A65229242091323",
  "4702081220913209162351623010206102210023191ZM5l///////////VmWWWWWWWWWWWWWWWWW00YWWWWWW",
  "WWWWWWWWWWWW00aWXfWWeXeWoWXaWWbgreWYH0uWXWWWWWWWYWWaWWWWWWWqm00idt/yj//lzl+x/zszxmWWl/",
  "wT00080"]
@[expose] def ext_lcnf_nat_arith : List (SigEntry × Nat) :=
  [(("bn_nat_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_nat", [i64, i64], [i64]), 16),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
   (("bn_nat_from_limbs", [i64, i64, i64], [i64]), 128),
   (("bn_mul", [i64, i64, i64, i64, i64], [i64]), 64),
   (("bn_sub", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_add", [i64, i64, i64, i64, i64], [i64]), 16),
   (("bn_sub_one", [i64, i64, i64], [i64]), 16)]

@[expose] def hint_lcnf_nat_bits : armIsa.Hints := _decH #[
  "YN47070707072000090D040D0D180804042137170204020000080800010101280835170204021000010128",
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
  "XH370707071700260207071701012510021226010316061A0A0A150A0A170A060J0A0J0X7060A0X7010102",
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
  "XB600009010A01011H0H0A0A22010H0A07070515010A050A0A170X7010X80A070A070A050404070C070707",
  "170N3001A0010294MJKQHP1HBO2LX9RA5C09000215C1A1010E083473293310460202192301020311221014",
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
  "XD60000901060201011H01210H0H0A07070606060B0B1X7470707070745051117010117021701011707170",
  "70B0B113001A00104A4XAUXBOX9QXCV6VLX1BKX4PH5XD221A020664XAUXBX62OHOX9QXC06000R083573193",
  "66341020210203192329020411430633202021223521229632272143892730232914371316420410406129",
  "2142612920221652215420715222564071217322174222534225217F2292123710607122521700000XebWW",
  "WWoWbgmYWgWWWK0aWWWWWWWWWWWWfWWXm00d/zlnvxp+x/rW/x/h//uN00093234"]
@[expose] def ext_lcnf_int_muldiv : List (SigEntry × Nat) :=
  [(("bn_int_len", [i64], [i64]), 0),
   (("bn_require_scratch", [i64, i64], [i64]), 64),
   (("bn_load_int", [i64, i64], [i64]), 32),
   (("bn_cmp", [i64, i64, i64, i64], [i64]), 48),
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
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
  "K4F0E050A030A0804030900241D030908090A030A3001A00103351728F030000651728F9E664A18601000X",
  "eWW00eWWWW80aqWrW4000+/od+nzN00000"]
@[expose] def ext_r2_cmp_byte_slices : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_oob : armIsa.Hints := _decH #["001080M101606M301000000000300010"]
@[expose] def ext_lcnf_oob : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_r2_alloc_sarray : armIsa.Hints := _decH #[
  "430090202036430931622261122900Xe000050G0//H00020"]
@[expose] def ext_r2_alloc_sarray : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2_ensure_excl_ba : armIsa.Hints := _decH #[
  "P310B11160707030507030000060006000600002A060700030A4001C0010084A4L5H7K8BA1C66208000364",
  "A4L5H7K8BA116601081TC010006040790262231632321X5230602041A22110K0XaWWWYWWaWa00omYWnXgoY",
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
  "T36151212020002003818083818083818083818080208001938180802094001H0010148H4A517612401004",
  "8H4A5176124010048H4A51761240105263213063190402129142260B2212022120bmWWtYyhniWWq10eWXYW",
  "WWWWWWWmWG0aWWnWWWWWWWeeW80emWnYaenYaaXW00dp/+y///////dl/F000312"]
@[expose] def ext_lcnf_ba_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_sarray", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_ba_get : armIsa.Hints := _decH #[
  "95A1508080506092A0A1001A001000cW50m00e00YWG0Z/gF00000"]
@[expose] def ext_lcnf_ba_get : List (SigEntry × Nat) := []

@[expose] def hint_lcnf_ba_set : armIsa.Hints := _decH #[
  "864150D0D05060U321001A00103A430931722271022900cW5000e00YWG0d/gF00020"]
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
  "S360V1C160707030507030000060006000600004X2053B1H090700030A7001X60010084A4K5G7X48VACC66",
  "108000365G4A4K7X48VAC16601085TX64K5G7X48V0500007X0X25G4K7X48VACTX61H701019X0X25G4K7X48",
  "VACX2HX5BTX60900021TX6010005040060694230912311X620G1S22100XWucWWWWWWWWK0fWmYWWWWYWWaWa",
  "00aqeWWmYWnXgoYo0000Z/odd/+/x+jiWxwxV000272340GIJ"]
@[expose] def ext_r2_ensure_excl_array : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_free_obj", [i64, i64], []), 64)]

@[expose] def hint_lcnf_array_mk_empty : armIsa.Hints := _decH #["335010100010000040XJ00000"]
@[expose] def ext_lcnf_array_mk_empty : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96)]

@[expose] def hint_lcnf_array_get : armIsa.Hints := _decH #[
  "C542D051502093A0707003A072001A0010125A94020007060M101606MK2301022103230102210923010221",
  "00dWWZmY60XWWmmae00meeeYaG0YWWXWW00X+/lllxsV00010"]
@[expose] def ext_lcnf_array_get : List (SigEntry × Nat) := [(("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_set : armIsa.Hints := _decH #[
  "864150D0D05060U411001A00108040N10169632N3373093229002273023110221102311022110kW5000e00",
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
  "B61171706020U0U412805053001A0010035A448803000235A448803000404081016D431730932290222710",
  "XtWX5000eaWWbY80oWW00dlt//nxF00020"]
@[expose] def ext_lcnf_array_swap : List (SigEntry × Nat) :=
  [(("r2_ensure_excl_array", [i64, i64, i64], [i64]), 176)]

@[expose] def hint_r2b_alloc_mpz : armIsa.Hints := _decH #[
  "6300302022601036430631922291022600e000050mG0//H00020"]
@[expose] def ext_r2b_alloc_mpz : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_str_alloc_cap : armIsa.Hints := _decH #[
  "6400U0008082804863093273162229022261122720jfW0000L0aWY00l//+100030"]
@[expose] def ext_r2b_str_alloc_cap : List (SigEntry × Nat) :=
  [(("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_r2b_utf8_len : armIsa.Hints := _decH #["613010301030100000000000Y100000"]
@[expose] def ext_r2b_utf8_len : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_write : armIsa.Hints := _decH #[
  "X323030306060606160606061606060611010106060616060606110101060606110101011001A001000mWm",
  "eWeaYW0000L0XWWmmWeaY00l/////////+100000"]
@[expose] def ext_r2b_utf8_write : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_step : armIsa.Hints := _decH #[
  "K3U1A0A170207020100060A00010701070A01000A1001A001000X4000o10eWWW00+jgchT00000"]
@[expose] def ext_r2b_utf8_decode_step : List (SigEntry × Nat) := []

@[expose] def hint_r2b_utf8_decode_cp : armIsa.Hints := _decH #[
  "XI3U020A0A1708070807080701001101160612020A0A01010A060602060A0100110116060A0A01010A060A",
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
  "R4B0B141208080C1100060701000A0A2A01070403010001121A010A3001H0010184X95HGC9BK6DMB4F8080",
  "00264X95HGC9BK6DM116010E040490269833735132831A02091322A1122821228244346309122900226402",
  "273C22731230112311022110XWWWX90eWXYWW00aWWnaW00YW00Z//ht/+jp/V00063234"]
@[expose] def ext_lcnf_string_push : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_utf8_write", [i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_append : armIsa.Hints := _decH #[
  "X1410B071C0C181214000100060D0D070E000A0A0G1201070803010001121A010A0G3001H00103A4XA5H9B",
  "6GDCN6H2J4F8PD0A000284XA5H9B6GDCN6H2J4118010904009026M23418831732833N30912290022N30427",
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
  "XR6B0B070707070707170H03072A0A0A050A170H0U2A0A1103010501110301050B00020G1H093H0C09111A",
  "0G2A0U0A070A170C0U061C0C0A170H0U063001A0010C4XJKXBX4XKG4L1C401005XJKXBX4XKG4LXHB2CH502",
  "0802027XM2306422603431732104021290B229112021022900aWWaXWWWWWWmecXWXmYWW10mWWWWWWWWWWWX",
  "W00YeWYeWWWeYXWWWWoWWbagr80ZWWYWWWWWWWWYWWWmWWW00lxl/xkt//Zvzhr/+x+lntWWF000342340"]
@[expose] def ext_lcnf_string_pos_op : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_mem_copy_bytes", [i64, i64, i64], []), 0),
   (("r2_inc_obj", [i64], []), 0),
   (("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_string_to_list : armIsa.Hints := _decH #[
  "D3B0B0G056X60X61H09271A1731174001A0010024V5X01H2010044V5X08B9G2CH4020202A600203040K60J",
  "1820G1020I10oYemYaW10YWWYXWWW00XWaXWmWWG0eW00z/tz+l/+V000082340GIJK"]
@[expose] def ext_lcnf_string_to_list : List (SigEntry × Nat) :=
  [(("r2b_utf8_decode_cp", [i64, i64, i64], [i64]), 0),
   (("r2b_utf8_decode_step", [i64, i64, i64], [i64]), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_string_mk : armIsa.Hints := _decH #[
  "O374A0A0A1A000C1H17211C171101012H173101010A1B1H174001X20010024X65G2AC2020024X65G3BCH20",
  "3034QX24X65GRC2HB40202040060G1N20I10bWebXXWYmX10mWWWWWWeWW00eWWeWYWaYW20XWWaWWWWa00ll/",
  "/l/x/tv/R000062340GI"]
@[expose] def ext_lcnf_string_mk : List (SigEntry × Nat) :=
  [(("r2b_utf8_len", [i64], [i64]), 0),
   (("r2b_str_alloc_cap", [i64, i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2b_utf8_write", [i64, i64], [i64]), 0)]

@[expose] def hint_lcnf_ba_data : armIsa.Hints := _decH #[
  "X43600151202120200020028082808280828082808280828082808020800192808280802094001H0010249",
  "H4A5176124010049H4A5176124010049H4A51761240105463213063190402129142260C2212022120XoWWZ",
  "cciiuvWWam10YWWaeWWWWWWWWaWY00XWWYaWWWWWWWYYWX40YmWYbWgWqXeXWeW00Zy//xp///////vx/zN000",
  "312"]
@[expose] def ext_lcnf_ba_data : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_array_mk : armIsa.Hints := _decH #[
  "D3720061117471H1H173C2B1H174001G0010024X25X6162010024X25X6261202033HG4X25X62HB30202040",
  "G60I1G20010qvWqeiXe10YWWWWWWaW00XWWXWWmYX20eWWWWWW00Xz//z/+/xzR000062340GI"]
@[expose] def ext_lcnf_array_mk : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0)]

@[expose] def hint_lcnf_array_to_list : armIsa.Hints := _decH #[
  "83A050B3H352B2H352001A0010124X65G2C620204040060G1C2041M2301022100bXmYmy10XWWWWWW80mWWe",
  "WW40mWWe00+///l//N000152340G"]
@[expose] def ext_lcnf_array_to_list : List (SigEntry × Nat) :=
  [(("r2_dec_obj", [i64, i64], []), 128),
   (("r2_inc_obj", [i64], []), 0),
   (("lcnf_alloc", [i64, i64], [i64]), 64)]

@[expose] def hint_lcnf_array_replicate : armIsa.Hints := _decH #[
  "L470100170005170408050D080U0410C208001932095001A001033BA91660300053BA916612301003BA916",
  "612301003BA916612301090207156337319326022623229102291F230106210262291X92301022100uWZtk",
  "ueWWXWW10eXYWWWWWaaafW00aWnWWWWmYYYaqI0eWnpceWXWWWW00X/p+y///+/uvxssR00040"]
@[expose] def ext_lcnf_array_replicate : List (SigEntry × Nat) :=
  [(("r2_alloc_array", [i64, i64, i64], [i64]), 96),
   (("lcnf_mark_persistent", [i64, i64], []), 64),
   (("r2_dec_obj", [i64, i64], []), 128)]

@[expose] def hint_lcnf_nat_to_str : armIsa.Hints := _decH #[
  "ZB351B0B350228070B06051700200546464646020600094602090I451A1415001616160616160616160616",
  "18060019161618092E28040D040F0D0D0F040408080F04040F080D040519180802250628070B080525042D",
  "07060805210726020808051A25220A08080401110105H001B0010124C511B2010024C512B6202044NB4CQH",
  "510400004NB4C51QH12401004NB4C51QH12401055XU1XUX4XTIQH4C22B502017Y5B4CQHXU1XUX4Y02Y6418",
  "701007Y5B4CQHXU1XUX4Y02Y6418701007Y5B4CQHXU1XUX4Y02Y6418701057Y1B4CQHXU1XUX4Y02XTI1870",
  "1008Y1BY02XU1XUX4XTIQH4C2Y0AA2468020154CQHXU1XUX4XTI22B502016a924CQHXU1XUX4XTI26860205",
  "2b114C1H201002b114C286202011bCB2161020J02041P230602021422600226002260XC232B04301061022",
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
   (("bn_divmod", [i64, i64, i64, i64, i64, i64], []), 112),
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
