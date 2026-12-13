module

public import LeanQbe.T.Fold
public import LeanQbe.T.OptUtilLemmas
public import LeanQbe.T.PassEnvKit
public import LeanQbe.T.FoldSimpKit
import LeanQbe.T.OpsLemmas

/-!
# Correctness of `fold`

* `OpCode.eval?_sound`: evaluating an immediate `OpCode` refines `OpCode.wp`.
* `Op.rewrite_wp`: strength reductions (`mul → shl`, `udiv → lshr`, `urem → and`) refine `Op.wp`.
* `fold_wp`: source `wp` implies folded `wp`, proved via `Wf.induct`.
* `fold_wf`: `Wf` is preserved, proved via `Wf.induct`.
* `Func.fold_spec`, `Func.fold_wf`: closed-function specifications.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Soundness of `OpCode.eval?` and leaf algebraic/bitvector theorems -/

theorem evalFloatLeaf_sound (f : Fmt) (res : Float.Model.UnpackedFloat)
    {post : BitVec f.width → Prop} (hw : floatResultWp f res post) :
    post (if res.isNaN then canonNaN f else packFloat f res) :=
  evalFloatLeaf_core f res hw

theorem evalFloat1_sound
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a r : Val t) (post : Val t → Prop)
    (hev : evalFloat1 op t a = some r) (hw : liftFloatRel1 op t a post) : post r :=
  evalFloat1_core op t a r post hev hw

theorem evalFloat2_sound
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a b r : Val t) (post : Val t → Prop)
    (hev : evalFloat2 op t a b = some r) (hw : liftFloatRel2 op t a b post) : post r :=
  evalFloat2_core op t a b r post hev hw

theorem evalFloat3_sound
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a b c r : Val t) (post : Val t → Prop)
    (hev : evalFloat3 op t a b c = some r) (hw : liftFloatRel3 op t a b c post) : post r :=
  evalFloat3_core op t a b c r post hev hw

theorem evalConvertFloat_sound (src dst : Fmt) (b : BitVec src.width)
    {post : BitVec dst.width → Prop} (hw : convertFloat src dst b post) :
    post (evalConvertFloat src dst b) :=
  evalConvertFloat_core src dst b hw

theorem OpCode.eval?_sound : {sig rs : List Ty} → (c : OpCode sig rs) → (args : Tup Val sig) →
    {res : Tup Val rs} → (post : Tup Val rs → Prop) →
    c.eval? args = some res → c.wp args post → post res
  | _, _, .copy _, (_, ()), _, _, h, hw | _, _, .declassify _, (_, ()), _, _, h, hw
  | _, _, .neg _, (_, ()), _, _, h, hw
  | _, _, .not _, (_, ()), _, _, h, hw | _, _, .bswap _, (_, ()), _, _, h, hw
  | _, _, .clz _, (_, ()), _, _, h, hw | _, _, .cls _, (_, ()), _, _, h, hw
  | _, _, .rbit _, (_, ()), _, _, h, hw | _, _, .ctz _, (_, ()), _, _, h, hw
  | _, _, .popcnt _, (_, ()), _, _, h, hw | _, _, .zext _ _, (_, ()), _, _, h, hw
  | _, _, .sext _ _, (_, ()), _, _, h, hw | _, _, .trunc _ _, (_, ()), _, _, h, hw
  | _, _, .ofBool _, (_, ()), _, _, h, hw | _, _, .unpair _ _, (_, ()), _, _, h, hw
  | _, _, .bitcast _ _ _, (_, ()), _, _, h, hw | _, _, .shufd _ _, (_, ()), _, _, h, hw
  | _, _, .fneg _, (_, ()), _, _, h, hw | _, _, .fabs _, (_, ()), _, _, h, hw
  | _, _, .uitofp _ _, (_, ()), _, _, h, hw | _, _, .sitofp _ _, (_, ()), _, _, h, hw
  | _, _, .vmovemask _, (_, ()), _, _, h, hw | _, _, .splat _ _, (_, ()), _, _, h, hw
  | _, _, .extractLane _ _ _, (_, ()), _, _, h, hw
  | _, _, .add _, (_, _, ()), _, _, h, hw | _, _, .sub _, (_, _, ()), _, _, h, hw
  | _, _, .mul _, (_, _, ()), _, _, h, hw | _, _, .and _, (_, _, ()), _, _, h, hw
  | _, _, .or _, (_, _, ()), _, _, h, hw | _, _, .xor _, (_, _, ()), _, _, h, hw
  | _, _, .shl _, (_, _, ()), _, _, h, hw | _, _, .lshr _, (_, _, ()), _, _, h, hw
  | _, _, .ashr _, (_, _, ()), _, _, h, hw | _, _, .rotl _, (_, _, ()), _, _, h, hw
  | _, _, .rotr _, (_, _, ()), _, _, h, hw
  | _, _, .umulw _, (_, _, ()), _, _, h, hw | _, _, .smulw _, (_, _, ()), _, _, h, hw
  | _, _, .udiv0 _, (_, _, ()), _, _, h, hw | _, _, .sdiv0 _, (_, _, ()), _, _, h, hw
  | _, _, .urem0 _, (_, _, ()), _, _, h, hw | _, _, .srem0 _, (_, _, ()), _, _, h, hw
  | _, _, .mkpair _ _, (_, _, ()), _, _, h, hw
  | _, _, .shufb _, (_, _, ()), _, _, h, hw | _, _, .alignr _ _, (_, _, ()), _, _, h, hw
  | _, _, .blendw _ _, (_, _, ()), _, _, h, hw
  | _, _, .sha256msg1, (_, _, ()), _, _, h, hw | _, _, .sha256msg2, (_, _, ()), _, _, h, hw
  | _, _, .pcmpMask _ _, (_, _, ()), _, _, h, hw | _, _, .insertLane _ _ _, (_, _, ()), _, _, h, hw
  | _, _, .perm128 _ _, (_, _, ()), _, _, h, hw | _, _, .permd _ _, (_, _, ()), _, _, h, hw
  | _, _, .ternlog _ _, (_, _, _, ()), _, _, h, hw | _, _, .fshl _, (_, _, _, ()), _, _, h, hw
  | _, _, .fshr _, (_, _, _, ()), _, _, h, hw | _, _, .select _, (_, _, _, ()), _, _, h, hw
  | _, _, .addc _, (_, _, _, ()), _, _, h, hw | _, _, .subb _, (_, _, _, ()), _, _, h, hw
  | _, _, .sha256rnds2, (_, _, _, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; simp only [Option.some.injEq] at h; subst h; exact hw
  | _, _, .udiv _, (_, _, ()), _, _, h, hw | _, _, .sdiv _, (_, _, ()), _, _, h, hw
  | _, _, .urem _, (_, _, ()), _, _, h, hw | _, _, .srem _, (_, _, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp] at hw; split at h <;> simp_all
  | _, _, .cmp _ _ _ h', (_, _, ()), _, _, h, hw => by
    subst h'; dsimp only [OpCode.eval?] at h; simp only [cast_eq, Option.some.injEq] at h
    subst h; exact hw
  | _, _, .blend _ _ h', (_, _, _, ()), _, _, h, hw => by
    subst h'; dsimp only [OpCode.eval?] at h; simp only [cast_eq, Option.some.injEq] at h
    subst h; exact hw
  | _, _, .fcmp _ _ _ h', (_, _, ()), _, _, h, hw => by
    subst h'; dsimp only [OpCode.eval?] at h; simp only [cast_eq, Option.some.injEq] at h
    subst h; exact hw
  | _, _, .fadd _, (_, _, ()), _, _, h, hw | _, _, .fsub _, (_, _, ()), _, _, h, hw
  | _, _, .fmul _, (_, _, ()), _, _, h, hw | _, _, .fdiv _, (_, _, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; dsimp only [OpCode.wp] at hw
    exact float_eval?_sound _ h (fun _ hr => evalFloat2_sound _ _ _ _ _ _ hr hw)
  | _, _, .ffma _, (_, _, _, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; simp only [OpCode.wp_ffma] at hw
    exact float_eval?_sound _ h (fun _ hr => evalFloat3_sound _ _ _ _ _ _ _ hr hw)
  | _, _, .fsqrt _, (_, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; simp only [OpCode.wp_fsqrt] at hw
    exact float_eval?_sound _ h (fun _ hr => evalFloat1_sound _ _ _ _ _ hr hw)
  | _, _, .fptoui f n, (a, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; simp only [Option.some.injEq] at h; subst h
    simp only [OpCode.wp_fptoui] at hw
    cases htr : truncToInt (unpackFloat f a) with
    | none => rw [htr] at hw; exact hw 0#n
    | some z =>
      rw [htr] at hw; dsimp only at hw ⊢
      by_cases hr : 0 ≤ z ∧ z < (2 ^ n : Int)
      · simp only [hr] at hw ⊢; exact hw
      · simp only [hr] at hw ⊢; exact hw 0#n
  | _, _, .fptosi f n, (a, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; simp only [Option.some.injEq] at h; subst h
    simp only [OpCode.wp_fptosi] at hw
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte] at hw ⊢; exact hw 0#n
    · simp only [hn, ↓reduceIte] at hw ⊢
      cases htr : truncToInt (unpackFloat f a) with
      | none => rw [htr] at hw; exact hw 0#n
      | some z =>
        rw [htr] at hw; dsimp only at hw ⊢
        by_cases hr : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
        · simp only [hr] at hw ⊢; exact hw
        · simp only [hr] at hw ⊢; exact hw 0#n
  | _, _, .fcvt f g, (a, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; simp only [Option.some.injEq] at h; subst h
    exact evalConvertFloat_sound f g a hw
  | _, _, .vfcvt s d, (a, ()), _, _, h, hw => by
    dsimp only [OpCode.eval?] at h; simp only [Option.some.injEq] at h; subst h
    exact evalConvertFloatTree_core s d a hw
  | _, _, .prefetch _, (_, ()), (), _, _, hw => hw

theorem isZeroVal_eq : ∀ (t : Ty) (v : Val t), isZeroVal t v = true → v = zeroVal t
  | .bool, v, h => by cases v <;> simp [isZeroVal, zeroVal] at h ⊢
  | .bits _, v, h | .float _, v, h => by simpa [isZeroVal, zeroVal] using h
  | .pair a b, (v1, v2), h => by
    simp only [isZeroVal, Bool.and_eq_true] at h
    exact Prod.ext (isZeroVal_eq a v1 h.1) (isZeroVal_eq b v2 h.2)

theorem isOnesVal_eq : ∀ (t : Ty) (v : Val t), isOnesVal t v = true → v = onesVal t
  | .bool, v, h => by cases v <;> simp [isOnesVal, onesVal] at h ⊢
  | .bits _, v, h | .float _, v, h => by simpa [isOnesVal, onesVal] using h
  | .pair a b, (v1, v2), h => by
    simp only [isOnesVal, Bool.and_eq_true] at h
    exact Prod.ext (isOnesVal_eq a v1 h.1) (isOnesVal_eq b v2 h.2)

theorem isOneVal_eq : ∀ (t : Ty) (v : Val t), isOneVal t v = true → v = oneVal t
  | .bool, v, h => by cases v <;> simp [isOneVal, oneVal] at h ⊢
  | .bits _, v, h => by simpa [isOneVal, oneVal] using h
  | .float _, _, h => by simp [isOneVal] at h
  | .pair a b, (v1, v2), h => by
    simp only [isOneVal, Bool.and_eq_true] at h
    exact Prod.ext (isOneVal_eq a v1 h.1) (isOneVal_eq b v2 h.2)

theorem isZeroArg?_eq {t : Ty} {a : Arg Val t} (h : isZeroArg? a = true) : a.val = zeroVal t :=
  match a with | .imm c => isZeroVal_eq t c h | .var _ => by simp [isZeroArg?, Arg.imm?] at h

theorem isOnesArg?_eq {t : Ty} {a : Arg Val t} (h : isOnesArg? a = true) : a.val = onesVal t :=
  match a with | .imm c => isOnesVal_eq t c h | .var _ => by simp [isOnesArg?, Arg.imm?] at h

theorem isOneArg?_eq {t : Ty} {a : Arg Val t} (h : isOneArg? a = true) : a.val = oneVal t :=
  match a with | .imm c => isOneVal_eq t c h | .var _ => by simp [isOneArg?, Arg.imm?] at h

theorem cmpOp_evalBits_self {n : Nat} (o : CmpOp) (v : BitVec n) : o.evalBits v v = o.isRefl := by
  cases o <;> simp [CmpOp.evalBits, CmpOp.isRefl, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle]

theorem cmpOp_evalBool_self (o : CmpOp) (v : Bool) : o.evalBool v v = o.isRefl := by
  cases o <;> cases v <;> rfl

theorem liftCmp_self : ∀ (o : CmpOp) (t : Ty) (v : Val t),
    t.hasFloat = false → liftCmp o.evalBits o.evalBool t v v = splatMaskVal t o.isRefl
  | o, .bool, v, _ => cmpOp_evalBool_self o v
  | o, .bits _, v, _ => cmpOp_evalBits_self o v
  | _, .float _, _, h => by simp [Ty.hasFloat] at h
  | o, .pair a b, (v1, v2), h => by
    simp only [Ty.hasFloat, Bool.or_eq_false_iff] at h
    exact Prod.ext (liftCmp_self o a v1 h.1) (liftCmp_self o b v2 h.2)

theorem blendV_splatMask_true : ∀ (t : Ty) (a b : Val t),
    blendV t (splatMaskVal t true) a b = a
  | .bool, _, _ | .bits _, _, _ | .float _, _, _ => rfl
  | .pair s u, a, b => Prod.ext (blendV_splatMask_true s a.1 b.1) (blendV_splatMask_true u a.2 b.2)

theorem blendV_splatMask_false : ∀ (t : Ty) (a b : Val t),
    blendV t (splatMaskVal t false) a b = b
  | .bool, _, _ | .bits _, _, _ | .float _, _, _ => rfl
  | .pair s u, a, b =>
    Prod.ext (blendV_splatMask_false s a.1 b.1) (blendV_splatMask_false u a.2 b.2)

theorem blendV_self : ∀ (t : Ty) (c : Val t.mask) (a : Val t), blendV t c a a = a
  | .bool, c, _ | .bits _, c, _ | .float _, c, _ => by cases c <;> rfl
  | .pair s u, c, (a1, a2) => Prod.ext (blendV_self s c.1 a1) (blendV_self u c.2 a2)

theorem ternaryLogic_getElem {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (i : Nat) (hi : i < w) :
    (ternaryLogic a b c imm)[i] = ternaryLogicBool a[i] b[i] c[i] imm :=
  ternaryLogic_getElem_core a b c imm i hi

theorem signExtend_self {n : Nat} (a : BitVec n) : a.signExtend n = a := signExtend_self_core a
theorem div_one_of_pos {n : Nat} (_hn : 0 < n) (a : BitVec n) : a / 1#n = a := by simp
theorem mod_one_of_pos {n : Nat} (_hn : 0 < n) (a : BitVec n) : a % 1#n = 0#n := by simp

theorem one_ne_zero_of_pos {n : Nat} (hn : 0 < n) : (1#n : BitVec n) ≠ 0#n :=
  one_ne_zero_of_pos_core hn

theorem sdiv_one_of_one_lt {n : Nat} (hn : 1 < n) (a : BitVec n) : a.sdiv 1#n = a :=
  sdiv_one_of_one_lt_core hn a

theorem srem_one_of_one_lt {n : Nat} (_hn : 1 < n) (a : BitVec n) : a.srem 1#n = 0#n := by simp

theorem findPow2_spec {w : Nat} {x : BitVec w} :
    ∀ {limit m : Nat}, findPow2 w x limit = some m → m < limit ∧ x = BitVec.twoPow w m :=
  findPow2_spec_core

theorem leafPow2Shift?_mul_r : ∀ (t : Ty) (a c s : Val t),
    t.hasFloat = false → leafPow2Shift? t c = some s →
    lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t a s =
      lift2 (· * ·) (· && ·) t a c :=
  leafPow2Shift?_mul_r_core

theorem leafPow2Shift?_mul_l (t : Ty) (a c s : Val t)
    (hf : t.hasFloat = false) (hs : leafPow2Shift? t c = some s) :
    lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t a s =
      lift2 (· * ·) (· && ·) t c a :=
  leafPow2Shift?_mul_l_core t a c s hf hs

theorem twoPow_ne_zero {n m : Nat} (hm : m < n) : BitVec.twoPow n m ≠ 0#n :=
  twoPow_ne_zero_core hm

theorem udiv_twoPow {n m : Nat} (hm : m < n) (a : BitVec n) :
    a >>> ((BitVec.ofNat n m).toNat % n) = a / BitVec.twoPow n m :=
  udiv_twoPow_core hm a

theorem urem_twoPow {n m : Nat} (hm : m < n) (a : BitVec n) :
    a &&& (BitVec.twoPow n m - 1#n) = a % BitVec.twoPow n m :=
  urem_twoPow_core hm a

theorem Op.rewrite_wp {rs : List Ty} (op : Op Val rs) (P : Tup Val rs → Prop) :
    op.wp P → op.rewrite.wp P :=
  Op.rewrite_wp_core op P

theorem cmpImmBound?_sound {n : Nat} (o : CmpOp) (x c : BitVec n) {res : Bool}
    (h : cmpImmBound? o n c = some res) : o.evalBits x c = res :=
  cmpImmBound?_core o x c h

theorem normBitsCmpImm_eval {n : Nat} (o : CmpOp) (x c : BitVec n) :
    (normBitsCmpImm o n c).1.evalBits x (normBitsCmpImm o n c).2 = o.evalBits x c :=
  normBitsCmpImm_core o x c

theorem cmpOp_evalBits_signExtend {m n : Nat} (hlt : m < n) (o : CmpOp) (x y : BitVec m) :
    o.evalBits (x.signExtend n) (y.signExtend n) = o.evalBits x y :=
  cmpOp_evalBits_signExtend_core hlt o x y

theorem cmpOp_evalBits_setWidth {m n : Nat} (hlt : m < n) (o : CmpOp) (x y : BitVec m) :
    o.evalBits (x.setWidth n) (y.setWidth n) = o.toUnsigned.evalBits x y :=
  cmpOp_evalBits_setWidth_core hlt o x y

theorem bswapBits_bswapBits {w : Nat} (hw : w % 8 = 0) (x : BitVec w) :
    bswapBits (bswapBits x) = x :=
  bswapBits_bswapBits_core hw x

theorem setWidth_setWidth_le {w m n : Nat} (hnm : n ≤ m) (x : BitVec w) :
    (x.setWidth m).setWidth n = x.setWidth n :=
  setWidth_setWidth_le_core hnm x

theorem setWidth_setWidth_trans {w m n : Nat} (hwm : w ≤ m) (hmn : m ≤ n) (x : BitVec w) :
    (x.setWidth m).setWidth n = x.setWidth n :=
  setWidth_setWidth_trans_core hwm hmn x

theorem setWidth_signExtend_of_narrow {w m n : Nat} (hnw : n ≤ w) (hwm : w ≤ m) (x : BitVec w) :
    (x.signExtend m).setWidth n = x.setWidth n :=
  setWidth_signExtend_of_narrow_core hnw hwm x

theorem setWidth_signExtend_of_mid {w m n : Nat} (hwn : w ≤ n) (hnm : n ≤ m) (x : BitVec w) :
    (x.signExtend m).setWidth n = x.signExtend n :=
  setWidth_signExtend_of_mid_core hwn hnm x

/-! ## Context invariants and `SimpAct` soundness -/

@[expose] public section
/-- Operation matching an `InvKind`. -/
def invOpVal : InvKind → (t : Ty) → Val t → Val t
  | .not_, t, x => lift1 (~~~ ·) (! ·) t x
  | .bswap, t, x => lift1 bswapBits id t x
  | .rbit, .bits _, x => x.reverse
  | .rbit, _, x => x

@[expose] public section
/-- Well-formedness side condition for `InvKind` at type `t`. -/
def invOpOk : InvKind → Ty → Prop
  | .not_, _ => True | .bswap, t => t.bswapOk = true | .rbit, _ => True
end

theorem invOpVal_invol : ∀ (k : InvKind) (t : Ty), invOpOk k t →
    ∀ (x : Val t), invOpVal k t (invOpVal k t x) = x
  | .not_, t, _, x => lift1_not_not t x
  | .bswap, t, h, x => lift1_bswap_bswap t h x
  | .rbit, .bits _, _, x => reverse_reverse x
  | .rbit, .bool, _, _ | .rbit, .float _, _, _ | .rbit, .pair _ _, _, _ => rfl

/-- Semantic invariant for extension provenance `BitsExt Val n`. -/
def BitsExtGood (ρ : (t : Ty) → Nat → Val t) (b : Nat) {n : Nat}
    (e : BitsExt Val n) (v : BitVec n) : Prop :=
  (match e.kind with | .sext => v = e.src.val.signExtend n | .zext => v = e.src.val.setWidth n) ∧
  e.srcKey.fev ρ = e.src.val ∧ e.srcKey.FLt b
end

theorem BitsExtGood.eval_eq {ρ : FEnv} {b n : Nat} {e : BitsExt Val n} {v : BitVec n}
    (h : BitsExtGood ρ b e v) : v = e.kind.eval n e.src.val := by
  rcases e with ⟨k, _, _, _, _, _⟩
  cases k; simpa [ExtKind.eval_sext] using h.1; simpa [ExtKind.eval_zext] using h.1

@[expose] public section
/-- Semantic invariant for extension provenance `ExtDef Val t`. -/
def ExtDefGood (ρ : (t : Ty) → Nat → Val t)
  (b : Nat) : {t : Ty} → ExtDef Val t → Val t → Prop
  | .bits _, some e, v => BitsExtGood ρ b e v
  | .bits _, none, _ | .bool, _, _ | .float _, _, _ | .pair _ _, _, _ => True

@[expose] public section
/-- Semantic invariant for unary-involution provenance `Option (UnInv Val t)`. -/
def UnInvOptGood (ρ : (t : Ty) → Nat → Val t) (b : Nat) {t : Ty} :
    Option (UnInv Val t) → Val t → Prop
  | some iv, v =>
    invOpOk iv.kind t ∧ v = invOpVal iv.kind t iv.src.val ∧
    iv.srcKey.fev ρ = iv.src.val ∧ iv.srcKey.FLt b
  | none, _ => True
end

theorem ExtDefGood.none {ρ : (t : Ty) → Nat → Val t} {b : Nat} {t : Ty} {v : Val t} :
    ExtDefGood ρ b (ExtDef.none (t := t)) v := by cases t <;> trivial

theorem ExtDefGood.upd_all {ρ : (t : Ty) → Nat → Val t} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {t : Ty} {e : ExtDef Val t} {v : Val t} (he : ExtDefGood ρ b e v) :
    ExtDefGood (fupdTup ρ b xs) (b + ts.length) e v := by
  cases t with
  | bits _ =>
    cases e with
    | none => trivial
    | some _ => exact ⟨he.1, (FKey.fev_fupdTup xs he.2.2).trans he.2.1, he.2.2.add⟩
  | bool | float _ | pair _ _ => trivial

theorem UnInvOptGood.upd_all {ρ : (t : Ty) → Nat → Val t} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {t : Ty} {iv : Option (UnInv Val t)} {v : Val t} (hi : UnInvOptGood ρ b iv v) :
    UnInvOptGood (fupdTup ρ b xs) (b + ts.length) iv v := by
  cases iv with
  | none => trivial
  | some _ => exact ⟨hi.1, hi.2.1, (FKey.fev_fupdTup xs hi.2.2.2).trans hi.2.2.1, hi.2.2.2.add⟩

/-! ## Carry (`addc`), borrow (`subb`), and 64×64→128
  (`umulw`) arithmetic & provenance invariants -/

@[expose] public section
def mask32_64 : BitVec 64 := 0xFFFFFFFF#64

def half32Val : Bool → BitVec 64 → BitVec 64
  | true, x => x >>> 32
  | false, x => x &&& mask32_64

def p00HiVal (a b : BitVec 64) : BitVec 64 :=
  (half32Val false a * half32Val false b) >>> 32

def crossLoVal (u w : BitVec 64) : BitVec 64 :=
  (half32Val false u * half32Val true w) &&& mask32_64

def crossHiVal (u w : BitVec 64) : BitVec 64 :=
  (half32Val false u * half32Val true w) >>> 32

def midPartVal (m0 m1 m2 : Bool) (a b : BitVec 64) : BitVec 64 :=
  (if m0 then p00HiVal a b else 0#64) +
  (if m1 then crossLoVal a b else 0#64) +
  (if m2 then crossLoVal b a else 0#64)

def mid32Val (a b : BitVec 64) : BitVec 64 :=
  midPartVal true true true a b

def hiPartVal (h0 h1 h2 h3 : Bool) (a b : BitVec 64) : BitVec 64 :=
  (if h0 then half32Val true a * half32Val true b else 0#64) +
  (if h1 then crossHiVal a b else 0#64) +
  (if h2 then crossHiVal b a else 0#64) +
  (if h3 then mid32Val a b >>> 32 else 0#64)
end

theorem isWideBitsWidth_pos {n : Nat} (h : isWideBitsWidth n = true) : 0 < n := by
  dsimp only [isWideBitsWidth] at h
  rcases Bool.or_eq_true_iff.mp h with h32 | h64
  · rw [eq_of_beq h32]; decide
  · rw [eq_of_beq h64]; decide

theorem ofBool_toNat_eq {n : Nat} (hn : 0 < n) (c : Bool) :
    (BitVec.ofNat n c.toNat).toNat = c.toNat := by
  have h2 : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hn; omega
  cases c <;> simp only [Bool.toNat_false, Bool.toNat_true, BitVec.toNat_ofNat] <;>
    exact Nat.mod_eq_of_lt (by omega)

theorem ult_add_left_eq_carry {n : Nat} (a b : BitVec n) :
    (a + b).ult a = decide (2 ^ n ≤ a.toNat + b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq, BitVec.toNat_add]
  by_cases h : 2 ^ n ≤ a.toNat + b.toNat
  · have heq : a.toNat + b.toNat = 2 ^ n + (a.toNat + b.toNat - 2 ^ n) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem ult_add_right_eq_carry {n : Nat} (a b : BitVec n) :
    (a + b).ult b = decide (2 ^ n ≤ a.toNat + b.toNat) := by
  rw [BitVec.add_comm, ult_add_left_eq_carry, Nat.add_comm]

theorem beq_add_one_zero_eq_carry {n : Nat} (hn : 0 < n) (a : BitVec n) :
    ((a + 1#n) == 0#n) = decide (2 ^ n ≤ a.toNat + (1#n).toNat) := by
  have ha := a.isLt
  have h1 : (1#n).toNat = 1 := ofBool_toNat_eq hn true
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_zero] at ht
    by_cases h : 2 ^ n ≤ a.toNat + (1#n).toNat
    · exact h
    · rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_zero, show a.toNat + (1#n).toNat = 2 ^ n by omega,
      Nat.mod_self]

theorem ult_add_ofBool_eq {n : Nat} (hn : 0 < n) (s1 : BitVec n) (c : Bool) :
    (s1 + BitVec.ofNat n c.toNat).ult s1 = decide (2 ^ n ≤ s1.toNat + c.toNat) := by
  rw [ult_add_left_eq_carry, ofBool_toNat_eq hn]

theorem ult_sub_ofBool_eq {n : Nat} (hn : 0 < n) (a b : BitVec n) (c : Bool) :
    (a - b).ult (BitVec.ofNat n c.toNat) = decide ((a - b).toNat < c.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq, ofBool_toNat_eq hn]

theorem addc_chain_carry_eq {n : Nat} (a b : BitVec n) (c : Bool) :
    (decide (2 ^ n ≤ a.toNat + b.toNat) || decide (2 ^ n ≤ (a + b).toNat + c.toNat)) =
      decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
  have ha := a.isLt; have hb := b.isLt; have hc : c.toNat ≤ 1 := by cases c <;> decide
  rw [BitVec.toNat_add]
  by_cases h1 : 2 ^ n ≤ a.toNat + b.toNat
  · rw [decide_eq_true h1, Bool.true_or, decide_eq_true (by omega)]
  · rw [decide_eq_false h1, Bool.false_or, Nat.mod_eq_of_lt (by omega)]

theorem subb_chain_borrow_eq {n : Nat} (a b : BitVec n) (c : Bool) :
    (decide (a.toNat < b.toNat) || decide ((a - b).toNat < c.toNat)) =
      decide (a.toNat < b.toNat + c.toNat) := by
  have ha := a.isLt; have hb := b.isLt; have hc : c.toNat ≤ 1 := by cases c <;> decide
  by_cases h1 : a.toNat < b.toNat
  · rw [decide_eq_true h1, Bool.true_or, decide_eq_true (by omega)]
  · have hsub : (a - b).toNat = a.toNat - b.toNat := by
      rw [BitVec.toNat_sub,
        show 2 ^ n - b.toNat + a.toNat = 2 ^ n + (a.toNat - b.toNat) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [decide_eq_false h1, Bool.false_or, hsub]
    by_cases h2 : a.toNat - b.toNat < c.toNat
    · rw [decide_eq_true h2, decide_eq_true (by omega)]
    · rw [decide_eq_false h2, decide_eq_false (by omega)]

private theorem bv64_and_fff_toNat (x : BitVec 64) :
    (x &&& mask32_64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show mask32_64.toNat = 2 ^ 32 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr32_toNat (x : BitVec 64) :
    (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem setWidth_32_64_eq_mask32 (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = half32Val false x := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [half32Val]
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, bv64_and_fff_toNat]
  have hlt : x.toNat % 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hlt

theorem mul_twoPow32_eq_shl32 (x : BitVec 64) :
    x * 0x100000000#64 = x <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

private theorem mask32_shl32_eq (x : BitVec 64) :
    (x &&& mask32_64) <<< 32 = x <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, bv64_and_fff_toNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h64, Nat.mul_comm (x.toNat % 2 ^ 32), Nat.mul_comm x.toNat,
    Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]

private theorem bv64_add_shl32 (u v : BitVec 64) :
    (u + v) <<< 32 = u <<< 32 + v <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]

theorem midPart_false_true_true_shl32 (a b : BitVec 64) :
    midPartVal false true true a b <<< 32 =
      (half32Val false a * half32Val true b + half32Val false b * half32Val true a) <<< 32 := by
  dsimp only [midPartVal, crossLoVal]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
  rw [bv64_add_shl32, mask32_shl32_eq, mask32_shl32_eq, ← bv64_add_shl32]

private theorem mask32_high_bit_false :
    ∀ (i : Fin 64), 32 ≤ i.1 → mask32_64.getLsbD i.1 = false := by decide

private theorem mask32_and_shl32_eq_zero (u v : BitVec 64) :
    ((u &&& mask32_64) &&& (v <<< 32)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases h32 : i < 32
  · simp [h32]
  · have hm : mask32_64.getLsbD i = false :=
      mask32_high_bit_false ⟨i, hi⟩ (Nat.not_lt.mp h32)
    simp [hm]

private theorem mask32_or_shl32_eq_add (u v : BitVec 64) :
    ((u &&& mask32_64) ||| (v <<< 32)) = ((u &&& mask32_64) + (v <<< 32)) :=
  (BitVec.add_eq_or_of_and_eq_zero _ _ (mask32_and_shl32_eq_zero u v)).symm

private theorem mul128_decomp (a b : BitVec 64) :
    let a0 := a.toNat % 2 ^ 32
    let a1 := a.toNat / 2 ^ 32
    let b0 := b.toNat % 2 ^ 32
    let b1 := b.toNat / 2 ^ 32
    let midN := a0 * b0 / 2 ^ 32 + (a0 * b1) % 2 ^ 32 + (a1 * b0) % 2 ^ 32
    (mid32Val a b).toNat = midN ∧
    a.toNat * b.toNat =
      (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
      ((midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32) ∧
    (midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32 < 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have h32_64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  let a0 := a.toNat % 2 ^ 32
  let a1 := a.toNat / 2 ^ 32
  let b0 := b.toNat % 2 ^ 32
  let b1 := b.toNat / 2 ^ 32
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hb0 : b0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 2 ^ 32 := by omega
  have ha_eq : a.toNat = a1 * 2 ^ 32 + a0 := by omega
  have hb_eq : b.toNat = b1 * 2 ^ 32 + b0 := by omega
  have hp00_lt : a0 * b0 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb0
  have hp01_lt : a0 * b1 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb1
  have hp10_lt : a1 * b0 < 2 ^ 64 := h32_64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha1 hb0
  have hp00 : (half32Val false a * half32Val false b).toNat = a0 * b0 := by
    dsimp only [half32Val]
    rw [BitVec.toNat_mul, bv64_and_fff_toNat, bv64_and_fff_toNat, Nat.mod_eq_of_lt hp00_lt]
  have hp01 : (half32Val false a * half32Val true b).toNat = a0 * b1 := by
    dsimp only [half32Val]
    rw [BitVec.toNat_mul, bv64_and_fff_toNat, bv64_shr32_toNat, Nat.mod_eq_of_lt hp01_lt]
  have hp10 : (half32Val false b * half32Val true a).toNat = b0 * a1 := by
    dsimp only [half32Val]
    rw [BitVec.toNat_mul, bv64_and_fff_toNat, bv64_shr32_toNat,
      Nat.mod_eq_of_lt (by rwa [Nat.mul_comm])]
  have hmid : (mid32Val a b).toNat =
      a0 * b0 / 2 ^ 32 + (a0 * b1) % 2 ^ 32 + (a1 * b0) % 2 ^ 32 := by
    dsimp only [mid32Val, midPartVal, p00HiVal, crossLoVal]
    simp only [↓reduceIte]
    rw [BitVec.toNat_add, BitVec.toNat_add, bv64_shr32_toNat, bv64_and_fff_toNat,
      bv64_and_fff_toNat, hp00, hp01, hp10, Nat.mul_comm b0 a1]
    have h1 : a0 * b0 / 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : a0 * b1 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h3 : a1 * b0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega : a0 * b0 / 2 ^ 32 + a0 * b1 % 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  let midN := a0 * b0 / 2 ^ 32 + (a0 * b1) % 2 ^ 32 + (a1 * b0) % 2 ^ 32
  have hprod : a.toNat * b.toNat =
      (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
      ((midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32) := by
    have h00 : a0 * b0 = (a0 * b0 / 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32 := by omega
    have hmid_div : midN = (midN / 2 ^ 32) * 2 ^ 32 + midN % 2 ^ 32 := by omega
    have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hstep1 : a.toNat * b.toNat =
        a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by
      rw [ha_eq, hb_eq]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; rw [h64]; ac_rfl
    have hstep2 : a0 * b1 + a1 * b0 =
        (a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
          (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32) := by omega
    have hstep3 :
        a1 * b1 * 2 ^ 64 +
            ((a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
              (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32)) * 2 ^ 32 +
            ((a0 * b0 / 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32) =
        (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
          midN * 2 ^ 32 + a0 * b0 % 2 ^ 32 := by
      simp only [midN, Nat.add_mul, Nat.mul_assoc, ← h64]; ac_rfl
    have hstep4 :
        (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
          ((midN / 2 ^ 32) * 2 ^ 32 + midN % 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32 =
        (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
          ((midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32) := by
      simp only [Nat.add_mul, Nat.mul_assoc, ← h64]; ac_rfl
    calc a.toNat * b.toNat
        = a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := hstep1
      _ = a1 * b1 * 2 ^ 64 +
            ((a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 32 +
              (a0 * b1 % 2 ^ 32 + a1 * b0 % 2 ^ 32)) * 2 ^ 32 +
            ((a0 * b0 / 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32) := by rw [hstep2, ← h00]
      _ = (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
            midN * 2 ^ 32 + a0 * b0 % 2 ^ 32 := hstep3
      _ = (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32) * 2 ^ 64 +
            ((midN / 2 ^ 32) * 2 ^ 32 + midN % 2 ^ 32) * 2 ^ 32 + a0 * b0 % 2 ^ 32 := by
          rw [← hmid_div]
      _ = (a1 * b1 + a0 * b1 / 2 ^ 32 + a1 * b0 / 2 ^ 32 + midN / 2 ^ 32) * 2 ^ 64 +
            ((midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32) := hstep4
  have hrem_lt : (midN % 2 ^ 32) * 2 ^ 32 + (a0 * b0) % 2 ^ 32 < 2 ^ 64 := by
    have h1 : midN % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : (a0 * b0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  exact ⟨hmid, hprod, hrem_lt⟩

theorem mul128_lo_add_eq (a b : BitVec 64) :
    ((half32Val false a * half32Val false b) &&& mask32_64) + (mid32Val a b <<< 32) = a * b := by
  obtain ⟨hmid, hprod, hrem_lt⟩ := mul128_decomp a b
  apply BitVec.eq_of_toNat_eq
  have ha0 : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb0 : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hp00_lt : (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) < 2 ^ 64 :=
    (show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by decide) ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb0
  have hp00 : (half32Val false a * half32Val false b).toNat =
      (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    dsimp only [half32Val]
    rw [BitVec.toNat_mul, bv64_and_fff_toNat, bv64_and_fff_toNat, Nat.mod_eq_of_lt hp00_lt]
  have hshl : (mid32Val a b <<< 32).toNat = ((mid32Val a b).toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mul_comm _ (2 ^ 32), Nat.mul_mod_mul_left, Nat.mul_comm]
  rw [BitVec.toNat_add, BitVec.toNat_mul, bv64_and_fff_toNat, hp00, hshl, hmid,
    Nat.add_comm ((a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32)) % 2 ^ 32),
    Nat.mod_eq_of_lt hrem_lt, hprod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]

theorem mul128_lo_or_eq (a b : BitVec 64) :
    (((half32Val false a * half32Val false b) &&& mask32_64) ||| (mid32Val a b <<< 32)) =
      a * b := by
  rw [mask32_or_shl32_eq_add, mul128_lo_add_eq]

theorem mul128_lo_cross_eq (a b : BitVec 64) :
    (half32Val false a * half32Val false b) +
      ((half32Val false a * half32Val true b + half32Val false b * half32Val true a) <<< 32) =
      a * b := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [half32Val]
  have ha0 : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a.toNat / 2 ^ 32 < 2 ^ 32 := by have := a.isLt; omega
  have hb0 : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b.toNat / 2 ^ 32 < 2 ^ 32 := by have := b.isLt; omega
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  have hp00 : ((a &&& mask32_64) * (b &&& mask32_64)).toNat =
      (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    rw [BitVec.toNat_mul, bv64_and_fff_toNat, bv64_and_fff_toNat,
      Nat.mod_eq_of_lt (h64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb0)]
  have hp01 : ((a &&& mask32_64) * (b >>> 32)).toNat =
      (a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    rw [BitVec.toNat_mul, bv64_and_fff_toNat, bv64_shr32_toNat,
      Nat.mod_eq_of_lt (h64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb1)]
  have hp10 : ((b &&& mask32_64) * (a >>> 32)).toNat =
      (b.toNat % 2 ^ 32) * (a.toNat / 2 ^ 32) := by
    rw [BitVec.toNat_mul, bv64_and_fff_toNat, bv64_shr32_toNat,
      Nat.mod_eq_of_lt (h64 ▸ Nat.mul_lt_mul_of_lt_of_lt hb0 ha1)]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    hp00, hp01, hp10, BitVec.toNat_mul]
  have hmul_shl :
      (((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) +
        (b.toNat % 2 ^ 32) * (a.toNat / 2 ^ 32)) % 2 ^ 64 * 2 ^ 32) % 2 ^ 64 =
      (((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) +
        (b.toNat % 2 ^ 32) * (a.toNat / 2 ^ 32)) * 2 ^ 32) % 2 ^ 64 :=
    Nat.mod_mul_mod _ _ _
  rw [Nat.add_mod _ _ (2 ^ 64), Nat.mod_mod, hmul_shl, ← Nat.add_mod]
  have ha_eq : a.toNat = (a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32 := by omega
  have hb_eq : b.toNat = (b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32 := by omega
  have hprod : a.toNat * b.toNat =
      ((a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) +
        ((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) +
          (b.toNat % 2 ^ 32) * (a.toNat / 2 ^ 32)) * 2 ^ 32) +
      ((a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32)) * 2 ^ 64 := by
    calc a.toNat * b.toNat
        = ((a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32) *
          ((b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32) := by rw [← ha_eq, ← hb_eq]
      _ = _ := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; rw [h64]; ac_rfl
  rw [hprod, Nat.add_mul_mod_self_right]

theorem mul128_hi_eq (a b : BitVec 64) :
    hiPartVal true true true true a b = BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  obtain ⟨hmid, hprod, hrem_lt⟩ := mul128_decomp a b
  have ha := a.isLt; have hb := b.isLt
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have ha0 : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hb0 : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hp11 : (half32Val true a * half32Val true b).toNat =
      (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    dsimp only [half32Val]
    rw [BitVec.toNat_mul, bv64_shr32_toNat, bv64_shr32_toNat,
      Nat.mod_eq_of_lt (h64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha1 hb1)]
  have hp01 : (crossHiVal a b).toNat = ((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32)) / 2 ^ 32 := by
    dsimp only [crossHiVal, half32Val]
    rw [bv64_shr32_toNat, BitVec.toNat_mul, bv64_and_fff_toNat, bv64_shr32_toNat,
      Nat.mod_eq_of_lt (h64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha0 hb1)]
  have hp10 : (crossHiVal b a).toNat = ((a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32)) / 2 ^ 32 := by
    dsimp only [crossHiVal, half32Val]
    rw [bv64_shr32_toNat, BitVec.toNat_mul, bv64_and_fff_toNat, bv64_shr32_toNat,
      Nat.mul_comm (b.toNat % 2 ^ 32),
      Nat.mod_eq_of_lt (h64 ▸ Nat.mul_lt_mul_of_lt_of_lt ha1 hb0)]
  have hq : a.toNat * b.toNat / 2 ^ 64 =
      (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) +
      ((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32)) / 2 ^ 32 +
      ((a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32)) / 2 ^ 32 +
      (mid32Val a b).toNat / 2 ^ 32 := by
    rw [hmid, hprod, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hq_lt : (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) +
      ((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32)) / 2 ^ 32 +
      ((a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32)) / 2 ^ 32 +
      (mid32Val a b).toNat / 2 ^ 32 < 2 ^ 64 := by
    rw [← hq]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha hb)
  apply BitVec.eq_of_toNat_eq
  dsimp only [hiPartVal]
  simp only [↓reduceIte]
  rw [BitVec.toNat_ofNat, hq, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    hp11, hp01, hp10, bv64_shr32_toNat]
  rw [Nat.mod_eq_of_lt (by omega : (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) +
        ((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32)) / 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) +
        ((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32)) / 2 ^ 32 +
        ((a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32)) / 2 ^ 32 < 2 ^ 64)]

/-- Bundled operand-key consistency invariant `(k.fev ρ = a.val ∧ k.FLt b)`. -/
def ArgKeyGood (ρ : FEnv) (b : Nat) {t : Ty} (a : Arg Val t) (k : FKey t) : Prop :=
  k.fev ρ = a.val ∧ k.FLt b
end

theorem ArgKeyGood.upd_all {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {t : Ty} {a : Arg Val t} {k : FKey t} (h : ArgKeyGood ρ b a k) :
    ArgKeyGood (fupdTup ρ b xs) (b + ts.length) a k :=
  ⟨(FKey.fev_fupdTup xs h.2).trans h.1, h.2.add⟩

theorem ArgKeyGood.eq_of_beq {ρ : FEnv} {b : Nat} {t : Ty}
    {a₁ a₂ : Arg Val t} {k₁ k₂ : FKey t}
    (h₁ : ArgKeyGood ρ b a₁ k₁) (h₂ : ArgKeyGood ρ b a₂ k₂) (heq : (k₁ == k₂) = true) :
    a₁.val = a₂.val :=
  h₁.1.symm.trans ((congrArg (FKey.fev ρ) (LawfulBEq.eq_of_beq heq)).trans h₂.1)

@[expose] public section
/-- Semantic invariant for `BitsIdiom Val n`. -/
def BitsIdiomGood (ρ : FEnv) (b : Nat) : {n : Nat} → BitsIdiom Val n → BitVec n → Prop
  | _, .none, _ => True
  | _, .addPlain x y xk yk, v =>
    v = x.val + y.val ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | _, .subPlain x y xk yk, v =>
    v = x.val - y.val ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | n, .addcSum x y xk yk cout coutk, v =>
    v = x.val + y.val ∧ cout.val = decide (2 ^ n ≤ x.val.toNat + y.val.toNat) ∧
    ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk ∧ ArgKeyGood ρ b cout coutk
  | _, .subbDiff x y xk yk bout boutk, v =>
    v = x.val - y.val ∧ bout.val = decide (x.val.toNat < y.val.toNat) ∧
    ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk ∧ ArgKeyGood ρ b bout boutk
  | n, .addcChain s1Key c1Key cout coutk, v =>
    ∃ (s1 : BitVec n) (cin : Bool), 0 < n ∧ v = s1 + BitVec.ofNat n cin.toNat ∧
      s1Key.fev ρ = s1 ∧ s1Key.FLt b ∧
      (c1Key.fev ρ || decide (2 ^ n ≤ s1.toNat + cin.toNat)) = cout.val ∧ c1Key.FLt b ∧
      ArgKeyGood ρ b cout coutk
  | n, .ofBoolVal _ c ck, v =>
    0 < n ∧ v = BitVec.ofNat n c.val.toNat ∧ ArgKeyGood ρ b c ck
  | _, .selectConst cond condk k1 k2, v =>
    v = (if cond.val then k1 else k2) ∧ ArgKeyGood ρ b cond condk
  | n, .addOfBool _ x xk c ck, v =>
    0 < n ∧ v = x.val + BitVec.ofNat n c.val.toNat ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b c ck
  | n, .subOfBool _ x xk c ck, v =>
    0 < n ∧ v = x.val - BitVec.ofNat n c.val.toNat ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b c ck
  | _, .trunc64 src srck, v =>
    v = src.val.setWidth 32 ∧ ArgKeyGood ρ b src srck
  | _, .half32 isHi src srck, v =>
    v = half32Val isHi src.val ∧ ArgKeyGood ρ b src srck
  | _, .mulSame32 isHi x y xk yk, v =>
    v = half32Val isHi x.val * half32Val isHi y.val ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | _, .mulLoHi32 u w uk wk, v =>
    v = half32Val false u.val * half32Val true w.val ∧ ArgKeyGood ρ b u uk ∧ ArgKeyGood ρ b w wk
  | _, .p00Lo32 x y xk yk, v =>
    v = (half32Val false x.val * half32Val false y.val) &&& mask32_64 ∧
    ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | _, .midPart m0 m1 m2 x y xk yk, v =>
    v = midPartVal m0 m1 m2 x.val y.val ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | _, .midShl32 x y xk yk, v =>
    v = mid32Val x.val y.val <<< 32 ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | _, .crossSum32 x y xk yk, v =>
    v = half32Val false x.val * half32Val true y.val +
        half32Val false y.val * half32Val true x.val ∧
    ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | _, .crossShl32 x y xk yk, v =>
    v = (half32Val false x.val * half32Val true y.val +
        half32Val false y.val * half32Val true x.val) <<< 32 ∧
    ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | _, .hiPart h0 h1 h2 h3 x y xk yk, v =>
    v = hiPartVal h0 h1 h2 h3 x.val y.val ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk

@[expose] public section
/-- Semantic invariant for `BoolIdiom Val`. -/
def BoolIdiomGood (ρ : FEnv) (b : Nat) : BoolIdiom Val → Bool → Prop
  | .none, _ => True
  | .chainFlag2 c1Key cout coutk, v =>
    (c1Key.fev ρ || v) = cout.val ∧ c1Key.FLt b ∧ ArgKeyGood ρ b cout coutk
  | .carry1 n x y xk yk, v =>
    v = decide (2 ^ n ≤ x.val.toNat + y.val.toNat) ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | .borrow1 _ x y xk yk, v =>
    v = decide (x.val.toNat < y.val.toNat) ∧ ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk
  | .borrow2 _ x y xk yk bin bink, v =>
    v = decide ((x.val - y.val).toNat < bin.val.toNat) ∧
    ArgKeyGood ρ b x xk ∧ ArgKeyGood ρ b y yk ∧ ArgKeyGood ρ b bin bink

/-- Semantic invariant for `IdiomDef Val t`. -/
def IdiomDefGood (ρ : FEnv) (b : Nat) : {t : Ty} → IdiomDef Val t → Val t → Prop
  | .bits _, idm, v => BitsIdiomGood ρ b idm v
  | .bool, idm, v => BoolIdiomGood ρ b idm v
  | .float _, _, _ | .pair _ _, _, _ => True
end

theorem IdiomDefGood.none {ρ : FEnv} {b : Nat} {t : Ty} {v : Val t} :
    IdiomDefGood ρ b (IdiomDef.none (t := t)) v := by cases t <;> trivial

theorem BitsIdiomGood.upd_all {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {n : Nat} {idm : BitsIdiom Val n} {v : BitVec n} (h : BitsIdiomGood ρ b idm v) :
    BitsIdiomGood (fupdTup ρ b xs) (b + ts.length) idm v := by
  cases idm with
  | none => trivial
  | addPlain _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | subPlain _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | addcSum _ _ _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1.upd_all xs, h.2.2.2.1.upd_all xs, h.2.2.2.2.upd_all xs⟩
  | subbDiff _ _ _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1.upd_all xs, h.2.2.2.1.upd_all xs, h.2.2.2.2.upd_all xs⟩
  | addcChain _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢
    rcases h with ⟨s1, cin, hn, hv, hs1, hs1lt, hc1, hc1lt, hcout⟩
    exact ⟨s1, cin, hn, hv, (FKey.fev_fupdTup xs hs1lt).trans hs1, hs1lt.add,
      by rwa [FKey.fev_fupdTup xs hc1lt], hc1lt.add, hcout.upd_all xs⟩
  | ofBoolVal _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.upd_all xs⟩
  | selectConst _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.upd_all xs⟩
  | addOfBool _ _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1.upd_all xs, h.2.2.2.upd_all xs⟩
  | subOfBool _ _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1.upd_all xs, h.2.2.2.upd_all xs⟩
  | trunc64 _ _ => dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.upd_all xs⟩
  | half32 _ _ _ => dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.upd_all xs⟩
  | mulSame32 _ _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | mulLoHi32 _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | p00Lo32 _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | midPart _ _ _ _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | midShl32 _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | crossSum32 _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | crossShl32 _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | hiPart _ _ _ _ _ _ _ _ =>
    dsimp only [BitsIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩

theorem BoolIdiomGood.upd_all {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {idm : BoolIdiom Val} {v : Bool} (h : BoolIdiomGood ρ b idm v) :
    BoolIdiomGood (fupdTup ρ b xs) (b + ts.length) idm v := by
  cases idm with
  | none => trivial
  | chainFlag2 _ _ _ =>
    dsimp only [BoolIdiomGood] at h ⊢
    exact ⟨by rw [FKey.fev_fupdTup xs h.2.1]; exact h.1, h.2.1.add, h.2.2.upd_all xs⟩
  | carry1 _ _ _ _ _ =>
    dsimp only [BoolIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | borrow1 _ _ _ _ _ =>
    dsimp only [BoolIdiomGood] at h ⊢; exact ⟨h.1, h.2.1.upd_all xs, h.2.2.upd_all xs⟩
  | borrow2 _ _ _ _ _ _ _ =>
    dsimp only [BoolIdiomGood] at h ⊢
    exact ⟨h.1, h.2.1.upd_all xs, h.2.2.1.upd_all xs, h.2.2.2.upd_all xs⟩

theorem IdiomDefGood.upd_all {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {t : Ty} {idm : IdiomDef Val t} {v : Val t} (h : IdiomDefGood ρ b idm v) :
    IdiomDefGood (fupdTup ρ b xs) (b + ts.length) idm v := by
  cases t with
  | bits _ => exact BitsIdiomGood.upd_all xs h
  | bool => exact BoolIdiomGood.upd_all xs h
  | float _ | pair _ _ => trivial

/-- Value invariant for one `FVal Val t` entry in `FGood`. -/
def FValGood (ρ : (t : Ty) → Nat → Val t) (b : Nat) {t : Ty} (r : FVal Val t)
  (v : Val t) : Prop :=
  r.out.val = v ∧ r.key.fev ρ = v ∧ r.key.FLt b ∧
  ExtDefGood ρ b r.ext v ∧ UnInvOptGood ρ b r.inv v ∧ IdiomDefGood ρ b r.idiom v

/-- Every input variable in `G` satisfies `FValGood`. -/
def FGood (ρ : (t : Ty) → Nat → Val t) (b : Nat) (G : Ctx (FVal Val) Val) : Prop :=
  ∀ p ∈ G, FValGood ρ b p.2.1 p.2.2
end

theorem FGood.cons {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) {t : Ty} {r : FVal Val t} {v : Val t} (hr : FValGood ρ b r v) :
    FGood ρ b (⟨t, r, v⟩ :: G) := CtxPred.cons hr hG

theorem FGood.upd_all {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) {ts : List Ty} (xs : Tup Val ts) :
    FGood (fupdTup ρ b xs) (b + ts.length) G :=
  CtxPred.mono (fun h => ⟨h.1, (FKey.fev_fupdTup xs h.2.2.1).trans h.2.1, h.2.2.1.add,
    h.2.2.2.1.upd_all xs, h.2.2.2.2.1.upd_all xs, h.2.2.2.2.2.upd_all xs⟩) hG

theorem FGood.append {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G₁ G₂ : Ctx (FVal Val) Val}
    (h1 : FGood ρ b G₁) (h2 : FGood ρ b G₂) : FGood ρ b (G₁ ++ G₂) := CtxPred.append h1 h2

private theorem FGood.freshFVals_only (ρ : FEnv) :
    {ts : List Ty} → (xs : Tup Val ts) → (b : Nat) →
    FGood (fupdTup ρ b xs) (b + ts.length) (Tup.zip (freshFVals ts xs b) xs)
  | [], (), _ => CtxPred.nil _
  | _ :: ts, (x, xs), b => by
    simp only [freshFVals, tupFreshWith, Tup.zip, fupdTup, List.length_cons]
    refine CtxPred.cons ⟨rfl, ?_, by simp [FVal.fresh, FKey.FLt],
        ExtDefGood.none, trivial, IdiomDefGood.none⟩ ?_
    · simp only [FVal.fresh, FKey.fev]; rw [fupdTup_lt (fupd ρ b x) xs (by omega), fupd_eq]
    · have ih := FGood.freshFVals_only (fupd ρ b x) xs (b + 1)
      rwa [show b + 1 + ts.length = b + (ts.length + 1) by omega] at ih

theorem FGood.freshFVals {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) {ts : List Ty} (xs : Tup Val ts) :
    FGood (fupdTup ρ b xs) (b + ts.length) (Tup.zip (freshFVals ts xs b) xs ++ G) :=
  (FGood.freshFVals_only ρ xs b).append (hG.upd_all xs)

theorem FGood.freshOne {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) {t : Ty} (v : Val t) :
    FGood (fupd ρ b v) (b + 1) (⟨t, FVal.fresh v b, v⟩ :: G) :=
  hG.freshFVals (ts := [t]) (v, ())

theorem FGood.cons_ext {ρ : FEnv} {b n : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) (k : ExtKind) {m : Nat} (hpos : 0 < m) (hlt : m < n)
    {src : Arg Val (.bits m)} {srcKey : FKey (.bits m)} {idm : BitsIdiom Val n}
    (hsk : srcKey.fev ρ = src.val) (hflt : srcKey.FLt b)
    (hidm : BitsIdiomGood ρ b idm (k.eval n src.val)) :
    let v := k.eval n src.val
    FGood (fupdTup ρ b (ts := [.bits n]) (v, ())) (b + 1)
      (⟨.bits n, ⟨.var v, .var b, some ⟨k, m, hpos, hlt, src, srcKey⟩, none, idm⟩, v⟩ :: G) := by
  refine (hG.upd_all (ts := [.bits n]) (k.eval n src.val, ())).cons ?_
  refine ⟨rfl, by simp [FKey.fev, fupdTup, fupd_eq], Nat.lt_succ_self b, ?_, trivial,
    hidm.upd_all (ts := [.bits n]) (k.eval n src.val, ())⟩
  refine ⟨?_, (FKey.fev_fupdTup _ hflt).trans hsk, hflt.add⟩
  cases k <;> simp [ExtKind.eval_sext, ExtKind.eval_zext]

theorem FGood.cons_inv {ρ : FEnv} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) (k : InvKind) {t : Ty} (hok : invOpOk k t)
    {src : Arg Val t} {srcKey : FKey t} {v : Val t}
    (hv : v = invOpVal k t src.val) (hsk : srcKey.fev ρ = src.val) (hflt : srcKey.FLt b) :
    FGood (fupdTup ρ b (ts := [t]) (v, ())) (b + 1)
      (⟨t, ⟨.var v, .var b, .none, some ⟨k, src, srcKey⟩, .none⟩, v⟩ :: G) :=
  (hG.upd_all (ts := [t]) (v, ())).cons ⟨rfl, by simp [FKey.fev, fupdTup, fupd_eq],
    Nat.lt_succ_self b, ExtDefGood.none,
    ⟨hok, hv, (FKey.fev_fupdTup _ hflt).trans hsk, hflt.add⟩, IdiomDefGood.none⟩

theorem FGood.cons_idiom {ρ : FEnv} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) {t : Ty} {v : Val t} {idm : IdiomDef Val t}
    (hidm : IdiomDefGood ρ b idm v) :
    FGood (fupdTup ρ b (ts := [t]) (v, ())) (b + 1)
      (⟨t, ⟨.var v, .var b, .none, none, idm⟩, v⟩ :: G) :=
  (hG.upd_all (ts := [t]) (v, ())).cons ⟨rfl, by simp [FKey.fev, fupdTup, fupd_eq],
    Nat.lt_succ_self b, ExtDefGood.none, trivial, hidm.upd_all (ts := [t]) (v, ())⟩

@[expose] public section
def SimpAct.vals {sig : List Ty}
  (vs : Tup Val sig) : {rs : List Ty} → SimpAct sig rs → Tup Val rs
  | [], () => ()
  | _ :: _, (.imm c, act) => (c, SimpAct.vals vs act)
  | _ :: _, (.arg i, act) => (vs.get i, SimpAct.vals vs act)
end

theorem vals_get : {sig : List Ty} → (as : Tup (Arg Val) sig) → {u : Ty} → (i : Member u sig) →
    (vals as).get i = (as.get i).val
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, bs), _, .there i => vals_get bs i

theorem ArgRel.fout_val {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → a₁.fout.val = a₂.val | .var h => (hG _ h).1 | .imm _ => rfl

theorem ArgRel.fkey_ev {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → a₁.fkey.fev ρ = a₂.val | .var h => (hG _ h).2.1 | .imm _ => rfl

theorem TRel.fout_vals {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {ts : List Ty} {as₁ : Tup (Arg (FVal Val)) ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as₁ as₂) : vals (tupMapArg (fun _ => Arg.fout) as₁) = vals as₂ :=
  TRel.tupMapArg_vals (fun _ => Arg.fout) (fun ha => ha.fout_val hG) h

theorem OpRel.fout_wp {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {rs : List Ty} {op₁ : Op (FVal Val) rs} {op₂ : Op Val rs}
    (ho : OpRel G op₁ op₂) {P : Tup Val rs → Prop} (hw : op₂.wp P) :
    (⟨op₁.code, tupMapArg (fun _ => Arg.fout) op₁.args⟩ : Op Val rs).wp P := by
  cases ho with | mk _ hargs => simpa only [Op.wp, TRel.fout_vals hG hargs] using hw

theorem ArgRel.fkey_FLt {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → a₁.fkey.FLt b | .var h => (hG _ h).2.2.1 | .imm _ => trivial

theorem ArgRel.fext_good {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → ExtDefGood ρ b a₁.fext a₂.val
  | .var h => (hG _ h).2.2.2.1 | .imm _ => ExtDefGood.none

theorem ArgRel.finv_good {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → UnInvOptGood ρ b a₁.finv a₂.val
  | .var h => (hG _ h).2.2.2.2.1 | .imm _ => trivial

theorem ArgRel.fidiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → IdiomDefGood ρ b a₁.fidiom a₂.val
  | .var h => (hG _ h).2.2.2.2.2 | .imm _ => IdiomDefGood.none

theorem ArgRel.argKeyGood {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) : ArgKeyGood ρ b a₁.fout a₁.fkey :=
  ⟨(ha.fkey_ev hG).trans (ha.fout_val hG).symm, ha.fkey_FLt hG⟩

private theorem ArgRel.fpair_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → FValGood ρ b a₁.fpair a₂.val
  | .var h => hG _ h | .imm _ => ⟨rfl, rfl, trivial, ExtDefGood.none, trivial, IdiomDefGood.none⟩

@[expose] public section
def applySimpActRhs {sig : List Ty} {W : Ty → Type}
    (fImm : ∀ {t : Ty}, Val t → W t) (fArg : ∀ {t : Ty}, Member t sig → W t) :
    {rs : List Ty} → SimpAct sig rs → Tup W rs
  | [], () => ()
  | _ :: _, (.imm c, act) => (fImm c, applySimpActRhs fImm fArg act)
  | _ :: _, (.arg i, act) => (fArg i, applySimpActRhs fImm fArg act)
end

theorem CtxPred.apply_simpAct {V₁ W : Ty → Type}
    {R : (t : Ty) → FVal V₁ t → W t → Prop} {G : Ctx (FVal V₁) W} (hG : CtxPred R G)
    {sig : List Ty} {as₁ : Tup (Arg (FVal V₁)) sig}
    (fImm : ∀ {t : Ty}, Val t → W t) (fArg : ∀ {t : Ty}, Member t sig → W t)
    (hImm : ∀ {t : Ty} (c : Val t), R t (fimm c) (fImm c))
    (hArg : ∀ {t : Ty} (i : Member t sig), R t (as₁.get i).fpair (fArg i)) :
    {rs : List Ty} → (act : SimpAct sig rs) →
    CtxPred R (Tup.zip (act.apply as₁) (applySimpActRhs fImm fArg act) ++ G)
  | [], () => hG
  | _ :: _, (.imm c, act) =>
    CtxPred.cons (hImm c) (CtxPred.apply_simpAct hG fImm fArg hImm hArg act)
  | _ :: _, (.arg i, act) =>
    CtxPred.cons (hArg i) (CtxPred.apply_simpAct hG fImm fArg hImm hArg act)

private theorem applySimpActRhs_vals {sig : List Ty} (vs : Tup Val sig) :
    {rs : List Ty} → (act : SimpAct sig rs) →
    applySimpActRhs (fun c => c) (fun i => vs.get i) act = SimpAct.vals vs act
  | [], () => rfl
  | _ :: _, (.imm _, act) => congrArg (_, ·) (applySimpActRhs_vals vs act)
  | _ :: _, (.arg _, act) => congrArg (_, ·) (applySimpActRhs_vals vs act)

theorem FGood.apply_simpAct {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {sig : List Ty} {as₁ : Tup (Arg (FVal Val)) sig}
    {as₂ : Tup (Arg Val) sig} (has : TRel (ArgRel G) as₁ as₂) :
    {rs : List Ty} → (act : SimpAct sig rs) →
    FGood ρ b (Tup.zip (act.apply as₁) (SimpAct.vals (vals as₂) act) ++ G) := by
  intro rs act; rw [← applySimpActRhs_vals (vals as₂) act]
  exact CtxPred.apply_simpAct hG (fun c => c) (fun i => (vals as₂).get i)
    (fun _ => ⟨rfl, rfl, trivial, ExtDefGood.none, trivial, IdiomDefGood.none⟩)
    (fun i => by rw [vals_get]; exact (TRel.get i has).fpair_good hG) act

theorem ArgRel.isZero {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) (hz : isZeroArg? a₁.fout = true) : a₂.val = zeroVal t :=
  (ha.fout_val hG).symm.trans (isZeroArg?_eq hz)

theorem ArgRel.isOnes {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) (ho : isOnesArg? a₁.fout = true) : a₂.val = onesVal t :=
  (ha.fout_val hG).symm.trans (isOnesArg?_eq ho)

theorem ArgRel.isOne {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) (ho : isOneArg? a₁.fout = true) : a₂.val = oneVal t :=
  (ha.fout_val hG).symm.trans (isOneArg?_eq ho)

theorem ArgRel.fout_imm?_val {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) {c : Val t} (hc : a₁.fout.imm? = some c) : a₂.val = c :=
  (ha.fout_val hG).symm.trans (imm?_eq_some_val hc)

theorem ArgRel.fkey_beq_val {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ b₁ : Arg (FVal Val) t} {a₂ b₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂) (heq : (a₁.fkey == b₁.fkey) = true) :
    a₂.val = b₂.val :=
  (ha.fkey_ev hG).symm.trans
    ((eq_of_beq (α := FKey t) heq ▸ rfl : a₁.fkey.fev ρ = b₁.fkey.fev ρ).trans (hb.fkey_ev hG))

private theorem SimpAct.vals_simpImms {sig : List Ty} (vs : Tup Val sig) :
    {rs : List Ty} → (res : Tup Val rs) → SimpAct.vals vs (simpImms (sig := sig) res) = res
  | [], () => rfl
  | _ :: _, (_, res) => congrArg (_, ·) (SimpAct.vals_simpImms vs res)

/-! ## `BinOpLaw` dispatchers and `OpRel.simpAct_sound` -/

private theorem simpAct_shift_zero {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ b₁ : Arg (FVal Val) t} {a₂ b₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂)
    (f : ∀ {n}, BitVec n → BitVec n → BitVec n)
    (hf : ∀ {n} (x : BitVec n), f x 0#n = x) (hf0 : ∀ {n} (y : BitVec n), f 0#n y = 0#n)
    {act : SimpAct [t, t] [t]}
    (hact : (if t.hasFloat then none
      else if isZeroArg? b₁.fout then some (.arg .here, ())
      else if isZeroArg? a₁.fout then some (.imm (zeroVal t), ()) else none) = some act)
    {P : Tup Val [t] → Prop}
    (hw : P (lift2 f (fun x _ => x) t a₂.val b₂.val, ())) :
    P (SimpAct.vals (vals (a₂, b₂, ())) act) := by
  split at hact; · cases hact
  · next hnf =>
    have hnf0 : t.hasFloat = false := Bool.eq_false_iff.mpr hnf
    split at hact
    · cases hact; next hbz =>
      have hsh := lift2_law false f (fun x _ => x) (fun _ x => x) (fun t _ => zeroVal t)
        (fun _ x => x) t (fun _ => hnf0) a₂.val (fun x => hf x) (hbool := fun _ => rfl)
      simpa [SimpAct.vals, Tup.get, vals, hb.isZero hG hbz, hsh] using hw
    · split at hact
      · cases hact; next haz =>
        have hsh := lift2_law false f (fun x _ => x) (fun t _ => zeroVal t) (fun _ x => x)
          (fun t _ => zeroVal t) t (fun _ => hnf0) b₂.val (fun y => hf0 y) (hbool := fun _ => rfl)
        simpa [SimpAct.vals, vals, ha.isZero hG haz, hsh] using hw
      · cases hact

private theorem simpAct_bin_zero_add {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {t : Ty} {a₁ b₁ : Arg (FVal Val) t} {a₂ b₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂) (fbv : ∀ {n}, BitVec n → BitVec n → BitVec n)
    (fbool : Bool → Bool → Bool) (allowFlt : Bool) (hnf : allowFlt = false → t.hasFloat = false)
    {act : SimpAct [t, t] [t]}
    (hact : (if isZeroArg? b₁.fout then some (.arg .here, ())
      else if isZeroArg? a₁.fout then some (.arg (.there .here), ()) else none) = some act)
    {P : Tup Val [t] → Prop} (hw : P (lift2 fbv fbool t a₂.val b₂.val, ()))
    (hbvr : ∀ {n} (x : BitVec n), fbv x 0#n = x := by intro; simp)
    (hbvl : ∀ {n} (x : BitVec n), fbv 0#n x = x := by intro; simp)
    (hboolr : ∀ x, fbool x false = x := by intro x; cases x <;> rfl)
    (hbooll : ∀ x, fbool false x = x := by intro x; cases x <;> rfl)
    (hfltr : ∀ {f : Fmt} (x : BitVec f.width), allowFlt = true → fbv x 0#f.width = x := by
      intro _ _ h; cases h)
    (hfltl : ∀ {f : Fmt} (x : BitVec f.width), allowFlt = true → fbv 0#f.width x = x := by
      intro _ _ h; cases h) :
    P (SimpAct.vals (vals (a₂, b₂, ())) act) := by
  split at hact
  · cases hact; next hbz =>
    have h := lift2_law allowFlt fbv fbool (fun _ x => x) (fun t _ => zeroVal t) (fun _ x => x)
      t hnf a₂.val (by intros; exact hbvr _) hfltr hboolr
    simpa [SimpAct.vals, Tup.get, vals, hb.isZero hG hbz, h] using hw
  · split at hact
    · cases hact; next haz =>
      have h := lift2_law allowFlt fbv fbool (fun t _ => zeroVal t) (fun _ x => x) (fun _ x => x)
        t hnf b₂.val (by intros; exact hbvl _) hfltl hbooll
      simpa [SimpAct.vals, Tup.get, vals, ha.isZero hG haz, h] using hw
    · cases hact

private theorem simpAct_ann_id {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {t : Ty} {a₁ b₁ : Arg (FVal Val) t} {a₂ b₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂)
    (fbv : ∀ {n}, BitVec n → BitVec n → BitVec n) (fbool : Bool → Bool → Bool)
    (allowFlt hasIdem : Bool) (hnf : allowFlt = false → t.hasFloat = false)
    (pArg qArg : Arg Val t → Bool) (kVal qVal : (u : Ty) → Val u)
    (hpEq : ∀ {a : Arg Val t}, pArg a = true → a.val = kVal t)
    (hqEq : ∀ {a : Arg Val t}, qArg a = true → a.val = qVal t) {act : SimpAct [t, t] [t]}
    (hact : (if pArg a₁.fout || pArg b₁.fout then some (.imm (kVal t), ())
      else if qArg b₁.fout then some (.arg .here, ())
      else if qArg a₁.fout then some (.arg (.there .here), ())
      else if hasIdem && (a₁.fkey == b₁.fkey) then some (.arg .here, ()) else none) = some act)
    {P : Tup Val [t] → Prop} (hw : P (lift2 fbv fbool t a₂.val b₂.val, ()))
    (hbv_pl : ∀ {n} (x : BitVec n), fbv (kVal (.bits n)) x = kVal (.bits n) := by
      intros; simp [zeroVal, oneVal, onesVal])
    (hbv_pr : ∀ {n} (x : BitVec n), fbv x (kVal (.bits n)) = kVal (.bits n) := by
      intros; simp [zeroVal, oneVal, onesVal])
    (hbv_qr : ∀ {n} (x : BitVec n), fbv x (qVal (.bits n)) = x := by
      intros; simp [zeroVal, oneVal, onesVal])
    (hbv_ql : ∀ {n} (x : BitVec n), fbv (qVal (.bits n)) x = x := by
      intros; simp [zeroVal, oneVal, onesVal])
    (hbv_id : ∀ {n} (x : BitVec n), hasIdem = true → fbv x x = x := by intro _ _ h; cases h)
    (hflt_pl : ∀ {f : Fmt} (x : BitVec f.width), allowFlt = true →
      fbv (kVal (.float f)) x = kVal (.float f) := by intro _ _ h; cases h)
    (hflt_pr : ∀ {f : Fmt} (x : BitVec f.width), allowFlt = true →
      fbv x (kVal (.float f)) = kVal (.float f) := by intro _ _ h; cases h)
    (hflt_qr : ∀ {f : Fmt} (x : BitVec f.width), allowFlt = true →
      fbv x (qVal (.float f)) = x := by intro _ _ h; cases h)
    (hflt_ql : ∀ {f : Fmt} (x : BitVec f.width), allowFlt = true →
      fbv (qVal (.float f)) x = x := by intro _ _ h; cases h)
    (hflt_id : ∀ {f : Fmt} (x : BitVec f.width), allowFlt = true →
      fbv x x = x := by intro _ _ h; cases h)
    (hbool_pl : ∀ x, fbool (kVal .bool) x = kVal .bool := by intro x; cases x <;> rfl)
    (hbool_pr : ∀ x, fbool x (kVal .bool) = kVal .bool := by intro x; cases x <;> rfl)
    (hbool_qr : ∀ x, fbool x (qVal .bool) = x := by intro x; cases x <;> rfl)
    (hbool_ql : ∀ x, fbool (qVal .bool) x = x := by intro x; cases x <;> rfl)
    (hbool_id : ∀ x, hasIdem = true → fbool x x = x := by intro _ h; cases h)
    (hk : ∀ s u, kVal (.pair s u) = (kVal s, kVal u) := by intros; rfl)
    (hq : ∀ s u, qVal (.pair s u) = (qVal s, qVal u) := by intros; rfl) :
    P (SimpAct.vals (vals (a₂, b₂, ())) act) := by
  split at hact
  · rename_i hor; cases hact
    rcases Bool.or_eq_true_iff.1 hor with haz | hbz
    · have h := lift2_law allowFlt fbv fbool (fun t _ => kVal t) (fun _ y => y)
        (fun t _ => kVal t) t hnf b₂.val hbv_pl hflt_pl hbool_pl
        (fun s u _ _ => hk s u) (fun _ _ _ _ => rfl) (fun s u _ _ => hk s u)
      simpa [SimpAct.vals, vals, (ha.fout_val hG).symm.trans (hpEq haz), h] using hw
    · have h := lift2_law allowFlt fbv fbool (fun _ y => y) (fun t _ => kVal t)
        (fun t _ => kVal t) t hnf a₂.val hbv_pr hflt_pr hbool_pr
        (fun _ _ _ _ => rfl) (fun s u _ _ => hk s u) (fun s u _ _ => hk s u)
      simpa [SimpAct.vals, vals, (hb.fout_val hG).symm.trans (hpEq hbz), h] using hw
  · split at hact
    · cases hact; next hbo =>
      have h := lift2_law allowFlt fbv fbool (fun _ y => y) (fun t _ => qVal t)
        (fun _ y => y) t hnf a₂.val hbv_qr hflt_qr hbool_qr
        (fun _ _ _ _ => rfl) (fun s u _ _ => hq s u) (fun _ _ _ _ => rfl)
      simpa [SimpAct.vals, Tup.get, vals, (hb.fout_val hG).symm.trans (hqEq hbo), h] using hw
    · split at hact
      · cases hact; next hao =>
        have h := lift2_law allowFlt fbv fbool (fun t _ => qVal t) (fun _ y => y)
          (fun _ y => y) t hnf b₂.val hbv_ql hflt_ql hbool_ql
          (fun s u _ _ => hq s u) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        simpa [SimpAct.vals, Tup.get, vals, (ha.fout_val hG).symm.trans (hqEq hao), h] using hw
      · split at hact
        · rename_i hid; cases hact; simp only [Bool.and_eq_true] at hid
          have h := lift2_law allowFlt fbv fbool (fun _ y => y) (fun _ y => y)
            (fun _ y => y) t hnf b₂.val (fun x => hbv_id x hid.1) hflt_id
            (fun x => hbool_id x hid.1)
          simpa [SimpAct.vals, Tup.get, vals, ha.fkey_beq_val hG hb hid.2, h] using hw
        · cases hact

private theorem simpAct_mulw_zero {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {act : SimpAct [.bits n, .bits n] [.bits n, .bits n]}
    (hact : (if isZeroArg? a₁.fout || isZeroArg? b₁.fout then some (.imm 0#n, .imm 0#n, ())
      else none) = some act)
    (hi : BitVec n → BitVec n → BitVec n) (hhi0l : ∀ y, hi 0#n y = 0#n)
    (hhi0r : ∀ x, hi x 0#n = 0#n) {P : Tup Val [.bits n, .bits n] → Prop}
    (hw : P (a₂.val * b₂.val, hi a₂.val b₂.val, ())) :
    P (SimpAct.vals (vals (a₂, b₂, ())) act) := by
  split at hact
  · rename_i hor; cases hact; rcases Bool.or_eq_true_iff.1 hor with haz | hbz
    · simpa [SimpAct.vals, vals, ha.isZero hG haz, zeroVal, hhi0l] using hw
    · simpa [SimpAct.vals, vals, hb.isZero hG hbz, zeroVal, hhi0r] using hw
  · cases hact

private theorem simpAct_div_one {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n k : Nat} {b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (hb : ArgRel G (.bits n) b₁ b₂) {act : SimpAct [.bits n, .bits n] [.bits n]}
    {res : SimpElem (.bits n) [.bits n, .bits n]}
    (hact : (if k < n && (b₁.fout.imm? == some 1#n) then some (res, ()) else none) = some act)
    (op : BitVec n → BitVec n → BitVec n)
    (hop : k < n →
      (op a₂.val 1#n, ()) = SimpAct.vals (rs := [.bits n]) (vals (a₂, b₂, ())) (res, ()))
    {P : Tup Val [.bits n] → Prop} (hw : P (op a₂.val b₂.val, ())) :
    P (SimpAct.vals (vals (a₂, b₂, ())) act) := by
  split at hact
  · rename_i hc; cases hact; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rw [hb.fout_imm?_val hG hc.2, hop hc.1] at hw; exact hw
  · cases hact

private theorem simpAct_div0 {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n k : Nat} {b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (hb : ArgRel G (.bits n) b₁ b₂) {act : SimpAct [.bits n, .bits n] [.bits n]}
    (hact : (if b₁.fout.imm? == some 0#n then some (.imm 0#n, ())
      else if k < n && (b₁.fout.imm? == some 1#n) then some (.arg .here, ()) else none) = some act)
    (op : BitVec n → BitVec n → BitVec n) (hop1 : k < n → op a₂.val 1#n = a₂.val)
    {P : Tup Val [.bits n] → Prop} (hw : P (if b₂.val = 0 then 0 else op a₂.val b₂.val, ())) :
    P (SimpAct.vals (vals (a₂, b₂, ())) act) := by
  split at hact
  · rename_i hbz; cases hact
    simpa [SimpAct.vals, Tup.get, vals, hb.fout_imm?_val hG (eq_of_beq hbz)] using hw
  · exact simpAct_div_one hG hb hact (fun x y => if y = 0 then 0 else op x y)
      (fun hk => by
        have hne : (1#n : BitVec n) ≠ 0 := by simpa using one_ne_zero_of_pos (by omega)
        simp only [hne, ↓reduceIte, hop1 hk, SimpAct.vals, Tup.get, vals]) hw

private def NarrowCmpOk (ρ : FEnv) {n : Nat} (o : CmpOp)
    (a₂ b₂ : Arg Val (.bits n)) (nc : NarrowCmp Val) : Prop :=
  nc.op.evalBits nc.lhs.val nc.rhs.val = o.evalBits a₂.val b₂.val ∧
  nc.lhsKey.fev ρ = nc.lhs.val ∧ nc.rhsKey.fev ρ = nc.rhs.val ∧ nc.op.isRefl = o.isRefl

private theorem narrowCmpCore_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} (o : CmpOp) {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    NarrowCmpOk ρ o a₂ b₂ (narrowCmpCore o n a₁ b₁) := by
  have hbase : NarrowCmpOk ρ o a₂ b₂ ⟨n, o, a₁.fout, b₁.fout, a₁.fkey, b₁.fkey⟩ := by
    dsimp only [NarrowCmpOk]
    rw [ha.fout_val hG, hb.fout_val hG, ha.fkey_ev hG, hb.fkey_ev hG]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hea := ha.fext_good hG; have heb := hb.fext_good hG
  dsimp only [narrowCmpCore]
  cases hfa : a₁.fext with
  | none => exact hbase
  | some ea =>
    rw [hfa] at hea; rcases ea with ⟨ka, ma, hposa, hlta, sxa, ska⟩
    have hae : a₂.val = ka.eval n sxa.val := hea.eval_eq
    cases himmb : b₁.fout.imm? with
    | some c =>
      have hbc := hb.fout_imm?_val hG himmb
      cases ka <;> (dsimp only; split)
      · rename_i hfit
        have hceq : ExtKind.eval .sext n (c.setWidth ma) = c := by
          simpa [ExtKind.eval_sext] using eq_of_beq hfit
        refine ⟨?_, hea.2.1, rfl, ExtKind.cmpOp_isRefl .sext o⟩
        have hc := ExtKind.cmpOp_evalBits hlta .sext o sxa.val (c.setWidth ma)
        simp only [hceq, ExtKind.cmpOp_sext] at hc
        simp only [Arg.val_imm]; rw [hae, hbc, ← hc]
      · exact hbase
      · rename_i hfit
        have hceq : ExtKind.eval .zext n (c.setWidth ma) = c := by
          simpa [ExtKind.eval_zext] using eq_of_beq hfit
        refine ⟨?_, hea.2.1, rfl, ExtKind.cmpOp_isRefl .zext o⟩
        have hc := ExtKind.cmpOp_evalBits hlta .zext o sxa.val (c.setWidth ma)
        simp only [hceq, ExtKind.cmpOp_zext] at hc
        simp only [Arg.val_imm]; rw [hae, hbc, ← hc]
      · exact hbase
    | none =>
      cases hfb : b₁.fext with
      | none => exact hbase
      | some eb =>
        rw [hfb] at heb; rcases eb with ⟨kb, mb, hposb, hltb, syb, skb⟩
        have hbe : b₂.val = kb.eval n syb.val := heb.eval_eq
        dsimp only
        cases ka <;> cases kb <;> dsimp only
        · split
          · rename_i hm; subst hm
            refine ⟨?_, hea.2.1, heb.2.1, ExtKind.cmpOp_isRefl .sext o⟩
            rw [hae, hbe, ← ExtKind.cmpOp_evalBits hlta .sext o, ExtKind.cmpOp_sext]
          · exact hbase
        · exact hbase
        · exact hbase
        · split
          · rename_i hm; subst hm
            refine ⟨?_, hea.2.1, heb.2.1, ExtKind.cmpOp_isRefl .zext o⟩
            rw [hae, hbe, ← ExtKind.cmpOp_evalBits hlta .zext o]; rfl
          · exact hbase

theorem narrowCmp_sound {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {n : Nat} (o : CmpOp)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    let nc := narrowCmp o n a₁ b₁
    nc.op.evalBits nc.lhs.val nc.rhs.val = o.evalBits a₂.val b₂.val ∧
    nc.lhsKey.fev ρ = nc.lhs.val ∧ nc.rhsKey.fev ρ = nc.rhs.val ∧ nc.op.isRefl = o.isRefl := by
  dsimp only [narrowCmp]; cases a₁.fout.imm? <;> cases b₁.fout.imm?
  · exact narrowCmpCore_sound hG o ha hb
  · exact narrowCmpCore_sound hG o ha hb
  · obtain ⟨hev, hlk, hrk, hrefl⟩ := narrowCmpCore_sound hG o.swap hb ha
    exact ⟨hev.trans (CmpOp.swap_evalBits o a₂.val b₂.val), hlk, hrk,
      hrefl.trans (CmpOp.isRefl_swap o)⟩
  · exact narrowCmpCore_sound hG o ha hb

theorem OpRel.simpAct_sound {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {sig rs : List Ty} {code : OpCode sig rs}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) {act : SimpAct sig rs}
    (hact : ({ code := code, args := args₁ } : Op (FVal Val) rs).simpAct = some act)
    {P : Tup Val rs → Prop} (hw : code.wp (vals args₂) P) :
    P (SimpAct.vals (vals args₂) act) ∧
      FGood ρ b (Tup.zip (act.apply args₁) (SimpAct.vals (vals args₂) act) ++ G) := by
  refine ⟨?_, FGood.apply_simpAct hG hargs act⟩
  delta Op.simpAct at hact; dsimp only at hact
  have hite_t : ∀ {α : Type} (x y : α), (if true = true then x else y) = x := fun _ _ => rfl
  have hite_f : ∀ {α : Type} (x y : α), (if false = true then x else y) = y := fun _ _ => rfl
  cases heff : code.isEffectful with
  | true => rw [heff, hite_t] at hact; cases hact
  | false =>
  rw [heff, hite_f] at hact
  cases hconst : (tupImms? (tupMapArg (fun _ => Arg.fout) args₁)).bind code.eval? with
  | some res =>
    rw [hconst] at hact; cases hact; simp only [Option.bind_eq_some_iff] at hconst
    rcases hconst with ⟨cs, hcs, hev⟩
    have hvals : vals args₂ = cs := (TRel.fout_vals hG hargs).symm.trans (tupImms?_vals hcs)
    rw [SimpAct.vals_simpImms]
    exact code.eval?_sound (vals args₂) P (by rw [hvals]; exact hev) hw
  | none =>
    rw [hconst] at hact; dsimp only at hact
    cases code with
    | copy _ => rcases hargs with _ | ⟨_, ⟨⟩⟩; cases hact; exact hw
    | neg t =>
      cases t with | bool => rcases hargs with _ | ⟨_, ⟨⟩⟩; cases hact; exact hw | _ => cases hact
    | add t =>
      rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      split at hact; · cases hact
      · next hnf =>
        have hf0 : t.hasFloat = false := Bool.eq_false_iff.mpr hnf
        exact simpAct_bin_zero_add hG ha hb (· + ·) (· ^^ ·) false (fun _ => hf0) hact
          (by simpa [OpCode.wp_add, hf0, vals] using hw)
    | sub t =>
      rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      split at hact; · cases hact
      · next hnf =>
        have hf0 : t.hasFloat = false := Bool.eq_false_iff.mpr hnf
        split at hact
        · cases hact; next heq =>
          have h := lift2_law false (· - ·) (· ^^ ·) (fun _ x => x) (fun _ x => x)
            (fun t _ => zeroVal t) t (fun _ => hf0) b₂.val
          simpa [SimpAct.vals, OpCode.wp_sub, hf0, vals, ha.fkey_beq_val hG hb heq, h] using hw
        · split at hact
          · cases hact; next hbz =>
            have h := lift2_law false (· - ·) (· ^^ ·) (fun _ x => x) (fun t _ => zeroVal t)
              (fun _ x => x) t (fun _ => hf0) a₂.val
            simpa [SimpAct.vals, Tup.get, OpCode.wp_sub, hf0, vals, hb.isZero hG hbz, h] using hw
          · cases hact
    | mul t =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩; dsimp only at hact
      split at hact; · cases hact
      · next hnf =>
        have hf0 : t.hasFloat = false := Bool.eq_false_iff.mpr hnf
        have hact' : (if isZeroArg? a₁.fout || isZeroArg? b₁.fout then some (.imm (zeroVal t), ())
          else if isOneArg? b₁.fout then some (.arg .here, ())
          else if isOneArg? a₁.fout then some (.arg (.there .here), ())
          else if false && (a₁.fkey == b₁.fkey) then some (.arg .here, ()) else none) = some act :=
          by simpa using hact
        exact simpAct_ann_id hG ha hb (· * ·) (· && ·) false false (fun _ => hf0)
          isZeroArg? isOneArg? zeroVal oneVal isZeroArg?_eq isOneArg?_eq hact'
          (by simpa [OpCode.wp_mul, hf0, vals] using hw)
    | and t =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩; dsimp only at hact
      have hact' : (if isZeroArg? a₁.fout || isZeroArg? b₁.fout then some (.imm (zeroVal t), ())
        else if isOnesArg? b₁.fout then some (.arg .here, ())
        else if isOnesArg? a₁.fout then some (.arg (.there .here), ())
        else if true && (a₁.fkey == b₁.fkey) then some (.arg .here, ()) else none) = some act :=
        by simpa using hact
      exact simpAct_ann_id hG ha hb (· &&& ·) (· && ·) true true (fun h => by cases h)
        isZeroArg? isOnesArg? zeroVal onesVal isZeroArg?_eq isOnesArg?_eq hact'
        (by simpa [OpCode.wp_and, vals] using hw)
        (hbv_id := fun _ _ => by simp) (hflt_pl := fun _ _ => by simp [zeroVal])
        (hflt_pr := fun _ _ => by simp [zeroVal]) (hflt_qr := fun _ _ => by simp [onesVal])
        (hflt_ql := fun _ _ => by simp [onesVal]) (hflt_id := fun _ _ => by simp)
        (hbool_id := fun _ _ => Bool.and_self _)
    | or t =>
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩; dsimp only at hact
      have hact' : (if isOnesArg? a₁.fout || isOnesArg? b₁.fout then some (.imm (onesVal t), ())
        else if isZeroArg? b₁.fout then some (.arg .here, ())
        else if isZeroArg? a₁.fout then some (.arg (.there .here), ())
        else if true && (a₁.fkey == b₁.fkey) then some (.arg .here, ()) else none) = some act :=
        by simpa using hact
      exact simpAct_ann_id hG ha hb (· ||| ·) (· || ·) true true (fun h => by cases h)
        isOnesArg? isZeroArg? onesVal zeroVal isOnesArg?_eq isZeroArg?_eq hact'
        (by simpa [OpCode.wp_or, vals] using hw)
        (hbv_id := fun _ _ => by simp) (hflt_pl := fun _ _ => by simp [onesVal])
        (hflt_pr := fun _ _ => by simp [onesVal]) (hflt_qr := fun _ _ => by simp [zeroVal])
        (hflt_ql := fun _ _ => by simp [zeroVal]) (hflt_id := fun _ _ => by simp)
        (hbool_id := fun _ _ => Bool.or_self _)
    | xor t =>
      rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩; rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      split at hact
      · cases hact; next heq =>
        have h := lift2_law true (· ^^^ ·) (· ^^ ·) (fun _ x => x) (fun _ x => x)
          (fun t _ => zeroVal t) t (fun h => by cases h) b₂.val
          (hflt := fun _ _ => by simp [zeroVal])
        simpa [SimpAct.vals, OpCode.wp_xor, vals, ha.fkey_beq_val hG hb heq, h] using hw
      · exact simpAct_bin_zero_add hG ha hb (· ^^^ ·) (· ^^ ·) true (fun h => by cases h) hact
          (by simpa [OpCode.wp_xor, vals] using hw)
          (hfltr := fun _ _ => by simp) (hfltl := fun _ _ => by simp)
    | ternlog t imm =>
      rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, ⟨⟩⟩⟩⟩; dsimp only at hact
      have hw' : P (lift3 (fun x y z => ternaryLogic x y z imm)
          (fun x y z => ternaryLogicBool x y z imm) t a₂.val b₂.val c₂.val, ()) := by
        simpa [OpCode.wp_ternlog, vals] using hw
      split at hact
      · next h =>
        cases hact
        have he := ternlog_simp_eq imm 0#8 h (fun t _ _ _ => zeroVal t) t a₂.val b₂.val c₂.val
        simpa [SimpAct.vals, he] using hw'
      · split at hact
        · next h =>
          cases hact
          have he := ternlog_simp_eq imm 0xff#8 h (fun t _ _ _ => onesVal t) t a₂.val b₂.val c₂.val
          simpa [SimpAct.vals, he] using hw'
        · split at hact
          · next h =>
            cases hact
            have he := ternlog_simp_eq imm 0xf0#8 h (fun _ a _ _ => a) t a₂.val b₂.val c₂.val
            simpa [SimpAct.vals, Tup.get, vals, he] using hw'
          · split at hact
            · next h =>
              cases hact
              have he := ternlog_simp_eq imm 0xcc#8 h (fun _ _ b _ => b) t a₂.val b₂.val c₂.val
              simpa [SimpAct.vals, Tup.get, vals, he] using hw'
            · split at hact
              · next h =>
                cases hact
                have he := ternlog_simp_eq imm 0xaa#8 h (fun _ _ _ c => c) t a₂.val b₂.val c₂.val
                simpa [SimpAct.vals, Tup.get, vals, he] using hw'
              · cases hact
    | shl _ =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_shift_zero hG ha hb (fun {n} x y => x <<< (y.toNat % n))
        (fun x => by simp) (fun y => by simp) hact (by simpa [OpCode.wp_shl, vals] using hw)
    | lshr _ =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_shift_zero hG ha hb (fun {n} x y => x >>> (y.toNat % n))
        (fun x => by simp) (fun y => by simp) hact (by simpa [OpCode.wp_lshr, vals] using hw)
    | ashr _ =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_shift_zero hG ha hb (fun {n} x y => x.sshiftRight (y.toNat % n))
        (fun x => by simp) (fun y => by simp [BitVec.zero_sshiftRight])
        hact (by simpa [OpCode.wp_ashr, vals] using hw)
    | rotl _ =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_shift_zero hG ha hb (fun {n} x y => x.rotateLeft (y.toNat % n))
        (fun x => by ext i _; simp [BitVec.rotateLeft, BitVec.rotateLeftAux])
        (fun y => by ext i _; simp [BitVec.rotateLeft, BitVec.rotateLeftAux])
        hact (by simpa [OpCode.wp_rotl, vals] using hw)
    | rotr _ =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_shift_zero hG ha hb (fun {n} x y => x.rotateRight (y.toNat % n))
        (fun x => by ext i _; simp [BitVec.rotateRight, BitVec.rotateRightAux])
        (fun y => by ext i _; simp [BitVec.rotateRight, BitVec.rotateRightAux])
        hact (by simpa [OpCode.wp_rotr, vals] using hw)
    | cmp o t _ h =>
      subst h; rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _⟩⟩
      cases t with
      | bits n =>
        obtain ⟨hev, hlk, hrk, hrefl⟩ := narrowCmp_sound hG o ha hb
        dsimp only at hact hev hlk hrk hrefl
        split at hact
        · next heq =>
          cases hact
          have hveq : (narrowCmp o n a₁ b₁).lhs.val = (narrowCmp o n a₁ b₁).rhs.val :=
            hlk.symm.trans ((congrArg (FKey.fev ρ) (eq_of_beq heq)).trans hrk)
          simp only [SimpAct.vals, OpCode.wp_cmp, liftCmp, vals, cast_eq] at hw ⊢
          rw [← hev, hveq, cmpOp_evalBits_self, hrefl] at hw; exact hw
        · cases hbd : (narrowCmp o n a₁ b₁).rhs.imm?.bind
              (cmpImmBound? (narrowCmp o n a₁ b₁).op (narrowCmp o n a₁ b₁).w) with
          | none => rw [hbd] at hact; cases hact
          | some res =>
            rw [hbd] at hact; cases hact; simp only [Option.bind_eq_some_iff] at hbd
            rcases hbd with ⟨c, hc, hres⟩
            simp only [SimpAct.vals, OpCode.wp_cmp, liftCmp, vals, cast_eq] at hw ⊢
            rw [← hev, imm?_eq_some_val hc, cmpImmBound?_sound _ _ _ hres] at hw; exact hw
      | float _ => simp [Ty.hasFloat] at hact
      | bool =>
        change (if (!Ty.bool.hasFloat && a₁.fkey == b₁.fkey) = true then
            some (.imm (cast (congrArg Val (rfl : Ty.bool.mask = Ty.bool.mask))
              (splatMaskVal .bool o.isRefl)), ())
          else none) = some act at hact
        dsimp only [Ty.hasFloat, Bool.not_false, Bool.true_and] at hact; split at hact
        · next heq =>
          cases hact
          simpa [SimpAct.vals, Tup.get, OpCode.wp_cmp, liftCmp, splatMaskVal, vals,
            ha.fkey_beq_val hG hb heq, cmpOp_evalBool_self] using hw
        · cases hact
      | pair u v =>
        change (if (!(Ty.pair u v).hasFloat && a₁.fkey == b₁.fkey) = true then
            some (.imm (cast (congrArg Val (rfl : (Ty.pair u v).mask = (Ty.pair u v).mask))
              (splatMaskVal (.pair u v) o.isRefl)), ())
          else none) = some act at hact
        split at hact
        · next hcond =>
          cases hact; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          simpa [SimpAct.vals, Tup.get, OpCode.wp_cmp, hcond.1, vals,
            ha.fkey_beq_val hG hb hcond.2, liftCmp_self _ _ _ hcond.1] using hw
        · cases hact
    | select t =>
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩; dsimp only at hact
      cases hci : c₁.fout.imm? with
      | some b =>
        rw [hci] at hact; have hcv := hc.fout_imm?_val hG hci
        cases b <;> cases hact <;>
          simpa [SimpAct.vals, Tup.get, OpCode.wp_select, vals, hcv] using hw
      | none =>
        rw [hci] at hact; dsimp only at hact; split at hact
        · next heq =>
          cases hact; simpa [SimpAct.vals, Tup.get, OpCode.wp_select, vals,
            ha.fkey_beq_val hG hb heq] using hw
        · cases t with
          | bool =>
            dsimp only at hact; split at hact
            · next htf =>
              cases hact; simp only [Bool.and_eq_true, beq_iff_eq] at htf
              simpa [SimpAct.vals, Tup.get, OpCode.wp_select, vals,
                ha.fout_imm?_val hG htf.1, hb.fout_imm?_val hG htf.2] using hw
            · cases hact
          | _ => cases hact
    | blend t _ h =>
      subst h; rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      rcases hargs with _ | ⟨hc, _ | ⟨ha, _ | ⟨hb, _⟩⟩⟩; dsimp only at hact
      cases hci : c₁.fout.imm? with
      | some mc =>
        rw [hci] at hact; dsimp only at hact; have hcv := hc.fout_imm?_val hG hci
        split at hact
        · next ht =>
          cases hact; have hm := eq_of_beq ht; simp only [cast_eq] at hm
          simpa [SimpAct.vals, Tup.get, OpCode.wp_blend, vals, hcv, hm,
            blendV_splatMask_true] using hw
        · split at hact
          · next hf =>
            cases hact; have hm := eq_of_beq hf; simp only [cast_eq] at hm
            simpa [SimpAct.vals, Tup.get, OpCode.wp_blend, vals, hcv, hm,
              blendV_splatMask_false] using hw
          · split at hact
            · next heq =>
              cases hact; simpa [SimpAct.vals, Tup.get, OpCode.wp_blend, vals,
                ha.fkey_beq_val hG hb heq, blendV_self] using hw
            · cases hact
      | none =>
        rw [hci] at hact; dsimp only at hact; split at hact
        · next heq =>
          cases hact; simpa [SimpAct.vals, Tup.get, OpCode.wp_blend, vals,
            ha.fkey_beq_val hG hb heq, blendV_self] using hw
        · cases hact
    | zext m n | trunc m n =>
      rcases hargs with _ | ⟨_, ⟨⟩⟩; dsimp only at hact; split at hact
      · next hmn =>
        subst hmn; cases hact; dsimp only [OpCode.wp] at hw
        simp only [SimpAct.vals, Tup.get, vals, cast_eq, BitVec.setWidth_eq] at hw ⊢; exact hw
      · cases hact
    | sext m n =>
      rcases hargs with _ | ⟨_, ⟨⟩⟩; dsimp only at hact; split at hact
      · next hmn =>
        subst hmn; cases hact
        simp only [SimpAct.vals, Tup.get, OpCode.wp_sext, vals, cast_eq, signExtend_self] at hw ⊢
        exact hw
      · cases hact
    | addc n =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, ⟨⟩⟩⟩⟩; dsimp only at hact
      split at hact
      · next hcf =>
        have hc0 := hc.fout_imm?_val hG (eq_of_beq hcf); split at hact
        · next hbz =>
          cases hact
          simp only [SimpAct.vals, Tup.get, OpCode.wp_addc, vals, hc0, hb.isZero hG hbz, zeroVal,
            Bool.toNat_false, BitVec.add_zero, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.add_zero] at hw ⊢
          simpa [Nat.not_le_of_lt (BitVec.isLt _)] using hw
        · split at hact
          · next haz =>
            cases hact
            simp only [SimpAct.vals, Tup.get, OpCode.wp_addc, vals, hc0, ha.isZero hG haz, zeroVal,
              Bool.toNat_false, BitVec.zero_add, BitVec.add_zero, BitVec.toNat_ofNat,
              Nat.zero_mod, Nat.zero_add, Nat.add_zero] at hw ⊢
            simpa [Nat.not_le_of_lt (BitVec.isLt _)] using hw
          · cases hact
      · cases hact
    | subb n =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, ⟨⟩⟩⟩⟩; dsimp only at hact
      split at hact
      · next hcf =>
        have hc0 := hc.fout_imm?_val hG (eq_of_beq hcf); split at hact
        · next hbz =>
          cases hact; simpa [SimpAct.vals, Tup.get, OpCode.wp_subb, vals, hc0,
            hb.isZero hG hbz, zeroVal] using hw
        · split at hact
          · next heq =>
            cases hact; simpa [SimpAct.vals, Tup.get, OpCode.wp_subb, vals, hc0,
              ha.fkey_beq_val hG hb heq] using hw
          · cases hact
      · cases hact
    | umulw n =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_mulw_zero hG ha hb hact (fun x y => BitVec.ofNat n (x.toNat * y.toNat / 2 ^ n))
        (fun _ => by simp) (fun _ => by simp) (by simpa [OpCode.wp_umulw, vals] using hw)
    | smulw n =>
      rcases hargs with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_mulw_zero hG ha hb hact
        (fun x y => (BitVec.ofInt (n + n) (x.toInt * y.toInt)).extractLsb' n n)
        (fun _ => by simp [BitVec.toInt_zero]) (fun _ => by simp [BitVec.toInt_zero])
        (by simpa [OpCode.wp_smulw, vals] using hw)
    | udiv _ =>
      rcases hargs with _ | ⟨_, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_div_one hG hb hact (· / ·)
        (fun hk => by simp [SimpAct.vals, Tup.get, vals, div_one_of_pos hk])
        (by simpa [OpCode.wp_udiv, vals] using hw.2)
    | sdiv _ =>
      rcases hargs with _ | ⟨_, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_div_one hG hb hact BitVec.sdiv
        (fun hk => by simp [SimpAct.vals, Tup.get, vals, sdiv_one_of_one_lt hk])
        (by simpa [OpCode.wp_sdiv, vals] using hw.2)
    | urem _ =>
      rcases hargs with _ | ⟨_, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_div_one hG hb hact (· % ·)
        (fun hk => by simp [SimpAct.vals, mod_one_of_pos hk])
        (by simpa [OpCode.wp_urem, vals] using hw.2)
    | srem _ =>
      rcases hargs with _ | ⟨_, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_div_one hG hb hact BitVec.srem
        (fun hk => by simp [SimpAct.vals, srem_one_of_one_lt hk])
        (by simpa [OpCode.wp_srem, vals] using hw.2)
    | udiv0 _ =>
      rcases hargs with _ | ⟨_, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_div0 hG hb hact (· / ·) (fun hn => div_one_of_pos hn _)
        (by simpa [OpCode.wp_udiv0, vals] using hw)
    | sdiv0 _ =>
      rcases hargs with _ | ⟨_, _ | ⟨hb, ⟨⟩⟩⟩; dsimp only at hact
      exact simpAct_div0 hG hb hact BitVec.sdiv (fun hn => sdiv_one_of_one_lt hn _)
        (by simpa [OpCode.wp_sdiv0, vals] using hw)
    | bitcast t u _ =>
      rcases hargs with _ | ⟨_, ⟨⟩⟩; dsimp only at hact
      cases hdec : tyDecEq t u with
      | isFalse _ => simp [hdec] at hact
      | isTrue htu =>
        subst htu; simp only [hdec, cast_eq] at hact; cases hact
        simpa [SimpAct.vals, Tup.get, OpCode.wp_bitcast, vals, ofBits_toBits] using hw
    | _ => cases hact

end LeanQbe.T
