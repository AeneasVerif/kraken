module

public import LeanQbe.T.LegalOpWpLemmas1
public import LeanQbe.T.LegalWpSimdLemmas
public import LeanQbe.T.LegalWpSimd1Lemmas

/-!
# Legalization `legalOp_wp` div/pair/SIMD/float cases (Part 3b-ii)
-/

set_option autoImplicit false

namespace LeanQbe.T

section LegalWp

private theorem legalOp_prefetch_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (h : PrefetchHint)
    {args₁ : Tup (Arg Val) [i64]} {args₂ : Tup (Arg (LVar target Val)) [i64]}
    (hargs : TRel (ArgRel G) args₁ args₂)
    {P : Tup Val [] → Prop}
    {k : Tup (LVar target Val) [] → Expr Val Cont rs} {m : Mem 64}
    (hw : (Op.mk (.prefetch h) args₁).wp P)
    (hk : ∀ (r : Tup Val []) (lr : Tup (LVar target Val) []),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target (Op.mk (.prefetch h) args₂) k) m := by
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
  dsimp only [Op.wp, vals, OpCode.wp] at hw
  dsimp only [legalOp, legalOpPrefetch]
  by_cases h64 : target.widenWidth 64 = 64
  · rw [dite_eq_left h64, wp_let]; dsimp only [Op.wp, vals, OpCode.wp]
    exact hk () () TRel.nil hw
  · rw [dite_eq_right h64]; exact hk () () TRel.nil hw

private theorem legalOp_bitcast_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (t u : Ty) (hsz : t.size = u.size)
    {args₁ : Tup (Arg Val) [t]} {args₂ : Tup (Arg (LVar target Val)) [t]}
    (hargs : TRel (ArgRel G) args₁ args₂)
    (hsupp : (target.supportsTy t && target.supportsTy u) = true)
    {P : Tup Val [u] → Prop}
    {k : Tup (LVar target Val) [u] → Expr Val Cont rs} {m : Mem 64}
    (hw : (Op.mk (.bitcast t u hsz) args₁).wp P)
    (hk : ∀ (r : Tup Val [u]) (lr : Tup (LVar target Val) [u]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target (Op.mk (.bitcast t u hsz) args₂) k) m := by
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
  dsimp only [Op.wp, vals] at hw
  rw [OpCode.wp_bitcast] at hw
  dsimp only [legalOp]
  simp only [Bool.and_eq_true] at hsupp
  by_cases heq : t = u
  · subst heq; simp only [↓reduceDIte]
    have hid : ofBits t (BitVec.cast rfl (toBits t a₁.val)) = a₁.val := ofBits_toBits t a₁.val
    rw [hid] at hw
    exact hk _ _ (TRel.cons (valsTup_legalArg target hG ha) TRel.nil) hw
  · simp only [heq, ↓reduceDIte]
    by_cases ht : isNatTy target t = true
    · refine dite_true_wp (P := fun e => wp Γ Q X e m)
        (by cases t <;> dsimp only [isNatTy] at ht <;> simpa only [Bool.and_true] using ht) ?_
      by_cases hu : isNatTy target u = true
      · refine dite_true_wp (P := fun e => wp Γ Q X e m)
          (by cases u <;> dsimp only [isNatTy] at hu <;> simpa only [Bool.and_true] using hu) ?_
        have hlt_leg : target.isLegalTy t = true := by
          cases t with | bits _ => exact (Bool.and_eq_true _ _ |>.mp ht).1 | _ => exact ht
        have hlu_leg : target.isLegalTy u = true := by
          cases u with | bits _ => exact (Bool.and_eq_true _ _ |>.mp hu).1 | _ => exact hu
        have hlt_tys : target.legalTys t = [t] := opWp_isLegalTy_legalTys hlt_leg
        have hlu_tys : target.legalTys u = [u] := opWp_isLegalTy_legalTys hlu_leg
        rw [wp_let, op1_wp_eq, OpCode.wp_bitcast]; dsimp only
        have hin := opWp_cast_isLegal_in hlt_leg hlt_tys (legalArg target a₂) a₁.val
          (valsTup_legalArg target hG ha)
        rw [hin]
        exact hk _ _ (TRel.cons (opWp_cast_isLegal_out hlu_leg hlu_tys (Arg.var _)) TRel.nil) hw
      · refine dite_false_wp (P := fun e => wp Γ Q X e m)
          (by cases u <;> dsimp only [isNatTy] at hu <;> simpa only [Bool.and_true] using hu) ?_
        refine splitLegalToLeaves_wp target t hsupp.1 (legalArg target a₂) a₁.val
          (valsTup_legalArg target hG ha) fun fx hfx =>
          packLeavesToWords64_wp target hv t hsupp.1 hfx fun words hbits _ _ =>
          unpackWords64ToLeaves_wp target hv u hsupp.2
            (fun i hi => by
              rw [Nat.zero_add, hbits i (by rw [hsz]; exact hi), toBits_ofBits,
                BitVec.getLsbD_cast])
            fun fu hfu => packLeavesToLegal_wp target u hsupp.2 fu _ hfu fun res hres =>
              hk _ _ (TRel.cons hres TRel.nil) hw
    · refine dite_false_wp (P := fun e => wp Γ Q X e m)
        (by cases t <;> dsimp only [isNatTy] at ht <;> simpa only [Bool.and_true] using ht) ?_
      refine splitLegalToLeaves_wp target t hsupp.1 (legalArg target a₂) a₁.val
        (valsTup_legalArg target hG ha) fun fx hfx =>
        packLeavesToWords64_wp target hv t hsupp.1 hfx fun words hbits _ _ =>
        unpackWords64ToLeaves_wp target hv u hsupp.2
          (fun i hi => by
            rw [Nat.zero_add, hbits i (by rw [hsz]; exact hi), toBits_ofBits,
              BitVec.getLsbD_cast])
          fun fu hfu => packLeavesToLegal_wp target u hsupp.2 fu _ hfu fun res hres =>
            hk _ _ (TRel.cons hres TRel.nil) hw

private theorem legalOp_sha256_tail_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hsupp : target.supportsTy v4i32 = true)
    {r0 r1 r2 r3 : Arg Val i32} {v : BitVec 128}
    (hr0 : r0.val = bvLane 32 0 v) (hr1 : r1.val = bvLane 32 1 v)
    (hr2 : r2.val = bvLane 32 2 v) (hr3 : r3.val = bvLane 32 3 v)
    {k : Tup (LVar target Val) [v4i32] → Expr Val Cont rs}
    {P : Tup Val [v4i32] → Prop} (hw : P (ofBits v4i32 v, ()))
    (hk : ∀ (r : Tup Val [v4i32]) (lr : Tup (LVar target Val) [v4i32]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
      unpackWords64ToLeaves target [w0, w1] 0 v4i32 fun fres =>
      packLeavesToLegal target v4i32 fres fun res => k (res, ())) m :=
  dwords4ToWords2_wp hr0 hr1 hr2 hr3 fun w0 w1 hw0 hw1 =>
  unpackWords64ToLeaves_wp target hv v4i32 hsupp (fun i hi => by
    have hi128 : i < 128 := hi
    rw [Nat.zero_add, toBits_ofBits]
    by_cases hi64 : i < 64
    · simp [words64GetLsb, Nat.div_eq_of_lt hi64, Nat.mod_eq_of_lt hi64, hw0, hi64]
    · have hi2 : i - 64 < 64 := by omega
      simp [words64GetLsb, show i / 64 = 1 by omega, show i % 64 = i - 64 by omega, hw1,
        hi2, show 64 + (i - 64) = i by omega])
  fun fres hfres => packLeavesToLegal_wp target v4i32 hsupp fres _ hfres fun res hres =>
    hk _ _ (TRel.cons hres TRel.nil) hw

private theorem legalOp_sha256_msg_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    (code : OpCode [v4i32, v4i32] [v4i32])
    (msgFn : BitVec 128 → BitVec 128 → BitVec 128)
    (hwp : ∀ a b p, OpCode.wp code (a, b, ()) p ↔
      p (ofBits v4i32 (msgFn (toBits v4i32 a) (toBits v4i32 b)), ()))
    (scalar : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      (Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs) →
      Expr Val Cont rs)
    (hscalar : ∀ (a b : BitVec 128)
      (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i32),
      a0.val = bvLane 32 0 a → a1.val = bvLane 32 1 a →
      a2.val = bvLane 32 2 a → a3.val = bvLane 32 3 a →
      b0.val = bvLane 32 0 b → b1.val = bvLane 32 1 b →
      b2.val = bvLane 32 2 b → b3.val = bvLane 32 3 b →
      ∀ (k4 : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs),
      (∀ r0 r1 r2 r3 : Arg Val i32,
        r0.val = bvLane 32 0 (msgFn a b) → r1.val = bvLane 32 1 (msgFn a b) →
        r2.val = bvLane 32 2 (msgFn a b) → r3.val = bvLane 32 3 (msgFn a b) →
        wp Γ Q X (k4 r0 r1 r2 r3) m) →
      wp Γ Q X (scalar a0 a1 a2 a3 b0 b1 b2 b3 k4) m)
    (hsupp : target.supportsTy v4i32 = true)
    {a₁ b₁ : Arg Val v4i32} {a₂ b₂ : Arg (LVar target Val) v4i32}
    (ha : ArgRel G v4i32 a₁ a₂) (hb : ArgRel G v4i32 b₁ b₂)
    {P : Tup Val [v4i32] → Prop}
    {k : Tup (LVar target Val) [v4i32] → Expr Val Cont rs}
    (hw : OpCode.wp code (a₁.val, b₁.val, ()) P)
    (hk : ∀ (r : Tup Val [v4i32]) (lr : Tup (LVar target Val) [v4i32]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X
      (if hk' : target.sha256Legal code then
        let hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _).mp hk' |>.1
        let hl : target.legalTys v4i32 = [v4i32] := opWp_isLegalTy_legalTys hkp
        let a' : Arg Val v4i32 :=
          (cast (by rw [hl]) (legalArg target a₂) : Tup (Arg Val) [v4i32]).1
        let b' : Arg Val v4i32 :=
          (cast (by rw [hl]) (legalArg target b₂) : Tup (Arg Val) [v4i32]).1
        .let_ (op2 code a' b') fun (r, ()) =>
          k (cast (by simp [LVar, hl]) (show Tup (Arg Val) [v4i32] from (.var r, ())), ())
      else
        splitLegalToLeaves target v4i32 (legalArg target a₂) fun fa =>
        splitLegalToLeaves target v4i32 (legalArg target b₂) fun fb =>
        packLeavesToWords64 target v4i32 fa fun wa =>
        packLeavesToWords64 target v4i32 fb fun wb =>
        words2ToDwords4 (wa.getD 0 (.imm 0#64)) (wa.getD 1 (.imm 0#64)) fun a0 a1 a2 a3 =>
        words2ToDwords4 (wb.getD 0 (.imm 0#64)) (wb.getD 1 (.imm 0#64)) fun b0 b1 b2 b3 =>
        scalar a0 a1 a2 a3 b0 b1 b2 b3 fun r0 r1 r2 r3 =>
        dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
        unpackWords64ToLeaves target [w0, w1] 0 v4i32 fun fres =>
        packLeavesToLegal target v4i32 fres fun res => k (res, ())) m := by
  rw [hwp] at hw
  have ha_val := valsTup_legalArg target hG ha
  have hb_val := valsTup_legalArg target hG hb
  by_cases hcond : target.sha256Legal code = true
  · refine dite_true_wp (P := fun e => wp Γ Q X e m) hcond ?_
    have hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _ |>.mp hcond).1
    have hl_leg : target.isLegalTy v4i32 = true := hkp
    have hl_tys : target.legalTys v4i32 = [v4i32] := opWp_isLegalTy_legalTys hkp
    rw [wp_let, op2_wp_eq, hwp]; dsimp only
    rw [opWp_cast_isLegal_in hl_leg hl_tys (legalArg target a₂) a₁.val ha_val,
      opWp_cast_isLegal_in hl_leg hl_tys (legalArg target b₂) b₁.val hb_val]
    exact hk _ _ (TRel.cons (opWp_cast_isLegal_out hl_leg hl_tys (Arg.var _)) TRel.nil) hw
  · refine dite_false_wp (P := fun e => wp Γ Q X e m) hcond ?_
    refine splitLegalToLeaves_wp target v4i32 hsupp (legalArg target a₂) a₁.val ha_val fun fa
      hfa =>
      splitLegalToLeaves_wp target v4i32 hsupp (legalArg target b₂) b₁.val hb_val fun fb hfb =>
      packLeavesToWords64_wp target hv v4i32 hsupp hfa fun wa hwa _ hwal =>
      packLeavesToWords64_wp target hv v4i32 hsupp hfb fun wb hwb _ hwbl => ?_
    have haw := opWp_words64_two wa (toBits v4i32 a₁.val) hwa (hwal rfl)
    have hbw := opWp_words64_two wb (toBits v4i32 b₁.val) hwb (hwbl rfl)
    refine words2ToDwords4_wp haw.1 haw.2 fun a0 a1 a2 a3 ha0 ha1 ha2 ha3 =>
      words2ToDwords4_wp hbw.1 hbw.2 fun b0 b1 b2 b3 hb0 hb1 hb2 hb3 =>
      hscalar _ _ a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 _
        fun r0 r1 r2 r3 hr0 hr1 hr2 hr3 =>
        legalOp_sha256_tail_wp target hv hsupp hr0 hr1 hr2 hr3 hw hk

private theorem legalOp_fnegAbs_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    (mkCode : (u : Ty) → OpCode [u] [u]) (opFn : {n : Nat} → BitVec n → BitVec n)
    (hwp : ∀ (u : Ty) (x : Val u) (p : Tup Val [u] → Prop),
      OpCode.wp (mkCode u) (x, ()) p ↔ p (liftFloatUnary opFn u x, ()))
    {t : Ty} {a₁ : Arg Val t} {a₂ : Arg (LVar target Val) t} (ha : ArgRel G t a₁ a₂)
    (hsupp : target.supportsTy t = true)
    {P : Tup Val [t] → Prop} {k : Tup (LVar target Val) [t] → Expr Val Cont rs}
    (hw : (mkCode t).wp (a₁.val, ()) P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun ty x lv => valsTup lv = encodeVal target ty x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (
      legalUnaryTree target mkCode (fun u => target.vecFloatOpSupported (mkCode u) u)
        (fun x cont => cont x) (fun _ x cont => cont x)
        (fun fmt x cont => Expr.let_ (op1 (mkCode (Ty.float fmt)) x) fun (r, _) => cont (Arg.var r))
        t (legalArg target a₂) fun r => k (r, ())) m := by
  rw [hwp] at hw
  refine legalUnaryTree_wp target mkCode (fun u => target.vecFloatOpSupported (mkCode u) u)
    (fun x cont => cont x) (fun _ x cont => cont x)
    (fun fmt x cont => Expr.let_ (op1 (mkCode (Ty.float fmt)) x) fun (r, _) => cont (Arg.var r))
    (onB := fun a q => q a) (onBi := fun _ a q => q a) (onF := fun _ a q => q (opFn a))
    (fun x' _ _ _ hx' hpre => hpre x' hx')
    (fun _ _ x' _ _ _ hx' hpre => hpre x' hx')
    (fun fmt _ x' x cont m' hx' hpre => by
      rw [wp_let, op1_wp_eq, hwp]
      dsimp only [liftFloatUnary]
      rw [hx']; exact hpre _ rfl)
    (fun u _ _ _ x p htr => by
      rw [hwp]; exact opWp_lift1_float_of_treeRel1 opFn u x p htr)
    (fun _ _ _ hpq h => hpq _ h) (fun _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ hpq h => hpq _ h)
    t hsupp (legalArg target a₂) a₁.val (valsTup_legalArg target hG ha) (fun res => k (res, ())) m
    (opWp_treeRel1_lift1_float opFn t _ _ fun fres hfres =>
      hk _ _ (TRel.cons hfres TRel.nil) hw)

private theorem legalOp_urem0_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (n : Nat)
    {args₁ : Tup (Arg Val) [.bits n, .bits n]}
    {args₂ : Tup (Arg (LVar target Val)) [.bits n, .bits n]}
    (hargs : TRel (ArgRel G) args₁ args₂) (hsupp : target.supportsTy (.bits n) = true)
    {P : Tup Val [.bits n] → Prop}
    {k : Tup (LVar target Val) [.bits n] → Expr Val Cont rs} {m : Mem 64}
    (hw : (Op.mk (.urem0 n) args₁).wp P)
    (hk : ∀ (r : Tup Val [.bits n]) (lr : Tup (LVar target Val) [.bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target (Op.mk (.urem0 n) args₂) k) m := by
  rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
  have ⟨ha, hb⟩ := trel2 hargs
  dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_urem0] at hw
  dsimp only [legalOp, legalOpUDiv0Rem0, Tup, LVar, LegalTarget.legalTys] at k ⊢
  have ha_val := valsTup_legalArg target hG ha
  have hb_val := valsTup_legalArg target hG hb
  rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
  rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
  have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
  have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
  have hs := opWp_widen_spec hv hsupp
  dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
    refine hk _ _ (TRel.cons ?_ TRel.nil) hw
    change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
    have h0 : a₁.val % b₁.val = 0#0 := Subsingleton.elim _ _
    rw [h0]; congr 1
  · simp only [beq_iff_eq, hn0, ↓reduceIte]
    rw [wp_let, op2_wp_eq, OpCode.wp_urem0]; dsimp only
    refine hk _ _ (TRel.cons ?_ TRel.nil) hw
    change (a'.val % b'.val, ()) =
      (BitVec.setWidth (target.widenWidth n) (a₁.val % b₁.val), ())
    congr 1
    have hp : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hs.2.1
    apply BitVec.eq_of_toNat_eq
    by_cases hb0 : b₁.val.toNat = 0
    · rw [BitVec.toNat_umod, haeq, hbeq, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth, BitVec.toNat_umod, hb0, Nat.zero_mod, Nat.mod_zero, Nat.mod_zero,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.val.isLt hp)]
    · have hbpos : 0 < b₁.val.toNat := Nat.pos_of_ne_zero hb0
      rw [BitVec.toNat_umod, haeq, hbeq, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth, BitVec.toNat_umod,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.val.isLt hp),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b₁.val.isLt hp),
        Nat.mod_eq_of_lt
          (Nat.lt_trans (Nat.mod_lt a₁.val.toNat hbpos) (Nat.lt_of_lt_of_le b₁.val.isLt hp))]

private theorem legalOp_srem0_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (n : Nat)
    {args₁ : Tup (Arg Val) [.bits n, .bits n]}
    {args₂ : Tup (Arg (LVar target Val)) [.bits n, .bits n]}
    (hargs : TRel (ArgRel G) args₁ args₂) (hsupp : target.supportsTy (.bits n) = true)
    {P : Tup Val [.bits n] → Prop}
    {k : Tup (LVar target Val) [.bits n] → Expr Val Cont rs} {m : Mem 64}
    (hw : (Op.mk (.srem0 n) args₁).wp P)
    (hk : ∀ (r : Tup Val [.bits n]) (lr : Tup (LVar target Val) [.bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target (Op.mk (.srem0 n) args₂) k) m := by
  rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
  have ⟨ha, hb⟩ := trel2 hargs
  dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_srem0] at hw
  dsimp only [legalOp, legalOpSDiv0Rem0, Tup, LVar, LegalTarget.legalTys] at k ⊢
  have ha_val := valsTup_legalArg target hG ha
  have hb_val := valsTup_legalArg target hG hb
  rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
  rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
  have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
  have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
  have hs := opWp_widen_spec hv hsupp
  dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
    refine hk _ _ (TRel.cons ?_ TRel.nil) hw
    change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
    have h0 : BitVec.srem a₁.val b₁.val = 0#0 := Subsingleton.elim _ _
    rw [h0]; congr 1
  · simp only [beq_iff_eq, hn0, ↓reduceIte]
    by_cases hnw : n = target.widenWidth n
    · rw [ite_eq_left hnw, wp_let, op2_wp_eq, OpCode.wp_srem0]; dsimp only
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
      congr 1
      exact op2_setWidth_self (op := fun {k} (x y : BitVec k) => BitVec.srem x y) hnw haeq hbeq
    · rw [ite_eq_right hnw]
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      refine emitSextToW_wp hn_pos hs.2.1 haeq fun sa hsa =>
        emitSextToW_wp hn_pos hs.2.1 hbeq fun sb hsb => ?_
      rw [wp_let, op2_wp_eq, OpCode.wp_srem0]; dsimp only
      refine emitMaskToN_wp hs.2.1 rfl fun rm hrm => ?_
      simp only [Arg.val_var] at hrm
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      change (rm.val, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
      congr 1
      rw [hrm, hsa, hsb, opWp_srem_widened hs.2.1 a₁.val b₁.val]

private theorem legalOp_wp_fptoui (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    {fmt : Fmt} {n : Nat} {a₁ : Arg Val (.float fmt)} {a₂ : Arg (LVar target Val) (.float fmt)}
    (ha : ArgRel G (.float fmt) a₁ a₂) (hsupp : target.supportsOpCode (.fptoui fmt n) = true)
    {P : Tup Val [.bits n] → Prop}
    {k : Tup (LVar target Val) [.bits n] → Expr Val Cont rs} {m : Mem 64}
    (hw : OpCode.wp (.fptoui fmt n) (a₁.val, ()) P)
    (hk : ∀ (r : Tup Val [.bits n]) (lr : Tup (LVar target Val) [.bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target (Op.mk (.fptoui fmt n) (a₂, ())) k) m := by
  rw [OpCode.wp_fptoui] at hw
  dsimp only [legalOp]
  have ha_val := valsTup_legalArg target hG ha
  dsimp only [Tup, LVar, LegalTarget.legalTys] at k ha_val ⊢
  rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩
  rw [hpa] at ha_val; dsimp only
  have haeq : a'.val = a₁.val := (Prod.mk.inj ha_val).1
  dsimp only [LegalTarget.supportsOpCode] at hsupp
  simp only [Bool.and_eq_true] at hsupp
  have hs := opWp_widen_spec hv hsupp.2
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
    have hw0 : P (0#0, ()) := by
      cases htr : truncToInt (unpackFloat fmt a₁.val) with
      | none => rw [htr] at hw; exact hw 0#0
      | some z =>
        rw [htr] at hw; dsimp only at hw
        by_cases hz : 0 ≤ z ∧ z < 2 ^ 0
        · rw [ite_eq_left hz] at hw
          rwa [Subsingleton.elim (BitVec.ofInt 0 z) (0#0)] at hw
        · rw [ite_eq_right hz] at hw; exact hw 0#0
    refine hk _ _ (TRel.cons ?_ TRel.nil) hw0
    change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ (0#0), ())
    congr 1
  · simp only [beq_iff_eq, hn0, ↓reduceIte]
    have hSetEq : ∀ (w : Nat) (h : n = w) (v : BitVec w),
        v = BitVec.setWidth w (BitVec.setWidth n v) := fun _ h v => by subst h; simp
    by_cases hnw : n = target.widenWidth n
    · rw [ite_eq_left hnw, wp_let, op1_wp_eq, OpCode.wp_fptoui, haeq]
      cases htr : truncToInt (unpackFloat fmt a₁.val) with
      | none =>
        rw [htr] at hw; dsimp only at hw ⊢
        intro v
        refine hk _ _ (TRel.cons ?_ TRel.nil) (hw (v.setWidth n))
        change (v, ()) = (BitVec.setWidth (target.widenWidth n) (v.setWidth n), ())
        exact congrArg (·, ()) (hSetEq _ hnw v)
      | some z =>
        rw [htr] at hw; dsimp only at hw ⊢
        by_cases hr : 0 ≤ z ∧ z < 2 ^ n
        · have hrw : 0 ≤ z ∧ z < 2 ^ target.widenWidth n := by rw [← hnw]; exact hr
          simp only [hr, hrw] at hw ⊢
          refine hk _ _ (TRel.cons ?_ TRel.nil) hw
          change (BitVec.ofInt (target.widenWidth n) z, ()) =
            (BitVec.setWidth (target.widenWidth n) (BitVec.ofInt n z), ())
          congr 1; exact opWp_fptoui_widened (Nat.pos_of_ne_zero hn0) hs.2.1 hr.1
            (by push_cast; exact hr.2)
        · have hrw : ¬(0 ≤ z ∧ z < 2 ^ target.widenWidth n) := by rw [← hnw]; exact hr
          simp only [hr, hrw, ↓reduceIte] at hw ⊢
          intro v
          refine hk _ _ (TRel.cons ?_ TRel.nil) (hw (v.setWidth n))
          change (v, ()) = (BitVec.setWidth (target.widenWidth n) (v.setWidth n), ())
          exact congrArg (·, ()) (hSetEq _ hnw v)
    · rw [ite_eq_right hnw]
      have hAny : (∀ v : BitVec n, P (v, ())) →
          ∀ r : BitVec (target.widenWidth n),
            wp Γ Q X (emitMaskToN n (target.widenWidth n) (.var r) fun rm =>
              k ((rm, ()), ())) m := by
        intro hAll r
        refine emitMaskToN_wp hs.2.1 rfl fun rm hrm => ?_
        refine hk _ _ (TRel.cons ?_ TRel.nil) (hAll (r.setWidth n))
        change (rm.val, ()) = ((r.setWidth n).setWidth (target.widenWidth n), ())
        rw [hrm]; rfl
      rw [wp_let, op1_wp_eq, OpCode.wp_fptoui, haeq]
      cases htr : truncToInt (unpackFloat fmt a₁.val) with
      | none => rw [htr] at hw; exact hAny hw
      | some z =>
        rw [htr] at hw; dsimp only at hw ⊢
        by_cases hr : 0 ≤ z ∧ z < 2 ^ n
        · have hp : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hs.2.1
          have hzn' : z < ((2 ^ n : Nat) : Int) := by push_cast; exact hr.2
          have hzw : z < 2 ^ target.widenWidth n := by
            rw [show (2 ^ target.widenWidth n : Int) = ((2 ^ target.widenWidth n : Nat) : Int)
              from (Int.natCast_pow 2 _).symm]
            omega
          have hrw : 0 ≤ z ∧ z < 2 ^ target.widenWidth n := ⟨hr.1, hzw⟩
          simp only [hr, hrw] at hw ⊢
          refine emitMaskToN_wp hs.2.1 rfl fun rm hrm => ?_
          simp only [Arg.val_var] at hrm
          refine hk _ _ (TRel.cons ?_ TRel.nil) hw
          change (rm.val, ()) = (BitVec.setWidth (target.widenWidth n) (BitVec.ofInt n z), ())
          congr 1; rw [hrm, opWp_fptosi_widened hs.2.1 z]
        · simp only [hr, ↓reduceIte] at hw
          by_cases hzw : 0 ≤ z ∧ z < 2 ^ target.widenWidth n
          · rw [ite_eq_left hzw]; exact hAny hw _
          · rw [ite_eq_right hzw]; exact hAny hw

private theorem legalOp_wp_fptosi (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    {fmt : Fmt} {n : Nat} {a₁ : Arg Val (.float fmt)} {a₂ : Arg (LVar target Val) (.float fmt)}
    (ha : ArgRel G (.float fmt) a₁ a₂) (hsupp : target.supportsOpCode (.fptosi fmt n) = true)
    {P : Tup Val [.bits n] → Prop}
    {k : Tup (LVar target Val) [.bits n] → Expr Val Cont rs} {m : Mem 64}
    (hw : OpCode.wp (.fptosi fmt n) (a₁.val, ()) P)
    (hk : ∀ (r : Tup Val [.bits n]) (lr : Tup (LVar target Val) [.bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target (Op.mk (.fptosi fmt n) (a₂, ())) k) m := by
  rw [OpCode.wp_fptosi] at hw
  dsimp only [legalOp]
  have ha_val := valsTup_legalArg target hG ha
  dsimp only [Tup, LVar, LegalTarget.legalTys] at k ha_val ⊢
  rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩
  rw [hpa] at ha_val; dsimp only
  have haeq : a'.val = a₁.val := (Prod.mk.inj ha_val).1
  dsimp only [LegalTarget.supportsOpCode] at hsupp
  simp only [Bool.and_eq_true] at hsupp
  have hs := opWp_widen_spec hv hsupp.2
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hw ⊢
    refine hk _ _ (TRel.cons ?_ TRel.nil) (hw 0#0)
    change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ (0#0), ())
    congr 1
  · simp only [beq_iff_eq, hn0, ↓reduceIte] at hw ⊢
    have hwne0 : target.widenWidth n ≠ 0 := Nat.ne_of_gt hs.2.2.1
    have hSetEq : ∀ (w : Nat) (h : n = w) (v : BitVec w),
        v = BitVec.setWidth w (BitVec.setWidth n v) := fun _ h v => by subst h; simp
    by_cases hnw : n = target.widenWidth n
    · rw [ite_eq_left hnw, wp_let, op1_wp_eq, OpCode.wp_fptosi, haeq]
      simp only [hwne0, ↓reduceIte]
      cases htr : truncToInt (unpackFloat fmt a₁.val) with
      | none =>
        rw [htr] at hw; dsimp only at hw ⊢
        intro v
        refine hk _ _ (TRel.cons ?_ TRel.nil) (hw (v.setWidth n))
        change (v, ()) = (BitVec.setWidth (target.widenWidth n) (v.setWidth n), ())
        exact congrArg (·, ()) (hSetEq _ hnw v)
      | some z =>
        rw [htr] at hw; dsimp only at hw ⊢
        by_cases hr : -(2 ^ (n - 1) : Int) ≤ z ∧ z < 2 ^ (n - 1)
        · have hrw : -(2 ^ (target.widenWidth n - 1) : Int) ≤ z ∧
              z < 2 ^ (target.widenWidth n - 1) := by rw [← hnw]; exact hr
          simp only [hr, hrw] at hw ⊢
          refine hk _ _ (TRel.cons ?_ TRel.nil) hw
          change (BitVec.ofInt (target.widenWidth n) z, ()) =
            (BitVec.setWidth (target.widenWidth n) (BitVec.ofInt n z), ())
          congr 1
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, ← hnw]
          exact (Nat.mod_eq_of_lt (BitVec.ofInt n z).isLt).symm
        · have hrw : ¬(-(2 ^ (target.widenWidth n - 1) : Int) ≤ z ∧
              z < 2 ^ (target.widenWidth n - 1)) := by rw [← hnw]; exact hr
          simp only [hr, hrw, ↓reduceIte] at hw ⊢
          intro v
          refine hk _ _ (TRel.cons ?_ TRel.nil) (hw (v.setWidth n))
          change (v, ()) = (BitVec.setWidth (target.widenWidth n) (v.setWidth n), ())
          exact congrArg (·, ()) (hSetEq _ hnw v)
    · rw [ite_eq_right hnw]
      have hAny : (∀ v : BitVec n, P (v, ())) →
          ∀ r : BitVec (target.widenWidth n),
            wp Γ Q X (emitMaskToN n (target.widenWidth n) (.var r) fun rm =>
              k ((rm, ()), ())) m := by
        intro hAll r
        refine emitMaskToN_wp hs.2.1 rfl fun rm hrm => ?_
        refine hk _ _ (TRel.cons ?_ TRel.nil) (hAll (r.setWidth n))
        change (rm.val, ()) = ((r.setWidth n).setWidth (target.widenWidth n), ())
        rw [hrm]; rfl
      rw [wp_let, op1_wp_eq, OpCode.wp_fptosi, haeq]
      simp only [hwne0, ↓reduceIte]
      cases htr : truncToInt (unpackFloat fmt a₁.val) with
      | none => rw [htr] at hw; exact hAny hw
      | some z =>
        rw [htr] at hw; dsimp only at hw ⊢
        by_cases hr : -(2 ^ (n - 1) : Int) ≤ z ∧ z < 2 ^ (n - 1)
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hp : 2 ^ (n - 1) ≤ 2 ^ (target.widenWidth n - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hzlo' : -(2 ^ (target.widenWidth n - 1) : Int) ≤ z := by
            rw [show (2 ^ (target.widenWidth n - 1) : Int) =
              ((2 ^ (target.widenWidth n - 1) : Nat) : Int) from (Int.natCast_pow 2 _).symm]
            have h1 := hr.1
            rw [show (2 ^ (n - 1) : Int) = ((2 ^ (n - 1) : Nat) : Int) from
              (Int.natCast_pow 2 _).symm] at h1
            omega
          have hzhi' : z < 2 ^ (target.widenWidth n - 1) := by
            rw [show (2 ^ (target.widenWidth n - 1) : Int) =
              ((2 ^ (target.widenWidth n - 1) : Nat) : Int) from (Int.natCast_pow 2 _).symm]
            have h2 := hr.2
            rw [show (2 ^ (n - 1) : Int) = ((2 ^ (n - 1) : Nat) : Int) from
              (Int.natCast_pow 2 _).symm] at h2
            omega
          have hrw : -(2 ^ (target.widenWidth n - 1) : Int) ≤ z ∧
              z < 2 ^ (target.widenWidth n - 1) := ⟨hzlo', hzhi'⟩
          simp only [hr, hrw] at hw ⊢
          refine emitMaskToN_wp hs.2.1 rfl fun rm hrm => ?_
          simp only [Arg.val_var] at hrm
          refine hk _ _ (TRel.cons ?_ TRel.nil) hw
          change (rm.val, ()) = (BitVec.setWidth (target.widenWidth n) (BitVec.ofInt n z), ())
          congr 1; rw [hrm, opWp_fptosi_widened hs.2.1 z]
        · simp only [hr, ↓reduceIte] at hw
          by_cases hzw : -(2 ^ (target.widenWidth n - 1) : Int) ≤ z ∧
              z < 2 ^ (target.widenWidth n - 1)
          · rw [ite_eq_left hzw]; exact hAny hw _
          · rw [ite_eq_right hzw]; exact hAny hw

private theorem legalOp_fcvt_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (fmt g : Fmt)
    {args₁ : Tup (Arg Val) [.float fmt]} {args₂ : Tup (Arg (LVar target Val)) [.float fmt]}
    (hargs : TRel (ArgRel G) args₁ args₂) {k : Tup (LVar target Val) [.float g] → Expr Val Cont rs}
    {m : Mem 64} {P : Tup Val [.float g] → Prop}
    (hw : Op.wp (Op.mk (.fcvt fmt g) args₁) P)
    (hk : ∀ x₁ x₂, TRel (fun t v ls => valsTup ls = encodeVal target t v) x₁ x₂ → P x₁ →
      wp Γ Q X (k x₂) m) :
    wp Γ Q X (legalOp target (Op.mk (.fcvt fmt g) args₂) k) m := by
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
  dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_fcvt] at hw; dsimp only [legalOp, legalOpFcvt]
  have ha_val := valsTup_legalArg target hG ha
  rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
  have haeq : a'.val = a₁.val := (Prod.mk.inj ha_val).1
  rw [wp_let, op1_wp_eq, OpCode.wp_fcvt, haeq]
  exact convertFloat_mono fmt g a₁.val (fun r hr => hk _ _ (TRel.cons (by rfl) TRel.nil) hr) hw

private theorem legalOp_vfcvt_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (s d : Ty)
    (hsupp : target.supportsOpCode (.vfcvt s d) = true)
    {args₁ : Tup (Arg Val) [s]} {args₂ : Tup (Arg (LVar target Val)) [s]}
    (hargs : TRel (ArgRel G) args₁ args₂) {k : Tup (LVar target Val) [d] → Expr Val Cont rs}
    {m : Mem 64} {P : Tup Val [d] → Prop}
    (hw : Op.wp (Op.mk (.vfcvt s d) args₁) P)
    (hk : ∀ x₁ x₂, TRel (fun t v ls => valsTup ls = encodeVal target t v) x₁ x₂ → P x₁ →
      wp Γ Q X (k x₂) m) :
    wp Γ Q X (legalOp target (Op.mk (.vfcvt s d) args₂) k) m := by
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
  dsimp only [LegalTarget.supportsOpCode] at hsupp; rw [Bool.and_eq_true] at hsupp
  dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_vfcvt] at hw; dsimp only [legalOp, legalOpVfcvt]
  exact legalVfcvt_wp target s d hsupp.1 hsupp.2 (legalArg target a₂) a₁.val
    (valsTup_legalArg target hG ha) (fun res => k (res, ())) m
    (convertFloatTree_mono s d a₁.val
      (fun r hr => fun res hres => hk _ _ (TRel.cons hres TRel.nil) hr) hw)

public theorem legalOp_wp_part2 (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    {ts : List Ty} {op₁ : Op Val ts} {op₂ : Op (LVar target Val) ts}
    (hop : OpRel G op₁ op₂) (hsupp : target.supportsOpCode op₁.code = true)
    (hpart : isLegalOpPart2 op₁.code = true)
    {P : Tup Val ts → Prop}
    {k : Tup (LVar target Val) ts → Expr Val Cont rs} {m : Mem 64}
    (hw : op₁.wp P)
    (hk : ∀ (r : Tup Val ts) (lr : Tup (LVar target Val) ts),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target op₂ k) m := by
  rcases hop with @⟨_, _, code, args₁, args₂, hargs⟩; dsimp only at hsupp hw hpart
  cases code with
  | udiv n | urem n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    first | rw [OpCode.wp_udiv] at hw | rw [OpCode.wp_urem] at hw
    rcases hw with ⟨hb0, hwP⟩
    have hn0 : n ≠ 0 := by intro h; subst h; exact hb0 (Subsingleton.elim _ _)
    dsimp only [legalOp, Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    have hb_val := valsTup_legalArg target hG hb
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    simp only [beq_iff_eq, hn0, ↓reduceIte]
    rw [wp_let, op2_wp_eq]
    first | rw [OpCode.wp_udiv] | rw [OpCode.wp_urem]
    have hp : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hs.2.1
    have hbnz : b'.val ≠ 0 := by
      intro h; apply hb0; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      rw [hbeq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b₁.val.isLt hp)] at this
      exact this
    refine ⟨hbnz, hk _ _ (TRel.cons ?_ TRel.nil) hwP⟩
    first
    | (change (a'.val / b'.val, ()) = (BitVec.setWidth (target.widenWidth n) (a₁.val / b₁.val), ())
       congr 1; apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_udiv, haeq, hbeq, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
         BitVec.toNat_setWidth, BitVec.toNat_udiv,
         Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.val.isLt hp),
         Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b₁.val.isLt hp),
         Nat.mod_eq_of_lt
           (Nat.lt_of_le_of_lt (Nat.div_le_self a₁.val.toNat b₁.val.toNat)
           (Nat.lt_of_lt_of_le a₁.val.isLt hp))])
    | (change (a'.val % b'.val, ()) = (BitVec.setWidth (target.widenWidth n) (a₁.val % b₁.val), ())
       congr 1; apply BitVec.eq_of_toNat_eq
       have hbpos : 0 < b₁.val.toNat := Nat.pos_of_ne_zero fun h => hb0 (BitVec.eq_of_toNat_eq h)
       rw [BitVec.toNat_umod, haeq, hbeq, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
         BitVec.toNat_setWidth, BitVec.toNat_umod,
         Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.val.isLt hp),
         Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b₁.val.isLt hp),
         Nat.mod_eq_of_lt
           (Nat.lt_trans (Nat.mod_lt a₁.val.toNat hbpos) (Nat.lt_of_lt_of_le b₁.val.isLt hp))])
  | sdiv n | srem n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    first | rw [OpCode.wp_sdiv] at hw | rw [OpCode.wp_srem] at hw
    rcases hw with ⟨hsdef, hwP⟩
    have hb0 : b₁.val ≠ 0 := by
      dsimp only [sdivDefined] at hsdef; simp only [Bool.and_eq_true, bne_iff_ne] at hsdef
      exact hsdef.1
    have hn0 : n ≠ 0 := by intro h; subst h; exact hb0 (Subsingleton.elim _ _)
    dsimp only [legalOp, Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    have hb_val := valsTup_legalArg target hG hb
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    simp only [beq_iff_eq, hn0, ↓reduceIte]
    by_cases hnw : n = target.widenWidth n
    · rw [ite_eq_left hnw, wp_let, op2_wp_eq]; first | rw [OpCode.wp_sdiv] | rw [OpCode.wp_srem]
      dsimp only
      refine ⟨op2_pred_self (P := fun {k} x y => sdivDefined x y = true) hnw haeq hbeq hsdef,
        hk _ _ (TRel.cons ?_ TRel.nil) hwP⟩
      change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
      congr 1; simp only [Arg.val_var]; exact op2_setWidth_self hnw haeq hbeq
    · rw [ite_eq_right hnw]
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hn_lt : n < target.widenWidth n := Nat.lt_of_le_of_ne hs.2.1 hnw
      refine emitSextToW_wp hn_pos hs.2.1 haeq fun sa hsa =>
        emitSextToW_wp hn_pos hs.2.1 hbeq fun sb hsb => ?_
      rw [wp_let, op2_wp_eq]; first | rw [OpCode.wp_sdiv] | rw [OpCode.wp_srem]
      dsimp only
      refine ⟨by rw [hsa, hsb]; exact opWp_sdivDefined_widened hn_pos hn_lt hb0, ?_⟩
      refine emitMaskToN_wp hs.2.1 rfl fun rm hrm => ?_
      simp only [Arg.val_var] at hrm
      refine hk _ _ (TRel.cons ?_ TRel.nil) hwP
      change (rm.val, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
      congr 1
      first
      | rw [hrm, hsa, hsb, opWp_sdiv_widened hs.2.1 a₁.val b₁.val]
      | rw [hrm, hsa, hsb, opWp_srem_widened hs.2.1 a₁.val b₁.val]
  | udiv0 n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_udiv0] at hw
    dsimp only [legalOp, legalOpUDiv0Rem0, Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha; have hb_val := valsTup_legalArg target hG hb
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
      have h0 : (if b₁.val = 0 then 0 else a₁.val / b₁.val) = 0#0 := Subsingleton.elim _ _
      rw [h0]; congr 1
    · simp only [beq_iff_eq, hn0, Bool.false_eq_true, ↓reduceIte]
      rw [wp_let, op2_wp_eq, OpCode.wp_udiv0]; dsimp only
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      change ((if b'.val = 0 then 0 else a'.val / b'.val), ()) =
        (BitVec.setWidth (target.widenWidth n) (if b₁.val = 0 then 0 else a₁.val / b₁.val), ())
      congr 1
      have hp : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hs.2.1
      have hbz : (b'.val = 0) ↔ (b₁.val = 0) := by
        constructor
        · intro h; apply BitVec.eq_of_toNat_eq
          have := congrArg BitVec.toNat h
          rw [hbeq, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b₁.val.isLt hp)] at this
          exact this
        · intro h; rw [hbeq, h]; apply BitVec.eq_of_toNat_eq; simp
      by_cases hb0 : b₁.val = 0
      · have hb0' : b'.val = 0 := hbz.mpr hb0
        simp only [hb0, hb0', ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp
      · have hb0' : b'.val ≠ 0 := fun h => hb0 (hbz.mp h)
        simp only [hb0, hb0', ↓reduceIte]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, haeq, hbeq, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_setWidth, BitVec.toNat_udiv,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.val.isLt hp),
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b₁.val.isLt hp),
          Nat.mod_eq_of_lt
            (Nat.lt_of_le_of_lt (Nat.div_le_self a₁.val.toNat b₁.val.toNat)
            (Nat.lt_of_lt_of_le a₁.val.isLt hp))]
  | sdiv0 n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_sdiv0] at hw
    dsimp only [legalOp, legalOpSDiv0Rem0]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    have hb_val := valsTup_legalArg target hG hb
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
      have h0 : (if b₁.val = 0 then 0 else BitVec.sdiv a₁.val b₁.val) = 0#0 := Subsingleton.elim _ _
      rw [h0]; congr 1
    · simp only [beq_iff_eq, hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : n = target.widenWidth n
      · rw [ite_eq_left hnw, wp_let, op2_wp_eq, OpCode.wp_sdiv0]; dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        exact op2_setWidth_self
          (op := fun {k} (x y : BitVec k) => if y = 0 then 0 else BitVec.sdiv x y)
          hnw haeq hbeq
      · rw [ite_eq_right hnw]
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        refine emitSextToW_wp hn_pos hs.2.1 haeq fun sa hsa =>
          emitSextToW_wp hn_pos hs.2.1 hbeq fun sb hsb => ?_
        rw [wp_let, op2_wp_eq, OpCode.wp_sdiv0]; dsimp only
        refine emitMaskToN_wp hs.2.1 rfl fun rm hrm => ?_
        simp only [Arg.val_var] at hrm
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (rm.val, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1; rw [hrm, hsa, hsb]; congr 1
        have hsbz : (BitVec.signExtend (target.widenWidth n) b₁.val = 0) ↔ (b₁.val = 0) := by
          constructor
          · intro h
            have hi := congrArg BitVec.toInt h
            rw [opWp_signExtend_toInt hs.2.1] at hi
            have := congrArg (BitVec.ofInt n) hi
            simpa [BitVec.ofInt_toInt] using this
          · intro h; rw [h]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
              rw [BitVec.msb_eq_getLsbD_last]; simp)]; simp
        by_cases hb0 : b₁.val = 0
        · have hb0' : BitVec.signExtend (target.widenWidth n) b₁.val = 0 := hsbz.mpr hb0
          simp only [hb0', ↓reduceIte]; simp only [hb0, ↓reduceIte]; apply BitVec.eq_of_toNat_eq;
            simp
        · have hb0' : BitVec.signExtend (target.widenWidth n) b₁.val ≠ 0 := fun h => hb0 (hsbz.mp h)
          rw [ite_eq_right hb0', ite_eq_right hb0]
          exact opWp_sdiv_widened hs.2.1 a₁.val b₁.val
  | urem0 n => exact legalOp_urem0_wp target hv hG n hargs hsupp hw hk
  | srem0 n => exact legalOp_srem0_wp target hv hG n hargs hsupp hw hk
  | mkpair a b =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_mkpair] at hw
    dsimp only [legalOp]
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    simp only [Bool.and_eq_true] at hsupp
    by_cases hkp : target.keepsPacked (a.pair b) = true
    · simp only [hkp, ↓reduceDIte]
      refine packFromLegal_wp target a hsupp.1 (legalArg target a₂) a₁.val
        (valsTup_legalArg target hG ha)
        fun pa hpa => packFromLegal_wp target b hsupp.2 (legalArg target b₂) b₁.val
          (valsTup_legalArg target hG hb) fun pb hpb => ?_
      rw [wp_let, op2_wp_eq, OpCode.wp_mkpair]; dsimp only
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      have hres := opWp_valsTup_tupToPacked hkp (Arg.var (V := Val) (pa.val, pb.val), ())
      simpa [hpa, hpb] using hres
    · have hkf : target.keepsPacked (a.pair b) = false := Bool.eq_false_iff.mpr hkp
      simp only [hkp]
      exact hk _ _ (TRel.cons (opWp_valsTup_tupToSplit hkf (legalArg target a₂) (legalArg target b₂)
        (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)) TRel.nil) hw
  | unpair a b =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have hp := trel1 hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_unpair] at hw
    dsimp only [legalOp]
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    simp only [Bool.and_eq_true] at hsupp
    by_cases hkp : target.keepsPacked (a.pair b) = true
    · simp only [hkp, ↓reduceDIte]
      have hlp := valsTup_legalArg target hG hp
      have hfst := opWp_packedToTup_fst hkp (legalArg target a₂) a₁.val hlp
      cases hpfst : (packedToTup hkp (legalArg target a₂)).fst with
      | imm c =>
        simp only [hpfst] at hfst ⊢
        have hc_eq : c = a₁.val := hfst
        rw [hc_eq]
        exact hk _ _ (TRel.cons (opWp_valsTup_encodeImm target a a₁.val.1)
          (TRel.cons (opWp_valsTup_encodeImm target b a₁.val.2) TRel.nil)) hw
      | var v =>
        simp only [hpfst] at hfst ⊢
        have hv_eq : v = a₁.val := hfst
        rw [wp_let, op1_wp_eq, OpCode.wp_unpair]; dsimp only
        rw [hv_eq]
        exact unpackToLegal_wp target a hsupp.1 (Arg.var a₁.val.1) fun la hla =>
          unpackToLegal_wp target b hsupp.2 (Arg.var a₁.val.2) fun lb hlb =>
            hk _ _ (TRel.cons hla (TRel.cons hlb TRel.nil)) hw
    · have hkf : target.keepsPacked (a.pair b) = false := Bool.eq_false_iff.mpr hkp
      simp only [hkp]
      have hsp :=
        opWp_valsTup_splitToTup hkf (legalArg target a₂) a₁.val (valsTup_legalArg target hG hp)
      rcases htup : tupSplit (splitToTup hkf (legalArg target a₂)) with ⟨la, lb⟩
      rw [htup] at hsp
      simp only [htup]
      exact hk _ _ (TRel.cons hsp.1 (TRel.cons hsp.2 TRel.nil)) hw
  | bitcast t u hsz => exact legalOp_bitcast_wp target hv hG t u hsz hargs hsupp hw hk
  | shufd t imm =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    have hsupp := (Bool.and_eq_true _ _ |>.mp hsupp).1
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_shufd] at hw
    dsimp only [legalOp]
    exact legalShufd_wp target hv imm t hsupp (legalArg target a₂) a₁.val
      (valsTup_legalArg target hG ha) (fun res => k (res, ())) m fun res hres =>
        hk _ _ (TRel.cons hres TRel.nil) hw
  | shufb t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    have hsupp := (Bool.and_eq_true _ _ |>.mp hsupp).1
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_shufb] at hw
    dsimp only [legalOp]
    exact legalShufb_wp target hv t hsupp (legalArg target a₂) (legalArg target b₂) a₁.val
      b₁.val
      (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb) (fun res => k (res, ())) m
      fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw
  | alignr t imm =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    have hsupp := (Bool.and_eq_true _ _ |>.mp hsupp).1
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_alignr] at hw
    dsimp only [legalOp]
    exact legalAlignr_wp target hv imm t hsupp (legalArg target a₂) (legalArg target b₂)
      a₁.val b₁.val
      (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb) (fun res => k (res, ())) m
      fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw
  | blendw t imm =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    have hsupp := (Bool.and_eq_true _ _ |>.mp hsupp).1
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_blendw] at hw
    dsimp only [legalOp]
    exact legalBlendw_wp target hv imm t hsupp (legalArg target a₂) (legalArg target b₂)
      a₁.val b₁.val
      (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb) (fun res => k (res, ())) m
      fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw
  | sha256rnds2 =>
    rcases args₁ with ⟨c₁, a₁, w₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, w₂, ⟨⟩⟩
    have ⟨hc', ha, hw'⟩ := trel3 hargs
    have hsupp := (Bool.and_eq_true _ _ |>.mp hsupp).1
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_sha256rnds2] at hw
    dsimp only [legalOp]
    have hc_val := valsTup_legalArg target hG hc'
    have ha_val := valsTup_legalArg target hG ha
    have hw_val := valsTup_legalArg target hG hw'
    by_cases hcond : target.sha256Legal .sha256rnds2 = true
    · refine dite_true_wp (P := fun e => wp Γ Q X e m) hcond ?_
      have hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _ |>.mp hcond).1
      have hl_leg : target.isLegalTy v4i32 = true := hkp
      have hl_tys : target.legalTys v4i32 = [v4i32] := opWp_isLegalTy_legalTys hkp
      rw [wp_let, op3_wp_eq, OpCode.wp_sha256rnds2]; dsimp only
      rw [opWp_cast_isLegal_in hl_leg hl_tys (legalArg target c₂) c₁.val hc_val,
        opWp_cast_isLegal_in hl_leg hl_tys (legalArg target a₂) a₁.val ha_val,
        opWp_cast_isLegal_in hl_leg hl_tys (legalArg target w₂) w₁.val hw_val]
      exact hk _ _ (TRel.cons (opWp_cast_isLegal_out hl_leg hl_tys (Arg.var _)) TRel.nil) hw
    · refine dite_false_wp (P := fun e => wp Γ Q X e m) hcond ?_
      refine splitLegalToLeaves_wp target v4i32 hsupp (legalArg target c₂) c₁.val hc_val fun fc
        hfc =>
        splitLegalToLeaves_wp target v4i32 hsupp (legalArg target a₂) a₁.val ha_val fun fa hfa =>
        splitLegalToLeaves_wp target v4i32 hsupp (legalArg target w₂) w₁.val hw_val fun fw hfw =>
        packLeavesToWords64_wp target hv v4i32 hsupp hfc fun wc hwc _ hwcl =>
        packLeavesToWords64_wp target hv v4i32 hsupp hfa fun wa hwa _ hwal =>
        packLeavesToWords64_wp target hv v4i32 hsupp hfw fun ww hww _ hwwl => ?_
      have hcw := opWp_words64_two wc (toBits v4i32 c₁.val) hwc (hwcl rfl)
      have haw := opWp_words64_two wa (toBits v4i32 a₁.val) hwa (hwal rfl)
      have hww' := opWp_words64_two ww (toBits v4i32 w₁.val) hww (hwwl rfl)
      refine words2ToDwords4_wp hcw.1 hcw.2 fun cd0 cd1 cd2 cd3 hcd0 hcd1 hcd2 hcd3 =>
        words2ToDwords4_wp haw.1 haw.2 fun ab0 ab1 ab2 ab3 hab0 hab1 hab2 hab3 =>
        words2ToDwords4_wp hww'.1 hww'.2 fun wk0 wk1 wk2 wk3 hwk0 hwk1 _ _ =>
        scalarSha256rnds2_wp hcd0 hcd1 hcd2 hcd3 hab0 hab1 hab2 hab3 hwk0 hwk1
          fun r0 r1 r2 r3 hr0 hr1 hr2 hr3 =>
          legalOp_sha256_tail_wp target hv hsupp hr0 hr1 hr2 hr3 hw hk
  | sha256msg1 =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    have hsupp := (Bool.and_eq_true _ _ |>.mp hsupp).1
    dsimp only [Op.wp, vals] at hw; dsimp only [legalOp]
    exact legalOp_sha256_msg_wp target hv hG .sha256msg1 Sha256.msg1
      (fun a b p => by simp only [OpCode.wp_sha256msg1])
      scalarSha256msg1
      (fun _ _ a0 a1 a2 a3 b0 _ _ _ ha0 ha1 ha2 ha3 hb0 _ _ _ k4 h =>
        scalarSha256msg1_wp ha0 ha1 ha2 ha3 hb0 h)
      hsupp ha hb hw hk
  | sha256msg2 =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    have hsupp := (Bool.and_eq_true _ _ |>.mp hsupp).1
    dsimp only [Op.wp, vals] at hw; dsimp only [legalOp]
    exact legalOp_sha256_msg_wp target hv hG .sha256msg2 Sha256.msg2
      (fun a b p => by simp only [OpCode.wp_sha256msg2])
      scalarSha256msg2
      (fun _ _ a0 a1 a2 a3 _ _ b2 b3 ha0 ha1 ha2 ha3 _ _ hb2 hb3 k4 h =>
        scalarSha256msg2_wp ha0 ha1 ha2 ha3 hb2 hb3 h)
      hsupp ha hb hw hk
  | fadd t | fsub t | fmul t | fdiv t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    first
    | exact legalOp_floatBin_wp target hG OpCode.fadd Float.Model.UnpackedFloat.add
        (fun u x y p => OpCode.wp_fadd u (x, y, ()) p) (fun _ => rfl) hsupp ha hb hw hk
    | exact legalOp_floatBin_wp target hG OpCode.fsub Float.Model.UnpackedFloat.sub
        (fun u x y p => OpCode.wp_fsub u (x, y, ()) p) (fun _ => rfl) hsupp ha hb hw hk
    | exact legalOp_floatBin_wp target hG OpCode.fmul Float.Model.UnpackedFloat.mul
        (fun u x y p => OpCode.wp_fmul u (x, y, ()) p) (fun _ => rfl) hsupp ha hb hw hk
    | exact legalOp_floatBin_wp target hG OpCode.fdiv Float.Model.UnpackedFloat.div
        (fun u x y p => OpCode.wp_fdiv u (x, y, ()) p) (fun _ => rfl) hsupp ha hb hw hk
  | ffma t =>
    rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩
    have ⟨ha, hb, hc'⟩ := trel3 hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_ffma] at hw
    dsimp only [legalOp]
    refine legalTernaryTree_wp target OpCode.ffma
      (fun u => target.vecFloatOpSupported (OpCode.ffma u) u)
      (fun x _ _ cont => cont x) (fun _ x _ _ cont => cont x)
      (fun fmt x y z cont => Expr.let_ (op3 (OpCode.ffma (Ty.float fmt)) x y z) fun (r, _) =>
        cont (Arg.var r))
      (onB := fun a _ _ q => q a) (onBi := fun _ a _ _ q => q a)
      (onF := fun fmt a b c q =>
        floatResultWp fmt (Float.Model.UnpackedFloat.fma fmt.format
          (unpackFloat fmt a) (unpackFloat fmt b) (unpackFloat fmt c)) q)
      (fun a' _ _ _ _ _ _ _ ha' _ _ hpre => hpre a' ha')
      (fun _ _ a' _ _ _ _ _ _ _ ha' _ _ hpre => hpre a' ha')
      ?_ ?_ (fun _ _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ _ hpq h => hpq _ h)
      (fun fmt _ _ _ _ _ hpq h => opWp_floatResultWp_mono fmt _ hpq h)
      t hsupp (legalArg target a₂) (legalArg target b₂) (legalArg target c₂) a₁.val b₁.val c₁.val
      (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)
        (valsTup_legalArg target hG hc')
      (fun res => k (res, ())) m ?_
    · intro fmt _ a' b' c' a b c cont m' ha' hb' hc'' hpre
      rw [wp_let, op3_wp_eq, OpCode.wp_ffma]
      change floatResultWp fmt (Float.Model.UnpackedFloat.fma fmt.format
        (unpackFloat fmt a'.val) (unpackFloat fmt b'.val) (unpackFloat fmt c'.val)) _
      rw [ha', hb', hc'']
      exact opWp_floatResultWp_mono fmt _ (fun res hres => hres (Arg.var res) rfl) hpre
    · intro u _ _ _ x y z p htr
      rw [OpCode.wp_ffma]
      exact opWp_float3_of_treeRel3 Float.Model.UnpackedFloat.fma u x y z p htr
    · exact opWp_treeRel3_float3 Float.Model.UnpackedFloat.fma t a₁.val b₁.val c₁.val _
        (opWp_liftFloatRel3_mono Float.Model.UnpackedFloat.fma t a₁.val b₁.val c₁.val
          (fun r hr => fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hr) hw)
  | fsqrt t =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_fsqrt] at hw
    dsimp only [legalOp]
    refine legalUnaryTree_wp target OpCode.fsqrt
      (fun u => target.vecFloatOpSupported (OpCode.fsqrt u) u)
      (fun x cont => cont x) (fun _ x cont => cont x)
      (fun fmt x cont => Expr.let_ (op1 (OpCode.fsqrt (Ty.float fmt)) x) fun (r, _) =>
        cont (Arg.var r))
      (onB := fun a q => q a) (onBi := fun _ a q => q a)
      (onF := fun fmt a q =>
        floatResultWp fmt (Float.Model.UnpackedFloat.sqrt fmt.format (unpackFloat fmt a)) q)
      (fun a' _ _ _ ha' hpre => hpre a' ha')
      (fun _ _ a' _ _ _ ha' hpre => hpre a' ha')
      ?_ ?_ (fun _ _ _ hpq h => hpq _ h) (fun _ _ _ _ hpq h => hpq _ h)
      (fun fmt _ _ _ hpq h => opWp_floatResultWp_mono fmt _ hpq h)
      t hsupp (legalArg target a₂) a₁.val (valsTup_legalArg target hG ha) (fun res => k (res, ()))
        m ?_
    · intro fmt _ a' a cont m' ha' hpre
      rw [wp_let, op1_wp_eq, OpCode.wp_fsqrt]
      change floatResultWp fmt
        (Float.Model.UnpackedFloat.sqrt fmt.format (unpackFloat fmt a'.val)) _
      rw [ha']
      exact opWp_floatResultWp_mono fmt _ (fun res hres => hres (Arg.var res) rfl) hpre
    · intro u _ _ _ x p htr
      rw [OpCode.wp_fsqrt]
      exact opWp_float1_of_treeRel1 Float.Model.UnpackedFloat.sqrt u x p htr
    · exact opWp_treeRel1_float1 Float.Model.UnpackedFloat.sqrt t a₁.val _
        (opWp_liftFloatRel1_mono Float.Model.UnpackedFloat.sqrt t a₁.val
          (fun r hr => fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hr) hw)
  | fneg t =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [Op.wp, vals] at hw; dsimp only [legalOp]
    exact legalOp_fnegAbs_wp target hG OpCode.fneg (fun {n} x => x ^^^ 1#n <<< (n - 1))
      (fun u x p => by simp only [OpCode.wp_fneg]) ha hsupp hw hk
  | fabs t =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [Op.wp, vals] at hw; dsimp only [legalOp]
    exact legalOp_fnegAbs_wp target hG OpCode.fabs (fun {n} x => x &&& ~~~(1#n <<< (n - 1)))
      (fun u x p => by simp only [OpCode.wp_fabs]) ha hsupp hw hk
  | fcmp o t m_ty hm =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    cases hm
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_fcmp] at hw
    dsimp only [legalOp]
    exact legalFCmpTree_wp target o t hsupp (legalArg target a₂) (legalArg target b₂)
      a₁.val b₁.val (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)
      (fun res => k (res, ())) m
      (fun res hres => hk (liftFCmp o t a₁.val b₁.val, ()) (res, ()) (TRel.cons hres TRel.nil) hw)
  | fptoui fmt n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    exact legalOp_wp_fptoui target hv hG ha hsupp hw hk
  | fptosi fmt n =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    exact legalOp_wp_fptosi target hv hG ha hsupp hw hk
  | uitofp n fmt =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_uitofp] at hw
    dsimp only [legalOp]
    have ha_val := valsTup_legalArg target hG ha
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ha_val ⊢
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩
    rw [hpa] at ha_val; dsimp only
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    simp only [Bool.and_eq_true] at hsupp
    have hs := opWp_widen_spec hv hsupp.2
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      rw [wp_let, op1_wp_eq, OpCode.wp_uitofp]; dsimp only
      have ha0 : a₁.val = 0#0 := Subsingleton.elim _ _
      have h0 : (0#(target.widenWidth 0)).toNat = (0#0).toNat := by simp
      rw [ha0, ← h0] at hw
      exact hk _ _ (TRel.cons (by rfl) TRel.nil) hw
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      rw [wp_let, op1_wp_eq, OpCode.wp_uitofp]; dsimp only
      have hp : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hs.2.1
      have htn : a'.val.toNat = a₁.val.toNat := by
        rw [haeq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.val.isLt hp)]
      rw [htn]
      exact hk _ _ (TRel.cons (by rfl) TRel.nil) hw
  | sitofp n fmt =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_sitofp] at hw
    dsimp only [legalOp]
    have ha_val := valsTup_legalArg target hG ha
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ha_val ⊢
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩
    rw [hpa] at ha_val; dsimp only
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    simp only [Bool.and_eq_true] at hsupp
    have hs := opWp_widen_spec hv hsupp.2
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      rw [wp_let, op1_wp_eq, OpCode.wp_sitofp]; dsimp only
      have ha0 : a₁.val = 0#0 := Subsingleton.elim _ _
      have hi0 : (0#(target.widenWidth 0)).toInt = (0#0).toInt := by
        simp [BitVec.toInt_zero]
      rw [ha0, ← hi0] at hw
      exact hk _ _ (TRel.cons (by rfl) TRel.nil) hw
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      refine emitSextToW_wp (Nat.pos_of_ne_zero hn0) hs.2.1 haeq fun sa hsa => ?_
      rw [wp_let, op1_wp_eq, OpCode.wp_sitofp]; dsimp only
      rw [hsa, opWp_signExtend_toInt hs.2.1]
      exact hk _ _ (TRel.cons (by rfl) TRel.nil) hw
  | fcvt fmt g => exact legalOp_fcvt_wp target hG fmt g hargs hw hk
  | vfcvt s d => exact legalOp_vfcvt_wp target hG s d hsupp hargs hw hk
  | prefetch h => exact legalOp_prefetch_wp target h hargs hw hk
  | pcmpMask o t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw; dsimp only [legalOp]
    exact legalOpPcmpMask_wp target hv hG o t hsupp ha hb hw hk
  | vmovemask t =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [Op.wp, vals] at hw; dsimp only [legalOp]
    exact legalOpVmovemask_wp target hv hG t hsupp ha hw hk
  | splat s v =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    rw [Bool.and_eq_true] at hsupp
    dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_splat] at hw
    dsimp only [legalOp, legalOpSplat]
    exact legalSplat_wp target s a₁.val (legalArg target a₂)
      (valsTup_legalArg target hG ha) v hsupp.2 _ m fun res hres =>
        hk _ _ (TRel.cons hres TRel.nil) hw
  | extractLane v e i =>
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩; have ha := trel1 hargs
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    rw [Bool.and_eq_true] at hsupp
    dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_extractLane] at hw
    dsimp only [legalOp, legalOpExtractLane]
    exact legalExtractLane_wp target e v hsupp.1 i (legalArg target a₂) a₁.val
      (valsTup_legalArg target hG ha) _ m fun res hres =>
        hk _ _ (TRel.cons hres TRel.nil) hw
  | insertLane v e i =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    rw [Bool.and_eq_true] at hsupp
    dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_insertLane] at hw
    dsimp only [legalOp, legalOpInsertLane]
    exact legalInsertLane_wp target e b₁.val (legalArg target b₂)
      (valsTup_legalArg target hG hb) v hsupp.1 i (legalArg target a₂) a₁.val
      (valsTup_legalArg target hG ha) _ m fun res hres =>
        hk _ _ (TRel.cons hres TRel.nil) hw
  | perm128 t imm =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw; rw [OpCode.wp_perm128] at hw
    dsimp only [legalOp, legalOpPerm128]
    exact legalPerm128_wp target imm t hsupp (legalArg target a₂) (legalArg target b₂)
      a₁.val b₁.val (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)
      _ m fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw
  | permd idxTy t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw; dsimp only [legalOp]
    exact legalOpPermd_wp target hv hG idxTy t hsupp ha hb hw hk
  | copy _ | declassify _ | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _
  | ternlog _ _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
  | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | cmp _ _ _ _ | select _
  | blend _ _ _ | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | addc _ | subb _
  | umulw _ | smulw _ => cases hpart

end LegalWp

end LeanQbe.T
