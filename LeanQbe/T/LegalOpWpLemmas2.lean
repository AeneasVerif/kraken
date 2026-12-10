module

public import LeanQbe.T.LegalOpWpLemmas2a

/-!
# Legalization `legalOp_wp` semantic preservation for all `OpCode`s (Part 3b)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

section LegalWp

private theorem opWp_ofNat_toNat {w k : Nat} (hk : k < w) :
    (BitVec.ofNat w k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk Nat.lt_two_pow_self)]

private theorem opWp_ofNat_toNat_mod {w k : Nat} (hk : k < w) :
    (BitVec.ofNat w k).toNat % w = k := by
  rw [opWp_ofNat_toNat hk, Nat.mod_eq_of_lt hk]

private theorem lift1_id : ∀ (t : Ty) (x : Val t), lift1 id id t x = x
  | .bool, _ | .bits _, _ | .float _, _ => rfl
  | .pair s u, (_, _) => Prod.ext (lift1_id s _) (lift1_id u _)

private theorem legalOp_bits1_zero_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {res : BitVec 0} {P : Tup Val [.bits 0] → Prop}
    {k : Tup (LVar target Val) [.bits 0] → Expr Val Cont rs}
    (hw : P (res, ()))
    (hk : ∀ (r : Tup Val [.bits 0]) (lr : Tup (LVar target Val) [.bits 0]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (k ((.imm (0#(target.widenWidth 0)), ()), ())) m := by
  refine hk _ _ (TRel.cons ?_ TRel.nil) hw
  have h0 : res = 0#0 := Subsingleton.elim _ _
  change (0#(target.widenWidth 0), ()) = (BitVec.setWidth (target.widenWidth 0) res, ())
  rw [h0]; congr 1

private theorem legalOp_fsh_widened_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} (hn_pos : 0 < n) (hn_lt : n < target.widenWidth n) (isLeft : Bool)
    {a₁ b₁ c₁ : BitVec n} {a' b' c' : Arg Val (.bits (target.widenWidth n))}
    (haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁)
    (hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁)
    (hceq : c'.val = BitVec.setWidth (target.widenWidth n) c₁)
    {outVal : BitVec n} {P : Tup Val [.bits n] → Prop} (hw : P (outVal, ()))
    (hwid : if isLeft then
        BitVec.setWidth n
          ((BitVec.setWidth (target.widenWidth n) a₁ <<<
              BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)) |||
           (BitVec.setWidth (target.widenWidth n) b₁ >>>
              (BitVec.ofNat (target.widenWidth n) n -
                BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)))) = outVal
      else
        BitVec.setWidth n
          ((BitVec.setWidth (target.widenWidth n) b₁ >>>
              BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)) |||
           (BitVec.setWidth (target.widenWidth n) a₁ <<<
              (BitVec.ofNat (target.widenWidth n) n -
                BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)))) = outVal)
    {k : Tup (LVar target Val) [.bits n] → Expr Val Cont rs}
    (hk : ∀ (r : Tup Val [.bits n]) (lr : Tup (LVar target Val) [.bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X
      (emitCountMod n (target.widenWidth n) c' fun cm =>
        Expr.let_ (op2 (OpCode.sub (.bits (target.widenWidth n)))
          (.imm (BitVec.ofNat (target.widenWidth n) n)) cm) fun (nc, ()) =>
        Expr.let_ (op2 (if isLeft then OpCode.shl (.bits (target.widenWidth n))
            else OpCode.lshr (.bits (target.widenWidth n)))
          (if isLeft then a' else b') cm) fun (lo, ()) =>
        Expr.let_ (op2 (if isLeft then OpCode.lshr (.bits (target.widenWidth n))
            else OpCode.shl (.bits (target.widenWidth n)))
          (if isLeft then b' else a') (.var nc)) fun (hi, ()) =>
        Expr.let_ (op2 (OpCode.or (.bits (target.widenWidth n))) (.var lo) (.var hi))
          fun (comb, ()) =>
        emitMaskToN n (target.widenWidth n) (.var comb) fun r => k ((r, ()), ())) m := by
  dsimp only [Tup, LVar, LegalTarget.legalTys] at k hk ⊢
  have hcn2w : c₁.toNat % n < 2 ^ target.widenWidth n :=
    Nat.lt_trans (Nat.mod_lt _ hn_pos) (Nat.lt_trans hn_lt Nat.lt_two_pow_self)
  have hn2w : n < 2 ^ target.widenWidth n := Nat.lt_trans hn_lt Nat.lt_two_pow_self
  have hm1 :
      (BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat % target.widenWidth n =
        (BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat := by
    rw [opWp_ofNat_toNat (Nat.lt_trans (Nat.mod_lt _ hn_pos) hn_lt),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hn_pos) hn_lt)]
  have hm2 : (BitVec.ofNat (target.widenWidth n) n -
      BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat % target.widenWidth n =
      (BitVec.ofNat (target.widenWidth n) n -
        BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat := by
    apply Nat.mod_eq_of_lt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn2w, Nat.mod_eq_of_lt hcn2w]
    have : c₁.toNat % n < n := Nat.mod_lt _ hn_pos
    rw [← Nat.sub_add_comm (Nat.le_of_lt hcn2w), Nat.add_sub_assoc (Nat.le_of_lt this),
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  refine emitCountMod_wp hn_pos hn_lt hceq fun cm hcm => ?_
  cases isLeft <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte] at hwid ⊢
  · rw [wp_let, op2_wp_eq, OpCode.wp_sub, wp_let, op2_wp_eq, OpCode.wp_lshr,
      wp_let, op2_wp_eq, OpCode.wp_shl, wp_let, op2_wp_eq, OpCode.wp_or]
    refine emitMaskToN_wp (Nat.le_of_lt hn_lt) rfl fun r hr => hk _ _ (TRel.cons ?_ TRel.nil) hw
    change (r.val, ()) = (BitVec.setWidth (target.widenWidth n) outVal, ())
    congr 1; rw [hr]; congr 1
    simp only [Arg.val_var, Arg.val_imm, lift2, haeq, hbeq, hcm]
    change BitVec.setWidth n
      ((BitVec.setWidth (target.widenWidth n) b₁ >>>
          ((BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat % target.widenWidth n)) |||
       (BitVec.setWidth (target.widenWidth n) a₁ <<<
          ((BitVec.ofNat (target.widenWidth n) n -
            BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat %
            target.widenWidth n))) = outVal
    rw [hm1, hm2]; exact hwid
  · rw [wp_let, op2_wp_eq, OpCode.wp_sub, wp_let, op2_wp_eq, OpCode.wp_shl,
      wp_let, op2_wp_eq, OpCode.wp_lshr, wp_let, op2_wp_eq, OpCode.wp_or]
    refine emitMaskToN_wp (Nat.le_of_lt hn_lt) rfl fun r hr => hk _ _ (TRel.cons ?_ TRel.nil) hw
    change (r.val, ()) = (BitVec.setWidth (target.widenWidth n) outVal, ())
    congr 1; rw [hr]; congr 1
    simp only [Arg.val_var, Arg.val_imm, lift2, haeq, hbeq, hcm]
    change BitVec.setWidth n
      ((BitVec.setWidth (target.widenWidth n) a₁ <<<
          ((BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat % target.widenWidth n)) |||
       (BitVec.setWidth (target.widenWidth n) b₁ >>>
          ((BitVec.ofNat (target.widenWidth n) n -
            BitVec.ofNat (target.widenWidth n) (c₁.toNat % n)).toNat %
            target.widenWidth n))) = outVal
    rw [hm1, hm2]; exact hwid

private theorem legalOp_mulw_tail_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} (hn_pos : 0 < n) (hn_lt : n < target.widenWidth n)
    (loOp hiOp : BitVec (target.widenWidth n)) (loRes hiRes : BitVec n)
    {P : Tup Val [.bits n, .bits n] → Prop} (hw : P (loRes, hiRes, ()))
    (hlo_eq : BitVec.setWidth n loOp = loRes)
    (hhi_eq : BitVec.setWidth n
      ((loOp >>> n) ||| (hiOp <<< (target.widenWidth n - n))) = hiRes)
    {k : Tup (LVar target Val) [.bits n, .bits n] → Expr Val Cont rs}
    (hk : ∀ (r : Tup Val [.bits n, .bits n]) (lr : Tup (LVar target Val) [.bits n, .bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X
      (emitMaskToN n (target.widenWidth n) (.var loOp) fun lo =>
        Expr.let_ (op2 (OpCode.lshr (.bits (target.widenWidth n))) (.var loOp)
          (.imm (BitVec.ofNat (target.widenWidth n) n))) fun (p1, ()) =>
        Expr.let_ (op2 (OpCode.shl (.bits (target.widenWidth n))) (.var hiOp)
          (.imm (BitVec.ofNat (target.widenWidth n) (target.widenWidth n - n)))) fun (p2, ()) =>
        Expr.let_ (op2 (OpCode.or (.bits (target.widenWidth n))) (.var p1) (.var p2))
          fun (hiComb, ()) =>
        emitMaskToN n (target.widenWidth n) (.var hiComb) fun hi =>
          k ((lo, ()), (hi, ()), ())) m := by
  have _ := hn_pos
  refine emitMaskToN_wp (Nat.le_of_lt hn_lt) rfl fun lo hlo => ?_
  rw [wp_let, op2_wp_eq, OpCode.wp_lshr, wp_let, op2_wp_eq, OpCode.wp_shl, wp_let, op2_wp_eq,
    OpCode.wp_or]
  refine emitMaskToN_wp (Nat.le_of_lt hn_lt) rfl fun hi hhi => ?_
  simp only [Arg.val_var] at hlo
  simp only [Arg.val_var, Arg.val_imm, lift2] at hhi
  have hm1 : (BitVec.ofNat (target.widenWidth n) n).toNat % target.widenWidth n = n :=
    opWp_ofNat_toNat_mod hn_lt
  have hm2 :
      (BitVec.ofNat (target.widenWidth n) (target.widenWidth n - n)).toNat %
        target.widenWidth n = target.widenWidth n - n :=
    opWp_ofNat_toNat_mod (Nat.sub_lt (Nat.lt_trans hn_pos hn_lt) hn_pos)
  refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
  · change (lo.val, ()) = (BitVec.setWidth (target.widenWidth n) loRes, ())
    congr 1; rw [hlo, hlo_eq]
  · change (hi.val, ()) = (BitVec.setWidth (target.widenWidth n) hiRes, ())
    congr 1; rw [hhi, hm1, hm2, hhi_eq]

private theorem legalOp_bits2_zero_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {r1 r2 : BitVec 0} {P : Tup Val [.bits 0, .bits 0] → Prop}
    {k : Tup (LVar target Val) [.bits 0, .bits 0] → Expr Val Cont rs}
    (hw : P (r1, r2, ()))
    (hk : ∀ (r : Tup Val [.bits 0, .bits 0]) (lr : Tup (LVar target Val) [.bits 0, .bits 0]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (k ((.imm (0#(target.widenWidth 0)), ()),
      (.imm (0#(target.widenWidth 0)), ()), ())) m := by
  have hzv : ∀ v : BitVec 0,
      (0#(target.widenWidth 0), ()) = (BitVec.setWidth (target.widenWidth 0) v, ()) := fun v => by
    rw [Subsingleton.elim v (0#0)]; apply Prod.ext; exact BitVec.eq_of_toNat_eq (by simp); rfl
  exact hk _ _ (TRel.cons (hzv _) (TRel.cons (hzv _) TRel.nil)) hw

private theorem signExtend_eq_setWidth_of_le {m n : Nat} (hnm : n ≤ m) (x : BitVec m) :
    x.signExtend n = x.setWidth n :=
  BitVec.signExtend_eq_setWidth_of_le x hnm

private theorem legalZextBits_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m' n : Nat} {m : Mem 64}
    (hsm : target.supportsTy (.bits m') = true) (hsn : target.supportsTy (.bits n) = true)
    (hmn : m' ≤ n) {a₁ : BitVec m'} {a' : Arg Val (.bits (target.widenWidth m'))}
    (haeq : a'.val = BitVec.setWidth (target.widenWidth m') a₁)
    {P : Tup Val [.bits n] → Prop} (hwP : P (BitVec.setWidth n a₁, ()))
    {k : Tup (LVar target Val) [.bits n] → Expr Val Cont rs}
    (hk : ∀ (r : Tup Val [.bits n]) (lr : Tup (LVar target Val) [.bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalZextBits target m' n a' k) m := by
  have hsm' := opWp_widen_spec hv hsm
  have hsn' := opWp_widen_spec hv hsn
  have hmono := opWp_widen_mono hv hsm hsn hmn
  dsimp only [legalZextBits]
  by_cases hm0 : m' = 0
  · subst hm0; simp only [beq_self_eq_true, ↓reduceIte]
    refine hk _ _ (TRel.cons ?_ TRel.nil) hwP
    have ha0 : a₁ = 0#0 := Subsingleton.elim _ _
    change (0#(target.widenWidth n), ()) =
      (BitVec.setWidth (target.widenWidth n) (BitVec.setWidth n a₁), ())
    rw [ha0]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  · simp only [beq_iff_eq, hm0, ↓reduceIte]
    by_cases heqw : target.widenWidth m' = target.widenWidth n
    · simp only [heqw, ↓reduceDIte]
      refine hk _ _ (TRel.cons ?_ TRel.nil) hwP
      change ((castArgBits heqw a').val, ()) =
        (BitVec.setWidth (target.widenWidth n) (BitVec.setWidth n a₁), ())
      rw [val_castArgBits]; congr 1; apply BitVec.eq_of_toNat_eq
      have hp1 : 2 ^ m' ≤ 2 ^ target.widenWidth m' := Nat.pow_le_pow_right (by omega) hsm'.2.1
      have hp2 : 2 ^ m' ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hmn
      have hp3 : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hsn'.2.1
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt hp2),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt (Nat.le_trans hp2 hp3))]
      have hcast : ∀ (k : Nat) (hk : target.widenWidth m' = k) (v : BitVec (target.widenWidth m')),
          (hk ▸ v).toNat = v.toNat := by intro k hk v; subst hk; rfl
      rw [hcast _ heqw a'.val, haeq, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt hp1)]
    · have hltw : target.widenWidth m' < target.widenWidth n := Nat.lt_of_le_of_ne hmono heqw
      simp only [heqw, ↓reduceDIte, hltw, ↓reduceIte]
      rw [wp_let, op1_wp_eq, OpCode.wp_zext]
      refine hk _ _ (TRel.cons ?_ TRel.nil) hwP
      dsimp only [Arg.val]
      change (BitVec.setWidth (target.widenWidth n) a'.val, ()) =
        (BitVec.setWidth (target.widenWidth n) (BitVec.setWidth n a₁), ())
      congr 1; apply BitVec.eq_of_toNat_eq
      have hp1 : 2 ^ m' ≤ 2 ^ target.widenWidth m' := Nat.pow_le_pow_right (by omega) hsm'.2.1
      have hp2 : 2 ^ m' ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hmn
      have hp3 : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hsn'.2.1
      have hp4 : 2 ^ target.widenWidth m' ≤ 2 ^ target.widenWidth n :=
        Nat.pow_le_pow_right (by omega) hmono
      rw [haeq, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt hp1),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt (Nat.le_trans hp1 hp4)),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt hp2),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt (Nat.le_trans hp2 hp3))]

private theorem legalTruncBits_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m' n : Nat} {m : Mem 64}
    (hsm : target.supportsTy (.bits m') = true) (hsn : target.supportsTy (.bits n) = true)
    (hnm : n ≤ m') {a₁ : BitVec m'} {a' : Arg Val (.bits (target.widenWidth m'))}
    (haeq : a'.val = BitVec.setWidth (target.widenWidth m') a₁)
    {P : Tup Val [.bits n] → Prop} (hwP : P (BitVec.setWidth n a₁, ()))
    {k : Tup (LVar target Val) [.bits n] → Expr Val Cont rs}
    (hk : ∀ (r : Tup Val [.bits n]) (lr : Tup (LVar target Val) [.bits n]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalTruncBits target m' n a' k) m := by
  have hsm' := opWp_widen_spec hv hsm
  have hsn' := opWp_widen_spec hv hsn
  have hmono := opWp_widen_mono hv hsn hsm hnm
  dsimp only [legalTruncBits]
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
    refine hk _ _ (TRel.cons ?_ TRel.nil) hwP
    have h0 : BitVec.setWidth 0 a₁ = 0#0 := Subsingleton.elim _ _
    change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
    rw [h0]; congr 1
  · simp only [beq_iff_eq, hn0, ↓reduceIte]
    have hstep1 : ∀ (cont : Arg Val (Ty.bits (target.widenWidth n)) → _),
        (∀ r : Arg Val (Ty.bits (target.widenWidth n)),
          BitVec.setWidth n r.val = BitVec.setWidth n a₁ → wp Γ Q X (cont r) m) →
        wp Γ Q X
          (if h : target.widenWidth n = target.widenWidth m' then cont (castArgBits h.symm a')
          else if target.widenWidth n < target.widenWidth m' then
            Expr.let_ (op1 (OpCode.trunc (target.widenWidth m') (target.widenWidth n)) a')
              fun (r, _) => cont (Arg.var r)
          else Expr.hlt) m := by
      intro cont hcont
      by_cases heqw : target.widenWidth n = target.widenWidth m'
      · simp only [heqw, ↓reduceDIte]
        apply hcont (castArgBits heqw.symm a')
        rw [val_castArgBits]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hcast :
          ∀ (k : Nat) (hk : target.widenWidth m' = k) (v : BitVec (target.widenWidth m')),
            (hk ▸ v).getLsbD i = v.getLsbD i := fun k hk v => getLsbD_eq_rec hk v i
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
          hcast _ heqw.symm a'.val, haeq, BitVec.getLsbD_setWidth,
          decide_eq_true (Nat.lt_of_lt_of_le hi (by rw [← heqw]; exact hsn'.2.1)), Bool.true_and]
      · have hltw : target.widenWidth n < target.widenWidth m' := Nat.lt_of_le_of_ne hmono heqw
        simp only [heqw, ↓reduceDIte, hltw, ↓reduceIte]
        rw [wp_let, op1_wp_eq, OpCode.wp_trunc]
        apply hcont (Arg.var _)
        simp only [Arg.val_var]
        rw [haeq, BitVec.setWidth_setWidth_of_le _ hsn'.2.1,
          BitVec.setWidth_setWidth_of_le _ (Nat.le_trans hnm hsm'.2.1)]
    refine hstep1 (fun r => emitMaskToN n (target.widenWidth n) r fun rm => k ((rm, ()), ()))
      fun r hr => ?_
    refine emitMaskToN_wp hsn'.2.1 rfl fun rm hrm => ?_
    refine hk _ _ (TRel.cons ?_ TRel.nil) hwP
    change (rm.val, ()) = (BitVec.setWidth (target.widenWidth n) (BitVec.setWidth n a₁), ())
    congr 1; rw [hrm, hr]

private theorem legalOp_declassify_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (t : Ty)
    {args₁ : Tup (Arg Val) [t]} {args₂ : Tup (Arg (LVar target Val)) [t]}
    (hargs : TRel (ArgRel G) args₁ args₂) (hsupp : target.supportsTy t = true)
    {P : Tup Val [t] → Prop}
    {k : Tup (LVar target Val) [t] → Expr Val Cont rs} {m : Mem 64}
    (hw : (Op.mk (.declassify t) args₁).wp P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun u x lv => valsTup lv = encodeVal target u x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target (Op.mk (.declassify t) args₂) k) m := by
  rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
  dsimp only [Op.wp, vals] at hw
  rw [OpCode.wp_declassify, ← lift1_id t a₁.val] at hw
  dsimp only [legalOp]
  refine legalUnaryTree_wp target OpCode.declassify (fun _ => true)
    (fun x cont => Expr.let_ (op1 (OpCode.declassify Ty.bool) x) fun (r, _) => cont (Arg.var r))
    (fun n x cont =>
      let w := target.widenWidth n
      Expr.let_ (op1 (OpCode.declassify (Ty.bits w)) x) fun (r, _) => cont (Arg.var r))
    (fun fmt x cont =>
      Expr.let_ (op1 (OpCode.declassify (Ty.float fmt)) x) fun (r, _) => cont (Arg.var r))
    (onB := fun a q => q a) (onBi := fun _ a q => q a) (onF := fun _ a q => q a)
    ?_ ?_ ?_ ?_ (fun _ _ _ hpq h => hpq _ h) (fun _ _ _ _ hpq h => hpq _ h)
      (fun _ _ _ _ hpq h => hpq _ h)
    t hsupp (legalArg target a₂) a₁.val (valsTup_legalArg target hG ha) (fun res => k (res, ())) m
    (opWp_treeRel1_lift1 id id (fun _ a q => q a)
      (fun _ _ _ h => h) t _ _ fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
  · intro x' x cont m' hx' hpre
    rw [wp_let, op1_wp_eq, OpCode.wp_declassify, hx']; exact hpre _ rfl
  · intro n _ x' x cont m' hx' hpre
    rw [wp_let, op1_wp_eq, OpCode.wp_declassify, hx']; exact hpre _ rfl
  · intro fmt _ x' x cont m' hx' hpre
    rw [wp_let, op1_wp_eq, OpCode.wp_declassify, hx']; exact hpre _ rfl
  · intro u _ _ _ x p htr
    rw [OpCode.wp_declassify, ← lift1_id u x]
    exact opWp_lift1_of_treeRel1 id id (fun _ a q => q a)
      (fun _ _ _ h => h) (fun _ _ _ _ hpq h => hpq _ h) u x p htr

theorem legalOp_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    {ts : List Ty} {op₁ : Op Val ts} {op₂ : Op (LVar target Val) ts}
    (hop : OpRel G op₁ op₂) (hsupp : target.supportsOpCode op₁.code = true)
    {P : Tup Val ts → Prop}
    {k : Tup (LVar target Val) ts → Expr Val Cont rs} {m : Mem 64}
    (hw : op₁.wp P)
    (hk : ∀ (r : Tup Val ts) (lr : Tup (LVar target Val) ts),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr →
      P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOp target op₂ k) m := by
  if hpart : isLegalOpPart2 op₁.code = true then
    exact legalOp_wp_part2 target hv hG hop hsupp hpart hw hk
  else
  rcases hop with ⟨code, hargs⟩; dsimp only at hsupp hw hpart
  cases code with
  | copy t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact hk _ _ (TRel.cons (valsTup_legalArg target hG ha) TRel.nil) hw
  | declassify t => exact legalOp_declassify_wp target hG t hargs hsupp hw hk
  | add t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_intBin_wp target hG OpCode.add (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 ^^ x2)
      (fun u x y p => OpCode.wp_add u (x, y, ()) p) (fun _ => rfl)
      (fun x y cont => Expr.let_ (op2 (OpCode.xor Ty.bool) x y) fun (r, _) => cont (Arg.var r))
      (fun a' b' a b cont m' ha' hb' hpre => by
        rw [wp_let, op2_wp_eq, OpCode.wp_xor, ha', hb']; exact hpre _ rfl)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.add (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_add]; simpa [lift2] using hpre))
      hsupp ha hb hw hk
  | sub t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_intBin_wp target hG OpCode.sub (fun {n} x1 x2 => x1 - x2) (fun x1 x2 => x1 ^^ x2)
      (fun u x y p => OpCode.wp_sub u (x, y, ()) p) (fun _ => rfl)
      (fun x y cont => Expr.let_ (op2 (OpCode.xor Ty.bool) x y) fun (r, _) => cont (Arg.var r))
      (fun a' b' a b cont m' ha' hb' hpre => by
        rw [wp_let, op2_wp_eq, OpCode.wp_xor, ha', hb']; exact hpre _ rfl)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.sub (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_sub]; simpa [lift2] using hpre))
      hsupp ha hb hw hk
  | mul t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_intBin_wp target hG OpCode.mul (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2)
      (fun u x y p => OpCode.wp_mul u (x, y, ()) p) (fun _ => rfl)
      (fun x y cont => Expr.let_ (op2 (OpCode.and Ty.bool) x y) fun (r, _) => cont (Arg.var r))
      (fun a' b' a b cont m' ha' hb' hpre => by
        rw [wp_let, op2_wp_eq, OpCode.wp_and, ha', hb']; exact hpre _ rfl)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.mul (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_mul]; simpa [lift2] using hpre))
      hsupp ha hb hw hk
  | neg t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_neg] at hw
    dsimp only [legalOp]
    refine legalUnaryTree_wp target OpCode.neg
      (fun u => target.vecIntOpSupported (OpCode.neg u) u false)
      (fun x cont => cont x)
      (fun n x cont => if (n == 0) = true then cont (Arg.imm 0#(target.widenWidth n)) else
        Expr.let_ (op1 (OpCode.neg (Ty.bits (target.widenWidth n))) x) fun (r, _) =>
          emitMaskToN n (target.widenWidth n) (Arg.var r) cont)
      (legalFloatBits1 fun w => .neg (.bits w))
      (onB := fun a q => q a) (onBi := fun _ a q => q (-a)) (onF := fun _ a q => q (-a))
      ?_ ?_ ?_ ?_ (fun _ _ _ hpq h => hpq _ h) (fun _ _ _ _ hpq h => hpq _ h)
        (fun _ _ _ _ hpq h => hpq _ h)
      t hsupp (legalArg target a₂) a₁.val (valsTup_legalArg target hG ha) (fun res => k (res, ()))
        m
      (opWp_treeRel1_lift1 (fun {n} x => -x) id (fun _ a q => q (-a)) (fun _ _ _ h => h) t _ _
        fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
    · intro x' x cont m' hx' hpre; exact hpre x' hx'
    · intro n hsn x' x cont m' hx' hpre
      have hs := opWp_widen_spec hv hsn
      dsimp only at hs ⊢
      by_cases hn0 : n = 0
      · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
        apply hpre (Arg.imm 0#(target.widenWidth 0))
        have h0 : (-x : BitVec 0) = 0#0 := Subsingleton.elim _ _
        rw [Arg.val_imm, h0]; apply BitVec.eq_of_toNat_eq; simp
      · simp only [beq_iff_eq, hn0, ↓reduceIte]
        rw [wp_let, op1_wp_eq, OpCode.wp_neg]; dsimp only
        refine emitMaskToN_wp hs.2.1 rfl fun r hr => ?_
        simp only [Arg.val_var, lift1] at hr
        apply hpre r
        rw [hr, hx', opWp_setWidth_neg hs.2.1 x]
    · intro fmt _ x' x cont m' hx' hpre
      exact legalFloatBits1_wp (fun w => .neg (.bits w)) fmt (fun a => -a)
        (fun a post => by simp [OpCode.wp_neg, lift1]) x' x hx' hpre
    · intro u _ _ _ x p htr
      rw [OpCode.wp_neg]
      exact opWp_lift1_of_treeRel1 (fun {n} x => -x) id (fun _ a q => q (-a))
        (fun _ _ _ h => h) (fun _ _ _ _ hpq h => hpq _ h) u x p htr
  | and t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_bitwiseBin_wp target hG OpCode.and (fun {n} x1 x2 => x1 &&& x2)
      (fun x1 x2 => x1 && x2)
      (fun u x y p => OpCode.wp_and u (x, y, ()) p) (fun _ => rfl) (fun _ => trivial) hsupp ha hb hw
        hk
  | or t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_bitwiseBin_wp target hG OpCode.or (fun {n} x1 x2 => x1 ||| x2)
      (fun x1 x2 => x1 || x2)
      (fun u x y p => OpCode.wp_or u (x, y, ()) p) (fun _ => rfl) (fun _ => trivial) hsupp ha hb hw
        hk
  | xor t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_bitwiseBin_wp target hG OpCode.xor (fun {n} x1 x2 => x1 ^^^ x2)
      (fun x1 x2 => x1 ^^ x2)
      (fun u x y p => OpCode.wp_xor u (x, y, ()) p) (fun _ => rfl) (fun _ => trivial) hsupp ha hb hw
        hk
  | not t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_not] at hw
    dsimp only [legalOp]
    refine legalUnaryTree_wp target OpCode.not
      (fun u => target.vecIntOpSupported (OpCode.not u) u false)
      (fun x cont => Expr.let_ (op1 (OpCode.not Ty.bool) x) fun (r, _) => cont (Arg.var r))
      (fun n x cont =>
        let w := target.widenWidth n
        if (n == 0) = true then cont (Arg.imm 0#w)
        else if (n == w) = true then Expr.let_ (op1 (OpCode.not (Ty.bits w)) x) fun (r, _) =>
          cont (Arg.var r)
        else Expr.let_ (op1 (OpCode.not (Ty.bits w)) x) fun (r, _) =>
          emitMaskToN n w (Arg.var r) cont)
      (fun fmt x cont =>
        if target.scalarFloatBitwise = true then Expr.let_ (op1 (OpCode.not (Ty.float fmt)) x)
          fun (r, _) => cont (Arg.var r)
        else
          let fw := fmt.width
          Expr.let_ (op1 (OpCode.bitcast (Ty.float fmt) (Ty.bits fw) rfl) x) fun (bx, _) =>
            Expr.let_ (op1 (OpCode.not (Ty.bits fw)) (Arg.var bx)) fun (br, _) =>
              Expr.let_ (op1 (OpCode.bitcast (Ty.bits fw) (Ty.float fmt) rfl) (Arg.var br))
                fun (r, _) =>
                cont (Arg.var r))
      (onB := fun a q => q (!a)) (onBi := fun _ a q => q (~~~a)) (onF := fun _ a q => q (~~~a))
      ?_ ?_ ?_ ?_ (fun _ _ _ hpq h => hpq _ h) (fun _ _ _ _ hpq h => hpq _ h)
        (fun _ _ _ _ hpq h => hpq _ h)
      t hsupp (legalArg target a₂) a₁.val (valsTup_legalArg target hG ha) (fun res => k (res, ())) m
      (opWp_treeRel1_lift1 (fun {n} x => ~~~x) (fun x => !x) (fun _ a q => q (~~~a))
        (fun _ _ _ h => h) t _ _ fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
    · intro x' x cont m' hx' hpre
      rw [wp_let, op1_wp_eq, OpCode.wp_not, hx']; exact hpre _ rfl
    · intro n hsn x' x cont m' hx' hpre
      have hs := opWp_widen_spec hv hsn
      dsimp only at hs ⊢
      by_cases hn0 : n = 0
      · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
        apply hpre (Arg.imm 0#(target.widenWidth 0))
        have h0 : (~~~x : BitVec 0) = 0#0 := Subsingleton.elim _ _
        rw [Arg.val_imm, h0]; apply BitVec.eq_of_toNat_eq; simp
      · simp only [beq_iff_eq, hn0, ↓reduceIte]
        split
        · next hnw =>
          rw [wp_let, op1_wp_eq, OpCode.wp_not]; dsimp only
          simp only [lift1]
          refine hpre _ ?_
          simp only [Arg.val_var]
          exact op1_setWidth_self (op := fun {k} (x : BitVec k) => ~~~x) hnw hx'
        · next _ =>
          rw [wp_let, op1_wp_eq, OpCode.wp_not]; dsimp only
          refine emitMaskToN_wp hs.2.1 rfl fun r hr => ?_
          simp only [Arg.val_var, lift1] at hr
          apply hpre r; rw [hr, hx', opWp_not_setWidth hs.2.1 x]
    · intro fmt _ x' x cont m' hx' hpre
      dsimp only
      split
      · rw [wp_let, op1_wp_eq, OpCode.wp_not, hx']; exact hpre _ rfl
      · rw [wp_let, op1_wp_eq, OpCode.wp_bitcast, wp_let, op1_wp_eq, OpCode.wp_not,
          wp_let, op1_wp_eq, OpCode.wp_bitcast]
        apply hpre (Arg.var _)
        simp only [Arg.val_var, toBits, ofBits, lift1, BitVec.cast_eq]
        rw [hx']
    · intro u _ _ _ x p htr
      rw [OpCode.wp_not]
      exact opWp_lift1_of_treeRel1 (fun {n} x => ~~~x) (fun x => !x) (fun _ a q => q (~~~a))
        (fun _ _ _ h => h) (fun _ _ _ _ hpq h => hpq _ h) u x p htr
  | ternlog t imm =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_ternlog] at hw
    dsimp only [legalOp]
    refine legalTernaryTree_wp target (fun u => OpCode.ternlog u imm)
      (fun u => target.vecIntOpSupported (OpCode.ternlog u imm) u false)
      (fun x y z cont => emitTernlogBool x y z imm cont)
      (fun n x y z cont =>
        let w := target.widenWidth n
        if (n == 0) = true then cont (Arg.imm 0#w)
        else if target.scalarTernlog = true then
          Expr.let_ (op3 (OpCode.ternlog (Ty.bits w) imm) x y z) fun (r, _) =>
            emitMaskToN n w (Arg.var r) cont
        else emitTernlogBits w x y z imm fun r => emitMaskToN n w r cont)
      (fun fmt x y z cont =>
        if (target.scalarFloatBitwise && target.scalarTernlog) = true then
          Expr.let_ (op3 (OpCode.ternlog (Ty.float fmt) imm) x y z) fun (r, _) => cont (Arg.var r)
        else
          let fw := fmt.width
          Expr.let_ (op1 (OpCode.bitcast (Ty.float fmt) (Ty.bits fw) rfl) x) fun (bx, _) =>
            Expr.let_ (op1 (OpCode.bitcast (Ty.float fmt) (Ty.bits fw) rfl) y) fun (by_, _) =>
              Expr.let_ (op1 (OpCode.bitcast (Ty.float fmt) (Ty.bits fw) rfl) z) fun (bz, _) =>
                (if target.scalarTernlog = true then fun cc =>
                  Expr.let_
                    (op3 (OpCode.ternlog (Ty.bits fw) imm) (Arg.var bx) (Arg.var by_) (Arg.var bz))
                    fun (br, _) => cc (Arg.var br)
                else emitTernlogBits fw (Arg.var bx) (Arg.var by_) (Arg.var bz) imm) fun br =>
                  Expr.let_ (op1 (OpCode.bitcast (Ty.bits fw) (Ty.float fmt) rfl) br) fun (r, _) =>
                    cont (Arg.var r))
      (onB := fun a b c q => q (ternaryLogicBool a b c imm))
      (onBi := fun _ a b c q => q (ternaryLogic a b c imm))
      (onF := fun _ a b c q => q (ternaryLogic a b c imm))
      ?_ ?_ ?_ ?_ (fun _ _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ _ hpq h => hpq _ h)
        (fun _ _ _ _ _ _ hpq h => hpq _ h)
      t hsupp (legalArg target a₂) (legalArg target b₂) (legalArg target c₂) a₁.val b₁.val c₁.val
      (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)
        (valsTup_legalArg target hG hc')
      (fun res => k (res, ())) m
      (opWp_treeRel3_lift3 (fun {n} x y z => ternaryLogic x y z imm)
        (fun x y z => ternaryLogicBool x y z imm) t _ _ _ _
        fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
    · intro a' b' c' a b c cont m' ha' hb' hc'' hpre
      exact emitTernlogBool_wp a' b' c' imm fun r hr => hpre r (by simpa [ha', hb', hc''] using hr)
    · intro n hsn a' b' c' a b c cont m' ha' hb' hc'' hpre
      have hs := opWp_widen_spec hv hsn
      dsimp only at hs ⊢
      by_cases hn0 : n = 0
      · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
        apply hpre (Arg.imm 0#(target.widenWidth 0))
        have h0 : ternaryLogic a b c imm = 0#0 := Subsingleton.elim _ _
        rw [Arg.val_imm, h0]; apply BitVec.eq_of_toNat_eq; simp
      · simp only [beq_iff_eq, hn0, ↓reduceIte]
        split
        · rw [wp_let, op3_wp_eq, OpCode.wp_ternlog]; dsimp only
          refine emitMaskToN_wp hs.2.1 rfl fun r hr => ?_
          simp only [Arg.val_var, lift3] at hr
          apply hpre r; rw [hr, ha', hb', hc'']
          exact congrArg (BitVec.setWidth _) (opWp_ternaryLogic_setWidth hs.2.1 a b c imm)
        · refine emitTernlogBits_wp a' b' c' imm fun r1 hr1 =>
            emitMaskToN_wp hs.2.1 rfl fun r hr => ?_
          apply hpre r; rw [hr, hr1, ha', hb', hc'']
          exact congrArg (BitVec.setWidth _) (opWp_ternaryLogic_setWidth hs.2.1 a b c imm)
    · intro fmt _ a' b' c' a b c cont m' ha' hb' hc'' hpre
      dsimp only
      split
      · rw [wp_let, op3_wp_eq, OpCode.wp_ternlog, ha', hb', hc'']
        exact hpre _ rfl
      · rw [wp_let, op1_wp_eq, OpCode.wp_bitcast, wp_let, op1_wp_eq, OpCode.wp_bitcast,
          wp_let, op1_wp_eq, OpCode.wp_bitcast]
        split
        · rw [wp_let, op3_wp_eq, OpCode.wp_ternlog, wp_let, op1_wp_eq, OpCode.wp_bitcast]
          apply hpre (Arg.var _)
          simp only [Arg.val_var, toBits, ofBits, lift3, BitVec.cast_eq]
          rw [ha', hb', hc'']
        · refine emitTernlogBits_wp _ _ _ imm fun br hbr => ?_
          rw [wp_let, op1_wp_eq, OpCode.wp_bitcast]
          apply hpre (Arg.var _)
          simp only [Arg.val_var, toBits, ofBits, BitVec.cast_eq] at hbr ⊢
          rw [hbr, ha', hb', hc'']
    · intro u _ _ _ x y z p htr
      rw [OpCode.wp_ternlog]
      exact opWp_lift3_of_treeRel3 (fun {n} x y z => ternaryLogic x y z imm)
        (fun x y z => ternaryLogicBool x y z imm) u x y z p htr
  | shl t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_shiftBin_wp target hG OpCode.shl (fun {n} x y => x <<< (y.toNat % n))
      (fun u x y p => OpCode.wp_shl u (x, y, ()) p)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.shl (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_shl]; simpa [lift2] using hpre))
      (fun _ _ _ _ hsk => by cases hsk)
      (fun u c w s _ hunif x => opWp_shl_uniformShift u c w s hunif x)
      hsupp ha hb hw hk
  | lshr t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_shiftBin_wp target hG OpCode.lshr (fun {n} x y => x >>> (y.toNat % n))
      (fun u x y p => OpCode.wp_lshr u (x, y, ()) p)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.lshr (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_lshr]; simpa [lift2] using hpre))
      (fun _ _ _ _ hsk => by cases hsk) (fun _ _ _ _ hsk => by cases hsk)
      hsupp ha hb hw hk
  | ashr t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_shiftBin_wp target hG OpCode.ashr (fun {n} x y => x.sshiftRight (y.toNat % n))
      (fun u x y p => OpCode.wp_ashr u (x, y, ()) p)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.ashr (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_ashr]; simpa [lift2] using hpre))
      (fun _ _ _ _ hsk => by cases hsk) (fun _ _ _ _ hsk => by cases hsk)
      hsupp ha hb hw hk
  | rotl t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_shiftBin_wp target hG OpCode.rotl (fun {n} x y => x.rotateLeft (y.toNat % n))
      (fun u x y p => OpCode.wp_rotl u (x, y, ()) p)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.rotl (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_rotl]; simpa [lift2] using hpre))
      (fun u c w s _ hunif x => opWp_rotl_uniformShift u c w s hunif x)
      (fun _ _ _ _ hsk => by cases hsk)
      hsupp ha hb hw hk
  | rotr t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [legalOp]
    exact legalOp_shiftBin_wp target hG OpCode.rotr (fun {n} x y => x.rotateRight (y.toNat % n))
      (fun u x y p => OpCode.wp_rotr u (x, y, ()) p)
      (fun n hsn a' b' a b cont m' ha' hb' hpre =>
        legalBitsArith_wp target hsn (OpCode.rotr (Ty.bits n)) trivial a' b' a b ha' hb'
          (by dsimp only [Op.wp, vals]; rw [OpCode.wp_rotr]; simpa [lift2] using hpre))
      (fun _ _ _ _ hsk => by cases hsk) (fun _ _ _ _ hsk => by cases hsk)
      hsupp ha hb hw hk
  | fshl n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_fshl] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    have hb_val := valsTup_legalArg target hG hb
    have hc_val := valsTup_legalArg target hG hc'
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩
    rcases hpc : legalArg target c₂ with ⟨c', ⟨⟩⟩
    rw [hpa] at ha_val; rw [hpb] at hb_val; rw [hpc] at hc_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hceq : c'.val = BitVec.setWidth (target.widenWidth n) c₁.val := (Prod.mk.inj hc_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact legalOp_bits1_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op3_wp_eq, OpCode.wp_fshl]; dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        exact op3_setWidth_self
          (op := fun {k} (x y z : BitVec k) => BitVec.extractLsb' k k ((x ++ y) <<< (z.toNat % k)))
          hnw haeq hbeq hceq
      · next hnw =>
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hn_lt : n < target.widenWidth n := Nat.lt_of_le_of_ne hs.2.1 hnw
        refine legalOp_fsh_widened_wp target hn_pos hn_lt true haeq hbeq hceq hw ?_ hk
        simp only [eq_self, ↓reduceIte]
        simpa [opWp_ofNat_toNat (Nat.lt_trans (Nat.mod_lt _ hn_pos) hn_lt)] using
          opWp_fshl_widened hn_pos hn_lt a₁.val b₁.val c₁.val
  | fshr n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_fshr] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    have hb_val := valsTup_legalArg target hG hb
    have hc_val := valsTup_legalArg target hG hc'
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩
    rcases hpc : legalArg target c₂ with ⟨c', ⟨⟩⟩
    rw [hpa] at ha_val; rw [hpb] at hb_val; rw [hpc] at hc_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hceq : c'.val = BitVec.setWidth (target.widenWidth n) c₁.val := (Prod.mk.inj hc_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact legalOp_bits1_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op3_wp_eq, OpCode.wp_fshr]; dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        exact op3_setWidth_self
          (op := fun {k} (x y z : BitVec k) => BitVec.extractLsb' 0 k ((x ++ y) >>> (z.toNat % k)))
          hnw haeq hbeq hceq
      · next hnw =>
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hn_lt : n < target.widenWidth n := Nat.lt_of_le_of_ne hs.2.1 hnw
        refine legalOp_fsh_widened_wp target hn_pos hn_lt false haeq hbeq hceq hw ?_ hk
        simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [opWp_ofNat_toNat (Nat.lt_trans (Nat.mod_lt _ hn_pos) hn_lt)] using
          opWp_fshr_widened hn_pos hn_lt a₁.val b₁.val c₁.val
  | bswap t =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_bswap] at hw
    dsimp only [legalOp]
    exact legalBswapTree_wp target hv t hsupp (legalArg target a₂) a₁.val
      (valsTup_legalArg target hG ha) fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw
  | clz n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_clz] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact legalOp_bits1_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op1_wp_eq, OpCode.wp_clz]; dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (a'.val.clz, ()) = (BitVec.setWidth (target.widenWidth n) a₁.val.clz, ())
        congr 1; exact op1_setWidth_self hnw haeq
      · next hnw =>
        rw [wp_let, op1_wp_eq, OpCode.wp_clz, wp_let, op2_wp_eq, OpCode.wp_sub]
        dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) a₁.val.clz, ())
        congr 1
        simp only [Arg.val_var, Arg.val_imm, lift2, haeq]
        exact opWp_clz_widened (Nat.pos_of_ne_zero hn0) (Nat.lt_of_le_of_ne hs.2.1 hnw) a₁.val
  | cls n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_cls] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact legalOp_bits1_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op1_wp_eq, OpCode.wp_cls]; dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        exact op1_setWidth_self
          (op := fun {k} (x : BitVec k) => (if x.msb = true then (~~~x).clz else x.clz) - 1#k)
          hnw haeq
      · next hnw =>
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hn_lt : n < target.widenWidth n := Nat.lt_of_le_of_ne hs.2.1 hnw
        refine emitSextToW_wp hn_pos hs.2.1 haeq fun sa hsa => ?_
        rw [wp_let, op1_wp_eq, OpCode.wp_cls, wp_let, op2_wp_eq, OpCode.wp_sub]
        dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        simp only [Arg.val_var, Arg.val_imm, lift2, hsa]
        exact opWp_cls_widened hn_pos hn_lt a₁.val
  | rbit n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_rbit] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact legalOp_bits1_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op1_wp_eq, OpCode.wp_rbit]; dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1; exact op1_setWidth_self hnw haeq
      · next hnw =>
        rw [wp_let, op1_wp_eq, OpCode.wp_rbit, wp_let, op2_wp_eq, OpCode.wp_lshr]
        dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        simp only [Arg.val_var, Arg.val_imm, lift2, haeq]
        have hmod := opWp_ofNat_toNat_mod (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn0)
          hs.2.1) (Nat.pos_of_ne_zero hn0) : target.widenWidth n - n < target.widenWidth n)
        rw [hmod]
        exact opWp_rbit_widened (Nat.pos_of_ne_zero hn0) (Nat.lt_of_le_of_ne hs.2.1 hnw) a₁.val
  | ctz n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_ctz] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact legalOp_bits1_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op1_wp_eq, OpCode.wp_ctz]; dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        exact op1_setWidth_self (op := fun {k} (x : BitVec k) => x.reverse.clz) hnw haeq
      · next hnw =>
        rw [wp_let, op2_wp_eq, OpCode.wp_or, wp_let, op1_wp_eq, OpCode.wp_ctz]
        dsimp only
        refine hk _ _ (TRel.cons ?_ TRel.nil) hw
        change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
        congr 1
        simp only [Arg.val_var, Arg.val_imm, lift2, haeq]
        exact opWp_ctz_widened (Nat.pos_of_ne_zero hn0) (Nat.lt_of_le_of_ne hs.2.1 hnw) a₁.val
  | popcnt n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_popcnt] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      exact legalOp_bits1_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      rw [wp_let, op1_wp_eq, OpCode.wp_popcnt]; dsimp only
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      change (_, ()) = (BitVec.setWidth (target.widenWidth n) a₁.val.cpop, ())
      congr 1; rw [haeq]; exact opWp_popcnt_widened hs.2.1 a₁.val
  | cmp o t m_ty hm =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩;
      rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    cases hm
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_cmp] at hw
    dsimp only [legalOp]
    exact legalCmpTree_wp target o t hsupp (legalArg target a₂) (legalArg target b₂)
      a₁.val b₁.val (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)
      (fun res => k (res, ())) m
      (fun res hres => hk (liftCmp (fun {n} => o.evalBits) o.evalBool t a₁.val b₁.val, ())
        (res, ()) (TRel.cons hres TRel.nil) hw)
  | select t =>
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_select] at hw
    dsimp only [legalOp]
    have hc_val := valsTup_legalArg target hG hc'
    rcases hpc : legalArg target c₂ with ⟨c', ⟨⟩⟩; rw [hpc] at hc_val
    have hceq : c'.val = c₁.val := (Prod.mk.inj hc_val).1
    exact legalSelectTree_wp target c' c₁.val hceq t hsupp (legalArg target a₂) (legalArg target b₂)
      a₁.val b₁.val (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)
      (fun res => k (res, ())) m
      (fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw)
  | blend t m_ty hm =>
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    cases hm
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_blend] at hw
    dsimp only [legalOp]
    exact legalBlendTree_wp target t hsupp (legalArg target c₂) (legalArg target a₂)
      (legalArg target b₂)
      c₁.val a₁.val b₁.val (valsTup_legalArg target hG hc') (valsTup_legalArg target hG ha)
      (valsTup_legalArg target hG hb) (fun res => k (res, ())) m
      (fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw)
  | zext m' n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_zext] at hw
    dsimp only [legalOp]
    have ha_val := valsTup_legalArg target hG ha
    split
    · next a' hpa =>
      dsimp only [Tup, LVar, LegalTarget.legalTys] at k ha_val ⊢
      rw [hpa] at ha_val
      have haeq : a'.val = BitVec.setWidth (target.widenWidth m') a₁.val := (Prod.mk.inj ha_val).1
      dsimp only [LegalTarget.supportsOpCode] at hsupp
      simp only [Bool.and_eq_true] at hsupp
      by_cases hgt : m' > n
      · simp only [hgt, ↓reduceIte]
        exact legalTruncBits_wp target hv hsupp.1 hsupp.2 (by omega) haeq hw hk
      · simp only [hgt, ↓reduceIte]
        exact legalZextBits_wp target hv hsupp.1 hsupp.2 (by omega) haeq hw hk
  | sext m' n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_sext] at hw
    dsimp only [legalOp]
    have ha_val := valsTup_legalArg target hG ha
    split
    · next a' hpa =>
      dsimp only [Tup, LVar, LegalTarget.legalTys] at k ha_val ⊢
      rw [hpa] at ha_val
      have haeq : a'.val = BitVec.setWidth (target.widenWidth m') a₁.val := (Prod.mk.inj ha_val).1
      dsimp only [LegalTarget.supportsOpCode] at hsupp
      simp only [Bool.and_eq_true] at hsupp
      by_cases hgt : m' > n
      · simp only [hgt, ↓reduceIte]
        rw [signExtend_eq_setWidth_of_le (by omega)] at hw
        exact legalTruncBits_wp target hv hsupp.1 hsupp.2 (by omega) haeq hw hk
      · have hmn : m' ≤ n := by omega
        simp only [hgt, ↓reduceIte]
        have hsm := opWp_widen_spec hv hsupp.1
        have hsn := opWp_widen_spec hv hsupp.2
        have hmono := opWp_widen_mono hv hsupp.1 hsupp.2 hmn
        by_cases hm0 : m' = 0
        · subst hm0; simp only [beq_self_eq_true, ↓reduceIte]
          refine hk _ _ (TRel.cons ?_ TRel.nil) hw
          have ha0 : a₁.val = 0#0 := Subsingleton.elim _ _
          change (0#(target.widenWidth n), ()) =
            (BitVec.setWidth (target.widenWidth n) (BitVec.signExtend n a₁.val), ())
          rw [ha0]
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rfl)]; simp
        · simp only [beq_iff_eq, hm0, ↓reduceIte]
          have hm_pos : 0 < m' := Nat.pos_of_ne_zero hm0
          refine emitSextToW_wp hm_pos hsm.2.1 haeq fun sx hsx => ?_
          have hstep2 : ∀ (cont : Arg Val (Ty.bits (target.widenWidth n)) → _),
              (∀ r : Arg Val (Ty.bits (target.widenWidth n)),
                r.val = BitVec.signExtend (target.widenWidth n) a₁.val → wp Γ Q X (cont r) m) →
              wp Γ Q X (if h : target.widenWidth m' = target.widenWidth n then
                  cont (castArgBits h sx)
                else if target.widenWidth m' < target.widenWidth n then
                  Expr.let_ (op1 (OpCode.sext (target.widenWidth m') (target.widenWidth n)) sx)
                    fun (r, _) => cont (Arg.var r)
                else Expr.hlt) m := by
            intro cont hcont
            by_cases heqw : target.widenWidth m' = target.widenWidth n
            · simp only [heqw, ↓reduceDIte]
              apply hcont (castArgBits heqw sx)
              rw [val_castArgBits, hsx]
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              rw [getLsbD_eq_rec heqw, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend,
                decide_eq_true hi, decide_eq_true (by rw [heqw]; exact hi)]
            · have hltw : target.widenWidth m' < target.widenWidth n :=
                Nat.lt_of_le_of_ne hmono heqw
              simp only [heqw, ↓reduceDIte, hltw, ↓reduceIte]
              rw [wp_let, op1_wp_eq, OpCode.wp_sext]
              apply hcont (Arg.var _)
              simp only [Arg.val_var]
              rw [hsx]
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              simp only [BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and]
              by_cases him : i < target.widenWidth m'
              · simp [him]
              · have hlast : target.widenWidth m' - 1 < target.widenWidth m' := by omega
                have hmsb_eq : (BitVec.signExtend (target.widenWidth m') a₁.val).msb = a₁.val.msb :=
                  by
                  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend, decide_eq_true hlast,
                    Bool.true_and]
                  by_cases hlastm : target.widenWidth m' - 1 < m'
                  · have heqm : target.widenWidth m' - 1 = m' - 1 := by omega
                    simp only [heqm, ← BitVec.msb_eq_getLsbD_last, ite_self]
                  · simp only [hlastm, ↓reduceIte]
                have him' : ¬ i < m' := by omega
                simp [him, him', hmsb_eq]
          refine hstep2 (fun r => emitMaskToN n (target.widenWidth n) r fun rm => k ((rm, ()), ()))
            fun r hr => ?_
          refine emitMaskToN_wp hsn.2.1 rfl fun rm hrm => ?_
          refine hk _ _ (TRel.cons ?_ TRel.nil) hw
          change (rm.val, ()) =
            (BitVec.setWidth (target.widenWidth n) (BitVec.signExtend n a₁.val), ())
          congr 1; rw [hrm, hr]; congr 1
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
            BitVec.getLsbD_signExtend, decide_eq_true (Nat.lt_of_lt_of_le hi hsn.2.1)]
  | trunc m' n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_trunc] at hw
    dsimp only [legalOp]
    have ha_val := valsTup_legalArg target hG ha
    split
    · next a' hpa =>
      dsimp only [Tup, LVar, LegalTarget.legalTys] at k ha_val ⊢
      rw [hpa] at ha_val
      have haeq : a'.val = BitVec.setWidth (target.widenWidth m') a₁.val := (Prod.mk.inj ha_val).1
      dsimp only [LegalTarget.supportsOpCode] at hsupp
      simp only [Bool.and_eq_true] at hsupp
      by_cases hgt : n > m'
      · simp only [hgt, ↓reduceIte]
        exact legalZextBits_wp target hv hsupp.1 hsupp.2 (by omega) haeq hw hk
      · simp only [hgt, ↓reduceIte]
        exact legalTruncBits_wp target hv hsupp.1 hsupp.2 (by omega) haeq hw hk
  | ofBool n =>
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_ofBool] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have hc_val := valsTup_legalArg target hG hc'
    rcases hpc : legalArg target c₂ with ⟨c', ⟨⟩⟩; rw [hpc] at hc_val
    have hceq : c'.val = c₁.val := (Prod.mk.inj hc_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      have h0 : BitVec.ofNat 0 c₁.val.toNat = 0#0 := Subsingleton.elim _ _
      change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
      rw [h0]; congr 1
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      rw [wp_let, op1_wp_eq, OpCode.wp_ofBool]; dsimp only
      refine hk _ _ (TRel.cons ?_ TRel.nil) hw
      change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
      congr 1; simp only [Arg.val_var, hceq]; apply BitVec.eq_of_toNat_eq
      have hcc : c₁.val.toNat ≤ 1 := by cases c₁.val <;> simp
      have hpn : 1 < 2 ^ n := Nat.one_lt_pow hn0 (by omega)
      have hpw : 2 ^ n ≤ 2 ^ target.widenWidth n := Nat.pow_le_pow_right (by omega) hs.2.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | addc n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_addc] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    have hb_val := valsTup_legalArg target hG hb
    have hc_val := valsTup_legalArg target hG hc'
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
    rcases hpc : legalArg target c₂ with ⟨c', ⟨⟩⟩; rw [hpc] at hc_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hceq : c'.val = c₁.val := (Prod.mk.inj hc_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
      · change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
        have h0 : a₁.val + b₁.val + BitVec.ofNat 0 c₁.val.toNat = 0#0 := Subsingleton.elim _ _
        rw [h0]; congr 1
      · change (c'.val, ()) = (decide (2 ^ 0 ≤ a₁.val.toNat + b₁.val.toNat + c₁.val.toNat), ())
        have ha0 : a₁.val.toNat = 0 := by have := a₁.val.isLt; omega
        have hb0 : b₁.val.toNat = 0 := by have := b₁.val.isLt; omega
        rw [hceq, ha0, hb0]; cases c₁.val <;> rfl
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op3_wp_eq, OpCode.wp_addc]; dsimp only
        have hp : 2 ^ n = 2 ^ target.widenWidth n := by rw [← hnw]
        have ha_nat : a'.val.toNat = a₁.val.toNat := by
          rw [haeq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by simpa [← hp] using a₁.val.isLt)]
        have hb_nat : b'.val.toNat = b₁.val.toNat := by
          rw [hbeq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by simpa [← hp] using b₁.val.isLt)]
        refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
        · change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; simp only [Arg.val_var]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, ha_nat, hb_nat, hceq,
            BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, ← hp,
              Nat.mod_mod]
        · change (decide _, ()) = (decide _, ())
          congr 1; simp only [hp, ha_nat, hb_nat, hceq]
      · next hnw =>
        rw [wp_let, op1_wp_eq, OpCode.wp_ofBool, wp_let, op2_wp_eq, OpCode.wp_add, wp_let,
          op2_wp_eq, OpCode.wp_add]
        refine emitMaskToN_wp hs.2.1 rfl fun s hs_eq => ?_
        rw [wp_let, op2_wp_eq, OpCode.wp_cmp]
        simp only [Arg.val_var, Arg.val_imm, lift2, liftCmp, CmpOp.evalBits] at hs_eq ⊢
        have hwid := opWp_addc_widened (Nat.pos_of_ne_zero hn0) (Nat.lt_of_le_of_ne hs.2.1 hnw)
          a₁.val b₁.val c₁.val
        refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
        · change (s.val, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; rw [hs_eq, haeq, hbeq, hceq, hwid.1]
        · change (BitVec.ule (1#(target.widenWidth n) <<< n) _, ()) = (_, ())
          congr 1; rw [haeq, hbeq, hceq]; exact hwid.2
  | subb n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩
    rcases hargs with _ | @⟨_, _, c₁, c₂, _, _, hc', hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_subb] at hw
    dsimp only [legalOp]
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k ⊢
    have ha_val := valsTup_legalArg target hG ha
    have hb_val := valsTup_legalArg target hG hb
    have hc_val := valsTup_legalArg target hG hc'
    rcases hpa : legalArg target a₂ with ⟨a', ⟨⟩⟩; rw [hpa] at ha_val
    rcases hpb : legalArg target b₂ with ⟨b', ⟨⟩⟩; rw [hpb] at hb_val
    rcases hpc : legalArg target c₂ with ⟨c', ⟨⟩⟩; rw [hpc] at hc_val
    have haeq : a'.val = BitVec.setWidth (target.widenWidth n) a₁.val := (Prod.mk.inj ha_val).1
    have hbeq : b'.val = BitVec.setWidth (target.widenWidth n) b₁.val := (Prod.mk.inj hb_val).1
    have hceq : c'.val = c₁.val := (Prod.mk.inj hc_val).1
    have hs := opWp_widen_spec hv hsupp
    dsimp only [Tup, LVar, LegalTarget.legalTys] at k hs ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte]
      refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
      · change (0#(target.widenWidth 0), ()) = (BitVec.setWidth _ _, ())
        have h0 : a₁.val - b₁.val - BitVec.ofNat 0 c₁.val.toNat = 0#0 := Subsingleton.elim _ _
        rw [h0]; congr 1
      · change (c'.val, ()) = (decide (a₁.val.toNat < b₁.val.toNat + c₁.val.toNat), ())
        have ha0 : a₁.val.toNat = 0 := by have := a₁.val.isLt; omega
        have hb0 : b₁.val.toNat = 0 := by have := b₁.val.isLt; omega
        rw [hceq, ha0, hb0]; cases c₁.val <;> rfl
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op3_wp_eq, OpCode.wp_subb]; dsimp only
        have hp : 2 ^ n = 2 ^ target.widenWidth n := by rw [← hnw]
        have ha_nat : a'.val.toNat = a₁.val.toNat := by
          rw [haeq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by simpa [← hp] using a₁.val.isLt)]
        have hb_nat : b'.val.toNat = b₁.val.toNat := by
          rw [hbeq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by simpa [← hp] using b₁.val.isLt)]
        refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
        · change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; rw [hceq]
          exact op2_setWidth_self
            (op := fun {k} (x y : BitVec k) => x - y - BitVec.ofNat k c₁.val.toNat)
            hnw haeq hbeq
        · change (decide _, ()) = (decide _, ())
          congr 1; simp only [ha_nat, hb_nat, hceq]
      · next hnw =>
        rw [wp_let, op3_wp_eq, OpCode.wp_subb]; dsimp only
        refine emitMaskToN_wp hs.2.1 rfl fun d hd => ?_
        simp only [Arg.val_var] at hd
        have hwid := opWp_subb_widened (Nat.pos_of_ne_zero hn0) (Nat.lt_of_le_of_ne hs.2.1 hnw)
          a₁.val b₁.val c₁.val
        refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
        · change (d.val, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; rw [hd, haeq, hbeq, hceq, hwid.1]
        · change (decide (a'.val.toNat < b'.val.toNat + c'.val.toNat), ()) = (_, ())
          congr 1; rw [haeq, hbeq, hceq]; exact hwid.2
  | umulw n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_umulw] at hw
    dsimp only [legalOp]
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
      exact legalOp_bits2_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op2_wp_eq, OpCode.wp_umulw]; dsimp only
        refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
        · change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; simp only [Arg.val_var]
          exact op2_setWidth_self (op := fun {k} (x y : BitVec k) => x * y) hnw haeq hbeq
        · change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; simp only [Arg.val_var]
          exact op2_setWidth_self
            (op := fun {k} (x y : BitVec k) => BitVec.ofNat k (x.toNat * y.toNat / 2 ^ k))
            hnw haeq hbeq
      · next hnw =>
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hn_lt : n < target.widenWidth n := Nat.lt_of_le_of_ne hs.2.1 hnw
        rw [wp_let, op2_wp_eq, OpCode.wp_umulw]; dsimp only
        have hwid := opWp_umulw_widened hn_pos hn_lt a₁.val b₁.val
        exact legalOp_mulw_tail_wp target hn_pos hn_lt _ _ _ _ hw
          (by rw [haeq, hbeq, hwid.1]) (by rw [haeq, hbeq, hwid.2]) hk
  | smulw n =>
    rcases hargs with _ | @⟨_, _, a₁, a₂, _, _, ha, hargs⟩
    rcases hargs with _ | @⟨_, _, b₁, b₂, _, _, hb, hargs⟩; cases hargs
    dsimp only [Op.wp, vals] at hw
    rw [OpCode.wp_smulw] at hw
    dsimp only [legalOp]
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
      exact legalOp_bits2_zero_wp target hw hk
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      split
      · next hnw =>
        rw [wp_let, op2_wp_eq, OpCode.wp_smulw]; dsimp only
        refine hk _ _ (TRel.cons ?_ (TRel.cons ?_ TRel.nil)) hw
        · change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; simp only [Arg.val_var]
          exact op2_setWidth_self (op := fun {k} (x y : BitVec k) => x * y) hnw haeq hbeq
        · change (_, ()) = (BitVec.setWidth (target.widenWidth n) _, ())
          congr 1; simp only [Arg.val_var]
          exact op2_setWidth_self (op := fun {k} (x y : BitVec k) =>
            BitVec.extractLsb' k k (BitVec.ofInt (k + k) (x.toInt * y.toInt))) hnw haeq hbeq
      · next hnw =>
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hn_lt : n < target.widenWidth n := Nat.lt_of_le_of_ne hs.2.1 hnw
        refine emitSextToW_wp hn_pos hs.2.1 haeq fun sa hsa =>
          emitSextToW_wp hn_pos hs.2.1 hbeq fun sb hsb => ?_
        rw [wp_let, op2_wp_eq, OpCode.wp_smulw]; dsimp only
        have hwid := opWp_smulw_widened hn_pos hn_lt a₁.val b₁.val
        exact legalOp_mulw_tail_wp target hn_pos hn_lt _ _ _ _ hw
          (by rw [hsa, hsb, hwid.1]) (by rw [hsa, hsb, hwid.2]) hk
  | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _
  | unpair _ _ | bitcast _ _ _ | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2
  | sha256msg1 | sha256msg2 | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _
  | fneg _ | fabs _ | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | uitofp _ _
  | sitofp _ _ | fcvt _ _ | prefetch _ => exact absurd (by rfl) hpart

end LegalWp

end LeanQbe.T
