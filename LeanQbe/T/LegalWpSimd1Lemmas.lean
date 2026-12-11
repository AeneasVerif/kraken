module

public import LeanQbe.T.LegalOpWpLemmas1
public import LeanQbe.T.LegalWpSimdLemmas

/-!
# Legalization `_wp` lemmas for SIMD-1 vector opcodes
-/

set_option autoImplicit false


namespace LeanQbe.T

section LegalWp

private theorem ty_beq_self (u : Ty) : u.beq u = true :=
  Ty.beq_iff_eq.mpr rfl

private theorem ite_bool_true {α : Sort _} {b : Bool} (h : b = true) (t e : α) :
    (if b = true then t else e) = t := by subst h; rfl

private theorem ite_bool_false {α : Sort _} {b : Bool} (h : ¬ b = true) (t e : α) :
    (if b = true then t else e) = e := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

private theorem ite_prop_true {α : Sort _} {p : Prop} [Decidable p] (h : p) (t e : α) :
    (if p then t else e) = t := ite_eq_left_of_eq_true t e (eq_true h)

private theorem ite_prop_false {α : Sort _} {p : Prop} [Decidable p] (h : ¬ p) (t e : α) :
    (if p then t else e) = e := ite_eq_right_of_eq_false t e (eq_false h)

private theorem castArgBits_val {m n : Nat} (h : m = n) (a : Arg Val (.bits m)) :
    (castArgBits h a).val = a.val.cast h := by
  subst h; rfl

private theorem combineLegalPair_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} (a b : Ty) (ha : target.supportsTy a = true) (hb : target.supportsTy b = true)
    (la : Tup (Arg Val) (target.legalTys a)) (lb : Tup (Arg Val) (target.legalTys b))
    (xa : Val a) (xb : Val b)
    (hla : valsTup la = encodeVal target a xa) (hlb : valsTup lb = encodeVal target b xb)
    {k : Tup (Arg Val) (target.legalTys (.pair a b)) → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ res, valsTup res = encodeVal target (.pair a b) (xa, xb) → wp Γ Q X (k res) m) :
    wp Γ Q X (combineLegalPair target a b la lb k) m := by
  dsimp only [combineLegalPair]
  by_cases hkp : target.keepsPacked (.pair a b) = true
  · rw [dite_eq_left hkp]
    exact splitLegalToLeaves_wp target a ha la xa hla fun fa hfa =>
      splitLegalToLeaves_wp target b hb lb xb hlb fun fb hfb =>
        packLeavesToLegal_wp target (.pair a b)
          (by dsimp only [LegalTarget.supportsTy]; rw [ha, hb]; rfl)
          (tupAppend fa fb) (xa, xb)
          (by dsimp only [LegalTarget.leafTys]; rw [valsTup_tupAppend, hfa, hfb]; rfl) hk
  · rw [dite_eq_right hkp]
    exact hk _ (opWp_valsTup_tupToSplit (Bool.eq_false_iff.mpr hkp) la lb hla hlb)

private theorem splitLegalPair_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} (a b : Ty) (ha : target.supportsTy a = true) (hb : target.supportsTy b = true)
    (lp : Tup (Arg Val) (target.legalTys (.pair a b))) (x : Val (.pair a b))
    (hlp : valsTup lp = encodeVal target (.pair a b) x)
    {k : Tup (Arg Val) (target.legalTys a) → Tup (Arg Val) (target.legalTys b) → Expr Val Cont rs}
    {m : Mem 64}
    (hk : ∀ la lb, valsTup la = encodeVal target a x.1 → valsTup lb = encodeVal target b x.2 →
      wp Γ Q X (k la lb) m) :
    wp Γ Q X (splitLegalPair target a b lp k) m := by
  dsimp only [splitLegalPair]
  by_cases hkp : target.keepsPacked (.pair a b) = true
  · rw [dite_eq_left hkp]
    refine splitLegalToLeaves_wp target (.pair a b)
      (by dsimp only [LegalTarget.supportsTy]; rw [ha, hb]; rfl)
      lp x hlp fun fab hfab => ?_
    dsimp only [LegalTarget.leafTys] at fab hfab
    have h12 := congrArg (tupSplit (as := target.leafTys a) (bs := target.leafTys b)) hfab
    rw [leafVals_pair, tupSplit_tupAppend, tupSplit_valsTup] at h12
    exact packLeavesToLegal_wp target a ha _ x.1 (congrArg Prod.fst h12) fun la hla =>
      packLeavesToLegal_wp target b hb _ x.2 (congrArg Prod.snd h12) fun lb hlb =>
        hk la lb hla hlb
  · rw [dite_eq_right hkp]
    have hsp := opWp_valsTup_splitToTup (Bool.eq_false_iff.mpr hkp) lp x hlp
    exact hk _ _ hsp.1 hsp.2

private theorem treeRel2_evalPcmpMask (o : CmpOp) :
    ∀ (t : Ty) (x y : Val t) (p : Val t → Prop),
      p (evalPcmpMask o t x y) ↔
      TreeRel2 (fun a _ q => q a)
        (fun n a b q => q (if o.evalBits a b then BitVec.allOnes n else 0#n))
        (fun _ a _ q => q a) t x y p
  | .bool, _, _, _ => Iff.rfl
  | .bits _, _, _, _ => Iff.rfl
  | .float _, _, _, _ => Iff.rfl
  | .pair a b, x, y, p => by
    dsimp only [evalPcmpMask, TreeRel2]
    rw [← treeRel2_evalPcmpMask o a x.1 y.1]
    exact treeRel2_evalPcmpMask o b x.2 y.2 (fun r2 => p (evalPcmpMask o a x.1 y.1, r2))

private theorem legalPcmpMaskBits_finish_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {n w : Nat} (o : CmpOp) (x y : Arg Val (.bits w)) (cond : Bool)
    (hcond : o.evalBits x.val y.val = cond)
    (cont : Arg Val (.bits w) → Expr Val Cont rs) (m : Mem 64)
    (hpre : ∀ r : Arg Val (.bits w),
      r.val = (if cond then BitVec.allOnes n else 0#n).setWidth w → wp Γ Q X (cont r) m) :
    wp Γ Q X
      (.let_ (op2 (.cmp o (.bits w)) x y) fun (c, ()) =>
       .let_ (op3 (.select (.bits w)) (.var c) (.imm ((BitVec.allOnes n).setWidth w)) (.imm 0#w))
         fun (r, ()) => cont (.var r)) m := by
  rw [wp_let, op2_wp_eq, OpCode.wp_cmp]; dsimp only [liftCmp, eq_mp_eq_cast, cast_eq]
  rw [wp_let, op3_wp_eq, OpCode.wp_select]; dsimp only [Arg.val_var, Arg.val_imm]
  exact hpre (.var _) (by rw [hcond]; cases cond <;> simp)

private theorem evalBits_setWidth_eq {n w : Nat} (h : n = w) (op : CmpOp) (a b : BitVec n) :
    op.evalBits (a.setWidth w) (b.setWidth w) = op.evalBits a b := by
  subst h; simp

public theorem legalOpPcmpMask_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (o : CmpOp) (t : Ty)
    (hsupp : target.supportsTy t = true)
    {a₁ b₁ : Arg Val t} {a₂ b₂ : Arg (LVar target Val) t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂)
    {P : Tup Val [t] → Prop} {k : Tup (LVar target Val) [t] → Expr Val Cont rs} {m : Mem 64}
    (hw : OpCode.wp (.pcmpMask o t) (a₁.val, b₁.val, ()) P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr → P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOpPcmpMask target o t (a₂, b₂, ()) k) m := by
  rw [OpCode.wp_pcmpMask] at hw
  refine legalBinTree_wp target (.pcmpMask o)
    (fun u _ => target.vecIntOpSupported (.pcmpMask o u) u false)
    (fun x _ cont => cont x) (legalPcmpMaskBits target o) (fun _ x _ cont => cont x)
    (fun _ _ => false)
    (onB := fun a _ q => q a)
    (onBi := fun n a b q => q (if o.evalBits a b then BitVec.allOnes n else 0#n))
    (onF := fun _ a _ q => q a)
    (fun a' _ _ _ cont _ ha' _ hpre => hpre a' ha')
    ?_
    (fun _ _ a' _ _ _ cont _ ha' _ hpre => hpre a' ha')
    (fun u _ _ _ _ x y p htr => by
      rw [OpCode.wp_pcmpMask]; exact (treeRel2_evalPcmpMask o u x y p).mpr htr)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ hpq h => hpq _ h)
    (fun _ _ _ _ _ hpq h => hpq _ h)
    t hsupp (legalArg target a₂) (legalArg target b₂) none a₁.val b₁.val
    (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb) (fun _ h => by cases h)
    (fun r => k (r, ())) m
    ((treeRel2_evalPcmpMask o t a₁.val b₁.val _).mp
      fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
  intro n hPn a' b' a b cont m' ha' hb' hpre
  have hs := opWp_widen_spec hv hPn
  unfold legalPcmpMaskBits
  by_cases hn0 : n = 0
  · subst hn0; rw [ite_bool_true (beq_self_eq_true 0)]
    have ha0 : a = 0#0 := Subsingleton.elim _ _
    have hb0 : b = 0#0 := Subsingleton.elim _ _
    exact hpre (.imm _) (by rw [ha0, hb0]; cases o.evalBits 0#0 0#0 <;> rfl)
  · rw [ite_bool_false (by rw [beq_false_of_ne hn0]; exact Bool.false_ne_true)]
    by_cases hnw : n = target.widenWidth n
    · rw [ite_bool_true (beq_iff_eq.mpr hnw)]
      refine legalPcmpMaskBits_finish_wp o a' b' (o.evalBits a b) ?_ cont m' hpre
      rw [ha', hb']; exact evalBits_setWidth_eq hnw o a b
    · rw [ite_bool_false (by rw [beq_false_of_ne hnw]; exact Bool.false_ne_true)]
      have hnPos := Nat.pos_of_ne_zero hn0
      cases o with
      | eq | ne | ult | ule | ugt | uge =>
        refine legalPcmpMaskBits_finish_wp _ a' b' _ ?_ cont m' hpre
        rw [ha', hb']; exact evalBits_setWidth_unsigned hs.2.1 _ trivial a b
      | slt | sle | sgt | sge =>
        refine emitSextToW_wp hnPos hs.2.1 ha' fun sa hsa =>
          emitSextToW_wp hnPos hs.2.1 hb' fun sb hsb =>
            legalPcmpMaskBits_finish_wp _ sa sb _ ?_ cont m' hpre
        rw [hsa, hsb]; exact evalBits_signExtend_signed hnPos hs.2.1 _ trivial a b

private theorem leafCount_pos : ∀ (u : Ty), 1 ≤ leafCount u
  | .bool | .bits _ | .float _ => Nat.le_refl 1
  | .pair a b => by have := leafCount_pos a; have := leafCount_pos b; dsimp [leafCount]; omega

private theorem msb_extract_setWidth64 {n w : Nat} (hn : 0 < n) (hnw : n ≤ w)
    (a : BitVec n) :
    (((a.setWidth w) >>> ((BitVec.ofNat w (n - 1)).toNat % w)) &&& BitVec.ofNat w 1).setWidth 64 =
      if a.msb then 1#64 else 0#64 := by
  have hsh : (BitVec.ofNat w (n - 1)).toNat % w = n - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w))),
      Nat.mod_eq_of_lt (by omega)]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
  by_cases hi0 : i = 0
  · subst hi0
    have hwpos : 0 < w := by omega
    have hn1w : n - 1 < w := by omega
    have htb0 : (1 : Nat).testBit 0 = true := rfl
    rw [BitVec.msb_eq_getLsbD_last, htb0]
    simp only [hwpos, hn1w, Nat.add_zero, decide_true, Bool.true_and, Bool.and_true]
    cases a.getLsbD (n - 1) <;> rfl
  · have htb1 : (1 : Nat).testBit i = false := by
      cases i with
      | zero => exact absurd rfl hi0
      | succ k => simp [Nat.testBit_succ]
    have hrhs : (if a.msb then 1#64 else 0#64).getLsbD i = false := by
      cases a.msb
      · simp
      · simp only [↓reduceIte]; change (BitVec.ofNat 64 1).getLsbD i = false
        rw [BitVec.getLsbD_ofNat]; simp [hi, htb1]
    rw [hrhs, htb1]
    simp

private theorem cast_setWidth_eq_64 {w w64 : Nat} (hw : w = 64) (hw64 : w64 = 64) (x : BitVec w) :
    x.cast (hw.trans hw64.symm) = (x.setWidth 64).cast hw64.symm := by
  subst hw; subst hw64; rfl

private theorem cast_or_shl_64 {w64 : Nat} (hw64 : w64 = 64) (a b : BitVec 64) (k : Nat)
    (hk : k < 64) :
    (a.cast hw64.symm) ||| ((b.cast hw64.symm) <<< ((BitVec.ofNat w64 k).toNat % w64)) =
      (a ||| (b <<< k)).cast hw64.symm := by
  subst hw64
  have hk2 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hk]; rfl

private theorem legalCollectMsbs_wp (target : LegalTarget) (hv : target.valid = true)
    (hw64 : target.widenWidth 64 = 64) {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (u : Ty), target.supportsTy u = true → isPosBitsTree u = true → leafCount u ≤ 64 →
      ∀ (xs : Tup (Arg Val) (target.legalTys u)) (x : Val u),
        valsTup xs = encodeVal target u x →
        ∀ (cont : Arg Val (.bits (target.widenWidth 64)) → Expr Val Cont rs) (m : Mem 64),
          (∀ r : Arg Val (.bits (target.widenWidth 64)),
            r.val = (collectMsbs u x).cast hw64.symm → wp Γ Q X (cont r) m) →
          wp Γ Q X (legalCollectMsbs target hw64 u xs cont) m
  | .bool, _, hpos, _, _, _, _, _, _, _ => by cases hpos
  | .float _, _, hpos, _, _, _, _, _, _, _ => by cases hpos
  | .bits n, hu, hpos, _, (x', ()), x, hxs, cont, m, hcont => by
    have hn : 0 < n := of_decide_eq_true hpos
    have hn0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
    have hs := opWp_widen_spec hv hu
    have hwle64 : target.widenWidth n ≤ 64 := (valid_bitWidth_spec hv hs.1).2.2
    have hx' : x'.val = x.setWidth (target.widenWidth n) := (Prod.mk.inj hxs).1
    dsimp only [legalCollectMsbs]
    rw [ite_bool_false (by rw [hn0]; exact Bool.false_ne_true)]
    rw [wp_let, op2_wp_eq, OpCode.wp_lshr]; dsimp only [lift2, Arg.val_imm]
    rw [wp_let, op2_wp_eq, OpCode.wp_and]; dsimp only [lift2, Arg.val_var, Arg.val_imm]
    have hbit := msb_extract_setWidth64 hn hs.2.1 x
    have hcol : collectMsbs (.bits n) x = if x.msb then 1#64 else 0#64 := by
      change (if decide (0 < n) && x.msb then 1#64 else 0#64) = _
      rw [decide_eq_true hn, Bool.true_and]
    by_cases heq : target.widenWidth n = 64
    · rw [dite_eq_left heq]
      refine hcont _ ?_
      rw [castArgBits_val, Arg.val_var, hx', cast_setWidth_eq_64 heq hw64, hcol]
      exact congrArg (BitVec.cast hw64.symm) hbit
    · rw [dite_eq_right heq]
      have hlt : target.widenWidth n < 64 := Nat.lt_of_le_of_ne hwle64 heq
      rw [ite_prop_true hlt]
      rw [wp_let, op1_wp_eq, OpCode.wp_zext]; dsimp only [Arg.val_var]
      refine hcont _ ?_
      rw [castArgBits_val, Arg.val_var, hx', hcol]
      exact congrArg (BitVec.cast hw64.symm) hbit
  | .pair u1 u2, hu, hpos, hlc, xs, x, hxs, cont, m, hcont => by
    have ⟨hu1, hu2⟩ := (Bool.and_eq_true _ _).mp hu
    have ⟨hp1, hp2⟩ := (Bool.and_eq_true _ _).mp hpos
    have hlc1 : leafCount u1 ≤ 64 := by dsimp [leafCount] at hlc; omega
    have hlc2 : leafCount u2 ≤ 64 := by dsimp [leafCount] at hlc; omega
    have hlc1Lt : leafCount u1 < 64 := by
      have := leafCount_pos u2; dsimp [leafCount] at hlc; omega
    have hjoin : ∀ (x1 : Tup (Arg Val) (target.legalTys u1))
        (x2 : Tup (Arg Val) (target.legalTys u2)),
        valsTup x1 = encodeVal target u1 x.1 → valsTup x2 = encodeVal target u2 x.2 →
        wp Γ Q X
          (legalCollectMsbs target hw64 u1 x1 fun m1 =>
           legalCollectMsbs target hw64 u2 x2 fun m2 =>
           .let_ (op2 (.shl (.bits (target.widenWidth 64))) m2
             (.imm (BitVec.ofNat (target.widenWidth 64) (leafCount u1)))) fun (m2s, ()) =>
           .let_ (op2 (.or (.bits (target.widenWidth 64))) m1 (.var m2s)) fun (res, ()) =>
             cont (.var res)) m := by
      intro x1 x2 hx1 hx2
      refine legalCollectMsbs_wp target hv hw64 u1 hu1 hp1 hlc1 x1 x.1 hx1 _ m fun m1 hm1 =>
        legalCollectMsbs_wp target hv hw64 u2 hu2 hp2 hlc2 x2 x.2 hx2 _ m fun m2 hm2 => ?_
      rw [wp_let, op2_wp_eq, OpCode.wp_shl]; dsimp only [lift2, Arg.val_imm]
      rw [wp_let, op2_wp_eq, OpCode.wp_or]; dsimp only [lift2, Arg.val_var]
      refine hcont (.var _) ?_
      dsimp only [Arg.val_var, collectMsbs]
      rw [hm1, hm2, cast_or_shl_64 hw64 _ _ _ hlc1Lt]
    dsimp only [legalCollectMsbs]
    by_cases hkp : target.keepsPacked (.pair u1 u2) = true
    · rw [dite_eq_left hkp]
      by_cases hsup : (decide (64 ∈ target.bitWidths) && isPosBitsTree (.pair u1 u2) &&
          decide (leafCount (.pair u1 u2) ≤ 64) &&
          target.vecIntOpSupported (.vmovemask (.pair u1 u2)) (.pair u1 u2) false) = true
      · rw [ite_bool_true hsup]
        rw [wp_let, op1_wp_eq, OpCode.wp_vmovemask]; dsimp only [Arg.val_var]
        rw [opWp_packedToTup_fst hkp xs x hxs]
        refine hcont _ ?_
        rw [castArgBits_val, Arg.val_var]
        have hev : evalVmovemask (.pair u1 u2) x = collectMsbs (.pair u1 u2) x := by
          unfold evalVmovemask; rw [hpos, decide_eq_true hlc]; rfl
        rw [hev]
      · rw [ite_bool_false hsup]
        exact splitLegalPair_wp target u1 u2 hu1 hu2 xs x hxs fun x1 x2 hx1 hx2 =>
          hjoin x1 x2 hx1 hx2
    · rw [dite_eq_right hkp]
      have hsp := opWp_valsTup_splitToTup (Bool.eq_false_iff.mpr hkp) xs x hxs
      exact hjoin _ _ hsp.1 hsp.2

private theorem cast_eq_setWidth_64 {w64 : Nat} (hw64 : w64 = 64) (v : BitVec 64) :
    v.cast hw64.symm = v.setWidth w64 := by
  subst hw64; simp

public theorem legalOpVmovemask_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (t : Ty)
    (hsupp : (target.supportsTy t && decide (64 ∈ target.bitWidths)) = true)
    {a₁ : Arg Val t} {a₂ : Arg (LVar target Val) t} (ha : ArgRel G t a₁ a₂)
    {P : Tup Val [i64] → Prop} {k : Tup (LVar target Val) [i64] → Expr Val Cont rs} {m : Mem 64}
    (hw : OpCode.wp (.vmovemask t) (a₁.val, ()) P)
    (hk : ∀ (r : Tup Val [i64]) (lr : Tup (LVar target Val) [i64]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr → P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOpVmovemask target t (a₂, ()) k) m := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
  rw [OpCode.wp_vmovemask] at hw
  have hw64 : target.widenWidth 64 = 64 := widenWidth_eq_self_of_mem target hsupp.2
  dsimp only [legalOpVmovemask]
  rw [dite_eq_left hw64]
  by_cases hok : (isPosBitsTree t && decide (leafCount t ≤ 64)) = true
  · rw [ite_bool_true hok]
    have ⟨hpos, hlc⟩ := (Bool.and_eq_true _ _).mp hok
    have hlc' : leafCount t ≤ 64 := of_decide_eq_true hlc
    refine legalCollectMsbs_wp target hv hw64 t hsupp.1 hpos hlc' (legalArg target a₂) a₁.val
      (valsTup_legalArg target hG ha) _ m fun r hr => ?_
    have hev : evalVmovemask t a₁.val = collectMsbs t a₁.val := by
      unfold evalVmovemask; rw [hpos, decide_eq_true hlc']; rfl
    refine hk _ _ (TRel.cons ?_ TRel.nil) hw
    dsimp only [LVar, LegalTarget.legalTys, encodeVal]
    rw [valsTup_single]
    refine Prod.ext ?_ rfl
    rw [hr, hev]; exact cast_eq_setWidth_64 hw64 (collectMsbs t a₁.val)
  · rw [ite_bool_false hok]
    have hev : evalVmovemask t a₁.val = 0#64 := by
      unfold evalVmovemask; exact ite_bool_false hok _ _
    refine hk _ _ (TRel.cons ?_ TRel.nil) hw
    dsimp only [LVar, LegalTarget.legalTys, encodeVal]
    rw [valsTup_single]; dsimp only [Arg.val_imm]
    refine Prod.ext ?_ rfl
    rw [hev]; simp

private theorem splatVal?_isSome_eq (s : Ty) (x : Val s) :
    ∀ (v : Ty), (splatVal? s x v).isSome = (factorLanes s v).isSome
  | .bool => by
    dsimp only [splatVal?, factorLanes]
    by_cases h : s.beq .bool = true
    · rw [dite_eq_left h, ite_bool_true h]; rfl
    · rw [dite_eq_right h, ite_bool_false h]; rfl
  | .bits n => by
    dsimp only [splatVal?, factorLanes]
    by_cases h : s.beq (.bits n) = true
    · rw [dite_eq_left h, ite_bool_true h]; rfl
    · rw [dite_eq_right h, ite_bool_false h]; rfl
  | .float f => by
    dsimp only [splatVal?, factorLanes]
    by_cases h : s.beq (.float f) = true
    · rw [dite_eq_left h, ite_bool_true h]; rfl
    · rw [dite_eq_right h, ite_bool_false h]; rfl
  | .pair a b => by
    dsimp only [splatVal?, factorLanes]
    by_cases h : s.beq (.pair a b) = true
    · rw [dite_eq_left h, ite_bool_true h]; rfl
    · rw [dite_eq_right h, ite_bool_false h]
      have iha := splatVal?_isSome_eq s x a
      have ihb := splatVal?_isSome_eq s x b
      cases hsa : splatVal? s x a <;> cases hfa : factorLanes s a <;>
        cases hsb : splatVal? s x b <;> cases hfb : factorLanes s b <;>
        rw [hsa, hfa] at iha <;> rw [hsb, hfb] at ihb <;>
        first | rfl | exact Bool.noConfusion iha | exact Bool.noConfusion ihb

private theorem evalSplat_self (u : Ty) (x : Val u) : evalSplat u u x = x := by
  cases u <;> (dsimp only [evalSplat, splatVal?]; rw [dite_eq_left (ty_beq_self _)]; rfl)

public theorem legalSplat_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost}
    (s : Ty) (x : Val s) (xs : Tup (Arg Val) (target.legalTys s))
    (hxs : valsTup xs = encodeVal target s x) :
    ∀ (v : Ty), target.supportsTy v = true →
      ∀ (k : Tup (Arg Val) (target.legalTys v) → Expr Val Cont rs) (m : Mem 64),
        (∀ res, valsTup res = encodeVal target v (evalSplat s v x) → wp Γ Q X (k res) m) →
        wp Γ Q X (legalSplat target s xs v k) m
  | .bool, _, k, _, hk => by
    dsimp only [legalSplat]
    by_cases h : s.beq .bool = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      rw [evalSplat_self] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      have hev : evalSplat s .bool x = default := by
        dsimp only [evalSplat, splatVal?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target .bool default)
  | .bits n, _, k, _, hk => by
    dsimp only [legalSplat]
    by_cases h : s.beq (.bits n) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      rw [evalSplat_self] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      have hev : evalSplat s (.bits n) x = default := by
        dsimp only [evalSplat, splatVal?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target (.bits n) default)
  | .float f, _, k, _, hk => by
    dsimp only [legalSplat]
    by_cases h : s.beq (.float f) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      rw [evalSplat_self] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      have hev : evalSplat s (.float f) x = default := by
        dsimp only [evalSplat, splatVal?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target (.float f) default)
  | .pair a b, hv, k, m, hk => by
    have ⟨hva, hvb⟩ := (Bool.and_eq_true _ _).mp hv
    dsimp only [legalSplat]
    by_cases h : s.beq (.pair a b) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      rw [evalSplat_self] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      by_cases hnone : (factorLanes s (.pair a b)).isNone = true
      · rw [ite_bool_true hnone]
        have hsNone : splatVal? s x (.pair a b) = none := by
          have heq := splatVal?_isSome_eq s x (.pair a b)
          cases h1 : splatVal? s x (.pair a b)
          · rfl
          · cases h2 : factorLanes s (.pair a b)
            · rw [h1, h2] at heq; exact Bool.noConfusion heq
            · rw [h2] at hnone; exact Bool.noConfusion hnone
        have hev : evalSplat s (.pair a b) x = default := by
          unfold evalSplat; rw [hsNone]; rfl
        rw [hev] at hk
        exact hk _ (opWp_valsTup_encodeImm target (.pair a b) default)
      · rw [ite_bool_false hnone]
        have hrec : wp Γ Q X
            (legalSplat target s xs a fun ra =>
             legalSplat target s xs b fun rb =>
             combineLegalPair target a b ra rb k) m := by
          have hsSome : (splatVal? s x (.pair a b)).isSome = true := by
            rw [splatVal?_isSome_eq]
            cases hfl : factorLanes s (.pair a b)
            · rw [hfl] at hnone; exact absurd rfl hnone
            · rfl
          have hpair : evalSplat s (.pair a b) x = (evalSplat s a x, evalSplat s b x) := by
            dsimp only [evalSplat, splatVal?] at hsSome ⊢
            rw [dite_eq_right h] at hsSome ⊢
            cases hsa : splatVal? s x a <;> cases hsb : splatVal? s x b <;>
              rw [hsa, hsb] at hsSome <;>
              first | rfl | exact Bool.noConfusion hsSome
          refine legalSplat_wp target s x xs hxs a hva _ m fun ra hra =>
            legalSplat_wp target s x xs hxs b hvb _ m fun rb hrb =>
              combineLegalPair_wp target a b hva hvb ra rb _ _ hra hrb fun res hres => ?_
          rw [← hpair] at hres; exact hk res hres
        by_cases hkp : target.keepsPacked (.pair a b) = true
        · rw [dite_eq_left hkp]
          by_cases hs : target.isNativeTy s = true
          · rw [dite_eq_left hs]
            by_cases hsup : target.vecIntOpSupported (.splat s (.pair a b)) (.pair a b) false = true
            · rw [ite_bool_true hsup]
              rw [wp_let, op1_wp_eq, OpCode.wp_splat]; dsimp only
              have hlegS : target.isLegalTy s = true := ((Bool.and_eq_true _ _).mp hs).1
              have hls := target.nativeTy_legalTys hs
              rw [opWp_cast_isLegal_in hlegS hls xs x hxs]
              exact hk _ (opWp_valsTup_tupToPacked hkp (Arg.var _, ()))
            · rw [ite_bool_false hsup]; exact hrec
          · rw [dite_eq_right hs]; exact hrec
        · rw [dite_eq_right hkp]; exact hrec

private theorem evalExtractLane_self_zero (u : Ty) {i : Nat} (hi0 : (i == 0) = true) (x : Val u) :
    evalExtractLane u u i x = x := by
  cases u with
  | bool | bits _ | float _ =>
    dsimp only [evalExtractLane, extractLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_true hi0]; rfl
  | pair a b =>
    rcases x with ⟨xa, xb⟩
    dsimp only [evalExtractLane, extractLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_true hi0]; rfl

private theorem evalExtractLane_self_ne (u : Ty) {i : Nat} (hi0 : ¬ (i == 0) = true) (x : Val u) :
    evalExtractLane u u i x = default := by
  cases u with
  | bool | bits _ | float _ =>
    dsimp only [evalExtractLane, extractLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_false hi0]; rfl
  | pair a b =>
    rcases x with ⟨xa, xb⟩
    dsimp only [evalExtractLane, extractLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_false hi0]; rfl

public theorem legalExtractLane_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} (e : Ty) :
    ∀ (v : Ty), target.supportsTy v = true → ∀ (i : Nat)
      (xs : Tup (Arg Val) (target.legalTys v)) (x : Val v),
      valsTup xs = encodeVal target v x →
      ∀ (k : Tup (Arg Val) (target.legalTys e) → Expr Val Cont rs) (m : Mem 64),
        (∀ res, valsTup res = encodeVal target e (evalExtractLane v e i x) → wp Γ Q X (k res) m) →
        wp Γ Q X (legalExtractLane target e v i xs k) m
  | .bool, _, i, xs, x, hxs, k, _, hk => by
    dsimp only [legalExtractLane]
    by_cases h : e.beq .bool = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalExtractLane_self_zero .bool hi0] at hk; exact hk xs hxs
      · rw [ite_bool_false hi0]
        rw [evalExtractLane_self_ne .bool hi0] at hk
        exact hk _ (opWp_valsTup_encodeImm target .bool default)
    · rw [dite_eq_right h]
      have hev : evalExtractLane .bool e i x = default := by
        dsimp only [evalExtractLane, extractLane?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target e default)
  | .bits n, _, i, xs, x, hxs, k, _, hk => by
    dsimp only [legalExtractLane]
    by_cases h : e.beq (.bits n) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalExtractLane_self_zero (.bits n) hi0] at hk; exact hk xs hxs
      · rw [ite_bool_false hi0]
        rw [evalExtractLane_self_ne (.bits n) hi0] at hk
        exact hk _ (opWp_valsTup_encodeImm target (.bits n) default)
    · rw [dite_eq_right h]
      have hev : evalExtractLane (.bits n) e i x = default := by
        dsimp only [evalExtractLane, extractLane?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target e default)
  | .float f, _, i, xs, x, hxs, k, _, hk => by
    dsimp only [legalExtractLane]
    by_cases h : e.beq (.float f) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalExtractLane_self_zero (.float f) hi0] at hk; exact hk xs hxs
      · rw [ite_bool_false hi0]
        rw [evalExtractLane_self_ne (.float f) hi0] at hk
        exact hk _ (opWp_valsTup_encodeImm target (.float f) default)
    · rw [dite_eq_right h]
      have hev : evalExtractLane (.float f) e i x = default := by
        dsimp only [evalExtractLane, extractLane?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target e default)
  | .pair a b, hv, i, xs, (xa, xb), hxs, k, m, hk => by
    have ⟨hva, hvb⟩ := (Bool.and_eq_true _ _).mp hv
    dsimp only [legalExtractLane]
    by_cases h : e.beq (.pair a b) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalExtractLane_self_zero (.pair a b) hi0] at hk; exact hk xs hxs
      · rw [ite_bool_false hi0]
        rw [evalExtractLane_self_ne (.pair a b) hi0] at hk
        exact hk _ (opWp_valsTup_encodeImm target (.pair a b) default)
    · rw [dite_eq_right h]
      cases hfa : factorLanes e a with
      | none =>
        have hev : evalExtractLane (.pair a b) e i (xa, xb) = default := by
          dsimp only [evalExtractLane, extractLane?]; rw [dite_eq_right h, hfa]; rfl
        rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target e default)
      | some na =>
        cases hfb : factorLanes e b with
        | none =>
          have hev : evalExtractLane (.pair a b) e i (xa, xb) = default := by
            dsimp only [evalExtractLane, extractLane?]; rw [dite_eq_right h, hfa, hfb]; rfl
          rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target e default)
        | some nb =>
          dsimp only
          by_cases hi : i < na + nb
          · rw [ite_prop_true hi]
            have hrec : wp Γ Q X
                (splitLegalPair target a b xs fun lxa lxb =>
                 if i < na then legalExtractLane target e a i lxa k
                 else legalExtractLane target e b (i - na) lxb k) m :=
              splitLegalPair_wp target a b hva hvb xs (xa, xb) hxs fun lxa lxb hlxa hlxb => by
                by_cases hia : i < na
                · rw [ite_prop_true hia]
                  have hev : evalExtractLane (.pair a b) e i (xa, xb) =
                      evalExtractLane a e i xa := by
                    dsimp only [evalExtractLane, extractLane?]
                    rw [dite_eq_right h, hfa, hfb]; dsimp only; rw [ite_prop_true hia]
                  rw [hev] at hk
                  exact legalExtractLane_wp target e a hva i lxa xa hlxa k m hk
                · rw [ite_prop_false hia]
                  have hev : evalExtractLane (.pair a b) e i (xa, xb) =
                      evalExtractLane b e (i - na) xb := by
                    dsimp only [evalExtractLane, extractLane?]
                    rw [dite_eq_right h, hfa, hfb]; dsimp only
                    rw [ite_prop_false hia, ite_prop_true hi]
                  rw [hev] at hk
                  exact legalExtractLane_wp target e b hvb (i - na) lxb xb hlxb k m hk
            by_cases hkp : target.keepsPacked (.pair a b) = true
            · rw [dite_eq_left hkp]
              by_cases he : target.isNativeTy e = true
              · rw [dite_eq_left he]
                by_cases hsup : target.vecIntOpSupported
                    (.extractLane (.pair a b) e i) (.pair a b) false = true
                · rw [ite_bool_true hsup]
                  rw [wp_let, op1_wp_eq, OpCode.wp_extractLane]; dsimp only
                  rw [opWp_packedToTup_fst hkp xs (xa, xb) hxs]
                  have hlegE : target.isLegalTy e = true := ((Bool.and_eq_true _ _).mp he).1
                  have hle := target.nativeTy_legalTys he
                  exact hk _ (opWp_cast_isLegal_out hlegE hle (Arg.var _))
                · rw [ite_bool_false hsup]; exact hrec
              · rw [dite_eq_right he]; exact hrec
            · rw [dite_eq_right hkp]; exact hrec
          · rw [ite_prop_false hi]
            have hna : ¬ i < na := by omega
            have hev : evalExtractLane (.pair a b) e i (xa, xb) = default := by
              dsimp only [evalExtractLane, extractLane?]
              rw [dite_eq_right h, hfa, hfb]; dsimp only
              rw [ite_prop_false hna, ite_prop_false hi]; rfl
            rw [hev] at hk; exact hk _ (opWp_valsTup_encodeImm target e default)

private theorem evalInsertLane_self_zero (u : Ty) {i : Nat} (hi0 : (i == 0) = true)
    (x y : Val u) : evalInsertLane u u i x y = y := by
  cases u with
  | bool | bits _ | float _ =>
    dsimp only [evalInsertLane, insertLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_true hi0]; rfl
  | pair a b =>
    rcases x with ⟨xa, xb⟩
    dsimp only [evalInsertLane, insertLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_true hi0]; rfl

private theorem evalInsertLane_self_ne (u : Ty) {i : Nat} (hi0 : ¬ (i == 0) = true)
    (x y : Val u) : evalInsertLane u u i x y = x := by
  cases u with
  | bool | bits _ | float _ =>
    dsimp only [evalInsertLane, insertLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_false hi0]; rfl
  | pair a b =>
    rcases x with ⟨xa, xb⟩
    dsimp only [evalInsertLane, insertLane?]
    rw [dite_eq_left (ty_beq_self _), ite_bool_false hi0]; rfl

public theorem legalInsertLane_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} (e : Ty) (y : Val e) (ys : Tup (Arg Val) (target.legalTys e))
    (hys : valsTup ys = encodeVal target e y) :
    ∀ (v : Ty), target.supportsTy v = true → ∀ (i : Nat)
      (xs : Tup (Arg Val) (target.legalTys v)) (x : Val v),
      valsTup xs = encodeVal target v x →
      ∀ (k : Tup (Arg Val) (target.legalTys v) → Expr Val Cont rs) (m : Mem 64),
        (∀ res, valsTup res = encodeVal target v (evalInsertLane v e i x y) → wp Γ Q X (k res) m) →
        wp Γ Q X (legalInsertLane target e ys v i xs k) m
  | .bool, _, i, xs, x, hxs, k, _, hk => by
    dsimp only [legalInsertLane]
    by_cases h : e.beq .bool = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalInsertLane_self_zero .bool hi0] at hk; exact hk ys hys
      · rw [ite_bool_false hi0]
        rw [evalInsertLane_self_ne .bool hi0] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      have hev : evalInsertLane .bool e i x y = x := by
        dsimp only [evalInsertLane, insertLane?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk xs hxs
  | .bits n, _, i, xs, x, hxs, k, _, hk => by
    dsimp only [legalInsertLane]
    by_cases h : e.beq (.bits n) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalInsertLane_self_zero (.bits n) hi0] at hk; exact hk ys hys
      · rw [ite_bool_false hi0]
        rw [evalInsertLane_self_ne (.bits n) hi0] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      have hev : evalInsertLane (.bits n) e i x y = x := by
        dsimp only [evalInsertLane, insertLane?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk xs hxs
  | .float f, _, i, xs, x, hxs, k, _, hk => by
    dsimp only [legalInsertLane]
    by_cases h : e.beq (.float f) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalInsertLane_self_zero (.float f) hi0] at hk; exact hk ys hys
      · rw [ite_bool_false hi0]
        rw [evalInsertLane_self_ne (.float f) hi0] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      have hev : evalInsertLane (.float f) e i x y = x := by
        dsimp only [evalInsertLane, insertLane?]; rw [dite_eq_right h]; rfl
      rw [hev] at hk; exact hk xs hxs
  | .pair a b, hv, i, xs, (xa, xb), hxs, k, m, hk => by
    have ⟨hva, hvb⟩ := (Bool.and_eq_true _ _).mp hv
    dsimp only [legalInsertLane]
    by_cases h : e.beq (.pair a b) = true
    · rw [dite_eq_left h]
      have heq := Ty.beq_iff_eq.mp h; subst heq
      by_cases hi0 : (i == 0) = true
      · rw [ite_bool_true hi0]
        rw [evalInsertLane_self_zero (.pair a b) hi0] at hk; exact hk ys hys
      · rw [ite_bool_false hi0]
        rw [evalInsertLane_self_ne (.pair a b) hi0] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      cases hfa : factorLanes e a with
      | none =>
        have hev : evalInsertLane (.pair a b) e i (xa, xb) y = (xa, xb) := by
          dsimp only [evalInsertLane, insertLane?]; rw [dite_eq_right h, hfa]; rfl
        rw [hev] at hk; exact hk xs hxs
      | some na =>
        cases hfb : factorLanes e b with
        | none =>
          have hev : evalInsertLane (.pair a b) e i (xa, xb) y = (xa, xb) := by
            dsimp only [evalInsertLane, insertLane?]; rw [dite_eq_right h, hfa, hfb]; rfl
          rw [hev] at hk; exact hk xs hxs
        | some nb =>
          dsimp only
          by_cases hi : i < na + nb
          · rw [ite_prop_true hi]
            have hrec : wp Γ Q X
                (splitLegalPair target a b xs fun lxa lxb =>
                 if i < na then
                   legalInsertLane target e ys a i lxa fun lxa' =>
                     combineLegalPair target a b lxa' lxb k
                 else
                   legalInsertLane target e ys b (i - na) lxb fun lxb' =>
                     combineLegalPair target a b lxa lxb' k) m :=
              splitLegalPair_wp target a b hva hvb xs (xa, xb) hxs fun lxa lxb hlxa hlxb => by
                by_cases hia : i < na
                · rw [ite_prop_true hia]
                  have hev : evalInsertLane (.pair a b) e i (xa, xb) y =
                      (evalInsertLane a e i xa y, xb) := by
                    dsimp only [evalInsertLane, insertLane?]
                    rw [dite_eq_right h, hfa, hfb]; dsimp only; rw [ite_prop_true hia]
                    cases insertLane? e y a i xa <;> rfl
                  rw [hev] at hk
                  exact legalInsertLane_wp target e y ys hys a hva i lxa xa hlxa _ m
                    fun lxa' hlxa' =>
                      combineLegalPair_wp target a b hva hvb lxa' lxb _ xb hlxa' hlxb hk
                · rw [ite_prop_false hia]
                  have hev : evalInsertLane (.pair a b) e i (xa, xb) y =
                      (xa, evalInsertLane b e (i - na) xb y) := by
                    dsimp only [evalInsertLane, insertLane?]
                    rw [dite_eq_right h, hfa, hfb]; dsimp only
                    rw [ite_prop_false hia, ite_prop_true hi]
                    cases insertLane? e y b (i - na) xb <;> rfl
                  rw [hev] at hk
                  exact legalInsertLane_wp target e y ys hys b hvb (i - na) lxb xb hlxb _ m
                    fun lxb' hlxb' =>
                      combineLegalPair_wp target a b hva hvb lxa lxb' xa _ hlxa hlxb' hk
            by_cases hkp : target.keepsPacked (.pair a b) = true
            · rw [dite_eq_left hkp]
              by_cases he : target.isNativeTy e = true
              · rw [dite_eq_left he]
                by_cases hsup : target.vecIntOpSupported
                    (.insertLane (.pair a b) e i) (.pair a b) false = true
                · rw [ite_bool_true hsup]
                  rw [wp_let, op2_wp_eq, OpCode.wp_insertLane]; dsimp only
                  have hlegE : target.isLegalTy e = true := ((Bool.and_eq_true _ _).mp he).1
                  have hle := target.nativeTy_legalTys he
                  rw [opWp_packedToTup_fst hkp xs (xa, xb) hxs,
                    opWp_cast_isLegal_in hlegE hle ys y hys]
                  exact hk _ (opWp_valsTup_tupToPacked hkp (Arg.var _, ()))
                · rw [ite_bool_false hsup]; exact hrec
              · rw [dite_eq_right he]; exact hrec
            · rw [dite_eq_right hkp]; exact hrec
          · rw [ite_prop_false hi]
            have hna : ¬ i < na := by omega
            have hev : evalInsertLane (.pair a b) e i (xa, xb) y = (xa, xb) := by
              dsimp only [evalInsertLane, insertLane?]
              rw [dite_eq_right h, hfa, hfb]; dsimp only
              rw [ite_prop_false hna, ite_prop_false hi]; rfl
            rw [hev] at hk; exact hk xs hxs

private theorem valsTup_perm128HalfTup {target : LegalTarget} {a : Ty}
    {x0 x1 y0 y1 z : Tup (Arg Val) (target.legalTys a)} {vx0 vx1 vy0 vy1 vz : Val a}
    (hx0 : valsTup x0 = encodeVal target a vx0) (hx1 : valsTup x1 = encodeVal target a vx1)
    (hy0 : valsTup y0 = encodeVal target a vy0) (hy1 : valsTup y1 = encodeVal target a vy1)
    (hz : valsTup z = encodeVal target a vz) (ctl : Nat) (zb : Bool) :
    valsTup (perm128HalfTup x0 x1 y0 y1 z ctl zb) =
      encodeVal target a (perm128HalfVal vx0 vx1 vy0 vy1 vz ctl zb) := by
  cases zb with
  | true => exact hz
  | false =>
    have hlt : ctl % 4 < 4 := Nat.mod_lt _ (by omega)
    have hcases : ctl % 4 = 0 ∨ ctl % 4 = 1 ∨ ctl % 4 = 2 ∨ ctl % 4 = 3 := by omega
    unfold perm128HalfTup perm128HalfVal
    rcases hcases with h | h | h | h
    · rw [h]; exact hx0
    · rw [h]; exact hx1
    · rw [h]; exact hy0
    · rw [h]; exact hy1

public theorem legalPerm128_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost}
    (imm : BitVec 8) (t : Ty) (ht : target.supportsTy t = true)
    (xs ys : Tup (Arg Val) (target.legalTys t)) (x y : Val t)
    (hxs : valsTup xs = encodeVal target t x) (hys : valsTup ys = encodeVal target t y)
    (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) (m : Mem 64)
    (hk : ∀ res, valsTup res = encodeVal target t (evalPerm128 t imm x y) → wp Γ Q X (k res) m) :
    wp Γ Q X (legalPerm128 target imm t xs ys k) m := by
  cases t with
  | bool | bits _ | float _ => exact hk xs hxs
  | pair a b =>
    rcases x with ⟨vx0, vx1⟩; rcases y with ⟨vy0, vy1⟩
    have ⟨hta, _⟩ := (Bool.and_eq_true _ _).mp ht
    dsimp only [legalPerm128]
    by_cases h : a.beq b = true
    · rw [dite_eq_left h]
      have hab := Ty.beq_iff_eq.mp h
      subst hab
      by_cases ha : (a.size == 128) = true
      · rw [dite_eq_left ha]
        have hev : evalPerm128 (.pair a a) imm (vx0, vx1) (vy0, vy1) =
            let z := ofBits a (0#128 |>.cast (of_decide_eq_true ha).symm)
            (perm128HalfVal vx0 vx1 vy0 vy1 z (imm.toNat % 4) (imm.getLsbD 3),
             perm128HalfVal vx0 vx1 vy0 vy1 z ((imm.toNat / 16) % 4) (imm.getLsbD 7)) := by
          dsimp only [evalPerm128]; rw [dite_eq_left (ty_beq_self _), dite_eq_left ha]
        have hsplit : wp Γ Q X
            (splitLegalPair target a a xs fun x0 x1 =>
             splitLegalPair target a a ys fun y0 y1 =>
             let z := encodeImm target a (ofBits a (0#128 |>.cast (of_decide_eq_true ha).symm))
             combineLegalPair target a a
               (perm128HalfTup x0 x1 y0 y1 z (imm.toNat % 4) (imm.getLsbD 3))
               (perm128HalfTup x0 x1 y0 y1 z ((imm.toNat / 16) % 4) (imm.getLsbD 7)) k) m :=
          splitLegalPair_wp target a a hta hta xs (vx0, vx1) hxs fun x0 x1 hx0 hx1 =>
            splitLegalPair_wp target a a hta hta ys (vy0, vy1) hys fun y0 y1 hy0 hy1 =>
              have hz := opWp_valsTup_encodeImm target a
                (ofBits a (0#128 |>.cast (of_decide_eq_true ha).symm))
              combineLegalPair_wp target a a hta hta _ _ _ _
                (valsTup_perm128HalfTup hx0 hx1 hy0 hy1 hz _ _)
                (valsTup_perm128HalfTup hx0 hx1 hy0 hy1 hz _ _)
                fun res hres => hk res (hev ▸ hres)
        by_cases hkp : target.keepsPacked (.pair a a) = true
        · rw [dite_eq_left hkp]
          by_cases hsup : target.vecIntOpSupported
              (.perm128 (.pair a a) imm) (.pair a a) false = true
          · rw [ite_bool_true hsup]
            rw [wp_let, op2_wp_eq, OpCode.wp_perm128]; dsimp only
            rw [opWp_packedToTup_fst hkp xs (vx0, vx1) hxs,
              opWp_packedToTup_fst hkp ys (vy0, vy1) hys]
            exact hk _ (opWp_valsTup_tupToPacked hkp (Arg.var _, ()))
          · rw [ite_bool_false hsup]; exact hsplit
        · rw [dite_eq_right hkp]; exact hsplit
      · rw [dite_eq_right ha]
        have hev : evalPerm128 (.pair a a) imm (vx0, vx1) (vy0, vy1) = (vx0, vx1) := by
          dsimp only [evalPerm128]; rw [dite_eq_left (ty_beq_self _), dite_eq_right ha]
        rw [hev] at hk; exact hk xs hxs
    · rw [dite_eq_right h]
      have hev : evalPerm128 (.pair a b) imm (vx0, vx1) (vy0, vy1) = (vx0, vx1) := by
        dsimp only [evalPerm128]; rw [dite_eq_right h]
      rw [hev] at hk; exact hk xs hxs

private theorem permd_bit_test {w : Nat} (hw : 32 ≤ w) (vi : BitVec 32) (b : Nat) (hb : b < 3) :
    CmpOp.ne.evalBits (vi.setWidth w &&& BitVec.ofNat w (2 ^ b)) 0#w =
      decide (((vi.toNat % 8) / 2 ^ b) % 2 = 1) := by
  have hb32 : b < 32 := by omega
  have hbw : b < w := by omega
  have hpow : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by omega) hbw
  have hmod : (vi.toNat / 2 ^ b) % 2 = ((vi.toNat % 8) / 2 ^ b) % 2 := by
    rcases b with _ | _ | _ | _ <;> omega
  have hget : (vi.setWidth w &&& BitVec.ofNat w (2 ^ b)) =
      if vi.getLsbD b then BitVec.ofNat w (2 ^ b) else 0#w := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
    by_cases hjb : b = j
    · subst hjb
      have htb : (2 ^ b).testBit b = true := by simp
      cases hlsb : vi.getLsbD b
      · simp [hbw, htb]
      · simp only [↓reduceIte, BitVec.getLsbD_ofNat]; simp [hbw, htb]
    · have htb : (2 ^ b).testBit j = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false hjb
      cases hlsb : vi.getLsbD b
      · simp [hj, htb]
      · simp only [↓reduceIte, BitVec.getLsbD_ofNat]; simp [hj, htb]
  dsimp only [CmpOp.evalBits]
  rw [hget]
  have hne : BitVec.ofNat w (2 ^ b) ≠ 0#w := by
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow] at this
    exact Nat.ne_of_gt (Nat.two_pow_pos b) this
  have hlsb : vi.getLsbD b = decide ((vi.toNat / 2 ^ b) % 2 = 1) := by
    rw [BitVec.getLsbD_eq_getElem hb32, BitVec.getElem_eq_testBit_toNat, Nat.testBit]
    rw [Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases hd : (vi.toNat / 2 ^ b) % 2 with _ | _ | k
    · rfl
    · rfl
    · have := Nat.mod_lt (vi.toNat / 2 ^ b) (show 0 < 2 by omega); omega
  rw [hlsb, hmod]
  by_cases hd : ((vi.toNat % 8) / 2 ^ b) % 2 = 1 <;> simp [hd, hne]

private theorem scalarPermdOne_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w : Nat} (hw : 32 ≤ w)
    {s0 s1 s2 s3 s4 s5 s6 s7 idx : Arg Val (.bits w)}
    {v0 v1 v2 v3 v4 v5 v6 v7 vi : BitVec 32}
    (hs0 : s0.val = v0.setWidth w) (hs1 : s1.val = v1.setWidth w)
    (hs2 : s2.val = v2.setWidth w) (hs3 : s3.val = v3.setWidth w)
    (hs4 : s4.val = v4.setWidth w) (hs5 : s5.val = v5.setWidth w)
    (hs6 : s6.val = v6.setWidth w) (hs7 : s7.val = v7.setWidth w)
    (hi : idx.val = vi.setWidth w)
    {cont : Arg Val (.bits w) → Expr Val Cont rs} {m : Mem 64}
    (hcont : ∀ r : Arg Val (.bits w),
      r.val = (pick8Dwords v0 v1 v2 v3 v4 v5 v6 v7 vi.toNat).setWidth w → wp Γ Q X (cont r) m) :
    wp Γ Q X (scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 idx cont) m := by
  dsimp only [scalarPermdOne]
  simp only [wp_let, op2_wp_eq, op3_wp_eq, OpCode.wp_and, OpCode.wp_cmp, OpCode.wp_select,
    lift2, liftCmp, cast_eq, Arg.val_var]
  refine hcont (.var _) ?_
  dsimp only [Arg.val_var, Arg.val_imm]
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hi]
  have hb0 := permd_bit_test hw vi 0 (by omega)
  have hb1 := permd_bit_test hw vi 1 (by omega)
  have hb2 := permd_bit_test hw vi 2 (by omega)
  simp only [Nat.pow_zero, Nat.pow_one, show 2 ^ 2 = 4 from rfl] at hb0 hb1 hb2
  simp only [hb0, hb1, hb2]
  dsimp only [pick8Dwords]
  have hlt8 : vi.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
  rcases h : vi.toNat % 8 with _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

public theorem legalOpPermd_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G) (idxTy t : Ty)
    (hsupp : (target.supportsTy idxTy && target.supportsTy t) = true)
    {a₁ : Arg Val idxTy} {b₁ : Arg Val t}
    {a₂ : Arg (LVar target Val) idxTy} {b₂ : Arg (LVar target Val) t}
    (ha : ArgRel G idxTy a₁ a₂) (hb : ArgRel G t b₁ b₂)
    {P : Tup Val [t] → Prop} {k : Tup (LVar target Val) [t] → Expr Val Cont rs} {m : Mem 64}
    (hw : OpCode.wp (.permd idxTy t) (a₁.val, b₁.val, ()) P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr → P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalOpPermd target idxTy t (a₂, b₂, ()) k) m := by
  simp only [Bool.and_eq_true] at hsupp
  rw [OpCode.wp_permd] at hw
  have hidx_val := valsTup_legalArg target hG ha
  have hsrc_val := valsTup_legalArg target hG hb
  dsimp only [legalOpPermd]
  dsimp only [evalPermd] at hw
  by_cases hi : idxTy.beq v8i32 = true
  · rw [dite_eq_left hi] at hw ⊢
    have hIdxEq := Ty.beq_iff_eq.mp hi; subst hIdxEq
    by_cases ht : t.beq v8i32 = true
    · rw [dite_eq_left ht] at hw ⊢
      have hTEq := Ty.beq_iff_eq.mp ht; subst hTEq
      have h32supp : target.supportsTy i32 = true := by
        have h1 := ((Bool.and_eq_true _ _).mp hsupp.2).1
        have h2 := ((Bool.and_eq_true _ _).mp h1).1
        exact ((Bool.and_eq_true _ _).mp h2).1
      have hw32 : 32 ≤ target.widenWidth 32 := (opWp_widen_spec hv h32supp).2.1
      have hsc : wp Γ Q X
          (splitLegalToLeaves target v8i32 (legalArg target a₂) fun fi =>
           splitLegalToLeaves target v8i32 (legalArg target b₂) fun fs =>
           let (i0, i1, i2, i3, i4, i5, i6, i7, ()) := fi
           let (s0, s1, s2, s3, s4, s5, s6, s7, ()) := fs
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i0 fun r0 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i1 fun r1 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i2 fun r2 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i3 fun r3 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i4 fun r4 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i5 fun r5 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i6 fun r6 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i7 fun r7 =>
           packLeavesToLegal target v8i32 (r0, r1, r2, r3, r4, r5, r6, r7, ()) fun res =>
             k (res, ())) m := by
        rcases hvi : a₁.val with ⟨⟨⟨vi0, vi1⟩, ⟨vi2, vi3⟩⟩, ⟨⟨vi4, vi5⟩, ⟨vi6, vi7⟩⟩⟩
        rcases hvs : b₁.val with ⟨⟨⟨vs0, vs1⟩, ⟨vs2, vs3⟩⟩, ⟨⟨vs4, vs5⟩, ⟨vs6, vs7⟩⟩⟩
        rw [hvi] at hidx_val hw; rw [hvs] at hsrc_val hw
        refine splitLegalToLeaves_wp target v8i32 hsupp.1 (legalArg target a₂) _ hidx_val
          fun fi hfi =>
            splitLegalToLeaves_wp target v8i32 hsupp.2 (legalArg target b₂) _ hsrc_val
              fun fs hfs => ?_
        rcases fi with ⟨i0, i1, i2, i3, i4, i5, i6, i7, ⟨⟩⟩
        rcases fs with ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨⟩⟩
        dsimp only [v8i32, Ty.vec, LegalTarget.leafTys, List.append, leafVals, tupAppend] at hfi hfs
        have hi0 : i0.val = vi0.setWidth _ := (Prod.mk.inj hfi).1
        have hfi1 := (Prod.mk.inj hfi).2
        have hi1 : i1.val = vi1.setWidth _ := (Prod.mk.inj hfi1).1
        have hfi2 := (Prod.mk.inj hfi1).2
        have hi2 : i2.val = vi2.setWidth _ := (Prod.mk.inj hfi2).1
        have hfi3 := (Prod.mk.inj hfi2).2
        have hi3 : i3.val = vi3.setWidth _ := (Prod.mk.inj hfi3).1
        have hfi4 := (Prod.mk.inj hfi3).2
        have hi4 : i4.val = vi4.setWidth _ := (Prod.mk.inj hfi4).1
        have hfi5 := (Prod.mk.inj hfi4).2
        have hi5 : i5.val = vi5.setWidth _ := (Prod.mk.inj hfi5).1
        have hfi6 := (Prod.mk.inj hfi5).2
        have hi6 : i6.val = vi6.setWidth _ := (Prod.mk.inj hfi6).1
        have hi7 : i7.val = vi7.setWidth _ := (Prod.mk.inj (Prod.mk.inj hfi6).2).1
        have hs0 : s0.val = vs0.setWidth _ := (Prod.mk.inj hfs).1
        have hfs1 := (Prod.mk.inj hfs).2
        have hs1 : s1.val = vs1.setWidth _ := (Prod.mk.inj hfs1).1
        have hfs2 := (Prod.mk.inj hfs1).2
        have hs2 : s2.val = vs2.setWidth _ := (Prod.mk.inj hfs2).1
        have hfs3 := (Prod.mk.inj hfs2).2
        have hs3 : s3.val = vs3.setWidth _ := (Prod.mk.inj hfs3).1
        have hfs4 := (Prod.mk.inj hfs3).2
        have hs4 : s4.val = vs4.setWidth _ := (Prod.mk.inj hfs4).1
        have hfs5 := (Prod.mk.inj hfs4).2
        have hs5 : s5.val = vs5.setWidth _ := (Prod.mk.inj hfs5).1
        have hfs6 := (Prod.mk.inj hfs5).2
        have hs6 : s6.val = vs6.setWidth _ := (Prod.mk.inj hfs6).1
        have hs7 : s7.val = vs7.setWidth _ := (Prod.mk.inj (Prod.mk.inj hfs6).2).1
        refine scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi0 fun r0 hr0 =>
          scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi1 fun r1 hr1 =>
          scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi2 fun r2 hr2 =>
          scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi3 fun r3 hr3 =>
          scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi4 fun r4 hr4 =>
          scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi5 fun r5 hr5 =>
          scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi6 fun r6 hr6 =>
          scalarPermdOne_wp hw32 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi7 fun r7 hr7 => ?_
        refine packLeavesToLegal_wp target v8i32 hsupp.2 (r0, r1, r2, r3, r4, r5, r6, r7, ())
          (evalPermdVec8 (((vi0, vi1), (vi2, vi3)), ((vi4, vi5), (vi6, vi7)))
            (((vs0, vs1), (vs2, vs3)), ((vs4, vs5), (vs6, vs7))))
          (Prod.ext hr0 (Prod.ext hr1 (Prod.ext hr2 (Prod.ext hr3
            (Prod.ext hr4 (Prod.ext hr5 (Prod.ext hr6 (Prod.ext hr7 rfl))))))))
          fun res hres => hk _ _ (TRel.cons hres TRel.nil) hw
      by_cases hkp : target.keepsPacked v8i32 = true
      · rw [dite_eq_left hkp]
        by_cases hsup : target.vecIntOpSupported (.permd v8i32 v8i32) v8i32 false = true
        · rw [ite_bool_true hsup]
          rw [wp_let, op2_wp_eq, OpCode.wp_permd]; dsimp only [evalPermd]
          rw [dite_eq_left (ty_beq_self _), dite_eq_left (ty_beq_self _)]
          rw [opWp_packedToTup_fst hkp (legalArg target a₂) a₁.val hidx_val,
            opWp_packedToTup_fst hkp (legalArg target b₂) b₁.val hsrc_val]
          exact hk _ _ (TRel.cons (opWp_valsTup_tupToPacked hkp (Arg.var _, ())) TRel.nil) hw
        · rw [ite_bool_false hsup]; exact hsc
      · rw [dite_eq_right hkp]; exact hsc
    · rw [dite_eq_right ht] at hw ⊢
      exact hk _ _ (TRel.cons hsrc_val TRel.nil) hw
  · rw [dite_eq_right hi] at hw ⊢
    exact hk _ _ (TRel.cons hsrc_val TRel.nil) hw

end LegalWp

end LeanQbe.T
