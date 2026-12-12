module

public import LeanQbe.T.LegalWpSimdLemmas1

/-!
# Legalization 128-bit SIMD/SHA-256 lowering `_wp` lemmas (Part 2b)
-/

set_option autoImplicit false

namespace LeanQbe.T

section LegalWp

private theorem scalarShufb128_muxBytes_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (idx : Arg Val i8) :
    ∀ (bs : List (Arg Val i8)) (j : Nat)
      {k : Arg Val i8 → Expr Val Cont rs} {m : Mem 64},
      (∀ r : Arg Val i8,
        (bs ≠ [] → j ≤ idx.val.toNat → idx.val.toNat < j + bs.length →
          r.val = (bs.getD (idx.val.toNat - j) (.imm 0#8)).val) →
        wp Γ Q X (k r) m) →
      wp Γ Q X (scalarShufb128.muxBytes idx bs j k) m
  | [], j, k, m, hk => by
    dsimp only [scalarShufb128.muxBytes]
    exact hk (.imm 0#8) (fun hne _ _ => absurd rfl hne)
  | [b], j, k, m, hk => by
    dsimp only [scalarShufb128.muxBytes]
    apply hk b
    intro _ hle hlt
    simp only [List.length_singleton] at hlt
    have hsub : idx.val.toNat - j = 0 := by omega
    simp [hsub]
  | b :: b' :: bs, j, k, m, hk => by
    dsimp only [scalarShufb128.muxBytes]
    apply scalarShufb128_muxBytes_wp idx (b' :: bs) (j + 1)
    intro rest hRest
    dsimp only [wp, Op.wp, op2, op3, vals]
    rw [OpCode.wp_cmp]
    dsimp only [liftCmp, CmpOp.evalBits, Arg.val_imm,
      eq_mp_eq_cast, cast_eq]
    rw [OpCode.wp_select]
    dsimp only [Arg.val_var]
    apply hk (.var _)
    intro _ hle hlt
    by_cases hjEq : idx.val.toNat = j
    · have hj256 : j < 256 := by omega
      have hbEq : idx.val = BitVec.ofNat 8 j := by
        apply BitVec.eq_of_toNat_eq
        simp [hjEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj256]
      have hsub : idx.val.toNat - j = 0 := by omega
      rw [hsub, hbEq]
      simp
    · have hgt : j + 1 ≤ idx.val.toNat := by omega
      have hne : idx.val ≠ BitVec.ofNat 8 j := by
        intro hEq
        apply hjEq
        have := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at this
        have hlt256 : j < 256 := by omega
        omega
      have hRestEq :=
        hRest (List.cons_ne_nil _ _) hgt (by simp only [List.length_cons] at hlt ⊢; omega)
      have hsub : idx.val.toNat - j = (idx.val.toNat - (j + 1)) + 1 := by omega
      simp [hne, hRestEq, hsub]

private theorem scalarShufb128_doBytes_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {abs mbs : List (Arg Val i8)} {a m128 : BitVec 128}
    (hAbsLen : abs.length = 16)
    (hAbs : ∀ p, p < 16 → (abs.getD p (.imm 0#8)).val = bvLane 8 p a)
    (hMbs : ∀ p, p < 16 → (mbs.getD p (.imm 0#8)).val = bvLane 8 p m128) :
    ∀ (k : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs)
      (i : Nat) (acc : List (Arg Val i8)) (mem : Mem 64),
      acc.length = i →
      (∀ q, q < i → (acc.getD q (.imm 0#8)).val = bvLane 8 q (shuffleBytes a m128)) →
      (∀ r0 r1 r2 r3 : Arg Val i32,
        r0.val = bvLane 32 0 (shuffleBytes a m128) →
        r1.val = bvLane 32 1 (shuffleBytes a m128) →
        r2.val = bvLane 32 2 (shuffleBytes a m128) →
        r3.val = bvLane 32 3 (shuffleBytes a m128) →
        wp Γ Q X (k r0 r1 r2 r3) mem) →
      wp Γ Q X (scalarShufb128.doBytes k abs mbs i acc) mem := by
  intro k i
  suffices h : ∀ (n : Nat) (i : Nat), n = 16 - i →
      ∀ (acc : List (Arg Val i8)) (mem : Mem 64),
        acc.length = i →
        (∀ q, q < i → (acc.getD q (.imm 0#8)).val = bvLane 8 q (shuffleBytes a m128)) →
        (∀ r0 r1 r2 r3 : Arg Val i32,
          r0.val = bvLane 32 0 (shuffleBytes a m128) →
          r1.val = bvLane 32 1 (shuffleBytes a m128) →
          r2.val = bvLane 32 2 (shuffleBytes a m128) →
          r3.val = bvLane 32 3 (shuffleBytes a m128) →
          wp Γ Q X (k r0 r1 r2 r3) mem) →
        wp Γ Q X (scalarShufb128.doBytes k abs mbs i acc) mem by
    exact h (16 - i) i rfl
  intro n
  have hDoGe : ∀ (i : Nat), i ≥ 16 → ∀ acc,
      scalarShufb128.doBytes k abs mbs i acc = bytes16ToDwords4 acc k := fun i hge acc => by
    delta scalarShufb128.doBytes scalarShufb128.doBytes._unary
    rw [WellFounded.Nat.fix_eq]; dsimp only
    exact dite_eq_left_of_eq_true (eq_true hge)
  have hDoLt : ∀ (i : Nat), ¬(i ≥ 16) → ∀ acc,
      scalarShufb128.doBytes k abs mbs i acc =
        let mb := mbs.getD i (.imm 0#8)
        .let_ (op2 (.slt i8) mb (.imm 0#8)) fun (neg, ()) =>
        .let_ (op2 (.and i8) mb (.imm 15#8)) fun (idx, ()) =>
        scalarShufb128.muxBytes (.var idx) abs 0 fun sel =>
        .let_ (op3 (.select i8) (.var neg) (.imm 0#8) sel) fun (res, ()) =>
        scalarShufb128.doBytes k abs mbs (i + 1) (acc ++ [.var res]) := fun i hlt acc => by
    delta scalarShufb128.doBytes scalarShufb128.doBytes._unary
    conv => lhs; rw [WellFounded.Nat.fix_eq]
    dsimp only; exact dite_eq_right_of_eq_false (eq_false hlt)
  induction n with
  | zero =>
    intro i hi acc mem hLen hAcc hk
    rw [hDoGe i (by omega) acc]
    apply bytes16ToDwords4_wp (fun p hp => hAcc p (by omega)) hk
  | succ n ih =>
    intro i hi acc mem hLen hAcc hk
    have hiLt : i < 16 := by omega
    rw [hDoLt i (by omega) acc]
    dsimp only [wp, Op.wp, op2, vals]
    rw [OpCode.wp_cmp]
    dsimp only [liftCmp, CmpOp.evalBits, Arg.val_imm]
    rw [cast_eq]
    rw [OpCode.wp_and]; dsimp only [lift2, Arg.val_imm]
    apply scalarShufb128_muxBytes_wp (.var _) abs 0
    intro sel hSel
    dsimp only [wp, Op.wp, op3, vals]
    rw [OpCode.wp_select]
    dsimp only [Arg.val_var, Arg.val_imm]
    apply ih (i + 1) (by omega) _ mem (by simp [hLen])
    · intro q hq
      have hLaneEq : bvLane 8 i (shuffleBytes a m128) =
          let index := bvLane 8 i m128
          if index.msb then 0#8 else bvLane 8 (index.toNat % 16) a := by
        dsimp only [shuffleBytes]
        apply BitVec.eq_of_getLsbD_eq; intro bit hbit8
        rw [getLsbD_bvLane, getLsbD_bvOfLanes (by omega) _ (by omega)]
        have hdiv : (8 * i + bit) / 8 = i := by omega
        have hmod : (8 * i + bit) % 8 = bit := by omega
        have hlt16 : i < 128 / 8 := by omega
        have hzero : i / 16 = 0 := by omega
        simp [hbit8, hdiv, hmod, hlt16, hzero]
      by_cases hqi : q < i
      · rw [list_getD_append_left acc [.var _] (.imm 0#8) (by omega)]
        exact hAcc q hqi
      · have hqEq : q = i := by omega
        subst hqEq
        rw [hLaneEq]
        have hGet : ∀ (v : Val i8) (d : Arg Val i8),
            ((acc ++ [Arg.var v]).getD q d).val = v := by
          intro v d
          rw [← hLen, list_getD_append_right_eq]; rfl
        rw [hGet]
        have hMb := hMbs q hiLt
        have hSlt : ((mbs.getD q (.imm 0#8)).val.slt 0#8) = (bvLane 8 q m128).msb := by
          rw [hMb]; exact BitVec.slt_zero_eq_msb
        rw [hSlt]
        by_cases hMsb : (bvLane 8 q m128).msb = true
        · simp [hMsb]
        · simp only [hMsb, Bool.false_eq_true, ↓reduceIte]
          have hIdxMod :
            ((mbs.getD q (.imm 0#8)).val &&& 15#8).toNat = (bvLane 8 q m128).toNat % 16 := by
            rw [hMb]
            have h1 : ((bvLane 8 q m128) &&& 15#8).toNat = (bvLane 8 q m128).toNat &&& 15 := by simp
            rw [h1, show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          have hIdxLt : ((mbs.getD q (.imm 0#8)).val &&& 15#8).toNat < 16 := by
            rw [hIdxMod]; exact Nat.mod_lt _ (by omega)
          have hAbsNe : abs ≠ [] := by intro h; simp [h] at hAbsLen
          have hSelEq := hSel hAbsNe (by omega) (by rw [hAbsLen]; exact hIdxLt)
          dsimp only [Arg.val_var] at hSelEq
          rw [Nat.sub_zero, hIdxMod] at hSelEq
          have hRes := hAbs ((bvLane 8 q m128).toNat % 16) (Nat.mod_lt _ (by omega))
          exact hSelEq.trans hRes
    · exact hk

private theorem scalarShufb128_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a0 a1 a2 a3 m0 m1 m2 m3 : Arg Val i32} {a m128 : BitVec 128}
    (ha0 : a0.val = bvLane 32 0 a) (ha1 : a1.val = bvLane 32 1 a)
    (ha2 : a2.val = bvLane 32 2 a) (ha3 : a3.val = bvLane 32 3 a)
    (hm0 : m0.val = bvLane 32 0 m128) (hm1 : m1.val = bvLane 32 1 m128)
    (hm2 : m2.val = bvLane 32 2 m128) (hm3 : m3.val = bvLane 32 3 m128)
    {k : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs} {mem : Mem 64}
    (hk : ∀ r0 r1 r2 r3 : Arg Val i32,
      r0.val = bvLane 32 0 (shuffleBytes a m128) →
      r1.val = bvLane 32 1 (shuffleBytes a m128) →
      r2.val = bvLane 32 2 (shuffleBytes a m128) →
      r3.val = bvLane 32 3 (shuffleBytes a m128) →
      wp Γ Q X (k r0 r1 r2 r3) mem) :
    wp Γ Q X (scalarShufb128 a0 a1 a2 a3 m0 m1 m2 m3 k) mem := by
  dsimp only [scalarShufb128]
  apply dwords4ToBytes16_wp ha0 ha1 ha2 ha3; intro abs hAbsLen hAbs
  apply dwords4ToBytes16_wp hm0 hm1 hm2 hm3; intro mbs _ hMbs
  exact scalarShufb128_doBytes_wp hAbsLen hAbs hMbs k 0 [] mem rfl (fun _ h => absurd h (by omega))
    hk

public theorem scalarSha256rnds2_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2 wk3 : Arg Val i32}
    {cdgh abef wk : BitVec 128}
    (hcd0 : cd0.val = bvLane 32 0 cdgh) (hcd1 : cd1.val = bvLane 32 1 cdgh)
    (hcd2 : cd2.val = bvLane 32 2 cdgh) (hcd3 : cd3.val = bvLane 32 3 cdgh)
    (hab0 : ab0.val = bvLane 32 0 abef) (hab1 : ab1.val = bvLane 32 1 abef)
    (hab2 : ab2.val = bvLane 32 2 abef) (hab3 : ab3.val = bvLane 32 3 abef)
    (hwk0 : wk0.val = bvLane 32 0 wk) (hwk1 : wk1.val = bvLane 32 1 wk)
    {k : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r0 r1 r2 r3 : Arg Val i32,
      r0.val = bvLane 32 0 (Sha256.rounds2 cdgh abef wk) →
      r1.val = bvLane 32 1 (Sha256.rounds2 cdgh abef wk) →
      r2.val = bvLane 32 2 (Sha256.rounds2 cdgh abef wk) →
      r3.val = bvLane 32 3 (Sha256.rounds2 cdgh abef wk) →
      wp Γ Q X (k r0 r1 r2 r3) m) :
    wp Γ Q X (scalarSha256rnds2 cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2 wk3 k) m := by
  refine (scalarSha256rnds2_bundle .aarch64).wp
    (cd0, cd1, cd2, cd3, ab0, ab1, ab2, ab3, wk0, wk1, wk2, wk3, ())
    (k := fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3)
    fun (r0, r1, r2, r3, ()) heq => ?_
  dsimp only [valsTup, Tup.map] at heq
  rcases Prod.mk.inj heq with ⟨hr0, heq⟩
  rcases Prod.mk.inj heq with ⟨hr1, heq⟩
  rcases Prod.mk.inj heq with ⟨hr2, heq⟩
  rcases Prod.mk.inj heq with ⟨hr3, _⟩
  have hL : ∀ (idx : Nat), idx < 4 →
      bvLane 32 idx (Sha256.rounds2 cdgh abef wk) =
        let s : Sha256.State := { a := ab3.val, b := ab2.val, c := cd3.val, d := cd2.val,
                                  e := ab1.val, f := ab0.val, g := cd1.val, h := cd0.val }
        let s1 := s.round wk0.val
        let s2 := s1.round wk1.val
        if idx = 0 then s1.e else if idx = 1 then s2.e else if idx = 2 then s1.a else s2.a := by
    intro idx hIdx
    dsimp only [Sha256.rounds2]
    rw [hab0, hab1, hab2, hab3, hcd0, hcd1, hcd2, hcd3, hwk0, hwk1]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit32
    rw [getLsbD_bvLane, getLsbD_bvOfLanes (by omega) _ (by omega)]
    have hdiv : (32 * idx + bit) / 32 = idx := by omega
    have hmod : (32 * idx + bit) % 32 = bit := by omega
    have hlt4 : idx < 128 / 32 := by omega
    simp only [hbit32, decide_true, Bool.true_and, hdiv, hmod, hlt4, ↓reduceIte]
    rcases idx with _ | _ | _ | _ | _ <;> first | omega | rfl
  exact hk r0 r1 r2 r3
    (hr0.trans (hL 0 (by decide)).symm)
    (hr1.trans (hL 1 (by decide)).symm)
    (hr2.trans (hL 2 (by decide)).symm)
    (hr3.trans (hL 3 (by decide)).symm)

public theorem scalarSha256msg1_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i32} {w0123 w4 : BitVec 128}
    (ha0 : a0.val = bvLane 32 0 w0123) (ha1 : a1.val = bvLane 32 1 w0123)
    (ha2 : a2.val = bvLane 32 2 w0123) (ha3 : a3.val = bvLane 32 3 w0123)
    (hb0 : b0.val = bvLane 32 0 w4)
    {k : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r0 r1 r2 r3 : Arg Val i32,
      r0.val = bvLane 32 0 (Sha256.msg1 w0123 w4) →
      r1.val = bvLane 32 1 (Sha256.msg1 w0123 w4) →
      r2.val = bvLane 32 2 (Sha256.msg1 w0123 w4) →
      r3.val = bvLane 32 3 (Sha256.msg1 w0123 w4) →
      wp Γ Q X (k r0 r1 r2 r3) m) :
    wp Γ Q X (scalarSha256msg1 a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  refine (scalarSha256msg1_bundle .aarch64).wp (a0, a1, a2, a3, b0, b1, b2, b3, ())
    (k := fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3) ?_
  intro (r0, r1, r2, r3, ()) heq
  dsimp only [valsTup, Tup.map] at heq
  rcases Prod.mk.inj heq with ⟨hr0, heq⟩
  rcases Prod.mk.inj heq with ⟨hr1, heq⟩
  rcases Prod.mk.inj heq with ⟨hr2, heq⟩
  rcases Prod.mk.inj heq with ⟨hr3, _⟩
  have hL : ∀ (idx : Nat), idx < 4 →
      bvLane 32 idx (Sha256.msg1 w0123 w4) =
        bvLane 32 idx w0123 + Sha256.σ₀
          (if idx < 3 then bvLane 32 (idx + 1) w0123 else bvLane 32 0 w4) := by
    intro idx hIdx
    dsimp only [Sha256.msg1]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit32
    rw [getLsbD_bvLane, getLsbD_bvOfLanes (by omega) _ (by omega)]
    have hdiv : (32 * idx + bit) / 32 = idx := by omega
    have hmod : (32 * idx + bit) % 32 = bit := by omega
    have hlt4 : idx < 128 / 32 := by omega
    simp [hbit32, hdiv, hmod, hlt4]
  apply hk r0 r1 r2 r3
  · rw [hr0, ha0, ha1, hL 0 (by decide)]; rfl
  · rw [hr1, ha1, ha2, hL 1 (by decide)]; rfl
  · rw [hr2, ha2, ha3, hL 2 (by decide)]; rfl
  · rw [hr3, ha3, hb0, hL 3 (by decide)]; rfl

public theorem scalarSha256msg2_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {s0 s1 s2 s3 w0 w1 w2 w3 : Arg Val i32} {sums w : BitVec 128}
    (hs0 : s0.val = bvLane 32 0 sums) (hs1 : s1.val = bvLane 32 1 sums)
    (hs2 : s2.val = bvLane 32 2 sums) (hs3 : s3.val = bvLane 32 3 sums)
    (hw2 : w2.val = bvLane 32 2 w) (hw3 : w3.val = bvLane 32 3 w)
    {k : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r0 r1 r2 r3 : Arg Val i32,
      r0.val = bvLane 32 0 (Sha256.msg2 sums w) →
      r1.val = bvLane 32 1 (Sha256.msg2 sums w) →
      r2.val = bvLane 32 2 (Sha256.msg2 sums w) →
      r3.val = bvLane 32 3 (Sha256.msg2 sums w) →
      wp Γ Q X (k r0 r1 r2 r3) m) :
    wp Γ Q X (scalarSha256msg2 s0 s1 s2 s3 w0 w1 w2 w3 k) m := by
  refine (scalarSha256msg2_bundle .aarch64).wp (s0, s1, s2, s3, w0, w1, w2, w3, ())
    (k := fun (r0, r1, r2, r3, ()) => k r0 r1 r2 r3)
    fun (r0, r1, r2, r3, ()) heq => ?_
  dsimp only [valsTup, Tup.map] at heq
  rcases Prod.mk.inj heq with ⟨hr0, heq⟩
  rcases Prod.mk.inj heq with ⟨hr1, heq⟩
  rcases Prod.mk.inj heq with ⟨hr2, heq⟩
  rcases Prod.mk.inj heq with ⟨hr3, _⟩
  have hL : ∀ (idx : Nat), idx < 4 →
      bvLane 32 idx (Sha256.msg2 sums w) =
        let w16 := bvLane 32 0 sums + Sha256.σ₁ (bvLane 32 2 w)
        let w17 := bvLane 32 1 sums + Sha256.σ₁ (bvLane 32 3 w)
        let w18 := bvLane 32 2 sums + Sha256.σ₁ w16
        let w19 := bvLane 32 3 sums + Sha256.σ₁ w17
        if idx = 0 then w16 else if idx = 1 then w17 else if idx = 2 then w18 else w19 := by
    intro idx hIdx
    dsimp only [Sha256.msg2]
    apply BitVec.eq_of_getLsbD_eq; intro bit hbit32
    rw [getLsbD_bvLane, getLsbD_bvOfLanes (by omega) _ (by omega)]
    have hdiv : (32 * idx + bit) / 32 = idx := by omega
    have hmod : (32 * idx + bit) % 32 = bit := by omega
    have hlt4 : idx < 128 / 32 := by omega
    simp only [hbit32, decide_true, Bool.true_and, hdiv, hmod, hlt4, ↓reduceIte]
    rcases idx with _ | _ | _ | _ | _ <;> first | omega | rfl
  apply hk r0 r1 r2 r3
  · rw [hr0, hs0, hw2, hL 0 (by decide)]; rfl
  · rw [hr1, hs1, hw3, hL 1 (by decide)]; rfl
  · rw [hr2, hs0, hs2, hw2, hL 2 (by decide)]; rfl
  · rw [hr3, hs1, hs3, hw3, hL 3 (by decide)]; rfl

private theorem words64_head2_extract128 {w : Nat} (bits : BitVec w) (q rem : Nat)
    (w0 w1 : Arg Val i64) (ws : List (Arg Val i64))
    (hR : ∀ i, i < 128 * (rem + 1) →
      words64GetLsb (w0 :: w1 :: ws) i = bits.getLsbD (128 * q + i)) :
    w0.val = BitVec.extractLsb' 0 64 (BitVec.extractLsb' (128 * q) 128 bits) ∧
    w1.val = BitVec.extractLsb' 64 64 (BitVec.extractLsb' (128 * q) 128 bits) ∧
    (∀ i, i < 128 * rem → words64GetLsb ws i = bits.getLsbD (128 * (q + 1) + i)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro j hj64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    have hw := hR j (by clear bits w0 w1 ws hR; omega)
    have hlt128 : j < 128 := Nat.lt_trans hj64 (by decide)
    simpa [words64GetLsb, Nat.div_eq_of_lt hj64, Nat.mod_eq_of_lt hj64, hj64, hlt128] using hw
  · apply BitVec.eq_of_getLsbD_eq; intro j hj64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    have hdiv : (64 + j) / 64 = 1 := by clear bits w0 w1 ws hR; omega
    have hmod : (64 + j) % 64 = j := by clear bits w0 w1 ws hR; omega
    have hlt128 : 64 + j < 128 := by clear bits w0 w1 ws hR; omega
    have hw := hR (64 + j) (by clear bits w0 w1 ws hR; omega)
    simpa [words64GetLsb, hdiv, hmod, hj64, hlt128, Nat.add_assoc] using hw
  · intro i hi
    have hdiv : (128 + i) / 64 = i / 64 + 2 := by clear bits w0 w1 ws hR hi; omega
    have hmod : (128 + i) % 64 = i % 64 := by clear bits w0 w1 ws hR hi; omega
    have h := hR (128 + i) (by clear bits w0 w1 ws hR; omega)
    simp only [words64GetLsb, hdiv, hmod, List.getD, List.getElem?_cons_succ] at h
    rwa [show 128 * (q + 1) + i = 128 * q + (128 + i) by clear h bits w0 w1 ws hR hi; omega]

private theorem words64_append2_chunk128 {sz : Nat} (specFull : BitVec sz) (chunk : BitVec 128)
    (q : Nat) (acc : List (Arg Val i64)) (w0 w1 : Arg Val i64)
    (haccLen : acc.length = 2 * q)
    (hw0 : w0.val = BitVec.extractLsb' 0 64 chunk)
    (hw1 : w1.val = BitVec.extractLsb' 64 64 chunk)
    (hAcc : ∀ i, i < 128 * q → words64GetLsb acc i = specFull.getLsbD i)
    (hChunk : ∀ j, j < 128 → specFull.getLsbD (128 * q + j) = chunk.getLsbD j) :
    ∀ i, i < 128 * (q + 1) → words64GetLsb (acc ++ [w0, w1]) i = specFull.getLsbD i := by
  intro i hi
  by_cases hltOld : i < 128 * q
  · rw [words64GetLsb_append_left acc [w0, w1]
      (by rw [haccLen]; clear hw0 hw1 hAcc hChunk specFull chunk w0 w1; omega)]
    exact hAcc i hltOld
  · have hChunkEq := hChunk (i - 128 * q)
      (by clear haccLen hw0 hw1 hAcc hChunk specFull chunk acc w0 w1; omega)
    rw [show 128 * q + (i - 128 * q) = i by
      clear hChunkEq haccLen hw0 hw1 hAcc hChunk specFull chunk acc w0 w1; omega] at hChunkEq
    rw [hChunkEq]
    clear hChunkEq hAcc hChunk specFull
    by_cases hltMid : i < 128 * q + 64
    · have hdiv : i / 64 = acc.length := by
        rw [haccLen]; clear hw0 hw1 chunk w0 w1; omega
      have hmod : i % 64 = i - 128 * q := by
        clear hdiv haccLen hw0 hw1 chunk acc w0 w1; omega
      have hj64 : i - 128 * q < 64 := by
        clear hdiv haccLen hw0 hw1 chunk acc w0 w1; omega
      simp only [words64GetLsb, hdiv, hmod, List.getD, List.getElem?_append_right (Nat.le_refl _)]
      simp [hw0, hj64]
    · have hdiv : i / 64 = acc.length + 1 := by
        rw [haccLen]; clear hw0 hw1 chunk w0 w1; omega
      have hmod : i % 64 = i - (128 * q + 64) := by
        clear hdiv haccLen hw0 hw1 chunk acc w0 w1; omega
      have hj64 : i - (128 * q + 64) < 64 := by
        clear hdiv haccLen hw0 hw1 chunk acc w0 w1; omega
      simp only [words64GetLsb, hdiv, hmod, List.getD,
        List.getElem?_append_right (Nat.le_succ acc.length)]
      simp [hw1, hj64, show 64 + (i - (128 * q + 64)) = i - 128 * q by
        clear hdiv haccLen hw0 hw1 chunk acc w0 w1; omega]

private theorem legalSimdScalar128_goWords_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (on128 : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      (Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs) → Expr Val Cont rs)
    (spec128 : BitVec 128 → BitVec 128 → BitVec 128)
    (h128 : ∀ {a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i32} {u v : BitVec 128}
      (k : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs) (m : Mem 64),
      a0.val = bvLane 32 0 u → a1.val = bvLane 32 1 u → a2.val = bvLane 32 2 u →
        a3.val = bvLane 32 3 u →
      b0.val = bvLane 32 0 v → b1.val = bvLane 32 1 v → b2.val = bvLane 32 2 v →
        b3.val = bvLane 32 3 v →
      (∀ r0 r1 r2 r3 : Arg Val i32,
        r0.val = bvLane 32 0 (spec128 u v) →
        r1.val = bvLane 32 1 (spec128 u v) →
        r2.val = bvLane 32 2 (spec128 u v) →
        r3.val = bvLane 32 3 (spec128 u v) →
        wp Γ Q X (k r0 r1 r2 r3) m) →
      wp Γ Q X (on128 a0 a1 a2 a3 b0 b1 b2 b3 k) m)
    (t : Ty) (ht : target.supportsTy t = true) (hSize : t.size ≠ 0 ∧ t.size % 128 = 0)
    (xBits yBits specFull : BitVec t.size)
    (hChunks : ∀ q, q < t.size / 128 → ∀ j, j < 128 →
      specFull.getLsbD (128 * q + j) =
        (spec128 (BitVec.extractLsb' (128 * q) 128 xBits)
          (BitVec.extractLsb' (128 * q) 128 yBits)).getLsbD j) :
    ∀ (rem : Nat) (q : Nat), q + rem = t.size / 128 →
      ∀ (rx ry acc : List (Arg Val i64)) (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs)
        (m : Mem 64),
        rx.length = 2 * rem → ry.length = 2 * rem → acc.length = 2 * q →
        (∀ i, i < 128 * rem → words64GetLsb rx i = xBits.getLsbD (128 * q + i)) →
        (∀ i, i < 128 * rem → words64GetLsb ry i = yBits.getLsbD (128 * q + i)) →
        (∀ i, i < 128 * q → words64GetLsb acc i = specFull.getLsbD i) →
        (∀ res : Tup (Arg Val) (target.legalTys t),
          valsTup res = encodeVal target t (ofBits t specFull) →
          wp Γ Q X (k res) m) →
        wp Γ Q X (legalSimdScalar128.goWords target on128 t k rx ry acc) m
  | 0, q, hq, rx, ry, acc, k, m, hrxLen, hryLen, haccLen, _, _, hAcc, hk => by
    have hrxNil : rx = [] := List.eq_nil_of_length_eq_zero hrxLen
    have hryNil : ry = [] := List.eq_nil_of_length_eq_zero hryLen
    subst hrxNil hryNil
    dsimp only [legalSimdScalar128.goWords]
    apply unpackWords64ToLeaves_wp target hv t ht (words := acc) (off := 0) (v := ofBits t specFull)
    · intro i hi
      rw [Nat.zero_add, toBits_ofBits]
      have hiq : i < 128 * q := by
        have hdm := Nat.div_add_mod t.size 128
        rw [hSize.2, Nat.add_zero] at hdm
        rw [Nat.add_zero] at hq
        rw [hq, hdm]; exact hi
      exact hAcc i hiq
    · intro fres hFres
      exact packLeavesToLegal_wp target t ht fres (ofBits t specFull) hFres hk
  | rem + 1, q, hq, rx, ry, acc, k, m, hrxLen, hryLen, haccLen, hRx, hRy, hAcc, hk => by
    rcases rx with _ | ⟨x0, _ | ⟨x1, rxs⟩⟩
    · simp at hrxLen
    · simp only [List.length_cons, List.length_nil, Nat.mul_succ] at hrxLen
      cases Nat.succ.inj hrxLen
    · rcases ry with _ | ⟨y0, _ | ⟨y1, rys⟩⟩
      · simp at hryLen
      · simp only [List.length_cons, List.length_nil, Nat.mul_succ] at hryLen
        cases Nat.succ.inj hryLen
      · dsimp only [legalSimdScalar128.goWords]
        obtain ⟨hx0, hx1, hRx'⟩ := words64_head2_extract128 xBits q rem x0 x1 rxs hRx
        obtain ⟨hy0, hy1, hRy'⟩ := words64_head2_extract128 yBits q rem y0 y1 rys hRy
        apply words2ToDwords4_wp hx0 hx1; intro a0 a1 a2 a3 ha0 ha1 ha2 ha3
        apply words2ToDwords4_wp hy0 hy1; intro b0 b1 b2 b3 hb0 hb1 hb2 hb3
        apply h128 (u := BitVec.extractLsb' (128 * q) 128 xBits)
          (v := BitVec.extractLsb' (128 * q) 128 yBits) _ m ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
        intro r0 r1 r2 r3 hr0 hr1 hr2 hr3
        apply dwords4ToWords2_wp hr0 hr1 hr2 hr3; intro w0 w1 hw0 hw1
        have hq' : (q + 1) + rem = t.size / 128 := by
          rw [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]; exact hq
        have hrxLen' : rxs.length = 2 * rem := by
          simp only [List.length_cons, Nat.mul_succ] at hrxLen
          exact Nat.succ.inj (Nat.succ.inj hrxLen)
        have hryLen' : rys.length = 2 * rem := by
          simp only [List.length_cons, Nat.mul_succ] at hryLen
          exact Nat.succ.inj (Nat.succ.inj hryLen)
        have haccLen' : (acc ++ [w0, w1]).length = 2 * (q + 1) := by
          rw [List.length_append, haccLen]; rfl
        have hqLt : q < t.size / 128 := by
          rw [← hq]; exact Nat.lt_add_of_pos_right (Nat.succ_pos rem)
        exact legalSimdScalar128_goWords_wp target hv on128 spec128 h128 t ht hSize xBits yBits
          specFull hChunks rem (q + 1) hq' rxs rys (acc ++ [w0, w1]) k m
          hrxLen' hryLen' haccLen' hRx' hRy'
          (words64_append2_chunk128 specFull _ q acc w0 w1 haccLen hw0 hw1 hAcc (hChunks q hqLt)) hk

private theorem legalSimdScalar128_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (on128 : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      (Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs) → Expr Val Cont rs)
    (spec128 : BitVec 128 → BitVec 128 → BitVec 128)
    (h128 : ∀ {a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i32} {u v : BitVec 128}
      (k : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs) (m : Mem 64),
      a0.val = bvLane 32 0 u → a1.val = bvLane 32 1 u → a2.val = bvLane 32 2 u →
        a3.val = bvLane 32 3 u →
      b0.val = bvLane 32 0 v → b1.val = bvLane 32 1 v → b2.val = bvLane 32 2 v →
        b3.val = bvLane 32 3 v →
      (∀ r0 r1 r2 r3 : Arg Val i32,
        r0.val = bvLane 32 0 (spec128 u v) →
        r1.val = bvLane 32 1 (spec128 u v) →
        r2.val = bvLane 32 2 (spec128 u v) →
        r3.val = bvLane 32 3 (spec128 u v) →
        wp Γ Q X (k r0 r1 r2 r3) m) →
      wp Γ Q X (on128 a0 a1 a2 a3 b0 b1 b2 b3 k) m)
    (t : Ty) (ht : target.supportsTy t = true) (hSize : t.size ≠ 0 ∧ t.size % 128 = 0)
    (xs ys : Tup (Arg Val) (target.legalTys t)) (x y : Val t)
    (hx : valsTup xs = encodeVal target t x) (hy : valsTup ys = encodeVal target t y)
    (specFull : BitVec t.size)
    (hChunks : ∀ q, q < t.size / 128 → ∀ j, j < 128 →
      specFull.getLsbD (128 * q + j) =
        (spec128 (BitVec.extractLsb' (128 * q) 128 (toBits t x))
                 (BitVec.extractLsb' (128 * q) 128 (toBits t y))).getLsbD j)
    (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) (m : Mem 64)
    (hk : ∀ res : Tup (Arg Val) (target.legalTys t),
      valsTup res = encodeVal target t (ofBits t specFull) → wp Γ Q X (k res) m) :
    wp Γ Q X (legalSimdScalar128 target on128 t xs ys k) m := by
  dsimp only [legalSimdScalar128]
  apply splitLegalToLeaves_wp target t ht xs x hx; intro fx hFx
  apply splitLegalToLeaves_wp target t ht ys y hy; intro fy hFy
  apply packLeavesToWords64_wp target hv t ht hFx; intro wx hWx _ hWxDiv
  apply packLeavesToWords64_wp target hv t ht hFy; intro wy hWy _ hWyDiv
  have hMod64 : t.size % 64 = 0 := by omega
  have hWxLen : wx.length = 2 * (t.size / 128) := by rw [hWxDiv hMod64]; omega
  have hWyLen : wy.length = 2 * (t.size / 128) := by rw [hWyDiv hMod64]; omega
  apply legalSimdScalar128_goWords_wp target hv on128 spec128 h128 t ht hSize (toBits t x)
    (toBits t y)
    specFull hChunks (t.size / 128) 0 (by omega) wx wy [] k m hWxLen hWyLen rfl
  · intro i hi; rw [Nat.zero_add]; exact hWx i (by omega)
  · intro i hi; rw [Nat.zero_add]; exact hWy i (by omega)
  · intro i hi; omega
  · exact hk

private theorem bvLane_extractLsb_128 {w c k : Nat} (hck : c * k = 128) (v : BitVec w)
    (q r : Nat) (hr : r < k) :
    bvLane c (k * q + r) v = bvLane c r (BitVec.extractLsb' (128 * q) 128 v) := by
  have hlt128 : ∀ bit, bit < c → c * r + bit < 128 := fun bit hbit =>
    calc c * r + bit < c * r + c := Nat.add_lt_add_left hbit _
      _ = c * (r + 1) := (Nat.mul_succ c r).symm
      _ ≤ c * k := Nat.mul_le_mul_left c hr
      _ = 128 := hck
  have hadd : ∀ bit, 128 * q + (c * r + bit) = c * (k * q + r) + bit := by
    intro bit; rw [← hck, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [getLsbD_bvLane, getLsbD_bvLane, BitVec.getLsbD_extractLsb']
  simp only [hbit, decide_true, Bool.true_and, hlt128 bit hbit, hadd bit]

private theorem mul_add_div_mod {k q r : Nat} (hr : r < k) :
    (k * q + r) / k = q ∧ (k * q + r) % k = r ∧ r / k = 0 ∧ r % k = r := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  exact ⟨by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr],
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr⟩

private theorem chunk128_lane_arith {w c k q j : Nat} (hw : w % 128 = 0)
    (hc : 0 < c) (hck : c * k = 128) (hq : q < w / 128) (hj : j < 128) :
    128 * q + j < w ∧ (128 * q + j) / c = k * q + j / c ∧ (128 * q + j) % c = j % c ∧
      j / c < k ∧ k * q + j / c < w / c ∧ 128 / c = k := by
  have h128eq : 128 * q = c * (k * q) := by rw [← hck, Nat.mul_assoc]
  have h1 : 128 * q + j < w := by omega
  have h2 : (128 * q + j) / c = k * q + j / c := by
    rw [h128eq, Nat.mul_add_div hc]
  have h3 : (128 * q + j) % c = j % c := by
    rw [h128eq, Nat.mul_add_mod]
  have h4 : j / c < k := (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_comm k c, hck]; exact hj)
  have hw_eq : w = c * (k * (w / 128)) :=
    calc w = 128 * (w / 128) := by omega
      _ = c * (k * (w / 128)) := by rw [← hck, Nat.mul_assoc]
  have h5 : k * q + j / c < w / c := by
    have hwc : w / c = k * (w / 128) := by
      conv => lhs; rw [hw_eq]
      exact Nat.mul_div_right _ hc
    rw [hwc]
    have : k * q + k ≤ k * (w / 128) := by
      have hq1 : q + 1 ≤ w / 128 := hq
      calc k * q + k = k * (q + 1) := (Nat.mul_succ k q).symm
        _ ≤ k * (w / 128) := Nat.mul_le_mul_left k hq1
    omega
  have h6 : 128 / c = k := by rw [← hck]; exact Nat.mul_div_right k hc
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem extractLsb_128_bvOfLanes {w : Nat} (hw : w % 128 = 0)
    (c k : Nat) (hc : 0 < c) (hck : c * k = 128) {q : Nat} (hq : q < w / 128)
    (fW f128 : Nat → BitVec c) (hf : ∀ r, r < k → fW (k * q + r) = f128 r)
    {j : Nat} (hj : j < 128) :
    (bvOfLanes w c fW).getLsbD (128 * q + j) = (bvOfLanes 128 c f128).getLsbD j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chunk128_lane_arith hw hc hck hq hj
  rw [getLsbD_bvOfLanes hc fW h1, getLsbD_bvOfLanes hc f128 hj, h2, h3, h6,
    ite_eq_left h5, ite_eq_left h4, hf (j / c) h4]

private theorem extractLsb_128_shuffleDwords {w : Nat} (hw : w % 128 = 0)
    (v : BitVec w) (q : Nat) (hq : q < w / 128) (imm : BitVec 8) :
    ∀ j, j < 128 →
      (shuffleDwords v imm).getLsbD (128 * q + j) =
        (shuffleDwords (BitVec.extractLsb' (128 * q) 128 v) imm).getLsbD j := fun _ hj =>
  extractLsb_128_bvOfLanes hw 32 4 (by decide) rfl hq _ _ (fun r hr => by
    obtain ⟨hd, hm, hd0, hm0⟩ := mul_add_div_mod (q := q) hr
    simp only [hd, hm, hd0, hm0, Nat.mul_zero, Nat.zero_add]
    exact bvLane_extractLsb_128 rfl v q _ (Nat.mod_lt _ (by decide))) hj

private theorem extractLsb_128_blendWords {w : Nat} (hw : w % 128 = 0)
    (a b : BitVec w) (q : Nat) (hq : q < w / 128) (imm : BitVec 8) :
    ∀ j, j < 128 →
      (blendWords a b imm).getLsbD (128 * q + j) =
        (blendWords (BitVec.extractLsb' (128 * q) 128 a) (BitVec.extractLsb' (128 * q) 128 b)
          imm).getLsbD j := fun _ hj =>
  extractLsb_128_bvOfLanes hw 16 8 (by decide) rfl hq _ _ (fun r hr => by
    obtain ⟨_, hm, _, hm0⟩ := mul_add_div_mod (q := q) hr
    simp only [hm, hm0]
    cases imm.getLsbD r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact bvLane_extractLsb_128 rfl _ q r hr) hj

private theorem extractLsb_128_alignBytes {w : Nat} (hw : w % 128 = 0)
    (hi lo : BitVec w) (q : Nat) (hq : q < w / 128) (imm : BitVec 8) :
    ∀ j, j < 128 →
      (alignBytes hi lo imm).getLsbD (128 * q + j) =
        (alignBytes (BitVec.extractLsb' (128 * q) 128 hi) (BitVec.extractLsb' (128 * q) 128 lo)
          imm).getLsbD j := fun _ hj =>
  extractLsb_128_bvOfLanes hw 8 16 (by decide) rfl hq _ _ (fun r hr => by
    obtain ⟨hd, hm, hd0, hm0⟩ := mul_add_div_mod (q := q) hr
    simp only [hd, hm, hd0, hm0, Nat.mul_zero, Nat.zero_add]
    by_cases h16 : r + imm.toNat < 16
    · simp only [h16, ↓reduceIte]; exact bvLane_extractLsb_128 rfl lo q _ h16
    · by_cases h32 : r + imm.toNat < 32
      · have hsub : 16 * q + (r + imm.toNat) - 16 = 16 * q + (r + imm.toNat - 16) := by
          generalize imm.toNat = im at h16 h32 ⊢; clear hi lo imm hq hj hd hm hd0 hm0; omega
        have hlt : r + imm.toNat - 16 < 16 := by
          generalize imm.toNat = im at h16 h32 ⊢; clear hsub hi lo imm hq hj hd hm hd0 hm0; omega
        simp only [h16, h32, ↓reduceIte, hsub]
        exact bvLane_extractLsb_128 (c := 8) (k := 16) rfl hi q _ hlt
      · simp only [h16, h32, ↓reduceIte]) hj

private theorem extractLsb_128_shuffleBytes {w : Nat} (hw : w % 128 = 0)
    (a m : BitVec w) (q : Nat) (hq : q < w / 128) :
    ∀ j, j < 128 →
      (shuffleBytes a m).getLsbD (128 * q + j) =
        (shuffleBytes (BitVec.extractLsb' (128 * q) 128 a)
          (BitVec.extractLsb' (128 * q) 128 m)).getLsbD j := fun _ hj =>
  extractLsb_128_bvOfLanes hw 8 16 (by decide) rfl hq _ _ (fun r hr => by
    obtain ⟨hd, _, hd0, _⟩ := mul_add_div_mod (q := q) hr
    dsimp only
    rw [bvLane_extractLsb_128 (c := 8) (k := 16) rfl m q r hr, hd, hd0, Nat.mul_zero, Nat.zero_add]
    cases (bvLane 8 r (BitVec.extractLsb' (128 * q) 128 m)).msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact bvLane_extractLsb_128 (c := 8) (k := 16) rfl a q _ (Nat.mod_lt _ (by decide))
    · rfl) hj

private theorem extractLsb_128_toBits_pair_fst (a b : Ty) (ha : a.size % 128 = 0)
    (x : Val (.pair a b)) {q : Nat} (hq : q < a.size / 128) :
    BitVec.extractLsb' (128 * q) 128 (toBits (.pair a b) x) =
      BitVec.extractLsb' (128 * q) 128 (toBits a x.1) := by
  have hlt : ∀ i, i < 128 → 128 * q + i < a.size := by clear x; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, hlt i hi]

private theorem extractLsb_128_toBits_pair_snd (a b : Ty) (ha : a.size % 128 = 0)
    (x : Val (.pair a b)) (q : Nat) :
    BitVec.extractLsb' (128 * (a.size / 128 + q)) 128 (toBits (.pair a b) x) =
      BitVec.extractLsb' (128 * q) 128 (toBits b x.2) := by
  have hge : ∀ i, ¬(128 * (a.size / 128 + q) + i < a.size) := by clear x; omega
  have hsub : ∀ i, 128 * (a.size / 128 + q) + i - a.size = 128 * q + i := by clear x; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, hge i, hsub i]

private theorem simdPair_split_of_chunk128
    (bvOp : {w : Nat} → BitVec w → BitVec w → BitVec w)
    (hExt : ∀ {w : Nat} (_hw : w % 128 = 0) (u v : BitVec w) (q : Nat) (_hq : q < w / 128)
      (j : Nat) (_hj : j < 128),
      (bvOp u v).getLsbD (128 * q + j) =
        (bvOp (BitVec.extractLsb' (128 * q) 128 u)
          (BitVec.extractLsb' (128 * q) 128 v)).getLsbD j)
    (a b : Ty) (ha : a.size ≠ 0 ∧ a.size % 128 = 0) (hb : b.size ≠ 0 ∧ b.size % 128 = 0)
    (x y : Val (.pair a b)) :
    ofBits (.pair a b) (bvOp (toBits (.pair a b) x) (toBits (.pair a b) y)) =
      (ofBits a (bvOp (toBits a x.1) (toBits a y.1)),
       ofBits b (bvOp (toBits b x.2) (toBits b y.2))) := by
  have habMod : (a.pair b).size % 128 = 0 := by
    dsimp only [Ty.size]; clear bvOp hExt x y; omega
  dsimp only [ofBits]
  congr 1
  · congr 1
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb']; simp only [hj, decide_true, Bool.true_and, Nat.zero_add]
    have hqA : j / 128 < a.size / 128 := by clear bvOp hExt x y habMod; omega
    have hqAB : j / 128 < (a.pair b).size / 128 := by
      dsimp only [Ty.size]; clear bvOp hExt x y habMod; omega
    have hjMod : j % 128 < 128 := Nat.mod_lt j (by decide)
    conv => lhs; rw [← Nat.div_add_mod j 128]
    rw [hExt habMod _ _ (j / 128) hqAB (j % 128) hjMod,
      extractLsb_128_toBits_pair_fst a b ha.2 x hqA,
      extractLsb_128_toBits_pair_fst a b ha.2 y hqA,
      ← hExt ha.2 _ _ (j / 128) hqA (j % 128) hjMod, Nat.div_add_mod]
  · congr 1
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb']; simp only [hj, decide_true, Bool.true_and]
    have hqB : j / 128 < b.size / 128 := by clear bvOp hExt x y habMod; omega
    have hqAB : a.size / 128 + j / 128 < (a.pair b).size / 128 := by
      dsimp only [Ty.size]; clear bvOp hExt x y habMod; omega
    have hjMod : j % 128 < 128 := Nat.mod_lt j (by decide)
    have hAdd : a.size + j = 128 * (a.size / 128 + j / 128) + j % 128 := by
      clear bvOp hExt x y habMod hqB hqAB hjMod; omega
    rw [hAdd, hExt habMod _ _ (a.size / 128 + j / 128) hqAB (j % 128) hjMod,
      extractLsb_128_toBits_pair_snd a b ha.2 x (j / 128),
      extractLsb_128_toBits_pair_snd a b ha.2 y (j / 128),
      ← hExt hb.2 _ _ (j / 128) hqB (j % 128) hjMod, Nat.div_add_mod]

public theorem legalShufd_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (imm : BitVec 8) :
    ∀ (t : Ty), target.supportsTy t = true →
    ∀ (xs : Tup (Arg Val) (target.legalTys t)) (x : Val t),
      valsTup xs = encodeVal target t x →
      ∀ (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) (m : Mem 64),
        (∀ res : Tup (Arg Val) (target.legalTys t),
          valsTup res = encodeVal target t
            (if simd128Ok t then ofBits t (shuffleDwords (toBits t x) imm) else x) →
          wp Γ Q X (k res) m) →
        wp Γ Q X (legalShufd target imm t xs k) m
  | t, ht, xs, x, hx, k, m, hk => by
    by_cases hok : simd128Ok t = true
    · obtain ⟨hNe, hMod⟩ := simd128Ok_eq_true.mp hok
      simp only [hok, ↓reduceIte] at hk
      have hOn128 : ∀ {a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i32} {u _v : BitVec 128}
          (cont : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs)
            (mem : Mem 64),
          a0.val = bvLane 32 0 u → a1.val = bvLane 32 1 u → a2.val = bvLane 32 2 u →
            a3.val = bvLane 32 3 u →
          b0.val = bvLane 32 0 _v → b1.val = bvLane 32 1 _v → b2.val = bvLane 32 2 _v →
            b3.val = bvLane 32 3 _v →
          (∀ r0 r1 r2 r3 : Arg Val i32,
            r0.val = bvLane 32 0 (shuffleDwords u imm) →
            r1.val = bvLane 32 1 (shuffleDwords u imm) →
            r2.val = bvLane 32 2 (shuffleDwords u imm) →
            r3.val = bvLane 32 3 (shuffleDwords u imm) →
            wp Γ Q X (cont r0 r1 r2 r3) mem) →
          wp Γ Q X (match scalarShufd128 imm a0 a1 a2 a3 with
            | (r0, r1, r2, r3) => cont r0 r1 r2 r3)
            mem := by
        intro a0 a1 a2 a3 b0 b1 b2 b3 u _v cont mem ha0 ha1 ha2 ha3 _ _ _ _ hcont
        rcases scalarShufd128_eq imm ha0 ha1 ha2 ha3 with ⟨h0, h1, h2, h3⟩
        exact hcont _ _ _ _ h0 h1 h2 h3
      cases t with
      | bool | bits _ | float _ =>
        dsimp only [legalShufd]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact legalSimdScalar128_wp target hv _ (fun u _ => shuffleDwords u imm) hOn128
          _ ht ⟨hNe, hMod⟩ xs xs x x hx hx _
          (fun q hq j hj => extractLsb_128_shuffleDwords hMod (toBits _ x) q hq imm j hj)
          k m hk
      | pair a b =>
        dsimp only [legalShufd]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hPack : target.keepsPacked (.pair a b) = true
        · simp only [hPack, ↓reduceDIte]
          by_cases hVec : target.vecIntOpSupported (.shufd (.pair a b) imm) (.pair a b) false = true
          · simp only [hVec, ↓reduceIte]
            dsimp only [wp, Op.wp, op1, vals]
            rw [OpCode.wp_shufd]
            simp only [hok, ↓reduceIte]
            have hx' : (packedToTup hPack xs).fst.val = x := by
              have h1 := valsTup_packedToTup_encode target hPack hx
              rw [valsTup_single] at h1
              exact congrArg Prod.fst h1
            rw [hx']
            apply hk
            exact valsTup_tupToPacked_encode target hPack rfl
          · simp only [hVec, Bool.false_eq_true, ↓reduceIte]
            exact legalSimdScalar128_wp target hv _ (fun u _ => shuffleDwords u imm) hOn128
              (.pair a b) ht ⟨hNe, hMod⟩ xs xs x x hx hx _
              (fun q hq j hj =>
                extractLsb_128_shuffleDwords hMod (toBits (.pair a b) x) q hq imm j hj)
              k m hk
        · have hPackF : target.keepsPacked (.pair a b) = false := Bool.eq_false_iff.mpr hPack
          simp only [hPack]
          by_cases hSplit128 :
            (a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0) = true
          · simp only [hSplit128, ↓reduceIte]
            rcases (by simpa [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hSplit128 :
                ((a.size ≠ 0 ∧ a.size % 128 = 0) ∧ b.size ≠ 0) ∧ b.size % 128 = 0) with
              ⟨⟨⟨haNe, haMod⟩, hbNe⟩, hbMod⟩
            have haOk : simd128Ok a = true := simd128Ok_eq_true.mpr ⟨haNe, haMod⟩
            have hbOk : simd128Ok b = true := simd128Ok_eq_true.mpr ⟨hbNe, hbMod⟩
            have hSupPair : target.supportsTy a = true ∧ target.supportsTy b = true := by
              simpa [LegalTarget.supportsTy] using ht
            have hSplitXs := tupSplit_valsTup (fx := splitToTup hPackF xs)
            rw [valsTup_splitToTup_encode target hPackF hx] at hSplitXs
            have hxa : valsTup (tupSplit (splitToTup hPackF xs)).1 = encodeVal target a x.1 := by
              simpa [tupSplit_tupAppend] using (congrArg Prod.fst hSplitXs).symm
            have hxb : valsTup (tupSplit (splitToTup hPackF xs)).2 = encodeVal target b x.2 := by
              simpa [tupSplit_tupAppend] using (congrArg Prod.snd hSplitXs).symm
            apply legalShufd_wp target hv imm a hSupPair.1 _ x.1 hxa
            intro ra hRa; simp only [haOk, ↓reduceIte] at hRa
            apply legalShufd_wp target hv imm b hSupPair.2 _ x.2 hxb
            intro rb hRb; simp only [hbOk, ↓reduceIte] at hRb
            apply hk
            apply valsTup_tupToSplit_encode target hPackF
            rw [simdPair_split_of_chunk128 (fun u _ => shuffleDwords u imm)
              (fun hw u _ q hq j hj => extractLsb_128_shuffleDwords hw u q hq imm j hj)
              a b ⟨haNe, haMod⟩ ⟨hbNe, hbMod⟩ x x]
            rw [valsTup_tupAppend, hRa, hRb]
          · simp only [hSplit128, Bool.false_eq_true, ↓reduceIte]
            exact legalSimdScalar128_wp target hv _ (fun u _ => shuffleDwords u imm) hOn128
              (.pair a b) ht ⟨hNe, hMod⟩ xs xs x x hx hx _
              (fun q hq j hj =>
                extractLsb_128_shuffleDwords hMod (toBits (.pair a b) x) q hq imm j hj)
              k m hk
    · have hokf : simd128Ok t = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte] at hk
      cases t <;> (dsimp only [legalShufd]; rw [hokf]; exact hk xs hx)

private theorem legalSimdBin_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (mkCode : (u : Ty) → OpCode [u, u] [u])
    (bvOp : {w : Nat} → BitVec w → BitVec w → BitVec w)
    (hwp : ∀ u (x y : Val u) p, OpCode.wp (mkCode u) (x, y, ()) p =
      p (if simd128Ok u then ofBits u (bvOp (toBits u x) (toBits u y)) else x, ()))
    (scalar128 : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 →
      (Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs) → Expr Val Cont rs)
    (hOn128 : ∀ {a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i32} {u v : BitVec 128}
      (cont : Arg Val i32 → Arg Val i32 → Arg Val i32 → Arg Val i32 → Expr Val Cont rs)
      (mem : Mem 64),
      a0.val = bvLane 32 0 u → a1.val = bvLane 32 1 u → a2.val = bvLane 32 2 u →
        a3.val = bvLane 32 3 u →
      b0.val = bvLane 32 0 v → b1.val = bvLane 32 1 v → b2.val = bvLane 32 2 v →
        b3.val = bvLane 32 3 v →
      (∀ r0 r1 r2 r3 : Arg Val i32,
        r0.val = bvLane 32 0 (bvOp u v) → r1.val = bvLane 32 1 (bvOp u v) →
        r2.val = bvLane 32 2 (bvOp u v) → r3.val = bvLane 32 3 (bvOp u v) →
        wp Γ Q X (cont r0 r1 r2 r3) mem) →
      wp Γ Q X (scalar128 a0 a1 a2 a3 b0 b1 b2 b3 cont) mem)
    (hExt : ∀ {w : Nat} (_hw : w % 128 = 0) (u v : BitVec w) q (_hq : q < w / 128)
      j (_hj : j < 128),
      (bvOp u v).getLsbD (128 * q + j) =
        (bvOp (BitVec.extractLsb' (128 * q) 128 u) (BitVec.extractLsb' (128 * q) 128 v)).getLsbD j)
    (legalFn : (t : Ty) → Tup (Arg Val) (target.legalTys t) → Tup (Arg Val) (target.legalTys t) →
      (Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) → Expr Val Cont rs)
    (hlegal_pair : ∀ a b xs ys k,
      legalFn (.pair a b) xs ys k =
        if !simd128Ok (.pair a b) then k xs
        else if h : target.keepsPacked (.pair a b) then
          let xs' := packedToTup h xs
          let ys' := packedToTup h ys
          if target.vecIntOpSupported (mkCode (.pair a b)) (.pair a b) false then
            .let_ (op2 (mkCode (.pair a b)) xs'.1 ys'.1) fun (r, ()) =>
              k (tupToPacked h (.var r, ()))
          else legalSimdScalar128 target scalar128 (.pair a b) xs ys k
        else if a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0 then
          let hf := Bool.eq_false_iff.mpr h
          let (xa, xb) := tupSplit (splitToTup hf xs)
          let (ya, yb) := tupSplit (splitToTup hf ys)
          legalFn a xa ya fun ra => legalFn b xb yb fun rb =>
            k (tupToSplit hf (tupAppend ra rb))
        else legalSimdScalar128 target scalar128 (.pair a b) xs ys k)
    (hlegal_base : ∀ t, (∀ a b, t ≠ .pair a b) → ∀ xs ys k,
      legalFn t xs ys k =
        if !simd128Ok t then k xs
        else legalSimdScalar128 target scalar128 t xs ys k) :
    ∀ (t : Ty), target.supportsTy t = true →
    ∀ (xs ys : Tup (Arg Val) (target.legalTys t)) (x y : Val t),
      valsTup xs = encodeVal target t x → valsTup ys = encodeVal target t y →
      ∀ (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) (m : Mem 64),
        (∀ res : Tup (Arg Val) (target.legalTys t),
          valsTup res = encodeVal target t
            (if simd128Ok t then ofBits t (bvOp (toBits t x) (toBits t y)) else x) →
          wp Γ Q X (k res) m) →
        wp Γ Q X (legalFn t xs ys k) m
  | t, ht, xs, ys, x, y, hx, hy, k, m, hk => by
    by_cases hok : simd128Ok t = true
    · obtain ⟨hNe, hMod⟩ := simd128Ok_eq_true.mp hok
      simp only [hok, ↓reduceIte] at hk
      cases t with
      | bool =>
        rw [hlegal_base .bool (fun _ _ h => by cases h)]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact legalSimdScalar128_wp target hv _ bvOp hOn128 _ ht ⟨hNe, hMod⟩ xs ys x y hx hy _
          (fun q hq j hj => hExt hMod (toBits _ x) (toBits _ y) q hq j hj) k m hk
      | bits n =>
        rw [hlegal_base (.bits n) (fun _ _ h => by cases h)]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact legalSimdScalar128_wp target hv _ bvOp hOn128 _ ht ⟨hNe, hMod⟩ xs ys x y hx hy _
          (fun q hq j hj => hExt hMod (toBits _ x) (toBits _ y) q hq j hj) k m hk
      | float f =>
        rw [hlegal_base (.float f) (fun _ _ h => by cases h)]
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact legalSimdScalar128_wp target hv _ bvOp hOn128 _ ht ⟨hNe, hMod⟩ xs ys x y hx hy _
          (fun q hq j hj => hExt hMod (toBits _ x) (toBits _ y) q hq j hj) k m hk
      | pair a b =>
        rw [hlegal_pair]; simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hPack : target.keepsPacked (.pair a b) = true
        · simp only [hPack, ↓reduceDIte]
          by_cases hVec : target.vecIntOpSupported (mkCode (.pair a b)) (.pair a b) false = true
          · simp only [hVec, ↓reduceIte]
            dsimp only [wp, Op.wp, op2, vals]
            rw [hwp]
            simp only [hok, ↓reduceIte]
            have hx' : (packedToTup hPack xs).fst.val = x := by
              have h1 := valsTup_packedToTup_encode target hPack hx
              rw [valsTup_single] at h1
              exact congrArg Prod.fst h1
            have hy' : (packedToTup hPack ys).fst.val = y := by
              have h1 := valsTup_packedToTup_encode target hPack hy
              rw [valsTup_single] at h1
              exact congrArg Prod.fst h1
            rw [hx', hy']
            exact hk _ (valsTup_tupToPacked_encode target hPack rfl)
          · simp only [hVec, Bool.false_eq_true, ↓reduceIte]
            exact legalSimdScalar128_wp target hv _ bvOp hOn128 (.pair a b) ht ⟨hNe, hMod⟩
              xs ys x y hx hy _
              (fun q hq j hj => hExt hMod (toBits (.pair a b) x) (toBits (.pair a b) y) q hq j hj)
              k m hk
        · have hPackF : target.keepsPacked (.pair a b) = false := Bool.eq_false_iff.mpr hPack
          simp only [hPack]
          by_cases hSplit128 :
            (a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0) = true
          · simp only [hSplit128, ↓reduceIte]
            rcases (by simpa [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hSplit128 :
                ((a.size ≠ 0 ∧ a.size % 128 = 0) ∧ b.size ≠ 0) ∧ b.size % 128 = 0) with
              ⟨⟨⟨haNe, haMod⟩, hbNe⟩, hbMod⟩
            have haOk : simd128Ok a = true := simd128Ok_eq_true.mpr ⟨haNe, haMod⟩
            have hbOk : simd128Ok b = true := simd128Ok_eq_true.mpr ⟨hbNe, hbMod⟩
            have hSupPair : target.supportsTy a = true ∧ target.supportsTy b = true := by
              simpa [LegalTarget.supportsTy] using ht
            have hSplitXs := tupSplit_valsTup (fx := splitToTup hPackF xs)
            rw [valsTup_splitToTup_encode target hPackF hx] at hSplitXs
            have hSplitYs := tupSplit_valsTup (fx := splitToTup hPackF ys)
            rw [valsTup_splitToTup_encode target hPackF hy] at hSplitYs
            have hxa : valsTup (tupSplit (splitToTup hPackF xs)).1 = encodeVal target a x.1 := by
              simpa [tupSplit_tupAppend] using (congrArg Prod.fst hSplitXs).symm
            have hxb : valsTup (tupSplit (splitToTup hPackF xs)).2 = encodeVal target b x.2 := by
              simpa [tupSplit_tupAppend] using (congrArg Prod.snd hSplitXs).symm
            have hya : valsTup (tupSplit (splitToTup hPackF ys)).1 = encodeVal target a y.1 := by
              simpa [tupSplit_tupAppend] using (congrArg Prod.fst hSplitYs).symm
            have hyb : valsTup (tupSplit (splitToTup hPackF ys)).2 = encodeVal target b y.2 := by
              simpa [tupSplit_tupAppend] using (congrArg Prod.snd hSplitYs).symm
            apply legalSimdBin_wp target hv mkCode bvOp hwp scalar128 hOn128 hExt legalFn
              hlegal_pair hlegal_base a hSupPair.1 _ _ x.1 y.1 hxa hya
            intro ra hRa; simp only [haOk, ↓reduceIte] at hRa
            apply legalSimdBin_wp target hv mkCode bvOp hwp scalar128 hOn128 hExt legalFn
              hlegal_pair hlegal_base b hSupPair.2 _ _ x.2 y.2 hxb hyb
            intro rb hRb; simp only [hbOk, ↓reduceIte] at hRb
            apply hk
            apply valsTup_tupToSplit_encode target hPackF
            rw [simdPair_split_of_chunk128 bvOp
              (fun hw u v q hq j hj => hExt hw u v q hq j hj)
              a b ⟨haNe, haMod⟩ ⟨hbNe, hbMod⟩ x y, valsTup_tupAppend, hRa, hRb]
          · simp only [hSplit128, Bool.false_eq_true, ↓reduceIte]
            exact legalSimdScalar128_wp target hv _ bvOp hOn128 (.pair a b) ht ⟨hNe, hMod⟩
              xs ys x y hx hy _
              (fun q hq j hj => hExt hMod (toBits (.pair a b) x) (toBits (.pair a b) y) q hq j hj)
              k m hk
    · have hokf : simd128Ok t = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte] at hk
      cases t with
      | bool =>
        rw [hlegal_base .bool (fun _ _ h => by cases h)]
        simp only [hokf, Bool.not_false, ↓reduceIte]; exact hk xs hx
      | bits n =>
        rw [hlegal_base (.bits n) (fun _ _ h => by cases h)]
        simp only [hokf, Bool.not_false, ↓reduceIte]; exact hk xs hx
      | float f =>
        rw [hlegal_base (.float f) (fun _ _ h => by cases h)]
        simp only [hokf, Bool.not_false, ↓reduceIte]; exact hk xs hx
      | pair a b =>
        rw [hlegal_pair]
        simp only [hokf, Bool.not_false, ↓reduceIte]; exact hk xs hx

public theorem legalBlendw_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (imm : BitVec 8) :
    ∀ (t : Ty), target.supportsTy t = true →
    ∀ (xs ys : Tup (Arg Val) (target.legalTys t)) (x y : Val t),
      valsTup xs = encodeVal target t x → valsTup ys = encodeVal target t y →
      ∀ (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) (m : Mem 64),
        (∀ res : Tup (Arg Val) (target.legalTys t),
          valsTup res = encodeVal target t
            (if simd128Ok t then ofBits t (blendWords (toBits t x) (toBits t y) imm) else x) →
          wp Γ Q X (k res) m) →
        wp Γ Q X (legalBlendw target imm t xs ys k) m :=
  legalSimdBin_wp target hv (fun u => .blendw u imm) (fun u v => blendWords u v imm)
    (fun u x y p => OpCode.wp_blendw u imm (x, y, ()) p) (scalarBlendw128 imm)
    (fun _ _ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc =>
      scalarBlendw128_wp imm ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc)
    (fun hw u v q hq j hj => extractLsb_128_blendWords hw u v q hq imm j hj)
    (legalBlendw target imm) (fun _ _ _ _ _ => rfl)
    (fun | .bool | .bits _ | .float _ => fun _ _ _ _ => rfl
         | .pair a b => fun h _ _ _ => absurd rfl (h a b))

public theorem legalAlignr_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (imm : BitVec 8) :
    ∀ (t : Ty), target.supportsTy t = true →
    ∀ (xs ys : Tup (Arg Val) (target.legalTys t)) (x y : Val t),
      valsTup xs = encodeVal target t x → valsTup ys = encodeVal target t y →
      ∀ (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) (m : Mem 64),
        (∀ res : Tup (Arg Val) (target.legalTys t),
          valsTup res = encodeVal target t
            (if simd128Ok t then ofBits t (alignBytes (toBits t x) (toBits t y) imm) else x) →
          wp Γ Q X (k res) m) →
        wp Γ Q X (legalAlignr target imm t xs ys k) m :=
  legalSimdBin_wp target hv (fun u => .alignr u imm) (fun u v => alignBytes u v imm)
    (fun u x y p => OpCode.wp_alignr u imm (x, y, ()) p) (scalarAlignr128 imm)
    (fun _ _ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc =>
      scalarAlignr128_wp imm ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc)
    (fun hw u v q hq j hj => extractLsb_128_alignBytes hw u v q hq imm j hj)
    (legalAlignr target imm) (fun _ _ _ _ _ => rfl)
    (fun | .bool | .bits _ | .float _ => fun _ _ _ _ => rfl
         | .pair a b => fun h _ _ _ => absurd rfl (h a b))

public theorem legalShufb_wp (target : LegalTarget) (hv : target.valid = true)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (t : Ty), target.supportsTy t = true →
    ∀ (xs ys : Tup (Arg Val) (target.legalTys t)) (x y : Val t),
      valsTup xs = encodeVal target t x → valsTup ys = encodeVal target t y →
      ∀ (k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs) (m : Mem 64),
        (∀ res : Tup (Arg Val) (target.legalTys t),
          valsTup res = encodeVal target t
            (if simd128Ok t then ofBits t (shuffleBytes (toBits t x) (toBits t y)) else x) →
          wp Γ Q X (k res) m) →
        wp Γ Q X (legalShufb target t xs ys k) m :=
  legalSimdBin_wp target hv .shufb shuffleBytes
    (fun u x y p => OpCode.wp_shufb u (x, y, ()) p) scalarShufb128
    (fun _ _ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc =>
      scalarShufb128_wp ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc)
    (fun hw u v q hq j hj => extractLsb_128_shuffleBytes hw u v q hq j hj)
    (legalShufb target) (fun _ _ _ _ _ => rfl)
    (fun | .bool | .bits _ | .float _ => fun _ _ _ _ => rfl
         | .pair a b => fun h _ _ _ => absurd rfl (h a b))


end LegalWp

end LeanQbe.T
