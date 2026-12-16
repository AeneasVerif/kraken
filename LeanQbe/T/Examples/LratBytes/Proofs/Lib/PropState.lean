/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import Kraken.Separation

/-!
# Shared Propagation-State & Trail Lemmas (`LratBytes.Proofs.Lib.PropState`)

Exports `PState` separation helpers, full & partial backtracking (`backtrack_spec`,
`partialBacktrack_spec`), literal assignment (`assignedLit_pstate`, `assignLitChecked_spec`),
`rupPhase1_spec`, `rupInner_ext_spec` / `rupInner_spec`, and `wsRupRest` assembly helpers
shared across `lb_rup_check`, `lb_rat_check`, and `lb_rat_exhaustive`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.LratBytes

public theorem pstate_sep {mv : Nat} {vb tb te : BitVec 64} {assign : Assignment}
    {trail tf : List (BitVec 64)} {N : Nat} {F : Mem 64 → Prop} {m : Mem 64} :
    (PState mv vb tb te assign trail tf N ⋆ F) m ↔
      te = tb + BitVec.ofNat 64 (4 * trail.length) ∧ TrailCoversAssign mv assign trail ∧
      (∀ t ∈ trail, IsValidLit mv t) ∧ trail.length + tf.length = N ∧
      ((byte1Array vb (assignBytes mv assign) ⋆ int4Array tb (trail ++ tf)) ⋆ F) m := by
  unfold PState; simp only [sep_pure_l]

/-- `assign` extends `baseAssign` only at variables listed in `extTrail`, all previously
unassigned in `baseAssign`. -/
public noncomputable def CleanExt (mv : Nat) (baseAssign assign : Assignment)
    (extTrail : List (BitVec 64)) : Prop :=
  (∀ i < mv + 1, assignByte assign i ≠ assignByte baseAssign i →
    ∃ x ∈ extTrail, (bvAbs x).toNat = i) ∧
  ∀ x ∈ extTrail, assignByte baseAssign (bvAbs x).toNat = 0

public theorem cleanExt_refl (mv : Nat) (baseAssign : Assignment) :
    CleanExt mv baseAssign baseAssign [] :=
  ⟨fun _ _ h => absurd rfl h, fun _ hm => nomatch hm⟩

public theorem cleanExt_insert {mv : Nat} {baseAssign assign : Assignment}
    {extTrail : List (BitVec 64)} {wlit : BitVec 64}
    (hclean : CleanExt mv baseAssign assign extTrail) (hwlit : IsValidLit mv wlit)
    (hun : assign.get? (toLiteral wlit).1 = none) :
    CleanExt mv baseAssign (assign.insert (toLiteral wlit).1 (toLiteral wlit).2)
      (extTrail ++ [wlit]) := by
  have hpos := bvAbs_pos hwlit
  have hi_lt : (bvAbs wlit).toNat < mv + 1 := by have := hwlit.2.2.1; wnf_omega
  have hidx_eq : (toLiteral wlit).1 = (bvAbs wlit).toNat := rfl
  have ha0 : assignByte assign (bvAbs wlit).toNat = 0 := by simp [assignByte, ← hidx_eq, hun]
  have hb0 : assignByte baseAssign (bvAbs wlit).toNat = 0 := by
    exact Classical.byContradiction fun hne => by
      obtain ⟨x, hx, hxeq⟩ := hclean.1 (bvAbs wlit).toNat hi_lt (by simpa [ha0] using Ne.symm hne)
      exact absurd (hxeq ▸ hclean.2 x hx) hne
  refine ⟨fun i hi hneq => ?_, fun x hx => ?_⟩
  · by_cases heq : i = (bvAbs wlit).toNat
    · exact ⟨wlit, by simp, heq.symm⟩
    · have hsame : assignByte (assign.insert (toLiteral wlit).1 (toLiteral wlit).2) i =
          assignByte assign i := by
        simp [assignByte, Assignment.get?_insert_of_ne (fun h => heq (hidx_eq ▸ h.symm))]
      obtain ⟨x, hx, hxeq⟩ := hclean.1 i hi (hsame ▸ hneq)
      exact ⟨x, List.mem_append_left _ hx, hxeq⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hclean.2 x hx
    · obtain rfl := List.mem_singleton.mp hx; exact hb0

private theorem clearTrailBytes_cleanExt {mv : Nat} {baseAssign assign : Assignment}
    {extTrail : List (BitVec 64)} (hclean : CleanExt mv baseAssign assign extTrail) :
    clearTrailBytes (assignBytes mv assign) extTrail = assignBytes mv baseAssign := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hi' : i < mv + 1 := by simpa using hi
  rw [getElem_clearTrailBytes (assignBytes mv assign) extTrail (by simpa using hi'),
    getElem_assignBytes mv assign hi', getElem_assignBytes mv baseAssign hi']
  by_cases hex : ∃ tlit ∈ extTrail, (bvAbs tlit).toNat = i
  · simp only [hex, ↓reduceIte]
    obtain ⟨tlit, hmem, rfl⟩ := hex
    exact (hclean.2 tlit hmem).symm
  · simp only [hex, ↓reduceIte]
    exact Classical.byContradiction fun hne => hex (hclean.1 i hi' hne)

public theorem partialBacktrack_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te_base te : BitVec 64} {mv N : Nat} {baseAssign assign : Assignment}
    {baseTrail extTrail tf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kc : Expr Val Cont rs} (htfit : 4 * N < 2 ^ 64)
    (hteb : te_base = tb + BitVec.ofNat 64 (4 * baseTrail.length))
    (hbase_cov : TrailCoversAssign mv baseAssign baseTrail)
    (hclean : CleanExt mv baseAssign assign extTrail)
    (hm : (PState mv vb tb te assign (baseTrail ++ extTrail) tf N ⋆ R) m)
    (hk : ∀ m', (PState mv vb tb te_base baseAssign baseTrail (extTrail ++ tf) N ⋆ R) m' →
      wp Γ Q X kc m') :
    wp Γ Q X (backtrack vb te_base te kc) m := by
  obtain ⟨hte, _, hvalid, hlen, hm0⟩ := pstate_sep.mp hm
  have hbase_val : ∀ t ∈ baseTrail, IsValidLit mv t :=
    fun t ht => hvalid t (List.mem_append_left _ ht)
  unfold backtrack
  refine wp_while_state (fun i => (te_base + BitVec.ofNat 64 (4 * i), ()))
    (fun i => extTrail.length - i)
    (fun i m' => i ≤ extTrail.length ∧
      (byte1Array vb (clearTrailBytes (assignBytes mv assign) (extTrail.take i)) ⋆
        (int4Array tb ((baseTrail ++ extTrail) ++ tf) ⋆ R)) m')
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      simpa only [Nat.mul_zero, BitVec.add_zero] using
        hJ 0 m ⟨Nat.zero_le _, by simp only [List.take_zero, clearTrailBytes]; fperm hm0⟩)
    fun J i m' ⟨hi, hm'⟩ ih => by
      dsimp only [Blocks.get_here]
      have hte_diff : te = te_base + BitVec.ofNat 64 (4 * extTrail.length) := by
        rw [hte, hteb, List.length_append, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      have hlen_ext : 4 * extTrail.length < 2 ^ 64 := by rw [List.length_append] at hlen; wnf_omega
      have hi64 : 4 * i < 2 ^ 64 := by wnf_omega
      refine wp_ceql_jnz
        (fun heq => by
          have hi_eq : i = extTrail.length := by
            have ht := (cursor_eq_iff hi64 hlen_ext).mp (hte_diff ▸ heq); wnf_omega
          subst hi_eq
          rw [List.take_length, clearTrailBytes_cleanExt hclean, List.append_assoc] at hm'
          exact hk m' (pstate_sep.mpr ⟨hteb, hbase_cov, hbase_val,
            by rw [List.length_append] at hlen ⊢; wnf_omega, by fperm hm'⟩))
        fun hne => ?_
      have hlt : i < extTrail.length := Nat.lt_of_le_of_ne hi fun h => hne (by rw [hte_diff, h])
      have hv := hvalid extTrail[i] (List.mem_append_right _ (List.getElem_mem hlt))
      have haddr : te_base + BitVec.ofNat 64 (4 * i) =
          tb + BitVec.ofNat 64 (4 * (baseTrail.length + i)) := by
        rw [hteb, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      have hld := load_int4Array (xs := (baseTrail ++ extTrail) ++ tf) (m := m')
        (i := baseTrail.length + i)
        (by simp only [List.length_append] at hlen ⊢; wnf_omega) (by fperm hm')
      rw [List.getElem_append_left (by rw [List.length_append]; wnf_omega),
        List.getElem_append_right (by wnf_omega)] at hld
      simp only [Nat.add_sub_cancel_left] at hld; rw [haddr]; frecipe wpLoad hld
      sym =>
        fstep; fstep; fstep; fstep; fstep
        ftactic =>
          rw [sext32 _ hv.1, sar63, negif,
            show (if extTrail[i].slt 0 = true then -extTrail[i] else extTrail[i]) =
              BitVec.ofNat 64 (bvAbs extTrail[i]).toNat from (ofNat_bvAbs_toNat _).symm]
          have hidx : (bvAbs extTrail[i]).toNat <
              (clearTrailBytes (assignBytes mv assign) (extTrail.take i)).length := by
            rw [length_clearTrailBytes, length_assignBytes]; have := hv.2.2.1; wnf_omega
          have ⟨ok, hm1⟩ := store_byte1Array (a := vb) (m := m')
            (R := int4Array tb ((baseTrail ++ extTrail) ++ tf) ⋆ R) 0#8 hidx hm'
          rw [show (0#8).setWidth 64 = (0 : BitVec 64) from rfl,
            clearTrailBytes_take_succ _ extTrail hlt] at hm1
          rw [wp_store]; refine ⟨ok, ?_⟩
          frecipe wpLetB; rw [← haddr, ptr4]; frecipe wpJump
          exact ih (i + 1) _ (by wnf_omega) ⟨hlt, hm1⟩

private theorem cleanExt_of_trailCoversAssign {mv : Nat} {assign : Assignment}
    {trail : List (BitVec 64)} (hcov : TrailCoversAssign mv assign trail) :
    CleanExt mv Assignment.empty assign trail := by
  refine ⟨fun i hi hneq => Classical.byContradiction fun hno => hneq ?_,
    fun _ _ => by simp [assignByte]⟩
  have hi' : i < (assignBytes mv assign).length := by simpa using hi
  have hg := congrArg (fun xs => xs[i]?) (clearTrailBytes_assignBytes hcov)
  rw [List.getElem?_eq_getElem (by simpa using hi'),
    List.getElem?_eq_getElem (by simpa using hi),
    getElem_clearTrailBytes _ _ hi', getElem_assignBytes _ _ hi,
    getElem_assignBytes _ _ hi] at hg
  simp only [hno, ↓reduceIte, Option.some.injEq] at hg; exact hg

public theorem backtrack_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te : BitVec 64} {mv N : Nat} {assign : Assignment} {trail tf : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {kc : Expr Val Cont rs} (htfit : 4 * N < 2 ^ 64)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m)
    (hk : ∀ m', (byte1Array vb (assignBytes mv Assignment.empty) ⋆ region tb (4 * N) ⋆ R) m' →
      wp Γ Q X kc m') :
    wp Γ Q X (backtrack vb tb te kc) m :=
  partialBacktrack_spec (tb := tb) (baseTrail := []) htfit (by simp) (trailCoversAssign_empty mv)
    (cleanExt_of_trailCoversAssign (pstate_sep.mp hm).2.1) (by simpa using hm) fun m' hm' => by
      obtain ⟨_, _, _, hlen, hm1⟩ := pstate_sep.mp hm'
      simp only [List.length_nil, Nat.zero_add, List.nil_append] at hlen hm1
      have hreg : ∀ f, int4Array tb (trail ++ tf) f → region tb (4 * N) f :=
        fun _ g => hlen ▸ int4Array_to_region (by rw [hlen]; omega) g
      exact hk m' (by sep_frame hm1 using [hreg])

public theorem assignedLit_pstate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te lit : BitVec 64} {mv N : Nat} {assign : Assignment}
    {trail tf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs} (hlit : IsValidLit mv lit)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m)
    (hk : wp Γ Q X (k (bvAbs lit) (evalAssignedLit (assignByte assign (toLiteral lit).1) lit)) m) :
    wp Γ Q X (assignedLit vb lit k) m := by
  have hm' : (byte1Array vb (assignBytes mv assign) ⋆ (int4Array tb (trail ++ tf) ⋆ R)) m := by
    have h0 := (pstate_sep.1 hm).2.2.2.2; fperm h0
  unfold assignedLit
  have hi' : (bvAbs lit).toNat < mv + 1 := by have := hlit.2.2.1; wnf_omega
  have hld : loadVal m i8 (vb + bvAbs lit) =
      some ((assignByte assign (toLiteral lit).1).setWidth 8) := by
    have hld' := load_byte1Array (by rw [length_assignBytes]; exact hi') hm'
    rw [ofNat_bvAbs_toNat] at hld'
    simpa only [getElem_assignBytes mv assign hi', toLiteral] using hld'
  sym =>
    fstep; fstep; fstep; fstep
    ftactic => simp only [sar63, negif]; frecipe wpLoad hld
    fsteps
    ftactic => rw [sext8 _ (isInt8_assignByte _ _)]; simp only [negif]; exact hk

private theorem store_assignLit_pstate {mv N : Nat} {vb tb te wlit : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwlit : IsValidLit mv wlit)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m) (hcap : 1 ≤ tf.length) :
    storeOk m i8 (vb + bvAbs wlit) ∧
    storeOk (storeMem m i8 (vb + bvAbs wlit) ((bvSignByte wlit).setWidth 8)) i32 te ∧
    ∃ tf', tf'.length + 1 = tf.length ∧
      (PState mv vb tb (te + 4) (assign.insert (toLiteral wlit).1 (toLiteral wlit).2)
        (trail ++ [wlit]) tf' N ⋆ R)
        (storeMem (storeMem m i8 (vb + bvAbs wlit) ((bvSignByte wlit).setWidth 8)) i32 te
          (wlit.setWidth 32)) := by
  obtain ⟨hte, hcov, htv, hlen, hm0⟩ := pstate_sep.1 hm
  rcases tf with _ | ⟨t0, tf'⟩; · nomatch hcap
  subst hte
  have hi : (toLiteral wlit).1 < (assignBytes mv assign).length := by
    rw [length_assignBytes]; dsimp only [toLiteral]; have := hwlit.2.2.1; wnf_omega
  have ⟨ok1, hm1⟩ := store_byte1Array64 (a := vb) (m := m)
    (R := int4Array tb (trail ++ t0 :: tf') ⋆ R) (bvSignByte wlit) hi (by fperm hm0)
  rw [assignBytes_set_insert mv assign hwlit] at hm1
  have ⟨ok2, hm2⟩ := store_int4Array64 (a := tb) (xs := trail ++ t0 :: tf')
    (m := storeMem m i8 (vb + BitVec.ofNat 64 (toLiteral wlit).1) ((bvSignByte wlit).setWidth 8))
    (R := byte1Array vb (assignBytes mv (assign.insert (toLiteral wlit).1 (toLiteral wlit).2)) ⋆ R)
    (i := trail.length) wlit (by simp only [List.length_append, List.length_cons]; wnf_omega)
    (by fperm hm1)
  have hset_trail : (trail ++ t0 :: tf').set trail.length wlit = (trail ++ [wlit]) ++ tf' := by
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero,
      List.append_assoc, List.singleton_append]
  rw [hset_trail] at hm2
  rw [show vb + bvAbs wlit = vb + BitVec.ofNat 64 (toLiteral wlit).1 by
    dsimp only [toLiteral]; rw [ofNat_bvAbs_toNat]]
  exact ⟨ok1, ok2, tf', rfl, pstate_sep.2 ⟨by rw [ptr4]; congr 2; rw [List.length_append]; rfl,
    trailCoversAssign_insert wlit hcov,
    fun t ht => (List.mem_append.mp ht).elim (htv t) fun h => List.mem_singleton.mp h ▸ hwlit,
    by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; wnf_omega,
    by fperm hm2⟩⟩

public theorem assignLitChecked_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {vb tb tlim te wlit idx : BitVec 64} {mv : Nat}
    {assign : Assignment} {trail tf : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hwlit : IsValidLit mv wlit) (hidx : idx = bvAbs wlit)
    (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1))) (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hm : (PState mv vb tb te assign trail tf (mv + 1) ⋆ R) m)
    (hfail : trail.length = mv + 1 → fail () m)
    (hk : ∀ m' tf', trail.length ≠ mv + 1 →
      (PState mv vb tb (te + 4) (assign.insert (toLiteral wlit).1 (toLiteral wlit).2)
        (trail ++ [wlit]) tf' (mv + 1) ⋆ R) m' → wp Γ Q X (k (te + 4)) m') :
    wp Γ Q X (assignLitChecked fail vb tlim te wlit idx k) m := by
  obtain ⟨hte, _, _, hlen, _⟩ := pstate_sep.mp hm; unfold assignLitChecked; subst hidx htlim
  have hm64 : 4 * (mv + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htfit
  have htl64 : 4 * trail.length < 2 ^ 64 := by wnf_omega
  refine wp_ceql_jnz
    (fun heq => hfail (by have ht := (cursor_eq_iff htl64 hm64).mp (hte ▸ heq); wnf_omega))
    fun hne => ?_
  have hne_len : trail.length ≠ mv + 1 := fun heq => hne (by rw [hte, heq])
  obtain ⟨ok1, ok2, tf', _, hm'⟩ := store_assignLit_pstate hwlit hm (by wnf_omega)
  sym =>
    fstep; fstep; fstep; fstep
    ftactic =>
      rw [show (BitVec.sshiftRight wlit 63 ||| 1) = bvSignByte wlit from rfl, wp_store]
      refine ⟨ok1, ?_⟩
    fstep
    ftactic =>
      rw [wp_store]; refine ⟨ok2, ?_⟩; frecipe wpLetB; exact hk _ tf' hne_len hm'

private structure Phase1St where
  (i : Nat) (te : BitVec 64) (assign : Assignment) (trail tf : List (BitVec 64))

public theorem rupPhase1_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {taut ph2 : Cont [i64, i64]}
    {vb tb tlim c_ptr cur0 : BitVec 64} {mv : Nat} {clits tf0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hvalid : ∀ x ∈ clits, IsValidLit mv x)
    (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1))) (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hm : (PState mv vb tb tb Assignment.empty [] tf0 (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m)
    (hfail : ∀ m' te assign trail tf,
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 = .fail →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m' →
      fail () m')
    (htaut : ∀ m' te assign trail tf,
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 = .taut →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m' →
      taut (cur0, te, ()) m')
    (hph2 : ∀ m' te assign trail tf,
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 =
        .ok (assignBytes mv assign) trail.length →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m' →
      ph2 (cur0, te, ()) m') :
    wp Γ Q X (rupPhase1 fail taut ph2 vb tlim c_ptr tb cur0) m := by
  unfold rupPhase1
  have h32 : ∀ x ∈ clits, IsInt32 x := fun x hx => (hvalid x hx).1
  have hne0 : ∀ x ∈ clits, x ≠ 0 := fun x hx => (hvalid x hx).2.1
  refine wp_while_state (fun st : Phase1St => (c_ptr + BitVec.ofNat 64 (4 * st.i), st.te, ()))
    (fun st => clits.length - st.i)
    (fun st m' => st.i ≤ clits.length ∧
      (PState mv vb tb st.te st.assign st.trail st.tf (mv + 1) ⋆
        (ZeroTermInts c_ptr clits ⋆ R)) m' ∧
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 =
        rupPhase1Pure mv (clits.drop st.i) (assignBytes mv st.assign) st.trail.length)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      simpa only [Nat.mul_zero, BitVec.add_zero] using
        hJ ⟨0, tb, Assignment.empty, [], tf0⟩ m
          ⟨Nat.zero_le _, hm, by simp only [List.drop_zero, assignBytes_empty, List.length_nil]⟩)
    (fun J ⟨i, te, assign, trail, tf⟩ m' ⟨hi, hm', hpure⟩ ih => by
      dsimp only at hi hm' hpure; dsimp only [Blocks.get_here]
      refine wp_zeroTerm_jnz hi h32 hne0 (by fperm hm') (fun hlt => ?_) (fun heq => ?_)
      · have hlit := hvalid clits[i] (List.getElem_mem hlt)
        rw [List.drop_eq_getElem_cons hlt, rupPhase1Pure] at hpure
        dsimp only at hpure; rw [assignBytes_getD assign hlit] at hpure
        frecipe wpLetC; rw [sext32 _ hlit.1]
        refine assignedLit_pstate hlit hm' ?_
        frecipe wpLetB; rw [ptr4]
        refine wp_csltl_jnz (fun hneg => ?_) (fun hnneg => ?_)
        · dsimp only [Arg.val] at hneg; fsimp [lbCond, hneg] at hpure
          frecipe wpJump
          exact ih ⟨i + 1, te, assign, trail, tf⟩ m' (by dsimp only; wnf_omega) ⟨hlt, hm', hpure⟩
        · dsimp only [Arg.val] at hnneg
          refine wp_csltl_jnz
            (fun hpos => by
              dsimp only [Arg.val] at hpos; fsimp [lbCond, hnneg, hpos] at hpure
              frecipe wpJump; exact htaut m' te assign trail tf hpure hm')
            fun hnpos => ?_
          dsimp only [Arg.val] at hnpos
          frecipe wpLetB; rw [show (0 : BitVec 64) - clits[i] = -clits[i] by simp]
          refine assignLitChecked_spec (isValidLit_neg hlit) (bvAbs_neg hlit).symm htlim htfit hm'
            (fun hfull => hfail m' te assign trail tf
              (by fsimp [lbCond, hnneg, hnpos, beq_iff_eq.mpr hfull] at hpure; exact hpure) hm')
            fun m'' tf' hne_len hm'' => ?_
          fsimp [lbCond, hnneg, hnpos, beq_eq_false_iff_ne.mpr hne_len] at hpure
          rw [show (bvAbs clits[i]).toNat = (toLiteral (-clits[i])).1 by
                simp [toLiteral, bvAbs_neg hlit],
              assignBytes_set_insert mv assign (isValidLit_neg hlit)] at hpure
          frecipe wpJump
          exact ih ⟨i + 1, te + 4,
              assign.insert (toLiteral (-clits[i])).1 (toLiteral (-clits[i])).2,
              trail ++ [-clits[i]], tf'⟩ m'' (by dsimp only; wnf_omega)
            ⟨hlt, hm'', by simpa only [List.length_append, List.length_singleton] using hpure⟩
      · subst heq; rw [List.drop_length, rupPhase1Pure] at hpure
        exact hph2 m' te assign trail tf hpure hm')

private structure InnerExtSt where
  (i : Nat) (unit te : BitVec 64) (assign : Assignment) (extTrail tf : List (BitVec 64))

public theorem rupInner_ext_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {done : Cont [i64, i64]}
    {vb tb tlim als te0 : BitVec 64} {mv : Nat} {alits : List (BitVec 64)}
    {baseAssign curAssign : Assignment} {baseTrail extTrail0 curTf : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hvalid : ∀ x ∈ alits, IsValidLit mv x) (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1)))
    (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hclean0 : CleanExt mv baseAssign curAssign extTrail0)
    (hm : (PState mv vb tb te0 curAssign (baseTrail ++ extTrail0) curTf (mv + 1) ⋆
      (ZeroTermInts als alits ⋆ R)) m)
    (hfail : ∀ m' te assign extTrail tf, CleanExt mv baseAssign assign extTrail →
      rupInnerPure mv alits 0 (assignBytes mv curAssign) (baseTrail ++ extTrail0).length = none →
      (PState mv vb tb te assign (baseTrail ++ extTrail) tf (mv + 1) ⋆
        (ZeroTermInts als alits ⋆ R)) m' → fail () m')
    (hdone : ∀ m' unit te assign extTrail tf, CleanExt mv baseAssign assign extTrail →
      rupInnerPure mv alits 0 (assignBytes mv curAssign) (baseTrail ++ extTrail0).length =
        some (unit, assignBytes mv assign, (baseTrail ++ extTrail).length) →
      (PState mv vb tb te assign (baseTrail ++ extTrail) tf (mv + 1) ⋆
        (ZeroTermInts als alits ⋆ R)) m' → done (unit, te, ()) m') :
    wp Γ Q X (rupInner fail done vb tlim als te0) m := by
  unfold rupInner
  have h32 : ∀ x ∈ alits, IsInt32 x := fun x hx => (hvalid x hx).1
  have hne0 : ∀ x ∈ alits, x ≠ 0 := fun x hx => (hvalid x hx).2.1
  refine wp_while_state (fun st : InnerExtSt =>
      (als + BitVec.ofNat 64 (4 * st.i), st.unit, st.te, ()))
    (fun st => alits.length - st.i)
    (fun st m' => st.i ≤ alits.length ∧ CleanExt mv baseAssign st.assign st.extTrail ∧
      (PState mv vb tb st.te st.assign (baseTrail ++ st.extTrail) st.tf (mv + 1) ⋆
        (ZeroTermInts als alits ⋆ R)) m' ∧
      rupInnerPure mv alits 0 (assignBytes mv curAssign) (baseTrail ++ extTrail0).length =
        rupInnerPure mv (alits.drop st.i) st.unit (assignBytes mv st.assign)
          (baseTrail ++ st.extTrail).length)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      simpa only [Nat.mul_zero, BitVec.add_zero] using
        hJ ⟨0, 0, te0, curAssign, extTrail0, curTf⟩ m ⟨Nat.zero_le _, hclean0, hm, rfl⟩)
    fun J ⟨i, unit, te, assign, extTrail, tf⟩ m' ⟨hi, hclean, hm', hpure⟩ ih => by
      dsimp only at hi hclean hm' hpure; dsimp only [Blocks.get_here]
      refine wp_zeroTerm_jnz hi h32 hne0 (by fperm hm') (fun hlt => ?_) fun heq => ?_
      · have hlit := hvalid alits[i] (List.getElem_mem hlt)
        rw [List.drop_eq_getElem_cons hlt, rupInnerPure] at hpure
        dsimp only at hpure; rw [assignBytes_getD assign hlit] at hpure
        frecipe wpLetC; rw [sext32 _ hlit.1]
        refine assignedLit_pstate hlit hm' ?_
        let val := evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i]
        frecipe wpLetB; rw [ptr4]
        refine wp_csltl_jnz (fun hneg => ?_) fun hnneg => ?_
        · dsimp only [Arg.val] at hneg
          frecipe wpLetB; rw [show (0 : BitVec 64) - alits[i] = -alits[i] by simp]
          refine wp_ceql_jnz
            (fun heq_neg => by
              dsimp only [Arg.val] at heq_neg
              fsimp [lbCond, hneg, beq_iff_eq.mpr heq_neg] at hpure
              rw [wp_jump]; exact hfail m' te assign extTrail tf hclean hpure hm')
            (fun hne => by
              dsimp only [Arg.val] at hne
              fsimp [lbCond, hneg, beq_eq_false_iff_ne.mpr hne] at hpure
              frecipe wpJump
              exact ih ⟨i + 1, unit, te, assign, extTrail, tf⟩ m' (by dsimp only; wnf_omega)
                ⟨hlt, hclean, hm', hpure⟩)
        · dsimp only [Arg.val] at hnneg; fsimp [lbCond, hnneg] at hpure
          let stepUnit : Option (BitVec 64 × List (BitVec 64) × Nat) :=
            if val == 0 then
              if (baseTrail ++ extTrail).length == mv + 1 then none
              else rupInnerPure mv (alits.drop (i + 1)) alits[i]
                ((assignBytes mv assign).set (bvAbs alits[i]).toNat (bvSignByte alits[i]))
                ((baseTrail ++ extTrail).length + 1)
            else rupInnerPure mv (alits.drop (i + 1)) alits[i] (assignBytes mv assign)
              (baseTrail ++ extTrail).length
          refine wp_join0 (fun m'' => m'' = m' ∧
            rupInnerPure mv alits 0 (assignBytes mv curAssign)
              (baseTrail ++ extTrail0).length = stepUnit)
            (fun _ m'' ⟨hm'', hpure_su⟩ => by
              subst m''; dsimp only [Blocks.get_here, stepUnit, val] at hpure_su ⊢
              refine wp_ceql_jnz (fun hvz => ?_) fun hnvz => ?_
              · dsimp only [Arg.val] at hvz
                simp only [hvz, beq_self_eq_true, ↓reduceIte] at hpure_su
                have hcases := evalAssignedLit_cases assign hlit
                have hun : assign.get? (toLiteral alits[i]).1 = none :=
                  (hcases.2.2 ⟨hnneg, by rw [show evalAssignedLit _ _ = 0 from hvz]; decide⟩).1
                have hclean' := cleanExt_insert hclean hlit hun
                refine assignLitChecked_spec hlit rfl htlim htfit hm'
                  (fun hfull => hfail m' te assign extTrail tf hclean
                    (by simp only [beq_iff_eq.mpr hfull, ↓reduceIte] at hpure_su
                        exact hpure_su) hm')
                  fun m'' tf' hne_len hm'' => ?_
                simp only [beq_eq_false_iff_ne.mpr hne_len, Bool.false_eq_true,
                  ↓reduceIte] at hpure_su
                have hidx_pos : (bvAbs alits[i]).toNat = (toLiteral alits[i]).1 := rfl
                rw [hidx_pos, assignBytes_set_insert mv assign hlit] at hpure_su
                rw [wp_jump]; dsimp only [vals, Arg.val]
                exact ih ⟨i + 1, alits[i], te + 4,
                    assign.insert (toLiteral alits[i]).1 (toLiteral alits[i]).2,
                    extTrail ++ [alits[i]], tf'⟩ m''
                  (by dsimp only; wnf_omega)
                  ⟨hlt, hclean', by rwa [List.append_assoc] at hm'', by
                    simpa only [List.length_append, List.length_singleton, Nat.add_assoc]
                      using hpure_su⟩
              · dsimp only [Arg.val] at hnvz
                simp only [beq_eq_false_iff_ne.mpr hnvz, Bool.false_eq_true,
                  ↓reduceIte] at hpure_su
                rw [wp_jump]; dsimp only [vals, Arg.val]
                exact ih ⟨i + 1, alits[i], te, assign, extTrail, tf⟩ m'
                  (by dsimp only; wnf_omega) ⟨hlt, hclean, hm', hpure_su⟩) ?_
          intro Jsu hJsu
          refine wp_cnel_jnz
            (fun hunz => by
              dsimp only [Arg.val] at hunz
              exact wp_ceql_jnz
                (fun hueq => by
                  dsimp only [Arg.val] at hueq; rw [wp_jump]
                  exact hJsu m' ⟨rfl, by
                    simp only [bne_iff_ne.mpr hunz, beq_iff_eq.mpr hueq, ↓reduceIte] at hpure
                    exact hpure⟩)
                (fun hune => by
                  dsimp only [Arg.val] at hune; rw [wp_jump]
                  exact hfail m' te assign extTrail tf hclean (by
                    simp only [bne_iff_ne.mpr hunz, beq_false_of_ne hune, ↓reduceIte] at hpure
                    exact hpure) hm'))
            (fun huz => by
              dsimp only [Arg.val] at huz; rw [wp_jump]
              exact hJsu m' ⟨rfl, by
                simp only [bne_eq_false_iff_eq.mpr huz, Bool.false_eq_true, ↓reduceIte] at hpure
                exact hpure⟩)
      · subst heq; rw [List.drop_length, rupInnerPure] at hpure
        exact hdone m' unit te assign extTrail tf hclean hpure hm'

public theorem rupInner_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {done : Cont [i64, i64]}
    {vb tb tlim als te0 : BitVec 64} {mv : Nat} {alits : List (BitVec 64)}
    {curAssign : Assignment} {curTrail curTf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hvalid : ∀ x ∈ alits, IsValidLit mv x) (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1)))
    (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hm : (PState mv vb tb te0 curAssign curTrail curTf (mv + 1) ⋆ (ZeroTermInts als alits ⋆ R)) m)
    (hfail : ∀ m' te assign trail tf,
      rupInnerPure mv alits 0 (assignBytes mv curAssign) curTrail.length = none →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts als alits ⋆ R)) m' →
      fail () m')
    (hdone : ∀ m' unit te assign trail tf,
      rupInnerPure mv alits 0 (assignBytes mv curAssign) curTrail.length =
        some (unit, assignBytes mv assign, trail.length) →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts als alits ⋆ R)) m' →
      done (unit, te, ()) m') :
    wp Γ Q X (rupInner fail done vb tlim als te0) m :=
  rupInner_ext_spec hvalid htlim htfit (cleanExt_refl mv curAssign)
    (baseTrail := curTrail) (extTrail0 := []) (by simpa using hm)
    (fun m' te assign extTrail tf _ hnone hm' =>
      hfail m' te assign (curTrail ++ extTrail) tf (by simpa using hnone) hm')
    (fun m' unit te assign extTrail tf _ hsome hm' =>
      hdone m' unit te assign (curTrail ++ extTrail) tf (by simpa using hsome) hm')

/-- Static tail of `WorkState` excluding `(values, trail)` (`PState`) and `PoolUsed`. -/
public noncomputable def wsRupRest (c : WorkCfg) (pcur cur0 : BitVec 64) (ptrs : List (BitVec 64))
    (poolRem : Nat) : Mem 64 → Prop :=
  word8Array c.hdr (c.hdrWords pcur cur0) ⋆
  region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
  region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆ region pcur (4 * poolRem)

public theorem pstate_rupRest_to_region {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur0 te : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed F : Mem 64 → Prop} {assign : Assignment} {trail tf : List (BitVec 64)} {m : Mem 64}
    (hsum : poolUsed + poolRem = c.poolInts) (htbl : TableRel c.mv c.cap ptrs table PoolUsed)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur0 ptrs poolRem ⋆ F))) m) :
    (region c.hdr c.activeBytes ⋆ F) m := by
  obtain ⟨_, _, _, hlen, hm0⟩ := pstate_sep.mp hm; obtain ⟨hplen, _, _⟩ := htbl
  have hfit := c.fit_active; have hmv := c.hmv; unfold dimacsBound at hmv
  have htraw : c.tRaw = 4 * (c.mv + 1) := rfl
  unfold WorkCfg.activeBytes WorkCfg.vBytes WorkCfg.tBytes at hfit
  let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
  have hm_pu : ((region c.hdr 80 ⋆ region c.vb (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆
      region c.cb (8 * c.cap) ⋆ region c.pbase (4 * poolUsed) ⋆
      region pcur (4 * poolRem)) ⋆ F) m := by
    have hhdr_r : ∀ f, word8Array c.hdr (c.hdrWords pcur cur0) f → region c.hdr 80 f :=
      fun _ g => word8Array_to_region (by rw [hdrWords_length]; decide) g
    have hvb_r : ∀ f, byte1Array c.vb (assignBytes c.mv assign) f → region c.vb (c.mv + 1) f :=
      fun _ g => length_assignBytes c.mv assign ▸
        byte1Array_to_region (by rw [length_assignBytes]; wnf_omega) g
    have htb_r : ∀ f, int4Array c.tb (trail ++ tf) f → region c.tb c.tRaw f :=
      fun _ g => (htraw.trans (congrArg (4 * ·) (List.length_append.trans hlen).symm)) ▸
        int4Array_to_region (by rw [List.length_append, hlen]; wnf_omega) g
    have hcb_r : ∀ f, word8Array c.cb ptrs f → region c.cb (8 * c.cap) f :=
      fun _ g => hplen ▸ word8Array_to_region (by rw [hplen]; wnf_omega) g
    sep_frame [wsRupRest] hm0 using [hpu, hhdr_r, hvb_r, htb_r, hcb_r]
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm_pu
  exact sep_iff.mpr ⟨m1, m2, hu, hd, workCfg_regions_to_activeBytes c hsum h1, h2⟩

public theorem backtrack_wsRupRest_to_ws {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur0 : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed F : Mem 64 → Prop} {m : Mem 64}
    (hsum : poolUsed + poolRem = c.poolInts) (htbl : TableRel c.mv c.cap ptrs table PoolUsed)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆ region c.tb (4 * (c.mv + 1)) ⋆
      (PoolUsed ⋆ (wsRupRest c (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur0 ptrs poolRem ⋆
        F))) m) :
    (WorkState c poolUsed poolRem cur0 ptrs table PoolUsed ⋆ F) m := by
  have htraw : c.tRaw = 4 * (c.mv + 1) := rfl
  refine workState_sep.mpr ⟨hsum, htbl, hpu, ?_⟩
  unfold wsRupRest at hm; rw [htraw]; fperm hm

public theorem pstate_wsRupRest_prf {mv : Nat} {vb tb te : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)} {tlen : Nat}
    {c : WorkCfg} {pcur cur0 : BitVec 64} {ptrs : List (BitVec 64)} {poolRem : Nat}
    {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PState mv vb tb te assign trail tf tlen ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m) :
    (Prf ⋆ (PState mv vb tb te assign trail tf tlen ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ R)))) m := by fperm hm

public theorem pstate_wsRupRest_to_exh {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf ptrs : List (BitVec 64)} {poolRem : Nat}
    {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m) :
    ∃ R_exh, (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆ word8Array c.cb ptrs ⋆
        PoolUsed ⋆ R_exh) m ∧
      ∀ m', (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆ word8Array c.cb ptrs ⋆
          PoolUsed ⋆ R_exh) m' →
        (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
          (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m' :=
  ⟨PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆
    region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
    region c.tlim (c.tBytes - c.tRaw) ⋆ region pcur (4 * poolRem) ⋆ R,
   by unfold wsRupRest at hm; fperm hm,
   fun _ hm' => by unfold wsRupRest; fperm hm'⟩

public theorem pstate_spec_to_wsRupRest {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf ptrs : List (BitVec 64)} {poolRem : Nat}
    {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆ PoolUsed ⋆
      region pcur (4 * poolRem) ⋆ R) m) :
    (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m := by unfold wsRupRest; fperm hm

public theorem pstate_wsRupRest_to_spec {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf ptrs : List (BitVec 64)} {poolRem : Nat}
    {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m) :
    (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆ PoolUsed ⋆
      region pcur (4 * poolRem) ⋆ R) m := by unfold wsRupRest at hm; fperm hm

public theorem ws_to_tb_wsRupRest {c : WorkCfg} {pcur cur0 : BitVec 64}
    {ptrs : List (BitVec 64)} {poolRem : Nat} {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((word8Array c.hdr (c.hdrWords pcur cur0) ⋆
        byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
        region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
        region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆
        word8Array c.cb ptrs ⋆ PoolUsed ⋆ region pcur (4 * poolRem)) ⋆ (Prf ⋆ R)) m) :
    (region c.tb (4 * (c.mv + 1)) ⋆ (byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
      (PoolUsed ⋆ (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R))))) m := by
  have htraw : c.tRaw = 4 * (c.mv + 1) := rfl
  unfold wsRupRest; rw [htraw] at hm; fperm hm

public theorem wp_cb_lookup_wsRupRest {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : WorkCfg} {pcur cur0 te : BitVec 64} {u bnd : Nat}
    {assign : Assignment} {trail tf ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed F : Mem 64 → Prop}
    {poolRem : Nat} {m : Mem 64} {kOk : BitVec 64 → Expr Val Cont rs} {kFail : Expr Val Cont rs}
    (hu64 : u < 2 ^ 64) (hbnd : bnd ≤ c.cap) (hbnd64 : bnd < 2 ^ 64)
    (htbl : TableRel c.mv c.cap ptrs table PoolUsed)
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ F))) m)
    (hbad : ¬ (u / 2 < bnd) ∨ table[u / 2]? = some none → wp Γ Q X kFail m)
    (hok : ∀ lits R_l (als : BitVec 64), u / 2 < bnd → table[u / 2]? = some (some lits) →
      (∀ x ∈ lits, IsValidLit c.mv x) → PoolUsed = (ZeroTermInts als lits ⋆ R_l) →
      wp Γ Q X (kOk als) m) :
    wp Γ Q X (tqbe {
      %aid:l = shr ⟨.var (BitVec.ofNat 64 u)⟩, 1
      %lt:b = cultl %aid, ⟨.var (BitVec.ofNat 64 bnd)⟩
      jnz %lt, {
        %off:l = shl %aid, 3
        %slot:l = add ⟨.var c.cb⟩, %off
        %als:l = load %slot
        %act:b = cnel %als, 0
        jnz %act, { ⟨kOk als⟩ }, { ⟨kFail⟩ }
      }, { ⟨kFail⟩ } }) m := by
  frecipe wpLetB
  refine wp_cultl_nat_jnz (bv_shr_one hu64) rfl (by wnf_omega) hbnd64 ?_
    fun hge => hbad (Or.inl hge)
  intro hlt
  have hcap : u / 2 < c.cap := Nat.lt_of_lt_of_le hlt hbnd
  obtain ⟨hplen, htlen, hrel⟩ := htbl; have hspec := hrel (u / 2) hcap
  have hget : table[u / 2]? = some (table[u / 2]'(htlen ▸ hcap)) :=
    List.getElem?_eq_getElem (htlen ▸ hcap)
  rw [show BitVec.ofNat 64 u >>> (BitVec.toNat (1 : BitVec 64) % 64) =
    BitVec.ofNat 64 (u / 2) from bv_shr_one hu64]
  have hld : loadVal m i64 (c.cb + BitVec.ofNat 64 (8 * (u / 2))) =
      some (ptrs[u / 2]'(hplen ▸ hcap)) := by
    obtain ⟨_, _, _, _, hm0⟩ := pstate_sep.mp hm; unfold wsRupRest at hm0
    exact load_word8Array (hplen ▸ hcap) (by fperm hm0)
  refine wp_idx8_load (by wnf_omega) hld ?_
  cases ht : table[u / 2]'(htlen ▸ hcap) with
  | none =>
    rw [ht] at hspec hget; dsimp only at hspec
    exact wp_cnel_jnz (fun h => absurd hspec h) (fun _ => hbad (Or.inr hget))
  | some lits =>
    rw [ht] at hspec hget; obtain ⟨hne, hval, R_l, hpu_l⟩ := hspec
    exact wp_cnel_jnz (fun _ => hok lits R_l _ hlt hget hval hpu_l) (fun h => absurd h hne)

public theorem rupHintStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Jfail : Cont []} {c : WorkCfg} {id : Nat} {prf_ptr pcur cur0 te : BitVec 64}
    {poolRem idx : Nat} {prfBytes : List UInt8} {assign : Assignment}
    {trail tf ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed R : Mem 64 → Prop} {m' : Mem 64}
    {kZero : BitVec 64 → Expr Val Cont rs} {kOdd : Expr Val Cont rs}
    {kHint : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hid_cap : id ≤ c.cap) (hprf_fit : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (htbl : TableRel c.mv c.cap ptrs table PoolUsed) (hidx : idx ≤ prfBytes.length)
    (hm' : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)))) m')
    (hfail_leb : readLeb128Pure (prfBytes.drop idx) = none → Jfail () m')
    (hzero : ∀ bs', readLeb128Pure (prfBytes.drop idx) = some (0, bs') →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      wp Γ Q X (kZero (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m')
    (hodd : ∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      (u_pred + 1) % 2 ≠ 0 → wp Γ Q X kOdd m')
    (hbad : ∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      (u_pred + 1) % 2 = 0 →
      (¬ ((u_pred + 1) / 2 < id) ∨ table[(u_pred + 1) / 2]? = some none) → Jfail () m')
    (hhint : ∀ u_pred bs' alits R_a,
      readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      bs'.length < (prfBytes.drop idx).length →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      (u_pred + 1) % 2 = 0 → (u_pred + 1) / 2 < id →
      table[(u_pred + 1) / 2]? = some (some alits) → (∀ x ∈ alits, IsValidLit c.mv x) →
      ∀ als, PoolUsed = (ZeroTermInts als alits ⋆ R_a) →
      wp Γ Q X (kHint als (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m') :
    wp Γ Q X (readLeb128 Jfail (prf_ptr + BitVec.ofNat 64 idx)
      (prf_ptr + BitVec.ofNat 64 prfBytes.length) fun u p2 => tqbe {
        %uz:b = ceql ⟨.var u⟩, 0
        jnz %uz, { ⟨kZero p2⟩ }, {
          %odd:l = and ⟨.var u⟩, 1
          %is_odd:b = cnel %odd, 0
          jnz %is_odd, { ⟨kOdd⟩ }, {
            %aid:l = shr ⟨.var u⟩, 1
            %lt_id:b = cultl %aid, ⟨.var (BitVec.ofNat 64 id)⟩
            jnz %lt_id, {
              %off:l = shl %aid, 3
              %slot:l = add ⟨.var c.cb⟩, %off
              %als:l = load %slot
              %act:b = cnel %als, 0
              jnz %act, { ⟨kHint als p2⟩ }, { ⟨.jump Jfail ()⟩ }
            }, { ⟨.jump Jfail ()⟩ } } } }) m' := by
  have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
  refine readLeb128_spec hprf_fit hidx rfl rfl (pstate_wsRupRest_prf hm') hfail_leb
    fun u bs' hleb hu hlt hbs' _ => ?_
  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
  have hidx'_le : prfBytes.length - bs'.length ≤ prfBytes.length := Nat.sub_le _ _
  refine wp_ceql_jnz
    (fun huz => by
      have hu0 : u = 0 := (bv_eq_zero_iff hu64).mp huz
      subst hu0; exact hzero bs' hleb hbs' hidx'_le)
    fun hnuz => ?_
  have hu_ne0 : u ≠ 0 := fun h => hnuz ((bv_eq_zero_iff hu64).mpr h)
  rcases Nat.exists_eq_succ_of_ne_zero hu_ne0 with ⟨u_pred, rfl⟩
  have hodd_iff := bv_and1_eq_zero_iff hu64
  frecipe wpLetB
  refine wp_cnel_jnz (fun hne => hodd u_pred bs' hleb fun h => hne (hodd_iff.mpr h)) fun heq => ?_
  have heven : (u_pred + 1) % 2 = 0 := hodd_iff.mp heq
  exact wp_cb_lookup_wsRupRest hu64 hid_cap (by wnf_omega) htbl hm'
    (fun hb => by rw [wp_jump]; exact hbad u_pred bs' hleb heven hb)
    (fun alits R_a als haid hget hval hpu_a =>
      hhint u_pred bs' alits R_a hleb hlt hbs' hidx'_le heven haid hget hval als hpu_a)

public theorem wp_call_ratExhaustive_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jfail : Cont []} {c : WorkCfg} {idx_exh poolUsed poolRem : Nat}
    {piv prf_ptr cur0 te p2 : BitVec 64} {prfBytes : List UInt8}
    {assign : Assignment} {trail tf ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed R : Mem 64 → Prop} {m' : Mem 64}
    (hRatExh : ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Γ "lb_rat_exhaustive" [i64, i64, i64, i64] [i64] args m Q X)
    (hprf_fit : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hidx_exh : idx_exh ≤ prfBytes.length) (hpiv_v : IsValidLit c.mv piv)
    (ht64 : 4 * (c.mv + 1) < 2 ^ 64) (hsum : poolUsed + poolRem = c.poolInts)
    (htbl : TableRel c.mv c.cap ptrs table PoolUsed)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm' : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur0 ptrs poolRem ⋆
        (Eq (prfBytes.At prf_ptr) ⋆ R)))) m')
    (hok : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx_exh) = true →
      ∀ m_out, (Eq (prfBytes.At prf_ptr) ⋆ WorkState c poolUsed poolRem p2 ptrs table PoolUsed ⋆
        R) m_out → Q (1, ()) m_out)
    (hfail : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx_exh) = false → Jfail () m') :
    wp Γ Q X (.call "lb_rat_exhaustive" (as := [i64, i64, i64, i64]) (bs := [i64])
      (.var c.hdr, .var (-piv), .var (prf_ptr + BitVec.ofNat 64 idx_exh),
        .var (prf_ptr + BitVec.ofNat 64 prfBytes.length), ()) fun exok =>
      .let_ (Op.mk (.cmp .ne i64) (.var exok.1, .imm 0, ())) fun exnz =>
        .jnz (.var exnz.1)
          (backtrack c.vb c.tb te
            (.store (t := i64) (.var p2) (.var (c.hdr + 72)) (.ret (.imm 1, ()))))
          (.jump Jfail ())) m' := by
  have hnp_nz : (-piv) ≠ 0 := (isValidLit_neg hpiv_v).2.1
  obtain ⟨R_exh, hm_ex, hback⟩ := pstate_wsRupRest_to_exh hm'
  refine wp_call_ret1 _ _
    (fun r m1 => r = (if ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx_exh)
      then (1 : BitVec 64) else 0) ∧ m1 = m')
    (hRatExh _ _ _ _ ⟨c, idx_exh, -piv, prf_ptr, _, cur0, prfBytes, ptrs, table,
      PoolUsed, R_exh, rfl, hprf_fit, hidx_exh, hnp_nz, htbl, hm_ex, fun r hr => ⟨hr, rfl⟩⟩) ?_
  rintro exok m_ex ⟨rfl, rfl⟩
  refine wp_cnel_jnz
    (fun hex_nz => by
      have hex_t : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx_exh) = true := by
        cases hb : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx_exh)
        · simp [hb] at hex_nz
        · rfl
      refine backtrack_spec ht64 (hback _ hm_ex) fun m_bt hm_bt => ?_
      have hstore := store_ws_cur (cur' := p2) (backtrack_wsRupRest_to_ws hsum htbl hpu hm_bt)
      frecipe wpStore (hstore.1); frecipe wpRet
      exact hok hex_t _ (by fperm hstore.2))
    (fun hex_z => by
      dsimp only [Arg.val] at hex_z
      have hex_f : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx_exh) = false := by
        cases hb : ratExhaustivePure c.cap (-piv) table (prfBytes.drop idx_exh)
        · rfl
        · simp [hb] at hex_z
      rw [wp_jump]; exact hfail hex_f)

end LeanQbe.T.Examples.LratBytes
