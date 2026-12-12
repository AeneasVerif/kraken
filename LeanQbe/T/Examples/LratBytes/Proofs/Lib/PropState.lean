/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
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
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.LratBytes

@[local framecalc →]
private theorem fc_word8Array_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64) (h : word8Array a xs m) :
    region a (8 * xs.length) m := word8Array_to_region hfit h

@[local framecalc →]
private theorem fc_byte1Array_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : xs.length ≤ 2 ^ 64) (m : Mem 64) (h : byte1Array a xs m) :
    region a xs.length m := byte1Array_to_region hfit h

@[local framecalc →]
private theorem fc_int4Array_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 4 * xs.length ≤ 2 ^ 64) (m : Mem 64) (h : int4Array a xs m) :
    region a (4 * xs.length) m := int4Array_to_region hfit h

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
  have hi_lt : (bvAbs wlit).toNat < mv + 1 := by have := hwlit.2.2.1; omega
  have hidx_eq : (toLiteral wlit).1 = (bvAbs wlit).toNat := rfl
  have ha0 : assignByte assign (bvAbs wlit).toNat = 0 := by
    simp [assignByte, ← hidx_eq, hun]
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

public theorem backtrack_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te : BitVec 64} {mv N : Nat} {assign : Assignment} {trail tf : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {kc : Expr Val Cont rs} (htfit : 4 * N < 2 ^ 64)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m)
    (hk : ∀ m',
      (byte1Array vb (assignBytes mv Assignment.empty) ⋆ region tb (4 * N) ⋆ R) m' →
      wp Γ Q X kc m') :
    wp Γ Q X (backtrack vb tb te kc) m := by
  obtain ⟨hte, hcov, hvalid, hlen, hm0⟩ := pstate_sep.mp hm
  unfold backtrack
  refine wp_while_state (fun i => (tb + BitVec.ofNat 64 (4 * i), ()))
    (fun i => trail.length - i)
    (fun i m' => i ≤ trail.length ∧
      (byte1Array vb (clearTrailBytes (assignBytes mv assign) (trail.take i)) ⋆
        (int4Array tb (trail ++ tf) ⋆ R)) m')
    (fun J hJ => by
      wp_unfold; subst hte; rw [sep_assoc] at hm0
      simpa using hJ 0 m ⟨Nat.zero_le _, by simpa using hm0⟩)
    (fun J i m' ⟨hi, hm'⟩ ih => by
      dsimp only [Blocks.get_here] at *; wp_unfold
      have htl64 : 4 * trail.length < 2 ^ 64 := by omega
      have hi64 : 4 * i < 2 ^ 64 := by omega
      refine ⟨fun heq => ?_, fun hne => ?_⟩
      · have hi_eq : i = trail.length := by
          have ht := (cursor_eq_iff hi64 htl64).mp (hte ▸ heq); omega
        subst hi_eq
        rw [List.take_length, clearTrailBytes_assignBytes hcov] at hm'
        have hlen' : 4 * (trail ++ tf).length = 4 * N := by simp [hlen]
        exact hk m' (by rw [← hlen']; framecalc using hm')
      · have hlt : i < trail.length :=
          Nat.lt_of_le_of_ne hi fun h => hne (by rw [hte, h])
        have hv := hvalid trail[i] (List.getElem_mem hlt)
        have hld := load_int4Array (xs := trail ++ tf) (m := m') (i := i) (by simp; omega)
          (by framecalc using hm')
        rw [List.getElem_append_left hlt] at hld
        refine ⟨_, hld, ?_⟩
        rw [sext32 _ hv.1, sar63, negif,
          show (if trail[i].slt 0 = true then -trail[i] else trail[i]) =
            BitVec.ofNat 64 (bvAbs trail[i]).toNat from (ofNat_bvAbs_toNat _).symm]
        have hidx : (bvAbs trail[i]).toNat <
            (clearTrailBytes (assignBytes mv assign) (trail.take i)).length := by
          simp; have := hv.2.2.1; omega
        have ⟨ok, hm1⟩ := store_byte1Array (a := vb) (m := m')
          (R := int4Array tb (trail ++ tf) ⋆ R) 0#8 hidx (by framecalc using hm')
        rw [show (0#8).setWidth 64 = (0 : BitVec 64) from rfl,
          clearTrailBytes_take_succ _ trail hlt] at hm1
        exact ⟨ok, by rw [ptr4]; exact ih (i + 1) _ (by omega) ⟨hlt, hm1⟩⟩)

public theorem partialBacktrack_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te_base te : BitVec 64} {mv N : Nat} {baseAssign assign : Assignment}
    {baseTrail extTrail tf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kc : Expr Val Cont rs} (htfit : 4 * N < 2 ^ 64)
    (hteb : te_base = tb + BitVec.ofNat 64 (4 * baseTrail.length))
    (hbase_cov : TrailCoversAssign mv baseAssign baseTrail)
    (hclean : CleanExt mv baseAssign assign extTrail)
    (hm : (PState mv vb tb te assign (baseTrail ++ extTrail) tf N ⋆ R) m)
    (hk : ∀ m',
      (PState mv vb tb te_base baseAssign baseTrail (extTrail ++ tf) N ⋆ R) m' →
      wp Γ Q X kc m') :
    wp Γ Q X (backtrack vb te_base te kc) m := by
  obtain ⟨hte, _, hvalid, hlen, hm0⟩ := pstate_sep.mp hm
  have hbase_val : ∀ t ∈ baseTrail, IsValidLit mv t := fun t ht =>
    hvalid t (List.mem_append_left _ ht)
  unfold backtrack
  refine wp_while_state (fun i => (te_base + BitVec.ofNat 64 (4 * i), ()))
    (fun i => extTrail.length - i)
    (fun i m' => i ≤ extTrail.length ∧
      (byte1Array vb (clearTrailBytes (assignBytes mv assign) (extTrail.take i)) ⋆
        (int4Array tb ((baseTrail ++ extTrail) ++ tf) ⋆ R)) m')
    (fun J hJ => by
      wp_unfold; rw [sep_assoc] at hm0
      simpa using hJ 0 m ⟨Nat.zero_le _, by simpa using hm0⟩)
    (fun J i m' ⟨hi, hm'⟩ ih => by
      dsimp only [Blocks.get_here] at *; wp_unfold
      have hte_diff : te = te_base + BitVec.ofNat 64 (4 * extTrail.length) := by
        rw [hte, hteb, List.length_append, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      have hlen_ext : 4 * extTrail.length < 2 ^ 64 := by simp at hlen; omega
      have hi64 : 4 * i < 2 ^ 64 := by omega
      refine ⟨fun heq => ?_, fun hne => ?_⟩
      · have hi_eq : i = extTrail.length := by
          have ht := (cursor_eq_iff hi64 hlen_ext).mp (hte_diff ▸ heq); omega
        subst hi_eq
        rw [List.take_length, clearTrailBytes_cleanExt hclean, List.append_assoc] at hm'
        refine hk m' (pstate_sep.mpr ⟨hteb, hbase_cov, hbase_val, by simp at hlen ⊢; omega, ?_⟩)
        rw [sep_assoc]; exact hm'
      · have hlt : i < extTrail.length :=
          Nat.lt_of_le_of_ne hi fun h => hne (by rw [hte_diff, h])
        have hv := hvalid extTrail[i] (List.mem_append_right _ (List.getElem_mem hlt))
        have haddr : te_base + BitVec.ofNat 64 (4 * i) =
            tb + BitVec.ofNat 64 (4 * (baseTrail.length + i)) := by
          rw [hteb, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
        have hld := load_int4Array (xs := (baseTrail ++ extTrail) ++ tf) (m := m')
          (i := baseTrail.length + i) (by simp; omega) (by framecalc using hm')
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega)] at hld
        have heq_idx : baseTrail.length + i - baseTrail.length = i := Nat.add_sub_cancel_left _ _
        simp only [heq_idx] at hld
        rw [haddr]
        refine ⟨_, hld, ?_⟩
        rw [sext32 _ hv.1, sar63, negif,
          show (if extTrail[i].slt 0 = true then -extTrail[i] else extTrail[i]) =
            BitVec.ofNat 64 (bvAbs extTrail[i]).toNat from (ofNat_bvAbs_toNat _).symm]
        have hidx : (bvAbs extTrail[i]).toNat <
            (clearTrailBytes (assignBytes mv assign) (extTrail.take i)).length := by
          simp; have := hv.2.2.1; omega
        have ⟨ok, hm1⟩ := store_byte1Array (a := vb) (m := m')
          (R := int4Array tb ((baseTrail ++ extTrail) ++ tf) ⋆ R) 0#8 hidx
          (by framecalc using hm')
        rw [show (0#8).setWidth 64 = (0 : BitVec 64) from rfl,
          clearTrailBytes_take_succ _ extTrail hlt] at hm1
        exact ⟨ok, by rw [← haddr, ptr4]; exact ih (i + 1) _ (by omega) ⟨hlt, hm1⟩⟩)

public theorem assignedLit_pstate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te lit : BitVec 64} {mv N : Nat} {assign : Assignment}
    {trail tf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs} (hlit : IsValidLit mv lit)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m)
    (hk : wp Γ Q X (k (bvAbs lit) (evalAssignedLit (assignByte assign (toLiteral lit).1) lit)) m) :
    wp Γ Q X (assignedLit vb lit k) m := by
  have hm' := (pstate_sep.1 hm).2.2.2.2; rw [sep_assoc] at hm'
  unfold assignedLit; wp_unfold; simp only [sar63, negif]
  have hi' : (bvAbs lit).toNat < mv + 1 := by have := hlit.2.2.1; omega
  have hld : loadVal m i8 (vb + bvAbs lit) =
      some ((assignByte assign (toLiteral lit).1).setWidth 8) := by
    have hld' := load_byte1Array (by simpa using hi') hm'
    rw [ofNat_bvAbs_toNat] at hld'
    simpa [getElem_assignBytes mv assign hi', toLiteral] using hld'
  refine ⟨_, hld, ?_⟩; rw [sext8 _ (isInt8_assignByte _ _)]; exact hk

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
  rcases tf with _ | ⟨t0, tf'⟩; · simp at hcap
  subst hte
  have hi : (toLiteral wlit).1 < (assignBytes mv assign).length := by
    simp [toLiteral]; have := hwlit.2.2.1; omega
  rw [sep_assoc] at hm0
  have ⟨ok1, hm1⟩ := store_byte1Array64 (bvSignByte wlit) hi hm0
  rw [assignBytes_set_insert mv assign hwlit, sep_comm_l] at hm1
  have ⟨ok2, hm2⟩ := store_int4Array64 (i := trail.length) wlit (by simp) hm1
  rw [show (trail ++ t0 :: tf').set trail.length wlit = (trail ++ [wlit]) ++ tf' by
    simp [List.set_append_right]] at hm2
  rw [show vb + bvAbs wlit = vb + BitVec.ofNat 64 (toLiteral wlit).1 by simp [toLiteral]]
  refine ⟨ok1, ok2, tf', rfl, pstate_sep.2 ⟨by rw [ptr4]; simp, trailCoversAssign_insert wlit hcov,
    fun t ht => by rcases List.mem_append.mp ht with ht | ht
                   · exact htv t ht
                   · rwa [List.mem_singleton.mp ht],
    by simp at hlen ⊢; omega, sep_cast hm2 (by ac_rfl)⟩⟩

public theorem assignLitChecked_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {vb tb tlim te wlit idx : BitVec 64} {mv : Nat}
    {assign : Assignment} {trail tf : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hwlit : IsValidLit mv wlit) (hidx : idx = bvAbs wlit)
    (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1)))
    (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hm : (PState mv vb tb te assign trail tf (mv + 1) ⋆ R) m)
    (hfail : trail.length = mv + 1 → fail () m)
    (hk : ∀ m' tf', trail.length ≠ mv + 1 →
      (PState mv vb tb (te + 4) (assign.insert (toLiteral wlit).1 (toLiteral wlit).2)
        (trail ++ [wlit]) tf' (mv + 1) ⋆ R) m' → wp Γ Q X (k (te + 4)) m') :
    wp Γ Q X (assignLitChecked fail vb tlim te wlit idx k) m := by
  obtain ⟨hte, _, _, hlen, _⟩ := pstate_sep.mp hm
  unfold assignLitChecked; subst hidx htlim; wp_unfold
  have hm64 : 4 * (mv + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htfit
  have htl64 : 4 * trail.length < 2 ^ 64 := by omega
  refine ⟨fun hfull => hfail (by have ht := (cursor_eq_iff htl64 hm64).mp (hte ▸ hfull); omega),
    fun hnfull => ?_⟩
  have hne_len : trail.length ≠ mv + 1 := fun heq => hnfull (by rw [hte, heq])
  rw [show (BitVec.sshiftRight wlit 63 ||| 1) = bvSignByte wlit from rfl]
  obtain ⟨ok1, ok2, tf', _, hm'⟩ := store_assignLit_pstate hwlit hm (by omega)
  exact ⟨ok1, ok2, hk _ tf' hne_len hm'⟩

private structure Phase1St where
  i : Nat
  te : BitVec 64
  assign : Assignment
  trail : List (BitVec 64)
  tf : List (BitVec 64)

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
      wp_unfold; simpa only [Nat.mul_zero, BitVec.add_zero] using
        hJ ⟨0, tb, Assignment.empty, [], tf0⟩ m
          ⟨Nat.zero_le _, by simpa using hm, by simp [assignBytes_empty]⟩)
    (fun J ⟨i, te, assign, trail, tf⟩ m' ⟨hi, hm', hpure⟩ ih => by
      dsimp only [Blocks.get_here] at *; wp_unfold
      refine zeroTerm_jnz_step hi h32 hne0 (by framecalc using hm') (fun hlt => ?_) (fun heq => ?_)
      · have hlit := hvalid clits[i] (List.getElem_mem hlt)
        rw [sext32 _ hlit.1, List.drop_eq_getElem_cons hlt] at *; rw [rupPhase1Pure] at hpure
        dsimp only at hpure; rw [assignBytes_getD assign hlit] at hpure
        refine assignedLit_pstate hlit hm' ?_; wp_unfold
        refine ⟨fun hneg => ?_, fun hnneg => ⟨fun _ => by grind, fun hnpos => ?_⟩⟩
        · simp only [hneg, ↓reduceIte] at hpure
          simpa only [ptr4] using
            ih ⟨i + 1, te, assign, trail, tf⟩ m' (by dsimp; omega) ⟨hlt, hm', hpure⟩
        · rw [show (0 : BitVec 64) - clits[i] = -clits[i] by simp]
          refine assignLitChecked_spec (isValidLit_neg hlit) (bvAbs_neg hlit).symm htlim htfit hm'
            (fun _ => by grind) (fun m'' tf' hne_len hm'' => ?_)
          simp only [hnneg, hnpos, beq_eq_false_iff_ne.mpr hne_len, Bool.false_eq_true, ↓reduceIte]
            at hpure
          rw [show (bvAbs clits[i]).toNat = (toLiteral (-clits[i])).1
              from by simp [toLiteral, bvAbs_neg hlit],
            assignBytes_set_insert mv assign (isValidLit_neg hlit)] at hpure
          wp_unfold; simpa only [ptr4] using
            ih ⟨i + 1, te + 4, _, trail ++ [-clits[i]], tf'⟩ m'' (by dsimp; omega)
              ⟨hlt, hm'', by simpa using hpure⟩
      · subst heq; rw [List.drop_length, rupPhase1Pure] at hpure
        exact hph2 m' te assign trail tf hpure hm')

private structure InnerExtSt where
  i : Nat
  unit : BitVec 64
  te : BitVec 64
  assign : Assignment
  extTrail : List (BitVec 64)
  tf : List (BitVec 64)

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
    (hfail : ∀ m' te assign extTrail tf,
      CleanExt mv baseAssign assign extTrail →
      rupInnerPure mv alits 0 (assignBytes mv curAssign) (baseTrail ++ extTrail0).length = none →
      (PState mv vb tb te assign (baseTrail ++ extTrail) tf (mv + 1) ⋆
        (ZeroTermInts als alits ⋆ R)) m' →
      fail () m')
    (hdone : ∀ m' unit te assign extTrail tf,
      CleanExt mv baseAssign assign extTrail →
      rupInnerPure mv alits 0 (assignBytes mv curAssign) (baseTrail ++ extTrail0).length =
        some (unit, assignBytes mv assign, (baseTrail ++ extTrail).length) →
      (PState mv vb tb te assign (baseTrail ++ extTrail) tf (mv + 1) ⋆
        (ZeroTermInts als alits ⋆ R)) m' →
      done (unit, te, ()) m') :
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
      wp_unfold; simpa only [Nat.mul_zero, BitVec.add_zero] using
        hJ ⟨0, 0, te0, curAssign, extTrail0, curTf⟩ m
          ⟨Nat.zero_le _, hclean0, by simpa using hm, rfl⟩)
    (fun J ⟨i, unit, te, assign, extTrail, tf⟩ m' ⟨hi, hclean, hm', hpure⟩ ih => by
      dsimp only [Blocks.get_here] at *; wp_unfold
      refine zeroTerm_jnz_step hi h32 hne0 (by framecalc using hm') (fun hlt => ?_) (fun heq => ?_)
      · have hlit := hvalid alits[i] (List.getElem_mem hlt)
        rw [sext32 _ hlit.1, List.drop_eq_getElem_cons hlt] at *; rw [rupInnerPure] at hpure
        dsimp only at hpure; rw [assignBytes_getD assign hlit] at hpure
        refine assignedLit_pstate hlit hm' ?_; wp_unfold
        let val := evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i]
        refine ⟨fun hneg => ?_, fun hnneg => ?_⟩
        · rw [show (0 : BitVec 64) - alits[i] = -alits[i] by simp]
          refine ⟨fun _ => by grind, fun hne => ?_⟩
          simp only [hneg, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte] at hpure
          simpa only [ptr4] using
            ih ⟨i + 1, unit, te, assign, extTrail, tf⟩ m' (by dsimp; omega)
              ⟨hlt, hclean, hm', hpure⟩
        · simp only [hnneg, Bool.false_eq_true, ↓reduceIte] at hpure
          let stepUnit : Option (BitVec 64 × List (BitVec 64) × Nat) :=
            if val == 0 then
              if (baseTrail ++ extTrail).length == mv + 1 then none
              else rupInnerPure mv (alits.drop (i + 1)) alits[i]
                ((assignBytes mv assign).set (bvAbs alits[i]).toNat (bvSignByte alits[i]))
                ((baseTrail ++ extTrail).length + 1)
            else rupInnerPure mv (alits.drop (i + 1)) alits[i] (assignBytes mv assign)
              (baseTrail ++ extTrail).length
          refine wp_join0 (fun m'' => m'' = m' ∧
            rupInnerPure mv alits 0 (assignBytes mv curAssign) (baseTrail ++ extTrail0).length =
              stepUnit)
            (fun _ m'' ⟨hm'', hpure_su⟩ => by
              subst m''; wp_unfold; dsimp only [stepUnit, val] at hpure_su
              refine ⟨fun hvz => ?_, fun hnvz => ?_⟩
              · simp only [hvz, beq_self_eq_true, ↓reduceIte] at hpure_su
                have hcases := evalAssignedLit_cases assign hlit
                have hun : assign.get? (toLiteral alits[i]).1 = none :=
                  (hcases.2.2 ⟨hnneg, by rw [show evalAssignedLit _ _ = 0 from hvz]; decide⟩).1
                have hclean' := cleanExt_insert hclean hlit hun
                refine assignLitChecked_spec hlit rfl htlim htfit hm'
                  (fun _ => by grind) (fun m'' tf' hne_len hm'' => ?_)
                simp only [beq_eq_false_iff_ne.mpr hne_len, Bool.false_eq_true, ↓reduceIte]
                  at hpure_su
                have hidx_pos : (bvAbs alits[i]).toNat = (toLiteral alits[i]).1 := rfl
                rw [hidx_pos, assignBytes_set_insert mv assign hlit] at hpure_su
                wp_unfold; simpa only [ptr4] using
                  ih ⟨i + 1, alits[i], te + 4, _, extTrail ++ [alits[i]], tf'⟩ m''
                    (by dsimp; omega) ⟨hlt, hclean', by simpa [List.append_assoc] using hm'',
                      by simpa [List.length_append, Nat.add_assoc] using hpure_su⟩
              · have hvz_f : (val == 0) = false := beq_eq_false_iff_ne.mpr hnvz
                dsimp only [val] at hvz_f
                simp only [hvz_f, Bool.false_eq_true, ↓reduceIte] at hpure_su
                simpa only [ptr4] using
                  ih ⟨i + 1, alits[i], te, assign, extTrail, tf⟩ m' (by dsimp; omega)
                    ⟨hlt, hclean, hm', hpure_su⟩) ?_
          intro Jsu hJsu; wp_unfold
          refine ⟨fun htu => by have : (unit != 0) = true := bne_iff_ne.mpr htu; grind,
            fun hntu => by have : (unit != 0) = false := bne_eq_false_iff_eq.mpr hntu; grind⟩
      · subst heq; rw [List.drop_length, rupInnerPure] at hpure
        exact hdone m' unit te assign extTrail tf hclean hpure hm')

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
  have := c.fit_active; have hmv := c.hmv; unfold dimacsBound at hmv
  have htraw : c.tRaw = 4 * (c.mv + 1) := rfl
  unfold WorkCfg.activeBytes WorkCfg.vBytes WorkCfg.tBytes at *
  have hm_pu := sep_mono_mid hpu (by rw [sep_assoc]; exact hm0); unfold wsRupRest at hm_pu
  refine sep_mono (fun m' => @workCfg_regions_to_activeBytes c _ _ hsum m') ?_
  clear hm hm0; framecalc [-FC.region_open]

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
  unfold wsRupRest at hm; rw [htraw]; framecalc using hm

public theorem pstate_wsRupRest_prf {mv : Nat} {vb tb te : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)} {tlen : Nat}
    {c : WorkCfg} {pcur cur0 : BitVec 64} {ptrs : List (BitVec 64)} {poolRem : Nat}
    {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PState mv vb tb te assign trail tf tlen ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m) :
    (Prf ⋆ (PState mv vb tb te assign trail tf tlen ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ R)))) m := by
  framecalc using hm

public theorem loadl_hdr_wsRupRest {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)}
    {ptrs : List (BitVec 64)} {PoolUsed F : Mem 64 → Prop} {poolRem : Nat} {m : Mem 64}
    (i : Nat) (hi : i < 10)
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ F))) m) :
    loadVal m i64 (c.hdr + BitVec.ofNat 64 (8 * i)) =
      some ((c.hdrWords pcur cur0)[i]'(by simpa [WorkCfg.hdrWords] using hi)) := by
  obtain ⟨_, _, _, _, hm0⟩ := pstate_sep.mp hm
  unfold wsRupRest at hm0
  exact loadl_hdr i hi (by framecalc using hm0) rfl

public theorem load_cb_wsRupRest {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)}
    {ptrs : List (BitVec 64)} {PoolUsed F : Mem 64 → Prop} {poolRem : Nat} {m : Mem 64}
    {i : Nat} (hi : i < ptrs.length)
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ F))) m) :
    loadVal m i64 (c.cb + BitVec.ofNat 64 (8 * i)) = some ptrs[i] := by
  obtain ⟨_, _, _, _, hm0⟩ := pstate_sep.mp hm
  unfold wsRupRest at hm0
  exact load_word8Array hi (by framecalc using hm0)

public theorem pstate_wsRupRest_to_exh {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)}
    {ptrs : List (BitVec 64)} {poolRem : Nat} {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m) :
    ∃ R_exh,
      (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆ word8Array c.cb ptrs ⋆
        PoolUsed ⋆ R_exh) m ∧
      ∀ m',
        (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆ word8Array c.cb ptrs ⋆
          PoolUsed ⋆ R_exh) m' →
        (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
          (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m' := by
  refine ⟨PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆ region pcur (4 * poolRem) ⋆ R, ?_, ?_⟩
  · unfold wsRupRest at hm; framecalc using hm
  · intro m' hm'; unfold wsRupRest; framecalc using hm'

public theorem pstate_spec_to_wsRupRest {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)}
    {ptrs : List (BitVec 64)} {poolRem : Nat} {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆ PoolUsed ⋆
      region pcur (4 * poolRem) ⋆ R) m) :
    (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m := by
  unfold wsRupRest; framecalc using hm

public theorem pstate_wsRupRest_to_spec {c : WorkCfg} {pcur cur0 te : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)}
    {ptrs : List (BitVec 64)} {poolRem : Nat} {PoolUsed Prf R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Prf ⋆ R)))) m) :
    (Prf ⋆ word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆
      region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
      region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆ PoolUsed ⋆
      region pcur (4 * poolRem) ⋆ R) m := by
  unfold wsRupRest at hm; framecalc using hm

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
  unfold wsRupRest; rw [htraw] at hm; framecalc using hm

end LeanQbe.T.Examples.LratBytes
