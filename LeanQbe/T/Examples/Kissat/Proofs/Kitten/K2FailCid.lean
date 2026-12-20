/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.MemLemmas

/-!
# Helpers & Post-Loop Cleanup/Learn WP for `kitten_compute_failing_cid` (`Proofs.Kitten.K2FailCid`)

Memory view, pointer arithmetic, soundness helpers, and cleanup/learn WP proof
used by `Proofs.Kitten.kitten_compute_failing_cid` via `FC.Head`, `ControlComb`, and `MemLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem kcf_z64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem kcf_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, kcf_z64_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm]; rfl

private theorem kcf_addr4_sext0 (b : BitVec 64) :
    b + (0#32).signExtend 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * 0) := rfl

private theorem kcf_addr4_sext1 (b : BitVec 64) :
    b + (1#32).signExtend 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * 1) := rfl

private theorem kcf_add1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]

private theorem kcf_shl1_toNat {w : BitVec 32} {n : Nat} (hw : w.toNat < n) (hn : 2 * n ≤ 2 ^ 32) :
    (w <<< (1 : Nat)).toNat = 2 * w.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw (by decide)) hn)]

private theorem kcf_shl1_add1_toNat {w : BitVec 32} {n : Nat} (hw : w.toNat < n)
    (hn : 2 * n ≤ 2 ^ 32) : (w <<< (1 : Nat) + 1#32).toNat = 2 * w.toNat + 1 := by
  have h1 : 2 * w.toNat + 1 < 2 * n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 hw)
  rw [BitVec.toNat_add, kcf_shl1_toNat hw hn, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 hn)]

private theorem kcf_2n_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 h)

private theorem kcf_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem kcf_w0_ne_w1 {cid : BitVec 32} {mc : Nat} (hcid : cid.toNat < mc)
    (hmc : mc ≤ 32768) : cid <<< (1 : Nat) ≠ (cid <<< (1 : Nat)) ||| 1#32 := by
  have hw0 := k1_bv32_cid_w0 hcid hmc
  have hw1 := k1_bv32_cid_w1 hcid hmc
  intro heq; have h := congrArg BitVec.toNat heq; rw [hw0.1, hw1.1] at h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) h

private theorem sep_rot {A B C : Mem 64 → Prop} : ((A ⋆ B) ⋆ C) = ((A ⋆ C) ⋆ B) := by
  rw [sep_assoc, sep_comm B C, ← sep_assoc]

private theorem sep_lcomm {A B C : Mem 64 → Prop} : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_pull_as_vl {Q As Vl WH WL WT Un : Mem 64 → Prop} :
    ((((((Q ⋆ As) ⋆ Vl) ⋆ WH) ⋆ WL) ⋆ WT) ⋆ Un) =
    (As ⋆ (Vl ⋆ ((((Q ⋆ WH) ⋆ WL) ⋆ WT) ⋆ Un))) := by
  rw [sep_rot (B := Vl) (C := WH), sep_rot (B := As) (C := WH),
    sep_rot (B := Vl) (C := WL), sep_rot (B := As) (C := WL),
    sep_rot (B := Vl) (C := WT), sep_rot (B := As) (C := WT),
    sep_rot (B := Vl) (C := Un), sep_rot (B := As) (C := Un),
    sep_assoc _ As Vl, sep_comm _ (As ⋆ Vl), sep_assoc As Vl]

private theorem sep_pull2_r3 {CO CS Ar As Vl CF R : Mem 64 → Prop} :
    (CO ⋆ (CS ⋆ (Ar ⋆ ((As ⋆ (Vl ⋆ CF)) ⋆ R)))) =
    (As ⋆ (Vl ⋆ (CO ⋆ (CS ⋆ (Ar ⋆ (CF ⋆ R)))))) := by
  rw [sep_assoc As (Vl ⋆ CF) R, sep_assoc Vl CF R,
    sep_lcomm (A := Ar) (B := As), sep_lcomm (A := Ar) (B := Vl),
    sep_lcomm (A := CS) (B := As), sep_lcomm (A := CS) (B := Vl),
    sep_lcomm (A := CO) (B := As), sep_lcomm (A := CO) (B := Vl)]

private theorem sep_rassoc6 {A B C D E F G : Mem 64 → Prop} :
    ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ F) ⋆ G) = (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) := by
  rw [sep_assoc ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) F G, sep_assoc (((A ⋆ B) ⋆ C) ⋆ D) E (F ⋆ G),
    sep_assoc ((A ⋆ B) ⋆ C) D _, sep_assoc (A ⋆ B) C _, sep_assoc A B _]

private theorem sep_pull3 {A0 A1 A2 X R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (X ⋆ R)))) = (X ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
  rw [sep_lcomm (A := A2) (B := X), sep_lcomm (A := A1) (B := X), sep_lcomm (A := A0) (B := X)]

private theorem sep_pull4 {A0 A1 A2 A3 X R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (X ⋆ R))))) = (X ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  rw [sep_pull3 (A0 := A1), sep_lcomm (A := A0) (B := X)]

private theorem sep_pull5 {A0 A1 A2 A3 A4 X R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (X ⋆ R)))))) = (X ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [sep_pull4 (A0 := A1), sep_lcomm (A := A0) (B := X)]

private theorem kcf_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)

private theorem kcf_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kcf_ld_l (sep_comm P Q ▸ h) hl

private theorem kcf_ld_r4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hl : ∀ {m1}, E m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kcf_ld_r h fun h => kcf_ld_r h fun h => kcf_ld_r h fun h => kcf_ld_r h hl

private theorem kcf_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩

private theorem kcf_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := kcf_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩

private theorem kcf_st_r4 {A B C D E E' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hs : ∀ {m1}, E m1 → storeOk m1 t a ∧ E' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E')))) (storeMem m t a v) :=
  kcf_st_r h fun h => kcf_st_r h fun h => kcf_st_r h fun h => kcf_st_r h hs

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem kcf_wp_addr4 {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs} (hi : idx.val.toNat = i)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * i), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    kcf_addr4 base hi ▸ hk

private theorem kcf_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (kcf_addr4 base hi) hl hk

private theorem kcf_wp_st32 {base : BitVec 64} {idx val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 =>
      .store (t := i32) val (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨kcf_addr4 base hi ▸ hs.1, hk _ (hv ▸ kcf_addr4 base hi ▸ hs.2)⟩

private theorem kcf_jnz_eq {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem kcf_jnz_ult {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem kcf_jnz_ugt {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem kcf_jnz_uge {a b : Arg Val i32} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

end HeadComb

/-! ## 1. Memory View, Pointer Arithmetic, and Pure Soundness Helpers -/

@[expose] public def kittenCfRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units

@[reducible, expose] public def K2CfMem (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                          (kittenCfRest E kPtr ks ⋆ R))))))))))))

private theorem kcf_ana_rest_eq (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenAnalyzeRest E kPtr ks =
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
          kittenCfRest E kPtr ks)) :=
  sep_pull_as_vl

private theorem kcf_eq_k2Analyze (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) :
    K2AnalyzeMem E kPtr ks R = K2CfMem E kPtr ks R := by
  unfold K2AnalyzeMem K2CfMem
  rw [kcf_ana_rest_eq, sep_pull2_r3]

public theorem k2Analyze_to_k2Cf {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : K2AnalyzeMem E kPtr ks R m) :
    K2CfMem E kPtr ks R m :=
  (kcf_eq_k2Analyze E kPtr ks R) ▸ hm

private theorem k2Cf_to_k2Analyze {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : K2CfMem E kPtr ks R m) :
    K2AnalyzeMem E kPtr ks R m :=
  (kcf_eq_k2Analyze E kPtr ks R).symm ▸ hm

public theorem kcf_ptr_assump (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 (32#32 + 9#32 * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAssump) := by
  have hb := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have h9le : 9 * E.effV ≤ 9 * 8192 := Nat.mul_le_mul_left 9 hb.2.1
  have h9 : (9#32 * E.mv32).toNat = 9 * E.effV := by
    rw [BitVec.toNat_mul, hmv, show (9#32 : BitVec 32).toNat = 9 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h9le (by decide))]
  have hadd : (32#32 + 9#32 * E.mv32).toNat = E.oAssump := by
    rw [BitVec.toNat_add, h9, show (32#32 : BitVec 32).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left h9le 32) (by decide))]; rfl
  exact kcf_addr4 kPtr hadd

public theorem kcf_ptr_clsz (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) :=
  k1_ptr_clsz_step kPtr hE

public theorem kcf_ptr_wtail (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) :=
  k1_ptr_wtail_step kPtr hE

public theorem kcf_ptr_arena (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.setWidth 64 (3#32 * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) :=
  k1_ptr_arena_of_wtail kPtr hE

public theorem kcf_rsn_bound {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {v : Nat} (hv : v < ks.nv.toNat) :
    ks.rsn[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (ks.rsn[v]?.getD 0xFFFFFFFF#32).toNat < ks.nc.toNat := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hr_len : v < ks.rsn.length := hsh.rsn_len.symm ▸ Nat.lt_of_lt_of_le hv hnv
  by_cases hz : ks.vals[2 * v]?.getD 0#8 = 0#8
  · left
    have h0 := (hinv.assign.unass_lvl_zero v hv hz).2
    rw [List.getElem?_eq_getElem hr_len, Option.getD_some] at h0 ⊢; exact h0
  · obtain ⟨i, hi_lt, hiv⟩ :=
      (hinv.assign.vals_nz_iff_trl (2 * v) (Nat.mul_lt_mul_of_pos_left hv (by decide))).mp hz
    have hi_r := hinv.reasons i hi_lt
    have hv_eq : (ks.trl[i]?.getD 0#32).toNat / 2 = v :=
      hiv.trans (Nat.mul_div_right v (by decide))
    dsimp only at hi_r; rw [hv_eq] at hi_r
    exact hi_r.imp id fun h => h.1

public theorem kcf_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => exact Nat.zero_le 0
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero x)
  | succ m ih =>
    intro xs hnd hlt
    by_cases hm : m ∈ xs
    · have hnd' : (xs.erase m).Nodup := hnd.erase m
      have hlt' : ∀ x ∈ xs.erase m, x < m := fun x hx => by
        have hne : x ≠ m := fun heq => by
          subst heq
          have hmem : ∀ {k : Nat} {ys : List Nat}, ys.Nodup → k ∉ ys.erase k := by
            intro k ys hny; induction ys with
            | nil => simp
            | cons y tl ihy =>
              rw [List.nodup_cons] at hny; rw [List.erase_cons]
              cases h : (y == k)
              · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
                rintro (rfl | hm')
                · rw [beq_self_eq_true] at h; exact Bool.noConfusion h
                · exact ihy hny.2 hm'
              · simp only [↓reduceIte]; have he : y = k := beq_iff_eq.mp h; subst he; exact hny.1
          exact hmem hnd hx
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlt x (List.mem_of_mem_erase hx))) hne
      have hlen := ih hnd' hlt'
      have hle : xs.length ≤ (xs.erase m).length + 1 := by
        rw [List.length_erase_of_mem hm, Nat.sub_add_cancel (List.length_pos_of_mem hm)]
        exact Nat.le_refl _
      exact Nat.le_trans hle (Nat.succ_le_succ hlen)
    · exact Nat.le_trans (ih hnd fun x hx =>
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hlt x hx)) fun heq => hm (heq ▸ hx)) (Nat.le_succ m)

@[reducible, expose] public noncomputable def KcfMarked (ks : KittenState) (fls : List (BitVec 32))
    (j : Nat) : Bool :=
  decide (((fls[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32) &&& 2#32) ≠ 0#32)

@[reducible, expose] public noncomputable def KcfPos (ks : KittenState) (fls : List (BitVec 32))
    (j : Nat) : Bool :=
  KcfMarked ks fls j &&
    decide (0 < (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)

private theorem kcf_countP_range_congr {n : Nat} {p1 p2 : Nat → Bool}
    (h : ∀ j < n, p2 j = p1 j) :
    (List.range n).countP p2 = (List.range n).countP p1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    simp [List.countP_cons, h m (Nat.lt_succ_self m)]

private theorem kcf_countP_range_eq_one_at {n i : Nat} {p : Nat → Bool}
    (hi : i < n) (hpi : p i = true) (hoth : ∀ j < n, j ≠ i → p j = false) :
    (List.range n).countP p = 1 := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    rw [List.range_succ, List.countP_append]
    by_cases him : i = m
    · subst him
      have hz : (List.range i).countP p = 0 := by
        rw [List.countP_eq_zero]
        intro j hj; rw [List.mem_range] at hj
        simp [hoth j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)]
      simp [hz, hpi]
    · have h1 := ih (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him)
        (fun j hj hne => hoth j (Nat.lt_succ_of_lt hj) hne)
      simp [h1, hoth m (Nat.lt_succ_self m) (Ne.symm him)]

private theorem kcf_countP_range_flip_at {n i : Nat} {p1 p2 : Nat → Bool}
    (hi : i < n) (h1 : p1 i = false) (h2 : p2 i = true)
    (hoth : ∀ j < n, j ≠ i → p2 j = p1 j) :
    (List.range n).countP p2 = (List.range n).countP p1 + 1 := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases him : i = m
    · subst him
      rw [kcf_countP_range_congr (fun j hj => hoth j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj))]
      simp [h1, h2]
    · rw [ih (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him)
        (fun j hj hne => hoth j (Nat.lt_succ_of_lt hj) hne)]
      simp only [List.countP_cons, List.countP_nil, hoth m (Nat.lt_succ_self m) (Ne.symm him)]
      exact Nat.add_right_comm _ 1 _

public theorem kcf_countP_pos_init {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {fv : Nat} (hj_fv : ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat / 2 = fv)
    (hpos : 0 < (ks.lvlArr[fv]?.getD 0#32).toNat) :
    let fls0 := ks.flags.set fv (ks.flags[fv]?.getD 0#32 ||| 2#32)
    (List.range ks.trl_end.toNat).countP (KcfPos ks fls0) = 1 := by
  intro fls0
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hte_l : ks.trl_end.toNat ≤ ks.trl.length :=
    hsh.trl_len.symm ▸ Nat.le_trans hinv.assign.trl_end_le hcl.nv_le
  obtain ⟨j_fv, hj_lt, hj_eq⟩ := hj_fv
  have hfl_len : fv < ks.flags.length := by
    have ht := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj_lt hte_l)
    exact hsh.flags_len.symm ▸ Nat.lt_of_lt_of_le (hj_eq ▸ Nat.div_lt_of_lt_mul ht) hcl.nv_le
  refine kcf_countP_range_eq_one_at hj_lt ?_ fun j hj hne => ?_
  · simp only [KcfPos, KcfMarked, Bool.and_eq_true, decide_eq_true_eq, hj_eq]
    refine ⟨?_, hpos⟩
    simp only [fls0, List.getElem?_set_self hfl_len, Option.getD_some]
    exact k1a_fl_or2_and2_nz _
  · simp only [KcfPos, KcfMarked, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign hj hj_lt hne
    rw [hj_eq] at hneq
    have hlt_nv : (ks.trl[j]?.getD 0#32).toNat / 2 < ks.nv.toNat :=
      Nat.div_lt_of_lt_mul (hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj hte_l))
    simp only [fls0, List.getElem?_set_ne (Ne.symm hneq)]
    exact Classical.not_not.mpr (hcl.flags_clean _ hlt_nv)

public theorem kcf_countP_pos_mark {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {fls : List (BitVec 32)} {tidx : Nat} {ov : Nat}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hfl_len : fls.length = E.effV) (hov : ov < ks.nv.toNat)
    (htidx : tidx ≤ ks.trl_end.toNat)
    (hfl0 : (fls[ov]?.getD 0#32 &&& 2#32) = 0#32)
    (hmem : ∃ j < tidx, (ks.trl[j]?.getD 0#32).toNat / 2 = ov) :
    let fls' := fls.set ov (fls[ov]?.getD 0#32 ||| 2#32)
    (List.range tidx).countP (KcfPos ks fls') =
      (List.range tidx).countP (KcfPos ks fls) +
        if 0 < (ks.lvlArr[ov]?.getD 0#32).toNat then 1 else 0 := by
  intro fls'
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hov_len : ov < fls.length := hfl_len.symm ▸ Nat.lt_of_lt_of_le hov hcl.nv_le
  obtain ⟨j_ov, hj_lt, hj_eq⟩ := hmem
  by_cases hpos : 0 < (ks.lvlArr[ov]?.getD 0#32).toNat
  · simp only [hpos, ↓reduceIte]
    refine kcf_countP_range_flip_at hj_lt ?_ ?_ fun j hj hne => ?_
    · simp [KcfPos, KcfMarked, hj_eq, hfl0]
    · simp only [KcfPos, KcfMarked, Bool.and_eq_true, decide_eq_true_eq, hj_eq]
      refine ⟨?_, hpos⟩
      simp only [fls', List.getElem?_set_self hov_len, Option.getD_some]
      exact k1a_fl_or2_and2_nz _
    · have hneq := kitten_trl_nodup_var_ne hsh hcl.nv_le hinv.assign
        (Nat.lt_of_lt_of_le hj htidx) (Nat.lt_of_lt_of_le hj_lt htidx) hne
      rw [hj_eq] at hneq
      simp only [KcfPos, KcfMarked, fls', List.getElem?_set_ne (Ne.symm hneq)]
  · simp only [hpos, ↓reduceIte, Nat.add_zero]
    refine kcf_countP_range_congr fun j _ => ?_
    by_cases heq : (ks.trl[j]?.getD 0#32).toNat / 2 = ov
    · simp [KcfPos, heq, hpos]
    · simp only [KcfPos, KcfMarked, fls', List.getElem?_set_ne (Ne.symm heq)]

@[reducible, expose] public def KcfSoundInv (P : (Nat → Bool) → Prop) (ks : KittenState)
    (tidx : BitVec 32) (fls kl : List (BitVec 32)) (nkl : BitVec 32) : Prop :=
  ∀ β : Nat → Bool, P β →
    (∀ l ∈ (kl.take nkl.toNat).map BitVec.toNat, evalLitVal β l = false) →
    ∃ j < tidx.toNat, KcfMarked ks fls j = true ∧ evalLitVal β (ks.trl[j]?.getD 0#32).toNat = false

public theorem kcf_entails_of_exit {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {fls kl : List (BitVec 32)} {failed nkl opn tidx : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (_hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hf_lt : failed.toNat < 2 * ks.nv.toNat)
    (hf_val : ks.vals[failed.toNat]? = some 2#8) (hnkl_pos : 1 ≤ nkl.toNat)
    (htidx : tidx.toNat ≤ ks.trl_end.toNat)
    (hkl0 : kl[0]? = some (failed ^^^ 1#32)) (hkl_len : kl.length = E.effV)
    (hopn : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
      opn.toNat = (List.range tidx.toNat).countP (KcfPos ks fls))
    (hsnd : KcfSoundInv P ks tidx fls kl nkl)
    (hexit : opn = 0#32 ∨ tidx = 0#32) :
    kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat) := by
  have hev := kittenSub_effV_bounds hE
  have hev_pos : 0 < E.effV := Nat.lt_of_lt_of_le (by decide : 0 < 256) hev.1
  by_cases hl0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32
  · obtain ⟨j_fv, hj_lt, hj_eq⟩ := kitten_falsified_to_trail hinv.assign hsync hf_lt hf_val
    have hf1_eq : (failed ^^^ 1#32).toNat = failed.toNat ^^^ 1 := (k1_bv32_xor1_lt hf_lt).1
    have hjl0 : ks.lvlArr[(ks.trl[j_fv]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
      rw [hj_eq, k1a_xor1_div2]; exact hl0
    have hent1 := (hinv.assign.lvl0_ok j_fv hj_lt hjl0).2.2
    rw [hj_eq] at hent1
    refine kittenSemEntails_subset ?_ hent1
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    rw [List.mem_map]
    have hkl_0 : 0 < kl.length := hkl_len.symm ▸ hev_pos
    refine ⟨failed ^^^ 1#32, List.mem_iff_getElem.mpr ⟨0, by
      rw [List.length_take, hkl_len]; exact Nat.lt_min.mpr ⟨hnkl_pos, hev_pos⟩, by
      simp only [List.getElem_take]
      rw [← Option.some_inj, ← List.getElem?_eq_getElem hkl_0]; exact hkl0⟩, hf1_eq⟩
  · have hpos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat :=
      Nat.pos_of_ne_zero fun hz => hl0 (BitVec.eq_of_toNat_eq hz)
    have hopn_eq := hopn hpos
    intro β hP
    rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true]
    by_cases hnone : ∃ x ∈ (kl.take nkl.toNat).map BitVec.toNat, evalLitVal β x = true
    · exact hnone
    · exfalso
      have hfal : ∀ l ∈ (kl.take nkl.toNat).map BitVec.toNat, evalLitVal β l = false := fun l hl =>
        Bool.eq_false_iff.mpr fun hb => hnone ⟨l, hl, hb⟩
      obtain ⟨j, hj_lt, hmk, heval⟩ := hsnd β hP hfal
      have hj_te : j < ks.trl_end.toNat := Nat.lt_of_lt_of_le hj_lt htidx
      have hjp : 0 < (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
        by_cases hposj : 0 < (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
        · exact hposj
        · exfalso
          have hz : ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 :=
            BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos hposj)
          have hent := (hinv.assign.lvl0_ok j hj_te hz).2.2 β hP
          rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true] at hent
          obtain ⟨l, hl, hlt⟩ := hent
          simp only [List.mem_singleton] at hl; subst hl
          rw [hlt] at heval; cases heval
      have hcp : KcfPos ks fls j = true := by simp [KcfPos, hmk, hjp]
      have hc_pos : 0 < (List.range tidx.toNat).countP (KcfPos ks fls) :=
        Nat.pos_of_ne_zero fun hcz =>
          (List.countP_eq_zero.mp hcz) j (List.mem_range.mpr hj_lt) hcp
      rcases hexit with rfl | rfl
      · rw [← hopn_eq] at hc_pos; exact Nat.not_lt_zero _ hc_pos
      · exact Nat.not_lt_zero _ hj_lt

private theorem kcf_learn_clause_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stF : KittenState} {ar7 : List (BitVec 32)} {nana nkl nant enc_na tk' : BitVec 32}
    (hE : E.Valid) (hinvF : KittenInv E.cap P stF) (hmvF : stF.max_v = E.mv32)
    (hsyncF : KittenTrailSynced stF) (htlF : kittenTailEq E.cap ks stF)
    (hnc_lt : stF.nc.toNat < E.maxCl) (hna_le : nana.toNat ≤ E.effV)
    (hnk_le : nkl.toNat ≤ E.effV) (hnkl_pos : 1 ≤ nkl.toNat)
    (hnant_le : stF.alen.toNat + nant.toNat ≤ E.acap)
    (hant_ok : ∀ j < nant.toNat,
      (stF.arena[stF.alen.toNat + j]?.getD 0#32).toNat < stF.nc.toNat)
    (hfit : stF.alen.toNat + nant.toNat + nkl.toNat ≤ E.acap)
    (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < stF.alen.toNat + nant.toNat, ar7[k]? = stF.arena[k]?)
    (har7_lits : ∀ k < nkl.toNat,
      ar7[stF.alen.toNat + nant.toNat + k]? = stF.kl[k]?)
    (hkl_lt : ∀ k < nkl.toNat, (stF.kl[k]?.getD 0#32).toNat < 2 * stF.nv.toNat)
    (hent : kittenSemEntails P ((stF.kl.take nkl.toNat).map BitVec.toNat))
    (henc_le : enc_na.toNat ≤ nant.toNat) (henc_16 : enc_na.toNat ≤ 0xFFFF) :
    let l_off := stF.alen + nant
    let stL : KittenState :=
      { stF with
        arena := ar7
        alen := l_off + nkl
        clOff := stF.clOff.set stF.nc.toNat l_off
        clSz := stF.clSz.set stF.nc.toNat (nkl ||| 0x4000#32 ||| (enc_na <<< 16#32))
        nc := stF.nc + 1#32
        ticks := tk' }
    KittenInv E.cap P stL ∧ KittenTrailSynced stL ∧ stL.ShapesOk E ∧
    kittenTailEq E.cap ks stL ∧ stF.nc.toNat < stL.nc.toNat ∧
    kittenClauseSize stL stF.nc.toNat = nkl.toNat := by
  intro l_off stL
  have hshF := kittenInv_shapes_at hE hinvF hmvF
  have hclF := kittenInv_clauses_at hE hinvF hmvF
  let stQ : KittenState :=
    { stF with nana := nana, nkl := nkl, hdrTail := stF.hdrTail.set 3 nant }
  have hshQ : stQ.ShapesOk E := { hshF with hdrTail_len := by simp [stQ, hshF.hdrTail_len] }
  have hht1 : stQ.hdrTail[1]? = stF.hdrTail[1]? := List.getElem?_set_ne (by decide)
  have hht4 : stQ.hdrTail[4]? = stF.hdrTail[4]? := List.getElem?_set_ne (by decide)
  have hht3 : stQ.hdrTail[3]?.getD 0#32 = nant := by
    dsimp only [stQ]
    rw [List.getElem?_set_self (hshF.hdrTail_len.symm ▸ by decide), Option.getD_some]
  have hclQ : KittenClausesOk E P stQ :=
    ⟨hclF.acap_eq, hclF.max_v_eq, hclF.max_orig_eq, hclF.max_cl_eq, hclF.nv_le, hclF.nc_le,
     hclF.alen_le, hclF.nassump_le, hnk_le, hna_le, hht4 ▸ hclF.nunits_le, hclF.cl_wf,
     hclF.cl_mono, fun i hi => hclF.units_ok i (hht4 ▸ hi), hht1 ▸ hclF.fail_cid_ok,
     hclF.incons_ok, hclF.assump_ok, hclF.flags_clean⟩
  have hwQ : KittenWatchesOk stQ :=
    let ⟨ch, ws, h1, h2, h3, h4, h5⟩ := hinvF.watches; ⟨ch, ws, h1, h2, h3, h4, h5⟩
  have haQ : KittenBaseAssignOk P stQ :=
    { hinvF.assign with trl_nodup := hinvF.assign.trl_nodup, trl_lt := hinvF.assign.trl_lt }
  have hinvQ : KittenInv E.cap P stQ := kittenInv_of_sub hE hshQ hclQ hwQ haQ hinvF.reasons
  have htlQ : kittenTailEq E.cap ks stQ :=
    kittenTailEq_trans htlF ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hinvL', hsyncL', hshL', htlL', hnc_lt_L, _, hsz_L', _⟩ :=
    k2a_learn_clause_preserves hE hinvQ hmvF hsyncF htlQ hnc_lt hnkl_pos
      (hht3.symm ▸ hnant_le) (hht3.symm ▸ hant_ok) (hht3.symm ▸ hfit) har7_len
      (hht3.symm ▸ har7_old) (hht3.symm ▸ har7_lits) hkl_lt hent (hht3.symm ▸ henc_le) henc_16
  let l_off' := stQ.alen + stQ.hdrTail[3]?.getD 0#32
  let stL' : KittenState :=
    { stQ with
      arena := ar7, alen := l_off' + stQ.nkl,
      clOff := stQ.clOff.set stQ.nc.toNat l_off',
      clSz := stQ.clSz.set stQ.nc.toNat (stQ.nkl ||| 0x4000#32 ||| (enc_na <<< 16#32)),
      nc := stQ.nc + 1#32, ticks := tk' }
  have hl_off_eq : l_off' = l_off := congrArg (stF.alen + ·) hht3
  have hstL_alen : stL.alen = stL'.alen := congrArg (· + nkl) hl_off_eq.symm
  have hstL_clOff : stL.clOff = stL'.clOff := congrArg (stF.clOff.set stF.nc.toNat) hl_off_eq.symm
  have hhtL4 : stL.hdrTail[4]? = stL'.hdrTail[4]? := (List.getElem?_set_ne (by decide)).symm
  have hhtL1 : stL.hdrTail[1]? = stL'.hdrTail[1]? := (List.getElem?_set_ne (by decide)).symm
  have hclOffL : ∀ c, kittenClauseOff stL c = kittenClauseOff stL' c := fun c => by
    simp only [kittenClauseOff, hstL_clOff]
  have hclSzL : ∀ c, kittenClauseSize stL c = kittenClauseSize stL' c := fun _ => rfl
  have hclLitsL : ∀ c, kittenClauseLits stL c = kittenClauseLits stL' c := fun c => by
    simp only [kittenClauseLits, hclOffL c]; rfl
  have hshL : stL.ShapesOk E :=
    { hshL' with
      clOff_len := by simp [stL, hshF.clOff_len]
      clSz_len := by simp [stL, hshF.clSz_len]
      arena_len := har7_len
      hdrTail_len := hshF.hdrTail_len }
  have hclL' := kittenInv_clauses_at hE hinvL' hmvF
  have hclL : KittenClausesOk E P stL :=
    ⟨hclL'.acap_eq, hclL'.max_v_eq, hclL'.max_orig_eq, hclL'.max_cl_eq, hclL'.nv_le, hclL'.nc_le,
     hstL_alen.symm ▸ hclL'.alen_le, hclL'.nassump_le, hclF.nkl_le, hclF.nana_le,
     hhtL4.symm ▸ hclL'.nunits_le,
     fun cid hcid => by
       have hc := hclL'.cl_wf cid hcid
       simp only [hclOffL, hclSzL, hclLitsL, hstL_alen] at hc ⊢; exact hc,
     fun c1 c2 h12 h2 => by
       have hm := hclL'.cl_mono c1 c2 h12 h2
       simp only [hclOffL, hclSzL] at hm ⊢; exact hm,
     fun i hi => hclL'.units_ok i (hhtL4 ▸ hi), hhtL1.symm ▸ hclL'.fail_cid_ok,
     hclL'.incons_ok, hclL'.assump_ok, hclL'.flags_clean⟩
  have hwL : KittenWatchesOk stL := by
    obtain ⟨ch, ws, h1, h2, h3, h4, h5⟩ := hinvL'.watches
    exact ⟨ch, ws, h1, h2, h3, h4, fun l hl w hw => by
      have hk := h5 l hl w hw; simp only [hclSzL, hclOffL, hclLitsL] at hk ⊢; exact hk⟩
  have haL : KittenBaseAssignOk P stL :=
    { hinvL'.assign with trl_nodup := hinvL'.assign.trl_nodup, trl_lt := hinvL'.assign.trl_lt }
  have hinvL : KittenInv E.cap P stL := kittenInv_of_sub hE hshL hclL hwL haL
    fun i hi => by have hr := hinvL'.reasons i hi; simp only [hclLitsL] at hr ⊢; exact hr
  have htlL : kittenTailEq E.cap ks stL :=
    kittenTailEq_trans htlL' ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact ⟨hinvL, hsyncL', hshL, htlL, hnc_lt_L, hsz_L'⟩

/-! ## 2. Cleanup & Learning Post-Loop (`kcf_cleanup_learn_wp`) -/

@[reducible, expose] public noncomputable def kcfWatchTailExpr (pWHead pWLink pWTail : BitVec 64)
    (l w : BitVec 32) (J : Cont []) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWTail, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
       fun p =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWHead, Arg.var p.fst, ()) }
       fun p =>
     Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump J ()))
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var l, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
       fun p =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWTail, Arg.var p.fst, ()) }
       fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.let_ { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var ld, Arg.imm 1, ()) }
       fun p =>
     Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
       fun p =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pWLink, Arg.var p.fst, ()) }
       fun p =>
     Expr.store (Arg.var (t := i32) w) (Arg.var p.fst) (Expr.jump J ()))

@[reducible, expose] public noncomputable def kcfConnectTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl nc : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[]])
    (fun _Js_c => Blocks.cons (fun _ => Expr.ret (Arg.var nc, ())) Blocks.nil)
    fun Js_c =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var nkl, Arg.imm 1, ()) } fun p_eq1 =>
      Expr.jnz (Arg.var p_eq1.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
           fun p1 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p1.fst, Arg.imm 4, ()) }
           fun p2 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p2.fst, ()) }
           fun p3 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var E.mv32, Arg.imm 1, ()) }
           fun p4 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p4.fst, ()) }
           fun p5 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p5.fst, Arg.imm 4, ()) }
           fun p6 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p3.fst, Arg.var p6.fst, ()) }
           fun p_un =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) } fun p7 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p7.fst, Arg.imm 4, ()) }
           fun p8 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p8.fst, ()) }
           fun p9 =>
         Expr.load i32 (Arg.var p9.fst) fun ld_nu =>
         Expr.group (sig := [[]])
           (fun _Js_u => Blocks.cons (fun _ => Expr.jump Js_c.fst ()) Blocks.nil)
           fun Js_u =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                 args := (Arg.var ld_nu, Arg.var E.mv32, ()) } fun p_lt =>
             Expr.jnz (Arg.var p_lt.fst)
               (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_nu, ()) }
                  fun p10 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p10.fst, Arg.imm 4, ()) } fun p11 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_un.fst, Arg.var p11.fst, ()) } fun p12 =>
                Expr.store (Arg.var (t := i32) nc) (Arg.var p12.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                     fun p13 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p13.fst, Arg.imm 4, ()) } fun p14 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var kPtr, Arg.var p14.fst, ()) } fun p15 =>
                   Expr.let_
                     { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var ld_nu, Arg.imm 1, ()) } fun p16 =>
                   Expr.store (Arg.var (t := i32) p16.fst) (Arg.var p15.fst)
                     (Expr.jump Js_u.fst ())))
               (Expr.jump Js_u.fst ()))
        (Expr.let_
           { sig := [i32, i32], code := OpCode.mul i32, args := (Arg.imm 10, Arg.var E.mv32, ()) }
           fun p1 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.add i32, args := (Arg.imm 32, Arg.var p1.fst, ()) }
           fun p2 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var E.mv32, Arg.imm 1, ()) }
           fun p3 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.add i32,
             args := (Arg.var p2.fst, Arg.var p3.fst, ()) }
           fun p4 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p4.fst, ()) }
           fun p5 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p5.fst, Arg.imm 4, ()) }
           fun p6 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p6.fst, ()) }
           fun p_wh =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var E.mv32, Arg.imm 1, ()) }
           fun p7 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p7.fst, ()) }
           fun p8 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p8.fst, Arg.imm 4, ()) }
           fun p9 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p_wh.fst, Arg.var p9.fst, ()) } fun p_wl =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
           fun p10 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p10.fst, Arg.imm 4, ()) }
           fun p11 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p11.fst, ()) }
           fun p_wt =>
         Expr.group (sig := [[i32]])
           (fun _Js_bf =>
             Blocks.cons
               (fun p_bf =>
                 Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) }
                   fun p12 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p12.fst, Arg.imm 4, ()) } fun p13 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p13.fst, ()) }
                   fun p14 =>
                 Expr.load i32 (Arg.var p14.fst) fun ld_l0 =>
                 Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                   fun p15 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p15.fst, Arg.imm 4, ()) } fun p16 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p16.fst, ()) }
                   fun p17 =>
                 Expr.load i32 (Arg.var p17.fst) fun ld_l1 =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var nc, Arg.imm 1, ()) }
                   fun p_w0 =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.or i32,
                     args := (Arg.var p_w0.fst, Arg.imm 1, ()) } fun p_w1 =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var p_w0.fst, Arg.imm 1, ()) } fun p_w0p =>
                 Expr.let_
                   { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var p_w1.fst, Arg.imm 1, ()) } fun p_w1p =>
                 Expr.let_
                   { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_w0p.fst, ()) }
                   fun p18 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p18.fst, Arg.imm 4, ()) } fun p19 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_wl.fst, Arg.var p19.fst, ()) } fun p20 =>
                 Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p20.fst)
                   (Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_w0p.fst, Arg.imm 1, ()) } fun p21 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p21.fst, ()) }
                      fun p22 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p22.fst, Arg.imm 4, ()) } fun p23 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_wl.fst, Arg.var p23.fst, ()) } fun p24 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var ld_l1, Arg.var p_bf.fst, ()) } fun p25 =>
                    Expr.store (Arg.var (t := i32) p25.fst) (Arg.var p24.fst)
                      (Expr.group (sig := [[]])
                        (fun _Js1 =>
                          Blocks.cons
                            (fun _ =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld_l0, ()) } fun p26 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p26.fst, Arg.imm 4, ()) } fun p27 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p_wt.fst, Arg.var p27.fst, ()) } fun p28 =>
                              Expr.store (Arg.var (t := i32) p_w0.fst) (Arg.var p28.fst)
                                (Expr.let_
                                   { sig := [i32], code := OpCode.zext 32 64,
                                     args := (Arg.var p_w1p.fst, ()) } fun p29 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var p29.fst, Arg.imm 4, ()) } fun p30 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p_wl.fst, Arg.var p30.fst, ()) } fun p31 =>
                                 Expr.store (Arg.imm (t := i32) 4294967295) (Arg.var p31.fst)
                                   (Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p_w1p.fst, Arg.imm 1, ()) } fun p32 =>
                                    Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var p32.fst, ()) } fun p33 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p33.fst, Arg.imm 4, ()) } fun p34 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var p_wl.fst, Arg.var p34.fst, ()) } fun p35 =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.or i32,
                                        args := (Arg.var ld_l0, Arg.var p_bf.fst, ()) } fun p36 =>
                                    Expr.store (Arg.var (t := i32) p36.fst) (Arg.var p35.fst)
                                      (Expr.group (sig := [[]])
                                        (fun _Js2 =>
                                          Blocks.cons
                                            (fun _ =>
                                              Expr.let_
                                                { sig := [i32], code := OpCode.zext 32 64,
                                                  args := (Arg.var ld_l1, ()) } fun p37 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.mul i64,
                                                  args := (Arg.var p37.fst, Arg.imm 4, ()) }
                                                fun p38 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var p_wt.fst, Arg.var p38.fst, ()) }
                                                fun p39 =>
                                              Expr.store (Arg.var (t := i32) p_w1.fst)
                                                (Arg.var p39.fst)
                                                (Expr.jump Js_c.fst ()))
                                            Blocks.nil)
                                        fun Js2 =>
                                          kcfWatchTailExpr p_wh.fst p_wl.fst p_wt.fst ld_l1
                                            p_w1.fst Js2.fst))))
                            Blocks.nil)
                        fun Js1 =>
                          kcfWatchTailExpr p_wh.fst p_wl.fst p_wt.fst ld_l0 p_w0.fst Js1.fst)))
               Blocks.nil)
           fun Js_bf =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                 args := (Arg.var nkl, Arg.imm 2, ()) } fun p_eq2 =>
             Expr.jnz (Arg.var p_eq2.fst)
               (Expr.jump Js_bf.fst (Arg.imm 2147483648, ()))
               (Expr.jump Js_bf.fst (Arg.imm 0, ())))

@[reducible, expose] public noncomputable def kcfLearnTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl nc off32 enc_na : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nc, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_2.fst, ()) } fun p_3 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var nkl, Arg.imm 16384, ()) }
    fun p_4 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var enc_na, Arg.imm 16, ()) }
    fun p_5 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var p_4.fst, Arg.var p_5.fst, ()) }
    fun p_6 =>
  Expr.store (Arg.var (t := i32) p_6.fst) (Arg.var p_3.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) } fun p_7 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 4, ()) }
      fun p_8 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var kPtr, Arg.var p_8.fst, ()) } fun p_9 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.add i32,
        args := (Arg.var off32, Arg.var nkl, ()) } fun p_10 =>
    Expr.store (Arg.var (t := i32) p_10.fst) (Arg.var p_9.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) } fun p_11 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 4, ()) }
        fun p_12 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_12.fst, ()) } fun p_13 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var nc, Arg.imm 1, ()) }
        fun p_14 =>
      Expr.store (Arg.var (t := i32) p_14.fst) (Arg.var p_13.fst)
        (Expr.call (as := [i64, i64]) (bs := []) "kitten_add_ticks"
          (Arg.var kPtr, Arg.imm 1, ()) fun _ =>
        kcfConnectTailExpr E kPtr nkl nc)))

private theorem kcf_step0_wl_even_odd {wn wb : List (BitVec 32)} {w vo : BitVec 32} {mc : Nat}
    (hwn_eq : wn.length = wb.length) (hwn_mc : wn.length = 2 * mc)
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768)
    {tl : BitVec 32} (htl_bd : tl.toNat < 2 * mc) (hne : w.toNat ≠ tl.toNat) :
    (((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo).set (tl <<< 1).toNat w =
      kittenInterleave ((wn.set tl.toNat w).set w.toNat 0xFFFFFFFF#32)
        (wb.set w.toNat vo) := by
  have hmc4 : 2 * (2 * mc) ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hmc)) (by decide)
  have hw_len : w.toNat < wn.length := hwn_mc.symm ▸ hw
  have htl_wn : tl.toNat < wn.length := hwn_mc.symm ▸ htl_bd
  rw [kcf_shl1_toNat hw hmc4, kittenInterleave_set_even _ hwn_eq hw_len,
    kcf_shl1_add1_toNat hw hmc4,
    kittenInterleave_set_odd _ (by simp [hwn_eq]) (by simp [hw_len]),
    kcf_shl1_toNat htl_bd hmc4,
    kittenInterleave_set_even _ (by simp [hwn_eq]) (by simp [htl_wn]),
    List.set_comm 0xFFFFFFFF#32 w hne]

private theorem kcf_step0_wl_nil {wn wb : List (BitVec 32)} {w vo : BitVec 32} {mc : Nat}
    (hwn_eq : wn.length = wb.length) (hwn_mc : wn.length = 2 * mc)
    (hw : w.toNat < 2 * mc) (hmc : mc ≤ 32768) :
    ((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo =
      kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) := by
  have hmc4 : 2 * (2 * mc) ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hmc)) (by decide)
  have hw_len : w.toNat < wn.length := hwn_mc.symm ▸ hw
  rw [kcf_shl1_toNat hw hmc4, kittenInterleave_set_even _ hwn_eq hw_len,
    kcf_shl1_add1_toNat hw hmc4,
    kittenInterleave_set_odd _ (by simp [hwn_eq]) (by simp [hw_len])]

private def WatchMem (E : KittenSub) (kPtr : BitVec 64)
    (hdr wh pwl csz wt : List (BitVec 32)) (rest : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (array (t := i32) kPtr hdr ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) pwl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) csz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ rest))))) m

private theorem kcf_watch_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {l w : BitVec 32}
    {hdr csz wh wn wb wt : List (BitVec 32)} {vo : BitVec 32}
    (hmc : E.maxCl ≤ 32768) (hev : l.toNat < 2 * E.effV)
    (hwn_eq : wn.length = wb.length) (hw : w.toNat < 2 * E.maxCl)
    (hwh_len : wh.length = 2 * E.effV) (hwt_len : wt.length = 2 * E.effV)
    (htl_bd : wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        wt[l.toNat]?.getD 0xFFFFFFFF#32 ≠ w))
    (hwn_mc : wn.length = 2 * E.maxCl)
    {pwl : List (BitVec 32)}
    (hpwl_eq : pwl = ((kittenInterleave wn wb).set (w <<< 1).toNat 0xFFFFFFFF#32).set
      (w <<< 1 + 1#32).toNat vo)
    {rest : Mem 64 → Prop} {m : Mem 64} (J : Cont [])
    (hm : WatchMem E kPtr hdr wh pwl csz wt rest m)
    (hJ : ∀ m', WatchMem E kPtr hdr
      (if wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then wh.set l.toNat w else wh)
      (kittenInterleave
        ((if wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then wn
          else wn.set (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat w).set w.toNat 0xFFFFFFFF#32)
        (wb.set w.toNat vo)) csz wt rest m' → J () m') :
    wp Γ Q X (kcfWatchTailExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
      (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) l w J) m := by
  have hl_wt : l.toNat < wt.length := hwt_len.symm ▸ hev
  have hl_wh : l.toNat < wh.length := hwh_len.symm ▸ hev
  have htl_get : wt[l.toNat]'hl_wt = wt[l.toNat]?.getD 0xFFFFFFFF#32 := kcf_getD hl_wt
  have hpwl_len : pwl.length = 4 * E.maxCl := by
    rw [hpwl_eq, List.length_set, List.length_set, kittenInterleave_length hwn_eq, hwn_mc,
      ← Nat.mul_assoc]
  have hld_wt : loadVal m i32
      (kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.ofNat 64 (i32.bytes * l.toNat)) =
      some (wt[l.toNat]'hl_wt) :=
    kcf_ld_r4 hm fun h => loadVal_array (by decide) hl_wt h
  dsimp only [kcfWatchTailExpr]
  refine kcf_wp_ld32 hld_wt rfl <| kcf_jnz_eq (fun htl_eq' => ?_) (fun htl_ne' => ?_)
  · have htl_eq : wt[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := htl_get ▸ htl_eq'
    have hst_wh := kcf_st_r hm fun h => store_array (t := i32) w (by decide) hl_wh h
    refine kcf_wp_st32 hst_wh rfl rfl fun m1 hm1 => head_wp_jump rfl rfl <| hJ m1 ?_
    have hpwl_nil : pwl = kittenInterleave (wn.set w.toNat 0xFFFFFFFF#32) (wb.set w.toNat vo) :=
      hpwl_eq ▸ kcf_step0_wl_nil hwn_eq hwn_mc hw hmc
    simp only [htl_eq, ↓reduceIte, ← hpwl_nil]; exact hm1
  · have htl_ne : wt[l.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := htl_get ▸ htl_ne'
    have htl_b := htl_bd.resolve_left htl_ne
    have hmc4 : 2 * (2 * E.maxCl) ≤ 2 ^ 32 :=
      Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hmc)) (by decide)
    have htl_shl_eq : (wt[l.toNat]'hl_wt <<< (1 : Nat)).toNat =
        2 * (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat := by
      rw [htl_get]; exact kcf_shl1_toNat htl_b.1 hmc4
    have htl_shl : (wt[l.toNat]'hl_wt <<< (1 : Nat)).toNat < pwl.length := by
      rw [htl_shl_eq, hpwl_len, show 4 * E.maxCl = 2 * (2 * E.maxCl) by rw [← Nat.mul_assoc]]
      exact Nat.mul_lt_mul_of_pos_left htl_b.1 (by decide)
    have hst_wl := kcf_st_r hm fun h => kcf_st_r h fun h =>
      store_array (t := i32) w (by decide) htl_shl h
    refine kcf_wp_ld32 hld_wt rfl <| head_wp_shl_imm rfl rfl <|
      kcf_wp_st32 hst_wl rfl rfl fun m1 hm1 => head_wp_jump rfl rfl <| hJ m1 ?_
    have hne_w : w.toNat ≠ (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat :=
      fun h => htl_b.2 (BitVec.eq_of_toNat_eq h.symm)
    have hpwl_ev : pwl.set (wt[l.toNat]'hl_wt <<< (1 : Nat)).toNat w =
        kittenInterleave
          ((wn.set (wt[l.toNat]?.getD 0xFFFFFFFF#32).toNat w).set w.toNat 0xFFFFFFFF#32)
          (wb.set w.toNat vo) := by
      rw [hpwl_eq, htl_get]
      exact kcf_step0_wl_even_odd hwn_eq hwn_mc hw hmc htl_b.1 hne_w
    simp only [htl_ne, ↓reduceIte, ← hpwl_ev]; exact hm1

private theorem kcf_hdr29_eq (ks : KittenState) (h : ks.hdrTail.length = 7) :
    (kittenHdrWords ks)[29]'(by rw [kittenHdrWords_length h]; decide) =
      ks.hdrTail[4]?.getD 0#32 := by
  unfold kittenHdrWords
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; decide),
    List.getElem?_eq_getElem (h.symm ▸ by decide), Option.getD_some]; rfl

private theorem kcf_connect_watch_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {stL : KittenState} {cid bf l0 l1 : BitVec 32}
    {Js_c : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hsh : stL.ShapesOk E) (hcid : cid.toNat < E.maxCl)
    (hl0_eq : stL.kl[0]? = some l0) (hl1_eq : stL.kl[1]? = some l1)
    (hl0 : l0.toNat < 2 * E.effV) (hl1 : l1.toNat < 2 * E.effV)
    (hbf_eq : (if ((stL.clSz[cid.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2
      then 0x80000000#32 else 0#32) = bf)
    (htl0 : stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        stL.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 ≠ cid <<< 1))
    (htl1 : stL.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((stL.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        stL.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 ≠ ((cid <<< 1) ||| 1#32)))
    (hm : (kittenMem E kPtr stL ⋆ R) m)
    (hJ : ∀ m', (kittenMem E kPtr (kittenWatchStep stL cid l0 l1) ⋆ R) m' → Js_c () m') :
    let p_wh := kPtr + BitVec.ofNat 64 (4 * E.oWHead)
    let p_wl := kPtr + BitVec.ofNat 64 (4 * E.oWLink)
    let p_wt := kPtr + BitVec.ofNat 64 (4 * E.oWTail)
    wp Γ Q X
      (.let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun p12 =>
       .let_ ⟨.mul i64, (.var p12.1, .imm 4, ())⟩ fun p13 =>
       .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), .var p13.1, ())⟩ fun p14 =>
       .load i32 (.var p14.1) fun ld_l0 =>
       .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p15 =>
       .let_ ⟨.mul i64, (.var p15.1, .imm 4, ())⟩ fun p16 =>
       .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), .var p16.1, ())⟩ fun p17 =>
       .load i32 (.var p17.1) fun ld_l1 =>
       .let_ ⟨.shl i32, (.var cid, .imm 1, ())⟩ fun p_w0 =>
       .let_ ⟨.or i32, (.var p_w0.1, .imm 1, ())⟩ fun p_w1 =>
       .let_ ⟨.shl i32, (.var p_w0.1, .imm 1, ())⟩ fun p_w0p =>
       .let_ ⟨.shl i32, (.var p_w1.1, .imm 1, ())⟩ fun p_w1p =>
       .let_ ⟨.zext 32 64, (.var p_w0p.1, ())⟩ fun p18 =>
       .let_ ⟨.mul i64, (.var p18.1, .imm 4, ())⟩ fun p19 =>
       .let_ ⟨.add i64, (.var p_wl, .var p19.1, ())⟩ fun p20 =>
       .store (.imm (t := i32) 4294967295) (.var p20.1)
         (.let_ ⟨.add i32, (.var p_w0p.1, .imm 1, ())⟩ fun p21 =>
          .let_ ⟨.zext 32 64, (.var p21.1, ())⟩ fun p22 =>
          .let_ ⟨.mul i64, (.var p22.1, .imm 4, ())⟩ fun p23 =>
          .let_ ⟨.add i64, (.var p_wl, .var p23.1, ())⟩ fun p24 =>
          .let_ ⟨.or i32, (.var ld_l1, .var bf, ())⟩ fun p25 =>
          .store (.var (t := i32) p25.1) (.var p24.1)
            (.group (sig := [[]]) (fun _ => .cons (fun _ =>
              .let_ ⟨.zext 32 64, (.var ld_l0, ())⟩ fun p26 =>
              .let_ ⟨.mul i64, (.var p26.1, .imm 4, ())⟩ fun p27 =>
              .let_ ⟨.add i64, (.var p_wt, .var p27.1, ())⟩ fun p28 =>
              .store (.var (t := i32) p_w0.1) (.var p28.1)
                (.let_ ⟨.zext 32 64, (.var p_w1p.1, ())⟩ fun p29 =>
                 .let_ ⟨.mul i64, (.var p29.1, .imm 4, ())⟩ fun p30 =>
                 .let_ ⟨.add i64, (.var p_wl, .var p30.1, ())⟩ fun p31 =>
                 .store (.imm (t := i32) 4294967295) (.var p31.1)
                   (.let_ ⟨.add i32, (.var p_w1p.1, .imm 1, ())⟩ fun p32 =>
                    .let_ ⟨.zext 32 64, (.var p32.1, ())⟩ fun p33 =>
                    .let_ ⟨.mul i64, (.var p33.1, .imm 4, ())⟩ fun p34 =>
                    .let_ ⟨.add i64, (.var p_wl, .var p34.1, ())⟩ fun p35 =>
                    .let_ ⟨.or i32, (.var ld_l0, .var bf, ())⟩ fun p36 =>
                    .store (.var (t := i32) p36.1) (.var p35.1)
                      (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                        .let_ ⟨.zext 32 64, (.var ld_l1, ())⟩ fun p37 =>
                        .let_ ⟨.mul i64, (.var p37.1, .imm 4, ())⟩ fun p38 =>
                        .let_ ⟨.add i64, (.var p_wt, .var p38.1, ())⟩ fun p39 =>
                        .store (.var (t := i32) p_w1.1) (.var p39.1) (.jump Js_c ())) .nil)
                        fun Js2 => kcfWatchTailExpr p_wh p_wl p_wt ld_l1 p_w1.1 Js2.1)))) .nil)
              fun Js1 => kcfWatchTailExpr p_wh p_wl p_wt ld_l0 p_w0.1 Js1.1))) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have h0_kl : 0 < stL.kl.length := hsh.kl_len.symm ▸ Nat.lt_of_lt_of_le (by decide : 0 < 256) hev.1
  have h1_kl : 1 < stL.kl.length := hsh.kl_len.symm ▸ Nat.lt_of_lt_of_le (by decide : 1 < 256) hev.1
  have hkl0_get : stL.kl[0]'h0_kl = l0 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem h0_kl]; exact hl0_eq
  have hkl1_get : stL.kl[1]'h1_kl = l1 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem h1_kl]; exact hl1_eq
  have hwl_eq : stL.wnext.length = stL.wblit.length := hsh.wnext_len.trans hsh.wblit_len.symm
  have hwl_len : (kittenInterleave stL.wnext stL.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq, hsh.wnext_len, ← Nat.mul_assoc]
  have hw0 := k1_bv32_cid_w0 hcid hmc_b.2
  have hw1 := k1_bv32_cid_w1 hcid hmc_b.2
  have hmc4 : 2 * (2 * E.maxCl) ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hmc_b.2)) (by decide)
  let w0 : BitVec 32 := cid <<< (1 : Nat)
  let w1 : BitVec 32 := w0 ||| 1#32
  have hw0p0 : (w0 <<< (1 : Nat)).toNat < (kittenInterleave stL.wnext stL.wblit).length := by
    rw [kcf_shl1_toNat hw0.2 hmc4, hwl_len, show 4 * E.maxCl = 2 * (2 * E.maxCl) by
      rw [← Nat.mul_assoc]]; exact Nat.mul_lt_mul_of_pos_left hw0.2 (by decide)
  have hw0p1 : (w0 <<< (1 : Nat) + 1#32).toNat <
      ((kittenInterleave stL.wnext stL.wblit).set
        (w0 <<< (1 : Nat)).toNat 0xFFFFFFFF#32).length := by
    rw [List.length_set, kcf_shl1_add1_toNat hw0.2 hmc4, hwl_len,
      show 4 * E.maxCl = 2 * (2 * E.maxCl) by rw [← Nat.mul_assoc]]; exact kcf_2n_add1_lt hw0.2
  let ks1 := kittenWatchStep0 stL w0 l0 (l1 ||| bf)
  let ks2 := kittenWatchStep stL cid l0 l1
  have hstep_eq : ks2 = kittenWatchStep0 ks1 w1 l1 (l0 ||| bf) := by
    dsimp only [ks2, kittenWatchStep, kittenClauseSize, ks1]; rw [hbf_eq]
  have hsh1 : ks1.ShapesOk E := kittenWatchStep0_preserves_shapes hsh _ _ _
  have hwl_eq1 : ks1.wnext.length = ks1.wblit.length := hsh1.wnext_len.trans hsh1.wblit_len.symm
  have hwl_len1 : (kittenInterleave ks1.wnext ks1.wblit).length = 4 * E.maxCl := by
    rw [kittenInterleave_length hwl_eq1, hsh1.wnext_len, ← Nat.mul_assoc]
  have hw1p0 : (w1 <<< (1 : Nat)).toNat < (kittenInterleave ks1.wnext ks1.wblit).length := by
    rw [kcf_shl1_toNat hw1.2 hmc4, hwl_len1, show 4 * E.maxCl = 2 * (2 * E.maxCl) by
      rw [← Nat.mul_assoc]]; exact Nat.mul_lt_mul_of_pos_left hw1.2 (by decide)
  have hw1p1 : (w1 <<< (1 : Nat) + 1#32).toNat <
      ((kittenInterleave ks1.wnext ks1.wblit).set
        (w1 <<< (1 : Nat)).toNat 0xFFFFFFFF#32).length := by
    rw [List.length_set, kcf_shl1_add1_toNat hw1.2 hmc4, hwl_len1,
      show 4 * E.maxCl = 2 * (2 * E.maxCl) by rw [← Nat.mul_assoc]]; exact kcf_2n_add1_lt hw1.2
  have hmA := kittenMem_to_k2Analyze hm
  have hld_l0 : loadVal m i32
      (kPtr + BitVec.ofNat 64 (4 * E.oKl) + BitVec.ofNat 64 (i32.bytes * 0)) = some l0 :=
    hkl0_get ▸ kcf_ld_r4 hmA fun h => kcf_ld_r h fun h => kcf_ld_r h fun h =>
      loadVal_array (by decide) h0_kl h
  have hld_l1 : loadVal m i32
      (kPtr + BitVec.ofNat 64 (4 * E.oKl) + BitVec.ofNat 64 (i32.bytes * 1)) = some l1 :=
    hkl1_get ▸ kcf_ld_r4 hmA fun h => kcf_ld_r h fun h => kcf_ld_r h fun h =>
      loadVal_array (by decide) h1_kl h
  have hmW : WatchMem E kPtr (kittenHdrWords stL) stL.whead
      (kittenInterleave stL.wnext stL.wblit) stL.clSz stL.wtail
      (kittenWatchRest E kPtr stL ⋆ R) m := by
    rw [kittenMem_eq_watch] at hm; unfold WatchMem; rwa [← sep_rassoc6]
  have hst0 := kcf_st_r hmW fun h => kcf_st_r h fun h =>
    store_array (t := i32) 0xFFFFFFFF#32 (by decide) hw0p0 h
  refine head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (kcf_addr4_sext0 _) hld_l0 <|
    head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (kcf_addr4_sext1 _) hld_l1 <|
    head_wp_shl_imm rfl rfl <| head_wp_or rfl rfl <|
    head_wp_shl_imm rfl rfl <| head_wp_shl_imm rfl rfl <|
    kcf_wp_st32 hst0 rfl rfl fun m1 hm1 =>
    head_wp_add rfl rfl <| kcf_wp_addr4 rfl <| head_wp_or rfl rfl <| ?_
  have hst1 := kcf_st_r hm1 fun h => kcf_st_r h fun h =>
    store_array (t := i32) (l1 ||| bf) (by decide) hw0p1 h
  refine ⟨hst1.1, ?_⟩
  refine wp_join0 (WatchMem E kPtr (kittenHdrWords stL) ks1.whead
      (kittenInterleave ks1.wnext ks1.wblit) stL.clSz stL.wtail (kittenWatchRest E kPtr stL ⋆ R))
    (fun _ m2 hm2 => ?_) (fun J1 hJ1 =>
      kcf_watch_tail_wp hmc_b.2 hl0 hwl_eq hw0.2 hsh.whead_len hsh.wtail_len htl0 hsh.wnext_len
        rfl J1 hst1.2 hJ1)
  rw [Blocks.get_here]
  have htl1_bd : ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        ks1.wtail[l1.toNat]?.getD 0xFFFFFFFF#32 ≠ w1) := by
    dsimp only [ks1, kittenWatchStep0]
    by_cases hl01 : l0.toNat = l1.toNat
    · rw [← hl01, List.getElem?_set_self (hsh.wtail_len.symm ▸ hl0), Option.getD_some]
      exact Or.inr ⟨hw0.2, kcf_w0_ne_w1 hcid hmc_b.2⟩
    · rw [List.getElem?_set_ne hl01]; exact htl1
  have hst_wt0 := kcf_st_r4 hm2 fun h => store_array (t := i32) w0 (by decide)
    (hsh.wtail_len.symm ▸ hl0) h
  refine kcf_wp_st32 hst_wt0 rfl rfl fun m3 hm3 => ?_
  have hst2 := kcf_st_r hm3 fun h => kcf_st_r h fun h =>
    store_array (t := i32) 0xFFFFFFFF#32 (by decide) hw1p0 h
  refine kcf_wp_st32 hst2 rfl rfl fun m4 hm4 =>
    head_wp_add rfl rfl <| kcf_wp_addr4 rfl <| head_wp_or rfl rfl <| ?_
  have hst3 := kcf_st_r hm4 fun h => kcf_st_r h fun h =>
    store_array (t := i32) (l0 ||| bf) (by decide) hw1p1 h
  refine ⟨hst3.1, ?_⟩
  refine wp_join0 (WatchMem E kPtr (kittenHdrWords stL) ks2.whead
      (kittenInterleave ks2.wnext ks2.wblit) stL.clSz ks1.wtail (kittenWatchRest E kPtr stL ⋆ R))
    (fun _ m5 hm5 => ?_) (fun J2 hJ2 =>
      kcf_watch_tail_wp hmc_b.2 hl1 hwl_eq1 hw1.2 hsh1.whead_len hsh1.wtail_len htl1_bd
        hsh1.wnext_len rfl J2 hst3.2 fun m5 hm5 => hJ2 m5 (by rw [hstep_eq]; exact hm5))
  rw [Blocks.get_here]
  have hst_wt1 := kcf_st_r4 hm5 fun h => store_array (t := i32) w1 (by decide)
    (hsh1.wtail_len.symm ▸ hl1) h
  refine kcf_wp_st32 hst_wt1 rfl rfl fun m6 hm6 => head_wp_jump rfl rfl <| hJ m6 ?_
  have hwt_eq : ks1.wtail.set l1.toNat w1 = ks2.wtail := by rw [hstep_eq]; rfl
  rw [kittenMem_eq_watch, sep_rassoc6]
  exact hwt_eq ▸ hm6

private theorem kcf_connect_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF stL : KittenState} {nkl : BitVec 32} {R : Mem 64 → Prop} {mTk : Mem 64}
    (hE : E.Valid) (hinvF : KittenInv E.cap P stF) (hmvF : stF.max_v = E.mv32)
    (hinvL : KittenInv E.cap P stL) (hmvL : stL.max_v = E.mv32)
    (hshL : stL.ShapesOk E) (hsyncL : KittenTrailSynced stL)
    (htlL : kittenTailEq E.cap ks stL) (hpresF : KittenAnaPreserved ks stF)
    (hnc_lt_max : stF.nc.toNat < E.maxCl) (hnc_lt_L : stF.nc.toNat < stL.nc.toNat)
    (hnkl_pos : 1 ≤ nkl.toNat)
    (hsz_L : kittenClauseSize stL stF.nc.toNat = nkl.toNat)
    (hlits_L : ∀ k < nkl.toNat,
      stL.arena[kittenClauseOff stL stF.nc.toNat + k]? = stL.kl[k]?)
    (hkl_lt : ∀ k < nkl.toNat, (stL.kl[k]?.getD 0#32).toNat < 2 * stL.nv.toNat)
    (hL_nv : stL.nv = stF.nv) (hL_lvl : stL.lvl = stF.lvl)
    (hL_nass : stL.nassump = stF.nassump) (hL_ass : stL.assump = stF.assump)
    (hL_inc : stL.incons = stF.incons) (hL_neq : stL.neq = stF.neq)
    (hL_wh : stL.whead = stF.whead) (hL_wn : stL.wnext = stF.wnext)
    (hL_wt : stL.wtail = stF.wtail)
    (hmTk : (kittenMem E kPtr stL ⋆ R) mTk)
    (hQ : ∀ cid ks' m', KittenInv E.cap P ks' → KittenTrailSynced ks' →
      kittenTailEq E.cap ks ks' → ks'.nv = ks.nv → ks'.lvl = ks.lvl →
      ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kcfConnectTailExpr E kPtr nkl stF.nc) mTk := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hclL := kittenInv_clauses_at hE hinvL hmvL
  have hnvL := hclL.nv_le
  dsimp only [kcfConnectTailExpr]
  refine wp_unroll_group fun JsC hJsC => ?_
  have hDoneC : ∀ (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → KittenTrailSynced ks' → kittenTailEq E.cap ks ks' →
      ks'.nv = ks.nv → ks'.lvl = ks.lvl → ks'.nassump = ks.nassump →
      ks'.assump = ks.assump → ks'.incons = ks.incons → ks'.neq = ks.neq →
      stF.nc.toNat < ks'.nc.toNat → (kittenMem E kPtr ks' ⋆ R) m' → JsC () m' :=
    fun ks' m' hi hs ht h1 h2 h3 h4 h5 h6 hnc hm' =>
      hJsC () m' (by
        rw [Blocks.get_here]
        exact hQ stF.nc ks' m' hi hs ht h1 h2 h3 h4 h5 h6 (Or.inr hnc) hm')
  refine kcf_jnz_eq (fun hnkl1 => ?_) (fun hnkl_ne1 => ?_)
  · dsimp only [Arg.val] at hnkl1
    have hsz1 : kittenClauseSize stL stF.nc.toNat = 1 := by rw [hsz_L, hnkl1]; rfl
    have hmLA := kittenMem_to_k2Analyze hmTk
    have h29_len : 29 < (kittenHdrWords stL).length := by
      rw [kittenHdrWords_length hshL.hdrTail_len]; decide
    have h29_L := kcf_hdr29_eq stL hshL.hdrTail_len
    let nu := stL.hdrTail[4]?.getD 0#32
    let stU := if nu.toNat < E.effV then
      { stL with hdrTail := stL.hdrTail.set 4 (nu + 1#32), units := stL.units.set nu.toNat stF.nc }
      else stL
    obtain ⟨hinvU, hsyncU, _, htlU, hnc_lt_U, hu_lvl, hu_nv, _, _, _, _, _,
      hu_nass, hu_ass, hu_inc, _, hu_nq, _⟩ :=
      k2a_add_unit_preserves hE hinvL hmvL hsyncL htlL hnc_lt_L hsz1
    have hld29 : loadVal mTk i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 29)) = some nu := by
      dsimp only [nu]; rw [← h29_L]; exact loadVal_array (by decide) h29_len hmLA
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| kcf_wp_ld32 hld29 rfl ?_
    dsimp only [Arg.val]; rw [k1_ptr_units_step kPtr hE]
    refine wp_unroll_group fun JsU hJsU => ?_
    have hDoneU : ∀ mU, (kittenMem E kPtr stU ⋆ R) mU → JsU () mU := fun mU hmU =>
      hJsU () mU (by
        rw [Blocks.get_here]
        exact hDoneC stU mU hinvU hsyncU htlU
          (hu_nv.trans (hL_nv.trans hpresF.nv)) (hu_lvl.trans (hL_lvl.trans hpresF.lvl))
          (hu_nass.trans (hL_nass.trans hpresF.nassump))
          (hu_ass.trans (hL_ass.trans hpresF.assump))
          (hu_inc.trans (hL_inc.trans hpresF.incons))
          (hu_nq.trans (hL_neq.trans hpresF.neq)) hnc_lt_U hmU)
    refine kcf_jnz_ult (fun hnu_lt' => ?_) (fun hnu_ge' => ?_)
    · have hnu_lt : nu.toNat < E.effV := hmv_nat ▸ hnu_lt'
      have hnu_len : nu.toNat < stL.units.length := hshL.units_len.symm ▸ hnu_lt
      have hst_un : storeOk mTk i32
          (kPtr + BitVec.ofNat 64 (4 * E.oUnits) + BitVec.ofNat 64 (i32.bytes * nu.toNat)) ∧
          K2AnalyzeMem E kPtr { stL with units := stL.units.set nu.toNat stF.nc } R
            (storeMem mTk i32 (kPtr + BitVec.ofNat 64 (4 * E.oUnits) +
              BitVec.ofNat 64 (i32.bytes * nu.toNat)) stF.nc) :=
        kcf_st_r4 hmLA fun h => kcf_st_r4 h fun h => kcf_st_r h fun h => kcf_st_r h fun h =>
          kcf_st_l h fun h => by
            rw [k2a_units_to_front] at h ⊢
            exact store_array (t := i32) stF.nc (by decide) hnu_len h
      refine kcf_wp_st32 hst_un rfl rfl fun m1 hm1 =>
        kcf_wp_addr4 rfl <| head_wp_add rfl rfl ?_
      have hst_hd := store_array (t := i32) (nu + 1#32) (by decide) h29_len hm1
      refine ⟨hst_hd.1, head_wp_jump rfl rfl <| hDoneU _ ?_⟩
      have hhdr_u := k2a_hdr_set_nunits stL (nu + 1#32) hshL.hdrTail_len
        (pk := (kittenHdrWords stL).set (116 / 4) (nu + 1#32)) rfl
      have hstU_eq : stU = { stL with
          hdrTail := stL.hdrTail.set 4 (nu + 1#32), units := stL.units.set nu.toNat stF.nc } :=
        k1a_ite_t hnu_lt
      refine k2Analyze_to_kittenMem ?_
      rw [hstU_eq]
      change (array (t := i32) kPtr
        (kittenHdrWords { stL with hdrTail := stL.hdrTail.set 4 (nu + 1#32) }) ⋆ _) _
      rw [← hhdr_u]; exact hst_hd.2
    · have hnu_ge : ¬ nu.toNat < E.effV := Nat.not_lt.mpr (hmv_nat ▸ hnu_ge')
      exact head_wp_jump rfl rfl <|
        hDoneU mTk (by dsimp only [stU]; rw [k1a_ite_f hnu_ge]; exact hmTk)
  · have hnkl_ge2 : 2 ≤ nkl.toNat :=
      Nat.lt_of_le_of_ne hnkl_pos fun h => hnkl_ne1 (BitVec.eq_of_toNat_eq h.symm)
    have h0_kl : 0 < stL.kl.length :=
      hshL.kl_len.symm ▸ Nat.lt_of_lt_of_le (by decide : 0 < 256) hev.1
    have h1_kl : 1 < stL.kl.length :=
      hshL.kl_len.symm ▸ Nat.lt_of_lt_of_le (by decide : 1 < 256) hev.1
    let l0 := stL.kl[0]'h0_kl; let l1 := stL.kl[1]'h1_kl
    have hl0_lt : l0.toNat < 2 * stL.nv.toNat := by
      have h := hkl_lt 0 hnkl_pos; rwa [← kcf_getD h0_kl] at h
    have hl1_lt : l1.toNat < 2 * stL.nv.toNat := by
      have h := hkl_lt 1 hnkl_ge2; rwa [← kcf_getD h1_kl] at h
    have hl0_eff : l0.toNat < 2 * E.effV := Nat.lt_of_lt_of_le hl0_lt (Nat.mul_le_mul_left 2 hnvL)
    have hl1_eff : l1.toNat < 2 * E.effV := Nat.lt_of_lt_of_le hl1_lt (Nat.mul_le_mul_left 2 hnvL)
    let bf : BitVec 32 := if nkl = 2#32 then 0x80000000#32 else 0#32
    have hbf_eq : (if ((stL.clSz[stF.nc.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = 2
        then 0x80000000#32 else 0#32) = bf := by
      have hsz_eq : ((stL.clSz[stF.nc.toNat]?.getD 0#32) &&& 0x3FFF#32).toNat = nkl.toNat := hsz_L
      rw [hsz_eq]; dsimp only [bf]
      by_cases h2 : nkl = 2#32
      · subst h2; rfl
      · have h2n : nkl.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
        simp [h2, h2n]
    have hw0 := k1_bv32_cid_w0 hnc_lt_max hmc_b.2
    have hw1 := k1_bv32_cid_w1 hnc_lt_max hmc_b.2
    have htl0 := k2a_watch_wtail_pre hE hinvF hmvF rfl hnc_lt_max hL_wt (hL_nv ▸ hl0_lt)
      (by rw [hw0.1]; exact Nat.le_refl _)
    have htl1_pre := k2a_watch_wtail_pre hE hinvF hmvF rfl hnc_lt_max hL_wt (hL_nv ▸ hl1_lt)
      (by rw [hw1.1]; exact Nat.le_succ _)
    have hlit0 : (stL.arena[kittenClauseOff stL stF.nc.toNat]?.getD 0#32).toNat = l0.toNat := by
      have h := hlits_L 0 hnkl_pos; rw [Nat.add_zero] at h; rw [h, ← kcf_getD h0_kl]
    have hlit1 :
        (stL.arena[kittenClauseOff stL stF.nc.toNat + 1]?.getD 0#32).toNat = l1.toNat := by
      rw [hlits_L 1 hnkl_ge2, ← kcf_getD h1_kl]
    have hwf := hclL.cl_wf stF.nc.toNat hnc_lt_L
    have hsz_le_ar : kittenClauseOff stL stF.nc.toNat + nkl.toNat ≤ stL.arena.length :=
      hshL.arena_len.symm ▸ hsz_L ▸ Nat.le_trans hwf.1 hclL.alen_le
    have hlit_mem : ∀ k (hk : k < nkl.toNat),
        (stL.arena[kittenClauseOff stL stF.nc.toNat + k]?.getD 0#32).toNat ∈
          kittenClauseLits stL stF.nc.toNat := fun k hk => by
      have har_lt : kittenClauseOff stL stF.nc.toNat + k < stL.arena.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hsz_le_ar
      unfold kittenClauseLits; rw [List.mem_map]
      refine ⟨stL.arena[kittenClauseOff stL stF.nc.toNat + k]'har_lt, ?_,
        congrArg BitVec.toNat (kcf_getD har_lt)⟩
      rw [List.mem_take_iff_getElem]
      refine ⟨k, ?_, by simp [List.getElem_drop]⟩
      rw [hsz_L, List.length_drop]
      exact Nat.lt_min.mpr ⟨hk, Nat.lt_sub_of_add_lt (by rw [Nat.add_comm]; exact har_lt)⟩
    have hl0_mem : l0.toNat ∈ kittenClauseLits stL stF.nc.toNat := by
      rw [← hlit0]; have h := hlit_mem 0 hnkl_pos; rwa [Nat.add_zero] at h
    have hl1_mem : l1.toNat ∈ kittenClauseLits stL stF.nc.toNat := hlit1 ▸ hlit_mem 1 hnkl_ge2
    have ⟨hinvW, hsyncW, _, htlW⟩ := k2a_watch_step_preserves_inv hE hinvF hinvL hmvL hsyncL htlL
      rfl hnc_lt_L hL_nv hL_wh hL_wn hL_wt hl0_lt hl1_lt (hsz_L.symm ▸ hnkl_ge2) hl0_mem hl1_mem
      hlit0 hlit1
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_lshr_imm (c := 1) rfl (by decide) <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <| head_wp_shl_imm (c := 1) rfl (by decide) <|
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
    dsimp only [Arg.val]
    rw [k1_ptr_whead kPtr hE, k1_ptr_wlink_step kPtr hE, k1_ptr_wtail_step kPtr hE]
    refine k1_wp_val_group (bf, ()) ?_ ?_
    · intro _; rw [Blocks.get_here]
      exact kcf_connect_watch_wp hE hshL hnc_lt_max (List.getElem?_eq_getElem h0_kl)
        (List.getElem?_eq_getElem h1_kl) hl0_eff hl1_eff hbf_eq htl0 htl1_pre hmTk fun m' hm' =>
        hDoneC (kittenWatchStep stL stF.nc l0 l1) m' hinvW hsyncW htlW
          (hL_nv.trans hpresF.nv) (hL_lvl.trans hpresF.lvl) (hL_nass.trans hpresF.nassump)
          (hL_ass.trans hpresF.assump) (hL_inc.trans hpresF.incons) (hL_neq.trans hpresF.neq)
          hnc_lt_L hm'
    · intro Jbf hJbf
      exact kcf_jnz_eq
        (fun h2 => head_wp_jump rfl (by
          have h2' : nkl = 2#32 := h2
          dsimp only [vals, Arg.val, bf]; rw [k1a_ite_t h2']; rfl) hJbf)
        (fun h2 => head_wp_jump rfl (by
          have h2' : nkl ≠ 2#32 := h2
          dsimp only [vals, Arg.val, bf]; rw [k1a_ite_f h2']; rfl) hJbf)

private theorem kcf_learn_ticks_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks stF : KittenState} {ar7 : List (BitVec 32)} {nana nkl nant enc_na : BitVec 32}
    {R : Mem 64 → Prop} {mOff : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hE : E.Valid) (hinvF : KittenInv E.cap P stF) (hmvF : stF.max_v = E.mv32)
    (hshF : stF.ShapesOk E) (hsyncF : KittenTrailSynced stF) (htlF : kittenTailEq E.cap ks stF)
    (hpresF : KittenAnaPreserved ks stF)
    (hnc_lt : stF.nc.toNat < E.maxCl) (hna_le : nana.toNat ≤ E.effV)
    (hnk_le : nkl.toNat ≤ E.effV) (hnkl_pos : 1 ≤ nkl.toNat)
    (hnant_le : stF.alen.toNat + nant.toNat ≤ E.acap)
    (hant_ok : ∀ j < nant.toNat,
      (stF.arena[stF.alen.toNat + j]?.getD 0#32).toNat < stF.nc.toNat)
    (hfit : stF.alen.toNat + nant.toNat + nkl.toNat ≤ E.acap)
    (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < stF.alen.toNat + nant.toNat, ar7[k]? = stF.arena[k]?)
    (har7_lits : ∀ k < nkl.toNat,
      ar7[stF.alen.toNat + nant.toNat + k]? = stF.kl[k]?)
    (hkl_lt : ∀ k < nkl.toNat, (stF.kl[k]?.getD 0#32).toNat < 2 * stF.nv.toNat)
    (hent : kittenSemEntails P ((stF.kl.take nkl.toNat).map BitVec.toNat))
    (henc_le : enc_na.toNat ≤ nant.toNat) (henc_16 : enc_na.toNat ≤ 0xFFFF)
    (hmOff : K2CfMem E kPtr
      { stF with arena := ar7, clOff := stF.clOff.set stF.nc.toNat (stF.alen + nant) } R mOff)
    (hQ : ∀ cid ks' m', KittenInv E.cap P ks' → KittenTrailSynced ks' →
      kittenTailEq E.cap ks ks' → ks'.nv = ks.nv → ks'.lvl = ks.lvl →
      ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kcfLearnTailExpr E kPtr nkl stF.nc (stF.alen + nant) enc_na) mOff := by
  have hcs_len : stF.nc.toNat < stF.clSz.length := hshF.clSz_len.symm ▸ hnc_lt
  let l_off := stF.alen + nant
  let szWord := nkl ||| 16384#32 ||| (enc_na <<< (16 : Nat))
  let stPre : KittenState :=
    { stF with
      arena := ar7, alen := l_off + nkl, clOff := stF.clOff.set stF.nc.toNat l_off,
      clSz := stF.clSz.set stF.nc.toNat szWord, nc := stF.nc + 1#32 }
  have hshPre : stPre.ShapesOk E :=
    { hshF with
      clOff_len := by simp [stPre, hshF.clOff_len]
      clSz_len := by simp [stPre, hshF.clSz_len]
      arena_len := har7_len }
  have hkh_len : (kittenHdrWords stF).length = 32 := kittenHdrWords_length hshF.hdrTail_len
  have h13_len : 13 < (kittenHdrWords stF).length := hkh_len.symm ▸ by decide
  have h1_len : 1 < ((kittenHdrWords stF).set 13 (l_off + nkl)).length := by
    rw [List.length_set, hkh_len]; decide
  have hst_cs := kcf_st_r4 hmOff fun h => kcf_st_r4 h fun h => kcf_st_r h fun h =>
    kcf_st_r h fun h => store_array (t := i32) szWord (by decide) hcs_len h
  dsimp only [kcfLearnTailExpr]
  refine kcf_wp_addr4 rfl <| head_wp_or rfl rfl <| head_wp_shl_imm rfl rfl <| head_wp_or rfl rfl <|
    ⟨hst_cs.1, ?_⟩
  have hst_al := store_array (t := i32) (l_off + nkl) (by decide) h13_len hst_cs.2
  refine kcf_wp_addr4 rfl <| head_wp_add rfl rfl <| ⟨hst_al.1, ?_⟩
  have hst_nc := store_array (t := i32) (stF.nc + 1#32) (by decide) h1_len hst_al.2
  refine kcf_wp_addr4 rfl <| head_wp_add rfl rfl <| ⟨hst_nc.1, head_wp_call rfl <|
    hAddTicks (kPtr, 1#64, ()) _ _ _ ⟨E, stPre, R, hE, hshPre, ?_, fun tk' mTk hmTk => ?_⟩⟩
  · refine k2Analyze_to_kittenMem (k2Cf_to_k2Analyze ?_)
    change (array (t := i32) kPtr (kittenHdrWords stPre) ⋆ _) _
    rw [show kittenHdrWords stPre =
      ((kittenHdrWords stF).set (52 / 4) (l_off + nkl)).set (4 / 4) (stF.nc + 1#32) from rfl]
    exact hst_nc.2
  · let stL := { stPre with ticks := tk' }
    obtain ⟨hinvL, hsyncL, hshL, htlL, hnc_lt_L, hsz_L⟩ :=
      kcf_learn_clause_preserves (tk' := tk') hE hinvF hmvF hsyncF htlF hnc_lt hna_le hnk_le
        hnkl_pos hnant_le hant_ok hfit har7_len har7_old har7_lits hkl_lt hent henc_le henc_16
    have hac := kittenSub_acap_bounds hE
    have hlits_L : ∀ k < nkl.toNat,
        stL.arena[kittenClauseOff stL stF.nc.toNat + k]? = stL.kl[k]? := fun k hk => by
      have hoff : kittenClauseOff stL stF.nc.toNat = stF.alen.toNat + nant.toNat := by
        dsimp only [kittenClauseOff, stL, stPre, l_off]
        rw [List.getElem?_set_self (hshF.clOff_len.symm ▸ hnc_lt), Option.getD_some,
          BitVec.toNat_add,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hnant_le hac.2) (by decide))]
      rw [hoff]; exact har7_lits k hk
    exact kcf_connect_wp hE hinvF hmvF hinvL hmvF hshL hsyncL htlL hpresF hnc_lt hnc_lt_L
      hnkl_pos hsz_L hlits_L hkl_lt rfl rfl rfl rfl rfl rfl rfl rfl rfl hmTk hQ

@[reducible, expose] public noncomputable def kcfCopyKlExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl base32 : BitVec 32) (cont : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js_cp =>
      Blocks.cons
        (fun p_108 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_108.fst, Arg.var nkl, ()) } fun p_109 =>
          Expr.jnz (Arg.var p_109.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var base32, Arg.var p_108.fst, ()) } fun p_1 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_1.fst, ()) }
              fun p_2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_3.fst, ()) }
              fun p_4 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_108.fst, ()) }
              fun p_5 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p_6.fst, ()) }
              fun p_7 =>
            Expr.load i32 (Arg.var p_7.fst) fun ld =>
            Expr.store (Arg.var (t := i32) ld) (Arg.var p_4.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_108.fst, Arg.imm 1, ()) } fun p_8 =>
              Expr.jump Js_cp.fst (Arg.var p_8.fst, ())))
            cont)
        Blocks.nil)
    fun Js_cp => Expr.jump Js_cp.fst (Arg.imm 0, ())

private theorem kcf_copy_kl_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {kl ar : List (BitVec 32)}
    {nkl alen nant : BitVec 32} {cont : Expr Val Cont [i32]} {Rest : Mem 64 → Prop}
    {m0 : Mem 64}
    (hev : E.effV ≤ 8192) (hac : E.acap ≤ dimacsBound)
    (har_len : ar.length = E.acap) (hkl_len : kl.length = E.effV)
    (hnk_le : nkl.toNat ≤ E.effV) (hfit : alen.toNat + nant.toNat + nkl.toNat ≤ E.acap)
    (hm0 : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆ Rest)) m0)
    (hcont : ∀ ar7 m7, ar7.length = E.acap →
      (∀ k < alen.toNat + nant.toNat, ar7[k]? = ar[k]?) →
      (∀ k < nkl.toNat, ar7[alen.toNat + nant.toNat + k]? = kl[k]?) →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar7 ⋆ Rest)) m7 →
      wp Γ Q X cont m7) :
    wp Γ Q X (kcfCopyKlExpr E kPtr nkl (alen + nant) cont) m0 := by
  let base := alen.toNat + nant.toNat
  dsimp only [kcfCopyKlExpr]
  refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun p => nkl.toNat - p.1.toNat)
    (fun p m7 => p.1.toNat ≤ nkl.toNat ∧ p.2.length = E.acap ∧
      (∀ k < base, p.2[k]? = ar[k]?) ∧ (∀ k < p.1.toNat, p.2[base + k]? = kl[k]?) ∧
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) p.2 ⋆ Rest)) m7)
    (fun _ hL7 => head_wp_jump rfl rfl <| hL7 (0#32, ar) m0
      ⟨Nat.zero_le _, har_len, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩) ?_
  rintro L7 ⟨i7, ar7⟩ m7 ⟨hi7_le, har7_len, har7_old, har7_lits, hm7⟩ ih7
  rw [Blocks.get_here]
  refine kcf_jnz_ult (fun hi7_lt => ?_) (fun hi7_ge =>
    hcont ar7 m7 har7_len har7_old (Nat.le_antisymm hi7_le hi7_ge ▸ har7_lits) hm7)
  have hi7_kl : i7.toNat < kl.length := hkl_len.symm ▸ Nat.lt_of_lt_of_le hi7_lt hnk_le
  have hbi_ac : base + i7.toNat < E.acap := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi7_lt _) hfit
  have hbase_lt : base < 2 ^ 32 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hfit) hac) (by decide : dimacsBound < 2 ^ 32)
  have hoff_i : (alen + nant + i7).toNat = base + i7.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt hbase_lt,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_lt_of_le hbi_ac hac) (by decide))]
  have hbi_ar : base + i7.toNat < ar7.length := har7_len.symm ▸ hbi_ac
  have hi7_1 : (i7 + 1#32).toNat = i7.toNat + 1 :=
    kcf_add1_32 hi7_lt (Nat.lt_of_le_of_lt (Nat.le_trans hnk_le hev) (by decide))
  have hld_kl := loadVal_array (by decide) hi7_kl hm7
  have hst_ar := kcf_st_r hm7 fun h => store_array (t := i32) (kl[i7.toNat]'hi7_kl) (by decide)
    hbi_ar h
  refine head_wp_add rfl rfl <| kcf_wp_addr4 hoff_i <| kcf_wp_ld32 hld_kl rfl <|
    ⟨hst_ar.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih7 (i7 + 1#32, ar7.set (base + i7.toNat) (kl[i7.toNat]'hi7_kl)) _
        (hi7_1 ▸ Nat.sub_lt_sub_left hi7_lt (Nat.lt_succ_self _))
        ⟨hi7_1 ▸ hi7_lt, by rw [List.length_set, har7_len], ?_, ?_, hst_ar.2⟩⟩
  · intro k hk
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)))]
    exact har7_old k hk
  · intro k hk
    rw [hi7_1] at hk
    by_cases hki : k = i7.toNat
    · subst hki; rw [List.getElem?_set_self hbi_ar, List.getElem?_eq_getElem hi7_kl]
    · rw [List.getElem?_set_ne fun h => hki (Nat.add_left_cancel h).symm]
      exact har7_lits k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)

private theorem kcf_swap_kl_arena (A0 A1 A2 A3 A4 A5 KL A7 A8 A9 A10 AR REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (KL ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (AR ⋆ REST)))))))))))) =
    (KL ⋆ (AR ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ REST)))))))))))) := by
  rw [sep_pull5 (A0 := A1) (X := KL), sep_lcomm (A := A0) (B := KL),
    sep_pull5 (A0 := A5) (X := AR), sep_pull5 (A0 := A0) (X := AR)]

private theorem kcf_swap_cloff (A0 A1 A2 A3 A4 A5 A6 A7 A8 CO REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (CO ⋆ REST)))))))))) =
    (CO ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ REST)))))))))) := by
  rw [sep_pull4 (A0 := A5) (X := CO), sep_pull5 (A0 := A0) (X := CO)]

@[reducible, expose] public noncomputable def kcfClOffEncExpr (E : KittenSub) (kPtr : BitVec 64)
    (nkl nc nant off32 : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nc, ()) } fun p_1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_2.fst, ()) } fun p_3 =>
  Expr.store (Arg.var (t := i32) off32) (Arg.var p_3.fst)
    (Expr.group (sig := [[i32]])
      (fun _Js_enc =>
        Blocks.cons (fun p_e => kcfLearnTailExpr E kPtr nkl nc off32 p_e.fst) Blocks.nil)
      fun Js_enc =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
            args := (Arg.var nant, Arg.imm 65535, ()) } fun p_4 =>
        Expr.jnz (Arg.var p_4.fst)
          (Expr.jump Js_enc.fst (Arg.imm 65535, ()))
          (Expr.jump Js_enc.fst (Arg.var nant, ())))

private theorem kcf_cloff_enc_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {clOff0 : List (BitVec 32)}
    {nkl nc alen nant : BitVec 32} {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hco_len : nc.toNat < clOff0.length)
    (hm0 : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff0 ⋆ Rest) m0)
    (hCont : ∀ (enc_na : BitVec 32) mOff, enc_na.toNat ≤ nant.toNat → enc_na.toNat ≤ 0xFFFF →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (clOff0.set nc.toNat (alen + nant)) ⋆ Rest) mOff →
      wp Γ Q X (kcfLearnTailExpr E kPtr nkl nc (alen + nant) enc_na) mOff) :
    wp Γ Q X (kcfClOffEncExpr E kPtr nkl nc nant (alen + nant)) m0 := by
  dsimp only [kcfClOffEncExpr]
  refine kcf_wp_st32 (store_array (t := i32) (alen + nant) (by decide) hco_len hm0) rfl rfl
    fun mOff hmOff => wp_unroll_group fun Js_e hJs_e =>
      kcf_jnz_ugt
        (fun hgt => head_wp_jump rfl rfl <| hJs_e (65535#32, ()) mOff (by
          rw [Blocks.get_here]; exact hCont 65535#32 mOff (Nat.le_of_lt hgt) (by decide) hmOff))
        (fun hle => head_wp_jump rfl rfl <| hJs_e (nant, ()) mOff (by
          rw [Blocks.get_here]; exact hCont nant mOff (Nat.le_refl _) hle hmOff))

@[reducible, expose] public noncomputable def kcfCleanupLearnExpr (E : KittenSub) (kPtr : BitVec 64)
    (nana nkl nant nc alen acap : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]])
    (fun Js =>
      Blocks.cons
        (fun p_99 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_99.fst, Arg.var nana, ()) } fun p_100 =>
          Expr.jnz (Arg.var p_100.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_99.fst, ()) }
              fun p_1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_2.fst, ()) }
              fun p_3 =>
            Expr.load i32 (Arg.var p_3.fst) fun ld_v =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_v, ()) }
              fun p_4 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                  Arg.var p_5.fst, ()) } fun p_6 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_99.fst, ()) }
              fun p_7a =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_7a.fst, Arg.imm 4, ()) } fun p_7b =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_7b.fst, ()) }
              fun p_7c =>
            Expr.load i32 (Arg.var p_7c.fst) fun ld_v2 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_v2, ()) }
              fun p_7 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                  Arg.var p_8.fst, ()) } fun p_9 =>
            Expr.load i32 (Arg.var p_9.fst) fun ld_f =>
            Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 2, ()) } fun p_10 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_f, Arg.var p_10.fst, ()) } fun p_11 =>
            Expr.store (Arg.var (t := i32) p_11.fst) (Arg.var p_6.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_99.fst, Arg.imm 1, ()) } fun p_12 =>
              Expr.jump Js.fst (Arg.var p_12.fst, ())))
            (Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var nant, Arg.imm 0, ()) } fun p_101 =>
            Expr.jnz (Arg.var p_101.fst)
              (Expr.ret (Arg.imm 4294967295, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var nant, Arg.imm 1, ()) } fun p_102 =>
              Expr.jnz (Arg.var p_102.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var alen, ()) }
                  fun p_1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                      Arg.var p_2.fst, ()) } fun p_3 =>
                Expr.load i32 (Arg.var p_3.fst) fun ld =>
                Expr.ret (Arg.var ld, ()))
                (Expr.group (sig := [[]])
                  (fun _Js =>
                    Blocks.cons
                      (fun _ =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var alen, ()) }
                          fun p_1 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                              Arg.var p_2.fst, ()) } fun p_3 =>
                        Expr.load i32 (Arg.var p_3.fst) fun ld =>
                        Expr.ret (Arg.var ld, ()))
                      Blocks.nil)
                  fun Js_fb =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
                        args := (Arg.var nc, Arg.var E.mc32, ()) } fun p_103 =>
                    Expr.jnz (Arg.var p_103.fst)
                      (Expr.jump Js_fb.fst ())
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var alen, Arg.var nant, ()) } fun p_104 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_104.fst, Arg.var nkl, ()) } fun p_105 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                          args := (Arg.var p_105.fst, Arg.var acap, ()) } fun p_106 =>
                      Expr.jnz (Arg.var p_106.fst)
                        (Expr.jump Js_fb.fst ())
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var alen, Arg.var nant, ()) } fun p_107 =>
                        kcfCopyKlExpr E kPtr nkl p_107.fst
                          (kcfClOffEncExpr E kPtr nkl nc nant p_107.fst)))))))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem kcf_cleanup_learn_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fls ana kl ar : List (BitVec 32)} {nana nkl nant : BitVec 32}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) (har_len : ar.length = E.acap)
    (hna_le : nana.toNat ≤ E.effV) (hnk_le : nkl.toNat ≤ E.effV) (hnk_pos : 1 ≤ nkl.toNat)
    (hfl_len : fls.length = E.effV) (hana_len : ana.length = E.effV) (hkl_len : kl.length = E.effV)
    (hseen : ∀ w < ks.nv.toNat, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      ∃ i < nana.toNat, (ana[i]?.getD 0#32).toNat = w)
    (hana_lt : ∀ i < nana.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hfl_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?)
    (hnant_le : ks.alen.toNat + nant.toNat ≤ E.acap)
    (hant_ok : ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (hkl_lt : ∀ k < nkl.toNat, (kl[k]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hent : 0 < nant.toNat → kittenSemEntails P ((kl.take nkl.toNat).map BitVec.toNat))
    (hm0 : K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m0)
    (hQ : ∀ cid ks' m', KittenInv E.cap P ks' → KittenTrailSynced ks' →
      kittenTailEq E.cap ks ks' → ks'.nv = ks.nv → ks'.lvl = ks.lvl →
      ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      ks'.incons = ks.incons → ks'.neq = ks.neq →
      (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks'.nc.toNat) →
      (kittenMem E kPtr ks' ⋆ R) m' → Q (cid, ()) m') :
    wp Γ Q X (kcfCleanupLearnExpr E kPtr nana nkl nant ks.nc ks.alen ks.acap) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hmc32 := kittenSub_mc32_toNat hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hca_eq : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hac.2 (by decide : dimacsBound < 2 ^ 32))]
  let stMid : KittenState :=
    { ks with flags := fls, ana := ana, kl := kl, arena := ar, nana := nana }
  dsimp only [kcfCleanupLearnExpr]
  refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
    (fun p => nana.toNat - p.1.toNat)
    (fun p m => p.1.toNat ≤ nana.toNat ∧ p.2.length = E.effV ∧
      (∀ v < ks.nv.toNat, (∃ j < p.1.toNat, (ana[j]?.getD 0#32).toNat = v) →
        (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
      (∀ v < ks.nv.toNat, (fls[v]?.getD 0#32 &&& 2#32) = 0#32 →
        (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
      (∀ v, ks.nv.toNat ≤ v → v < E.effV → p.2[v]? = fls[v]?) ∧
      K2CfMem E kPtr { ks with flags := p.2, ana := ana, kl := kl, arena := ar } R m)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#32, fls) m0
      ⟨Nat.zero_le _, hfl_len, fun _ _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _),
       fun _ _ h0 => h0, fun _ _ _ => rfl, hm0⟩) ?_
  rintro L ⟨ai, fls_i⟩ m_i ⟨hai_le, hfl_i_len, hdone_i, horig_i, htl_i, hm_i⟩ ih
  rw [Blocks.get_here]
  refine kcf_jnz_ult (fun hai_lt => ?_) (fun hai_ge => ?_)
  · have hai_ana : ai.toNat < ana.length := hana_len.symm ▸ Nat.lt_of_lt_of_le hai_lt hna_le
    have hav_lt : (ana[ai.toNat]?.getD 0#32).toNat < ks.nv.toNat := hana_lt ai.toNat hai_lt
    have hav_fl : (ana[ai.toNat]'hai_ana).toNat < fls_i.length :=
      hfl_i_len.symm ▸ Nat.lt_of_lt_of_le (kcf_getD hai_ana ▸ hav_lt) hnv
    have hai1 : (ai + 1#32).toNat = ai.toNat + 1 :=
      kcf_add1_32 hai_lt (Nat.lt_of_le_of_lt (Nat.le_trans hna_le hev.2.1) (by decide))
    have hld_ana : loadVal m_i i32
        (kPtr + BitVec.ofNat 64 (4 * E.oAna) + BitVec.ofNat 64 (i32.bytes * ai.toNat)) =
        some (ana[ai.toNat]'hai_ana) :=
      kcf_ld_r4 hm_i fun h => kcf_ld_r h fun h => loadVal_array (by decide) hai_ana h
    have hld_fl : loadVal m_i i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) +
        BitVec.ofNat 64 (i32.bytes * (ana[ai.toNat]'hai_ana).toNat)) =
        some (fls_i[(ana[ai.toNat]'hai_ana).toNat]'hav_fl) :=
      kcf_ld_r4 hm_i fun h => loadVal_array (by decide) hav_fl h
    have hst_fl := kcf_st_r4 hm_i fun h => store_array (t := i32)
      ((fls_i[(ana[ai.toNat]'hai_ana).toNat]'hav_fl) &&& ~~~2#32) (by decide) hav_fl h
    refine kcf_wp_ld32 hld_ana rfl <| kcf_wp_addr4 rfl <| kcf_wp_ld32 hld_ana rfl <|
      kcf_wp_ld32 hld_fl rfl <| head_wp_not_bits rfl <| head_wp_and rfl rfl <|
      ⟨hst_fl.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ?_⟩
    have hcf := k2a_clear_flags_step_inv (stB := stMid) hfl_i_len hnv hai_lt hav_lt hai1
      hdone_i horig_i htl_i
    have hset_eq : fls_i.set (ana[ai.toNat]'hai_ana).toNat
        ((fls_i[(ana[ai.toNat]'hai_ana).toNat]'hav_fl) &&& ~~~2#32) =
        fls_i.set (ana[ai.toNat]?.getD 0#32).toNat
          (fls_i[(ana[ai.toNat]?.getD 0#32).toNat]?.getD 0#32 &&& ~~~2#32) := by
      rw [kcf_getD hav_fl, kcf_getD hai_ana]
    exact ih (ai + 1#32, _) _ (hai1 ▸ Nat.sub_lt_sub_left hai_lt (Nat.lt_succ_self _))
      ⟨hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2, hset_eq ▸ hst_fl.2⟩
  · have hai_eq : ai.toNat = nana.toNat := Nat.le_antisymm hai_le hai_ge
    rw [hai_eq] at hdone_i
    let stF : KittenState := { ks with flags := fls_i, ana := ana, kl := kl, arena := ar }
    have hfl_clean : ∀ v < stF.nv.toNat, (stF.flags[v]?.getD 0#32 &&& 2#32) = 0#32 := fun v hv => by
      by_cases hnz : (fls[v]?.getD 0#32 &&& 2#32) = 0#32
      · exact horig_i v hv hnz
      · exact hdone_i v hv (hseen v hv hnz)
    have hshF : stF.ShapesOk E :=
      { hsh with
        flags_len := hfl_i_len, ana_len := hana_len, kl_len := hkl_len, arena_len := har_len }
    have hpresF : KittenAnaPreserved ks stF := kittenAnaPreserved_frame_ar ks har_old
    have ⟨hinvF, hsyncF⟩ := k1a_inv_of_ana_clean hE hinv hmv hsync hshF hpresF hcl.alen_le
      hcl.nkl_le hcl.nana_le hfl_clean hcl.nunits_le hcl.units_ok hcl.fail_cid_ok
    have htlF : kittenTailEq E.cap ks stF := ⟨rfl, rfl, fun w hw1 hw2 => by
      have hwe : w < E.effV := by rw [hmv, kittenSub_mv32_toNat hE] at hw2; exact hw2
      exact ⟨rfl, rfl, (htl_i w hw1 hwe).trans (hfl_tail w hw1 hwe),
        rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hmF_kit : (kittenMem E kPtr stF ⋆ R) m_i :=
      k2Analyze_to_kittenMem (k2Cf_to_k2Analyze hm_i)
    refine kcf_jnz_eq (fun _ => head_wp_ret rfl <| hQ 0xFFFFFFFF#32 stF m_i hinvF hsyncF htlF
      htlF.1 hpresF.lvl hpresF.nassump hpresF.assump hpresF.incons hpresF.neq (Or.inl rfl)
      hmF_kit) fun hnant_ne0 => ?_
    have hnant_pos : 0 < nant.toNat :=
      Nat.pos_of_ne_zero fun hz => hnant_ne0 (BitVec.eq_of_toNat_eq hz)
    have hal_ar : ks.alen.toNat < ar.length :=
      har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hnant_pos) hnant_le
    have hld_ar0 : loadVal m_i i32
        (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * ks.alen.toNat)) =
        some (ar[ks.alen.toNat]'hal_ar) :=
      kcf_ld_r4 hm_i fun h => kcf_ld_r4 h fun h => kcf_ld_r h fun h => kcf_ld_r h fun h =>
        kcf_ld_r h fun h => loadVal_array (by decide) hal_ar h
    have hret_ar0 : wp Γ Q X (.let_ ⟨.zext 32 64, (.var ks.alen, ())⟩ fun p_1 =>
        .let_ ⟨.mul i64, (.var p_1.1, .imm 4, ())⟩ fun p_2 =>
        .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), .var p_2.1, ())⟩ fun p_3 =>
        .load i32 (.var p_3.1) fun ld => .ret (.var ld, ())) m_i :=
      kcf_wp_ld32 hld_ar0 rfl <| head_wp_ret rfl <|
        hQ _ stF m_i hinvF hsyncF htlF htlF.1 hpresF.lvl hpresF.nassump hpresF.assump
          hpresF.incons hpresF.neq (Or.inr (kcf_getD hal_ar ▸ hant_ok 0 hnant_pos)) hmF_kit
    refine kcf_jnz_eq (fun _ => hret_ar0) fun _ => wp_unroll_group fun Js_fb hJs_fb => ?_
    have hfb : Js_fb () m_i := hJs_fb () m_i (by rw [Blocks.get_here]; exact hret_ar0)
    refine kcf_jnz_uge (fun _ => head_wp_jump rfl rfl hfb) fun hnc_lt' => ?_
    have hnc_lt : stF.nc.toNat < E.maxCl := hmc32 ▸ hnc_lt'
    refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      kcf_jnz_ugt (fun _ => head_wp_jump rfl rfl hfb) fun hfit' => ?_
    have hadd : (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt
        (Nat.lt_trans (Nat.lt_of_le_of_lt hnant_le hac.2) (by decide : dimacsBound < 2 ^ 32))]
    have hadd2 : ((ks.alen + nant) + nkl).toNat = ks.alen.toNat + nant.toNat + nkl.toNat := by
      have hsum : ks.alen.toNat + nant.toNat + nkl.toNat < 2 ^ 32 :=
        Nat.lt_trans (Nat.add_lt_add_of_lt_of_le (Nat.lt_of_le_of_lt hnant_le hac.2)
          (Nat.le_trans hnk_le hev.2.1)) (by decide : dimacsBound + 8192 < 2 ^ 32)
      rw [BitVec.toNat_add, hadd, Nat.mod_eq_of_lt hsum]
    have hfit : ks.alen.toNat + nant.toNat + nkl.toNat ≤ E.acap := by
      dsimp only [Arg.val] at hfit'; rw [hadd2, hca_eq] at hfit'; exact hfit'
    refine head_wp_add rfl rfl ?_
    unfold K2CfMem at hm_i; rw [kcf_swap_kl_arena] at hm_i
    refine kcf_copy_kl_loop_wp hev.2.1 (Nat.le_of_lt hac.2) har_len hkl_len hnk_le hfit hm_i
      fun ar7 m7 har7_len har7_old har7_lits hm7' => ?_
    rw [← kcf_swap_kl_arena, kcf_swap_cloff] at hm7'
    refine kcf_cloff_enc_wp (hsh.clOff_len.symm ▸ hnc_lt) hm7'
      fun enc_na mOff henc_le henc_16 hmOff => ?_
    rw [← kcf_swap_cloff] at hmOff
    exact kcf_learn_ticks_wp (ks := ks) (stF := stF) hAddTicks hE hinvF hmv hshF hsyncF htlF
      hpresF hnc_lt hna_le hnk_le hnk_pos hnant_le hant_ok hfit har7_len har7_old har7_lits
      hkl_lt (hent hnant_pos) henc_le henc_16 hmOff hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
