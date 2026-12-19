/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# FrameCalc WP Proofs: 3-Lit, N-ary, & Top-Level Tseitin (`Cpc.CheckCore.Proofs.Rules.Helpers1b`)

Proves `<= std3` (`set_option framecalc.check true`) FrameCalc WP soundness for functions 8–10 of
`Cpc.CheckCore.Src.Rules`:
8. `cpc_check_tseitin_3lit_wp` (`cpcCheckTseitin3LitSpec`)
9. `cpc_check_tseitin_nary_wp` (`cpcCheckTseitinNarySpec`)
10. `cpc_check_tseitin_wp` (`cpcCheckTseitinSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, Framing, `RawDagCtx`, & `BitVec` Helpers -/

private instance : LawfulBEq ArityCode where
  eq_of_beq h := (ArityCode.beq_iff _ _).mp h
  rfl := (ArityCode.beq_iff _ _).mpr rfl

private instance : LawfulBEq SmtSort where
  eq_of_beq {_ _} h := eq_of_beq h
  rfl {a} := beq_self_eq_true a

private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)

private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_succ' b a ▸ Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one

private theorem forall_lt_succ {P : Nat → Prop} {i : Nat}
    (hprev : ∀ k < i, P k) (hcur : P i) : ∀ k < i + 1, P k := fun k hk =>
  if hki : k = i then hki ▸ hcur else hprev k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)

private theorem sep_cert_front {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ (A ⋆ (C ⋆ D))) m := by
  rw [sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_dag_front {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m := by
  rw [sep_assoc] at h; exact h

private theorem nat_eq_or_succ_le {a n : Nat} (h : a ≤ n) : n = a ∨ a + 1 ≤ n :=
  (Nat.eq_or_lt_of_le h).imp Eq.symm id

private theorem nat_mem4 {a n : Nat} (hlo : a ≤ n) (hhi : n ≤ a + 3) :
    n = a ∨ n = a + 1 ∨ n = a + 2 ∨ n = a + 3 := by
  rcases nat_eq_or_succ_le hlo with rfl | h1
  · exact Or.inl rfl
  · rcases nat_eq_or_succ_le h1 with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · rcases nat_eq_or_succ_le h2 with rfl | h3
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_antisymm hhi h3)))

private theorem nat_mem6 {a n : Nat} (hlo : a ≤ n) (hhi : n ≤ a + 5) :
    n = a ∨ n = a + 1 ∨ n = a + 2 ∨ n = a + 3 ∨ n = a + 4 ∨ n = a + 5 := by
  rcases nat_eq_or_succ_le hlo with rfl | h1
  · exact Or.inl rfl
  · rcases nat_eq_or_succ_le h1 with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · rcases nat_mem4 h2 hhi with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem pool_idx_lt {a j n sz : Nat} (hle : a + n ≤ sz) (hj : j < n) : a + j < sz :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj a) hle

private theorem pool_idx0_lt {a n sz : Nat} (hle : a + n ≤ sz) (hpos : 0 < n) : a < sz :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hle

private theorem pool_child0_lt {pool : Array UInt32} {a0 len parent tot : Nat}
    (hle : a0 + len ≤ pool.size) (hpos : 0 < len) (hpar : parent < tot)
    (hch : ∀ j < len, ∀ hj : a0 + j < pool.size, (pool[a0 + j]'hj).toNat < parent) :
    (pool[a0]'(pool_idx0_lt hle hpos)).toNat < tot :=
  Nat.lt_trans (hch 0 hpos (pool_idx0_lt hle hpos)) hpar

private theorem pool_child_lt {pool : Array UInt32} {a0 len j parent tot : Nat}
    (hle : a0 + len ≤ pool.size) (hj : j < len) (hpar : parent < tot)
    (hch : ∀ i < len, ∀ hi : a0 + i < pool.size, (pool[a0 + i]'hi).toNat < parent) :
    (pool[a0 + j]'(pool_idx_lt hle hj)).toNat < tot :=
  Nat.lt_trans (hch j hj (pool_idx_lt hle hj)) hpar

private theorem sw64_add_u32_eq {rawA k : BitVec 32} {a : UInt32} (ha : rawA = a.toBitVec) :
    (BitVec.setWidth 64 rawA + BitVec.setWidth 64 k).toNat = a.toNat + k.toNat := by
  rw [cpc_bv64_sw_add_toNat, ha]; rfl

private theorem sw64_add_imm_eq {rawA : BitVec 32} {a : UInt32} (c : Nat)
    (ha : rawA = a.toBitVec) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 rawA + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hsum : a.toBitVec.toNat + c < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a.toBitVec.isLt hc) (by decide)
  rw [ha, BitVec.toNat_add, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hsum]; rfl

private theorem sw64_add1_add_u32_eq {rawA k : BitVec 32} {a : UInt32} (ha : rawA = a.toBitVec) :
    ((BitVec.setWidth 64 rawA + 1#64) + BitVec.setWidth 64 k).toNat = a.toNat + 1 + k.toNat := by
  have hsum : a.toNat + 1 + k.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right a.toBitVec.isLt 1) k.isLt) (by decide)
  rw [BitVec.toNat_add, sw64_add_imm_eq 1 ha (by decide), bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt hsum]

private theorem u32_eq_add1_of_sw64 {rawA rawB : BitVec 32} {a b : UInt32}
    (ha : rawA = a.toBitVec) (hb : rawB = b.toBitVec)
    (h : BitVec.setWidth 64 rawA = BitVec.setWidth 64 rawB + 1#64) :
    a.toNat = b.toNat + 1 := by
  have htn := congrArg BitVec.toNat h
  rw [ha, bv32_setWidth64_toNat, sw64_add_imm_eq 1 hb (by decide)] at htn; exact htn

private theorem raw_op_ar_iff {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (∀ (opC : UInt16) (arC : ArityCode),
      raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) ↔
        (nr.ar = arC ∧ nr.op = opC)) ∧
    (∀ (wantOp : BitVec 32), wantOp.toNat < 2 ^ 16 →
      ((raw.op_ar &&& 0xFFFF#32) = wantOp ↔ nr.op = UInt16.ofNat wantOp.toNat)) ∧
    (((raw.op_ar >>> 16) = 2#32 ↔ nr.ar = .inline2) ∧
     ((raw.op_ar >>> 16) = 3#32 ↔ nr.ar = .pooled)) := by
  rcases cpc_raw_op_ar_decode hop har with ⟨hexact, hopIff, harIff⟩
  refine ⟨hexact, fun wantOp hwLt => ?_, harIff .inline2, harIff .pooled⟩
  simpa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hwLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] using hopIff (UInt16.ofNat wantOp.toNat)

private theorem if_bool_eq_zero64_ne {b : Bool}
    (h : (if b then 1#64 else 0#64) ≠ 0#64) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem stepOp_of_opc_eq {opc : BitVec 32} {code : Nat} {op : StepOp}
    (heq : opc = BitVec.ofNat 32 code)
    (hdec : StepOp.ofUInt16? (UInt16.ofNat code) = some op)
    (hlt : code < 2 ^ 32) :
    StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op := by
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hdec

private theorem u16_opc_beq_iff {opc : BitVec 32} {code : UInt16}
    (hopc16 : opc.toNat < 2 ^ 16) :
    (UInt16.ofNat opc.toNat == code) = (opc == BitVec.ofNat 32 code.toNat) := by
  have hcLt : code.toNat < 2 ^ 32 := Nat.lt_trans code.toBitVec.isLt (by decide)
  by_cases h : opc.toNat = code.toNat
  · have h1 : UInt16.ofNat opc.toNat = code :=
      UInt16.toNat_inj.mp (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, h])
    have h2 : opc = BitVec.ofNat 32 code.toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt, h])
    rw [h1, h2]; simp
  · have h1 : UInt16.ofNat opc.toNat ≠ code := fun he =>
      h (by have := congrArg UInt16.toNat he
            rwa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16] at this)
    have h2 : opc ≠ BitVec.ofNat 32 code.toNat := fun he =>
      h (by have := congrArg BitVec.toNat he
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt] at this)
    rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]

/-! ## 2. `O(1)` FrameCalc Node-Load, Ternary, & Call Steppers -/

private theorem wp_ret_join1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hentry : ∀ JT : Cont [i64], (∀ r : BitVec 64, Q (r, ()) m → JT (r, ()) m) →
      wp Γ Q X (entry (JT, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil) entry) m :=
  wp_join_grp_mem (fun xs => Q xs m) (fun _ hq => by fsteps_straight; exact hq)
    (fun JT hJT => hentry JT fun r hq => hJT (r, ()) hq)

private theorem wp_loop_same1 {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (μ : Val t1 → Nat) (Inv : Val t1 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x : Val t1),
      (∀ y, μ y < μ x → Inv y → J (y, ()) m) → Inv x →
      wp Γ Q X ((bodies (J, ())).get Member.here (x, ())) m)
    (hentry : ∀ (J : Cont [t1]), (∀ x, Inv x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_loop_vars1 μ (fun x ml => ml = m ∧ Inv x)
    (fun J x _ ih ⟨hm, hi⟩ => hm ▸ hbody J x (fun y hlt hi' => ih y m hlt ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x hi => hJ x m ⟨rfl, hi⟩)

private theorem wp_pair_eq_ret2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a1 b1 a2 b2 : Arg Val i32} {hm1 hm2 : Ty.bool = i32.mask} {P : Prop}
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (hP : a1.val = b1.val → a2.val = b2.val → P) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil)
      fun JT =>
        .let_ ⟨.cmp .eq i32 .bool hm1, (a1, b1, ())⟩ fun c1 =>
        .jnz (.var c1.1)
          (.let_ ⟨.cmp .eq i32 .bool hm2, (a2, b2, ())⟩ fun c2 =>
           .jnz (.var c2.1) (.jump JT.1 (.imm 1, ())) (.jump JT.1 (.imm 0, ())))
          (.jump JT.1 (.imm 0, ()))) m := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  refine wp_ret_join1 fun _ hJT => ?_
  fsteps_straight
  fguard_split he1 _
  · fsteps_straight
    fguard_split he2 _
    · fsteps_straight; exact hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => hP he1 he2)
    · fsteps_straight; exact hJT 0#64 herr0
  · fsteps_straight; exact hJT 0#64 herr0

section DagCallHelpers

variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}

private theorem wp_call_unwrap_not_ret0
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {aIn0 aCert : Arg Val i64} {aTid : Arg Val i32}
    {hmC : Ty.bool = i32.mask} {eF : Tup Val [i32] → Expr Val Cont [i64]} (tid : Nat)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haTid : aTid.val.toNat = tid)
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hk : ∀ res : BitVec 32, dagUnwrapNot? ⟨p, c⟩ tid = some (UInt32.ofBitVec res) →
      res.toNat < p.nodes.size + c.nodesX.size → (UInt32.ofBitVec res != noneId) = true →
      wp Γ Q X (eF (res, ())) m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not" (aIn0, aCert, aTid, ()) fun r =>
        .let_ ⟨.cmp .eq i32 .bool hmC, (.var r.1, .imm 4294967295, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m := by
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm haIn0 haCert htid haTid fun res _ hSome => ?_
  fsteps_straight; fguard_ok herr0 => hne
  rcases hSome hne with ⟨a, hu, haNe, rfl, haLt⟩
  exact hk a.toBitVec hu haLt (bne_iff_ne.mpr haNe)

private theorem wp_call_bin_children_ret0
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {aIn0 aCert : Arg Val i64} {aTid aWant : Arg Val i32}
    {hmC : Ty.bool = i64.mask} {eF : Tup Val [i64] → Expr Val Cont [i64]}
    (tid : Nat) (wantU : UInt16)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haTid : aTid.val.toNat = tid)
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hwantLt : aWant.val.toNat < 2 ^ 16) (hwantU : UInt16.ofNat aWant.val.toNat = wantU)
    (hnoDtT : wantU ≠ NodeOp.dtTester.toUInt16)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hk : ∀ pq : BitVec 64,
      dagBinChildren? ⟨p, c⟩ tid wantU =
        some (UInt32.ofBitVec (BitVec.setWidth 32 pq),
              UInt32.ofBitVec (BitVec.setWidth 32 (pq >>> (32 : Nat)))) →
      wp Γ Q X (eF (pq, ())) m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_bin_children"
        (aIn0, aCert, aTid, aWant, ())
        fun r =>
          .let_ ⟨.cmp .eq i64 .bool hmC, (.var r.1, .imm 18446744073709551615, ())⟩ fun cmp =>
          .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m := by
  have haOp : aWant.val.toNat = wantU.toNat := by
    rw [← hwantU, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hwantLt]
  refine wp_call_bin_children_ctx hBin hctx hm haIn0 haCert htid haTid haOp hnoDtT
    fun pq hOk => ?_
  fsteps_straight; fguard_ok herr0 => hne
  rcases hOk hne with ⟨l0, l1, hb, hlo, hhi, _, _⟩
  have hhi' : BitVec.setWidth 32 (pq >>> (32 : Nat)) = l1.toBitVec := by
    rw [← hhi]; change BitVec.setWidth 32 (pq >>> (32 : Nat)) = BitVec.setWidth 32 (pq >>> 32#64)
    rw [BitVec.ushiftRight_eq']; rfl
  exact hk pq (by rw [hlo, hhi']; exact hb)

private theorem wp_call_match_not_ret0
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aInner : Arg Val i32}
    {hmC : Ty.bool = i64.mask} {eF : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (herr0 : Q (0#64, ()) m)
    (hk : dagMatchNotB ⟨p, c⟩ nid (UInt32.ofBitVec aInner.val) = true → wp Γ Q X eF m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_match_not"
        (aIn0, aCert, aNid, aInner, ())
        fun r => .let_ ⟨.cmp .eq i64 .bool hmC, (.var r.1, .imm 0, ())⟩ fun cmp =>
          .jnz (.var cmp.1) (.ret (.imm 0, ())) eF) m := by
  refine wp_call_match_not_ctx hMatch hctx hm haIn0 haCert hnid haNid ?_
  fsteps_straight; fguard_ok herr0 => hne; exact hk (if_bool_eq_zero64_ne hne)

private theorem wp_call_match_not_tail
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aInner : Arg Val i32} {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (hP : dagMatchNotB ⟨p, c⟩ nid (UInt32.ofBitVec aInner.val) = true → P) :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_match_not"
        (aIn0, aCert, aNid, aInner, ()) fun r => .ret (.var r.1, ())) m := by
  refine wp_call_match_not_ctx hMatch hctx hm haIn0 haCert hnid haNid ?_
  fsteps_straight; exact cpc_bool_ret_sound hQ hP

private theorem wp_ne_ret0_match_not
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {nid : Nat} {aEq bEq aNid aInner : Arg Val i32} {aIn0 aCert : Arg Val i64}
    {hmC : Ty.bool = i32.mask} {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (hP : aEq.val = bEq.val → dagMatchNotB ⟨p, c⟩ nid (UInt32.ofBitVec aInner.val) = true → P) :
    wp Γ Q X
      (.let_ ⟨.cmp .ne i32 .bool hmC, (aEq, bEq, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ()))
          (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_match_not"
            (aIn0, aCert, aNid, aInner, ()) fun r => .ret (.var r.1, ()))) m := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  fsteps_straight; fguard_ok herr0 => heq
  exact wp_call_match_not_tail hMatch hctx hm haIn0 haCert hnid haNid hQ (hP heq)

private theorem wp_match_not_pair
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {n1 n2 : Nat} {aIn0 aCert : Arg Val i64} {aN1 aI1 aN2 aI2 : Arg Val i32}
    {hmC : Ty.bool = i64.mask} {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hn1 : n1 < p.nodes.size + c.nodesX.size) (haN1 : aN1.val.toNat = n1)
    (hn2 : n2 < p.nodes.size + c.nodesX.size) (haN2 : aN2.val.toNat = n2)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (hP : dagMatchNotB ⟨p, c⟩ n1 (UInt32.ofBitVec aI1.val) = true →
      dagMatchNotB ⟨p, c⟩ n2 (UInt32.ofBitVec aI2.val) = true → P) :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_match_not"
        (aIn0, aCert, aN1, aI1, ()) fun r =>
        .let_ ⟨.cmp .eq i64 .bool hmC, (.var r.1, .imm 0, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ()))
          (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_match_not"
            (aIn0, aCert, aN2, aI2, ()) fun r2 => .ret (.var r2.1, ()))) m := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  refine wp_call_match_not_ret0 hMatch hctx hm haIn0 haCert hn1 haN1 herr0 fun hm1 => ?_
  exact wp_call_match_not_tail hMatch hctx hm haIn0 haCert hn2 haN2 hQ (hP hm1)

private theorem wp_tseitin_unwrap_join
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {opc l0 maxBv : BitVec 32} {hm1 hm2 : Ty.bool = i32.mask}
    {cont : Tup Val [i32] → Expr Val Cont [i64]}
    (posMax : UInt16) (hmax : posMax.toNat = maxBv.toNat)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size) (hopc16 : opc.toNat < 2 ^ 16)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hk : ∀ f : BitVec 32,
      (if UInt16.ofNat opc.toNat ≤ posMax then
         dagUnwrapNot? ⟨p, c⟩ (UInt32.ofBitVec l0).toNat
       else some (UInt32.ofBitVec l0)) = some (UInt32.ofBitVec f) →
      f.toNat < p.nodes.size + c.nodesX.size →
      (UInt32.ofBitVec f != noneId) = true →
      wp Γ Q X (cont (f, ())) m) :
    wp Γ Q X
      (.group (sig := [[i32]])
        (fun _ => .cons (fun r =>
          .let_ ⟨.cmp .eq i32 .bool hm2, (.var r.1, .imm 4294967295, ())⟩ fun cmp =>
          .jnz (.var cmp.1) (.ret (.imm 0, ())) (cont r)) .nil)
        fun JF =>
          .let_ ⟨.cmp .ule i32 .bool hm1, (.var opc, .imm maxBv, ())⟩ fun cmp =>
          .jnz (.var cmp.1)
            (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not"
              (.var in0Ptr, .var certPtr, .var l0, ()) fun r => .jump JF.1 (.var r.1, ()))
            (.jump JF.1 (.var l0, ()))) m := by
  refine wp_join_grp_mem
    (fun xs => xs.1 ≠ 0xFFFFFFFF#32 →
      (if UInt16.ofNat opc.toNat ≤ posMax then
         dagUnwrapNot? ⟨p, c⟩ (UInt32.ofBitVec l0).toNat
       else some (UInt32.ofBitVec l0)) = some (UInt32.ofBitVec xs.1) ∧
      xs.1.toNat < p.nodes.size + c.nodesX.size ∧ (UInt32.ofBitVec xs.1 != noneId) = true)
    (fun ⟨f, ⟨⟩⟩ hfInv => by
      fsteps_straight; fguard_ok herr0 => hne
      rcases hfInv hne with ⟨hfOpt, hfLt, hfNeId⟩; exact hk f hfOpt hfLt hfNeId)
    (fun _ hJF => by
      fsteps_straight
      fguard_split hle hgt
      · refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hl0 rfl fun fv _ hSome => ?_
        fsteps_straight
        refine hJF (fv, ()) fun hne => ?_
        rcases hSome hne with ⟨a, hu, haNe, rfl, haLt⟩
        have hleU : UInt16.ofNat opc.toNat ≤ posMax := by
          change (UInt16.ofNat opc.toNat).toNat ≤ posMax.toNat
          rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, hmax]; exact hle
        exact ⟨by simp only [hleU, ↓reduceIte]; exact hu, haLt, bne_iff_ne.mpr haNe⟩
      · fsteps_straight
        refine hJF (l0, ()) fun _ => ?_
        have hgtU : ¬ (UInt16.ofNat opc.toNat ≤ posMax) := by
          change ¬ ((UInt16.ofNat opc.toNat).toNat ≤ posMax.toNat)
          rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, hmax]; exact Nat.not_le.mpr hgt
        rcases cpc_rawDagCtx_node_lookup hctx hl0 with ⟨_, hl0D, nr, hnr⟩
        have hnLt := (nodeRec_bounds_of_rawDagCtx hctx hl0D hnr).2.2.1
        have hl0NeId : (UInt32.ofBitVec l0 != noneId) = true := bne_iff_ne.mpr fun he =>
          Nat.ne_of_lt (Nat.lt_trans hl0 hnLt) (congrArg UInt32.toNat he)
        exact ⟨by simp only [hgtU, ↓reduceIte], hl0, hl0NeId⟩)

private theorem wp_call_3lit_pack {rs : List Ty} {Q' : Post rs}
    (h3Lit : Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec)
    {opc : BitVec 32} {l0 l1 l2 : UInt32} {aIn0 aCert : Arg Val i64}
    {aOpc aL0 : Arg Val i32} {aPack : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haOpc : aOpc.val = opc)
    (haL0 : aL0.val = l0.toBitVec)
    (haPack : aPack.val =
      BitVec.setWidth 64 l1.toBitVec ||| (BitVec.setWidth 64 l2.toBitVec <<< (32 : Nat)))
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : l1.toNat < p.nodes.size + c.nodesX.size)
    (hl2 : l2.toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat) l0 l1 l2 = true) →
      wp Γ Q' X (k (r, ())) m) :
    wp Γ Q' X (.call (as := [i64, i64, i32, i32, i64]) (bs := [i64]) "cpc_check_tseitin_3lit"
      (aIn0, aCert, aOpc, aL0, aPack, ()) k) m := by
  rcases cpc_pack_u32_pair_props l1.toBitVec l2.toBitVec with ⟨hpkLo, _, hpkHi, _⟩
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert, haOpc, haL0, haPack]; apply h3Lit
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hl0,
    by rw [hpkLo]; exact hl1, by rw [hpkHi]; exact hl2, hopc16, hm, fun r hr01 hrOk => ?_⟩
  exact hk r hr01 fun hr1 => by have h := hrOk hr1; rwa [hpkLo, hpkHi] at h

end DagCallHelpers

/-! ## 3. `cpc_check_tseitin_3lit_wp` -/

private theorem dagTseitin3LitB_eqv (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x0047 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x004A) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfEquivPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match d.nodeRec? f.toNat with
        | some nr =>
          nr.ar == .inline2 && nr.op == NodeOp.eq.toUInt16 &&
          d.nodeSortExt nr.a0.toNat == .bool &&
          if u == StepOp.cnfEquivPos1.toUInt16 then
            l2 == nr.a1 && dagMatchNotB d l1.toNat nr.a0
          else if u == StepOp.cnfEquivPos2.toUInt16 then
            l1 == nr.a0 && dagMatchNotB d l2.toNat nr.a1
          else if u == StepOp.cnfEquivNeg1.toUInt16 then
            l1 == nr.a0 && l2 == nr.a1
          else
            dagMatchNotB d l1.toNat nr.a0 && dagMatchNotB d l2.toNat nr.a1
        | none => false
      | none => false := by
  have _ := hopc16
  rcases nat_mem4 hlo hhi with h | h | h | h <;> (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem dagTseitin3LitB_xor (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x004B ≤ opc.toNat) (hhi : opc.toNat ≤ 0x004E) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfXorPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
        | some (p, q) =>
          if u == StepOp.cnfXorPos1.toUInt16 then l1 == p && l2 == q
          else if u == StepOp.cnfXorPos2.toUInt16 then
            dagMatchNotB d l1.toNat p && dagMatchNotB d l2.toNat q
          else if u == StepOp.cnfXorNeg1.toUInt16 then
            l2 == q && dagMatchNotB d l1.toNat p
          else
            l1 == p && dagMatchNotB d l2.toNat q
        | none => false
      | none => false := by
  have _ := hopc16
  rcases nat_mem4 hlo hhi with h | h | h | h <;> (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem dagTseitin3LitB_ite (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x004F ≤ opc.toNat) (hhi : opc.toNat ≤ 0x0054) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfItePos3.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match d.nodeRec? f.toNat with
        | some nr =>
          if nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16 && nr.a1 == 3 then
            let pool := d.poolForNode f.toNat
            match pool[nr.a0.toNat]?, pool[nr.a0.toNat + 1]?, pool[nr.a0.toNat + 2]? with
            | some c, some t, some e =>
              if u == StepOp.cnfItePos1.toUInt16 then l2 == t && dagMatchNotB d l1.toNat c
              else if u == StepOp.cnfItePos2.toUInt16 then l1 == c && l2 == e
              else if u == StepOp.cnfItePos3.toUInt16 then l1 == t && l2 == e
              else if u == StepOp.cnfIteNeg1.toUInt16 then
                dagMatchNotB d l1.toNat c && dagMatchNotB d l2.toNat t
              else if u == StepOp.cnfIteNeg2.toUInt16 then l1 == c && dagMatchNotB d l2.toNat e
              else dagMatchNotB d l1.toNat t && dagMatchNotB d l2.toNat e
            | _, _, _ => false
          else false
        | none => false
      | none => false := by
  have _ := hopc16
  rcases nat_mem6 hlo hhi with h | h | h | h | h | h <;>
    (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private def wp3LitAt (Γ : Env) (Q : Post [i64]) (X : XPost) (m : Mem 64)
    (J : Cont []) : Nat → Expr Val Cont [i64] → Prop
  | n, .let_ op k => op.wp fun r => wp3LitAt Γ Q X m J n (k r)
  | 0, .jnz _ t _ => wp Γ Q X t m
  | n + 1, .jnz _ _ f => wp3LitAt Γ Q X m J n f
  | 0, .group (sig := [[]]) _ entry => wp Γ Q X (entry (J, ())) m
  | 1, .group (sig := [[]]) bs _ =>
    match bs (J, ()) with
    | .cons b0 _ =>
      match b0 () with
      | .group (sig := [[]]) _ entry2 => wp Γ Q X (entry2 (J, ())) m
      | e => wp Γ Q X e m
  | _, .group (sig := [[]]) bs _ =>
    match bs (J, ()) with
    | .cons b0 _ =>
      match b0 () with
      | .group (sig := [[]]) bs2 _ =>
        match bs2 (J, ()) with
        | .cons b2 _ => wp Γ Q X (b2 ()) m
      | e => wp Γ Q X e m
  | _, e => wp Γ Q X e m

section Tseitin3LitHelpers

variable {Γ : Env} {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
  {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}

private theorem tseitin_3lit_and_neg_wp
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc : opc = 0x0041#32) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 0
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hso := stepOp_of_opc_eq hopc (op := .cnfAndNeg) rfl (by decide)
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  refine wp_call_bin_children_ret0 hBin l0.toNat NodeOp.and.toUInt16 hctx rfl rfl rfl hl0
    (by decide) rfl (by decide) hm herr0 fun pq hbin => ?_
  fsteps_straight
  refine wp_call_match_not_ret0 hMatch hctx hm rfl rfl hl1 rfl herr0 fun hm1 => ?_
  fsteps_straight
  refine wp_call_match_not_tail hMatch hctx hm rfl rfl hl2 rfl hQ fun hm2 => ?_
  dsimp only [Arg.val] at hm1 hm2
  unfold dagTseitin3LitB
  rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hbin]
  exact Bool.and_eq_true_iff.mpr ⟨hm1, hm2⟩

private theorem tseitin_3lit_or_pos_wp
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hopc : opc = 0x0042#32) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 1
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hso := stepOp_of_opc_eq hopc (op := .cnfOrPos) rfl (by decide)
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  refine wp_call_unwrap_not_ret0 hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm herr0
    fun oBv hu0 hoLt hoNeId => ?_
  refine wp_call_bin_children_ret0 hBin oBv.toNat NodeOp.or.toUInt16 hctx rfl rfl rfl hoLt
    (by decide) rfl (by decide) hm herr0 fun pq hbin => ?_
  refine wp_ret_join1 fun _ hJT => ?_
  fsteps_straight
  fguard_split he1 _
  · fsteps_straight
    fguard_split he2 _
    · fsteps_straight
      refine hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => ?_)
      unfold dagTseitin3LitB
      rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hu0]
      dsimp only; rw [show (UInt32.ofBitVec oBv).toNat = oBv.toNat from rfl, hbin]
      dsimp only; rw [he1, he2]; simp [hoNeId]; rfl
    · fsteps_straight; exact hJT 0#64 herr0
  · fsteps_straight; exact hJT 0#64 herr0

private theorem tseitin_3lit_imp_pos_wp
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hopc : opc = 0x0044#32) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 2
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hso := stepOp_of_opc_eq hopc (op := .cnfImpliesPos) rfl (by decide)
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  refine wp_call_unwrap_not_ret0 hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm herr0
    fun fBv hu0 hfLt hfNeId => ?_
  rcases cpc_rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  refine wp_call_node_addr_focus hAddr fBv.toNat hctx.1 rfl rfl rfl hfBnd hm fun _ hmNode => ?_
  fsteps_straight; refine wp_ld_nr_opar hmNode rfl ?_; fsteps_straight; fguard_ok herr0 => hopAr
  rcases (hopArIff NodeOp.implies.toUInt16 .inline2).mp hopAr with ⟨har2, hopI⟩
  fsteps_straight; refine wp_ld_nr_a1 hmNode rfl ?_; fsteps_straight; fguard_ok herr0 => hl2Raw
  have hl2Eq : UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32)) = nr.a1 :=
    UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact hl2Raw)
  refine wp_ld_nr_a0 hmNode rfl ?_
  refine wp_call_match_not_tail hMatch hctx hm rfl rfl hl1 rfl hQ fun hmn => ?_
  dsimp only [Arg.val] at hmn; rw [ha0Eq] at hmn
  unfold dagTseitin3LitB
  rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hu0]
  dsimp only; rw [show (UInt32.ofBitVec fBv).toNat = fBv.toNat from rfl, hnr]; dsimp only
  have hl1Nat : (UInt32.ofBitVec (BitVec.setWidth 32 l12)).toNat =
      (BitVec.setWidth 32 l12).toNat := rfl
  rw [hl1Nat]; simp [hfNeId, har2, hopI, hl2Eq]; exact hmn

private theorem tseitin_3lit_xor_wp
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) {JafterXor : Cont []}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m)
    (hJafterXor : JafterXor () m) :
    wp3LitAt Γ Q X m JafterXor 4
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  change wp Γ Q X _ m; fsteps_straight
  fguard => hloX _; rotate_left; · fsteps_straight; exact hJafterXor
  fsteps_straight; fguard => hhiX _; rotate_left; · fsteps_straight; exact hJafterXor
  refine wp_tseitin_unwrap_join hUnwrap StepOp.cnfXorPos2.toUInt16 rfl hctx hl0 hopc16 hm herr0
    fun f hfOpt hfLt hfNeId => ?_
  refine wp_call_bin_children_ret0 hBin f.toNat NodeOp.xor.toUInt16 hctx rfl rfl rfl hfLt
    (by decide) rfl (by decide) hm herr0 fun pq hbin => ?_
  let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
  let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
  let pU := UInt32.ofBitVec (BitVec.setWidth 32 pq)
  let qU := UInt32.ofBitVec (BitVec.setWidth 32 (pq >>> 32))
  have hXorBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (if opc == 0x004B#32 then l1U == pU && l2U == qU
         else if opc == 0x004C#32 then
           dagMatchNotB ⟨p, c⟩ l1U.toNat pU && dagMatchNotB ⟨p, c⟩ l2U.toNat qU
         else if opc == 0x004D#32 then l2U == qU && dagMatchNotB ⟨p, c⟩ l1U.toNat pU
         else l1U == pU && dagMatchNotB ⟨p, c⟩ l2U.toNat qU) = true) →
      Q (r, ()) m := by
    intro r hr01 hok; refine hQ r hr01 fun hr1 => ?_
    rw [dagTseitin3LitB_xor ⟨p, c⟩ _ _ _ hopc16 hloX hhiX]
    dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
    rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hbin]; dsimp only
    rw [Bool.and_eq_true_iff]; refine ⟨hfNeId, ?_⟩
    simp only [u16_opc_beq_iff hopc16]; exact hok hr1
  fsteps_straight
  fguard_split h1e h1n
  · have h1 : (opc == 0x004B#32) = true := beq_iff_eq.mpr h1e
    refine wp_pair_eq_ret2 hXorBase fun he1 he2 => ?_
    simp [h1]; exact ⟨UInt32.toBitVec_inj.mp he1, UInt32.toBitVec_inj.mp he2⟩
  · have hnot1 : (opc == 0x004B#32) = false := beq_eq_false_iff_ne.mpr h1n
    fsteps_straight
    fguard_split h2e h2n
    · have h2 : (opc == 0x004C#32) = true := beq_iff_eq.mpr h2e
      refine wp_match_not_pair hMatch hctx hm rfl rfl hl1 rfl hl2 rfl hXorBase fun hm1 hm2 => ?_
      dsimp only [Arg.val] at hm1 hm2; simp [hnot1, h2]; exact ⟨hm1, hm2⟩
    · have hnot2 : (opc == 0x004C#32) = false := beq_eq_false_iff_ne.mpr h2n
      fsteps_straight
      fguard_split h3e h3n
      · have h3 : (opc == 0x004D#32) = true := beq_iff_eq.mpr h3e
        refine wp_ne_ret0_match_not hMatch hctx hm rfl rfl hl1 rfl hXorBase fun heq hm1 => ?_
        dsimp only [Arg.val] at hm1; simp [hnot1, hnot2, h3]
        exact ⟨UInt32.toBitVec_inj.mp heq, hm1⟩
      · have hnot3 : (opc == 0x004D#32) = false := beq_eq_false_iff_ne.mpr h3n
        refine wp_ne_ret0_match_not hMatch hctx hm rfl rfl hl2 rfl hXorBase fun heq hm2 => ?_
        dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3]
        exact ⟨UInt32.toBitVec_inj.mp heq, hm2⟩

private theorem tseitin_3lit_eqv_wp
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec) {JafterEqv : Cont []}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m)
    (hJafterEqv : JafterEqv () m) :
    wp3LitAt Γ Q X m JafterEqv 3
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  change wp Γ Q X _ m; fsteps_straight
  fguard => hloE _; rotate_left; · fsteps_straight; exact hJafterEqv
  fsteps_straight; fguard => hhiE _; rotate_left; · fsteps_straight; exact hJafterEqv
  refine wp_tseitin_unwrap_join hUnwrap StepOp.cnfEquivPos2.toUInt16 rfl hctx hl0 hopc16 hm herr0
    fun f hfOpt hfLt hfNeId => ?_
  rcases cpc_rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hinline2B, _, _, _, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  refine wp_call_node_addr_focus hAddr f.toNat hctx.1 rfl rfl rfl hfBnd hm fun _ hmNode => ?_
  fsteps_straight; refine wp_ld_nr_opar hmNode rfl ?_; fsteps_straight; fguard_ok herr0 => hopAr
  rcases (hopArIff NodeOp.eq.toUInt16 .inline2).mp hopAr with ⟨har2, hopEqOp⟩
  have hpLt : nr.a0.toNat < p.nodes.size + c.nodesX.size := by
    rcases hinline2B har2 with hdt | ⟨_, h0, _⟩
    · exfalso; have h := hdt.1; rw [hopEqOp] at h; cases h
    · exact Nat.lt_trans h0 hfLt
  refine wp_ld_nr_a0 hmNode rfl ?_; fsteps_straight; refine wp_ld_nr_a1 hmNode rfl ?_
  have hpArgN : (rawNodeRec in0 cert f.toNat).a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  refine wp_call_spack_ctx hSpack hctx hm rfl rfl hpLt hpArgN fun hspm => ?_
  fsteps_straight; fguard_ok herr0 => hspBool
  have hboolP : ((⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat == .bool) = true :=
    beq_iff_eq.mpr (hspm.1.mp hspBool)
  let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
  let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
  have hEqvBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (if opc == 0x0047#32 then l2U == nr.a1 && dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0
         else if opc == 0x0048#32 then l1U == nr.a0 && dagMatchNotB ⟨p, c⟩ l2U.toNat nr.a1
         else if opc == 0x0049#32 then l1U == nr.a0 && l2U == nr.a1
         else dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0 && dagMatchNotB ⟨p, c⟩ l2U.toNat nr.a1) =
          true) →
      Q (r, ()) m := by
    intro r hr01 hok; refine hQ r hr01 fun hr1 => ?_
    rw [dagTseitin3LitB_eqv ⟨p, c⟩ _ _ _ hopc16 hloE hhiE]
    dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
    rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hnr]; dsimp only
    simp only [hfNeId, har2, hopEqOp, hboolP, beq_self_eq_true, Bool.true_and,
      u16_opc_beq_iff hopc16]
    exact hok hr1
  fsteps_straight
  fguard_split h1e h1n
  · have h1 : (opc == 0x0047#32) = true := beq_iff_eq.mpr h1e
    refine wp_ne_ret0_match_not hMatch hctx hm rfl rfl hl1 rfl hEqvBase fun heq hm1 => ?_
    dsimp only [Arg.val] at hm1; rw [ha0Eq] at hm1; simp [h1]
    exact ⟨UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact heq), hm1⟩
  · have hnot1 : (opc == 0x0047#32) = false := beq_eq_false_iff_ne.mpr h1n
    fsteps_straight
    fguard_split h2e h2n
    · have h2 : (opc == 0x0048#32) = true := beq_iff_eq.mpr h2e
      refine wp_ne_ret0_match_not hMatch hctx hm rfl rfl hl2 rfl hEqvBase fun heq hm2 => ?_
      dsimp only [Arg.val] at hm2; rw [ha1Eq] at hm2; simp [hnot1, h2]
      exact ⟨UInt32.toBitVec_inj.mp (by rw [← ha0Eq]; exact heq), hm2⟩
    · have hnot2 : (opc == 0x0048#32) = false := beq_eq_false_iff_ne.mpr h2n
      fsteps_straight
      fguard_split h3e h3n
      · have h3 : (opc == 0x0049#32) = true := beq_iff_eq.mpr h3e
        refine wp_pair_eq_ret2 hEqvBase fun he1 he2 => ?_
        simp [hnot1, hnot2, h3]
        exact ⟨UInt32.toBitVec_inj.mp (by rw [← ha0Eq]; exact he1),
               UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact he2)⟩
      · have hnot3 : (opc == 0x0049#32) = false := beq_eq_false_iff_ne.mpr h3n
        refine wp_match_not_pair hMatch hctx hm rfl rfl hl1 rfl hl2 rfl hEqvBase fun hm1 hm2 => ?_
        dsimp only [Arg.val] at hm1 hm2; rw [ha0Eq] at hm1; rw [ha1Eq] at hm2
        simp [hnot1, hnot2, hnot3]; exact ⟨hm1, hm2⟩

private theorem tseitin_3lit_ite_wp
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 5
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  change wp Γ Q X _ m; fsteps_straight
  fguard => hloI _; rotate_left; · fsteps_straight; exact herr0
  fsteps_straight; fguard => hhiI _; rotate_left; · fsteps_straight; exact herr0
  refine wp_tseitin_unwrap_join hUnwrap StepOp.cnfItePos3.toUInt16 rfl hctx hl0 hopc16 hm herr0
    fun f hfOpt hfLt hfNeId => ?_
  rcases cpc_rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hpoolB, _, _, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  let fraw := rawNodeRec in0 cert f.toNat
  refine wp_call_node_addr_focus hAddr f.toNat hctx.1 rfl rfl rfl hfBnd hm fun _ hmNode => ?_
  fsteps_straight; refine wp_ld_nr_opar hmNode rfl ?_; fsteps_straight; fguard_ok herr0 => hopAr
  rcases (hopArIff NodeOp.ite.toUInt16 .pooled).mp hopAr with ⟨harP, hopIte⟩
  fsteps_straight; refine wp_ld_nr_a1 hmNode rfl ?_; fsteps_straight; fguard_ok herr0 => ha1Raw
  have ha1_3 : nr.a1 = 3 := UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact ha1Raw)
  have hpoolLe : nr.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode f.toNat).size := by
    have := (hpoolB harP).1; rw [show nr.a1.toNat = 3 by rw [ha1_3]; rfl] at this; exact this
  let fpool := (⟨p, c⟩ : DagView).poolForNode f.toNat
  have hi0N : (BitVec.setWidth 64 fraw.a0).toNat = nr.a0.toNat := by
    rw [ha0Eq, bv32_setWidth64_toNat]; rfl
  have h0L : nr.a0.toNat < fpool.size := pool_idx0_lt hpoolLe (by decide)
  have h1L : nr.a0.toNat + 1 < fpool.size := pool_idx_lt hpoolLe (by decide)
  have h2L : nr.a0.toNat + 2 < fpool.size := pool_idx_lt hpoolLe (by decide)
  refine wp_call_pool_base_ctx hPoolBase f.toNat hctx hm rfl rfl rfl ?_
  refine wp_ld_nr_a0 hmNode rfl ?_; fsteps_straight
  refine wp_call_rd_pool_at hRd32 hctx hm rfl hi0N h0L ?_
  refine wp_ld_nr_a0 hmNode rfl ?_; fsteps_straight
  refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add_imm_eq 1 ha0Eq (by decide)) h1L ?_
  refine wp_ld_nr_a0 hmNode rfl ?_; fsteps_straight
  refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add_imm_eq 2 ha0Eq (by decide)) h2L ?_
  let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
  let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
  let cU := fpool[nr.a0.toNat]'h0L
  let tU := fpool[nr.a0.toNat + 1]'h1L
  let eU := fpool[nr.a0.toNat + 2]'h2L
  have hIteBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (if opc == 0x004F#32 then l2U == tU && dagMatchNotB ⟨p, c⟩ l1U.toNat cU
         else if opc == 0x0050#32 then l1U == cU && l2U == eU
         else if opc == 0x0051#32 then l1U == tU && l2U == eU
         else if opc == 0x0052#32 then
           dagMatchNotB ⟨p, c⟩ l1U.toNat cU && dagMatchNotB ⟨p, c⟩ l2U.toNat tU
         else if opc == 0x0053#32 then l1U == cU && dagMatchNotB ⟨p, c⟩ l2U.toNat eU
         else dagMatchNotB ⟨p, c⟩ l1U.toNat tU && dagMatchNotB ⟨p, c⟩ l2U.toNat eU) = true) →
      Q (r, ()) m := by
    intro r hr01 hok; refine hQ r hr01 fun hr1 => ?_
    rw [dagTseitin3LitB_ite ⟨p, c⟩ _ _ _ hopc16 hloI hhiI]
    dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
    rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hnr]; dsimp only
    have hc? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat]? = some cU :=
      Array.getElem?_eq_getElem h0L
    have ht? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat + 1]? = some tU :=
      Array.getElem?_eq_getElem h1L
    have he? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat + 2]? = some eU :=
      Array.getElem?_eq_getElem h2L
    simp only [hfNeId, harP, hopIte, ha1_3, beq_self_eq_true, Bool.true_and, ↓reduceIte,
      hc?, ht?, he?, u16_opc_beq_iff hopc16]
    exact hok hr1
  fsteps_straight
  fguard_split h1e h1n
  · have h1 : (opc == 0x004F#32) = true := beq_iff_eq.mpr h1e
    refine wp_ne_ret0_match_not hMatch hctx hm rfl rfl hl1 rfl hIteBase fun heq hmn => ?_
    dsimp only [Arg.val] at hmn; simp [h1]; exact ⟨UInt32.toBitVec_inj.mp heq, hmn⟩
  · have hnot1 : (opc == 0x004F#32) = false := beq_eq_false_iff_ne.mpr h1n
    fsteps_straight
    fguard_split h2e h2n
    · have h2 : (opc == 0x0050#32) = true := beq_iff_eq.mpr h2e
      refine wp_pair_eq_ret2 hIteBase fun he1 he2 => ?_
      simp [hnot1, h2]; exact ⟨UInt32.toBitVec_inj.mp he1, UInt32.toBitVec_inj.mp he2⟩
    · have hnot2 : (opc == 0x0050#32) = false := beq_eq_false_iff_ne.mpr h2n
      fsteps_straight
      fguard_split h3e h3n
      · have h3 : (opc == 0x0051#32) = true := beq_iff_eq.mpr h3e
        refine wp_pair_eq_ret2 hIteBase fun he1 he2 => ?_
        simp [hnot1, hnot2, h3]; exact ⟨UInt32.toBitVec_inj.mp he1, UInt32.toBitVec_inj.mp he2⟩
      · have hnot3 : (opc == 0x0051#32) = false := beq_eq_false_iff_ne.mpr h3n
        fsteps_straight
        fguard_split h4e h4n
        · have h4 : (opc == 0x0052#32) = true := beq_iff_eq.mpr h4e
          refine wp_match_not_pair hMatch hctx hm rfl rfl hl1 rfl hl2 rfl hIteBase fun hm1 hm2 => ?_
          dsimp only [Arg.val] at hm1 hm2; simp [hnot1, hnot2, hnot3, h4]; exact ⟨hm1, hm2⟩
        · have hnot4 : (opc == 0x0052#32) = false := beq_eq_false_iff_ne.mpr h4n
          fsteps_straight
          fguard_split h5e h5n
          · have h5 : (opc == 0x0053#32) = true := beq_iff_eq.mpr h5e
            refine wp_ne_ret0_match_not hMatch hctx hm rfl rfl hl2 rfl hIteBase fun heq hm2 => ?_
            dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, hnot4, h5]
            exact ⟨UInt32.toBitVec_inj.mp heq, hm2⟩
          · have hnot5 : (opc == 0x0053#32) = false := beq_eq_false_iff_ne.mpr h5n
            refine wp_match_not_pair hMatch hctx hm rfl rfl hl1 rfl hl2 rfl hIteBase
              fun hm1 hm2 => ?_
            dsimp only [Arg.val] at hm1 hm2
            simp [hnot1, hnot2, hnot3, hnot4, hnot5]; exact ⟨hm1, hm2⟩

end Tseitin3LitHelpers

public theorem cpc_check_tseitin_3lit_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcCheckTseitin3LitSpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_3lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, l0, l12, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hl0, hl1, hl2, hopc16, hm, hQ⟩
  dsimp only [Func.wp, cpc_check_tseitin_3lit_body]; fsteps_straight
  fguard_split hopc0 _
  · exact tseitin_3lit_and_neg_wp hMatch hBin hctx hl0 hl1 hl2 hopc0 hm hQ
  · fsteps_straight
    fguard_split hopc1 _
    · exact tseitin_3lit_or_pos_wp hUnwrap hBin hctx hl0 hopc1 hm hQ
    · fsteps_straight
      fguard_split hopc2 _
      · exact tseitin_3lit_imp_pos_wp hAddr hUnwrap hMatch hctx hl0 hl1 hopc2 hm hQ
      · refine wp_join0_same_unit (fun _ =>
          wp_join0_same_unit
            (fun _ => tseitin_3lit_ite_wp hAddr hPoolBase hRd32 hUnwrap hMatch
              hctx hl0 hl1 hl2 hopc16 hm hQ)
            (fun _ hJ => tseitin_3lit_xor_wp hUnwrap hMatch hBin
              hctx hl0 hl1 hl2 hopc16 hm hQ hJ))
          (fun _ hJ => tseitin_3lit_eqv_wp hAddr hSpack hUnwrap hMatch
            hctx hl0 hl1 hl2 hopc16 hm hQ hJ)

/-! ## 4. `cpc_check_tseitin_nary_wp` -/

public theorem cpc_check_tseitin_nary_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec) :
    ∀ xs m Q X, cpcCheckTseitinNarySpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_nary_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hconcl, _, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases cpc_rawDagCtx_node_lookup hctx hconcl with ⟨hcBnd, hcD, cnr, hcnr⟩
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcD hcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0, hca1, _, hcop, hcar, _, _, _, _, hcpoolB, _, _, _⟩
  rcases raw_op_ar_iff hcop hcar with ⟨hcopArIff, _, _⟩
  let craw := rawNodeRec in0 cert concl.toNat
  dsimp only [Func.wp, cpc_check_tseitin_nary_body]
  refine wp_call_node_addr_focus hAddr concl.toNat hctx.1 rfl rfl rfl hcBnd hm fun _ hmCnode => ?_
  fsteps_straight; refine wp_ld_nr_opar hmCnode rfl ?_; fsteps_straight; fguard_ok herr0 => hcopAr
  rcases (hcopArIff NodeOp.or.toUInt16 .pooled).mp hcopAr with ⟨hcarP, hcopOr⟩
  fsteps_straight; refine wp_ld_nr_a1 hmCnode rfl ?_; fsteps_straight; fguard_ok herr0 => hclenGe2'
  have hclenGe2 : 2 ≤ cnr.a1.toNat := by rwa [hca1] at hclenGe2'
  rcases hcpoolB hcarP with ⟨hcpoolLe, hdtU | ⟨_, _, hcChildLt⟩⟩
  · exfalso; have h := hdtU.1; rw [hcopOr] at h; cases h
  let cpool := (⟨p, c⟩ : DagView).poolForNode concl.toNat
  refine wp_call_pool_base_ctx hPoolBase concl.toNat hctx hm rfl rfl rfl ?_
  refine wp_ld_nr_a0 hmCnode rfl ?_; fsteps_straight
  refine wp_ld_nr_a1 hmCnode rfl ?_; fsteps_straight
  have hcpo0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
    rw [hca0, bv32_setWidth64_toNat]; rfl
  have h0LtCpool : cnr.a0.toNat < cpool.size :=
    pool_idx0_lt hcpoolLe (Nat.lt_of_lt_of_le (by decide) hclenGe2)
  refine wp_call_rd_pool_at hRd32 hctx hm rfl hcpo0N h0LtCpool ?_
  let l0U := cpool[cnr.a0.toNat]'h0LtCpool
  have hl0LtNodes : l0U.toNat < p.nodes.size + c.nodesX.size :=
    pool_child0_lt hcpoolLe (Nat.lt_of_lt_of_le (by decide) hclenGe2) hconcl hcChildLt
  have hl0At : cpool[cnr.a0.toNat]? = some l0U := Array.getElem?_eq_getElem h0LtCpool
  have hbadC : (cnr.ar != .pooled || cnr.op != NodeOp.or.toUInt16 ||
      decide (cnr.a1.toNat < 2)) = false := by
    rw [hcarP, hcopOr, decide_eq_false (Nat.not_lt.mpr hclenGe2)]; rfl
  fsteps_straight
  fguard_split hopcAnd _
  · have hopcU16 : UInt16.ofNat opc.toNat = StepOp.cnfAndNeg.toUInt16 := by rw [hopcAnd]; rfl
    rcases cpc_rawDagCtx_node_lookup hctx hl0LtNodes with ⟨hl0Bnd, hl0D, anr, hanr⟩
    have hanb := nodeRec_bounds_of_rawDagCtx hctx hl0D hanr; dsimp only at hanb
    rcases hanb with ⟨_, _, _, _, haa0, haa1, _, haop, haar, _, _, _, _, hapoolB, _, _, _⟩
    rcases raw_op_ar_iff haop haar with ⟨haopArIff, _, _⟩
    refine wp_call_node_addr_focus hAddr l0U.toNat hctx.1 rfl rfl rfl hl0Bnd hm fun _ hmAnode => ?_
    fsteps_straight; refine wp_ld_nr_opar hmAnode rfl ?_; fsteps_straight; fguard_ok herr0 => haopAr
    rcases (haopArIff NodeOp.and.toUInt16 .pooled).mp haopAr with ⟨haarP, haopAnd⟩
    have hapoolLe : anr.a0.toNat + anr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode l0U.toNat).size := (hapoolB haarP).1
    fsteps_straight; refine wp_ld_nr_a1 hmAnode rfl ?_; fsteps_straight; fguard_ok herr0 => hlenEqB
    have hclenEq : cnr.a1.toNat = anr.a1.toNat + 1 := u32_eq_add1_of_sw64 hca1 haa1 hlenEqB
    refine wp_call_pool_base_ctx hPoolBase l0U.toNat hctx hm rfl rfl rfl ?_
    let apool := (⟨p, c⟩ : DagView).poolForNode l0U.toNat
    fsteps_straight
    refine wp_loop_same1 (fun k => anr.a1.toNat - k.toNat)
      (fun k => k.toNat ≤ anr.a1.toNat ∧
        ∀ j < k.toNat,
          (match apool[anr.a0.toNat + j]?, cpool[cnr.a0.toNat + 1 + j]? with
           | some pk, some lk => dagMatchNotB ⟨p, c⟩ lk.toNat pk
           | _, _ => false) = true)
      (fun _ k ih ⟨hkLe, hprev⟩ => ?_)
      (fun _ hJL => by
        fsteps_straight
        exact hJL 0#32 ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
    fsteps_straight; refine wp_ld_nr_a1 hmAnode rfl ?_; fsteps_straight
    fguard_split hkLt' hkGe'
    · have hkLt : k.toNat < anr.a1.toNat := by rwa [haa1] at hkLt'
      fsteps_straight; refine wp_ld_nr_a0 hmAnode rfl ?_; fsteps_straight
      have haIdxLt : anr.a0.toNat + k.toNat < apool.size := pool_idx_lt hapoolLe hkLt
      refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add_u32_eq haa0) haIdxLt ?_
      fsteps_straight
      have h1kLt : 1 + k.toNat < cnr.a1.toNat := by
        rw [hclenEq, Nat.add_comm 1]; exact Nat.add_lt_add_right hkLt 1
      have hcIdxLt : cnr.a0.toNat + 1 + k.toNat < cpool.size :=
        Nat.add_assoc cnr.a0.toNat 1 k.toNat ▸ pool_idx_lt hcpoolLe h1kLt
      refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add1_add_u32_eq hca0) hcIdxLt ?_
      have hlkLtNodes : (cpool[cnr.a0.toNat + 1 + k.toNat]'hcIdxLt).toNat <
          p.nodes.size + c.nodesX.size := by
        have h1 := pool_child_lt hcpoolLe h1kLt hconcl hcChildLt
        have hEq : cpool[cnr.a0.toNat + (1 + k.toNat)]'(pool_idx_lt hcpoolLe h1kLt) =
            cpool[cnr.a0.toNat + 1 + k.toNat]'hcIdxLt := by
          congr 1; exact (Nat.add_assoc cnr.a0.toNat 1 k.toNat).symm
        rwa [hEq] at h1
      refine wp_call_match_not_ret0 hMatch hctx hm rfl rfl hlkLtNodes rfl herr0 fun hmnOk => ?_
      have hk1 := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hkLt anr.a1.toBitVec.isLt)
      fsteps_straight
      exact ih (k + (1 : Val i32)) (by rw [hk1]; exact sub_succ_lt hkLt)
        ⟨hk1 ▸ hkLt, hk1 ▸ forall_lt_succ hprev (by
          rw [Array.getElem?_eq_getElem haIdxLt, Array.getElem?_eq_getElem hcIdxLt]; exact hmnOk)⟩
    · have hkGe : anr.a1.toNat ≤ k.toNat := by rwa [haa1] at hkGe'
      have hkEq : k.toNat = anr.a1.toNat := Nat.le_antisymm hkLe hkGe
      fsteps_straight
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold dagTseitinNaryB; rw [hcnr, hopcU16]; dsimp only
      dsimp only [apool, cpool] at hprev hl0At
      have hbadA : (anr.ar != .pooled || anr.op != NodeOp.and.toUInt16 ||
          cnr.a1.toNat != anr.a1.toNat + 1) = false := by
        rw [haarP, haopAnd, hclenEq]; simp [bne]
      rw [ite_eq_right (by rw [hbadC]; decide), hl0At]; dsimp only
      rw [ite_eq_left (by decide), hanr]; dsimp only
      rw [ite_eq_right (by rw [hbadA]; decide)]
      exact List.all_eq_true.mpr fun j hj => hprev j (hkEq ▸ List.mem_range.mp hj)
  · fsteps_straight; fguard => hopcOr _; rotate_left; · fsteps_straight; exact herr0
    have hopcU16 : UInt16.ofNat opc.toNat = StepOp.cnfOrPos.toUInt16 := by rw [hopcOr]; rfl
    refine wp_call_unwrap_not_ret0 hUnwrap l0U.toNat hctx rfl rfl rfl hl0LtNodes hm herr0
      fun oBv huL0 hoLtNodes hoNeId => ?_
    rcases cpc_rawDagCtx_node_lookup hctx hoLtNodes with ⟨hoBnd, hoD, onr, honr⟩
    have honb := nodeRec_bounds_of_rawDagCtx hctx hoD honr; dsimp only at honb
    rcases honb with ⟨_, _, _, _, hoa0, hoa1, _, hoop, hoar, _, _, _, _, hopoolB, _, _, _⟩
    rcases raw_op_ar_iff hoop hoar with ⟨hoopArIff, _, _⟩
    refine wp_call_node_addr_focus hAddr oBv.toNat hctx.1 rfl rfl rfl hoBnd hm fun _ hmOnode => ?_
    fsteps_straight; refine wp_ld_nr_opar hmOnode rfl ?_; fsteps_straight; fguard_ok herr0 => hoopAr
    rcases (hoopArIff NodeOp.or.toUInt16 .pooled).mp hoopAr with ⟨hoarP, hoopOr⟩
    have hopoolLe : onr.a0.toNat + onr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode oBv.toNat).size := (hopoolB hoarP).1
    fsteps_straight; refine wp_ld_nr_a1 hmOnode rfl ?_; fsteps_straight; fguard_ok herr0 => hlenEqB
    have hclenEq : cnr.a1.toNat = onr.a1.toNat + 1 := u32_eq_add1_of_sw64 hca1 hoa1 hlenEqB
    refine wp_call_pool_base_ctx hPoolBase oBv.toNat hctx hm rfl rfl rfl ?_
    let opool := (⟨p, c⟩ : DagView).poolForNode oBv.toNat
    fsteps_straight
    refine wp_loop_same1 (fun k => onr.a1.toNat - k.toNat)
      (fun k => k.toNat ≤ onr.a1.toNat ∧
        ∀ j < k.toNat,
          (match opool[onr.a0.toNat + j]?, cpool[cnr.a0.toNat + 1 + j]? with
           | some pk, some lk => lk == pk
           | _, _ => false) = true)
      (fun _ k ih ⟨hkLe, hprev⟩ => ?_)
      (fun _ hJL => by
        fsteps_straight
        exact hJL 0#32 ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
    fsteps_straight; refine wp_ld_nr_a1 hmOnode rfl ?_; fsteps_straight
    fguard_split hkLt' hkGe'
    · have hkLt : k.toNat < onr.a1.toNat := by rwa [hoa1] at hkLt'
      fsteps_straight; refine wp_ld_nr_a0 hmOnode rfl ?_; fsteps_straight
      have hoIdxLt : onr.a0.toNat + k.toNat < opool.size := pool_idx_lt hopoolLe hkLt
      refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add_u32_eq hoa0) hoIdxLt ?_
      fsteps_straight
      have h1kLt : 1 + k.toNat < cnr.a1.toNat := by
        rw [hclenEq, Nat.add_comm 1]; exact Nat.add_lt_add_right hkLt 1
      have hcIdxLt : cnr.a0.toNat + 1 + k.toNat < cpool.size :=
        Nat.add_assoc cnr.a0.toNat 1 k.toNat ▸ pool_idx_lt hcpoolLe h1kLt
      refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add1_add_u32_eq hca0) hcIdxLt ?_
      fsteps_straight; fguard_ok herr0 => heqPk
      have heqPkU : ((cpool[cnr.a0.toNat + 1 + k.toNat]'hcIdxLt) ==
          (opool[onr.a0.toNat + k.toNat]'hoIdxLt)) = true :=
        beq_iff_eq.mpr (UInt32.toBitVec_inj.mp heqPk)
      have hk1 := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hkLt onr.a1.toBitVec.isLt)
      fsteps_straight
      exact ih (k + (1 : Val i32)) (by rw [hk1]; exact sub_succ_lt hkLt)
        ⟨hk1 ▸ hkLt, hk1 ▸ forall_lt_succ hprev (by
          rw [Array.getElem?_eq_getElem hoIdxLt, Array.getElem?_eq_getElem hcIdxLt]; exact heqPkU)⟩
    · have hkGe : onr.a1.toNat ≤ k.toNat := by rwa [hoa1] at hkGe'
      have hkEq : k.toNat = onr.a1.toNat := Nat.le_antisymm hkLe hkGe
      fsteps_straight
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold dagTseitinNaryB; rw [hcnr, hopcU16]; dsimp only
      dsimp only [opool, cpool] at hprev hl0At
      have hbadO : (onr.ar != .pooled || onr.op != NodeOp.or.toUInt16 ||
          cnr.a1.toNat != onr.a1.toNat + 1) = false := by
        rw [hoarP, hoopOr, hclenEq]; simp [bne]
      rw [ite_eq_right (by rw [hbadC]; decide), hl0At]; dsimp only
      rw [ite_eq_right (by decide), ite_eq_left (by decide), huL0]; dsimp only
      rw [hoNeId, Bool.true_and, show (UInt32.ofBitVec oBv).toNat = oBv.toNat from rfl, honr]
      dsimp only; rw [ite_eq_right (by rw [hbadO]; decide)]
      exact List.all_eq_true.mpr fun j hj => hprev j (hkEq ▸ List.mem_range.mp hj)

/-! ## 5. `cpc_check_tseitin_wp` -/

private theorem step_rd_bounds {certPtr pos : BitVec 64} {stepOff nP nA len : Nat} (k : Nat)
    (hcertFit : certPtr.toNat + len < 2 ^ 64)
    (hnextEnd : 4 * (stepOff / 4 + pos.toNat + 4 + nP + nA) ≤ len)
    (hkLe : k + 1 ≤ 4 + nP + nA) :
    (pos + BitVec.ofNat 64 k).toNat = pos.toNat + k ∧
    4 * (stepOff / 4 + (pos.toNat + k)) + 4 ≤ len := by
  have hle1 : stepOff / 4 + pos.toNat + (k + 1) ≤ stepOff / 4 + pos.toNat + 4 + nP + nA := by
    rw [Nat.add_assoc (stepOff / 4 + pos.toNat) 4 nP,
      Nat.add_assoc (stepOff / 4 + pos.toNat) (4 + nP) nA]
    exact Nat.add_le_add_left hkLe _
  have hbnd : 4 * (stepOff / 4 + (pos.toNat + k)) + 4 ≤ len := by
    rw [← Nat.mul_succ, ← Nat.add_assoc, Nat.succ_eq_add_one,
      Nat.add_assoc (stepOff / 4 + pos.toNat) k 1]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 hle1) hnextEnd
  have hsumLe : pos.toNat + k < 2 ^ 64 := by
    have h1 : pos.toNat + k ≤ 4 * (stepOff / 4 + (pos.toNat + k)) + 4 :=
      Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ 4))
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 hbnd)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k pos.toNat) hsumLe
  refine ⟨?_, hbnd⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64, Nat.mod_eq_of_lt hsumLe]

private theorem wp_call_step_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} (stepOff idx : Nat) {R : Mem 64 → Prop}
    (hm : (bytes certPtr cert ⋆ R) m) (hstep4 : stepOff % 4 = 0)
    (hsub : aBase.val = certPtr + BitVec.ofNat 64 stepOff) (haIdx : aIdx.val.toNat = idx)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hbnd : 4 * (stepOff / 4 + idx) + 4 ≤ cert.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + idx)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  have hm4 : 4 * (stepOff / 4) = stepOff := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstep4)
  apply wp_call_of_spec; dsimp only [vals]
  refine hRd32 _ m _ X ⟨certPtr, cert, stepOff / 4, R, hm4.symm ▸ hsub, hfit, haIdx ▸ hbnd, hm, ?_⟩
  change wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + aIdx.val.toNat)), ())) m
  rwa [haIdx]

private theorem wp_ld_stepHdr_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {addr : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr sh.toBytes ⋆ R) m) (ha : a.val = addr + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ 16) (hslice : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (sh.toBytes_length.symm ▸ hoff)
    (by rw [sh.toBytes_length]; decide) hslice hk

private theorem array_toList_len1 {α : Type} {a : Array α} (h1 : a.size = 1) :
    a.toList = [a[0]'(h1 ▸ Nat.zero_lt_one)] := by
  cases h : a.toList with
  | nil => have := congrArg List.length h; simp [h1] at this
  | cons x xs =>
    have hlen := congrArg List.length h
    simp only [Array.length_toList, h1, List.length_cons] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen.symm)
    subst hxs
    have h0 : a.toList[0]? = some x := by rw [h]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (h1 ▸ Nat.zero_lt_one)] at h0
    rw [Option.some.inj h0]

private theorem args_toList_len2 {s : StepRec} (h2 : s.args.size = 2) :
    s.args.toList = [s.args[0]'(h2 ▸ by decide), s.args[1]'(h2 ▸ by decide)] := by
  rcases h : s.args.toList with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · have := congrArg List.length h; simp [h2] at this
  · have := congrArg List.length h; simp [h2] at this
  · have hlen := congrArg List.length h
    simp only [Array.length_toList, h2, List.length_cons] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj hlen.symm))
    subst hxs
    have h0 : s.args.toList[0]? = some x := by rw [h]; rfl
    have h1 : s.args.toList[1]? = some y := by rw [h]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (h2 ▸ by decide)] at h0
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (h2 ▸ by decide)] at h1
    rw [Option.some.inj h0, Option.some.inj h1]

private def wpTseitinBranch (Γ : Env) (Q : Post [i64]) (X : XPost) (m : Mem 64)
    (clausal : Bool) :
    List (BitVec 64) → List (BitVec 32) → Expr Val Cont [i64] → Prop
  | v64s, v32s, .let_ op k => op.wp fun r => wpTseitinBranch Γ Q X m clausal v64s v32s (k r)
  | v :: v64s, v32s, .load (.bits 64) _ k => wpTseitinBranch Γ Q X m clausal v64s v32s (k v)
  | v64s, v :: v32s, .load (.bits 32) _ k => wpTseitinBranch Γ Q X m clausal v64s v32s (k v)
  | v64s, v32s, .jnz _ _ f => wpTseitinBranch Γ Q X m clausal v64s v32s f
  | _, _, .group (sig := [[]]) bs entry =>
    let J0 : Cont [] := fun _ _ => True
    if clausal then
      match bs (J0, ()) with | .cons b0 _ => wp Γ Q X (b0 ()) m
    else
      let rec peelFast : Expr Val Cont [i64] → Prop
        | .let_ op k => op.wp fun r => peelFast (k r)
        | .jnz _ t _ => peelFast t
        | .group (sig := [[]]) bs1 _ =>
          match bs1 (J0, ()) with | .cons b1 _ => wp Γ Q X (b1 ()) m
        | e => wp Γ Q X e m
      peelFast (entry (J0, ()))
  | _, _, e => wp Γ Q X e m

section TseitinTopHelpers

variable {Γ : Env} {workPtr stepBase pos : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
  {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workLen : BitVec 64}
  {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
  {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}

private theorem tseitin_fast_wp
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms)
    (hfast : s.header.opc = StepOp.cnfAndPos.toUInt16 ∧ s.header.nPrem = 1 ∧
      (s.header.nArg = 1 ∨ s.header.nArg = 2))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawTseitinStepOk p c s premTerms) → Q (r, ()) m) :
    let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)
    wpTseitinBranch Γ Q X m false [in0Ptr, certPtr]
      [sh.opc_flags, sh.concl, sh.n_prem, sh.n_arg]
      (cpc_check_tseitin_body Val Cont (workPtr, stepBase, pos, ())) := by
  dsimp only
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, hcertFit, _, _, _, _, _, _, _, _, hstFactOff, _, _, hfactCapGe,
     hstep4, _, hnextEnd, hhdrMatch, hsPremSz, hsArgSz, hpremAt, hargAt⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, _, hconclW, _, hnArgW⟩
  rcases hact with ⟨hctx, _, _, _, _, _, _, hfactBnd, _, _, _, _, _, hprems⟩
  have hinv := rawDagCtx_inv hctx
  have hnP : p.nodes.size = p.header.nNodes.toNat := hinv.2.2.2.2.2.2.1
  have hnC : c.nodesX.size = c.header.nNodesX.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmDag := sep_dag_front hm
  have hmCertOnly := sep_cert_front hm
  let factBase := workPtr + BitVec.ofNat 64 wl.factOff
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  rcases cpcWork_focus_fact hm with ⟨_, hmFact⟩
  have hopcLo : 0x0040 ≤ s.header.opc.toNat := by rw [hfast.1]; decide
  have hopcHi : s.header.opc.toNat ≤ 0x0054 := by rw [hfast.1]; decide
  have hshNa12 : sh.n_arg = 1#32 ∨ sh.n_arg = 2#32 := by
    rcases hfast.2.2 with h1 | h2
    · rw [hnArgW] at h1; exact Or.inl (congrArg UInt32.toBitVec h1)
    · rw [hnArgW] at h2; exact Or.inr (congrArg UInt32.toBitVec h2)
  have hpremsSz1 : s.prems.size = 1 := by rw [hsPremSz, hfast.2.1]; rfl
  have hnPrem1 : s.header.nPrem.toNat = 1 := by rw [hfast.2.1]; rfl
  rcases rawResolvePrems?_one_of_active hpremsSz1 hfactCapGe hfactBnd hprems with
    ⟨hpfLtF, _, haTidLtHdr, hptEq⟩
  have h0Prem : 0 < s.prems.size := hpremsSz1 ▸ Nat.zero_lt_one
  have haTidLtNodes : (ws.fact[(s.prems[0]'h0Prem).toNat]'hpfLtF).toNat <
      p.nodes.size + c.nodesX.size := by rw [hnP, hnC]; exact haTidLtHdr
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_body, wpTseitinBranch, wpTseitinBranch.peelFast,
     Op.wp, OpCode.wp, vals, Bool.false_eq_true, ↓reduceIte]
  fsteps_straight
  refine wp_load_state_u64 48 hmSt rfl (by decide) ws.state.slice_fact_off ?_
  rw [hstFactOff]; fsteps_straight
  have hrd4 := step_rd_bounds 4 hcertFit hnextEnd
    (by rw [hnPrem1]; exact Nat.le_add_right 5 _)
  refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 4) hmCertOnly hstep4 hstepBase
    hrd4.1 hcertFit hrd4.2 ?_
  let prem0W := u32AtBytes cert (stepOff / 4 + (pos.toNat + 4))
  have hprem0Eq : prem0W = (s.prems[0]'h0Prem).toNat := by
    rw [hpremAt 0 h0Prem, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp [prem0W]; congr 1
  have hprem0BvN : (BitVec.ofNat 32 prem0W).toNat = prem0W := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hprem0LtF : prem0W < ws.fact.length := by rw [hprem0Eq]; exact hpfLtF
  have hfactAddr :
      (workPtr + BitVec.ofNat 64 wl.factOff) +
        (BitVec.setWidth 64 (BitVec.ofNat 32 prem0W)) * (4 : Val i64) =
      factBase + BitVec.ofNat 64 (4 * prem0W) := by
    dsimp only [factBase]; congr 1
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.ofNat 32 prem0W) * 4#64).toNat = _
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hprem0BvN, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mul_comm]
  fsteps_straight
  refine wp_load_array32 hmFact hfactAddr hprem0LtF ?_
  let aBv := ws.fact[prem0W]'hprem0LtF
  let aTid := UInt32.ofBitVec aBv
  have haBvEq : aBv = ws.fact[(s.prems[0]'h0Prem).toNat]'hpfLtF := by dsimp [aBv]; congr 1
  have hptA : premTerms = [aTid] := by rw [hptEq, ← haBvEq]
  have haBvLtNodes : aBv.toNat < p.nodes.size + c.nodesX.size := by rw [haBvEq]; exact haTidLtNodes
  refine wp_join_same (ts := [i32])
    (fun xs => s.args.toList = [UInt32.ofNat xs.1.toNat] ∨
      s.args.toList = [aTid, UInt32.ofNat xs.1.toNat])
    (fun _ ⟨cIdx, ⟨⟩⟩ hargsOk => ?_)
    (fun _ hJC => by
      fsteps_straight
      fguard_split hna1 hnaNe1
      · have hargs1 : s.args.size = 1 := by rw [hsArgSz, hnArgW, hna1]; rfl
        have hna1N : s.header.nArg.toNat = 1 := by rw [hnArgW, hna1]; rfl
        have hrd5 := step_rd_bounds 5 hcertFit hnextEnd (by rw [hnPrem1, hna1N]; decide)
        fsteps_straight
        refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 5) hmCertOnly hstep4 hstepBase
          hrd5.1 hcertFit hrd5.2 ?_
        let w5 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 5))
        have hw5N : (BitVec.ofNat 32 w5).toNat = w5 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
        have ha0W : s.args[0]'(hargs1 ▸ Nat.zero_lt_one) =
            UInt32.ofNat (BitVec.ofNat 32 w5).toNat := by
          rw [hw5N, hargAt 0 (hargs1 ▸ Nat.zero_lt_one), hnPrem1]
          dsimp only [w5, stepOff]; rw [Nat.add_zero, Nat.add_assoc]
        fsteps_straight
        exact hJC (_, ()) (Or.inl (by rw [array_toList_len1 hargs1, ha0W]))
      · have hna2 : sh.n_arg = 2#32 := hshNa12.resolve_left hnaNe1
        have hargs2 : s.args.size = 2 := by rw [hsArgSz, hnArgW, hna2]; rfl
        have hna2N : s.header.nArg.toNat = 2 := by rw [hnArgW, hna2]; rfl
        have hrd5 := step_rd_bounds 5 hcertFit hnextEnd (by rw [hnPrem1, hna2N]; decide)
        fsteps_straight
        refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 5) hmCertOnly hstep4 hstepBase
          hrd5.1 hcertFit hrd5.2 ?_
        fsteps_straight; fguard_ok herr0 => harg0Eq
        let w5 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 5))
        have ha0W : s.args[0]'(hargs2 ▸ by decide) = aTid := by
          rw [hargAt 0 (hargs2 ▸ by decide), hnPrem1, Nat.add_zero,
            Nat.add_assoc (stepOff / 4) pos.toNat, Nat.add_assoc pos.toNat 4 1]
          dsimp [aTid, aBv]; rw [← harg0Eq]
          apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
          change (UInt32.ofNat w5).toNat = (BitVec.ofNat 32 w5).toNat
          rw [UInt32.toNat_ofNat', BitVec.toNat_ofNat]
        have hrd6 := step_rd_bounds 6 hcertFit hnextEnd (by rw [hnPrem1, hna2N]; decide)
        fsteps_straight
        refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 6) hmCertOnly hstep4 hstepBase
          hrd6.1 hcertFit hrd6.2 ?_
        let w6 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 6))
        have hw6N : (BitVec.ofNat 32 w6).toNat = w6 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
        have ha1W : s.args[1]'(hargs2 ▸ by decide) = UInt32.ofNat (BitVec.ofNat 32 w6).toNat := by
          rw [hw6N, hargAt 1 (hargs2 ▸ by decide), hnPrem1]
          dsimp only [w6, stepOff]
          rw [Nat.add_assoc (stepOff / 4 + pos.toNat) 4 1,
            Nat.add_assoc (stepOff / 4 + pos.toNat) 5 1, Nat.add_assoc (stepOff / 4) pos.toNat 6]
        fsteps_straight
        exact hJC (_, ()) (Or.inr (by rw [args_toList_len2 hargs2, ha0W, ha1W])))
  rcases cpc_rawDagCtx_node_lookup hctx haBvLtNodes with ⟨haBnd, haD, anr, hanr⟩
  have hanb := nodeRec_bounds_of_rawDagCtx hctx haD hanr; dsimp only at hanb
  rcases hanb with ⟨_, _, _, _, haa0, haa1, _, haop, haar, _, _, _, _, hapoolB, _, _, _⟩
  rcases raw_op_ar_iff haop haar with ⟨_, haopWant, haar2Iff, haar3Iff⟩
  refine wp_call_node_addr_focus hAddr aBv.toNat hctx.1 rfl rfl rfl haBnd hmDag fun _ hmAnode => ?_
  fsteps_straight; refine wp_ld_nr_opar hmAnode rfl ?_; fsteps_straight
  refine wp_ld_nr_opar hmAnode rfl ?_; fsteps_straight; fguard_ok herr0 => haopEq
  have haopAnd : anr.op = NodeOp.and.toUInt16 := (haopWant 0x0009#32 (by decide)).mp haopEq
  fsteps_straight
  fguard_split har2Eq _
  · have haar2 : anr.ar = .inline2 := haar2Iff.mp har2Eq
    fsteps_straight; fguard_ok herr0 => hcLt2
    refine wp_join_same (ts := [i32])
      (fun xs => xs.1 = (if cIdx.toNat = 0 then anr.a0 else anr.a1).toBitVec)
      (fun _ ⟨ch, ⟨⟩⟩ hchEq => by
        refine wp_ret_join1 fun _ hJT => ?_
        fsteps_straight
        fguard_split hchEqC _
        · have hchConcl : (if cIdx.toNat = 0 then anr.a0 else anr.a1) = s.header.concl := by
            dsimp only at hchEq; rw [hchEq] at hchEqC; rw [hconclW]
            exact UInt32.toBitVec_inj.mp hchEqC
          fsteps_straight
          refine hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => ⟨hopcLo, hopcHi, Or.inl ⟨hfast.1,
            aTid, cIdx.toNat, hptA, hargsOk, ?_⟩⟩)
          change match (⟨p, c⟩ : DagView).nodeRec? aBv.toNat with | some anr => _ | none => False
          rw [hanr]; exact ⟨haopAnd, Or.inl ⟨haar2, hcLt2, hchConcl⟩⟩
        · fsteps_straight; exact hJT 0#64 herr0)
      (fun _ hJCh => by
        fsteps_straight
        fguard_split hc0Eq hc0Ne
        · have hc0 : cIdx.toNat = 0 := by rw [hc0Eq]; rfl
          refine wp_ld_nr_a0 hmAnode rfl ?_; fsteps_straight
          exact hJCh (_, ()) (by simp [hc0, haa0])
        · have hcNe0 : cIdx.toNat ≠ 0 := fun h0 => hc0Ne (BitVec.eq_of_toNat_eq h0)
          fsteps_straight; refine wp_ld_nr_a1 hmAnode rfl ?_; fsteps_straight
          exact hJCh (_, ()) (by simp [hcNe0, haa1]))
  · fsteps_straight; fguard => har3Eq _; rotate_left; · fsteps_straight; exact herr0
    have haar3 : anr.ar = .pooled := haar3Iff.mp har3Eq
    have hapoolLe : anr.a0.toNat + anr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode aBv.toNat).size := (hapoolB haar3).1
    fsteps_straight; refine wp_ld_nr_a1 hmAnode rfl ?_; fsteps_straight; fguard_ok herr0 => hcLtA1'
    have hcLtA1 : cIdx.toNat < anr.a1.toNat := by rwa [haa1] at hcLtA1'
    refine wp_call_pool_base_ctx hPoolBase aBv.toNat hctx hmDag rfl rfl rfl ?_
    refine wp_ret_join1 fun _ hJT => ?_
    refine wp_ld_nr_a0 hmAnode rfl ?_; fsteps_straight
    let apool := (⟨p, c⟩ : DagView).poolForNode aBv.toNat
    have haIdxLt : anr.a0.toNat + cIdx.toNat < apool.size := pool_idx_lt hapoolLe hcLtA1
    refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_u32_eq haa0) haIdxLt ?_
    fsteps_straight
    fguard_split hchEqC _
    · have hchConcl : apool[anr.a0.toNat + cIdx.toNat]'haIdxLt = s.header.concl := by
        rw [hconclW]; exact UInt32.toBitVec_inj.mp hchEqC
      fsteps_straight
      refine hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => ⟨hopcLo, hopcHi, Or.inl ⟨hfast.1,
        aTid, cIdx.toNat, hptA, hargsOk, ?_⟩⟩)
      change match (⟨p, c⟩ : DagView).nodeRec? aBv.toNat with | some anr => _ | none => False
      rw [hanr]
      refine ⟨haopAnd, Or.inr ⟨haar3, hcLtA1, ?_⟩⟩
      change apool[anr.a0.toNat + cIdx.toNat]? = some s.header.concl
      rw [Array.getElem?_eq_getElem haIdxLt, hchConcl]
    · fsteps_straight; exact hJT 0#64 herr0

private theorem tseitin_clausal_wp
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (h2Lit : Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec)
    (hNary : Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec)
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms)
    (hopcLo : 0x0040 ≤ s.header.opc.toNat) (hopcHi : s.header.opc.toNat ≤ 0x0054)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawTseitinStepOk p c s premTerms) → Q (r, ()) m) :
    let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)
    wpTseitinBranch Γ Q X m true [in0Ptr, certPtr]
      [sh.opc_flags, sh.concl, sh.n_prem, sh.n_arg]
      (cpc_check_tseitin_body Val Cont (workPtr, stepBase, pos, ())) := by
  dsimp only
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhdrMatch, _, _, _, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨hopcU16, hopcNat, _, hconclW, _, _⟩
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, _, _, _, _, hconclLtHdr, _⟩
  have hinv := rawDagCtx_inv hctx
  have hnP : p.nodes.size = p.header.nNodes.toNat := hinv.2.2.2.2.2.2.1
  have hnC : c.nodesX.size = c.header.nNodesX.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmDag := sep_dag_front hm
  have hopc16 : (sh.opc_flags &&& (65535 : BitVec 32)).toNat < 2 ^ 16 := by
    change (sh.opc_flags &&& 0xFFFF#32).toNat < 2 ^ 16
    rw [← hopcNat]; exact s.header.opc.toBitVec.isLt
  have hopcW' : UInt16.ofNat (lift2 (fun {n} x1 x2 => x1 &&& x2) (fun x1 x2 => x1 && x2)
      (Ty.bits 32) (stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)).opc_flags
      (65535 : Val i32)).toNat = s.header.opc := hopcU16.symm
  have hconclLtNodes : sh.concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hnP, hnC]; rw [hconclW] at hconclLtHdr; exact hconclLtHdr
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_body, wpTseitinBranch, Op.wp, OpCode.wp, vals, lift2, Arg.val, i32,
     ↓reduceIte]
  rcases cpc_rawDagCtx_node_lookup hctx hconclLtNodes with ⟨hcBnd, hcD, cnr, hcnr⟩
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcD hcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0, hca1, _, hcop, hcar, _, _, _, hcin2B, hcpoolB, _, _, _⟩
  rcases raw_op_ar_iff hcop hcar with ⟨_, hcopWant, hcar2Iff, hcar3Iff⟩
  let craw := rawNodeRec in0 cert sh.concl.toNat
  have hcnrAt : (⟨p, c⟩ : DagView).nodeRec? s.header.concl.toNat = some cnr := by rwa [hconclW]
  refine wp_call_node_addr_focus hAddr sh.concl.toNat hctx.1 rfl rfl rfl hcBnd hmDag
    fun _ hmCnode => ?_
  fsteps_straight; refine wp_ld_nr_opar hmCnode rfl ?_; fsteps_straight
  refine wp_ld_nr_opar hmCnode rfl ?_; fsteps_straight; fguard_ok herr0 => hcopEq
  have hcopOr : cnr.op = NodeOp.or.toUInt16 := (hcopWant 0x000A#32 (by decide)).mp hcopEq
  fsteps_straight
  fguard_split hcar2Eq _
  · have hcar2 : cnr.ar = .inline2 := hcar2Iff.mp hcar2Eq
    have hl01Lt : cnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
        cnr.a1.toNat < p.nodes.size + c.nodesX.size := by
      rcases hcin2B hcar2 with hdt | ⟨_, h0, h1⟩
      · exfalso; have h := hdt.1; rw [hcopOr] at h; cases h
      · exact ⟨Nat.lt_trans h0 hconclLtNodes, Nat.lt_trans h1 hconclLtNodes⟩
    refine wp_ld_nr_a0 hmCnode rfl ?_; fsteps_straight; refine wp_ld_nr_a1 hmCnode rfl ?_
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h2Lit
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctx, by rw [hca0]; exact hl01Lt.1, by rw [hca1]; exact hl01Lt.2, hopc16, hmDag,
      fun r2 _ hr2Ok => ?_⟩
    fsteps_straight
    fguard_split hr2One _
    · have h2ok := hr2Ok hr2One; rw [hopcW', hca0, hca1] at h2ok
      fsteps_straight
      exact hQ 1#64 (Or.inr rfl) fun _ =>
        ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inl ⟨hcar2, Or.inl h2ok⟩⟩⟩
    · rcases cpc_rawDagCtx_node_lookup hctx hl01Lt.2 with ⟨hrBnd, hrD, rnr, hrnr⟩
      have hrnb := nodeRec_bounds_of_rawDagCtx hctx hrD hrnr; dsimp only at hrnb
      rcases hrnb with ⟨_, _, _, _, hra0, hra1, _, hrop, hrar, _, _, _, hrin2B, _, _, _, _⟩
      rcases raw_op_ar_iff hrop hrar with ⟨hropArIff, _, _⟩
      refine wp_call_node_addr_focus hAddr cnr.a1.toNat hctx.1 rfl rfl
        (by dsimp [Arg.val]; rw [hca1]; rfl) hrBnd hmDag fun _ hmRnode => ?_
      fsteps_straight; refine wp_ld_nr_opar hmRnode rfl ?_; fsteps_straight
      fguard => hropA _; rotate_left; · fsteps_straight; exact herr0
      rcases (hropArIff NodeOp.or.toUInt16 .inline2).mp hropA with ⟨hrar2, hropOr⟩
      have hr01Lt : rnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
          rnr.a1.toNat < p.nodes.size + c.nodesX.size := by
        rcases hrin2B hrar2 with hdt | ⟨_, h0, h1⟩
        · exfalso; have h := hdt.1; rw [hropOr] at h; cases h
        · exact ⟨Nat.lt_trans h0 hl01Lt.2, Nat.lt_trans h1 hl01Lt.2⟩
      refine wp_ld_nr_a0 hmRnode rfl ?_; fsteps_straight
      refine wp_ld_nr_a1 hmRnode rfl ?_; fsteps_straight
      refine wp_call_3lit_pack h3Lit hctx hmDag rfl rfl rfl hca0
        (by dsimp [Arg.val]; rw [hra0, hra1]) hl01Lt.1 hr01Lt.1 hr01Lt.2 hopc16
        fun r3 hr301 hr3Ok => ?_
      fsteps_straight
      refine hQ r3 hr301 fun hr31 => ?_
      have h3ok := hr3Ok hr31; dsimp only [Arg.val] at h3ok; rw [hopcW'] at h3ok
      exact ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr,
        Or.inl ⟨hcar2, Or.inr ⟨rnr, hrnr, hrar2, hropOr, h3ok⟩⟩⟩⟩
  · fsteps_straight; fguard => hcar3Eq _; rotate_left; · fsteps_straight; exact herr0
    have hcar3 : cnr.ar = .pooled := hcar3Iff.mp hcar3Eq
    rcases hcpoolB hcar3 with ⟨hcpoolLe, hdtU | ⟨_, _, hcChLt⟩⟩
    · exfalso; have h := hdtU.1; rw [hcopOr] at h; cases h
    let cpool := (⟨p, c⟩ : DagView).poolForNode sh.concl.toNat
    have hcpoolEq : (⟨p, c⟩ : DagView).poolForNode s.header.concl.toNat = cpool := by
      rw [hconclW]; rfl
    refine wp_call_pool_base_ctx hPoolBase sh.concl.toNat hctx hmDag rfl rfl rfl ?_
    refine wp_ld_nr_a0 hmCnode rfl ?_; fsteps_straight
    refine wp_ld_nr_a1 hmCnode rfl ?_; fsteps_straight
    have hi0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
      rw [hca0, bv32_setWidth64_toNat]; rfl
    fguard_split hclen2' _
    · have hclen2 : cnr.a1 = 2 := UInt32.toBitVec_inj.mp (by rw [← hca1]; exact hclen2')
      have hlen2N : cnr.a1.toNat = 2 := by rw [hclen2]; rfl
      have hcpLe2 : cnr.a0.toNat + 2 ≤ cpool.size := hlen2N ▸ hcpoolLe
      have h0L : cnr.a0.toNat < cpool.size := pool_idx0_lt hcpLe2 (by decide)
      have h1L : cnr.a0.toNat + 1 < cpool.size := pool_idx_lt hcpLe2 (by decide)
      fsteps_straight
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl hi0N h0L ?_; fsteps_straight
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_imm_eq 1 hca0 (by decide)) h1L ?_
      have hl0Lt : (cpool[cnr.a0.toNat]'h0L).toNat < p.nodes.size + c.nodesX.size :=
        pool_child0_lt hcpLe2 (by decide) hconclLtNodes (hlen2N ▸ hcChLt)
      have hl1Lt : (cpool[cnr.a0.toNat + 1]'h1L).toNat < p.nodes.size + c.nodesX.size :=
        pool_child_lt hcpLe2 (by decide) hconclLtNodes (hlen2N ▸ hcChLt)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h2Lit
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctx, hl0Lt, hl1Lt, hopc16, hmDag, fun r2 hr201 hr2Ok => ?_⟩
      fsteps_straight; refine hQ r2 hr201 fun hr21 => ?_
      have h2ok := hr2Ok hr21; rw [hopcW'] at h2ok
      exact ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inr ⟨hcar3, Or.inl ⟨hclen2,
        _, _, hcpoolEq.symm ▸ Array.getElem?_eq_getElem h0L,
        hcpoolEq.symm ▸ Array.getElem?_eq_getElem h1L, h2ok⟩⟩⟩⟩
    · refine wp_join0_same_unit (fun _ => by
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNary
        refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
          hctx, hconclLtNodes, hopc16, hmDag, fun rn hrn01 hrnOk => ?_⟩
        fsteps_straight; refine hQ rn hrn01 fun hrn1 => ?_
        have hnok := hrnOk hrn1; rw [hopcW'] at hnok
        have hnok' : dagTseitinNaryB ⟨p, c⟩ s.header.opc s.header.concl.toNat = true := by
          rwa [hconclW]
        exact ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inr ⟨hcar3, Or.inr (Or.inr hnok')⟩⟩⟩)
        fun _ hJnary => ?_
      fsteps_straight; fguard => hclen3' _; rotate_left; · fsteps_straight; exact hJnary
      have hclen3 : cnr.a1 = 3 := UInt32.toBitVec_inj.mp (by rw [← hca1]; exact hclen3')
      have hlen3N : cnr.a1.toNat = 3 := by rw [hclen3]; rfl
      have hcpLe3 : cnr.a0.toNat + 3 ≤ cpool.size := hlen3N ▸ hcpoolLe
      have h0L : cnr.a0.toNat < cpool.size := pool_idx0_lt hcpLe3 (by decide)
      have h1L : cnr.a0.toNat + 1 < cpool.size := pool_idx_lt hcpLe3 (by decide)
      have h2L : cnr.a0.toNat + 2 < cpool.size := pool_idx_lt hcpLe3 (by decide)
      fsteps_straight
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl hi0N h0L ?_; fsteps_straight
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_imm_eq 1 hca0 (by decide)) h1L ?_
      fsteps_straight
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_imm_eq 2 hca0 (by decide)) h2L ?_
      have hl0Lt : (cpool[cnr.a0.toNat]'h0L).toNat < p.nodes.size + c.nodesX.size :=
        pool_child0_lt hcpLe3 (by decide) hconclLtNodes (hlen3N ▸ hcChLt)
      have hl1Lt : (cpool[cnr.a0.toNat + 1]'h1L).toNat < p.nodes.size + c.nodesX.size :=
        pool_child_lt hcpLe3 (by decide) hconclLtNodes (hlen3N ▸ hcChLt)
      have hl2Lt : (cpool[cnr.a0.toNat + 2]'h2L).toNat < p.nodes.size + c.nodesX.size :=
        pool_child_lt hcpLe3 (by decide) hconclLtNodes (hlen3N ▸ hcChLt)
      fsteps_straight
      refine wp_call_3lit_pack h3Lit hctx hmDag rfl rfl rfl rfl rfl hl0Lt hl1Lt hl2Lt hopc16
        fun r3 _ hr3Ok => ?_
      fsteps_straight; fguard => hr3One _; rotate_left; · fsteps_straight; exact hJnary
      have h3ok := hr3Ok hr3One; dsimp only [Arg.val] at h3ok; rw [hopcW'] at h3ok
      fsteps_straight
      exact hQ 1#64 (Or.inr rfl) fun _ =>
        ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inr ⟨hcar3,
          Or.inr (Or.inl ⟨hclen3, _, _, _, hcpoolEq.symm ▸ Array.getElem?_eq_getElem h0L,
            hcpoolEq.symm ▸ Array.getElem?_eq_getElem h1L,
            hcpoolEq.symm ▸ Array.getElem?_eq_getElem h2L, h3ok⟩)⟩⟩⟩

end TseitinTopHelpers

public theorem cpc_check_tseitin_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (h2Lit : Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec)
    (hNary : Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec) :
    ∀ xs m Q X, cpcCheckTseitinSpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F,
     hstepBase, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, _, _, _, _,
     _, hshEnd, _, hhdrMatch, _, _, _, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨hopcU16, hopcNat, _, _, hnPremW, hnArgW⟩
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat)
    hshEnd (len_le64 hcertFit) (sep_cert_front hm)
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  have h4posLt : 4 * pos.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ stepOff) (Nat.le_trans (Nat.le_add_right _ 16) hshEnd))
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq h4posLt, BitVec.add_assoc, ← BitVec.ofNat_add]
  dsimp only [Func.wp, cpc_check_tseitin_body]
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt rfl (by decide) ws.state.slice_cert_ptr ?_; fsteps_straight
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  fsteps_straight
  refine wp_ld_stepHdr_u32 4 hmSh (congrArg (· + 4#64) hshAddr) (by decide) sh.slice_concl ?_
  fsteps_straight
  refine wp_ld_stepHdr_u32 8 hmSh (congrArg (· + 8#64) hshAddr) (by decide) sh.slice_n_prem ?_
  fsteps_straight
  refine wp_ld_stepHdr_u32 12 hmSh (congrArg (· + 12#64) hshAddr) (by decide) sh.slice_n_arg ?_
  rw [hstIn0, hstCert]; fsteps_straight
  fguard_ok herr0 => hge40; fsteps_straight
  fguard_ok herr0 => hle54
  have hopcLo : 0x0040 ≤ s.header.opc.toNat := by rw [hopcNat]; exact hge40
  have hopcHi : s.header.opc.toNat ≤ 0x0054 := by rw [hopcNat]; exact hle54
  refine wp_join0_same_unit (fun _ =>
    tseitin_clausal_wp (stepBase := stepBase) (X := X) hRd32 hAddr hPoolBase
      h2Lit h3Lit hNary hact hopcLo hopcHi hm hQ) fun _ hJclausal => ?_
  fsteps_straight; fguard => hopcA' _; rotate_left; · fsteps_straight; exact hJclausal
  have hopcA : s.header.opc = StepOp.cnfAndPos.toUInt16 := by
    rw [hopcU16, show (stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)).opc_flags &&&
      0xFFFF#32 = 0x0040#32 from hopcA']; rfl
  fsteps_straight; fguard => hnp1' _; rotate_left; · fsteps_straight; exact hJclausal
  have hnp1 : s.header.nPrem = 1 := by rw [hnPremW, hnp1']; rfl
  refine wp_join0_same (s.header.nArg = 1 ∨ s.header.nArg = 2)
    (fun _ hna12 => tseitin_fast_wp hRd32 hAddr hPoolBase hstepBase hact
      ⟨hopcA, hnp1, hna12⟩ hm hQ)
    fun _ hJfast => by
      fsteps_straight
      fguard_split hna1' _
      · have hna1 : s.header.nArg = 1 := by rw [hnArgW, hna1']; rfl
        fsteps_straight; exact hJfast (Or.inl hna1)
      · fsteps_straight
        fguard_split hna2' _
        · have hna2 : s.header.nArg = 2 := by rw [hnArgW, hna2']; rfl
          fsteps_straight; exact hJfast (Or.inr hna2)
        · fsteps_straight; exact hJclausal

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
