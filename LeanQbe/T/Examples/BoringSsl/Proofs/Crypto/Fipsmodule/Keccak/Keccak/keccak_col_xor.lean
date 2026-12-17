/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `keccak_col_xor`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem wpRoInd_let_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {ts : List Ty} {op : Op Val (t :: ts)} {k : Tup Val (t :: ts) → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (h : op.wp (fun vs => wpRoInd ro Γ Ψ Q X (k vs) m)) :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m := h

private theorem wpRoInd_load_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {a : Arg Val i64} {v : Val t} {k : Val t → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hld : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load t a k) m := ⟨v, hld, hk⟩

private theorem wpGenRo_ct_let_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {t : Ty} {ts : List Ty} {op : Op Val (t :: ts)}
    {k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (h : op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧
      wpGenRo ro ObsSem.ct Γ Ψ Q X (k vs) m tr)) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.let_ op k) m tr := h

private theorem wpGenRo_ct_load_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {t : Ty} {a : Arg Val i64} {v : Val t}
    {k : Val t → Expr Val (ContG LeakTrace) rs} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (hld : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X (k v) m (tr ++ [.load t a.val])) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.load t a k) m tr := ⟨v, hld, hk⟩

private theorem col_off (x : BitVec 64) (hx : x.toNat < 5) (c : Nat) (hc : c ≤ 20) :
    (x + BitVec.ofNat 64 c) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (x.toNat + c)) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x.toNat + c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * (x.toNat + c) < 2 ^ 64), Nat.mul_comm]

private theorem col_off0 (x : BitVec 64) (hx : x.toNat < 5) :
    x * (8 : BitVec 64) = BitVec.ofNat 64 (8 * x.toNat) := by
  have h := col_off x hx 0 (by decide); simpa using h

private theorem col_off5 (x : BitVec 64) (hx : x.toNat < 5) :
    (x + (5 : BitVec 64)) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (x.toNat + 5)) :=
  col_off x hx 5 (by decide)

private theorem col_off10 (x : BitVec 64) (hx : x.toNat < 5) :
    (x + (10 : BitVec 64)) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (x.toNat + 10)) :=
  col_off x hx 10 (by decide)

private theorem col_off15 (x : BitVec 64) (hx : x.toNat < 5) :
    (x + (15 : BitVec 64)) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (x.toNat + 15)) :=
  col_off x hx 15 (by decide)

private theorem col_off20 (x : BitVec 64) (hx : x.toNat < 5) :
    (x + (20 : BitVec 64)) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (x.toNat + 20)) :=
  col_off x hx 20 (by decide)

/-- WP soundness proof for `keccak_col_xor` against `keccakColXorSpec`. -/
public theorem keccak_col_xor_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, keccakColXorSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ keccak_col_xor_body xs m Q X := by
  rintro ⟨stPtr, x, ⟨⟩⟩ m Q X ⟨st, R, hstL, hxLt, hm, hQ⟩
  unfold Func.wpRoInd keccak_col_xor_body
  dsimp only
  have h0 := col_off0 x hxLt; have h5 := col_off5 x hxLt; have h10 := col_off10 x hxLt
  have h15 := col_off15 x hxLt; have h20 := col_off20 x hxLt
  have hl0 := load_array64_at ro x.toNat (by rw [hstL]; omega) hm
  have hl5 := load_array64_at ro (x.toNat + 5) (by rw [hstL]; omega) hm
  have hl10 := load_array64_at ro (x.toNat + 10) (by rw [hstL]; omega) hm
  have hl15 := load_array64_at ro (x.toNat + 15) (by rw [hstL]; omega) hm
  have hl20 := load_array64_at ro (x.toNat + 20) (by rw [hstL]; omega) hm
  repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64])
  refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [h0]; exact hl0) ?_
  repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64])
  refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [h5]; exact hl5) ?_
  repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64])
  refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [h10]; exact hl10) ?_
  repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64])
  refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [h15]; exact hl15) ?_
  repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64])
  refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [h20]; exact hl20) ?_
  repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64])
  dsimp only [wpRoInd, vals, Arg.val]
  have hgd : ∀ k (hk : k < 25), st[k]'(by rw [hstL]; exact hk) = st.getD k 0#64 := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hstL]; exact hk)]; rfl
  rw [hgd x.toNat (by omega), hgd (x.toNat + 5) (by omega), hgd (x.toNat + 10) (by omega),
      hgd (x.toNat + 15) (by omega), hgd (x.toNat + 20) (by omega)]
  exact hQ

/-- Public-only leakage trace for `keccak_col_xor(state, x)`. -/
public def keccakColXorLeak (stPtr : BitVec 64) (x : Nat) : LeakTrace :=
  [0, 5, 10, 15, 20].map fun off => .load i64 (stPtr + BitVec.ofNat 64 (8 * (x + off)))

/-- `keccak_col_xor` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`). -/
public theorem keccak_col_xor_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ keccak_col_xor_body
      (Pub := BitVec 64 × BitVec 64) (Sec := List (BitVec 64) × Mem 64)
      (fun pub _ => (pub.1, pub.2, ()))
      (fun _ sec => sec.2)
      (fun pub sec =>
        pub.2.toNat < 5 ∧ sec.1.length = 25 ∧ ∃ R, (array64 pub.1 sec.1 ⋆ R) sec.2)
      (fun pub => keccakColXorLeak pub.1 pub.2.toNat) := by
  intro ⟨stPtr, x⟩ ⟨st, m⟩ tr₀ ⟨hxLt, hstL, ⟨R, hm⟩⟩
  dsimp only at hxLt hstL hm
  unfold Func.wpGenRo keccak_col_xor_body
  dsimp only
  have h0 := col_off0 x hxLt; have h5 := col_off5 x hxLt; have h10 := col_off10 x hxLt
  have h15 := col_off15 x hxLt; have h20 := col_off20 x hxLt
  have hl0 := load_array64_at ro x.toNat (by rw [hstL]; omega) hm
  have hl5 := load_array64_at ro (x.toNat + 5) (by rw [hstL]; omega) hm
  have hl10 := load_array64_at ro (x.toNat + 10) (by rw [hstL]; omega) hm
  have hl15 := load_array64_at ro (x.toNat + 15) (by rw [hstL]; omega) hm
  have hl20 := load_array64_at ro (x.toNat + 20) (by rw [hstL]; omega) hm
  repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
    lift2, i64]; refine ⟨by decide, ?_⟩)
  refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [h0]; exact hl0) ?_
  dsimp only [Arg.val]; rw [h0]
  repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
    lift2, i64]; refine ⟨by decide, ?_⟩)
  refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [h5]; exact hl5) ?_
  dsimp only [Arg.val]; rw [h5]
  repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
    lift2, i64]; refine ⟨by decide, ?_⟩)
  refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [h10]; exact hl10) ?_
  dsimp only [Arg.val]; rw [h10]
  repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
    lift2, i64]; refine ⟨by decide, ?_⟩)
  refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [h15]; exact hl15) ?_
  dsimp only [Arg.val]; rw [h15]
  repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
    lift2, i64]; refine ⟨by decide, ?_⟩)
  refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [h20]; exact hl20) ?_
  dsimp only [Arg.val]; rw [h20]
  repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
    lift2, i64]; refine ⟨by decide, ?_⟩)
  dsimp only [wpGenRo]
  simp [keccakColXorLeak, List.append_assoc]

#assert_std3 keccak_col_xor_wp
#assert_std3 keccak_col_xor_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
