/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.bssl_memcpy_u8
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.bssl_memzero_u8
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.bssl_ct_memeq
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.bssl_ct_zero_mask
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.bssl_store_u16_be
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.bssl_store_u64_be
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Subsystem Proof Hub for `BoringSsl.Crypto.Mem` (`Proofs.Crypto.Mem`)

Upward-only hub re-exporting all `6` per-function FrameCalc V2.9 functional and DOIT CT proofs
for `Src.Crypto.Mem` (`bssl_memcpy_u8`, `bssl_memzero_u8`, `bssl_ct_memeq`, `bssl_ct_zero_mask`,
`bssl_store_u16_be`, `bssl_store_u64_be`) and certifying `specs_nodup`, `specs_noExit`,
`specs_sigs`, `bssl_mem_doit`, and `mem_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem

private theorem table_hit {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hn : e.name = fn.name) (ha : e.as = fn.as) (hr : e.rs = fn.rs)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    e.cast ha hr xs m Q X :=
  h.elim (fun ⟨_, h⟩ => h) (fun ⟨hne, _⟩ => absurd ⟨hn, ha, hr⟩ hne)

private theorem table_miss {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hne : (e.name == fn.name) = false) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    {X : XPost} (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    Env.ofTable rest fn.name fn.as fn.rs xs m Q X :=
  h.elim (fun ⟨h1, _⟩ => by simp [h1.1] at hne) (fun ⟨_, h2⟩ => h2)

public theorem specs_nodup (ro : RoState) :
    ((Spec.Crypto.Mem.specs ro).map SpecEntry.name).Nodup := by
  change (["bssl_memcpy_u8", "bssl_memzero_u8", "bssl_ct_memeq", "bssl_ct_zero_mask",
    "bssl_store_u16_be", "bssl_store_u64_be"] : List Sym).Nodup
  decide

public theorem specs_noExit (ro : RoState) :
    (Spec.Crypto.Mem.specs ro).all SpecEntry.noExit = true := rfl

public theorem specs_sigs (ro : RoState) :
    (Spec.Crypto.Mem.specs ro).map SpecEntry.sig = bssl_mem_fns.map Fn.sig := rfl

public theorem bssl_mem_doit : bssl_mem_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Subsystem bundle soundness: every function in `Src.Crypto.Mem.bssl_mem_fns` satisfies its
canonical contract in `Spec.Crypto.Mem.specs ro`. -/
public theorem mem_ok (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ fn ∈ bssl_mem_fns, ∀ xs m Q X,
      Env.ofTable (Spec.Crypto.Mem.specs ro) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  intro fn hfn xs m Q X hspec
  simp only [bssl_mem_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bssl_memcpy_u8_wp ro Γ Ψ xs m Q X (table_hit rfl rfl rfl hspec)
  · exact bssl_memzero_u8_wp ro Γ Ψ xs m Q X (table_hit rfl rfl rfl (table_miss rfl hspec))
  · exact bssl_ct_memeq_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl hspec)))
  · exact bssl_ct_zero_mask_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl hspec))))
  · exact bssl_store_u16_be_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl hspec)))))
  · exact bssl_store_u64_be_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl hspec))))))

#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 specs_sigs
#assert_std3 bssl_mem_doit
#assert_std3 mem_ok

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
