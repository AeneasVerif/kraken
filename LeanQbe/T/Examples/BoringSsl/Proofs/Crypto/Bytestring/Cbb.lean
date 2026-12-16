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
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_init_fixed
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.cbb_get_base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.cbb_on_error
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_flush
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_discard_child
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.cbb_add_length_prefixed
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_add_u8_length_prefixed
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_add_u16_length_prefixed
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_add_u24_length_prefixed
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_add_bytes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_add_u8
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_add_u16
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_add_u24
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.bssl_cbb_finish
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Subsystem Proof Hub for `BoringSsl.Crypto.Bytestring.Cbb`

Upward-only hub re-exporting all `14` per-function FrameCalc V2.9 proofs for
`Src.Crypto.Bytestring.Cbb` (root & child `CBB`, arbitrary-depth `CbbChildChain`, zero
`region 0#64 1`) and certifying `specs_nodup`, `specs_noExit`, `specs_sigs`, `bssl_cbb_doit`,
and `cbb_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb

private theorem cbb_hit {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hn : e.name = fn.name) (ha : e.as = fn.as) (hr : e.rs = fn.rs)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    e.cast ha hr xs m Q X :=
  h.elim (fun ⟨_, h⟩ => h) (fun ⟨hne, _⟩ => absurd ⟨hn, ha, hr⟩ hne)

private theorem cbb_miss {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hne : (e.name == fn.name) = false) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    {X : XPost} (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    Env.ofTable rest fn.name fn.as fn.rs xs m Q X :=
  h.elim (fun ⟨h1, _⟩ => by simp [h1.1] at hne) (fun ⟨_, h2⟩ => h2)

public theorem specs_nodup (ro : RoState) :
    ((Spec.Crypto.Bytestring.Cbb.specs ro).map SpecEntry.name).Nodup := by
  change (["bssl_cbb_init_fixed", "cbb_get_base", "cbb_on_error", "bssl_cbb_flush",
    "bssl_cbb_discard_child", "cbb_add_length_prefixed", "bssl_cbb_add_u8_length_prefixed",
    "bssl_cbb_add_u16_length_prefixed", "bssl_cbb_add_u24_length_prefixed", "bssl_cbb_add_bytes",
    "bssl_cbb_add_u8", "bssl_cbb_add_u16", "bssl_cbb_add_u24", "bssl_cbb_finish"] : List Sym).Nodup
  decide

public theorem specs_noExit (ro : RoState) :
    (Spec.Crypto.Bytestring.Cbb.specs ro).all SpecEntry.noExit = true := rfl

public theorem specs_sigs (ro : RoState) :
    (Spec.Crypto.Bytestring.Cbb.specs ro).map SpecEntry.sig = bssl_cbb_fns.map Fn.sig := rfl

public theorem bssl_cbb_doit : bssl_cbb_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Subsystem bundle soundness: every function in `Src.Crypto.Bytestring.Cbb.bssl_cbb_fns`
satisfies its canonical contract in `Spec.Crypto.Bytestring.Cbb.specs ro`. -/
public theorem cbb_ok (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMem : Γ.Sat (Spec.Crypto.Mem.specs ro))
    (hCbb : Γ.Sat (Spec.Crypto.Bytestring.Cbb.specs ro)) :
    ∀ fn ∈ bssl_cbb_fns, ∀ xs m Q X,
      Env.ofTable (Spec.Crypto.Bytestring.Cbb.specs ro) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  have hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro) :=
    hMem.has (e := ⟨"bssl_memcpy_u8", [i64, i64, i64], [], bsslMemcpyU8Spec ro, true⟩)
      (by simp [Spec.Crypto.Mem.specs]) (by xfree)
  have hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec :=
    hMem.has (e := ⟨"bssl_memzero_u8", [i64, i64], [], bsslMemzeroU8Spec, true⟩)
      (by simp [Spec.Crypto.Mem.specs]) (by xfree)
  have hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec :=
    hCbb.has (e := ⟨"cbb_get_base", [i64], [i64], bsslCbbGetBaseSpec, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbb.specs]) (by xfree)
  have hOnErr : Γ.Has "cbb_on_error" bsslCbbOnErrorSpec :=
    hCbb.has (e := ⟨"cbb_on_error", [i64], [], bsslCbbOnErrorSpec, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbb.specs]) (by xfree)
  have hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec :=
    hCbb.has (e := ⟨"bssl_cbb_flush", [i64], [i32], bsslCbbFlushSpec, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbb.specs]) (by xfree)
  have hAddLp : Γ.Has "cbb_add_length_prefixed" bsslCbbAddLenPrefixedSpec :=
    hCbb.has (e := ⟨"cbb_add_length_prefixed", [i64, i64, i8], [i32], bsslCbbAddLenPrefixedSpec,
        true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbb.specs]) (by xfree)
  have hAddBytes : Γ.Has "bssl_cbb_add_bytes" (bsslCbbAddBytesSpec ro) :=
    hCbb.has (e := ⟨"bssl_cbb_add_bytes", [i64, i64, i64], [i32], bsslCbbAddBytesSpec ro, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbb.specs]) (by xfree)
  intro fn hfn xs m Q X hspec
  simp only [bssl_cbb_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bssl_cbb_init_fixed_wp ro Γ Ψ hZero xs m Q X (cbb_hit rfl rfl rfl hspec)
  · exact cbb_get_base_wp ro Γ Ψ xs m Q X (cbb_hit rfl rfl rfl (cbb_miss rfl hspec))
  · exact cbb_on_error_wp ro Γ Ψ hGetBase xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl hspec)))
  · exact bssl_cbb_flush_wp ro Γ Ψ hGetBase hOnErr xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl hspec))))
  · exact bssl_cbb_discard_child_wp ro Γ Ψ hGetBase xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl hspec)))))
  · exact cbb_add_length_prefixed_wp ro Γ Ψ hFlush hGetBase hZero xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl hspec))))))
  · exact bssl_cbb_add_u8_length_prefixed_wp ro Γ Ψ hAddLp xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl hspec)))))))
  · exact bssl_cbb_add_u16_length_prefixed_wp ro Γ Ψ hAddLp xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl hspec))))))))
  · exact bssl_cbb_add_u24_length_prefixed_wp ro Γ Ψ hAddLp xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl hspec)))))))))
  · exact bssl_cbb_add_bytes_wp ro Γ Ψ hFlush hGetBase hMemcpy xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl hspec))))))))))
  · exact bssl_cbb_add_u8_wp ro Γ Ψ hAddBytes xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
          (cbb_miss rfl hspec)))))))))))
  · exact bssl_cbb_add_u16_wp ro Γ Ψ hAddBytes xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
          (cbb_miss rfl (cbb_miss rfl hspec))))))))))))
  · exact bssl_cbb_add_u24_wp ro Γ Ψ hFlush hOnErr hAddBytes xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
          (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl hspec)))))))))))))
  · exact bssl_cbb_finish_wp ro Γ Ψ hFlush xs m Q X
      (cbb_hit rfl rfl rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
        (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl
          (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl (cbb_miss rfl hspec))))))))))))))

#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 specs_sigs
#assert_std3 bssl_cbb_doit
#assert_std3 cbb_ok

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
