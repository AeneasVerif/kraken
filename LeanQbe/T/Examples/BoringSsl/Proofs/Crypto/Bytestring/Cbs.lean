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
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_init
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_get_u8
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_get_u16
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_get_u24
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_get_bytes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_get_u8_len_prefixed
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_get_u16_len_prefixed
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.bssl_cbs_get_u24_len_prefixed
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Subsystem Proof Hub for `BoringSsl.Crypto.Bytestring.Cbs`

Upward-only hub re-exporting all `8` per-function FrameCalc V2.9 proofs for
`Src.Crypto.Bytestring.Cbs` (including all `3` atomic-rollback `len_prefixed` readers) and
certifying `specs_nodup`, `specs_noExit`, `specs_sigs`, `bssl_cbs_doit`, and `cbs_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs

private theorem cbs_hit {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hn : e.name = fn.name) (ha : e.as = fn.as) (hr : e.rs = fn.rs)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    e.cast ha hr xs m Q X :=
  h.elim (fun ⟨_, h⟩ => h) (fun ⟨hne, _⟩ => absurd ⟨hn, ha, hr⟩ hne)

private theorem cbs_miss {e : SpecEntry} {rest : List SpecEntry} {fn : Fn}
    (hne : (e.name == fn.name) = false) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    {X : XPost} (h : Env.ofTable (e :: rest) fn.name fn.as fn.rs xs m Q X) :
    Env.ofTable rest fn.name fn.as fn.rs xs m Q X :=
  h.elim (fun ⟨h1, _⟩ => by simp [h1.1] at hne) (fun ⟨_, h2⟩ => h2)

public theorem specs_nodup (ro : RoState) :
    ((Spec.Crypto.Bytestring.Cbs.specs ro).map SpecEntry.name).Nodup := by
  change (["bssl_cbs_init", "bssl_cbs_get_u8", "bssl_cbs_get_u16", "bssl_cbs_get_u24",
    "bssl_cbs_get_bytes", "bssl_cbs_get_u8_len_prefixed", "bssl_cbs_get_u16_len_prefixed",
    "bssl_cbs_get_u24_len_prefixed"] : List Sym).Nodup
  decide

public theorem specs_noExit (ro : RoState) :
    (Spec.Crypto.Bytestring.Cbs.specs ro).all SpecEntry.noExit = true := rfl

public theorem specs_sigs (ro : RoState) :
    (Spec.Crypto.Bytestring.Cbs.specs ro).map SpecEntry.sig = bssl_cbs_fns.map Fn.sig := rfl

public theorem bssl_cbs_doit : bssl_cbs_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Subsystem bundle soundness: every function in `Src.Crypto.Bytestring.Cbs.bssl_cbs_fns`
satisfies its canonical contract in `Spec.Crypto.Bytestring.Cbs.specs ro` under `Γ.Sat`. -/
public theorem cbs_ok (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSat : Γ.Sat (Spec.Crypto.Bytestring.Cbs.specs ro)) :
    ∀ fn ∈ bssl_cbs_fns, ∀ xs m Q X,
      Env.ofTable (Spec.Crypto.Bytestring.Cbs.specs ro) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  have hGetU8 : Γ.Has "bssl_cbs_get_u8" (bsslCbsGetU8Spec ro) :=
    hSat.has (e := ⟨"bssl_cbs_get_u8", [i64, i64], [i32], bsslCbsGetU8Spec ro, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbs.specs]) (by xfree)
  have hGetU16 : Γ.Has "bssl_cbs_get_u16" (bsslCbsGetU16Spec ro) :=
    hSat.has (e := ⟨"bssl_cbs_get_u16", [i64, i64], [i32], bsslCbsGetU16Spec ro, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbs.specs]) (by xfree)
  have hGetU24 : Γ.Has "bssl_cbs_get_u24" (bsslCbsGetU24Spec ro) :=
    hSat.has (e := ⟨"bssl_cbs_get_u24", [i64, i64], [i32], bsslCbsGetU24Spec ro, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbs.specs]) (by xfree)
  have hGetBytes : Γ.Has "bssl_cbs_get_bytes" bsslCbsGetBytesSpec :=
    hSat.has (e := ⟨"bssl_cbs_get_bytes", [i64, i64, i64], [i32], bsslCbsGetBytesSpec, true⟩)
      (by simp [Spec.Crypto.Bytestring.Cbs.specs]) (by xfree)
  intro fn hfn xs m Q X hspec
  simp only [bssl_cbs_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bssl_cbs_init_wp ro Γ Ψ xs m Q X (cbs_hit rfl rfl rfl hspec)
  · exact bssl_cbs_get_u8_wp ro Γ Ψ xs m Q X (cbs_hit rfl rfl rfl (cbs_miss rfl hspec))
  · exact bssl_cbs_get_u16_wp ro Γ Ψ xs m Q X
      (cbs_hit rfl rfl rfl (cbs_miss rfl (cbs_miss rfl hspec)))
  · exact bssl_cbs_get_u24_wp ro Γ Ψ xs m Q X
      (cbs_hit rfl rfl rfl (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl hspec))))
  · exact bssl_cbs_get_bytes_wp ro Γ Ψ xs m Q X
      (cbs_hit rfl rfl rfl (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl hspec)))))
  · exact bssl_cbs_get_u8_len_prefixed_wp ro Γ Ψ hGetU8 hGetBytes xs m Q X
      (cbs_hit rfl rfl rfl (cbs_miss rfl (cbs_miss rfl
        (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl hspec))))))
  · exact bssl_cbs_get_u16_len_prefixed_wp ro Γ Ψ hGetU16 hGetBytes xs m Q X
      (cbs_hit rfl rfl rfl (cbs_miss rfl (cbs_miss rfl
        (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl hspec)))))))
  · exact bssl_cbs_get_u24_len_prefixed_wp ro Γ Ψ hGetU24 hGetBytes xs m Q X
      (cbs_hit rfl rfl rfl (cbs_miss rfl (cbs_miss rfl
        (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl (cbs_miss rfl hspec))))))))

#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 specs_sigs
#assert_std3 bssl_cbs_doit
#assert_std3 cbs_ok

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
