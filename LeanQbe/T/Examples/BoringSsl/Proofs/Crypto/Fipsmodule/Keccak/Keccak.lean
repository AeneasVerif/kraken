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
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_rotl64
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_col_xor
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_theta
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_chi
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_f1600
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_init
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_xor_bytes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_read_bytes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_absorb
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.keccak_finalize
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_squeeze
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_oneshot
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Subsystem Proof Hub for `BoringSsl.Crypto.Fipsmodule.Keccak` (`Proofs.Crypto.Fipsmodule.Keccak`)

Upward-only hub re-exporting all `12` per-function FrameCalc V2.9 functional and DOIT CT
(`ObsSem.ct`) proofs for `Src.Crypto.Fipsmodule.Keccak.Keccak` (`keccak_rotl64`, `keccak_col_xor`,
`keccak_theta`, `keccak_chi`, `bssl_keccak_f1600`, `bssl_keccak_init`, `keccak_xor_bytes`,
`keccak_read_bytes`, `bssl_keccak_absorb`, `keccak_finalize`, `bssl_keccak_squeeze`,
`bssl_keccak_oneshot`) and certifying `specs_nodup`, `specs_noExit`, `specs_sigs`,
`bssl_keccak_doit`, and `keccak_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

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
    ((Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro).map SpecEntry.name).Nodup := by
  change (["keccak_rotl64", "keccak_col_xor", "keccak_theta", "keccak_chi", "bssl_keccak_f1600",
    "bssl_keccak_init", "keccak_xor_bytes", "keccak_read_bytes", "bssl_keccak_absorb",
    "keccak_finalize", "bssl_keccak_squeeze", "bssl_keccak_oneshot"] : List Sym).Nodup
  decide

public theorem specs_noExit (ro : RoState) :
    (Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro).all SpecEntry.noExit = true := rfl

public theorem specs_sigs (ro : RoState) :
    (Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro).map SpecEntry.sig =
      bssl_keccak_fns.map Fn.sig := rfl

public theorem bssl_keccak_doit : bssl_keccak_fns.all fnIsDoitSafe = true := by decide +kernel

/-- Every `.rodata` layout extending `bssl_keccak_rodata` satisfies `KeccakRoMem ro` (certifying
byte-for-byte identity of `k_keccak_{rc,pi_idx,rho_rot}` against `Ref.MlKem768`). -/
public theorem bssl_keccak_roOk {ro : RoState} {R_ext : Mem 64 → Prop}
    (hPack : (rodataMem ro.addr bssl_keccak_rodata ⋆ R_ext) ro.mem) :
    KeccakRoMem ro := by
  have mk : ∀ (i : Nat) (hi : i < bssl_keccak_rodata.length) (nm : Sym) (bs : List UInt8),
      (bssl_keccak_rodata[i]'hi).name = nm →
      (bssl_keccak_rodata[i]'hi).evalBytes = bs →
      ∃ p R, ro.addr nm = some p ∧ (Eq (bs.At p) ⋆ R) ro.mem := by
    intro i hi nm bs hnm hbs
    have hmem : bssl_keccak_rodata[i]'hi ∈ bssl_keccak_rodata := List.getElem_mem hi
    obtain ⟨m1, m2, hu, hd, hm1, _⟩ := sep_iff.mp hPack
    obtain ⟨p, R1, hAddr, _, _, _, hAt⟩ := rodataMem_lookup hmem hm1
    rw [hnm] at hAddr; rw [hbs] at hAt
    have hfull : (Eq (bs.At p) ⋆ (R1 ⋆ Eq m2)) ro.mem := by
      have hs : ((Eq (bs.At p) ⋆ R1) ⋆ Eq m2) ro.mem :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hAt, rfl⟩
      rwa [sep_assoc] at hs
    exact ⟨p, R1 ⋆ Eq m2, hAddr, hfull⟩
  exact ⟨mk 0 (by decide) "k_keccak_rc" keccakRcBytes rfl (by decide),
    mk 1 (by decide) "k_keccak_pi_idx" keccakPiIdxBytes rfl (by decide),
    mk 2 (by decide) "k_keccak_rho_rot" keccakRhoRotBytes rfl (by decide)⟩

/-- Subsystem bundle soundness: every function in
`Src.Crypto.Fipsmodule.Keccak.Keccak.bssl_keccak_fns`
satisfies its canonical contract in `Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro` under any
environment `Γ` providing the internal Keccak specs and `bssl_memzero_u8`. -/
public theorem keccak_ok (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRotl : Γ.Has "keccak_rotl64" keccakRotl64Spec)
    (hCol : Γ.Has "keccak_col_xor" keccakColXorSpec)
    (hTheta : Γ.Has "keccak_theta" (keccakThetaSpec ro))
    (hChi : Γ.Has "keccak_chi" (keccakChiSpec ro))
    (hF1600 : Γ.Has "bssl_keccak_f1600" (bsslKeccakF1600Spec ro))
    (hInit : Γ.Has "bssl_keccak_init" bsslKeccakInitSpec)
    (hXor : Γ.Has "keccak_xor_bytes" (keccakXorBytesSpec ro))
    (hRead : Γ.Has "keccak_read_bytes" keccakReadBytesSpec)
    (hAbs : Γ.Has "bssl_keccak_absorb" (bsslKeccakAbsorbSpec ro))
    (hFin : Γ.Has "keccak_finalize" (keccakFinalizeSpec ro))
    (hSqz : Γ.Has "bssl_keccak_squeeze" (bsslKeccakSqueezeSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ fn ∈ bssl_keccak_fns, ∀ xs m Q X,
      Env.ofTable (Spec.Crypto.Fipsmodule.Keccak.Keccak.specs ro) fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  intro fn hfn xs m Q X hspec
  simp only [bssl_keccak_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keccak_rotl64_wp ro Γ Ψ xs m Q X (table_hit rfl rfl rfl hspec)
  · exact keccak_col_xor_wp ro Γ Ψ xs m Q X (table_hit rfl rfl rfl (table_miss rfl hspec))
  · exact keccak_theta_wp ro Γ Ψ hCol hRotl xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl hspec)))
  · exact keccak_chi_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl hspec))))
  · exact bssl_keccak_f1600_wp ro Γ Ψ hRotl hTheta hChi xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl hspec)))))
  · exact bssl_keccak_init_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl hspec))))))
  · exact keccak_xor_bytes_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl hspec)))))))
  · exact keccak_read_bytes_wp ro Γ Ψ xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl hspec))))))))
  · exact bssl_keccak_absorb_wp ro Γ Ψ hXor hF1600 xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl hspec)))))))))
  · exact keccak_finalize_wp ro Γ Ψ hF1600 xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl
          (table_miss rfl hspec))))))))))
  · exact bssl_keccak_squeeze_wp ro Γ Ψ hFin hF1600 hRead xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl
          (table_miss rfl (table_miss rfl hspec)))))))))))
  · exact bssl_keccak_oneshot_wp ro Γ Ψ hInit hAbs hSqz hZero xs m Q X
      (table_hit rfl rfl rfl (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl
        (table_miss rfl (table_miss rfl (table_miss rfl (table_miss rfl
          (table_miss rfl (table_miss rfl (table_miss rfl hspec))))))))))))

#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 specs_sigs
#assert_std3 bssl_keccak_doit
#assert_std3 bssl_keccak_roOk
#assert_std3 keccak_ok

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
