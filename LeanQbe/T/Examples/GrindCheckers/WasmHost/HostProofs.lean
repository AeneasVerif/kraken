/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.WasmHost.HostProgram
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.WasmHost.HostProofs`: Polymorphic TOCTOU WP Proof (`<= std3`)

Proves ONCE for all Paradigm C self-certifying `grind` solvers (`Linarith`, `Cutsat`, `CommRing`,
`AC`):
1. Structural call-renaming preservation (`renameCallsFunc_wf`, `renameCallsFunc_callsOk`,
   `renameCallsFunc_wp`).
2. `grind_wasm_host_wp`: polymorphic FrameCalc WP soundness of `grind_wasm_solve_and_check_bytes`
   for ANY `PostProp : List UInt8 → Prop`, proving strict TOCTOU separation (`prob` and
   `checker_work` live inside `WasmMemInv`'s host frame `R` during untrusted guest execution).
3. `mkGrindWasmHostMod_ok`: `ModuleOk` for `mkGrindWasmHostMod entryName guestName checkerName`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.WasmHost

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Structural Call-Renaming Preservation (`Wf`, `callsOk`, `wp`) -/

mutual
private theorem renameCallsExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (ren : Sym → Sym)
    {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs} (hwf : Wf G D e₁ e₂) :
    Wf G D (renameCallsExpr ren e₁) (renameCallsExpr ren e₂) := by
  cases hwf with
  | let_ hop hk => exact .let_ hop (fun x y => renameCallsExpr_wf ren (hk x y))
  | roAddr sym hk => exact .roAddr sym (fun x y => renameCallsExpr_wf ren (hk x y))
  | fnAddr sym hk => exact .fnAddr (ren sym) (fun x y => renameCallsExpr_wf ren (hk x y))
  | load t ha hk => exact .load t ha (fun x y => renameCallsExpr_wf ren (hk x y))
  | store hv ha hk => exact .store hv ha (renameCallsExpr_wf ren hk)
  | call f ha hk => exact .call (ren f) ha (fun x y => renameCallsExpr_wf ren (hk x y))
  | callTable tbl hidx ha hk =>
    exact .callTable { tbl with targets := tbl.targets.map ren } hidx ha
      (fun x y => renameCallsExpr_wf ren (hk x y))
  | callInd hfn ha hk =>
    exact .callInd hfn ha (fun x y => renameCallsExpr_wf ren (hk x y))
  | stackalloc size align hbody hk =>
    exact .stackalloc size align (fun p₁ p₂ d₁ d₂ => renameCallsExpr_wf ren (hbody p₁ p₂ d₁ d₂))
      (fun x y => renameCallsExpr_wf ren (hk x y))
  | jnz hc ht he => exact .jnz hc (renameCallsExpr_wf ren ht) (renameCallsExpr_wf ren he)
  | jump hj ha => exact .jump hj ha
  | ret hvs => exact .ret hvs
  | exit f ha => exact .exit f ha
  | hlt => exact .hlt
  | group hb hk =>
    exact .group (fun j1 j2 => renameCallsBlocks_wf ren (hb j1 j2))
      (fun j1 j2 => renameCallsExpr_wf ren (hk j1 j2))

private theorem renameCallsBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (ren : Sym → Sym)
    {sig : List (List Ty)} {b₁ : Blocks V₁ L₁ rs sig} {b₂ : Blocks V₂ L₂ rs sig}
    (hwf : WfB G D b₁ b₂) :
    WfB G D (renameCallsBlocks ren b₁) (renameCallsBlocks ren b₂) := by
  cases hwf with
  | nil => exact .nil
  | cons hb hbs =>
    exact .cons (fun x y => renameCallsExpr_wf ren (hb x y)) (renameCallsBlocks_wf ren hbs)
end

/-- `renameCallsFunc` preserves PHOAS well-formedness `Func.Wf`. -/
private theorem renameCallsFunc_wf {as rs : List Ty} (ren : Sym → Sym) {f : Func as rs}
    (hwf : f.Wf) : (renameCallsFunc ren f).Wf :=
  fun V₁ V₂ L₁ L₂ x₁ x₂ => renameCallsExpr_wf ren (hwf V₁ V₂ L₁ L₂ x₁ x₂)

mutual
private theorem renameCallsExpr_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (ren : Sym → Sym) :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed exits →
    (renameCallsExpr ren e).callsOk (allowed.map fun s => (ren s.1, s.2.1, s.2.2)) exits
  | .let_ _ k, h => renameCallsExpr_callsOk ren (k (Tup.units _)) h
  | .roAddr _ k, h | .fnAddr _ k, h => renameCallsExpr_callsOk ren (k ()) h
  | .load _ _ k, h => renameCallsExpr_callsOk ren (k ()) h
  | .store _ _ k, h => renameCallsExpr_callsOk ren k h
  | .call f _ k _, ⟨hm, hk⟩ =>
    ⟨List.mem_map.mpr ⟨(f, _, _), hm, rfl⟩, renameCallsExpr_callsOk ren (k (Tup.units _)) hk⟩
  | .callTable tbl _ _ k, ⟨hm, hk⟩ =>
    ⟨fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      exact List.mem_map.mpr ⟨(f, _, _), hm f hf, rfl⟩,
     renameCallsExpr_callsOk ren (k (Tup.units _)) hk⟩
  | .callInd _ _ k, h => renameCallsExpr_callsOk ren (k (Tup.units _)) h
  | .stackalloc _ _ body k, ⟨hb, hk⟩ =>
    ⟨renameCallsExpr_callsOk ren (body () ()) hb, renameCallsExpr_callsOk ren (k (Tup.units _)) hk⟩
  | .jnz _ t e, ⟨ht, he⟩ =>
    ⟨renameCallsExpr_callsOk ren t ht, renameCallsExpr_callsOk ren e he⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group bodies k, ⟨hb, hk⟩ =>
    ⟨renameCallsBlocks_callsOk ren (bodies (Tup.units _)) hb,
     renameCallsExpr_callsOk ren (k (Tup.units _)) hk⟩

private theorem renameCallsBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (ren : Sym → Sym) :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed exits →
    (renameCallsBlocks ren bs).callsOk (allowed.map fun s => (ren s.1, s.2.1, s.2.2)) exits
  | _, .nil, _ => trivial
  | _, .cons b bs, h =>
    ⟨renameCallsExpr_callsOk ren (b (Tup.units _)) h.1, renameCallsBlocks_callsOk ren bs h.2⟩
end

/-- `renameCallsFunc` maps `callsOk` signatures pointwise via `ren`. -/
private theorem renameCallsFunc_callsOk {as rs : List Ty} {allowed : List SigEntry}
    {exits : List Sym} (ren : Sym → Sym) {f : Func as rs}
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    (renameCallsFunc ren f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      (allowed.map fun s => (ren s.1, s.2.1, s.2.2)) exits :=
  renameCallsExpr_callsOk ren _ hc

mutual
private theorem renameCallsExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (ren : Sym → Sym) :
    (e : Expr Val Cont rs) → ∀ m,
      wp (fun f as bs => Γ (ren f) as bs) Q X e m →
      wp Γ Q X (renameCallsExpr ren e) m
  | .let_ _ k, m, h =>
    Op.wp_mono (fun r hr => renameCallsExpr_wp ren (k r) m hr) h
  | .roAddr _ _, _, h | .fnAddr _ _, _, h | .callInd _ _ _, _, h => False.elim h
  | .load _ _ k, m, ⟨v, hv, hk⟩ => ⟨v, hv, renameCallsExpr_wp ren (k v) m hk⟩
  | .store _ _ k, _, ⟨hok, hk⟩ => ⟨hok, renameCallsExpr_wp ren k _ hk⟩
  | .call _ _ k _, _, ⟨P, E, hG, hP, hE⟩ =>
    ⟨P, E, hG, fun r m' hr => renameCallsExpr_wp ren (k r) m' (hP r m' hr), hE⟩
  | .callTable _ _ _ k, _, ⟨f, hget, P, E, hG, hP, hE⟩ =>
    ⟨ren f, by simp [hget], P, E, hG, fun r m' hr => renameCallsExpr_wp ren (k r) m' (hP r m' hr),
      hE⟩
  | .stackalloc _ _ body k, _, ⟨hok, hbody⟩ =>
    ⟨hok, fun p bs hal hlen m_all hm done hdone =>
      renameCallsExpr_wp ren (body p done) m_all
        (hbody p bs hal hlen m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
          hdone res m_out ⟨m', hm', renameCallsExpr_wp ren (k res) m' hk⟩)⟩
  | .jnz _ t e, m, ⟨ht, he⟩ =>
    ⟨fun hc => renameCallsExpr_wp ren t m (ht hc),
     fun hc => renameCallsExpr_wp ren e m (he hc)⟩
  | .jump _ _, _, h | .ret _, _, h | .exit _ _, _, h | .hlt, _, h => h
  | .group bodies k, m, h => fun Js hcl =>
    renameCallsExpr_wp ren (k Js) m (h Js (renameCallsBlocks_closed ren (bodies Js) Js hcl))

private theorem renameCallsBlocks_closed {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (ren : Sym → Sym) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (renameCallsBlocks ren bs) Js →
    Closed (fun f as bs => Γ (ren f) as bs) Q X bs Js
  | _, .nil, (), _ => trivial
  | _, .cons b bs, (_, Js), h =>
    ⟨fun xs m hw => h.1 xs m (renameCallsExpr_wp ren (b xs) m hw),
     renameCallsBlocks_closed ren bs Js h.2⟩
end

/-- `renameCallsFunc` pulls back any `Func.wp` along `Γ ∘ ren`. -/
private theorem renameCallsFunc_wp {as rs : List Ty} {Γ : Env} (ren : Sym → Sym)
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp (fun g as' bs' => Γ (ren g) as' bs') f xs m Q X) :
    Func.wp Γ (renameCallsFunc ren f) xs m Q X :=
  renameCallsExpr_wp ren (f Val Cont xs) m h

/-! ## 2. Arithmetic & Separation-Logic Helpers -/

private theorem bv64_sub_shr2_le (avail : BitVec 64) :
    (avail - (avail >>> (2 : BitVec 64))).toNat ≤ avail.toNat := by
  have hsh : (avail >>> (2 : BitVec 64)).toNat = avail.toNat / 4 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hle : (avail >>> (2 : BitVec 64)).toNat ≤ avail.toNat := by omega
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; omega

private theorem bv64_raw_cap_le (avail : BitVec 64) :
    ((avail - (avail >>> (2 : BitVec 64))) &&& 0xFFFFFFFFFFFF0000#64).toNat ≤ avail.toNat :=
  Nat.le_trans (bv64_and_mask_le _ _) (bv64_sub_shr2_le avail)

private theorem bv64_shr2_and_not7_le (x : BitVec 64) :
    ((x >>> (2 : BitVec 64)) &&& 0xFFFFFFFFFFFFFFF8#64).toNat ≤ x.toNat := by
  have h1 := bv64_and_mask_le (x >>> (2 : BitVec 64)) 0xFFFFFFFFFFFFFFF8#64
  have h2 : (x >>> (2 : BitVec 64)).toNat = x.toNat / 4 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem region_to_cell64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  rw [sep_iff] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem cell64_to_region {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : (region a 8 ⋆ R) m :=
  sep_mono (fun _ hc => cell_to_region (b := 8) hc) h

private theorem bytes_to_region_sep {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (bytes a bs ⋆ R) m) : (region a bs.length ⋆ R) m :=
  sep_mono (fun _ hb => bytes_to_region hb) h

private theorem region_to_bytes_len {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m :=
  region_sep_elim h

private theorem reassemble_work_bytes {workPtr memBase : BitVec 64}
    {wasmCap avail workLen : Nat} {v0 v1 v2 : BitVec 64}
    {wChk : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hmb : memBase = workPtr + 32#64)
    (h32 : 32 + avail = workLen)
    (hwc : wasmCap ≤ avail)
    (hwl : workLen ≤ 2 ^ 64)
    (hchkLen : wChk.length = avail - wasmCap)
    (hm : (cell64 workPtr v0 ⋆ cell64 (workPtr + 8#64) v1 ⋆ cell64 (workPtr + 16#64) v2 ⋆
      region (workPtr + 24#64) 8 ⋆ region memBase wasmCap ⋆
      bytes (memBase + BitVec.ofNat 64 wasmCap) wChk ⋆ R) m) :
    ∃ wb' : List UInt8, wb'.length = workLen ∧ (bytes workPtr wb' ⋆ R) m := by
  subst hmb
  let rs : List (BitVec 64 × Nat) :=
    [(workPtr, 8), (workPtr + 8#64, 8), (workPtr + 16#64, 8), (workPtr + 24#64, 8),
     (workPtr + 32#64, wasmCap),
     (workPtr + 32#64 + BitVec.ofNat 64 wasmCap, avail - wasmCap)]
  have hcon : SliceCarve.Contig workPtr rs := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, trivial⟩ <;> wnf_omega
  have hsum : (rs.map Prod.snd).sum = workLen := by simp [rs]; omega
  have hmSeq : (SliceCarve.regionSeq rs ⋆ R) m := by
    have h1 := cell64_to_region (by framecalc using hm : (cell64 workPtr v0 ⋆ _) m)
    have h2 := cell64_to_region (by framecalc using h1 : (cell64 (workPtr + 8#64) v1 ⋆ _) m)
    have h3 := cell64_to_region (by framecalc using h2 : (cell64 (workPtr + 16#64) v2 ⋆ _) m)
    have h4 := bytes_to_region_sep (by framecalc using h3 :
      (bytes (workPtr + 32#64 + BitVec.ofNat 64 wasmCap) wChk ⋆ _) m)
    rw [hchkLen] at h4
    dsimp only [rs, SliceCarve.regionSeq_cons, SliceCarve.regionSeq_nil]
    framecalc using h4
  exact region_to_bytes_len (SliceCarve.region_merge_many hcon hsum hwl hmSeq)

/-! ## 3. Polymorphic TOCTOU WP Proof (`grind_wasm_host_wp`) -/

private theorem grind_wasm_host_post_checker
    (Γ : Env) (PostProp : List UInt8 → Prop) (Q : Post [i64]) (X : XPost)
    (hChecker : ∀ xs m Q X, CheckerBytesSpec PostProp xs m Q X →
      Γ "grind_wasm_checker" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (probPtr probLen auxPtr workPtr memBase wasmCapBv memLen2
      certOffBv clen64 availBv : BitVec 64)
    (pb ab cb wChk wb : List UInt8) (R : Mem 64 → Prop) (m1 : Mem 64)
    (hplen : probLen.toNat = pb.length)
    (hplt : pb.length < 2 ^ 60)
    (hwlt : wb.length < 2 ^ 60)
    (hwl131 : 131104 ≤ wb.length)
    (havail : availBv.toNat = wb.length - 32)
    (hwcLe : wasmCapBv.toNat ≤ wb.length - 32)
    (hwcCap : wasmCapBv.toNat ≤ 0x40000000)
    (hco_cl_le : certOffBv.toNat + clen64.toNat ≤ wasmCapBv.toNat)
    (hwChkLen : wChk.length = wb.length - 32 - wasmCapBv.toNat)
    (hcbLen : cb.length = clen64.toNat)
    (hmb : memBase = workPtr + 32#64)
    (hwasm_sp3 : region memBase wasmCapBv.toNat =
      (region memBase certOffBv.toNat ⋆
       region (memBase + certOffBv) clen64.toNat ⋆
       region (memBase + certOffBv + clen64)
         (wasmCapBv.toNat - certOffBv.toNat - clen64.toNat)))
    (hm_cb :
      (bytes (memBase + certOffBv) cb ⋆
       cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) memLen2 ⋆
       cell64 (workPtr + 16#64) wasmCapBv ⋆ region (workPtr + 24#64) 8 ⋆
       region memBase certOffBv.toNat ⋆
       region (memBase + certOffBv + clen64)
         (wasmCapBv.toNat - certOffBv.toNat - clen64.toNat) ⋆
       bytes (memBase + wasmCapBv) wChk ⋆ bytes probPtr pb ⋆
       bytes auxPtr ab ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → PostProp pb) → Q (rc, ()) m') :
    wp Γ Q X
      (@Expr.call Val Cont [i64] "grind_wasm_checker"
        [i64, i64, i64, i64, i64, i64] [i64]
        (Arg.var probPtr, Arg.var probLen, Arg.var (memBase + certOffBv), Arg.var clen64,
         Arg.var (memBase + wasmCapBv), Arg.var (availBv - wasmCapBv), ())
        (fun p => Expr.ret (Arg.var p.fst, ())) .auto) m1 := by
  have hchkLenBv : (availBv - wasmCapBv).toNat = wChk.length := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), havail, hwChkLen]
  let R_chk : Mem 64 → Prop :=
    bytes auxPtr ab ⋆ cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) memLen2 ⋆
    cell64 (workPtr + 16#64) wasmCapBv ⋆ region (workPtr + 24#64) 8 ⋆
    region memBase certOffBv.toNat ⋆
    region (memBase + certOffBv + clen64)
      (wasmCapBv.toNat - certOffBv.toNat - clen64.toNat) ⋆ R
  refine ⟨Q, X, ?_, fun _ _ h => by sym => fsteps; exact h, fun _ _ _ _ h => h⟩
  change Γ "grind_wasm_checker" [i64, i64, i64, i64, i64, i64] [i64]
    (probPtr, probLen, memBase + certOffBv, clen64, memBase + wasmCapBv,
      availBv - wasmCapBv, ()) m1 Q X
  refine hChecker _ m1 Q X
    ⟨pb, cb, wChk, R_chk,
      by dsimp only [R_chk]; framecalc using hm_cb,
      hplen, hcbLen.symm, hchkLenBv, hplt, by omega, by omega,
      fun rc wChk' m2 hwChk' hm2 hpost => ?_⟩
  have hm_cb_r := bytes_to_region_sep
    (by framecalc using hm2 : (bytes (memBase + certOffBv) cb ⋆ _) m2)
  rw [hcbLen] at hm_cb_r
  have hm_w3 :
      ((region memBase certOffBv.toNat ⋆
        region (memBase + certOffBv) clen64.toNat ⋆
        region (memBase + certOffBv + clen64)
          (wasmCapBv.toNat - certOffBv.toNat - clen64.toNat)) ⋆
       (cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) memLen2 ⋆
        cell64 (workPtr + 16#64) wasmCapBv ⋆ region (workPtr + 24#64) 8 ⋆
        bytes (memBase + wasmCapBv) wChk' ⋆ bytes probPtr pb ⋆
        bytes auxPtr ab ⋆ R)) m2 := by
    framecalc using hm_cb_r
  rw [← hwasm_sp3] at hm_w3
  have hbvCap : BitVec.ofNat 64 wasmCapBv.toNat = wasmCapBv := bv64_ofNat_toNat wasmCapBv
  obtain ⟨wb', hwb', hm_fin⟩ := reassemble_work_bytes (avail := wb.length - 32)
    (workLen := wb.length) hmb (by omega) hwcLe (by omega) (hwChk'.trans hwChkLen)
    (by simpa [hbvCap] using (by framecalc using hm_w3 :
      (cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) memLen2 ⋆
       cell64 (workPtr + 16#64) wasmCapBv ⋆ region (workPtr + 24#64) 8 ⋆
       region memBase wasmCapBv.toNat ⋆ bytes (memBase + wasmCapBv) wChk' ⋆
       (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m2))
  exact hQ rc wb' m2 hwb' (by framecalc using hm_fin) hpost

private def guestPostCont
    (probPtr probLen workPtr memBase wasmCapBv certOffBv maxCertBv availBv : BitVec 64) :
    Tup Val [i32, i64, i32] → Expr Val Cont [i64] :=
  fun p =>
    Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p_1 =>
    Expr.let_ (op2 (OpCode.add i64) (Arg.var workPtr) (Arg.var p_1.fst)) fun p_2 =>
    Expr.load i64 (Arg.var p_2.fst) fun ld =>
    Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32) (Arg.var p.fst) (Arg.imm 0#32)) fun p_3 =>
    Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0#64, ()))
      (Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64) (Arg.var ld) (Arg.var wasmCapBv)) fun p_4 =>
       Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 0#64, ()))
         (Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p.snd.snd.fst)) fun p_5 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64) (Arg.var p_5.fst) (Arg.var maxCertBv))
            fun p_6 =>
          Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64) (Arg.var certOffBv) (Arg.var ld))
              fun p_7 =>
             Expr.jnz (Arg.var p_7.fst) (Expr.ret (Arg.imm 0#64, ()))
               (Expr.let_ (op2 (OpCode.sub i64) (Arg.var ld) (Arg.var certOffBv)) fun p_8 =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64) (Arg.var p_5.fst) (Arg.var p_8.fst))
                  fun p_9 =>
                Expr.jnz (Arg.var p_9.fst) (Expr.ret (Arg.imm 0#64, ()))
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var memBase) (Arg.var wasmCapBv))
                    fun p_10 =>
                   Expr.let_ (op2 (OpCode.sub i64) (Arg.var availBv) (Arg.var wasmCapBv))
                    fun p_11 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var memBase) (Arg.var certOffBv))
                    fun p_12 =>
                   @Expr.call Val Cont [i64] "grind_wasm_checker"
                     [i64, i64, i64, i64, i64, i64] [i64]
                     (Arg.var probPtr, Arg.var probLen, Arg.var p_12.fst, Arg.var p_5.fst,
                      Arg.var p_10.fst, Arg.var p_11.fst, ())
                     (fun p => Expr.ret (Arg.var p.fst, ())) .auto)))))

private theorem grind_wasm_host_post_guest
    (Γ : Env) (PostProp : List UInt8 → Prop) (Q : Post [i64]) (X : XPost)
    (hChecker : ∀ xs m Q X, CheckerBytesSpec PostProp xs m Q X →
      Γ "grind_wasm_checker" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (probPtr probLen auxPtr workPtr memBase availBv
      wasmCapBv certOffBv maxCertBv memLen2 : BitVec 64)
    (status : Val i32) (remFuel : Val i64) (certLen : Val i32)
    (pb ab wChk wb : List UInt8) (R : Mem 64 → Prop) (m1 : Mem 64)
    (hplen : probLen.toNat = pb.length)
    (hplt : pb.length < 2 ^ 60)
    (hwlt : wb.length < 2 ^ 60)
    (hwl131 : 131104 ≤ wb.length)
    (hmb : memBase = workPtr + 32#64)
    (havail : availBv.toNat = wb.length - 32)
    (hwcLe : wasmCapBv.toNat ≤ wb.length - 32)
    (hwcCap : wasmCapBv.toNat ≤ 0x40000000)
    (hcoLt : certOffBv.toNat < wasmCapBv.toNat)
    (hwChkLen : wChk.length = wb.length - 32 - wasmCapBv.toNat)
    (hlen_ge : wasmCapBv.toNat ≤ memLen2.toNat)
    (hlen_le : memLen2.toNat ≤ wasmCapBv.toNat)
    (hsep1 :
      (cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) memLen2 ⋆
       cell64 (workPtr + 16#64) wasmCapBv ⋆ region memBase wasmCapBv.toNat ⋆
       region (workPtr + 24#64) 8 ⋆ bytes (memBase + wasmCapBv) wChk ⋆
       bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → PostProp pb) → Q (rc, ()) m') :
    wp Γ Q X
      (guestPostCont probPtr probLen workPtr memBase wasmCapBv certOffBv maxCertBv availBv
        (status, remFuel, certLen, ())) m1 := by
  dsimp only [guestPostCont]
  have hRet0Post : Q (0#64, ()) m1 := by
    have hbvCap : BitVec.ofNat 64 wasmCapBv.toNat = wasmCapBv := bv64_ofNat_toNat wasmCapBv
    obtain ⟨wb', hwb', hm'⟩ := reassemble_work_bytes (avail := wb.length - 32)
      (workLen := wb.length) hmb (by omega) hwcLe (by omega) hwChkLen
      (by simpa [hbvCap] using (by framecalc using hsep1 :
        (cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) memLen2 ⋆
         cell64 (workPtr + 16#64) wasmCapBv ⋆ region (workPtr + 24#64) 8 ⋆
         region memBase wasmCapBv.toNat ⋆ bytes (memBase + wasmCapBv) wChk ⋆
         (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m1))
    exact hQ 0#64 wb' m1 hwb' (by framecalc using hm') (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0Post
    · tactic => exact hRet0Post
    · tactic => exact hRet0Post
    · tactic =>
        let clen64 : BitVec 64 := BitVec.setWidth 64 certLen
        have hclen64 : clen64.toNat = certLen.toNat := by
          have := certLen.isLt
          dsimp only [clen64]; simp [BitVec.toNat_setWidth]; omega
        have hco_cl_le : certOffBv.toNat + clen64.toNat ≤ wasmCapBv.toNat := by
          have : certLen.toNat ≤ memLen2.toNat - certOffBv.toNat := by assumption
          omega
        have hwasm_sp3 : region memBase wasmCapBv.toNat =
            (region memBase certOffBv.toNat ⋆
             region (memBase + certOffBv) clen64.toNat ⋆
             region (memBase + certOffBv + clen64)
               (wasmCapBv.toNat - certOffBv.toNat - clen64.toNat)) := by
          have htot : wasmCapBv.toNat =
              certOffBv.toNat +
                (clen64.toNat + (wasmCapBv.toNat - certOffBv.toNat - clen64.toNat)) := by
            omega
          conv => lhs; rw [htot]
          rw [region_split (by omega), region_split (by omega),
            bv64_ofNat_toNat, bv64_ofNat_toNat]
          sep_perm
        rw [hwasm_sp3] at hsep1
        obtain ⟨cb, hcbLen, hm_cb⟩ := region_to_bytes_len
          (by framecalc using hsep1 : (region (memBase + certOffBv) clen64.toNat ⋆ _) m1)
        exact grind_wasm_host_post_checker Γ PostProp Q X hChecker probPtr probLen auxPtr workPtr
          memBase wasmCapBv memLen2 certOffBv clen64 availBv pb ab cb wChk wb R m1
          hplen hplt hwlt hwl131 havail hwcLe hwcCap hco_cl_le hwChkLen hcbLen hmb hwasm_sp3
          (by framecalc using hm_cb) hQ

private theorem grind_wasm_host_else
    (Γ : Env) (PostProp : List UInt8 → Prop) (Q : Post [i64]) (X : XPost)
    (hGuest : ∀ xs m Q X, wasmI32x3GuestSpec xs m Q X →
      Γ "grind_wasm_guest" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
    (hChecker : ∀ xs m Q X, CheckerBytesSpec PostProp xs m Q X →
      Γ "grind_wasm_checker" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (probPtr probLen auxPtr workPtr memBase availBv
      wasmCapBv certOffBv maxCertBv fuel : BitVec 64)
    (pb ab wChk wb : List UInt8) (R : Mem 64 → Prop) (ml : Mem 64)
    (hplen : probLen.toNat = pb.length)
    (hplt : pb.length < 2 ^ 60)
    (hwlt : wb.length < 2 ^ 60)
    (hwl131 : 131104 ≤ wb.length)
    (hmb : memBase = workPtr + 32#64)
    (havail : availBv.toNat = wb.length - 32)
    (hwcLe : wasmCapBv.toNat ≤ wb.length - 32)
    (hwcCap : wasmCapBv.toNat ≤ 0x40000000)
    (hcoLt : certOffBv.toNat < wasmCapBv.toNat)
    (hwChkLen : wChk.length = wb.length - 32 - wasmCapBv.toNat)
    (hInv : WasmMemInv true workPtr memBase wasmCapBv wasmCapBv
      (bytes probPtr pb ⋆
        (region (workPtr + 24#64) 8 ⋆ bytes (memBase + wasmCapBv) wChk ⋆ bytes auxPtr ab ⋆ R))
      ml)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → PostProp pb) → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.imm 16384#64)) fun p =>
       Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.var certOffBv)) fun p_1 =>
       Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.var maxCertBv)) fun p_2 =>
       @Expr.call Val Cont [i64] "grind_wasm_guest"
         [i64, i64, i32, i32, i32] [i32, i64, i32]
         (Arg.var workPtr, Arg.var fuel, Arg.var p.fst, Arg.var p_1.fst, Arg.var p_2.fst, ())
         (guestPostCont probPtr probLen workPtr memBase wasmCapBv certOffBv maxCertBv availBv)
         .auto)
      ml := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨WasmPost true workPtr memBase wasmCapBv wasmCapBv fuel [.i32]
          (bytes probPtr pb ⋆ (region (workPtr + 24#64) 8 ⋆ bytes (memBase + wasmCapBv) wChk ⋆
            bytes auxPtr ab ⋆ R)),
        fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => False.elim h⟩
      · exact hGuest _ ml _ _
          ⟨memBase, wasmCapBv, wasmCapBv, _, hInv, fun _ _ h => h⟩
      · rintro ⟨status, remFuel, certLen, ⟨⟩⟩ m1 ⟨_, _, memLen2, hlen_ge, hlen_le, hsep1⟩
        exact grind_wasm_host_post_guest Γ PostProp Q X hChecker
          probPtr probLen auxPtr workPtr memBase availBv wasmCapBv
          certOffBv maxCertBv memLen2 status remFuel certLen pb ab wChk
          wb R m1 hplen hplt hwlt hwl131 hmb havail hwcLe hwcCap hcoLt
          hwChkLen hlen_ge hlen_le (by framecalc using hsep1) hQ

private theorem grind_wasm_host_copy_loop
    (Γ : Env) (Q : Post [i64]) (X : XPost)
    (probPtr probLen workPtr memBase wasmCapBv : BitVec 64)
    (pb : List UInt8) (R_tail : Mem 64 → Prop)
    (Jloop : Tup Cont [[i64]])
    (elseExpr : Expr Val Cont [i64])
    (hJloop : Closed Γ Q X
      ((fun Js =>
          Blocks.cons
            (fun p : Tup Val [i64] =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64) (Arg.var p.fst) (Arg.var probLen))
                fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.let_ (op2 (OpCode.add i64) (Arg.var (memBase + 16392#64)) (Arg.var p.fst))
                  fun p_2 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var probPtr) (Arg.var p.fst)) fun p_3 =>
                 Expr.load i8 (Arg.var p_3.fst) fun ld =>
                 Expr.store (Arg.var ld) (Arg.var p_2.fst)
                   (Expr.let_ (op2 (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1#64)) fun p_4 =>
                    Expr.jump Js.fst (Arg.var p_4.fst, ())))
                elseExpr)
            Blocks.nil) Jloop) Jloop)
    (hplen : probLen.toNat = pb.length)
    (hplt : pb.length < 2 ^ 60)
    (hwm_split : region memBase wasmCapBv.toNat =
      (region memBase 1016 ⋆ region (memBase + 1016#64) 8 ⋆
       region (memBase + 1024#64) 15360 ⋆ region (memBase + 16384#64) 8 ⋆
       region (memBase + 16392#64) pb.length ⋆
       region (memBase + 16392#64 + probLen) (wasmCapBv.toNat - 16392 - pb.length)))
    (hElse : ∀ ml : Mem 64,
      WasmMemInv true workPtr memBase wasmCapBv wasmCapBv (bytes probPtr pb ⋆ R_tail) ml →
      wp Γ Q X elseExpr ml) :
    ∀ (rem : Nat) (iBv : BitVec 64) (ml : Mem 64),
      iBv.toNat + rem = pb.length →
      (region (memBase + 16392#64) pb.length ⋆
       (region memBase 1016 ⋆ cell64 (memBase + 1016#64) 0#64 ⋆
        region (memBase + 1024#64) 15360 ⋆ cell64 (memBase + 16384#64) probLen ⋆
        region (memBase + 16392#64 + probLen) (wasmCapBv.toNat - 16392 - pb.length) ⋆
        cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) wasmCapBv ⋆
        cell64 (workPtr + 16#64) wasmCapBv ⋆ bytes probPtr pb ⋆ R_tail)) ml →
      Jloop.1 (iBv, ()) ml := by
  intro rem
  induction rem with
  | zero =>
    intro iBv ml hi hm_l
    apply hJloop.1 (iBv, ()) ml
    sym =>
      fsteps_nogrp
      · tactic =>
          have hm_init_r := cell64_to_region
            (by framecalc using hm_l : (cell64 (memBase + 1016#64) 0#64 ⋆ _) ml)
          have hm_len_r := cell64_to_region
            (by framecalc using hm_init_r : (cell64 (memBase + 16384#64) probLen ⋆ _) ml)
          have hm_wasm_full :
              ((region memBase 1016 ⋆ region (memBase + 1016#64) 8 ⋆
                region (memBase + 1024#64) 15360 ⋆ region (memBase + 16384#64) 8 ⋆
                region (memBase + 16392#64) pb.length ⋆
                region (memBase + 16392#64 + probLen) (wasmCapBv.toNat - 16392 - pb.length)) ⋆
               (cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) wasmCapBv ⋆
                cell64 (workPtr + 16#64) wasmCapBv ⋆ bytes probPtr pb ⋆ R_tail)) ml := by
            framecalc using hm_len_r
          rw [← hwm_split] at hm_wasm_full
          have hInv : WasmMemInv true workPtr memBase wasmCapBv wasmCapBv
              (bytes probPtr pb ⋆ R_tail) ml :=
            ⟨Nat.le_refl _, by framecalc using hm_wasm_full⟩
          exact hElse ml hInv
  | succ rem' ih =>
    intro iBv ml hi hm_l
    apply hJloop.1 (iBv, ()) ml
    sym =>
      fsteps_nogrp
      · tactic =>
          rename_i bs hbs _ _ _ hpk hmPost
          have hmReg := bytes_to_region_sep hmPost
          rw [hpk, hbs.1] at hmReg
          exact ih (iBv + 1#64) _ (by wnf_omega) (by framecalc using hmReg)

private theorem grind_wasm_host_carve_work
    (workPtr wasmCapBv : BitVec 64) (wb : List UInt8) (R_pab : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes workPtr wb ⋆ R_pab) m)
    (hwlt : wb.length < 2 ^ 60)
    (hwcLe : wasmCapBv.toNat ≤ wb.length - 32)
    (hwc131 : 131072 ≤ wasmCapBv.toNat) :
    let memBase := workPtr + 32#64
    ∃ (v0 v1 v2 : BitVec 64) (wChk : List UInt8),
      wChk.length = wb.length - 32 - wasmCapBv.toNat ∧
      (region memBase wasmCapBv.toNat ⋆ cell64 workPtr v0 ⋆ cell64 (workPtr + 8#64) v1 ⋆
       cell64 (workPtr + 16#64) v2 ⋆ region (workPtr + 24#64) 8 ⋆
       bytes (memBase + wasmCapBv) wChk ⋆ R_pab) m := by
  have hm_wreg : (region workPtr wb.length ⋆ R_pab) m := bytes_to_region_sep hm
  let rsWork : List (BitVec 64 × Nat) :=
    [(workPtr, 8), (workPtr + 8#64, 8), (workPtr + 16#64, 8),
     (workPtr + 24#64, 8), (workPtr + 32#64, wasmCapBv.toNat),
     (workPtr + 32#64 + wasmCapBv, wb.length - 32 - wasmCapBv.toNat)]
  have hconWork : SliceCarve.Contig workPtr rsWork := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, trivial⟩
    · simp only [BitVec.add_assoc]; rfl
    · simp only [BitVec.add_assoc]; rfl
    · simp only [BitVec.add_assoc]; rfl
    · rw [bv64_ofNat_toNat]
  have hsumWork : (rsWork.map Prod.snd).sum = wb.length := by simp [rsWork]; omega
  have hm_parts := SliceCarve.region_split_many hconWork hsumWork (by omega) hm_wreg
  dsimp only [rsWork, SliceCarve.regionSeq_cons, SliceCarve.regionSeq_nil] at hm_parts
  obtain ⟨v0, hm_v0⟩ := region_to_cell64 (by framecalc using hm_parts : (region workPtr 8 ⋆ _) m)
  obtain ⟨v1, hm_v1⟩ := region_to_cell64
    (by framecalc using hm_v0 : (region (workPtr + 8#64) 8 ⋆ _) m)
  obtain ⟨v2, hm_v2⟩ := region_to_cell64
    (by framecalc using hm_v1 : (region (workPtr + 16#64) 8 ⋆ _) m)
  obtain ⟨wChk, hwChkLen, hm_chk⟩ := region_to_bytes_len
    (by framecalc using hm_v2 :
      (region (workPtr + 32#64 + wasmCapBv) (wb.length - 32 - wasmCapBv.toNat) ⋆ _) m)
  exact ⟨v0, v1, v2, wChk, hwChkLen, by framecalc using hm_chk⟩

private theorem grind_wasm_host_carve_wasm
    (probLen memBase wasmCapBv : BitVec 64) (pb : List UInt8) (R_outer : Mem 64 → Prop)
    (m : Mem 64) (hm : (region memBase wasmCapBv.toNat ⋆ R_outer) m)
    (hplen : probLen.toNat = pb.length)
    (hwc131 : 131072 ≤ wasmCapBv.toNat)
    (hwcCap : wasmCapBv.toNat ≤ 0x40000000)
    (hplCap : pb.length ≤ wasmCapBv.toNat - 16512) :
    ∃ (vInit vLen : BitVec 64),
      region memBase wasmCapBv.toNat =
        (region memBase 1016 ⋆ region (memBase + 1016#64) 8 ⋆
         region (memBase + 1024#64) 15360 ⋆ region (memBase + 16384#64) 8 ⋆
         region (memBase + 16392#64) pb.length ⋆
         region (memBase + 16392#64 + probLen) (wasmCapBv.toNat - 16392 - pb.length)) ∧
      (cell64 (memBase + 1016#64) vInit ⋆ cell64 (memBase + 16384#64) vLen ⋆
       region memBase 1016 ⋆ region (memBase + 1024#64) 15360 ⋆
       region (memBase + 16392#64) pb.length ⋆
       region (memBase + 16392#64 + probLen) (wasmCapBv.toNat - 16392 - pb.length) ⋆
       R_outer) m := by
  have hwm_split : region memBase wasmCapBv.toNat =
      (region memBase 1016 ⋆ region (memBase + 1016#64) 8 ⋆
       region (memBase + 1024#64) 15360 ⋆ region (memBase + 16384#64) 8 ⋆
       region (memBase + 16392#64) pb.length ⋆
       region (memBase + 16392#64 + probLen) (wasmCapBv.toNat - 16392 - pb.length)) := by
    have htot : wasmCapBv.toNat =
        1016 + (8 + (15360 + (8 + (pb.length + (wasmCapBv.toNat - 16392 - pb.length))))) := by
      omega
    have hp_bv : BitVec.ofNat 64 pb.length = probLen := by
      rw [← hplen]; exact bv64_ofNat_toNat probLen
    conv => lhs; rw [htot]
    rw [region_split (by omega), region_split (by omega), region_split (by omega),
      region_split (by omega), region_split (by omega), hp_bv]
    simp only [BitVec.add_assoc]
    have h1 : (1016#64 : BitVec 64) + 8#64 = 1024#64 := rfl
    have h2 : (1016#64 : BitVec 64) + (8#64 + 15360#64) = 16384#64 := rfl
    have h3 : (1016#64 : BitVec 64) + (8#64 + (15360#64 + 8#64)) = 16392#64 := rfl
    have h4 : (1016#64 : BitVec 64) + (8#64 + (15360#64 + (8#64 + probLen))) =
        16392#64 + probLen := by
      rw [← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc]; rfl
    rw [h1, h2, h3, h4]
    sep_perm
  rw [hwm_split] at hm
  obtain ⟨vInit, hm_init⟩ := region_to_cell64
    (by framecalc using hm : (region (memBase + 1016#64) 8 ⋆ _) m)
  obtain ⟨vLen, hm_len⟩ := region_to_cell64
    (by framecalc using hm_init : (region (memBase + 16384#64) 8 ⋆ _) m)
  exact ⟨vInit, vLen, hwm_split, by framecalc using hm_len⟩

private theorem grind_wasm_host_stores
    (Γ : Env) (PostProp : List UInt8 → Prop) (Q : Post [i64]) (X : XPost)
    (hGuest : ∀ xs m Q X, wasmI32x3GuestSpec xs m Q X →
      Γ "grind_wasm_guest" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
    (hChecker : ∀ xs m Q X, CheckerBytesSpec PostProp xs m Q X →
      Γ "grind_wasm_checker" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (probPtr probLen auxPtr workPtr availBv wasmCapBv certOffBv maxCertBv fuel : BitVec 64)
    (pb ab wb : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) m)
    (hplen : probLen.toNat = pb.length)
    (hplt : pb.length < 2 ^ 60)
    (hwlt : wb.length < 2 ^ 60)
    (hwl131 : 131104 ≤ wb.length)
    (havail : availBv.toNat = wb.length - 32)
    (hwcLe : wasmCapBv.toNat ≤ wb.length - 32)
    (hwcCap : wasmCapBv.toNat ≤ 0x40000000)
    (hwc131 : 131072 ≤ wasmCapBv.toNat)
    (hplCap : pb.length ≤ wasmCapBv.toNat - 16512)
    (hcoLt : certOffBv.toNat < wasmCapBv.toNat)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → PostProp pb) → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var workPtr) (Arg.imm 32#64)) fun p_7 =>
       Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_8 =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var workPtr) (Arg.var p_8.fst)) fun p_9 =>
       Expr.store (Arg.var p_7.fst) (Arg.var p_9.fst)
         (Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p_10 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var workPtr) (Arg.var p_10.fst)) fun p_11 =>
          Expr.store (Arg.var (t := i64) wasmCapBv) (Arg.var p_11.fst)
            (Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p_12 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var workPtr) (Arg.var p_12.fst)) fun p_13 =>
             Expr.store (Arg.var (t := i64) wasmCapBv) (Arg.var p_13.fst)
               (Expr.let_ (op2 (OpCode.add i64) (Arg.var p_7.fst) (Arg.imm 1016#64)) fun p_14 =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_15 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var p_14.fst) (Arg.var p_15.fst)) fun p_16 =>
                Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p_16.fst)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var p_7.fst) (Arg.imm 16384#64)) fun p_17 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_18 =>
                   Expr.let_ (op2 (OpCode.add i64) (Arg.var p_17.fst) (Arg.var p_18.fst))
                     fun p_19 =>
                   Expr.store (Arg.var (t := i64) probLen) (Arg.var p_19.fst)
                     (Expr.let_ (op2 (OpCode.add i64) (Arg.var p_7.fst) (Arg.imm 16392#64))
                       fun p_20 =>
                      Expr.group
                        (fun Js =>
                          Blocks.cons
                            (fun p : Tup Val [i64] =>
                              Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64)
                                  (Arg.var p.fst) (Arg.var probLen)) fun p_1 =>
                              Expr.jnz (Arg.var p_1.fst)
                                (Expr.let_ (op2 (OpCode.add i64)
                                    (Arg.var p_20.fst) (Arg.var p.fst)) fun p_2 =>
                                 Expr.let_ (op2 (OpCode.add i64)
                                    (Arg.var probPtr) (Arg.var p.fst)) fun p_3 =>
                                 Expr.load i8 (Arg.var p_3.fst) fun ld =>
                                 Expr.store (Arg.var ld) (Arg.var p_2.fst)
                                   (Expr.let_ (op2 (OpCode.add i64)
                                       (Arg.var p.fst) (Arg.imm 1#64)) fun p_4 =>
                                    Expr.jump Js.fst (Arg.var p_4.fst, ())))
                                (Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.imm 16384#64)) fun p =>
                                 Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.var certOffBv)) fun p_1 =>
                                 Expr.let_ (op1 (OpCode.trunc 64 32) (Arg.var maxCertBv)) fun p_2 =>
                                 @Expr.call Val Cont [i64] "grind_wasm_guest"
                                   [i64, i64, i32, i32, i32] [i32, i64, i32]
                                   (Arg.var workPtr, Arg.var fuel,
                                    Arg.var p.fst, Arg.var p_1.fst, Arg.var p_2.fst, ())
                                   (guestPostCont probPtr probLen workPtr p_7.fst
                                     wasmCapBv certOffBv maxCertBv availBv) .auto))
                            Blocks.nil)
                        (fun Js => Expr.jump Js.fst (Arg.imm 0#64, ())))))))) m := by
  let memBase : BitVec 64 := workPtr + 32#64
  let R_pab : Mem 64 → Prop := bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R
  obtain ⟨v0, v1, v2, wChk, hwChkLen, hm_cw⟩ :=
    grind_wasm_host_carve_work workPtr wasmCapBv wb R_pab m
      (by dsimp only [R_pab]; framecalc using hm) hwlt hwcLe hwc131
  let R_outer : Mem 64 → Prop :=
    cell64 workPtr v0 ⋆ cell64 (workPtr + 8#64) v1 ⋆ cell64 (workPtr + 16#64) v2 ⋆
      region (workPtr + 24#64) 8 ⋆ bytes (memBase + wasmCapBv) wChk ⋆ R_pab
  obtain ⟨vInit, vLen, hwm_split, hm_wasm⟩ :=
    grind_wasm_host_carve_wasm probLen memBase wasmCapBv pb R_outer m
      (by dsimp only [R_outer, memBase]; framecalc using hm_cw) hplen hwc131 hwcCap hplCap
  let R_tail : Mem 64 → Prop :=
    region (workPtr + 24#64) 8 ⋆ bytes (memBase + wasmCapBv) wChk ⋆ bytes auxPtr ab ⋆ R
  let R_rest : Mem 64 → Prop :=
    region memBase 1016 ⋆ region (memBase + 1024#64) 15360 ⋆
      region (memBase + 16392#64) pb.length ⋆
      region (memBase + 16392#64 + probLen) (wasmCapBv.toNat - 16392 - pb.length) ⋆
      bytes probPtr pb ⋆ R_tail
  have hm_cells : (cell64 workPtr v0 ⋆ cell64 (workPtr + 8#64) v1 ⋆
      cell64 (workPtr + 16#64) v2 ⋆ cell64 (memBase + 1016#64) vInit ⋆
      cell64 (memBase + 16384#64) vLen ⋆ R_rest) m := by
    dsimp only [R_rest, R_tail, R_outer, R_pab] at hm_wasm ⊢
    framecalc using hm_wasm
  have ha0 : workPtr + 0#64 * 8#64 = workPtr := by simp
  have ha1 : workPtr + 1#64 * 8#64 = workPtr + 8#64 := by simp
  have ha2 : workPtr + 2#64 * 8#64 = workPtr + 16#64 := by simp
  have hmb : workPtr + 32#64 = memBase := rfl
  have ha3 : memBase + 1016#64 + 0#64 * 8#64 = memBase + 1016#64 := by simp
  have ha4 : memBase + 16384#64 + 0#64 * 8#64 = memBase + 16384#64 := by simp
  obtain ⟨hok0, hm0⟩ := store_cell64 memBase
    (by framecalc using hm_cells : (cell64 workPtr v0 ⋆ _) m)
  obtain ⟨hok1, hm1⟩ := store_cell64 wasmCapBv
    (by framecalc using hm0 : (cell64 (workPtr + 8#64) v1 ⋆ _)
      (storeMem m i64 workPtr memBase))
  obtain ⟨hok2, hm2⟩ := store_cell64 wasmCapBv
    (by framecalc using hm1 : (cell64 (workPtr + 16#64) v2 ⋆ _)
      (storeMem (storeMem m i64 workPtr memBase) i64 (workPtr + 8#64) wasmCapBv))
  obtain ⟨hok3, hm3⟩ := store_cell64 0#64
    (by framecalc using hm2 : (cell64 (memBase + 1016#64) vInit ⋆ _)
      (storeMem (storeMem (storeMem m i64 workPtr memBase) i64
        (workPtr + 8#64) wasmCapBv) i64 (workPtr + 16#64) wasmCapBv))
  obtain ⟨hok4, hm4⟩ := store_cell64 probLen
    (by framecalc using hm3 : (cell64 (memBase + 16384#64) vLen ⋆ _)
      (storeMem (storeMem (storeMem (storeMem m i64 workPtr memBase) i64
        (workPtr + 8#64) wasmCapBv) i64 (workPtr + 16#64) wasmCapBv) i64
        (memBase + 1016#64) 0#64))
  t_wp_unfold
  rw [hmb, ha0, ha1, ha2, ha3, ha4]
  refine ⟨hok0, hok1, hok2, hok3, hok4, ?_⟩
  intro Jloop hJloop
  refine grind_wasm_host_copy_loop Γ Q X probPtr probLen workPtr
    memBase wasmCapBv pb R_tail Jloop _ hJloop hplen hplt hwm_split ?_
    pb.length 0#64 _ (by simp)
    (by dsimp only [R_rest, R_tail] at hm4 ⊢; framecalc using hm4)
  intro ml hInv
  exact grind_wasm_host_else Γ PostProp Q X hGuest hChecker
    probPtr probLen auxPtr workPtr memBase availBv wasmCapBv
    certOffBv maxCertBv fuel pb ab wChk wb R ml
    hplen hplt hwlt hwl131 rfl havail hwcLe hwcCap hcoLt hwChkLen hInv hQ

/-- **One-time polymorphic FrameCalc WP soundness theorem** for `grind_wasm_solve_and_check_bytes`
(`<= std3`, `0` sorry): works for ANY `PostProp : List UInt8 → Prop`, ANY `wasmI32x3GuestSpec`
Wasm guest, and ANY `CheckerBytesSpec PostProp` verified C0 checker. -/
public theorem grind_wasm_host_wp (Γ : Env) (PostProp : List UInt8 → Prop)
    (hGuest : ∀ xs m Q X, wasmI32x3GuestSpec xs m Q X →
      Γ "grind_wasm_guest" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X)
    (hChecker : ∀ xs m Q X, CheckerBytesSpec PostProp xs m Q X →
      Γ "grind_wasm_checker" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, CheckerBytesSpec PostProp xs m Q X →
      Func.wp Γ grind_wasm_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, auxPtr, auxLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨pb, ab, wb, R, hm, hplen, halen, hwlen, hplt, halt, hwlt, hQ⟩
  unfold Func.wp grind_wasm_solve_and_check_bytes_body
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 wb m rfl hm (fun h => absurd h (by decide))
  t_wp_unfold
  refine ⟨fun _ => hRet0, fun hpl_le => ?_⟩
  have hwl131 : 131104 ≤ wb.length := by
    simp only [BitVec.ult, decide_eq_false_iff_not] at hpl_le
    wnf_omega
  let availBv : BitVec 64 := workLen - 32#64
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  have havail : availBv.toNat = wb.length - 32 := by
    dsimp only [availBv]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hwlen, h32]; omega)), hwlen, h32]
  let rawCapBv : BitVec 64 := (availBv - (availBv >>> 2#64)) &&& 0xFFFFFFFFFFFF0000#64
  have hrawLe : rawCapBv.toNat ≤ wb.length - 32 := havail ▸ bv64_raw_cap_le availBv
  fjoin_same (fun (wasmCapBv, ()) =>
    wasmCapBv.toNat ≤ wb.length - 32 ∧ wasmCapBv.toNat ≤ 0x40000000)
  · rename_i Jcap hwcLe hwcCap
    t_wp_unfold
    refine ⟨fun _ => hRet0, fun hco_lt => ⟨fun _ => hRet0, fun hmc_ge =>
      ⟨fun _ => hRet0, fun hc_co => ⟨fun _ => hRet0, fun _ => ?_⟩⟩⟩⟩
    have hwc131 : 131072 ≤ wasmCapBv.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hco_lt
      wnf_omega
    have hplCap : pb.length ≤ wasmCapBv.toNat - 16512 := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hmc_ge
      wnf_omega
    let probEndBv : BitVec 64 := 16392#64 + probLen
    have hprobEnd : probEndBv.toNat = 16392 + pb.length := by
      dsimp only [probEndBv]
      rw [BitVec.toNat_add, show (16392#64 : BitVec 64).toNat = 16392 from rfl, hplen,
        Nat.mod_eq_of_lt (by omega)]
    let certOffBv : BitVec 64 := (probEndBv + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    have hcertOff : certOffBv.toNat = align8 (16392 + pb.length) := by
      have hnot7 : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 := by decide
      dsimp only [certOffBv]
      rw [hnot7, bv64_align8_toNat _ (by rw [hprobEnd]; unfold align8; omega), hprobEnd]
    have hcoLt : certOffBv.toNat < wasmCapBv.toNat := by
      simp only [BitVec.ule, decide_eq_false_iff_not] at hc_co
      dsimp only [certOffBv, probEndBv]
      wnf_omega
    let remWasmBv : BitVec 64 := wasmCapBv - certOffBv
    have hremWasm : remWasmBv.toNat = wasmCapBv.toNat - certOffBv.toNat := by
      dsimp only [remWasmBv]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    let maxCertBv : BitVec 64 := (remWasmBv >>> 2#64) &&& 0xFFFFFFFFFFFFFFF8#64
    have hmaxCertLe : maxCertBv.toNat ≤ wasmCapBv.toNat - certOffBv.toNat :=
      hremWasm ▸ bv64_shr2_and_not7_le remWasmBv
    fjoin_same
    · rename_i Js fuel
      exact grind_wasm_host_stores Γ PostProp Q X hGuest hChecker
        probPtr probLen auxPtr workPtr availBv wasmCapBv certOffBv maxCertBv fuel
        pb ab wb R m hm hplen hplt hwlt hwl131 havail hwcLe hwcCap hwc131 hplCap
        hcoLt hQ
    · sym => fsteps_nogrp
  · have hraw_eq : rawCapBv.toNat =
        workLen.toNat - 32 - (workLen.toNat - 32) / 4 &&& 18446744073709486080 := by
      dsimp only [rawCapBv, availBv]
      have hw32 : (workLen - 32#64).toNat = workLen.toNat - 32 := by wnf_omega
      have hsh : ((workLen - 32#64) >>> 2#64).toNat = (workLen.toNat - 32) / 4 := by
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          show (2#64 : BitVec 64).toNat = 2 from rfl, hw32]
      have hle : (workLen.toNat - 32) / 4 ≤ workLen.toNat - 32 := Nat.div_le_self _ _
      rw [BitVec.toNat_and,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hw32, hsh]; exact hle)), hw32, hsh]
      rfl
    sym =>
      fsteps_nogrp
      · tactic =>
          rename_i hc
          rw [← hraw_eq] at hc
          exact ⟨le_trans (le_of_lt hc) hrawLe, by decide⟩
      · tactic =>
          rename_i hc
          rw [← hraw_eq] at hc
          exact ⟨hrawLe, show rawCapBv.toNat ≤ 1073741824 from hc⟩

/-! ## 4. `ModuleOk` for `mkGrindWasmHostMod` -/

private theorem grind_wasm_host_callsOk_base :
    grind_wasm_solve_and_check_bytes.callsOk
      [(wasmI32x3GuestExtern "grind_wasm_guest").sig,
       (checkerBytesExtern "grind_wasm_checker").sig] [] := by
  simp [Fn.callsOk, grind_wasm_solve_and_check_bytes, grind_wasm_solve_and_check_bytes_body,
    Expr.callsOk, Blocks.callsOk, wasmI32x3GuestExtern, checkerBytesExtern, Extern.sig]

/-- `ModuleOk` for the instantiated 1-function TOCTOU host wrapper module
`mkGrindWasmHostMod entryName guestName checkerName` (for any distinct symbol names). -/
public theorem mkGrindWasmHostMod_ok (entryName guestName checkerName : Sym)
    (PostProp : List UInt8 → Prop)
    (hEG : entryName ≠ guestName) (hEC : entryName ≠ checkerName)
    (hGC : guestName ≠ checkerName) :
    ModuleOk (grindWasmHostEnv entryName guestName checkerName PostProp)
      (mkGrindWasmHostMod entryName guestName checkerName) := by
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · simp [Module.namesNodup, Module.names, mkGrindWasmHostMod, mkGrindWasmHostFn,
      wasmI32x3GuestExtern, checkerBytesExtern, hEG, hEC, hGC]
  · rcases pre with _ | ⟨_, _⟩
    · simp only [mkGrindWasmHostMod, List.nil_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl⟩
      refine ⟨renameCallsFunc_wf _ grind_wasm_solve_and_check_bytes_wf, ?_, ?_⟩
      · have hc := renameCallsFunc_callsOk (grindWasmRename guestName checkerName)
          grind_wasm_host_callsOk_base
        simpa [Fn.callsOk, mkGrindWasmHostFn, mkGrindWasmHostMod, grindWasmRename,
          grind_wasm_solve_and_check_bytes, wasmI32x3GuestExtern, checkerBytesExtern,
          Extern.sig] using hc
      · intro xs m Q X hspec
        simp only [mkGrindWasmHostFn, grindWasmHostEnv, true_and, ↓reduceDIte] at hspec
        refine renameCallsFunc_wp (grindWasmRename guestName checkerName) ?_
        refine grind_wasm_host_wp _ PostProp (fun xs' m' Q' X' hg => ?_)
          (fun xs' m' Q' X' hc => ?_) xs m Q X hspec
        · simp only [grindWasmRename, beq_self_eq_true, ↓reduceIte, grindWasmHostEnv]
          simp [hg]
        · simp only [grindWasmRename, grindWasmHostEnv]
          have hne1 : ("grind_wasm_checker" == "grind_wasm_guest") = false := by decide
          simp [hne1, hc]
    · simp [mkGrindWasmHostMod] at hsplit

end LeanQbe.T.Examples.GrindCheckers.WasmHost
