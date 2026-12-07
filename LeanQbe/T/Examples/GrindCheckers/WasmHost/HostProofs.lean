/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.WasmHost.HostProgram
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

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

namespace LeanQbe.T.Examples.GrindCheckers.WasmHost

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink
open scoped LeanQbe.T.FC

/-! ## 1. Structural Call-Renaming Preservation (`Wf`, `callsOk`, `wp`) -/

mutual
private theorem renameCallsExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (ren : Sym → Sym)
    {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs} (hwf : Wf G D e₁ e₂) :
    Wf G D (renameCallsExpr ren e₁) (renameCallsExpr ren e₂) := by
  cases hwf with
  | let_ hop hk => exact .let_ hop (fun x y => renameCallsExpr_wf ren (hk x y))
  | load t ha hk => exact .load t ha (fun x y => renameCallsExpr_wf ren (hk x y))
  | store hv ha hk => exact .store hv ha (renameCallsExpr_wf ren hk)
  | call f ha hk => exact .call (ren f) ha (fun x y => renameCallsExpr_wf ren (hk x y))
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
public theorem renameCallsFunc_wf {as rs : List Ty} (ren : Sym → Sym) {f : Func as rs}
    (hwf : f.Wf) : (renameCallsFunc ren f).Wf :=
  fun V₁ V₂ L₁ L₂ x₁ x₂ => renameCallsExpr_wf ren (hwf V₁ V₂ L₁ L₂ x₁ x₂)

mutual
private theorem renameCallsExpr_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (ren : Sym → Sym) :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed exits →
    (renameCallsExpr ren e).callsOk (allowed.map fun s => (ren s.1, s.2.1, s.2.2)) exits
  | .let_ _ k, h => renameCallsExpr_callsOk ren (k (Tup.units _)) h
  | .load _ _ k, h => renameCallsExpr_callsOk ren (k ()) h
  | .store _ _ k, h => renameCallsExpr_callsOk ren k h
  | .call f _ k, ⟨hm, hk⟩ =>
    ⟨List.mem_map.mpr ⟨(f, _, _), hm, rfl⟩, renameCallsExpr_callsOk ren (k (Tup.units _)) hk⟩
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
public theorem renameCallsFunc_callsOk {as rs : List Ty} {allowed : List SigEntry}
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
  | .load _ _ k, m, ⟨v, hv, hk⟩ => ⟨v, hv, renameCallsExpr_wp ren (k v) m hk⟩
  | .store _ _ k, _, ⟨hok, hk⟩ => ⟨hok, renameCallsExpr_wp ren k _ hk⟩
  | .call _ _ k, _, ⟨P, E, hG, hP, hE⟩ =>
    ⟨P, E, hG, fun r m' hr => renameCallsExpr_wp ren (k r) m' (hP r m' hr), hE⟩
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
public theorem renameCallsFunc_wp {as rs : List Ty} {Γ : Env} (ren : Sym → Sym)
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp (fun g as' bs' => Γ (ren g) as' bs') f xs m Q X) :
    Func.wp Γ (renameCallsFunc ren f) xs m Q X :=
  renameCallsExpr_wp ren (f Val Cont xs) m h

/-! ## 2. Arithmetic & Separation-Logic Helpers -/

private theorem bv64_and_mask_le (x m : BitVec 64) : (x &&& m).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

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

private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  simp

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

private theorem region_store_u8_at {base : BitVec 64} {n i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < n) (hn : n ≤ 2 ^ 64)
    (hm : (region base n ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
    (region base n ⋆ R) (storeMem m i8 (base + BitVec.ofNat 64 i) v) := by
  have hn1 : i + (1 + (n - i - 1)) = n := by omega
  have hm1 : (region base i ⋆ region (base + BitVec.ofNat 64 i) 1 ⋆
      region (base + BitVec.ofNat 64 i + 1#64) (n - i - 1) ⋆ R) m := by
    rw [← hn1, region_split (by omega), region_split (by omega)] at hm
    have heq : base + BitVec.ofNat 64 i + BitVec.ofNat 64 1 = base + BitVec.ofNat 64 i + 1#64 :=
      rfl
    rw [heq] at hm
    exact sep_cast hm (by ac_rfl)
  have hm_cell : (region (base + BitVec.ofNat 64 i) 1 ⋆
      (region base i ⋆ region (base + BitVec.ofNat 64 i + 1#64) (n - i - 1) ⋆ R)) m :=
    sep_cast hm1 (by ac_rfl)
  rw [sep_iff] at hm_cell
  obtain ⟨m1, m2, hu, hd, hr1, hrest⟩ := hm_cell
  obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 1) hr1
  have hm_c : (cell (t := i8) (base + BitVec.ofNat 64 i) v0 ⋆
      (region base i ⋆ region (base + BitVec.ofNat 64 i + 1#64) (n - i - 1) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hrest⟩
  have hst := store_cell (t := i8) (a := base + BitVec.ofNat 64 i) v (by decide) hm_c
  refine ⟨hst.1, ?_⟩
  have hm_r1 : (region (base + BitVec.ofNat 64 i) 1 ⋆
      (region base i ⋆ region (base + BitVec.ofNat 64 i + 1#64) (n - i - 1) ⋆ R))
      (storeMem m i8 (base + BitVec.ofNat 64 i) v) :=
    sep_mono (fun _ hc => cell_to_region (b := 1) hc) hst.2
  have hm_merge : ((region base i ⋆
      (region (base + BitVec.ofNat 64 i) 1 ⋆
        region (base + BitVec.ofNat 64 i + BitVec.ofNat 64 1) (n - i - 1))) ⋆ R)
      (storeMem m i8 (base + BitVec.ofNat 64 i) v) :=
    sep_cast hm_r1 (by ac_rfl)
  rw [← region_split (by omega), ← region_split (by omega), hn1] at hm_merge
  exact hm_merge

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
  have h1 : (region workPtr 8 ⋆ region (workPtr + 8#64) 8 ⋆ region (workPtr + 16#64) 8 ⋆
      region (workPtr + 24#64) 8 ⋆ region (workPtr + 32#64) wasmCap ⋆
      region (workPtr + 32#64 + BitVec.ofNat 64 wasmCap) (avail - wasmCap) ⋆ R) m := by
    have ha := cell64_to_region (by framecalc using hm : (cell64 workPtr v0 ⋆ _) m)
    have hb := cell64_to_region (by framecalc using ha : (cell64 (workPtr + 8#64) v1 ⋆ _) m)
    have hc := cell64_to_region (by framecalc using hb : (cell64 (workPtr + 16#64) v2 ⋆ _) m)
    have hd := bytes_to_region_sep (by framecalc using hc :
      (bytes (workPtr + 32#64 + BitVec.ofNat 64 wasmCap) wChk ⋆ _) m)
    rw [hchkLen] at hd
    framecalc using hd
  have h_vm : (region workPtr 32 ⋆ region (workPtr + 32#64) avail ⋆ R) m := by
    have hr1 : (region workPtr 8 ⋆ region (workPtr + BitVec.ofNat 64 8) 8) = region workPtr 16 :=
      region_merge_eq (by omega) (by omega)
    have hr2 : (region workPtr 16 ⋆ region (workPtr + BitVec.ofNat 64 16) 8) =
        region workPtr 24 :=
      region_merge_eq (by omega) (by omega)
    have hr3 : (region workPtr 24 ⋆ region (workPtr + BitVec.ofNat 64 24) 8) =
        region workPtr 32 :=
      region_merge_eq (by omega) (by omega)
    have hr4 : (region (workPtr + 32#64) wasmCap ⋆
        region (workPtr + 32#64 + BitVec.ofNat 64 wasmCap) (avail - wasmCap)) =
        region (workPtr + 32#64) avail :=
      region_merge_eq (by omega) (by omega)
    have htmp : (((((region workPtr 8 ⋆ region (workPtr + BitVec.ofNat 64 8) 8) ⋆
        region (workPtr + BitVec.ofNat 64 16) 8) ⋆ region (workPtr + BitVec.ofNat 64 24) 8) ⋆
        (region (workPtr + 32#64) wasmCap ⋆
          region (workPtr + 32#64 + BitVec.ofNat 64 wasmCap) (avail - wasmCap))) ⋆ R) m := by
      framecalc using h1
    rw [hr1, hr2, hr3, hr4] at htmp
    framecalc using htmp
  have h_all : (region workPtr workLen ⋆ R) m := by
    have hr5 : (region workPtr 32 ⋆ region (workPtr + BitVec.ofNat 64 32) avail) =
        region workPtr workLen :=
      region_merge_eq h32 hwl
    have htmp : ((region workPtr 32 ⋆ region (workPtr + BitVec.ofNat 64 32) avail) ⋆ R) m := by
      framecalc using h_vm
    rwa [hr5] at htmp
  exact region_to_bytes_len h_all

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
        fun p => Expr.ret (Arg.var p.fst, ())) m1 := by
  have hchkLenBv : (availBv - wasmCapBv).toNat = wChk.length := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), havail, hwChkLen]
  let R_chk : Mem 64 → Prop :=
    bytes auxPtr ab ⋆ cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) memLen2 ⋆
    cell64 (workPtr + 16#64) wasmCapBv ⋆ region (workPtr + 24#64) 8 ⋆
    region memBase certOffBv.toNat ⋆
    region (memBase + certOffBv + clen64)
      (wasmCapBv.toNat - certOffBv.toNat - clen64.toNat) ⋆ R
  refine ⟨Q, X, ?_, fun r m' h => by c0_hstraight; exact h, fun _ _ _ _ h => h⟩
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
      ((fun p : Tup Val [i32, i64, i32] =>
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
                           (fun p => Expr.ret (Arg.var p.fst, ()))))))))
        (status, remFuel, certLen, ())) m1 := by
  have haddr1 : workPtr + (1 : BitVec 64) * 8 = workPtr + 8#64 := by simp
  c0_hstraight
  have hld_ml2 : loadVal m1 i64 (workPtr + 8#64) = some memLen2 :=
    loadVal_cell64 (by
      framecalc using hsep1 :
        (cell64 (workPtr + 8#64) memLen2 ⋆ _) m1)
  refine ⟨memLen2, by simpa [haddr1] using hld_ml2, ?_⟩
  c0_hstraight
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
  refine wp_jnz_iff (status ≠ 0#32)
    (by dsimp only [Arg.val]; simp)
    (fun _ => by c0_hstraight; exact hRet0Post) ?_
  intro _
  c0_hstraight
  refine wp_jnz_iff (wasmCapBv.toNat < memLen2.toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq])
    (fun _ => by c0_hstraight; exact hRet0Post) ?_
  intro _
  c0_hstraight
  let clen64 : BitVec 64 := BitVec.setWidth 64 certLen
  have hclen64 : clen64.toNat = certLen.toNat := by
    have := certLen.isLt
    dsimp only [clen64]; simp [BitVec.toNat_setWidth]; omega
  refine wp_jnz_iff (maxCertBv.toNat < clen64.toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq])
    (fun _ => by c0_hstraight; exact hRet0Post) ?_
  intro _
  c0_hstraight
  refine wp_jnz_iff (memLen2.toNat < certOffBv.toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq])
    (fun _ => by c0_hstraight; exact hRet0Post) ?_
  intro hco_le_ml2
  c0_hstraight
  have hrem2 : (memLen2 - certOffBv).toNat = memLen2.toNat - certOffBv.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  refine wp_jnz_iff (memLen2.toNat - certOffBv.toNat < clen64.toNat)
    (by
      dsimp only [Arg.val, BitVec.ult]
      rw [decide_eq_true_eq]
      change (memLen2 - certOffBv).toNat < clen64.toNat ↔ _
      rw [hrem2])
    (fun _ => by c0_hstraight; exact hRet0Post) ?_
  intro hcl_le_rem
  c0_hstraight
  have hco_cl_le : certOffBv.toNat + clen64.toNat ≤ wasmCapBv.toNat := by omega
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
    ac_rfl
  rw [hwasm_sp3] at hsep1
  obtain ⟨cb, hcbLen, hm_cb⟩ := region_to_bytes_len
    (by framecalc using hsep1 : (region (memBase + certOffBv) clen64.toNat ⋆ _) m1)
  exact grind_wasm_host_post_checker Γ PostProp Q X hChecker probPtr probLen auxPtr workPtr
    memBase wasmCapBv memLen2 certOffBv clen64 availBv pb ab cb wChk wb R m1
    hplen hplt hwlt hwl131 havail hwcLe hwcCap hco_cl_le hwChkLen hcbLen hmb hwasm_sp3
    (by framecalc using hm_cb) hQ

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
    c0_hstraight
    refine wp_jnz_iff (iBv.toNat < pb.length)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hplen])
      (fun hlt => by omega) ?_
    intro _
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
    c0_hstraight
    refine wp_jnz_iff (iBv.toNat < pb.length)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hplen])
      ?_ (fun hge => by omega)
    intro hlt
    c0_hstraight
    have hld_p := load_bytes_at (base := probPtr) (i := iBv.toNat) hlt (by omega)
      (by framecalc using hm_l : (bytes probPtr pb ⋆ _) ml)
    have hbv_i : BitVec.ofNat 64 iBv.toNat = iBv := bv64_ofNat_toNat iBv
    rw [hbv_i] at hld_p
    refine ⟨BitVec.ofNat 8 pb[iBv.toNat].toNat, hld_p, ?_⟩
    have hst_d := region_store_u8_at (base := memBase + 16392#64) (n := pb.length)
      (i := iBv.toNat) (BitVec.ofNat 8 pb[iBv.toNat].toNat) hlt (by omega) hm_l
    rw [hbv_i] at hst_d
    refine ⟨hst_d.1, ?_⟩
    c0_hstraight
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    exact ih (iBv + 1#64) _ (by omega) hst_d.2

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
  -- Helper for returning 0#64 preserving untouched (pb, ab, wb, R)
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 wb m rfl hm (fun h => absurd h (by decide))
  c0_hstraight
  -- 1. if (work_len < 131104ULL) return 0
  refine wp_jnz_iff (workLen.toNat < 131104)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
    (fun _ => by c0_hstraight; exact hRet0) ?_
  intro hwl_ge
  have hwl131 : 131104 ≤ wb.length := by omega
  c0_hstraight
  -- Let avail := workLen - 32, raw_cap, then handle the ternary join for wasm_cap
  let availBv : BitVec 64 := workLen - 32#64
  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
  have havail : availBv.toNat = wb.length - 32 := by
    dsimp only [availBv]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hwlen, h32]; omega)), hwlen, h32]
  let rawCapBv : BitVec 64 := (availBv - (availBv >>> 2#64)) &&& 0xFFFFFFFFFFFF0000#64
  have hrawLe : rawCapBv.toNat ≤ wb.length - 32 := havail ▸ bv64_raw_cap_le availBv
  intro Jcap hJcap
  have hAfterCap : ∀ (wasmCapBv : BitVec 64),
      wasmCapBv.toNat ≤ wb.length - 32 →
      wasmCapBv.toNat ≤ 0x40000000 →
      Jcap.1 (wasmCapBv, ()) m := by
    intro wasmCapBv hwcLe hwcCap
    apply hJcap.1 (wasmCapBv, ()) m
    c0_hstraight
    -- 2. if (wasm_cap < 131072ULL) return 0
    refine wp_jnz_iff (wasmCapBv.toNat < 131072)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
      (fun _ => by c0_hstraight; exact hRet0) ?_
    intro hwc_ge
    have hwc131 : 131072 ≤ wasmCapBv.toNat := by omega
    c0_hstraight
    -- 3. if (prob_len > wasm_cap - 16512ULL) return 0
    have h16512 : (16512 : BitVec 64).toNat = 16512 := rfl
    have hsub16512 : (wasmCapBv - (16512 : BitVec 64)).toNat = wasmCapBv.toNat - 16512 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h16512]; omega)), h16512]
    refine wp_jnz_iff (wasmCapBv.toNat - 16512 < pb.length)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hsub16512, hplen])
      (fun _ => by c0_hstraight; exact hRet0) ?_
    intro hpl_le
    have hplCap : pb.length ≤ wasmCapBv.toNat - 16512 := by omega
    c0_hstraight
    -- 4. cert_off = (16392 + prob_len + 7) & ~7; if (cert_off >= wasm_cap) return 0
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
    refine wp_jnz_iff (wasmCapBv.toNat ≤ certOffBv.toNat)
      (by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule]
        rw [decide_eq_true_eq]; rfl)
      (fun _ => by c0_hstraight; exact hRet0) ?_
    intro hco_lt
    have hcoLt : certOffBv.toNat < wasmCapBv.toNat := by omega
    c0_hstraight
    -- 5. max_cert = ((wasm_cap - cert_off) >> 2) & ~7; if (max_cert < 16) return 0
    let remWasmBv : BitVec 64 := wasmCapBv - certOffBv
    have hremWasm : remWasmBv.toNat = wasmCapBv.toNat - certOffBv.toNat := by
      dsimp only [remWasmBv]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    let maxCertBv : BitVec 64 := (remWasmBv >>> 2#64) &&& 0xFFFFFFFFFFFFFFF8#64
    have hmaxCertLe : maxCertBv.toNat ≤ wasmCapBv.toNat - certOffBv.toNat :=
      hremWasm ▸ bv64_shr2_and_not7_le remWasmBv
    refine wp_jnz_iff (maxCertBv.toNat < 16)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
      (fun _ => by c0_hstraight; exact hRet0) ?_
    intro hmc_ge
    c0_hstraight
    -- 6. fuel join: if (aux_len >= 8) fuel = aux64[0] else 100000000
    -- After the fuel join, everything proceeds identically for ANY `fuel : BitVec 64`!
    intro Js hJs
    have hAfterFuel : ∀ (fuel : BitVec 64), Js.1 (fuel, ()) m := by
      intro fuel
      apply hJs.1 (fuel, ()) m
      c0_hstraight
      -- Split `bytes workPtr wb` into vm[0..2] (24 B), pad (8 B), wasm_mem, chk_work.
      have hm_wreg : (region workPtr wb.length ⋆ (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m := by
        have ht : (bytes workPtr wb ⋆ (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R)) m := by
          framecalc using hm
        exact bytes_to_region_sep ht
      have hw_split1 : wb.length = 32 + (wb.length - 32) := by omega
      have hw_split2 : wb.length - 32 = wasmCapBv.toNat + (wb.length - 32 - wasmCapBv.toNat) := by
        omega
      have hm_parts :
          (region workPtr 8 ⋆ region (workPtr + 8#64) 8 ⋆ region (workPtr + 16#64) 8 ⋆
           region (workPtr + 24#64) 8 ⋆ region (workPtr + 32#64) wasmCapBv.toNat ⋆
           region (workPtr + 32#64 + wasmCapBv) (wb.length - 32 - wasmCapBv.toNat) ⋆
           bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R) m := by
        have hbvCap : BitVec.ofNat 64 wasmCapBv.toNat = wasmCapBv := bv64_ofNat_toNat wasmCapBv
        rw [hw_split1, region_split (by omega), hw_split2, region_split (by omega), hbvCap]
          at hm_wreg
        have h32r : region workPtr 32 = (region workPtr 8 ⋆ region (workPtr + 8#64) 8 ⋆
            region (workPtr + 16#64) 8 ⋆ region (workPtr + 24#64) 8) := by
          rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by decide,
            region_split (by decide), region_split (by decide), region_split (by decide)]
          simp only [BitVec.add_assoc]
          have h16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
          have h24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
          rw [h16, h24]
          ac_rfl
        rw [h32r] at hm_wreg
        framecalc using hm_wreg
      -- Convert vm[0..2] to cell64s and chk_work to bytes
      obtain ⟨v0, hm_v0⟩ := region_to_cell64
        (by framecalc using hm_parts : (region workPtr 8 ⋆ _) m)
      obtain ⟨v1, hm_v1⟩ := region_to_cell64
        (by framecalc using hm_v0 : (region (workPtr + 8#64) 8 ⋆ _) m)
      obtain ⟨v2, hm_v2⟩ := region_to_cell64
        (by framecalc using hm_v1 : (region (workPtr + 16#64) 8 ⋆ _) m)
      obtain ⟨wChk, hwChkLen, hm_chk⟩ := region_to_bytes_len
        (by framecalc using hm_v2 :
          (region (workPtr + 32#64 + wasmCapBv) (wb.length - 32 - wasmCapBv.toNat) ⋆ _) m)
      -- Store vm[0] = mem_base, vm[1] = wasm_cap, vm[2] = wasm_cap
      have haddr0 : workPtr + (0 : BitVec 64) * 8 = workPtr := by simp
      have haddr1 : workPtr + (1 : BitVec 64) * 8 = workPtr + 8#64 := by simp
      have haddr2 : workPtr + (2 : BitVec 64) * 8 = workPtr + 16#64 := by simp
      have h0mul8 : ((0 : BitVec 64) * 8 : BitVec 64) = 0#64 := by decide
      let memBase : BitVec 64 := workPtr + 32#64
      obtain ⟨hst0_ok, hst0_m⟩ := store_cell64 memBase
        (by framecalc using hm_chk : (cell64 workPtr v0 ⋆ _) m)
      dsimp only [Arg.val]
      rw [haddr0]
      refine ⟨hst0_ok, ?_⟩
      c0_hstraight
      obtain ⟨hst1_ok, hst1_m⟩ := store_cell64 wasmCapBv
        (by framecalc using hst0_m :
          (cell64 (workPtr + 8#64) v1 ⋆ _) (storeMem m i64 workPtr memBase))
      dsimp only [Arg.val]
      rw [haddr1]
      refine ⟨hst1_ok, ?_⟩
      c0_hstraight
      obtain ⟨hst2_ok, hst2_m⟩ := store_cell64 wasmCapBv
        (by framecalc using hst1_m :
          (cell64 (workPtr + 16#64) v2 ⋆ _)
            (storeMem (storeMem m i64 workPtr memBase) i64 (workPtr + 8#64) wasmCapBv))
      dsimp only [Arg.val]
      rw [haddr2]
      refine ⟨hst2_ok, ?_⟩
      c0_hstraight
      -- Split wasm_mem into [0..1016), [1016..1024), [1024..16384), [16384..16392),
      -- [16392..16392+pb.length), [16392+pb.length..wasmCap)
      let mVm := storeMem (storeMem (storeMem m i64 workPtr memBase) i64
        (workPtr + 8#64) wasmCapBv) i64 (workPtr + 16#64) wasmCapBv
      let R_host : Mem 64 → Prop :=
        region (workPtr + 24#64) 8 ⋆ bytes (memBase + wasmCapBv) wChk ⋆
          bytes probPtr pb ⋆ bytes auxPtr ab ⋆ R
      have hmVm : (region memBase wasmCapBv.toNat ⋆
          cell64 workPtr memBase ⋆ cell64 (workPtr + 8#64) wasmCapBv ⋆
          cell64 (workPtr + 16#64) wasmCapBv ⋆ R_host) mVm := by
        dsimp only [mVm, R_host]
        framecalc using hst2_m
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
        rw [h1, h2, h3]
        ac_rfl
      rw [hwm_split] at hmVm
      obtain ⟨vInit, hm_init⟩ := region_to_cell64
        (by framecalc using hmVm : (region (memBase + 1016#64) 8 ⋆ _) mVm)
      obtain ⟨hstInit_ok, hstInit_m⟩ := store_cell64 0#64 hm_init
      dsimp only [Arg.val]
      rw [h0mul8, BitVec.add_zero]
      refine ⟨hstInit_ok, ?_⟩
      c0_hstraight
      obtain ⟨vLen, hm_len⟩ := region_to_cell64
        (by framecalc using hstInit_m :
          (region (memBase + 16384#64) 8 ⋆ _) (storeMem mVm i64 (memBase + 1016#64) 0#64))
      obtain ⟨hstLen_ok, hstLen_m⟩ := store_cell64 probLen hm_len
      dsimp only [Arg.val]
      rw [h0mul8, BitVec.add_zero]
      refine ⟨hstLen_ok, ?_⟩
      c0_hstraight
      -- Byte-copy loop: while (i < prob_len) { dst[i] = prob[i]; i = i + 1; }
      intro Jloop hJloop
      dsimp only [Arg.val]
      let R_tail : Mem 64 → Prop :=
        region (workPtr + 24#64) 8 ⋆ bytes (memBase + wasmCapBv) wChk ⋆ bytes auxPtr ab ⋆ R
      refine grind_wasm_host_copy_loop Γ Q X probPtr probLen workPtr memBase wasmCapBv pb R_tail
        Jloop _ hJloop hplen hplt hwm_split ?_ pb.length 0#64 _ (by simp)
        (by dsimp only [mVm, R_host, R_tail] at hstLen_m ⊢; framecalc using hstLen_m)
      intro ml hInv
      c0_hstraight
      refine ⟨WasmPost true workPtr memBase wasmCapBv wasmCapBv fuel [.i32]
          (bytes probPtr pb ⋆ R_tail),
        fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => False.elim h⟩
      · exact hGuest _ ml _ _ ⟨memBase, wasmCapBv, wasmCapBv, bytes probPtr pb ⋆ R_tail,
          hInv, fun _ _ h => h⟩
      · rintro ⟨status, remFuel, certLen, ⟨⟩⟩ m1 ⟨_, _, memLen2, hlen_ge, hlen_le, hsep1⟩
        exact grind_wasm_host_post_guest Γ PostProp Q X hChecker probPtr probLen auxPtr workPtr
          memBase availBv wasmCapBv certOffBv maxCertBv memLen2 status remFuel certLen pb ab wChk
          wb R m1 hplen hplt hwlt hwl131 rfl havail hwcLe hwcCap hcoLt hwChkLen hlen_ge hlen_le
          (by dsimp only [R_tail] at hsep1; framecalc using hsep1) hQ
    -- Discharge the `if (aux_len >= 8ULL)` branch into `Js.1`
    refine wp_jnz_iff (8 ≤ ab.length)
      (by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule]
        rw [decide_eq_true_eq, halen]; rfl)
      ?_ (fun _ => by c0_hstraight; exact hAfterFuel 100000000#64)
    intro haux8
    c0_hstraight
    have hm_ab : (bytes auxPtr ab ⋆ (bytes probPtr pb ⋆ bytes workPtr wb ⋆ R)) m := by
      framecalc using hm
    have hld_aux := loadVal_bytes_u64_zero (by omega) (by omega) hm_ab
    refine ⟨_, by simpa [show ((0 : BitVec 64) * 8 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero] using hld_aux, ?_⟩
    c0_hstraight
    exact hAfterFuel _
  -- Discharge the `raw_cap > 0x40000000` ternary join into `Jcap.1`
  c0_hstraight
  refine wp_jnz_iff (0x40000000 < rawCapBv.toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
    (fun hgt => hAfterCap 0x40000000#64
      (by have h0 : (0x40000000#64 : BitVec 64).toNat = 0x40000000 := rfl; omega)
      (by decide))
    (fun hle => hAfterCap rawCapBv hrawLe (by omega))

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
