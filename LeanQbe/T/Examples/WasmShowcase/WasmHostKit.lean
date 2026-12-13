/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Parametric Wasm-SFI Host Sandbox Kit (`WasmShowcase.WasmHostKit`)

Parametric 64-byte-aligned Wasm-SFI host-sandbox carve, byte-copy WP, ABI-cast, and
workspace-restore lemmas parameterized by `mc : BitVec 64`, backed by `FrameCalc` V2.5
`sep_frame` and `fperm` (`<= std3`, `0` `sep_cast`, `0` `t_wp_unfold`). Shared across
`WasmShowcase.Proofs` and `Cec.IndInv.WasmPdr.Bridge`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.WasmShowcase

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.FastInterp

/-- Residual workspace + host frame left outside a carved `(w, mb := w + 64, mc)` Wasm sandbox. -/
@[expose] public def wasmHostFrame (po mc : BitVec 64) (n : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  region po (fiAlign64PadNat po.toNat) ⋆
    region (fiAlign64Bv po + 24#64) 40 ⋆
    region (fiAlign64Bv po + 64#64 + mc) (n - fiAlign64PadNat po.toNat - 64 - mc.toNat) ⋆ R

private theorem cell64_to_region {a v : BitVec 64} :
    ∀ m : Mem 64, cell64 a v m → region a 8 m :=
  fun _ h => cell_to_region (b := 8) h

private theorem cell8_to_region {a : BitVec 64} {v : BitVec 8} :
    ∀ m : Mem 64, cell (t := i8) a v m → region a 1 m :=
  fun _ h => cell_to_region (b := 1) h

private theorem region_split_of_sum {a : BitVec 64} {n1 n2 n : Nat}
    (hsum : n = n1 + n2) (hfit : n ≤ 2 ^ 64) :
    region a n = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) := by
  subst hsum
  exact region_split (a := a) (n1 := n1) (n2 := n2) hfit

private theorem region_merge_sum {a b : BitVec 64} {n1 n2 n : Nat}
    (hb : b = a + BitVec.ofNat 64 n1) (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    (region a n1 ⋆ region b n2) = region a n := by
  subst hb
  exact region_merge_eq (a := a) (n1 := n1) (n2 := n2) (n := n) hsum hfit

/-- Pop an 8-byte `cell64` from the head of `(region a n ⋆ R) m`. -/
public theorem wasm_region_pop_cell64 {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region a n ⋆ R) m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ region (a + 8#64) (n - 8) ⋆ R) m := by
  have hsp : region a n = (region a 8 ⋆ region (a + 8#64) (n - 8)) :=
    region_split_of_sum (by omega) hfit
  rw [hsp, sep_assoc] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h1
  have hv64 : cell64 a v m1 := hv
  have hm' := sep_iff.mpr ⟨m1, m2, hu, hd, hv64, h2⟩
  exact ⟨v, by fperm hm'⟩

/-- Store a single byte at offset `i < n` inside `(region a n ⋆ R) m`, preserving the region. -/
public theorem wasm_store_region_u8 {a : BitVec 64} {n i : Nat} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < n) (hfit : n ≤ 2 ^ 64) (hm : (region a n ⋆ R) m) :
    storeOk m i8 (a + BitVec.ofNat 64 i) ∧
      (region a n ⋆ R) (storeMem m i8 (a + BitVec.ofNat 64 i) v) := by
  have hsp1 : region a n = (region a i ⋆ region (a + BitVec.ofNat 64 i) (n - i)) :=
    region_split_of_sum (by omega) hfit
  have hsp2 : region (a + BitVec.ofNat 64 i) (n - i) =
      (region (a + BitVec.ofNat 64 i) 1 ⋆
        region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1))) := by
    rw [region_split_of_sum (n1 := 1) (n2 := n - (i + 1)) (by omega) (by omega),
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm2 : (region (a + BitVec.ofNat 64 i) 1 ⋆
      (region a i ⋆ region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1)) ⋆ R)) m := by
    rw [hsp1, hsp2] at hm
    fperm hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm2
  obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 1) h1
  have hm3 : (cell (t := i8) (a + BitVec.ofNat 64 i) v0 ⋆
      (region a i ⋆ region (a + BitVec.ofNat 64 (i + 1)) (n - (i + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hv0, h2⟩
  obtain ⟨hok, hst⟩ := store_cell (t := i8) v (by decide) hm3
  refine ⟨hok, ?_⟩
  rw [hsp1, hsp2]
  sep_frame hst using [cell8_to_region]

/-- Carve `(region po n ⋆ R) m` and execute the three 64-bit `WasmVmCtx` header stores
(`w ↦ w + 64`, `w + 8 ↦ mc`, `w + 16 ↦ mc`), producing `WasmMemInv true w (w + 64) mc mc`. -/
public theorem wasm_init_vmctx {po : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpad : fiAlign64PadNat po.toNat ≤ n) (havail : 64 ≤ n - fiAlign64PadNat po.toNat)
    (hfit : po.toNat + n < 2 ^ 64)
    (hm : (region po n ⋆ R) m) (mc : BitVec 64)
    (hmc : mc.toNat ≤ n - fiAlign64PadNat po.toNat - 64) :
    let w := fiAlign64Bv po
    let mb := w + 64#64
    let m1 := storeMem m i64 w mb
    let m2 := storeMem m1 i64 (w + 8#64) mc
    let m3 := storeMem m2 i64 (w + 16#64) mc
    storeOk m i64 w ∧
      storeOk m1 i64 (w + 8#64) ∧
      storeOk m2 i64 (w + 16#64) ∧
      WasmMemInv true w mb mc mc (wasmHostFrame po mc n R) m3 := by
  intro w mb m1 m2 m3
  let pad := fiAlign64PadNat po.toNat
  let avail := n - pad
  rw [region_align64_split hfit hpad,
    region_split_of_sum (a := w) (n1 := 64) (n2 := avail - 64) (by omega) (by omega)] at hm
  obtain ⟨v0, hm3⟩ := wasm_region_pop_cell64 (a := w) (n := 64) (by decide) (by decide)
    (by fperm hm : (region w 64 ⋆ (region (w + 64#64) (avail - 64) ⋆ region po pad ⋆ R)) m)
  obtain ⟨v1, hm4⟩ := wasm_region_pop_cell64 (a := w + 8#64) (n := 56) (by decide) (by decide)
    (by fperm hm3 :
      (region (w + 8#64) 56 ⋆ (cell64 w v0 ⋆ region (w + 64#64) (avail - 64) ⋆
        region po pad ⋆ R)) m)
  rw [show w + 8#64 + 8#64 = w + 16#64 by rw [BitVec.add_assoc]; rfl] at hm4
  obtain ⟨v2, hm5⟩ := wasm_region_pop_cell64 (a := w + 16#64) (n := 48) (by decide) (by decide)
    (by fperm hm4 :
      (region (w + 16#64) 48 ⋆ (cell64 w v0 ⋆ cell64 (w + 8#64) v1 ⋆
        region (w + 64#64) (avail - 64) ⋆ region po pad ⋆ R)) m)
  rw [show w + 16#64 + 8#64 = w + 24#64 by rw [BitVec.add_assoc]; rfl,
    show (48 - 8 : Nat) = 40 from rfl,
    show region (w + 64#64) (avail - 64) =
      (region mb mc.toNat ⋆ region (mb + mc) (avail - 64 - mc.toNat)) by
      dsimp only [mb]
      rw [region_split_of_sum (a := w + 64#64) (n1 := mc.toNat) (n2 := avail - 64 - mc.toNat)
        (by omega) (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm5
  obtain ⟨hok1, hm1⟩ := store_cell64 mb
    (by dsimp only [wasmHostFrame, w, mb, pad, avail] at hm5 ⊢; fperm hm5 :
      (cell64 w v0 ⋆ (cell64 (w + 8#64) v1 ⋆ cell64 (w + 16#64) v2 ⋆
        region mb mc.toNat ⋆ wasmHostFrame po mc n R)) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 mc
    (by fperm hm1 :
      (cell64 (w + 8#64) v1 ⋆ (cell64 w mb ⋆ cell64 (w + 16#64) v2 ⋆
        region mb mc.toNat ⋆ wasmHostFrame po mc n R)) m1)
  obtain ⟨hok3, hm3'⟩ := store_cell64 mc
    (by fperm hm2 :
      (cell64 (w + 16#64) v2 ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
        region mb mc.toNat ⋆ wasmHostFrame po mc n R)) m2)
  exact ⟨hok1, hok2, hok3, Nat.le_refl _, by fperm hm3'⟩

/-- Restore `(region po n ⋆ R) m` from `WasmMemInv true (fiAlign64Bv po) (fiAlign64Bv po + 64) ml'
mc (wasmHostFrame po mc n R) m` for any post-call guest linear memory length `ml'`. -/
public theorem wasm_restore_region {po : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpad : fiAlign64PadNat po.toNat ≤ n) (havail : 64 ≤ n - fiAlign64PadNat po.toNat)
    (hfit : po.toNat + n < 2 ^ 64) (mc ml' : BitVec 64)
    (hmc : mc.toNat ≤ n - fiAlign64PadNat po.toNat - 64)
    (hwm : WasmMemInv true (fiAlign64Bv po) (fiAlign64Bv po + 64#64) ml' mc
      (wasmHostFrame po mc n R) m) :
    (region po n ⋆ R) m := by
  let w := fiAlign64Bv po
  let pad := fiAlign64PadNat po.toNat
  let avail := n - pad
  obtain ⟨_, hsep⟩ := hwm
  have hsep1 : ((((region w 8 ⋆ region (w + 8#64) 8) ⋆ region (w + 16#64) 8) ⋆
      region (w + 24#64) 40) ⋆
      (region (w + 64#64) mc.toNat ⋆ region (w + 64#64 + mc) (avail - 64 - mc.toNat)) ⋆
      region po pad ⋆ R) m := by
    dsimp only [wasmHostFrame, w, pad, avail] at hsep ⊢
    sep_frame hsep using [cell64_to_region, cell64_to_region, cell64_to_region]
  have hw64 : (((region w 8 ⋆ region (w + 8#64) 8) ⋆ region (w + 16#64) 8) ⋆
      region (w + 24#64) 40) = region w 64 := by
    rw [region_merge_sum rfl rfl (by decide),
      region_merge_sum rfl rfl (by decide),
      region_merge_sum rfl rfl (by decide)]
  have hmavail : (region (w + 64#64) mc.toNat ⋆
      region (w + 64#64 + mc) (avail - 64 - mc.toNat)) = region (w + 64#64) (avail - 64) :=
    region_merge_sum (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by omega) (by omega)
  rw [hw64, hmavail] at hsep1
  have hsep2 : ((region po pad ⋆ (region w 64 ⋆ region (w + 64#64) (avail - 64))) ⋆ R) m := by
    fperm hsep1
  rw [region_merge_sum (n := avail) rfl (by omega) (by omega),
    ← region_align64_split hfit hpad] at hsep2
  exact hsep2

/-- Cast a 4-`i32`-param, 1-`i32`-result `WasmFnSpec` across ABI parameter/result equalities,
yielding a `WasmSandboxEnvAny` witness for any matching lowered Wasm export. -/
public theorem wasmSandboxEnvAny_call4 {wm : WModule} {wf : WFunc} {fnName : Sym}
    (hmem : wf ∈ wm.funcs) (hnm : wf.name = fnName)
    (hft : (wm.types[wf.typeIdx]?).getD {} = ⟨[.i32, .i32, .i32, .i32], [.i32]⟩)
    (hhas : wm.memory.isSome = true)
    (w fuel : BitVec 64) (a0 a1 a2 a3 : BitVec 32)
    (mb ml mc : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32, i64, i32]) (X : XPost)
    (hm : WasmMemInv true w mb ml mc R m)
    (hpost : ∀ ys m', WasmPost true w mb ml mc fuel [.i32] R ys m' → Q ys m') :
    WasmSandboxEnvAny wm fnName
      [i64, i64, i32, i32, i32, i32] [i32, i64, i32] (w, fuel, a0, a1, a2, a3, ()) m Q X := by
  have ha : [i64, i64, i32, i32, i32, i32] =
      wasmAbiParams ((wm.types[wf.typeIdx]?).getD {}) := by rw [hft]; rfl
  have hb : [i32, i64, i32] =
      wasmAbiResults ((wm.types[wf.typeIdx]?).getD {}) := by rw [hft]; rfl
  refine ⟨fuel.toNat, wf, hmem, ha, hb, hnm.symm, ?_⟩
  have hsp : WasmFnSpec wm.memory.isSome ⟨[.i32, .i32, .i32, .i32], [.i32]⟩ fuel.toNat
      (w, fuel, a0, a1, a2, a3, ()) m Q X := by
    rw [hhas]
    exact ⟨Nat.le_refl _, mb, ml, mc, R, hm, hpost⟩
  revert ha hb
  rw [hft]
  intro ha hb
  cases ha; cases hb
  exact hsp

/-- Direct WP lemma for the 4-instruction unidirectional host-to-Wasm byte-copy loop body
(`%b =i8 load %sa; %da =l add %dst_base, %i; store i8 %b, %da; %i1 =l add %i, 1; continue @cp`),
preserving `WasmMemInv true w mb mc mc FrameRest` without `framecalc.solver` search. -/
public theorem wasm_copy_u8_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {srcBs : List UInt8} {srcBase w mb mc dstOff dstBase len i : BitVec 64} {srcOff : Nat}
    {saArg : Arg Val i64} {J : Cont [i64]}
    {FrameRest Rsrc : Mem 64 → Prop} {m' : Mem 64}
    (hi_lt : i.toNat < len.toNat)
    (hsrc_fit : srcBs.length ≤ 2 ^ 64)
    (hsrc_len : srcOff + len.toNat ≤ srcBs.length)
    (hsa : saArg.val = srcBase + BitVec.ofNat 64 (srcOff + i.toNat))
    (hdst_base : dstBase = mb + dstOff)
    (hdst_le : dstOff.toNat + len.toNat ≤ mc.toNat)
    (hm_src : (Eq (srcBs.At srcBase) ⋆ Rsrc) m')
    (hm_inv : WasmMemInv true w mb mc mc FrameRest m')
    (ih : ∀ i' m'', len.toNat - i'.toNat < len.toNat - i.toNat →
      i'.toNat ≤ len.toNat ∧ WasmMemInv true w mb mc mc FrameRest m'' → J (i', ()) m'') :
    wp Γ Q X
      (.load i8 saArg fun b =>
        .let_ (Op.mk (.add i64) (.var dstBase, .var i, ())) fun da =>
          .store (.var b) (.var da.1)
            (.let_ (Op.mk (.add i64) (.var i, .imm 1#64, ())) fun i1 =>
              .jump J (.var i1.1, ()))) m' := by
  have hb_load : loadVal m' i8 saArg.val =
      some (BitVec.ofNat 8 srcBs[srcOff + i.toNat].toNat) := by
    rw [hsa]
    exact loadu8_At (by omega) hsrc_fit hm_src
  have hda : dstBase + i = mb + BitVec.ofNat 64 (dstOff.toNat + i.toNat) := by
    rw [hdst_base, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq]
  have hm_mb : (region mb mc.toNat ⋆ (cell64 w mb ⋆ cell64 (w + 8#64) mc ⋆
      cell64 (w + 16#64) mc ⋆ FrameRest)) m' := by
    have hs := hm_inv.2
    fperm hs
  obtain ⟨hok_st, hm''_mb⟩ := wasm_store_region_u8 (i := dstOff.toNat + i.toNat)
    (BitVec.ofNat 8 srcBs[srcOff + i.toNat].toNat) (by omega) (by have := mc.isLt; omega) hm_mb
  rw [← hda] at hok_st hm''_mb
  have hm''_inv : WasmMemInv true w mb mc mc FrameRest
      (storeMem m' i8 (dstBase + i) (BitVec.ofNat 8 srcBs[srcOff + i.toNat].toNat)) :=
    ⟨hm_inv.1, by fperm hm''_mb⟩
  have hi1_eq : (i + 1#64).toNat = i.toNat + 1 := by wnf_omega
  exact FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ hb_load
    (FC.C0Stepper.wp_store_of _ _ _ _ _ _ _ _ hok_st
      (ih (i + 1#64) _ (by rw [hi1_eq]; omega) ⟨by rw [hi1_eq]; omega, hm''_inv⟩))

end LeanQbe.T.Examples.WasmShowcase
