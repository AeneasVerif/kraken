/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Vibesat.Spec.Search.Base
public import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# Staged FrameCalc WP Helpers for `vibesat_solve_bytes` Wasm Carving
(`Vibesat.Proofs.Search.CarveStages`)

Verifies the 2048-word Wasm zero loop (`zero_wasm_loop_wp`), header probe + bounds checks
(`vibesat_solve_bytes_carve_body_wp`), and full `wasm_bytes` clamping + carving stage
(`vibesat_solve_bytes_carve_wp`) producing `CarveInv`
(`set_option framecalc.check true`, `0` legacy `Kissat` Proof imports, `0` hub imports,
`0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open Std Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.Proofs.Internal
open LeanQbe.T.Examples.Vibesat.Spec

private theorem zero_wasm_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region base 16384 ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (region base 16384 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .imm 2048, ())) fun cnd =>
          .jnz (.var cnd.fst)
            (.let_ (op2 (.mul i64) (.var p.fst) (.imm 8)) fun off =>
              .let_ (op2 (.add i64) (.var base) (.var off.fst)) fun addr =>
                .store (t := i64) (.imm 0) (.var addr.fst)
                  (.let_ (op2 (.add i64) (.var p.fst) (.imm 1)) fun nxt =>
                    .jump Jlp.fst (.var nxt.fst, ())))
            k) .nil)
        (fun Jlp => .jump Jlp.fst (.imm 0, ()))) m := by
  have hm0_ex : ∃ xs0 : List (BitVec 64), xs0.length = 2048 ∧ (array64 base xs0 ⋆ R) m := by
    have hm1 := sep_mono (fun _ hr => region_to_array64 2048 (by decide) hr) hm
    simp only [sep_ex_l, sep_pure_l] at hm1
    exact hm1
  obtain ⟨xs0, hlen0, hm0⟩ := hm0_ex
  let St := BitVec 64 × List (BitVec 64)
  fwhile (proj := fun st : St => (st.1, ()))
    (μ := fun st : St => 2048 - st.1.toNat)
    (inv := fun st : St => st.1.toNat ≤ 2048 ∧ st.2.length = 2048)
    (mem := fun st : St => array64 base st.2)
    (R := R)
  · rename_i J hJ
    sym =>
      fsteps_nogrp
      ftactic => exact hJ (0#64, xs0) m ⟨Nat.zero_le _, hlen0⟩ hm0
  · rename_i J st m' hInv hmx ih
    rcases st with ⟨i, xs⟩
    rcases hInv with ⟨hi, hxlen⟩
    dsimp only at *
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt_n : i.toNat < 2048 := by bv_omega
          have hi_lt : i.toNat < xs.length := by omega
          have hidx8 : (i * 8#64).toNat / 8 = i.toNat := by bv_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              have hi1_le : (i + 1#64).toNat ≤ 2048 := by bv_omega
              have hlt_m : 2048 - (i + 1#64).toNat < 2048 - i.toNat := by bv_omega
              rw [hidx8] at *
              exact ih (i + 1#64, xs.set i.toNat 0#64) _ hlt_m
                ⟨hi1_le, by simp [hxlen]⟩ (by framecalc)
      · ftactic =>
          have hreg := sep_mono (fun _ ha => by
            have hr := array64_to_region (by rw [hxlen]; decide) ha
            rw [hxlen] at hr; exact hr) hmx
          exact hk m' hreg

@[expose] public def vibesatCarveZeroExpr (memBase memBytes vmCtx p27 : Val i64)
    (Js4 : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]])
    (fun Jlp => Blocks.cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .imm 2048, ())) fun cnd =>
        .jnz (.var cnd.fst)
          (.let_ (op2 (.mul i64) (.var p.fst) (.imm 8)) fun off =>
            .let_ (op2 (.add i64) (.var memBase) (.var off.fst)) fun addr =>
              .store (t := i64) (.imm 0) (.var addr.fst)
                (.let_ (op2 (.add i64) (.var p.fst) (.imm 1)) fun nxt =>
                  .jump Jlp.fst (.var nxt.fst, ())))
          (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun s0 =>
            .let_ (op2 (.mul i64) (.var s0.fst) (.imm 8)) fun o0 =>
              .let_ (op2 (.add i64) (.var vmCtx) (.var o0.fst)) fun a0 =>
                .store (t := i64) (.var memBase) (.var a0.fst)
                  (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
                    .let_ (op2 (.mul i64) (.var s1.fst) (.imm 8)) fun o1 =>
                      .let_ (op2 (.add i64) (.var vmCtx) (.var o1.fst)) fun a1 =>
                        .store (t := i64) (.var memBytes) (.var a1.fst)
                          (.let_ (Op.mk (.sext 32 64) (.imm 2, ())) fun s2 =>
                            .let_ (op2 (.mul i64) (.var s2.fst) (.imm 8)) fun o2 =>
                              .let_ (op2 (.add i64) (.var vmCtx) (.var o2.fst)) fun a2 =>
                                .store (t := i64) (.var memBytes) (.var a2.fst)
                                  (.jump Js4 (.var p27, .var vmCtx, ()))))))
      .nil)
    (fun Jlp => .jump Jlp.fst (.imm 0, ()))

@[expose] public def vibesatCarveParseHdrExpr
    (cnf_ptr cnf_len avail memBytes vmCtx p21 p26 p27 : Val i64)
    (Js2 : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun _ => Blocks.cons (fun p => .jump Js2 (.var p.fst, .var p.snd.fst, ())) .nil)
    (fun Js3 =>
      .let_ (op2 (.add i64) (.var cnf_ptr) (.var cnf_len)) fun p28 =>
        .call (as := [i64, i64, i64]) (bs := [.bool])
          "kissat_parse_header" (.var cnf_ptr, .var p28.fst, .var p26, ()) fun p29 =>
          .jnz (.var p29.fst)
            (.load i64 (.var p26) fun ld =>
              .let_ (op2 (.add i64) (.var p26) (.imm 8)) fun p30 =>
                .load i64 (.var p30.fst) fun ld1 =>
                  .call (as := [i64]) (bs := [i64]) "kissat_fixed_bytes" (.var ld, ()) fun p31 =>
                    .let_ (op2 (.sub i64) (.var p27) (.imm 2304)) fun p32 =>
                      .group (sig := [[i64, i64]])
                        (fun _ => Blocks.cons (fun p =>
                          .jump Js3.fst (.var p.fst, .var p.snd.fst, ())) .nil)
                        (fun Js4 =>
                          .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                            (.var p32.fst, .var p31.fst, ())) fun p33 =>
                            .jnz (.var p33.fst)
                              (.let_ (op2 (.sub i64) (.var p32.fst) (.var p31.fst)) fun p34 =>
                                .let_ (op2 (.mul i64) (.var ld1) (.imm 40)) fun p35 =>
                                  .let_ (op2 (.add i64) (.var p35.fst) (.imm 136)) fun p36 =>
                                    .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                                      (.var p34.fst, .var p36.fst, ())) fun p37 =>
                                      .jnz (.var p37.fst)
                                        (vibesatCarveZeroExpr p21 memBytes vmCtx p27 Js4.fst)
                                        (.jump Js4.fst (.var avail, .imm 0, ())))
                              (.jump Js4.fst (.var avail, .imm 0, ()))))
            (.jump Js3.fst (.var avail, .imm 0, ())))

public abbrev vibesatCarveBodyExpr (cnf_ptr cnf_len base avail memBytes vmCtx : Val i64)
    (Jpar : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .let_ (op2 (.add i64) (.imm 3456) (.imm 65536)) fun p15 =>
  .group (sig := [[i64, i64]])
    (fun _ => Blocks.cons (fun p => .jump Jpar (.var p.fst, .var p.snd.fst, ())) .nil)
    (fun Js1 =>
      .let_ (op2 (.add i64) (.var base) (.var p15.fst)) fun p16 =>
        .let_ (op2 (.add i64) (.var p16.fst) (.var memBytes)) fun p17 =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var vmCtx, .var p17.fst, ())) fun p18 =>
            .jnz (.var p18.fst)
              (.let_ (op2 (.sub i64) (.var vmCtx) (.var memBytes)) fun p19 =>
                .let_ (Op.mk (.not i64) (.imm 15, ())) fun p20 =>
                  .let_ (op2 (.and i64) (.var p19.fst) (.var p20.fst)) fun p21 =>
                    .group (sig := [[i64, i64]])
                      (fun _ => Blocks.cons
                        (fun p => .jump Js1.fst (.var p.fst, .var p.snd.fst, ())) .nil)
                      (fun Js2 =>
                        .let_ (op2 (.add i64) (.var base) (.var p15.fst)) fun p22 =>
                          .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                            (.var p21.fst, .var p22.fst, ())) fun p23 =>
                            .jnz (.var p23.fst)
                              (.let_ (op2 (.add i64) (.var p21.fst) (.var memBytes)) fun p24 =>
                                .let_ (Op.mk (.cmp .ule i64 .bool rfl)
                                  (.var p24.fst, .var vmCtx, ())) fun p25 =>
                                  .jnz (.var p25.fst)
                                    (.let_ (op2 (.add i64) (.var base) (.imm 2304)) fun p26 =>
                                      .let_ (op2 (.sub i64) (.var p21.fst) (.var base)) fun p27 =>
                                        vibesatCarveParseHdrExpr cnf_ptr cnf_len avail memBytes
                                          vmCtx p21.fst p26.fst p27.fst Js2.fst)
                                    (.jump Js2.fst (.var avail, .imm 0, ())))
                              (.jump Js2.fst (.var avail, .imm 0, ()))))
              (.jump Js1.fst (.var avail, .imm 0, ())))

private theorem loadVal_dimacs_mv (d : KissatDimacs) (d_ptr : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 d_ptr = some d.mv := by
  have hcell : ∃ F : Mem 64 → Prop, (cell64 d_ptr d.mv ⋆ F) m := by
    framecalc using hm
  obtain ⟨_, hF⟩ := hcell
  exact loadVal_cell64 hF

private theorem loadVal_dimacs_nc (d : KissatDimacs) (d_ptr : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (d.At d_ptr) ⋆ R) m) :
    loadVal m i64 (d_ptr + 8#64) = some d.nc := by
  have hcell : ∃ F : Mem 64 → Prop, (cell64 (d_ptr + 8#64) d.nc ⋆ F) m := by
    framecalc using hm
  obtain ⟨_, hF⟩ := hcell
  exact loadVal_cell64 hF

private theorem vibesat_carve_after_hdr_wp {Γ : Env}
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec)
    {cnf_ptr work_ptr memBytes vmCtx : BitVec 64} {cnfBytes : List UInt8}
    {wlen mv nc gap1 tailRem : Nat}
    {memBase avail' : BitVec 64} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js3 : Cont [i64, i64]}
    (hfit_hdr : alignPad work_ptr + m6HdrTotalBytes ≤ wlen)
    (hfit_w : work_ptr.toNat + wlen < 2 ^ 64)
    (hmv_b : mv < dimacsBound) (hnc_b : nc < dimacsBound)
    (hph : Ref.parseHeader cnfBytes = some (mv, nc, cnfBytes.drop 0) ∨
      ∃ rest, Ref.parseHeader cnfBytes = some (mv, nc, rest))
    (hvm_lo : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
      (wlen - alignPad work_ptr) - 63 ≤ vmCtx.toNat)
    (hmem_lo : 524288 ≤ memBytes.toNat)
    (hmemBase_ge : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat + 68992 ≤
      memBase.toNat)
    (hmemBase_le : memBase.toNat + memBytes.toNat ≤ vmCtx.toNat)
    (htotal_sum : alignPad work_ptr + avail'.toNat + memBytes.toNat + gap1 + 24 + tailRem = wlen)
    (hav'_toNat : avail'.toNat = memBase.toNat -
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat)
    (hmemBase_eq : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) +
      BitVec.ofNat 64 avail'.toNat = memBase)
    (hvm24_eq : memBase + memBytes + BitVec.ofNat 64 gap1 = vmCtx)
    (hm1_reg : (bytes cnf_ptr cnfBytes ⋆
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) avail'.toNat ⋆
      region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
      region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m1)
    (hmerge_all : ∀ m',
      (bytes cnf_ptr cnfBytes ⋆
        region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) avail'.toNat ⋆
        region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
        region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
        region work_ptr (alignPad work_ptr) ⋆ R) m' →
      CarveInv cnf_ptr work_ptr cnfBytes wlen R
        (BitVec.ofNat 64 (wlen - alignPad work_ptr)) 0#64 m')
    (hJs3 : ∀ xs m', CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m' → Js3 xs m') :
    wp Γ Q X
      (.call (as := [i64]) (bs := [i64]) "kissat_fixed_bytes"
        (.var (BitVec.ofNat 64 mv), ()) fun p31 =>
        .let_ (op2 (.sub i64) (.var avail') (.imm 2304)) fun p32 =>
          .group (sig := [[i64, i64]])
            (fun _ => Blocks.cons (fun p => .jump Js3 (.var p.fst, .var p.snd.fst, ())) .nil)
            (fun Js4 =>
              .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p32.fst, .var p31.fst, ())) fun p33 =>
                .jnz (.var p33.fst)
                  (.let_ (op2 (.sub i64) (.var p32.fst) (.var p31.fst)) fun p34 =>
                    .let_ (op2 (.mul i64) (.var (BitVec.ofNat 64 nc)) (.imm 40)) fun p35 =>
                      .let_ (op2 (.add i64) (.var p35.fst) (.imm 136)) fun p36 =>
                        .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                          (.var p34.fst, .var p36.fst, ())) fun p37 =>
                          .jnz (.var p37.fst)
                            (vibesatCarveZeroExpr memBase memBytes vmCtx avail' Js4.fst)
                            (.jump Js4.fst
                              (.var (BitVec.ofNat 64 (wlen - alignPad work_ptr)), .imm 0, ())))
                  (.jump Js4.fst
                    (.var (BitVec.ofNat 64 (wlen - alignPad work_ptr)), .imm 0, ())))) m1 := by
  let base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let avail := BitVec.ofNat 64 (wlen - alignPad work_ptr)
  have hpad : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  have hbm8 : base.toNat % 8 = 0 := base_mod8_eq0 hfit_hdr hfit_w
  have hdim_b : Ref.dimacsBound ≤ 10 ^ 9 := by unfold Ref.dimacsBound; decide
  have hmva : (BitVec.ofNat 64 mv).toNat < 2 * dimacsBound := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_call_of_spec _ _ (hFixed (BitVec.ofNat 64 mv, ()) m1 _ X ⟨hmva, ?_⟩)
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin (fun xs m' => CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m')
      · rename_i _u xs m' hp
        sym =>
          fsteps_nogrp
          ftactic => exact hp
      · rename_i Js4 hJs4
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h2304 : (2304 : BitVec 64).toNat = 2304 := rfl
              have h40 : (40 : BitVec 64).toNat = 40 := rfl
              have h136 : (136 : BitVec 64).toNat = 136 := rfl
              have hav_lt : avail'.toNat < 2 ^ 64 := avail'.isLt
              have hfb_lt : Internal.fullFixedBytes mv < 2 ^ 64 := by
                unfold Internal.fullFixedBytes Internal.valsBytes Internal.markBytes
                  Internal.u32FullBytes Internal.fullMinDepthOf
                split <;> omega
              have hmv_mod : mv % 2 ^ 64 = mv := Nat.mod_eq_of_lt (by omega)
              have hnc_mod : nc % 2 ^ 64 = nc := Nat.mod_eq_of_lt (by omega)
              rename_i hc1
              rw [hmv_mod, h2304] at hc1
              rw [hmv_mod, hnc_mod, h2304, h40, h136] at hc
              have hge_fb : Internal.fullFixedBytes mv ≤ avail'.toNat - 2304 := by omega
              have hcl_le : nc * 40 + 136 ≤ (avail'.toNat - 2304) - Internal.fullFixedBytes mv := by
                omega
              have hreg_mem_split : ∀ m',
                  (region memBase memBytes.toNat) m' ↔
                    (region memBase 16384 ⋆
                      region (memBase + 16384#64) (memBytes.toNat - 16384)) m' := by
                intro m'
                have hs := region_split (a := memBase) (n1 := 16384) (n2 := memBytes.toNat - 16384)
                  (by omega)
                rw [show 16384 + (memBytes.toNat - 16384) = memBytes.toNat from by omega] at hs
                exact ⟨fun h => hs ▸ h, fun h => hs.symm ▸ h⟩
              have hm1_z : (region memBase 16384 ⋆
                  (region (memBase + 16384#64) (memBytes.toNat - 16384) ⋆ bytes cnf_ptr cnfBytes ⋆
                    region base avail'.toNat ⋆ region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
                    region (vmCtx + 24#64) tailRem ⋆
                    region work_ptr (alignPad work_ptr) ⋆ R)) m1 := by
                have hm1_r' : (region memBase memBytes.toNat ⋆
                    (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
                      region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
                      region (vmCtx + 24#64) tailRem ⋆
                      region work_ptr (alignPad work_ptr) ⋆ R)) m1 := by
                  framecalc using hm1_reg
                have h1 : ((region memBase 16384 ⋆
                    region (memBase + 16384#64) (memBytes.toNat - 16384)) ⋆
                    (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
                      region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
                      region (vmCtx + 24#64) tailRem ⋆
                      region work_ptr (alignPad work_ptr) ⋆ R)) m1 :=
                  sep_mono (fun _ h => (hreg_mem_split _).mp h) hm1_r'
                framecalc using h1
              unfold vibesatCarveZeroExpr
              refine zero_wasm_loop_wp hm1_z fun m2 hm2 => ?_
              have hm2_mem : (region vmCtx 24 ⋆
                  (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
                    region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                    region (vmCtx + 24#64) tailRem ⋆
                    region work_ptr (alignPad work_ptr) ⋆ R)) m2 := by
                have hm2' : ((region memBase 16384 ⋆
                    region (memBase + 16384#64) (memBytes.toNat - 16384)) ⋆
                    (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
                      region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
                      region (vmCtx + 24#64) tailRem ⋆
                      region work_ptr (alignPad work_ptr) ⋆ R)) m2 := by
                  framecalc using hm2
                have h1 : (region memBase memBytes.toNat ⋆
                    (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
                      region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
                      region (vmCtx + 24#64) tailRem ⋆
                      region work_ptr (alignPad work_ptr) ⋆ R)) m2 :=
                  sep_mono (fun _ h => (hreg_mem_split _).mpr h) hm2'
                framecalc using h1
              have hcells_ex := sep_mono (fun _ h => region24_to_cells3 h) hm2_mem
              simp only [sep_ex_l] at hcells_ex
              obtain ⟨c0, c1, c2, hm2_cells⟩ := hcells_ex
              have hc_assoc : (cell64 vmCtx c0 ⋆ (cell64 (vmCtx + 8#64) c1 ⋆
                  cell64 (vmCtx + 16#64) c2 ⋆ bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
                  region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                  region (vmCtx + 24#64) tailRem ⋆
                  region work_ptr (alignPad work_ptr) ⋆ R)) m2 := by
                framecalc using hm2_cells
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hvm_ne0 : vmCtx ≠ 0#64 := by
                    intro hz; rw [hz] at hvm_lo; simp at hvm_lo; omega
                  unfold CarveInv; simp only [hvm_ne0, ↓reduceIte]
                  refine ⟨memBase, memBytes, gap1, tailRem, hbm8, by omega,
                    htotal_sum, hmemBase_eq.symm.trans
                      (congrArg (base + ·) (BitVec.eq_of_toNat_eq (by simp))),
                    hvm24_eq.symm, by omega, ?_, ?_⟩
                  · intro mv' nc' rest' hph'
                    have hfb_eq :
                        Internal.fullFixedBytes mv = Spec.fullFixedBytes mv := rfl
                    rcases hph with hph0 | ⟨_, hph0⟩ <;> rw [hph0] at hph'
                    · have heq := Option.some.inj hph'
                      have hmv' : mv' = mv := (congrArg Prod.fst heq).symm
                      have hnc' : nc' = nc := (congrArg (fun p => p.2.1) heq).symm
                      subst hmv'; subst hnc'
                      have hex : fullM6ExtBytes = 2304 := rfl
                      omega
                    · have heq := Option.some.inj hph'
                      have hmv' : mv' = mv := (congrArg Prod.fst heq).symm
                      have hnc' : nc' = nc := (congrArg (fun p => p.2.1) heq).symm
                      subst hmv'; subst hnc'
                      have hex : fullM6ExtBytes = 2304 := rfl
                      omega
                  · refine ⟨Nat.le_refl _, ?_⟩
                    dsimp only [Arg.val, base] at *
                    framecalc
          · ftactic => exact hmerge_all m1 hm1_reg
          · ftactic => exact hmerge_all m1 hm1_reg

private theorem vibesat_carve_parse_hdr_wp {Γ : Env}
    (hParseHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec)
    {cnf_ptr cnf_len work_ptr memBytes vmCtx memBase avail' p21 p26 p27 : BitVec 64}
    {cnfBytes : List UInt8} {wlen gap1 tailRem : Nat}
    {d0 : KissatDimacs} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {Js2 : Cont [i64, i64]}
    (hp21 : p21 = memBase)
    (hp26 : p26 = (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) + 2304#64)
    (hp27 : p27 = avail')
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_hdr : alignPad work_ptr + m6HdrTotalBytes ≤ wlen)
    (hclen : cnf_len = BitVec.ofNat 64 cnfBytes.length)
    (hvm_lo : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
      (wlen - alignPad work_ptr) - 63 ≤ vmCtx.toNat)
    (hmem_lo : 524288 ≤ memBytes.toNat)
    (hmemBase_ge : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat + 68992 ≤
      memBase.toNat)
    (hmemBase_le : memBase.toNat + memBytes.toNat ≤ vmCtx.toNat)
    (htotal_sum : alignPad work_ptr + avail'.toNat + memBytes.toNat + gap1 + 24 + tailRem = wlen)
    (hav'_toNat : avail'.toNat = memBase.toNat -
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat)
    (hmemBase_eq : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) +
      BitVec.ofNat 64 avail'.toNat = memBase)
    (hvm24_eq : memBase + memBytes + BitVec.ofNat 64 gap1 = vmCtx)
    (hreg_base_split : ∀ m',
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) avail'.toNat) m' ↔
        (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) 2304 ⋆
          region ((work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) + 2304#64) 32 ⋆
          region ((work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) + 2336#64)
            (avail'.toNat - 2336)) m')
    (hm_ds : (Eq (d0.At ((work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) + 2304#64)) ⋆
      (bytes cnf_ptr cnfBytes ⋆
        region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) 2304 ⋆
        region ((work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) + 2336#64)
          (avail'.toNat - 2336) ⋆
        region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
        region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
        region work_ptr (alignPad work_ptr) ⋆ R)) m)
    (hmerge_all : ∀ m',
      (bytes cnf_ptr cnfBytes ⋆
        region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) avail'.toNat ⋆
        region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
        region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
        region work_ptr (alignPad work_ptr) ⋆ R) m' →
      CarveInv cnf_ptr work_ptr cnfBytes wlen R
        (BitVec.ofNat 64 (wlen - alignPad work_ptr)) 0#64 m')
    (hJs2 : ∀ xs m', CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m' → Js2 xs m') :
    wp Γ Q X
      (vibesatCarveParseHdrExpr cnf_ptr cnf_len
        (BitVec.ofNat 64 (wlen - alignPad work_ptr)) memBytes vmCtx p21 p26 p27 Js2) m := by
  subst p21; subst p26; subst p27
  let base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  unfold vibesatCarveParseHdrExpr
  fjoin (fun xs m' => CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m')
  · rename_i _u3 xs3 m'3 hp3
    rcases xs3 with ⟨_, _, ⟨⟩⟩
    exact hJs2 _ m'3 hp3
  · rename_i Js3 hJs3
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_of_spec _ _
          (hParseHdr (cnf_ptr, cnf_ptr + cnf_len, base + 2304#64, ()) m _ X
            ⟨d0, cnfBytes,
              region base 2304 ⋆ region (base + 2336#64) (avail'.toNat - 2336) ⋆
                region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
                region work_ptr (alignPad work_ptr) ⋆ R,
              by rw [hclen], hfit_cnf, by framecalc using hm_ds, ?_⟩)
        cases hph : Ref.parseHeader cnfBytes with
        | none =>
          intro d1 m1 hm1
          have hm1_r : (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
              region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
              region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
              region work_ptr (alignPad work_ptr) ⋆ R) m1 := by
            have hm1' : (Eq (d1.At (base + 2304#64)) ⋆
                (bytes cnf_ptr cnfBytes ⋆ region base 2304 ⋆
                  region (base + 2336#64) (avail'.toNat - 2336) ⋆
                  region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                  region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
                  region work_ptr (alignPad work_ptr) ⋆ R)) m1 := by framecalc using hm1
            have h1 : (region (base + 2304#64) 32 ⋆
                (bytes cnf_ptr cnfBytes ⋆ region base 2304 ⋆
                  region (base + 2336#64) (avail'.toNat - 2336) ⋆
                  region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                  region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
                  region work_ptr (alignPad work_ptr) ⋆ R)) m1 :=
              sep_mono (fun _ h => kissatDimacs_to_region32 h) hm1'
            have h1' : ((region base 2304 ⋆ region (base + 2304#64) 32 ⋆
                region (base + 2336#64) (avail'.toNat - 2336)) ⋆
                (bytes cnf_ptr cnfBytes ⋆ region memBase memBytes.toNat ⋆
                  region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
                  region (vmCtx + 24#64) tailRem ⋆
                  region work_ptr (alignPad work_ptr) ⋆ R)) m1 := by framecalc using h1
            have h2 : (region base avail'.toNat ⋆ (bytes cnf_ptr cnfBytes ⋆
                region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
                region work_ptr (alignPad work_ptr) ⋆ R)) m1 :=
              sep_mono (fun _ h => (hreg_base_split _).mpr h) h1'
            framecalc using h2
          sym =>
            fsteps_nogrp
            ftactic => exact hmerge_all m1 hm1_r
        | some t =>
          rcases t with ⟨mv, nc, rest⟩
          intro j m1 hmv_b hnc_b hj hdrop hm1
          let d1 : KissatDimacs :=
            { d0 with mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
                      cur := cnf_ptr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 nc }
          have hm1_d : (Eq (d1.At (base + 2304#64)) ⋆
              (bytes cnf_ptr cnfBytes ⋆ region base 2304 ⋆
                region (base + 2336#64) (avail'.toNat - 2336) ⋆
                region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
                region work_ptr (alignPad work_ptr) ⋆ R)) m1 := by framecalc using hm1
          have hld_mv : loadVal m1 i64 (base + 2304#64) = some (BitVec.ofNat 64 mv) :=
            loadVal_dimacs_mv d1 (base + 2304#64) _ m1 hm1_d
          have hld_nc : loadVal m1 i64 (base + 2304#64 + 8#64) = some (BitVec.ofNat 64 nc) :=
            loadVal_dimacs_nc d1 (base + 2304#64) _ m1 hm1_d
          have hm1_reg : (bytes cnf_ptr cnfBytes ⋆
              region base avail'.toNat ⋆ region memBase memBytes.toNat ⋆
              region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
              region (vmCtx + 24#64) tailRem ⋆
              region work_ptr (alignPad work_ptr) ⋆ R) m1 := by
            have h1 : (region (base + 2304#64) 32 ⋆
                (bytes cnf_ptr cnfBytes ⋆ region base 2304 ⋆
                  region (base + 2336#64) (avail'.toNat - 2336) ⋆
                  region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                  region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
                  region work_ptr (alignPad work_ptr) ⋆ R)) m1 :=
              sep_mono (fun _ h => kissatDimacs_to_region32 h) hm1_d
            have h1' : ((region base 2304 ⋆ region (base + 2304#64) 32 ⋆
                region (base + 2336#64) (avail'.toNat - 2336)) ⋆
                (bytes cnf_ptr cnfBytes ⋆ region memBase memBytes.toNat ⋆
                  region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
                  region (vmCtx + 24#64) tailRem ⋆
                  region work_ptr (alignPad work_ptr) ⋆ R)) m1 := by framecalc using h1
            have h2 : (region base avail'.toNat ⋆ (bytes cnf_ptr cnfBytes ⋆
                region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
                region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
                region work_ptr (alignPad work_ptr) ⋆ R)) m1 :=
              sep_mono (fun _ h => (hreg_base_split _).mpr h) h1'
            framecalc using h2
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [wp_load]; refine ⟨_, hld_mv, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [wp_load]; refine ⟨_, hld_nc, ?_⟩
                  exact vibesat_carve_after_hdr_wp hFixed hfit_hdr hfit_w
                    hmv_b hnc_b (.inr ⟨rest, hph⟩) hvm_lo hmem_lo
                    hmemBase_ge hmemBase_le htotal_sum hav'_toNat
                    hmemBase_eq hvm24_eq hm1_reg hmerge_all hJs3

private theorem vibesat_solve_bytes_carve_body_wp {Γ : Env}
    (hParseHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec)
    {cnf_ptr cnf_len work_ptr memBytes : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {vmCtx : BitVec 64}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_hdr : alignPad work_ptr + m6HdrTotalBytes ≤ wlen)
    (hclen : cnf_len = BitVec.ofNat 64 cnfBytes.length)
    (hvm_lo : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
      (wlen - alignPad work_ptr) - 63 ≤ vmCtx.toNat)
    (hvm_hi : vmCtx.toNat ≤ (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
      (wlen - alignPad work_ptr) - 32)
    (hmem_lo : 524288 ≤ memBytes.toNat)
    (hmem_hi : 68992 + memBytes.toNat ≤ wlen - alignPad work_ptr)
    (hm_base : (bytes cnf_ptr cnfBytes ⋆
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m)
    {Jpar : Cont [i64, i64]}
    (hJpar : ∀ xs m', CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m' → Jpar xs m') :
    wp Γ Q X (vibesatCarveBodyExpr cnf_ptr cnf_len
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr))
      (BitVec.ofNat 64 (wlen - alignPad work_ptr)) memBytes vmCtx Jpar) m := by
  have hpad : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  have hbase_toNat : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat =
      work_ptr.toNat + alignPad work_ptr := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbase_fit : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
      (wlen - alignPad work_ptr) < 2 ^ 64 := by
    omega
  have hbm8 : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat % 8 = 0 :=
    base_mod8_eq0 hfit_hdr hfit_w
  let base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  change base.toNat + (wlen - alignPad work_ptr) - 63 ≤ vmCtx.toNat at hvm_lo
  change vmCtx.toNat ≤ base.toNat + (wlen - alignPad work_ptr) - 32 at hvm_hi
  change base.toNat + (wlen - alignPad work_ptr) < 2 ^ 64 at hbase_fit
  let avail := BitVec.ofNat 64 (wlen - alignPad work_ptr)
  have hav_toNat : avail.toNat = wlen - alignPad work_ptr := by
    dsimp [avail]; rw [BitVec.toNat_ofNat]; omega
  have hret_fb : CarveInv cnf_ptr work_ptr cnfBytes wlen R avail 0#64 m := by
    unfold CarveInv; simp only [↓reduceIte]; exact ⟨rfl, hfit_hdr, hbase_fit, hm_base⟩
  dsimp only [vibesatCarveBodyExpr]
  rw [op2_eq_mk, wp_let_add_eq]
  dsimp only [vals, Arg.val, lift2]
  have hp15 : (3456 : BitVec 64) + 65536 = 68992#64 := rfl
  rw [hp15]
  refine wp_join_group (fun xs m' => CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m')
    (fun _ ⟨a, b, ⟨⟩⟩ m' hp => hJpar (a, b, ()) m' hp) fun Js1 hJs1 => ?_
  rw [op2_eq_mk, wp_let_add_eq, op2_eq_mk, wp_let_add_eq, wp_let_cmp_eq, wp_jnz]
  dsimp only [vals, Arg.val, lift2, liftCmp, OpCode.ugt, evalBits_ugt_eq, Ty.hasFloat]
  refine ⟨fun hc0 => ?_, fun _ => hJs1 (avail, 0#64, ()) m hret_fb⟩
  have hsum_fit : base.toNat + 68992 + memBytes.toNat < vmCtx.toNat := by
    have hlt := of_decide_eq_true hc0
    change ((base + 68992#64) + memBytes).toNat < vmCtx.toNat at hlt
    have := vmCtx.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add] at hlt
    have : (68992#64 : BitVec 64).toNat = 68992 := rfl
    omega
  rw [op2_eq_mk, wp_let_sub_eq, wp_let_not_eq, op2_eq_mk, wp_let_and_eq]
  dsimp only [vals, Arg.val, lift1, lift2]
  refine wp_join_group (fun xs m' => CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m')
    (fun _ ⟨a, b, ⟨⟩⟩ m' hp2 => hJs1 (a, b, ()) m' hp2) fun Js2 hJs2 => ?_
  rw [op2_eq_mk, wp_let_add_eq, wp_let_cmp_eq, wp_jnz]
  dsimp only [vals, Arg.val, lift2, liftCmp, OpCode.uge, evalBits_uge_eq, Ty.hasFloat]
  refine ⟨fun hc1 => ?_, fun _ => hJs2 (avail, 0#64, ()) m hret_fb⟩
  rw [op2_eq_mk, wp_let_add_eq, wp_let_cmp_eq, wp_jnz]
  dsimp only [vals, Arg.val, lift2, liftCmp, OpCode.ule, evalBits_ule_eq, Ty.hasFloat]
  refine ⟨fun hc2 => ?_, fun _ => hJs2 (avail, 0#64, ()) m hret_fb⟩
  rw [op2_eq_mk, wp_let_add_eq]
  dsimp only [Ty.hasFloat, ite_false]
  rw [wp_let_sub_eq]
  dsimp only [Ty.hasFloat, ite_false, vals, Arg.val, lift2]
  let memBase : BitVec 64 := (vmCtx - memBytes) &&& ~~~15#64
  have hmemBase_ge : base.toNat + 68992 ≤ memBase.toNat := by
    have hle := BitVec.ule_iff_le.mp hc1
    change base + 68992#64 ≤ memBase at hle
    rw [BitVec.le_def, BitVec.toNat_add, show (68992#64 : BitVec 64).toNat = 68992 from rfl,
      Nat.mod_eq_of_lt (by omega)] at hle
    exact hle
  have hmemBase_le : memBase.toNat + memBytes.toNat ≤ vmCtx.toNat := by
    have hm1 := (bv_and_not_mask_le (vmCtx - memBytes) (~~~15#64) (k := 4)
      (by decide) (by decide)).1
    have hvm_sub_le : memBytes ≤ vmCtx := by rw [BitVec.le_def]; omega
    have hsub : (vmCtx - memBytes).toNat = vmCtx.toNat - memBytes.toNat :=
      BitVec.toNat_sub_of_le hvm_sub_le
    change memBase.toNat ≤ (vmCtx - memBytes).toNat at hm1
    omega
  let avail' : BitVec 64 := memBase - base
  have hav'_toNat : avail'.toNat = memBase.toNat - base.toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
  let gap1 : Nat := vmCtx.toNat - (memBase.toNat + memBytes.toNat)
  let tailRem : Nat := (base.toNat + (wlen - alignPad work_ptr)) - (vmCtx.toNat + 24)
  have htotal_sum :
      alignPad work_ptr + avail'.toNat + memBytes.toNat + gap1 + 24 + tailRem = wlen := by omega
  have hmemBase_eq : base + BitVec.ofNat 64 avail'.toNat = memBase := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hvm24_eq : memBase + memBytes + BitVec.ofNat 64 gap1 = vmCtx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsplit_all : (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
      region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
      region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m := by
    have h1 := region_split (a := base) (n1 := avail'.toNat)
      (n2 := memBytes.toNat + (gap1 + (24 + tailRem))) (by omega)
    have h2 := region_split (a := memBase) (n1 := memBytes.toNat)
      (n2 := gap1 + (24 + tailRem)) (by omega)
    have h3 := region_split (a := memBase + memBytes) (n1 := gap1)
      (n2 := 24 + tailRem) (by omega)
    have h4 := region_split (a := vmCtx) (n1 := 24) (n2 := tailRem) (by omega)
    have hm1 := hm_base
    rw [show wlen - alignPad work_ptr =
          avail'.toNat + (memBytes.toNat + (gap1 + (24 + tailRem))) from by omega,
        h1, hmemBase_eq, h2,
      show memBase + BitVec.ofNat 64 memBytes.toNat = memBase + memBytes from
        congrArg (memBase + ·) (BitVec.eq_of_toNat_eq
          (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt memBytes.isLt)),
      h3, hvm24_eq, h4] at hm1
    framecalc using hm1
  have hmerge_all : ∀ m',
      (bytes cnf_ptr cnfBytes ⋆ region base avail'.toNat ⋆
        region memBase memBytes.toNat ⋆ region (memBase + memBytes) gap1 ⋆
        region vmCtx 24 ⋆ region (vmCtx + 24#64) tailRem ⋆
        region work_ptr (alignPad work_ptr) ⋆ R) m' →
      CarveInv cnf_ptr work_ptr cnfBytes wlen R avail 0#64 m' := by
    intro m' hm'
    have h1 := region_split (a := base) (n1 := avail'.toNat)
      (n2 := memBytes.toNat + (gap1 + (24 + tailRem))) (by omega)
    have h2 := region_split (a := memBase) (n1 := memBytes.toNat)
      (n2 := gap1 + (24 + tailRem)) (by omega)
    have h3 := region_split (a := memBase + memBytes) (n1 := gap1)
      (n2 := 24 + tailRem) (by omega)
    have h4 := region_split (a := vmCtx) (n1 := 24) (n2 := tailRem) (by omega)
    have hm_out : (bytes cnf_ptr cnfBytes ⋆
        region base (wlen - alignPad work_ptr) ⋆
        region work_ptr (alignPad work_ptr) ⋆ R) m' := by
      rw [show wlen - alignPad work_ptr = avail'.toNat +
            (memBytes.toNat + (gap1 + (24 + tailRem))) from by omega,
          h1, hmemBase_eq, h2,
        show memBase + BitVec.ofNat 64 memBytes.toNat = memBase + memBytes from
          congrArg (memBase + ·) (BitVec.eq_of_toNat_eq
            (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt memBytes.isLt)),
        h3, hvm24_eq, h4]
      framecalc using hm'
    unfold CarveInv; simp only [↓reduceIte]
    exact ⟨rfl, hfit_hdr, hbase_fit, hm_out⟩
  have hasplit : avail'.toNat = 2304 + (32 + (avail'.toNat - 2336)) := by omega
  have hreg_base_split : ∀ m',
      (region base avail'.toNat) m' ↔
        (region base 2304 ⋆ region (base + 2304#64) 32 ⋆
          region (base + 2336#64) (avail'.toNat - 2336)) m' := by
    intro m'
    have hs1 := region_split (a := base) (n1 := 2304)
      (n2 := 32 + (avail'.toNat - 2336)) (by omega)
    have hs2 := region_split (a := base + 2304#64) (n1 := 32)
      (n2 := avail'.toNat - 2336) (by omega)
    have h2336 : base + 2304#64 + BitVec.ofNat 64 32 = base + 2336#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [← hasplit] at hs1
    rw [hs1, show BitVec.ofNat 64 2304 = 2304#64 from rfl, hs2, h2336]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  obtain ⟨d0, hm_ds⟩ := by
    have ht0' : (region base avail'.toNat ⋆
        (bytes cnf_ptr cnfBytes ⋆ region memBase memBytes.toNat ⋆
          region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
          region (vmCtx + 24#64) tailRem ⋆
          region work_ptr (alignPad work_ptr) ⋆ R)) m := by framecalc using hsplit_all
    have ht : (region (base + 2304#64) 32 ⋆
        (bytes cnf_ptr cnfBytes ⋆ region base 2304 ⋆
          region (base + 2336#64) (avail'.toNat - 2336) ⋆
          region memBase memBytes.toNat ⋆
          region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
          region (vmCtx + 24#64) tailRem ⋆
          region work_ptr (alignPad work_ptr) ⋆ R)) m := by
      have ht0 : ((region base 2304 ⋆ region (base + 2304#64) 32 ⋆
          region (base + 2336#64) (avail'.toNat - 2336)) ⋆
          (bytes cnf_ptr cnfBytes ⋆ region memBase memBytes.toNat ⋆
            region (memBase + memBytes) gap1 ⋆ region vmCtx 24 ⋆
            region (vmCtx + 24#64) tailRem ⋆
            region work_ptr (alignPad work_ptr) ⋆ R)) m :=
        sep_mono (fun _ h => (hreg_base_split _).mp h) ht0'
      framecalc using ht0
    have hm_d := sep_mono (fun _ h => KissatDimacs.of_region h) ht
    simp only [sep_ex_l] at hm_d
    exact hm_d
  exact vibesat_carve_parse_hdr_wp hParseHdr hFixed rfl rfl rfl
    hfit_cnf hfit_w hfit_hdr hclen hvm_lo hmem_lo hmemBase_ge hmemBase_le
    htotal_sum hav'_toNat hmemBase_eq hvm24_eq hreg_base_split hm_ds
    hmerge_all hJs2

/-- WP soundness proof for the Wasm workspace carving + 2048-word zero-init block of
`vibesat_solve_bytes`. -/
public theorem vibesat_solve_bytes_carve_wp {Γ : Env}
    (hParseHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec)
    {cnf_ptr cnf_len work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_hdr : alignPad work_ptr + m6HdrTotalBytes ≤ wlen)
    (hclen : cnf_len = BitVec.ofNat 64 cnfBytes.length)
    (hm_base : (bytes cnf_ptr cnfBytes ⋆
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m)
    {Jpar : Cont [i64, i64]}
    (hJpar : ∀ xs m', CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m' → Jpar xs m') :
    wp Γ Q X
      (let base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
       let avail := BitVec.ofNat 64 (wlen - alignPad work_ptr)
       .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var avail, .imm 1048576, ())) fun p4 =>
         .jnz (.var p4.fst)
           (.let_ (op2 (.add i64) (.var base) (.var avail)) fun p5 =>
             .let_ (op2 (.sub i64) (.var p5.fst) (.imm 32)) fun p6 =>
               .let_ (Op.mk (.not i64) (.imm 31, ())) fun p7 =>
                 .let_ (op2 (.and i64) (.var p6.fst) (.var p7.fst)) fun p8 =>
                   .let_ (Op.mk (.sext 32 64) (.imm 2, ())) fun p9 =>
                     .let_ (op2 (.lshr i64) (.var avail) (.var p9.fst)) fun p10 =>
                       .let_ (Op.mk (.not i64) (.imm 65535, ())) fun p11 =>
                         .let_ (op2 (.and i64) (.var p10.fst) (.var p11.fst)) fun p12 =>
                           .group (sig := [[i64]])
                             (fun _ => Blocks.cons (fun p13 =>
                               .group (sig := [[i64]])
                                 (fun _ => Blocks.cons (fun p14 =>
                                   vibesatCarveBodyExpr cnf_ptr cnf_len base avail
                                     p14.fst p8.fst Jpar)
                                   .nil)
                                 (fun Js2 =>
                                   .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                     (.var p13.fst, .imm 16777216, ())) fun q1 =>
                                     .jnz (.var q1.fst) (.jump Js2.fst (.imm 16777216, ()))
                                       (.jump Js2.fst (.var p13.fst, ())))) .nil)
                             (fun Js1 =>
                               .let_ (Op.mk (.cmp .ult i64 .bool rfl)
                                 (.var p12.fst, .imm 524288, ())) fun q0 =>
                                 .jnz (.var q0.fst) (.jump Js1.fst (.imm 524288, ()))
                                   (.jump Js1.fst (.var p12.fst, ()))))
           (.jump Jpar (.var avail, .imm 0, ()))) m := by
  have hpad : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  have hbase_toNat : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat =
      work_ptr.toNat + alignPad work_ptr := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbase_fit : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
      (wlen - alignPad work_ptr) < 2 ^ 64 := by
    omega
  let base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  change base.toNat + (wlen - alignPad work_ptr) < 2 ^ 64 at hbase_fit
  let avail := BitVec.ofNat 64 (wlen - alignPad work_ptr)
  have hav_toNat : avail.toNat = wlen - alignPad work_ptr := by
    dsimp [avail]; rw [BitVec.toNat_ofNat]; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hav_ge : 1048576 ≤ wlen - alignPad work_ptr := by bv_omega
        let vmCtx : BitVec 64 := ((base + avail) - 32#64) &&& ~~~31#64
        let mem0 : BitVec 64 := (avail >>> BitVec.signExtend 64 2#32) &&& ~~~65535#64
        have hvm_bounds := bv_and_not_mask_le ((base + avail) - 32#64) (~~~31#64) (k := 5)
          (by decide) (by decide)
        have hba_lt : base.toNat + avail.toNat < 2 ^ 64 := by
          dsimp only [base]; rw [hav_toNat, hbase_toNat]; omega
        have hba_toNat : (base + avail).toNat = base.toNat + (wlen - alignPad work_ptr) := by
          rw [BitVec.toNat_add, hav_toNat, Nat.mod_eq_of_lt (by rw [← hav_toNat]; exact hba_lt)]
        have hle32 : (32 : BitVec 64) ≤ base + avail := by
          rw [BitVec.le_def, hba_toNat, show (32 : BitVec 64).toNat = 32 from by decide]; omega
        have hsub32 : ((base + avail) - 32#64).toNat =
            base.toNat + (wlen - alignPad work_ptr) - 32 := by
          rw [show (32#64 : BitVec 64) = 32 from rfl, BitVec.toNat_sub_of_le hle32,
            hba_toNat, show (32 : BitVec 64).toNat = 32 from by decide]
        have hmem0_le : mem0.toNat ≤ (wlen - alignPad work_ptr) / 4 := by
          have hm_b := (bv_and_not_mask_le (avail >>> BitVec.signExtend 64 2#32) (~~~65535#64)
            (k := 16) (by decide) (by decide)).1
          have hs2 : (avail >>> BitVec.signExtend 64 2#32).toNat =
              (wlen - alignPad work_ptr) / 4 := by
            dsimp [avail]
            rw [bv_shr_ofNat (by omega) (by decide), BitVec.toNat_ofNat,
              Nat.shiftRight_eq_div_pow]
            omega
          change mem0.toNat ≤ (avail >>> BitVec.signExtend 64 2#32).toNat at hm_b
          omega
        have hvm_bounds' : (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
            (wlen - alignPad work_ptr) - 63 ≤ vmCtx.toNat ∧
            vmCtx.toNat ≤ (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat +
            (wlen - alignPad work_ptr) - 32 := by
          have hb1 := hvm_bounds
          rw [hsub32] at hb1
          dsimp only [vmCtx, base] at *
          omega
        have hmem0_ok : 68992 + mem0.toNat ≤ wlen - alignPad work_ptr := by
          have hmul4 : 4 * ((wlen - alignPad work_ptr) / 4) ≤ wlen - alignPad work_ptr :=
            Nat.mul_div_le _ 4
          omega
        have hClamp : ∀ (mb : BitVec 64), 524288 ≤ mb.toNat → mb.toNat ≤ 16777216 →
            68992 + mb.toNat ≤ wlen - alignPad work_ptr →
            wp Γ Q X (vibesatCarveBodyExpr cnf_ptr cnf_len base avail mb vmCtx Jpar) m :=
          fun mb h1 _ h3 => vibesat_solve_bytes_carve_body_wp hParseHdr hFixed hfit_cnf hfit_w
            hfit_hdr hclen hvm_bounds'.1 hvm_bounds'.2 h1 h3 hm_base hJpar
        fjoin (fun xs m' => m' = m ∧ 524288 ≤ xs.1.toNat ∧
            68992 + xs.1.toNat ≤ wlen - alignPad work_ptr)
        · rename_i _u xs m' hInv
          rcases hInv with ⟨hm', h1, h2⟩
          rw [hm']
          sym =>
            fsteps_nogrp
            ftactic =>
              fjoin (fun ys m'' => m'' = m ∧ 524288 ≤ ys.1.toNat ∧
                  ys.1.toNat ≤ 16777216 ∧ 68992 + ys.1.toNat ≤ wlen - alignPad work_ptr)
              · rename_i _u2 ys m'' hInv2
                rcases hInv2 with ⟨hm'', hy1, hy2, hy3⟩
                rw [hm'']; exact hClamp ys.1 hy1 hy2 hy3
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h16m : (16777216 : BitVec 64).toNat = 16777216 := rfl
                      refine ⟨rfl, by decide, by decide, by rw [h16m]; omega⟩
                  · ftactic =>
                      have : (16777216 : BitVec 64).toNat = 16777216 := rfl
                      exact ⟨rfl, h1, by omega, h2⟩
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have h524 : (524288 : BitVec 64).toNat = 524288 := rfl
                exact ⟨rfl, by decide, by rw [h524]; omega⟩
            · ftactic =>
                have : (524288 : BitVec 64).toNat = 524288 := rfl
                have hge' : 524288 ≤ mem0.toNat := by
                  rename_i hc
                  change ¬ mem0.toNat < _ at hc
                  omega
                exact ⟨rfl, hge', hmem0_ok⟩
    · ftactic =>
        unfold CarveInv
        rw [show (0 : BitVec 64) = 0#64 from rfl]
        simp only [↓reduceIte]
        exact ⟨trivial, hfit_hdr, hbase_fit, hm_base⟩

end LeanQbe.T.Examples.Vibesat.Proofs.Search
