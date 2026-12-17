/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Stack Zero-Init, Framing, & Pure FIPS 203 Algebra Helpers (`MlKem.StackHelpers`)

Provides reusable (`<= std3`, `0` `public section`) combinators for the stack-allocated ML-KEM
proofs (`inverse_ntt`, `inner_product`, `matrix_mult`, `cbd_eta2_prf`, `matrix_expand`,
`encrypt_cpa`, `decrypt_cpa`, `generate_key_seed`, `encap_entropy`, `decap`):
1. `wpRoInd_zero_mem_loop`: 1-line discharge for C++0 `emitZeroMemLoop` (`size > 256`).
2. `wpRoInd_zero_slot64`, `wpRoInd_zero_slots64`, `wpRoInd_zero_tail1/2`: `emitZeroMemStraight`.
3. `region_update_preserve_inter`: `.rodata` disjointness preservation across non-ro callees.
4. Exact struct/vector/matrix region splitting & recombination lemmas (`VecMem`, `MatMem`, etc.).
5. Pure FIPS 203 canonicality & transpose-equivalence lemmas (`expandMatrixABssl` ↔
`expandMatrixA`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

/-! ## 1. `.rodata` Disjointness Preservation & Stack Zero-Init Combinators -/

public theorem mlkem_region_update_inter {ro : RoState} {p : BitVec 64} {n : Nat}
    {P Rest : Mem 64 → Prop} {m m' : Mem 64}
    (h0 : (region p n ⋆ Rest) m) (hd0 : m.inter ro.mem = ∅)
    (hsub : ∀ mx, P mx → region p n mx)
    (hm' : (P ⋆ (fun mf => Rest mf ∧ mf.inter ro.mem = ∅)) m') :
    (P ⋆ Rest) m' ∧ m'.inter ro.mem = ∅ := by
  have hsp0 := sep_inter_empty_split h0 hd0
  rw [sep_iff] at hsp0 hm'
  obtain ⟨m0a, m0b, _, _, ⟨⟨bs0, hbs0L, rfl⟩, hd0a⟩, _⟩ := hsp0
  obtain ⟨m1a, m1b, rfl, hdj1, hP1, ⟨hR1, hd1b⟩⟩ := hm'
  obtain ⟨bs1, hbs1L, hm1aEq⟩ := hsub m1a hP1
  subst hm1aEq
  have hd1a : (bs1.At p).inter ro.mem = ∅ := At_inter_empty_of_len hd0a (by omega)
  refine ⟨sep_iff.mpr ⟨bs1.At p, m1b, rfl, hdj1, hP1, hR1⟩, ?_⟩
  exact (sep_inter_empty_join (P := P) (Q := Rest)
    (sep_iff.mpr ⟨bs1.At p, m1b, rfl, hdj1, ⟨hP1, hd1a⟩, ⟨hR1, hd1b⟩⟩)).2

/-- Discharges C++0 `emitZeroMemLoop` for any stack buffer `size < 2 ^ 64`, preserving
`region ptr size ⋆ R` and `inter ro.mem = ∅`. -/
public theorem wpRoInd_zero_mem_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    {ptr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (size : Nat) (hsize : size < 2 ^ 64)
    (hm : (region ptr size ⋆ R) m) (hd : m.inter ro.mem = ∅)
    (hk : ∀ m', (region ptr size ⋆ R) m' → m'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (BitVec.ofNat 64 size), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i64, i64], code := .add i64,
                     args := (.var ptr, .var p.1, ()) } fun a =>
              .store (t := i8) (.imm 0#8) (.var a.1)
                (.let_ { sig := [i64, i64], code := .add i64,
                         args := (.var p.1, .imm 1#64, ()) } fun n =>
                  .jump Js.1 (.var n.1, ())))
            k) .nil)
        (fun Js => .jump Js.1 (.imm 0#64, ()))) m := by
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (zi, ()) ml =>
    zi.toNat ≤ size ∧ (region ptr size ⋆ R) ml ∧ ml.inter ro.mem = ∅
  refine wpRoInd_loop_inv Inv (fun (zi, ()) _ => size - zi.toNat) (fun J hJ => ?_)
    (fun J (zi, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, hm, hd⟩
  · rcases hI with ⟨hzle, hml, hdl⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    have hszNat : (BitVec.ofNat 64 size).toNat = size := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]
    by_cases hlt : zi < BitVec.ofNat 64 size
    · have hziLt : zi.toNat < size := by
        have : zi.toNat < (BitVec.ofNat 64 size).toNat := hlt; omega
      have hcmp : BitVec.ult zi (BitVec.ofNat 64 size) = true := by
        simp [BitVec.ult, hszNat, hziLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      -- Split region ptr size at zi.toNat: [0..zi) ⋆ [zi..zi+1) ⋆ [zi+1..size)
      have hsp1 : region ptr size =
          (region ptr zi.toNat ⋆ region (ptr + zi) (size - zi.toNat)) := by
        have h1 : size = zi.toNat + (size - zi.toNat) := by omega
        calc region ptr size = region ptr (zi.toNat + (size - zi.toNat)) := congrArg (region ptr) h1
          _ = (region ptr zi.toNat ⋆ region (ptr + zi) (size - zi.toNat)) := by
              rw [region_split (by omega), show BitVec.ofNat 64 zi.toNat = zi by simp]
      have hsp2 : region (ptr + zi) (size - zi.toNat) =
          (region (ptr + zi) 1 ⋆ region (ptr + zi + 1#64) (size - zi.toNat - 1)) := by
        have h1 : size - zi.toNat = 1 + (size - zi.toNat - 1) := by omega
        calc region (ptr + zi) (size - zi.toNat)
            = region (ptr + zi) (1 + (size - zi.toNat - 1)) := congrArg (region (ptr + zi)) h1
          _ = (region (ptr + zi) 1 ⋆ region (ptr + zi + 1#64) (size - zi.toNat - 1)) := by
              rw [region_split (by omega)]
      rw [hsp1, hsp2] at hml
      obtain ⟨b0, hmCell⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_cell_bits (a := ptr + zi) (b := 1) h) (by fperm hml))
      obtain ⟨hst, hm'⟩ := store_cell (t := i8) 0#8 (by decide) hmCell
      have hmReg1 : (region (ptr + zi) 1 ⋆
          (region ptr zi.toNat ⋆ (region (ptr + zi + 1#64) (size - zi.toNat - 1) ⋆ R)))
          (storeMem ml i8 (ptr + zi) 0#8) :=
        sep_mono (fun _ h => cell_to_region (b := 1) h) hm'
      have hmRecomb : (region ptr size ⋆ R) (storeMem ml i8 (ptr + zi) 0#8) := by
        rw [hsp1, hsp2]; fperm hmReg1
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
      refine mlkem_wp_store hst ?_
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
      dsimp only [wpRoInd, vals, Arg.val]
      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
        have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
      exact ih (zi + 1#64, ()) _ (by dsimp only; rw [hzi1]; omega)
        ⟨by rw [hzi1]; omega, hmRecomb, storeMem_inter_eq_empty_of_disjoint hdl hst⟩
    · have hcmp : BitVec.ult zi (BitVec.ofNat 64 size) = false := by
        simp [BitVec.ult, hszNat]
        exact Classical.byContradiction fun h => hlt (by
          show zi.toNat < (BitVec.ofNat 64 size).toNat; omega)
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => hk ml hml hdl)

/-- Discharges a single 8-byte zero store at offset `8 * idx` of `array64 ptr st`, preserving
length and `.rodata` disjointness. -/
public theorem wpRoInd_zero_slot64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {ptr : BitVec 64} {st : List (BitVec 64)} {R : Mem 64 → Prop} {ms : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (n idx : Nat) (hidx : idx < n) (hL : st.length = n)
    (hm : (array64 ptr st ⋆ R) ms) (hd : ms.inter ro.mem = ∅)
    (hk : ∀ st' ms', st'.length = n → (array64 ptr st' ⋆ R) ms' → ms'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var ptr, .imm (BitVec.ofNat 64 (8 * idx)), ()) }
        fun p => .store (t := i64) (.imm 0#64) (.var p.1) k) ms := by
  obtain ⟨hst, hm'⟩ := store_array64_at idx 0#64 (by omega) hm
  exact ⟨hst, hk _ _ (by rw [List.length_set, hL]) hm' (storeMem_inter_eq_empty_of_disjoint hd hst)⟩

/-- Discharges the initial offset-0 8-byte zero store of `array64 ptr st`. -/
public theorem wpRoInd_zero_slot64_0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {ptr : BitVec 64} {st : List (BitVec 64)} {R : Mem 64 → Prop} {ms : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (n : Nat) (hn : 0 < n) (hL : st.length = n)
    (hm : (array64 ptr st ⋆ R) ms) (hd : ms.inter ro.mem = ∅)
    (hk : ∀ st' ms', st'.length = n → (array64 ptr st' ⋆ R) ms' → ms'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (.imm 0#64) (.var ptr) k) ms := by
  have h := store_array64_at 0 0#64 (by omega) hm
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  exact ⟨h.1, hk _ _ (by rw [List.length_set, hL]) h.2 (storeMem_inter_eq_empty_of_disjoint hd h.1)⟩

/-- Straight-line 8-byte zero-store tail AST emitted by C++0 `emitZeroMemStraight`. -/
@[expose] public def zeroSlots64Tail {rs : List Ty} (ptr : BitVec 64) (idx : Nat) :
    Nat → Expr Val Cont rs → Expr Val Cont rs
  | 0, k => k
  | rem + 1, k =>
      .let_ { sig := [i64, i64], code := .add i64,
              args := (.var ptr, .imm (BitVec.ofNat 64 (8 * idx)), ()) }
        fun p => .store (t := i64) (.imm 0#64) (.var p.1)
          (zeroSlots64Tail ptr (idx + 1) rem k)

/-- Discharges `rem` consecutive 8-byte zero stores starting at slot `idx`. -/
public theorem wpRoInd_zero_slots64_tail {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {ptr : BitVec 64} {R : Mem 64 → Prop} {Q : Post rs} {X : XPost}
    {k : Expr Val Cont rs} (n : Nat) :
    ∀ (rem idx : Nat) (st : List (BitVec 64)) (ms : Mem 64),
      idx + rem ≤ n → st.length = n →
      (array64 ptr st ⋆ R) ms → ms.inter ro.mem = ∅ →
      (∀ st' ms', st'.length = n → (array64 ptr st' ⋆ R) ms' → ms'.inter ro.mem = ∅ →
        wpRoInd ro Γ Ψ Q X k ms') →
      wpRoInd ro Γ Ψ Q X (zeroSlots64Tail ptr idx rem k) ms
  | 0, _, st, ms, _, hL, hm, hd, hk => hk st ms hL hm hd
  | rem + 1, idx, st, ms, hle, hL, hm, hd, hk =>
      wpRoInd_zero_slot64 n idx (by omega) hL hm hd fun st1 ms1 hL1 hm1 hd1 =>
        wpRoInd_zero_slots64_tail n rem (idx + 1) st1 ms1 (by omega) hL1 hm1 hd1 hk

/-- Discharges all `n` straight-line 8-byte zero stores for `region ptr (8 * n) ⋆ R`. -/
public theorem wpRoInd_zero_slots64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {ptr : BitVec 64} {R : Mem 64 → Prop} {Q : Post rs} {X : XPost}
    {k : Expr Val Cont rs} (n : Nat) (hn : 0 < n) (hnB : 8 * n ≤ 2 ^ 64) {ms : Mem 64}
    (hm : (region ptr (8 * n) ⋆ R) ms) (hd : ms.inter ro.mem = ∅)
    (hk : ∀ ms', (region ptr (8 * n) ⋆ R) ms' → ms'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X
      (.store (t := i64) (.imm 0#64) (.var ptr) (zeroSlots64Tail ptr 1 (n - 1) k)) ms := by
  obtain ⟨st, hm'⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_array64_len n hnB h) hm)
  obtain ⟨hL, hma⟩ := sep_pure_l.mp hm'
  refine wpRoInd_zero_slot64_0 n hn hL hma hd fun st1 ms1 hL1 hm1 hd1 => ?_
  refine wpRoInd_zero_slots64_tail n (n - 1) 1 st1 ms1 (by omega) hL1 hm1 hd1
    fun st2 ms2 hL2 hm2 hd2 => ?_
  exact hk ms2 (sep_mono (fun _ h => by
    have hr := array64_to_region (by rw [hL2]; exact hnB) h; rwa [hL2] at hr) hm2) hd2

/-- Discharges a `bssl_memzero_u8(ptr, n)` call on `region ptr n ⋆ R`, preserving
`region ptr n ⋆ R` and `.rodata` disjointness. -/
public theorem wpRoInd_memzero_region {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {ptr : BitVec 64} (n : Nat) (hn : n < 2 ^ 64) {R : Mem 64 → Prop} {ms : Mem 64}
    (hm : (region ptr n ⋆ R) ms) (hd : ms.inter ro.mem = ∅)
    (hk : ∀ ms', (region ptr n ⋆ R) ms' → ms'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
        (Arg.var ptr, Arg.imm (BitVec.ofNat 64 n), ()) fun _ => k) ms := by
  have hnBv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine wpRoInd_call_m hZero ⟨fun mf => R mf ∧ mf.inter ro.mem = ∅,
    by dsimp only [Arg.val];
       rw [hnBv]; exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hm hd),
    fun ms' hms' => ?_⟩
  dsimp only [Arg.val] at hms'
  rw [hnBv] at hms'
  obtain ⟨hms_p, hds'⟩ := region_to_At_preserve_inter hm hd
    (List.length_replicate : (List.replicate n (0 : UInt8)).length = n) hms'
  exact hk ms' (sep_mono (fun _ (h : Eq ((List.replicate n (0 : UInt8)).At ptr) _) =>
    show region ptr n _ from ⟨List.replicate n 0, List.length_replicate, h.symm⟩) hms_p) hds'

/-- Discharges a `bssl_memzero_u8(&arr[0], n)` call (with `sext 0` + `add`) on `region ptr n ⋆ R`.
-/
public theorem wpRoInd_memzero_u8_arr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {ptr : BitVec 64} (n : Nat) (hn : n < 2 ^ 64) {R : Mem 64 → Prop} {ms : Mem 64}
    (hm : (region ptr n ⋆ R) ms) (hd : ms.inter ro.mem = ∅)
    (hk : ∀ ms', (region ptr n ⋆ R) ms' → ms'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm (0 : BitVec 32), ()) } fun z =>
        .let_ { sig := [i64, i64], code := .add i64, args := (.var ptr, .var z.1, ()) } fun p =>
          .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
            (Arg.var p.1, Arg.imm (BitVec.ofNat 64 n), ()) fun _ => k) ms := by
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  have hz : ptr + BitVec.signExtend 64 (0 : BitVec 32) = ptr := by
    have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    rw [h0, BitVec.add_zero]
  rw [hz]
  exact wpRoInd_memzero_region hZero n hn hm hd hk

/-- Transfers `.rodata` disjointness from one witness memory `m0` covering 3 regions to any
other memory `mx` covering the exact same 3 regions. -/
public theorem disj_ro_of_regions3 {ro : RoState}
    {p1 p2 p3 : BitVec 64} {n1 n2 n3 : Nat} {P Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hd : m.inter ro.mem = ∅)
    (htoReg : ∀ my, P my → (region p1 n1 ⋆ region p2 n2 ⋆ region p3 n3) my) :
    ∀ mx, P mx → mx.inter ro.mem = ∅ := by
  have hs := sep_inter_empty_split hm hd
  rw [sep_iff] at hs
  obtain ⟨m0x, _, _, _, ⟨hmx0, hdx0⟩, _⟩ := hs
  have hr0 := htoReg m0x hmx0
  intro mx hmx
  have hr1 := htoReg mx hmx
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  have hsame : k ∈ m0x := by
    rw [sep_iff] at hr0 hr1
    obtain ⟨m0a, m0c, rfl, _, h0ab, ⟨bs0c, hl0c, rfl⟩⟩ := hr0
    obtain ⟨m1a, m1c, rfl, _, h1ab, ⟨bs1c, hl1c, rfl⟩⟩ := hr1
    rw [sep_iff] at h0ab h1ab
    obtain ⟨m0_1, m0_2, rfl, _, ⟨bs0_1, hl0_1, rfl⟩, ⟨bs0_2, hl0_2, rfl⟩⟩ := h0ab
    obtain ⟨m1_1, m1_2, rfl, _, ⟨bs1_1, hl1_1, rfl⟩, ⟨bs1_2, hl1_2, rfl⟩⟩ := h1ab
    have hk1 := hk.1
    simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, mem_At_iff] at hk1 ⊢
    rcases hk1 with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact Or.inl (Or.inl ⟨j, by omega, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, by omega, rfl⟩)
    · exact Or.inr ⟨j, by omega, rfl⟩
  have hnot := ExtHashMap.eq_empty_iff_forall_not_mem.mp hdx0 k
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hnot
  exact hnot ⟨hsame, hk.2⟩

/-- Discharges a 1-byte tail zero store at `ptr + off` of `region (ptr + off) 1 ⋆ R`. -/
public theorem wpRoInd_zero_tail1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {ptr : BitVec 64} {R : Mem 64 → Prop} {ms : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs} (off : Nat)
    (hm : (region (ptr + BitVec.ofNat 64 off) 1 ⋆ R) ms) (hd : ms.inter ro.mem = ∅)
    (hk : ∀ ms', (region (ptr + BitVec.ofNat 64 off) 1 ⋆ R) ms' → ms'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var ptr, .imm (BitVec.ofNat 64 off), ()) }
        fun p => .store (t := i8) (.imm 0#8) (.var p.1) k) ms := by
  obtain ⟨b0, hmC⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := ptr + BitVec.ofNat 64 off) (b := 1) h) hm)
  obtain ⟨hst, hm'⟩ := store_cell (t := i8) 0#8 (by decide) hmC
  exact ⟨hst, hk _ (sep_mono (fun _ h => cell_to_region (b := 1) h) hm')
    (storeMem_inter_eq_empty_of_disjoint hd hst)⟩

/-- Discharges a 2-byte tail zero store at `ptr + off` of `region (ptr + off) 2 ⋆ R`. -/
public theorem wpRoInd_zero_tail2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {ptr : BitVec 64} {R : Mem 64 → Prop} {ms : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs} (off : Nat)
    (hm : (region (ptr + BitVec.ofNat 64 off) 2 ⋆ R) ms) (hd : ms.inter ro.mem = ∅)
    (hk : ∀ ms', (region (ptr + BitVec.ofNat 64 off) 2 ⋆ R) ms' → ms'.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var ptr, .imm (BitVec.ofNat 64 off), ()) }
        fun p => .store (t := i16) (.imm 0#16) (.var p.1) k) ms := by
  obtain ⟨v0, hmC⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := ptr + BitVec.ofNat 64 off) (b := 2) h) hm)
  obtain ⟨hst, hm'⟩ := store_cell (t := i16) 0#16 (by decide) hmC
  exact ⟨hst, hk _ (sep_mono (fun _ h => cell_to_region (b := 2) h) hm')
    (storeMem_inter_eq_empty_of_disjoint hd hst)⟩

/-- Helper converting fresh `bytes p bs` (disjoint from `ro.mem`) + `m` (disjoint from `ro.mem`)
into `(region p n ⋆ Eq m) m_all` AND `m_all.inter ro.mem = ∅`. -/
public theorem stackalloc_region_disj {ro : RoState} {p : BitVec 64} {bs : List UInt8}
    {n : Nat} {m m_all : Mem 64}
    (hL : bs.length = n) (hd0 : m.inter ro.mem = ∅) (hdBs : (bs.At p).inter ro.mem = ∅)
    (hm : (Eq m ⋆ bytes p bs) m_all) :
    (region p n ⋆ Eq m) m_all ∧ m_all.inter ro.mem = ∅ := by
  have h1 : (bytes p bs ⋆ Eq m) m_all := by fperm hm
  have hreg : (region p n ⋆ Eq m) m_all := by
    have h2 := sep_mono (fun _ h => bytes_to_region h) h1
    rwa [hL] at h2
  have hdAll : m_all.inter ro.mem = ∅ := by
    have hr := hreg
    rw [sep_iff] at hr
    obtain ⟨mc, mm, rfl, hdj, ⟨bs1, hbs1L, rfl⟩, rfl⟩ := hr
    have hcd : (bs1.At p).inter ro.mem = ∅ := At_inter_empty_of_len hdBs (by omega)
    exact (sep_inter_empty_join (P := Eq (bs1.At p)) (Q := Eq m)
      (sep_iff.mpr ⟨bs1.At p, m, rfl, hdj, ⟨rfl, hcd⟩, ⟨rfl, hd0⟩⟩)).2
  exact ⟨hreg, hdAll⟩

/-! ## 2. Structural Region Splits & Recombinations -/

public theorem region_vec_split (p : BitVec 64) :
    region p bsslMlKemVecBytes =
      (region p bsslMlKemScalarBytes ⋆ region (p + 512#64) bsslMlKemScalarBytes ⋆
        region (p + 1024#64) bsslMlKemScalarBytes) := by
  dsimp only [bsslMlKemVecBytes, bsslMlKemScalarBytes]
  rw [show (1536 : Nat) = 512 + (512 + 512) from rfl,
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (512#64 : BitVec 64) + 512#64 = 1024#64 from rfl, sep_assoc]

public theorem region_mat_split (p : BitVec 64) :
    region p bsslMlKemMatBytes =
      (region p bsslMlKemVecBytes ⋆ region (p + 1536#64) bsslMlKemVecBytes ⋆
        region (p + 3072#64) bsslMlKemVecBytes) := by
  dsimp only [bsslMlKemMatBytes, bsslMlKemVecBytes]
  rw [show (4608 : Nat) = 1536 + (1536 + 1536) from rfl,
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, show (1536#64 : BitVec 64) + 1536#64 = 3072#64 from rfl, sep_assoc]

public theorem vec_to_region1536 {p : BitVec 64} {v : PolyVec}
    (h0 : (v.getD 0 polyZero).length = mlkemN) (h1 : (v.getD 1 polyZero).length = mlkemN)
    (h2 : (v.getD 2 polyZero).length = mlkemN) {m : Mem 64} (hm : VecMem p v m) :
    region p bsslMlKemVecBytes m := by
  dsimp only [VecMem] at hm
  rw [region_vec_split p]
  have hm0 : (ScalarMem p (v.getD 0 polyZero) ⋆
      (ScalarMem (p + 512#64) (v.getD 1 polyZero) ⋆
        ScalarMem (p + 1024#64) (v.getD 2 polyZero))) m := by fperm hm
  have ha := sep_mono (fun _ h => scalar_to_region512 h0 h) hm0
  have hb := sep_mono (fun _ h => scalar_to_region512 h1 h)
    (by fperm ha : (ScalarMem (p + 512#64) (v.getD 1 polyZero) ⋆
      (region p bsslMlKemScalarBytes ⋆ ScalarMem (p + 1024#64) (v.getD 2 polyZero))) m)
  have hc := sep_mono (fun _ h => scalar_to_region512 h2 h)
    (by fperm hb : (ScalarMem (p + 1024#64) (v.getD 2 polyZero) ⋆
      (region p bsslMlKemScalarBytes ⋆ region (p + 512#64) bsslMlKemScalarBytes)) m)
  fperm hc

public theorem mulcache_to_region768 {p : BitVec 64} {mc : List (List (BitVec 16))}
    (h0 : (mc.getD 0 []).length = 128) (h1 : (mc.getD 1 []).length = 128)
    (h2 : (mc.getD 2 []).length = 128) {m : Mem 64} (hm : MulcacheMem p mc m) :
    region p bsslMlKemMulcacheBytes m := by
  dsimp only [MulcacheMem] at hm
  have hsp : region p bsslMlKemMulcacheBytes =
      (region p 256 ⋆ region (p + 256#64) 256 ⋆ region (p + 512#64) 256) := by
    dsimp only [bsslMlKemMulcacheBytes]
    rw [show (768 : Nat) = 256 + (256 + 256) from rfl,
      region_split (by decide), region_split (by decide)]
    simp only [BitVec.add_assoc, show (256#64 : BitVec 64) + 256#64 = 512#64 from rfl, sep_assoc]
  rw [hsp]
  have hm0 : (array (t := i16) p (mc.getD 0 []) ⋆
      (array (t := i16) (p + 256#64) (mc.getD 1 []) ⋆
        array (t := i16) (p + 512#64) (mc.getD 2 []))) m := by fperm hm
  have ha := sep_mono (fun _ h => by
    have hr := array16_to_region (by rw [h0]; decide) h; rwa [h0] at hr) hm0
  have hb := sep_mono (fun _ h => by
    have hr := array16_to_region (by rw [h1]; decide) h; rwa [h1] at hr)
    (by fperm ha : (array (t := i16) (p + 256#64) (mc.getD 1 []) ⋆
      (region p 256 ⋆ array (t := i16) (p + 512#64) (mc.getD 2 []))) m)
  have hc := sep_mono (fun _ h => by
    have hr := array16_to_region (by rw [h2]; decide) h; rwa [h2] at hr)
    (by fperm hb : (array (t := i16) (p + 512#64) (mc.getD 2 []) ⋆
      (region p 256 ⋆ region (p + 256#64) 256)) m)
  fperm hc

public theorem vecMulcache_to_region768 {p : BitVec 64} {v : PolyVec} {m : Mem 64}
    (hm : MulcacheMem p (vecMulcache v) m) : region p bsslMlKemMulcacheBytes m :=
  mulcache_to_region768
    (by simp [vecMulcache, scalarMulcache, mlkemK, show List.range 3 = [0, 1, 2] from rfl])
    (by simp [vecMulcache, scalarMulcache, mlkemK, show List.range 3 = [0, 1, 2] from rfl])
    (by simp [vecMulcache, scalarMulcache, mlkemK, show List.range 3 = [0, 1, 2] from rfl]) hm

public theorem mat_to_region4608 {p : BitVec 64} {mat : PolyMat}
    (hcan : matCanonical mat) {m : Mem 64} (hm : MatMem p mat m) :
    region p bsslMlKemMatBytes m := by
  dsimp only [MatMem] at hm
  rw [region_mat_split]
  have ha := sep_mono (fun _ h => vec_to_region1536
    ((hcan.2 0 (by decide)).2 0 (by decide)).1
    ((hcan.2 0 (by decide)).2 1 (by decide)).1
    ((hcan.2 0 (by decide)).2 2 (by decide)).1 h) (by fperm hm)
  have hb := sep_mono (fun _ h => vec_to_region1536
    ((hcan.2 1 (by decide)).2 0 (by decide)).1
    ((hcan.2 1 (by decide)).2 1 (by decide)).1
    ((hcan.2 1 (by decide)).2 2 (by decide)).1 h) (by fperm ha)
  have hc := sep_mono (fun _ h => vec_to_region1536
    ((hcan.2 2 (by decide)).2 0 (by decide)).1
    ((hcan.2 2 (by decide)).2 1 (by decide)).1
    ((hcan.2 2 (by decide)).2 2 (by decide)).1 h) (by fperm hb)
  fperm hc

/-! ## 3. Pure FIPS 203 Canonicality & Matrix Transpose Algebra -/

public theorem polyAdd_canonical (a b : Poly) : polyCanonical (polyAdd a b) := by
  refine ⟨by simp [polyAdd], fun i hi => ?_⟩
  unfold polyAdd
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (by decide)

public theorem polySub_canonical (a b : Poly) : polyCanonical (polySub a b) := by
  refine ⟨by simp [polySub], fun i hi => ?_⟩
  unfold polySub
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (by decide)

public theorem samplePolyCBD2_canonical (bs : List UInt8) : polyCanonical (samplePolyCBD2 bs) := by
  refine ⟨by simp [samplePolyCBD2], fun i hi => ?_⟩
  unfold samplePolyCBD2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (by decide)

public theorem ntt_canonical (f : Poly) : polyCanonical (ntt f) := by
  refine ⟨by unfold ntt; dsimp only [List.foldl]; simp [nttLayer], fun i hi => ?_⟩
  unfold ntt; dsimp only [List.foldl]; unfold nttLayer
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  split <;> exact Nat.mod_lt _ (by decide)

public theorem invNtt_canonical (f : Poly) : polyCanonical (invNtt f) := by
  refine ⟨by unfold invNtt; dsimp only [List.foldl]; simp [invNttLayer], fun i hi => ?_⟩
  unfold invNtt; dsimp only [List.foldl]
  have hl : (invNttLayer (invNttLayer (invNttLayer (invNttLayer (invNttLayer (invNttLayer
      (invNttLayer (f.map (· % mlkemQ)) 64 2) 32 4) 16 8) 8 16) 4 32) 2 64) 1 128).length =
      mlkemN := by simp [invNttLayer]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hl]; exact hi), Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (by decide)

public theorem polyDecompress_canonical (d : Nat) (hd : d = 1 ∨ d = 4 ∨ d = 10) (f : Poly)
    (hf : polyBound (2 ^ d) f) : polyCanonical (polyDecompress d f) := by
  refine ⟨by simp [polyDecompress, hf.1], fun i hi => ?_⟩
  unfold polyDecompress decompress
  have hlt := hf.2 i hi
  have hget : f.getD i 0 = f[i]'(by rw [hf.1]; exact hi) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hf.1]; exact hi)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hf.1]; exact hi), Option.map_some, Option.getD_some]
  rw [← hget]
  have hq : mlkemQ = 3329 := rfl
  rcases hd with rfl | rfl | rfl <;> rw [hq] <;> omega

public theorem polyCompress_bound (d : Nat) (f : Poly) (hf : f.length = mlkemN) :
    polyBound (2 ^ d) (polyCompress d f) := by
  refine ⟨by simp [polyCompress, hf], fun i hi => ?_⟩
  unfold polyCompress compress
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hf]; exact hi), Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ (Nat.two_pow_pos d)

public theorem expandMatrixA_iff_expandMatrixABssl (rho : List UInt8) :
    (∀ matA, expandMatrixA rho = some matA →
      ∃ matB, expandMatrixABssl rho = some matB ∧
        matVecMulNTT matA = matTransVecMulNTT matB ∧
        matTransVecMulNTT matA = matVecMulNTT matB) ∧
    (∀ matB, expandMatrixABssl rho = some matB →
      ∃ matA, expandMatrixA rho = some matA ∧
        matVecMulNTT matA = matTransVecMulNTT matB ∧
        matTransVecMulNTT matA = matVecMulNTT matB) := by
  have hcore : ∀ (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Poly),
      let matA := [[m00, m10, m20], [m01, m11, m21], [m02, m12, m22]]
      let matB := [[m00, m01, m02], [m10, m11, m12], [m20, m21, m22]]
      matVecMulNTT matA = matTransVecMulNTT matB ∧
      matTransVecMulNTT matA = matVecMulNTT matB := by
    intro m00 m01 m02 m10 m11 m12 m20 m21 m22
    constructor <;> (
      funext s
      unfold matVecMulNTT matTransVecMulNTT
      simp [mlkemK, show List.range 3 = [0, 1, 2] from rfl])
  constructor
  · intro matA hA
    unfold expandMatrixA at hA
    cases h00 : sampleNTT rho 0 0 <;> simp [h00] at hA
    cases h10 : sampleNTT rho 1 0 <;> simp [h10] at hA
    cases h20 : sampleNTT rho 2 0 <;> simp [h20] at hA
    cases h01 : sampleNTT rho 0 1 <;> simp [h01] at hA
    cases h11 : sampleNTT rho 1 1 <;> simp [h11] at hA
    cases h21 : sampleNTT rho 2 1 <;> simp [h21] at hA
    cases h02 : sampleNTT rho 0 2 <;> simp [h02] at hA
    cases h12 : sampleNTT rho 1 2 <;> simp [h12] at hA
    cases h22 : sampleNTT rho 2 2 <;> simp [h22] at hA
    subst hA
    refine ⟨[[_, _, _], [_, _, _], [_, _, _]], ?_, hcore _ _ _ _ _ _ _ _ _⟩
    unfold expandMatrixABssl
    simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · intro matB hB
    unfold expandMatrixABssl at hB
    cases h00 : sampleNTT rho 0 0 <;> simp [h00] at hB
    cases h01 : sampleNTT rho 0 1 <;> simp [h01] at hB
    cases h02 : sampleNTT rho 0 2 <;> simp [h02] at hB
    cases h10 : sampleNTT rho 1 0 <;> simp [h10] at hB
    cases h11 : sampleNTT rho 1 1 <;> simp [h11] at hB
    cases h12 : sampleNTT rho 1 2 <;> simp [h12] at hB
    cases h20 : sampleNTT rho 2 0 <;> simp [h20] at hB
    cases h21 : sampleNTT rho 2 1 <;> simp [h21] at hB
    cases h22 : sampleNTT rho 2 2 <;> simp [h22] at hB
    subst hB
    refine ⟨[[_, _, _], [_, _, _], [_, _, _]], ?_, hcore _ _ _ _ _ _ _ _ _⟩
    unfold expandMatrixA
    simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

public theorem expandMatrixABssl_canonical {rho : List UInt8} {mat : PolyMat}
    (h : expandMatrixABssl rho = some mat) : matCanonical mat := by
  have hscCan : ∀ (xs : List UInt8) (acc : List Nat) (p : Poly),
      (∀ x ∈ acc, x < mlkemQ) → sampleNTTScan xs acc = some p → polyCanonical p := by
    intro xs
    have hgo : ∀ (n : Nat) (l : List UInt8) (acc : List Nat) (p : Poly),
        l.length ≤ n → (∀ x ∈ acc, x < mlkemQ) →
        sampleNTTScan l acc = some p → polyCanonical p := by
      intro n; induction n with
      | zero =>
        intro l acc p hl hall hsc
        have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; unfold sampleNTTScan at hsc; split at hsc
        · cases hsc
          have hml : (acc.take mlkemN).reverse.length = mlkemN := by
            simp [Nat.min_eq_left (by omega : mlkemN ≤ acc.length)]
          refine ⟨hml, fun idx hi => ?_⟩
          have hmem : (acc.take mlkemN).reverse[idx]'(by rw [hml]; exact hi) ∈ acc :=
            List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _))
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hml]; exact hi), Option.getD_some]
          exact hall _ hmem
        · cases hsc
      | succ n ih =>
        intro l acc p hl hall hsc
        match l with
        | b0 :: b1 :: b2 :: rest =>
          unfold sampleNTTScan at hsc; split at hsc
          · cases hsc
            have hml : (acc.take mlkemN).reverse.length = mlkemN := by
              simp [Nat.min_eq_left (by omega : mlkemN ≤ acc.length)]
            refine ⟨hml, fun idx hi => ?_⟩
            have hmem : (acc.take mlkemN).reverse[idx]'(by rw [hml]; exact hi) ∈ acc :=
              List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _))
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hml]; exact hi), Option.getD_some]
            exact hall _ hmem
          · dsimp only at hsc
            let acc1 := if b0.toNat + 256 * (b1.toNat % 16) < mlkemQ then
              (b0.toNat + 256 * (b1.toNat % 16)) :: acc else acc
            have hall1 : ∀ x ∈ acc1, x < mlkemQ := by
              intro x hx; dsimp only [acc1] at hx; split at hx
              · rcases List.mem_cons.mp hx with rfl | hmem
                · assumption
                · exact hall x hmem
              · exact hall x hx
            change (if acc1.length ≥ mlkemN then some (acc1.take mlkemN).reverse
              else sampleNTTScan rest (if b1.toNat / 16 + 16 * b2.toNat < mlkemQ then
                (b1.toNat / 16 + 16 * b2.toNat) :: acc1 else acc1)) = some p at hsc
            by_cases hlen1 : acc1.length ≥ mlkemN
            · simp only [hlen1, ↓reduceIte, Option.some.injEq] at hsc; subst hsc
              have hml : (acc1.take mlkemN).reverse.length = mlkemN := by
                simp [Nat.min_eq_left (by omega : mlkemN ≤ acc1.length)]
              refine ⟨hml, fun idx hi => ?_⟩
              have hmem : (acc1.take mlkemN).reverse[idx]'(by rw [hml]; exact hi) ∈ acc1 :=
                List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _))
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [hml]; exact hi), Option.getD_some]
              exact hall1 _ hmem
            · simp only [hlen1, ↓reduceIte] at hsc
              have hall2 : ∀ x ∈ (if b1.toNat / 16 + 16 * b2.toNat < mlkemQ then
                  (b1.toNat / 16 + 16 * b2.toNat) :: acc1 else acc1), x < mlkemQ := by
                intro x hx; split at hx
                · rcases List.mem_cons.mp hx with rfl | hmem
                  · assumption
                  · exact hall1 x hmem
                · exact hall1 x hx
              exact ih rest _ p (by simp at hl; omega) hall2 hsc
        | [] | [_] | [_, _] =>
          unfold sampleNTTScan at hsc; split at hsc
          · cases hsc
            have hml : (acc.take mlkemN).reverse.length = mlkemN := by
              simp [Nat.min_eq_left (by omega : mlkemN ≤ acc.length)]
            refine ⟨hml, fun idx hi => ?_⟩
            have hmem : (acc.take mlkemN).reverse[idx]'(by rw [hml]; exact hi) ∈ acc :=
              List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _))
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hml]; exact hi), Option.getD_some]
            exact hall _ hmem
          · cases hsc
    exact fun acc p => hgo xs.length xs acc p (Nat.le_refl _)
  unfold expandMatrixABssl at h
  cases h00 : sampleNTT rho 0 0 <;> simp [h00] at h
  cases h01 : sampleNTT rho 0 1 <;> simp [h01] at h
  cases h02 : sampleNTT rho 0 2 <;> simp [h02] at h
  cases h10 : sampleNTT rho 1 0 <;> simp [h10] at h
  cases h11 : sampleNTT rho 1 1 <;> simp [h11] at h
  cases h12 : sampleNTT rho 1 2 <;> simp [h12] at h
  cases h20 : sampleNTT rho 2 0 <;> simp [h20] at h
  cases h21 : sampleNTT rho 2 1 <;> simp [h21] at h
  cases h22 : sampleNTT rho 2 2 <;> simp [h22] at h
  subst h
  have hk3 : mlkemK = 3 := rfl
  refine ⟨rfl, fun r hr => ?_⟩
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr3 with rfl | rfl | rfl <;> refine ⟨rfl, fun c hc => ?_⟩ <;> (
    have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc3 with rfl | rfl | rfl <;> exact hscCan _ [] _ (fun _ hx => by cases hx) ‹_›)

#assert_std3 mlkem_region_update_inter
#assert_std3 wpRoInd_zero_mem_loop
#assert_std3 wpRoInd_zero_slot64
#assert_std3 wpRoInd_zero_slot64_0
#assert_std3 wpRoInd_zero_slots64_tail
#assert_std3 wpRoInd_zero_slots64
#assert_std3 wpRoInd_memzero_region
#assert_std3 wpRoInd_memzero_u8_arr
#assert_std3 disj_ro_of_regions3
#assert_std3 wpRoInd_zero_tail1
#assert_std3 wpRoInd_zero_tail2
#assert_std3 stackalloc_region_disj
#assert_std3 region_vec_split
#assert_std3 region_mat_split
#assert_std3 vec_to_region1536
#assert_std3 mulcache_to_region768
#assert_std3 vecMulcache_to_region768
#assert_std3 mat_to_region4608
#assert_std3 polyAdd_canonical
#assert_std3 polySub_canonical
#assert_std3 samplePolyCBD2_canonical
#assert_std3 ntt_canonical
#assert_std3 invNtt_canonical
#assert_std3 polyDecompress_canonical
#assert_std3 polyCompress_bound
#assert_std3 expandMatrixA_iff_expandMatrixABssl
#assert_std3 expandMatrixABssl_canonical

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
