/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.ProofsBase
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Linear-Time `SfiWrapC0` Materializer WP Proofs & Closed `ModuleOk` (`Accel/SfiWrapC0/Proofs`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. FrameCalc WP proofs for `sfi_build_pc_map`, `sfi_copy_mod`, `sfi_wrap_fn`, `sfi_wrap_mod`, and
   `sfi_materialize_mod` (with Wave 3 P0-2 `ws_cap_words` bounds check & `WsHolds ws' (emitMod
   progBs)`).
2. Closed `sfiWrapC0Mod_ok : LeanQbe.T.ModuleOk sfiWrapC0Env sfiWrapC0_module` reusing `CoreVM`'s
   4 wire-helper WP proofs verbatim.
3. `#assert_std3` axiom hygiene guards on all headline theorems.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open scoped LeanQbe.T.FC

public section

set_option hygiene false in
local macro "bv_norm" : tactic => `(tactic| (
  try simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bvsh8, bvsh16, bvsh24, bvsh32,
    BitVec.reduceToNat] at *))

/-! ## 1. `sfi_build_pc_map` & `sfi_copy_mod` WP Proofs -/

private theorem pcMap_step' (fns : List FlatFn0) (fn : FlatFn0) (acc : Nat) (code : List Instr0)
    {i : Nat} {ins : Instr0} (h : getInstr? code i = some ins) :
    nthNat (buildPcMapAux fns fn acc code) (i + 1) =
      nthNat (buildPcMapAux fns fn acc code) i + emitLen fns fn ins := by
  induction code generalizing acc i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero =>
      cases h
      cases rest <;> simp [buildPcMapAux, nthNat]
    | succ k =>
      simp only [buildPcMapAux, nthNat]
      exact ih (acc + emitLen fns fn x) h

private theorem nthNat_pcMap_zero (fns : List FlatFn0) (fn : FlatFn0) :
    nthNat (pcMap fns fn) 0 = 0 := by
  unfold pcMap; cases fn.code <;> rfl

private theorem nthNat_pcMap_le (fns : List FlatFn0) (fn : FlatFn0) (i : Nat) :
    nthNat (pcMap fns fn) i ≤ 2 * fn.code.length := by
  have h := nthNat_lt (l := pcMap fns fn) (B := 2 * fn.code.length + 1)
    (fun v hv => by have := buildPcMapAux_le fns fn fn.code 0 v hv; omega) (by omega) i
  omega

private theorem wp_call_emit_len {Γ : Env}
    (hEmitLen : Γ.Has "sfi_emit_len" sfiEmitLenSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fn : FlatFn0) (fnOffs : List (BitVec 64))
    (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfnOffs : FnOffsOk m0 fnOffs)
    (hnf : a3.val.toNat = m0.fns.length) (hnr : a4.val.toNat = fn.numRegs)
    (hnrMax : fn.numRegs ≤ maxRegs) (hcl : a5.val.toNat = fn.code.length)
    (hoffs64 : 8 * fnOffs.length ≤ 2 ^ 64)
    (hm : (Eq (progBs.At a1.val) ⋆ array64 a2.val fnOffs ⋆ R) m)
    (w : BitVec 64) (hw : a6.val = w)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (emitLen m0.fns fn (decodeInstr0 w.toNat)), ())) m) :
    wp Γ Q X (.call "sfi_emit_len" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hEmitLen (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
      ⟨progBs, m0, fn, fnOffs, R, hv, hfnOffs, hnf, hnr, hnrMax, hcl, hoffs64, hm, hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem sfi_build_pc_map_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hEmitLen : Γ.Has "sfi_emit_len" sfiEmitLenSpec) :
    ∀ xs m Q X, sfiBuildPcMapSpec xs m Q X → Func.wp Γ sfi_build_pc_map_body xs m Q X := by
  rintro ⟨modPtr, fnOffsPtr, numFns, wi, pmPtr, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fi, fn, fnOffs, pm, R, hv, hfnOffs, hfn, hnf, hwi, hpmLen, hoffs64, hpm64, hm, hQ⟩
  unfold Func.wp sfi_build_pc_map_body
  obtain ⟨hlenLt, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  dsimp only [maxArenaLen] at hlenLt
  obtain ⟨-, hnrMax, hoffLe, -, -, -, hins⟩ := validModBytes_fn_props hv hfn
  refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi) rfl ?_ hfit
    (by omega) (by framecalc using hm) fun hdr hhdr => ?_
  · show (wi * 8).toNat = _
    simp only [BitVec.toNat_mul, hwi, BitVec.reduceToNat]; omega
  obtain ⟨hnrv, hclv, -⟩ := hdr_fields hv hfn hdr hhdr
  let P : Nat → List (BitVec 64) := fun k =>
    (List.range k).map (fun j => BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) j))
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (acc, i, ()) m' =>
    i.toNat ≤ fn.code.length ∧
    acc = BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) i.toNat) ∧
    (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆
      array64 pmPtr (P i.toNat ++ pm.drop i.toNat) ⋆ R) m'
  c0_hfast_nogrp_nobound
  refine wp_loop_inv Inv (fun (_, i, ()) _ => fn.code.length - i.toNat)
    (fun J hJ => ?_) (fun J (acc, i, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · rw [show (0 : BitVec 64).toNat = 0 from rfl, nthNat_pcMap_zero]; rfl
    · show (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆
        array64 pmPtr (P (0 : BitVec 64).toNat ++ pm.drop (0 : BitVec 64).toNat) ⋆ R) m
      simp only [P, show (0 : BitVec 64).toNat = 0 from rfl, List.range_zero, List.map_nil,
        List.drop_zero, List.nil_append]
      exact hm
  · rcases hInv with ⟨hiLe, hacc, hmem⟩
    subst hacc
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hiLt : i.toNat < fn.code.length := by bv_norm; omega
      obtain ⟨ins, hget⟩ := getInstr?_exists_of_lt hiLt
      have hdec := (hins _ ins hget).2
      have hPlen : (P i.toNat).length = i.toNat := by simp [P]
      have hmemA : ((Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs) ⋆
          array64 pmPtr (P i.toNat ++ pm.drop i.toNat) ⋆ R) m' := by framecalc using hmem
      refine wp_store_ws (A := Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs)
        i i.toNat rfl rfl hPlen (by omega) hmemA fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * (fnWordOff m0.fns fi + 1 + i.toNat)) rfl
        ?_ hfit (by omega) (by framecalc using hm1) fun wv hwv => ?_
      · show ((wi + 1 + i) * 8).toNat = _
        simp only [BitVec.toNat_mul, BitVec.toNat_add, hwi, BitVec.reduceToNat]; omega
      have hnrA : ((hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % 256).toNat =
          fn.numRegs := by
        simp only [BitVec.toNat_umod, bvsh8, BitVec.reduceToNat]; omega
      have hclA : (hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = fn.code.length := by
        rw [bvsh32]; omega
      refine wp_call_emit_len hEmitLen progBs m0 fn fnOffs
        (array64 pmPtr ((P i.toNat ++ [BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) i.toNat)]) ++
          pm.drop (i.toNat + 1)) ⋆ R)
        hv hfnOffs hnf hnrA hnrMax hclA hoffs64
        (by dsimp only [Arg.val] at hm1 ⊢; framecalc using hm1) wv rfl ?_
      rw [← hwv] at hdec
      rw [hdec]
      c0_hfast_nogrp_nobound
      have hiN : (i + 1).toNat = i.toNat + 1 := by bv_omega
      have hPs : P (i.toNat + 1) =
          P i.toNat ++ [BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) i.toNat)] := by
        simp only [P, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      refine ih _ _ (by dsimp only; rw [hiN]; omega) ⟨by rw [hiN]; omega, ?_, ?_⟩
      · rw [hiN]
        unfold pcMap
        rw [pcMap_step' m0.fns fn 0 fn.code hget]
        have h1 := nthNat_pcMap_le m0.fns fn i.toNat
        have h2 := emitLen_le m0.fns fn ins
        unfold pcMap at h1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [hiN, hPs]
        dsimp only [Arg.val] at hm1
        framecalc using hm1
    · have hiEq : i.toNat = fn.code.length := by bv_norm; omega
      rw [hiEq] at hmem ⊢
      have hPlen : (P fn.code.length).length = fn.code.length := by simp [P]
      have hclA : (hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = fn.code.length := by
        rw [bvsh32]; omega
      have hmemA : ((Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs) ⋆
          array64 pmPtr (P fn.code.length ++ pm.drop fn.code.length) ⋆ R) m' := by
        framecalc using hmem
      refine wp_store_ws (A := Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs)
        (hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)) fn.code.length rfl hclA hPlen
        (by omega) hmemA fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      have hPs : P (fn.code.length + 1) =
          P fn.code.length ++ [BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) fn.code.length)] := by
        simp only [P, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      dsimp only [Arg.val] at hm2
      rw [← hPs] at hm2
      refine hQ (P (fn.code.length + 1) ++ pm.drop (fn.code.length + 1)) m2
        (by simp [P]; omega) ⟨by simp [P], fun k hk => ?_⟩ (by framecalc using hm2)
      have hkLt : k < (P (fn.code.length + 1)).length := by simp [P]; omega
      rw [List.getElem?_append_left hkLt, List.getElem?_eq_getElem hkLt]
      simp [P]

theorem sfi_copy_mod_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, sfiCopyModSpec xs m Q X → Func.wp Γ sfi_copy_mod_body xs m Q X := by
  rintro ⟨modPtr, totalWords, wsPtr, ⟨⟩⟩ m Q X ⟨progBs, m0, ws, R, hv, htw, hcap, hws64, hm, hQ⟩
  unfold Func.wp sfi_copy_mod_body
  obtain ⟨hlenLt, hmod8, -⟩ := validModBytes_props hv
  have hwl := valid_words_length hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  dsimp only [maxArenaLen] at hlenLt
  let words := encodeMod0Words m0
  have hwordsLen : words.length = progBs.length / 8 := hwl
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ words.length ∧
    (Eq (progBs.At modPtr) ⋆
      array64 wsPtr ((words.take i.toNat).map (BitVec.ofNat 64) ++ ws.drop i.toNat) ⋆ R) m'
  c0_hfast_nogrp_nobound
  refine wp_loop_inv Inv (fun (i, ()) _ => words.length - i.toNat)
    (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨Nat.zero_le _, ?_⟩
    show (Eq (progBs.At modPtr) ⋆
      array64 wsPtr ((words.take (0 : BitVec 64).toNat).map (BitVec.ofNat 64) ++
        ws.drop (0 : BitVec 64).toNat) ⋆ R) m
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.map_nil,
      List.drop_zero, List.nil_append]
    exact hm
  · rcases hInv with ⟨hiLe, hmem⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hiLt : i.toNat < words.length := by bv_norm; omega
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * i.toNat) rfl ?_ hfit (by omega)
        (by framecalc using hmem) fun wv hwv => ?_
      · show (i * 8).toNat = _
        simp only [BitVec.toNat_mul, BitVec.reduceToNat]; omega
      have hweq : wv = BitVec.ofNat 64 (words[i.toNat]'hiLt) := by
        apply BitVec.eq_of_toNat_eq
        rw [hwv, validModBytes_word_eq hv i.toNat hiLt, BitVec.toNat_ofNat]
        have hlt := loadLE_lt (bytesToNats progBs) (8 * i.toNat) 8
        rw [validModBytes_word_eq hv i.toNat hiLt] at hlt
        exact (Nat.mod_eq_of_lt hlt).symm
      have hpreLen : ((words.take i.toNat).map (BitVec.ofNat 64)).length = i.toNat := by
        simp; omega
      refine wp_store_ws (A := Eq (progBs.At modPtr)) i i.toNat rfl rfl hpreLen (by omega)
        hmem fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      have hiN : (i + 1).toNat = i.toNat + 1 := by bv_omega
      have htk : (words.take (i.toNat + 1)).map (BitVec.ofNat 64) =
          (words.take i.toNat).map (BitVec.ofNat 64) ++ [wv] := by
        rw [List.take_succ_eq_append_getElem hiLt, List.map_append, List.map_cons, List.map_nil,
          hweq]
      refine ih _ _ (by dsimp only; rw [hiN]; omega) ⟨by rw [hiN]; omega, ?_⟩
      rw [hiN, htk]; exact hm1
    · have hiEq : i.toNat = words.length := by bv_norm; omega
      rw [hiEq, List.take_length] at hmem
      exact hQ m' hmem

/-! ## 2. `sfi_wrap_fn` & `sfi_wrap_mod` WP Proofs -/

private theorem enc_trap : encodeInstr0 mkTrap = 29 := rfl
private theorem enc_depth : encodeInstr0 mkSfiCheckDepth = 28 := rfl

private theorem enc_chk {a b : Nat} (ha : a < 256) (hb : b < 4294967296) :
    encodeInstr0 (mkSfiCheckMem a b) = 27 + a * 65536 + b * 4294967296 := by
  simp only [encodeInstr0, mkSfiCheckMem, mkInstr0, opSfiCheckMem, u32Mod]; omega

private theorem emitInstr_char (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) (ins : Instr0) :
    emitInstr fns fn pm ins =
      if instrValidRaw fns fn ins = false then [mkTrap]
      else if 17 ≤ ins.op ∧ ins.op ≤ 22 then [mkSfiCheckMem ins.src1 (memOpWidth ins.op), ins]
      else if ins.op = 25 then [mkSfiCheckDepth, ins]
      else if ins.op = 23 ∨ ins.op = 24 then [{ ins with imm := nthNat pm ins.imm }]
      else [ins] := by
  unfold emitInstr
  cases hvr : instrValidRaw fns fn ins
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases ins with ⟨op, d, s1, s2, imm⟩
    dsimp only
    by_cases hop : op < 30
    · iterate 30
        rcases op with _ | op
        · simp [opKind]
      omega
    · rw [opKind_lt30 _ (by omega)]
      simp only [show ¬ (17 ≤ op ∧ op ≤ 22) by omega, show ¬ op = 25 by omega,
        show ¬ (op = 23 ∨ op = 24) by omega, Bool.true_eq_false, ↓reduceIte]

private theorem wrapCodeAux_eq (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) :
    ∀ code : List Instr0,
      wrapCodeAux fns fn pm code = code.flatMap (emitInstr fns fn pm) ++ [mkTrap]
  | [] => rfl
  | ins :: rest => by
    simp only [wrapCodeAux, List.flatMap_cons, List.append_assoc, wrapCodeAux_eq fns fn pm rest]

private theorem list_set_head {α : Type} (ws X : List α) (wo : Nat) (v : α) (hlt : wo < ws.length) :
    (ws.take (wo + 1) ++ X).set wo v = ws.take wo ++ v :: X := by
  rw [List.set_append_left _ _ (by simp; omega), List.take_succ_eq_append_getElem hlt]
  rw [List.set_append_right _ _ (by simp; omega)]
  simp [List.length_take, show min wo ws.length = wo by omega]

private def wchunk (fns : List FlatFn0) (fn : FlatFn0) (ins : Instr0) : List Nat :=
  (emitInstr fns fn (pcMap fns fn) ins).map encodeInstr0

private theorem flatMap_wchunk_length_le (fns : List FlatFn0) (fn : FlatFn0) :
    ∀ l : List Instr0, (l.flatMap (wchunk fns fn)).length ≤ 2 * l.length
  | [] => by simp
  | x :: r => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, wchunk, List.length_map]
    have := emitInstr_length_le fns fn (pcMap fns fn) x
    have := flatMap_wchunk_length_le fns fn r
    omega

private theorem take_succ_of_getInstr {code : List Instr0} {pc : Nat} {ins : Instr0}
    (h : getInstr? code pc = some ins) : code.take (pc + 1) = code.take pc ++ [ins] := by
  induction code generalizing pc with
  | nil => cases h
  | cons x rest ih =>
    cases pc with
    | zero => cases h; simp
    | succ p => simp only [List.take_succ_cons, List.cons_append]; rw [ih h]

private theorem bv_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem chk_val (x : BitVec 64) (b : Nat) (hx : x.toNat < 256) (hb : b ≤ 8) :
    (27 + x * 65536 + BitVec.ofNat 64 b * 4294967296 : BitVec 64) =
      BitVec.ofNat 64 (27 + x.toNat * 65536 + b * 4294967296) := by
  have h := (guard_cmp_iff (27 + x * 65536 + BitVec.ofNat 64 b * 4294967296) x b hx hb).mp rfl
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem enc_with (i : Instr0) (p : Nat) :
    encodeInstr0 { i with imm := p } =
      encodeInstr0 i % 4294967296 + p % 4294967296 * 4294967296 := by
  cases i; simp only [encodeInstr0, u32Mod]; omega

private theorem imm_val (x : BitVec 64) (p : Nat) (hp : p < 4294967296) :
    (x % 4294967296 + BitVec.ofNat 64 p * 4294967296 : BitVec 64) =
      BitVec.ofNat 64 (x.toNat % 4294967296 + p * 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  have h42 : (4294967296 : BitVec 64).toNat = 4294967296 := rfl
  have hx := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_ofNat, h42,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := p) (by omega),
    Nat.mod_eq_of_lt (a := p * 4294967296) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat % 4294967296 + p * 4294967296) (by omega)]

private theorem imm_le_of_jmp_valid {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (hb : instrValidRaw fns fn ins = true) (hop : ins.op = 23 ∨ ins.op = 24) :
    ins.imm ≤ fn.code.length := by
  rw [instrValidRaw_char] at hb
  rcases hop with h23 | h24
  · simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true_eq] at hb; omega
  · simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true_eq] at hb; omega

private theorem pm_addr_eq (pmPtr wv : BitVec 64) :
    pmPtr + (wv >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)) * 8 =
      pmPtr + BitVec.ofNat 64 (8 * (wv.toNat / 4294967296 % 4294967296)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hw := wv.isLt
  simp only [BitVec.toNat_mul, bvsh32, BitVec.toNat_ofNat, BitVec.reduceToNat]
  omega

private theorem wchunk_jmp {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0} {wv : BitVec 64}
    (hb : instrValidRaw fns fn ins = true) (hop : ins.op = 23 ∨ ins.op = 24)
    (henc : encodeInstr0 ins = wv.toNat) (hpm : nthNat (pcMap fns fn) ins.imm < 4294967296) :
    (wchunk fns fn ins).map (BitVec.ofNat 64) =
      [wv % 4294967296 + BitVec.ofNat 64 (nthNat (pcMap fns fn) ins.imm) * 4294967296] := by
  rw [imm_val _ _ hpm]
  simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
    Bool.true_eq_false, ↓reduceIte, List.map_cons, List.map_nil, enc_with, henc]
  rw [Nat.mod_eq_of_lt hpm]

private theorem wchunk_other {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0} {wv : BitVec 64}
    (hb : instrValidRaw fns fn ins = true)
    (h1 : ¬ (17 ≤ ins.op ∧ ins.op ≤ 22)) (h2 : ins.op ≠ 25)
    (h3 : ¬ (ins.op = 23 ∨ ins.op = 24)) (henc : encodeInstr0 ins = wv.toNat) :
    (wchunk fns fn ins).map (BitVec.ofNat 64) = [wv] := by
  simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_neg,
    Bool.true_eq_false, ↓reduceIte, List.map_cons, List.map_nil, henc, bv_ofNat_toNat]

private theorem wchunk_depth {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0} {wv : BitVec 64}
    (hb : instrValidRaw fns fn ins = true) (hop : ins.op = 25)
    (henc : encodeInstr0 ins = wv.toNat) :
    (wchunk fns fn ins).map (BitVec.ofNat 64) = [28#64, wv] := by
  simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
    Bool.true_eq_false, ↓reduceIte, List.map_cons, List.map_nil, henc, bv_ofNat_toNat, enc_depth]

private theorem wchunk_mem {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0} {wv : BitVec 64}
    (hb : instrValidRaw fns fn ins = true) (hop : 17 ≤ ins.op ∧ ins.op ≤ 22)
    (hopEq : ins.op = wv.toNat % 256) (hs1 : ins.src1 = wv.toNat / 65536 % 256)
    (henc : encodeInstr0 ins = wv.toNat) :
    (wchunk fns fn ins).map (BitVec.ofNat 64) =
      [27 + (wv >>> (OfNat.ofNat (OfNat.ofNat 16 : Nat) : Nat)) % 256 * 65536 +
        BitVec.ofNat 64 (memOpWidth (wv % 256).toNat) * 4294967296, wv] := by
  have hx : ((wv >>> (OfNat.ofNat (OfNat.ofNat 16 : Nat) : Nat)) % 256).toNat = ins.src1 := by
    simp only [BitVec.toNat_umod, bvsh16, BitVec.reduceToNat]; omega
  have hwd := memOpWidth_le (wv.toNat % 256)
  have hsrc1lt : ins.src1 < 256 := by omega
  have hmwlt : memOpWidth ins.op < 4294967296 :=
    Nat.lt_of_le_of_lt (memOpWidth_le _) (by decide)
  rw [chk_val _ _ (by omega) (by simp only [BitVec.toNat_umod, BitVec.reduceToNat]; exact hwd), hx]
  have hwmod : (wv % 256).toNat = ins.op := by
    simp only [BitVec.toNat_umod, BitVec.reduceToNat]; omega
  rw [hwmod]
  simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos,
    Bool.true_eq_false, ↓reduceIte, List.map_cons, List.map_nil,
    henc, bv_ofNat_toNat, enc_chk hsrc1lt hmwlt]

set_option hygiene false in
local macro "wf_fin1" : tactic => `(tactic| (
  refine wp_store_ws (A := A_ro) o o.toNat rfl rfl hpreLen (by omega) hmem fun m2 hm2 => ?_
  c0_hfast_nobound
  refine hJstep (o + 1, ()) m2 ⟨?_, ?_⟩
  · rw [hPs, List.length_append, hch, hoN]; simp; omega
  · rw [hPs, hch, hoN]; simpa [List.append_assoc] using hm2))

set_option hygiene false in
local macro "wf_fin2" : tactic => `(tactic| (
  refine wp_store_ws (A := A_ro) o o.toNat rfl rfl hpreLen (by omega) hmem fun m2 hm2 => ?_
  c0_hfast_nobound
  refine wp_store_ws (A := A_ro) (o + 1) (o.toNat + 1) rfl hoN
    (by simp only [List.length_append, List.length_singleton, hpreLen])
    (by omega) hm2 fun m3 hm3 => ?_
  c0_hfast_nobound
  have hoN2 : (o + 2).toNat = o.toNat + 2 := by bv_omega
  refine hJstep (o + 2, ()) m3 ⟨?_, ?_⟩
  · rw [hPs, List.length_append, hch, hoN2]; simp; omega
  · rw [hPs, hch, hoN2]; simpa [List.append_assoc] using hm3))

set_option linter.unusedSimpArgs false in
theorem sfi_wrap_fn_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hMemW : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec)
    (hValid : Γ.Has "sfi_instr_valid" sfiInstrValidSpec) :
    ∀ xs m Q X, sfiWrapFnSpec xs m Q X → Func.wp Γ sfi_wrap_fn_body xs m Q X := by
  rintro ⟨modPtr, fnOffsPtr, pmPtr, wi, wsPtr, wo, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fi, fn, fnOffs, pm, ws, R, hv, hfnOffs, hpmOk, hfn, hwi, hcap, hoffs64, hpm64,
      hws64, hm, hQ⟩
  unfold Func.wp sfi_wrap_fn_body
  obtain ⟨hlenLt, -, hge2, -, -, -, -, -, hnfLt, -, -⟩ := validModBytes_props hv
  obtain ⟨hw0, -⟩ := valid_hdr_words hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  dsimp only [maxArenaLen, u32Mod] at hlenLt hnfLt
  obtain ⟨hnaLe, hnrMax, hoffLe, -, -, -, hins⟩ := validModBytes_fn_props hv hfn
  refine wp_call_load_le8 hLoad progBs _ modPtr 0 rfl (by decide) hfit (by omega)
    (by framecalc using hm) fun w0 hw0v => ?_
  have hnfv : (w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = m0.fns.length := by
    rw [bvsh32, hw0v, hw0]; dsimp only [lqb0Magic, u32Mod]; omega
  c0_hfast_nogrp_nobound
  refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi) rfl ?_ hfit (by omega)
    (by framecalc using hm) fun hdr hhdr => ?_
  · show (wi * 8).toNat = _
    simp only [BitVec.toNat_mul, hwi, BitVec.reduceToNat]; omega
  obtain ⟨hnrv, hclv, hnav⟩ := hdr_fields hv hfn hdr hhdr
  let A_ro : Mem 64 → Prop :=
    Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm
  let P : Nat → List (BitVec 64) := fun pc =>
    ((fn.code.take pc).flatMap (wchunk m0.fns fn)).map (BitVec.ofNat 64)
  have hPlen : ∀ pc, (P pc).length ≤ 2 * pc := fun pc => by
    simp only [P, List.length_map]
    have := flatMap_wchunk_length_le m0.fns fn (fn.code.take pc)
    simp only [List.length_take] at this; omega
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (o, pc, ()) m' =>
    pc.toNat ≤ fn.code.length ∧ o.toNat = wo.toNat + 1 + (P pc.toNat).length ∧
    (A_ro ⋆ array64 wsPtr ((ws.take (wo.toNat + 1) ++ P pc.toNat) ++ ws.drop o.toNat) ⋆ R) m'
  c0_hfast_nogrp_nobound
  refine wp_loop_inv Inv (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
    (fun J hJ => ?_) (fun J (o, pc, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · show (wo + 1).toNat = _
      simp only [P, BitVec.toNat_add, BitVec.reduceToNat, List.take_zero, List.flatMap_nil,
        List.map_nil, List.length_nil]; omega
    · have ho : (wo + 1).toNat = wo.toNat + 1 := by bv_omega
      show (A_ro ⋆ array64 wsPtr ((ws.take (wo.toNat + 1) ++ P (0 : BitVec 64).toNat) ++
        ws.drop (wo + 1).toNat) ⋆ R) m
      simp only [P, ho, show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.flatMap_nil,
        List.map_nil, List.append_nil, List.take_append_drop]
      dsimp only [A_ro]; framecalc using hm
  · rcases hInv with ⟨hpcLe, hoEq, hmem⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hpcLt : pc.toNat < fn.code.length := by bv_norm; omega
      obtain ⟨ins, hget⟩ := getInstr?_exists_of_lt hpcLt
      have hdec := (hins _ ins hget).2
      have hmemExp : (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆
          array64 wsPtr ((ws.take (wo.toNat + 1) ++ P pc.toNat) ++ ws.drop o.toNat) ⋆ R) m' := by
        dsimp only [A_ro] at hmem; framecalc using hmem
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * (fnWordOff m0.fns fi + 1 + pc.toNat)) rfl
        ?_ hfit (by omega) (by framecalc using hmemExp) fun wv hwv => ?_
      · show ((wi + 1 + pc) * 8).toNat = _
        simp only [BitVec.toNat_mul, BitVec.toNat_add, hwi, BitVec.reduceToNat]; omega
      rw [← hwv] at hdec
      have hinsEq : ins = decodeInstr0 wv.toNat := hdec.symm
      have hwvlt := wv.isLt
      have hPs : P (pc.toNat + 1) = P pc.toNat ++ (wchunk m0.fns fn ins).map (BitVec.ofNat 64) := by
        simp only [P, take_succ_of_getInstr hget, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_append]
      have hpcN : (pc + 1).toNat = pc.toNat + 1 := by bv_omega
      have hPl := hPlen pc.toNat
      have hpreLen : (ws.take (wo.toNat + 1) ++ P pc.toNat).length = o.toNat := by
        simp only [List.length_append, List.length_take]; omega
      have hoN : (o + 1).toNat = o.toNat + 1 := by bv_omega
      have hnrA : ((hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % 256).toNat =
          fn.numRegs := by
        simp only [BitVec.toNat_umod, bvsh8, BitVec.reduceToNat]; omega
      have hclA : (hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = fn.code.length := by
        rw [bvsh32]; omega
      c0_hfast_nogrp_nobound
      refine wp_call_instr_valid hValid progBs m0 fn fnOffs _ hv hfnOffs hnfv hnrA hnrMax hclA
        hoffs64 (by dsimp only [Arg.val]; framecalc using hmemExp) wv rfl ?_
      rw [← hinsEq]
      have hop : ins.op = wv.toNat % 256 := by rw [hinsEq, decodeInstr0_eq]
      have hs1 : ins.src1 = wv.toNat / 65536 % 256 := by rw [hinsEq, decodeInstr0_eq]
      have himm : ins.imm = wv.toNat / 4294967296 % 4294967296 := by rw [hinsEq, decodeInstr0_eq]
      have hencI : encodeInstr0 ins = wv.toNat := by rw [hinsEq, enc_dec hwvlt]
      have hmemPm : (array64 pmPtr pm ⋆
          (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆
            array64 wsPtr ((ws.take (wo.toNat + 1) ++ P pc.toNat) ++ ws.drop o.toNat) ⋆ R)) m' := by
        framecalc using hmemExp
      refine wp_join_group
        (fun (o', ()) m2 =>
          o'.toNat = wo.toNat + 1 + (P (pc.toNat + 1)).length ∧
          (A_ro ⋆ array64 wsPtr ((ws.take (wo.toNat + 1) ++ P (pc.toNat + 1)) ++
            ws.drop o'.toNat) ⋆ R) m2)
        (fun Jstep (o', ()) m2 hStep => ?_) (fun Jstep hJstep => ?_)
      · obtain ⟨ho', hm2⟩ := hStep
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        refine ih _ _ (by dsimp only; rw [hpcN]; omega) ⟨by rw [hpcN]; omega, ?_, ?_⟩
        · rw [hpcN]; exact ho'
        · rw [hpcN]; exact hm2
      · cases hb : instrValidRaw m0.fns fn ins <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · c0_hfast_nogrp_nobound
          · have hch : (wchunk m0.fns fn ins).map (BitVec.ofNat 64) = [29#64] := by
              simp only [wchunk, emitInstr_char, hb, ↓reduceIte, List.map_cons, List.map_nil,
                enc_trap, Bool.false_eq_true]
            wf_fin1
          · exfalso; exact hc rfl
        · c0_hfast_nobound
          all_goals try (exfalso; revert hc; decide)
          · refine wp_call_mem_width hMemW (wv % 256) rfl ?_
            c0_hfast_nobound
            have hch := wchunk_mem hb (by bv_norm; omega) hop hs1 hencI
            wf_fin2
          · have hch := wchunk_depth hb (by bv_norm; omega) hencI
            wf_fin2
          · have hop2 : ins.op = 23 ∨ ins.op = 24 := by bv_norm; omega
            have himmLe := imm_le_of_jmp_valid hb hop2
            have hpmLt : ins.imm < pm.length := Nat.lt_of_le_of_lt himmLe hpmOk.1
            refine wp_load_vm ins.imm (by rw [himm]; exact pm_addr_eq pmPtr wv)
              hpmLt hmemPm fun tgt htgt => ?_
            have htgtEq : tgt = BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) ins.imm) := by
              rw [htgt, hpmOk.2 ins.imm himmLe]; rfl
            rw [htgtEq]
            c0_hfast_nobound
            have hpmle := nthNat_pcMap_le m0.fns fn ins.imm
            have hch := wchunk_jmp hb hop2 hencI (by omega)
            wf_fin1
          · have hop2 : ins.op = 23 ∨ ins.op = 24 := by bv_norm; omega
            have himmLe := imm_le_of_jmp_valid hb hop2
            have hpmLt : ins.imm < pm.length := Nat.lt_of_le_of_lt himmLe hpmOk.1
            refine wp_load_vm ins.imm (by rw [himm]; exact pm_addr_eq pmPtr wv)
              hpmLt hmemPm fun tgt htgt => ?_
            have htgtEq : tgt = BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) ins.imm) := by
              rw [htgt, hpmOk.2 ins.imm himmLe]; rfl
            rw [htgtEq]
            c0_hfast_nobound
            have hpmle := nthNat_pcMap_le m0.fns fn ins.imm
            have hch := wchunk_jmp hb hop2 hencI (by omega)
            wf_fin1
          · have hch := wchunk_other hb (by bv_norm; omega) (by bv_norm; omega)
              (by bv_norm; omega) hencI
            wf_fin1
          · exfalso; bv_norm; omega
          · exfalso; bv_norm; omega
          · exfalso; bv_norm; omega
          · have hch := wchunk_other hb (by bv_norm; omega) (by bv_norm; omega)
              (by bv_norm; omega) hencI
            wf_fin1
    · have hpcEq : pc.toNat = fn.code.length := by bv_norm; omega
      rw [hpcEq] at hoEq hmem
      let fnOut := wrapFn m0.fns fn
      have hfnOutLen : fnOut.code.length ≤ 2 * fn.code.length + 1 :=
        wrapCodeAux_length_le m0.fns fn (pcMap m0.fns fn) fn.code
      have hPeqF : ∀ c : List Instr0,
          (c.flatMap (wchunk m0.fns fn)).map (BitVec.ofNat 64) =
            (c.flatMap (emitInstr m0.fns fn (pcMap m0.fns fn))).map
              (fun i => BitVec.ofNat 64 (encodeInstr0 i)) := by
        intro c; induction c with
        | nil => rfl
        | cons x r ih => simp [wchunk, ih]
      have hPEnd : P fn.code.length =
          (fn.code.flatMap (emitInstr m0.fns fn (pcMap m0.fns fn))).map
            (fun i => BitVec.ofNat 64 (encodeInstr0 i)) := by
        dsimp only [P]; rw [List.take_length, hPeqF]
      have hlen1 : (ws.take (wo.toNat + 1) ++ P fn.code.length).length = o.toNat := by
        simp [List.length_take]; omega
      have hfnOutC :
          fnOut.code = fn.code.flatMap (emitInstr m0.fns fn (pcMap m0.fns fn)) ++ [mkTrap] := by
        simp [fnOut, wrapFn, wrapCodeAux_eq]
      have hoLt : o.toNat < ws.length := by
        have := hPlen fn.code.length; omega
      have hW : P fn.code.length ++ [(29 : BitVec 64)] =
          fnOut.code.map (fun i => BitVec.ofNat 64 (encodeInstr0 i)) := by
        rw [hPEnd, hfnOutC, List.map_append]; rfl
      have hLenE : (P fn.code.length).length + 1 = fnOut.code.length := by
        have := congrArg List.length hW; simpa using this
      have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
      refine wp_store_ws (A := A_ro) o o.toNat rfl rfl hlen1 hoLt hmem fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      dsimp only [Arg.val] at hm2
      have hArr2 : (ws.take (wo.toNat + 1) ++ P fn.code.length ++ [(29 : BitVec 64)]) ++
          ws.drop (o.toNat + 1) =
          ws.take (wo.toNat + 1) ++
            fnOut.code.map (fun i => BitVec.ofNat 64 (encodeInstr0 i)) ++
            ws.drop (o + 1).toNat := by
        rw [List.append_assoc (ws.take (wo.toNat + 1)) (P fn.code.length) [(29 : BitVec 64)],
          hW, ho1]
      have hm2' : (A_ro ⋆ array64 wsPtr (ws.take (wo.toNat + 1) ++
            fnOut.code.map (fun i => BitVec.ofNat 64 (encodeInstr0 i)) ++
            ws.drop (o + 1).toNat) ⋆ R) m2 := by
        rwa [hArr2] at hm2
      refine wp_store_vm_sep2 wo.toNat (by simp [Arg.val]; bv_omega)
        (by simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
            omega)
        hm2' fun m3 hm3 => ?_
      c0_hfast_nogrp_nobound
      have hwoLt : wo.toNat < ws.length := by omega
      rw [List.append_assoc, list_set_head _ _ _ _ hwoLt] at hm3
      have hoNat : (o + 1).toNat = wo.toNat + (fnOut.code.length + 1) := by omega
      rw [hoNat] at hm3
      have hna256 : fn.numArgs < 256 := by bv_norm; omega
      have hnr256 : fn.numRegs < 256 := by bv_norm; omega
      have hfncl : fnOut.code.length < u32Mod := by dsimp only [u32Mod]; omega
      have h1 : (hdr % (256 : BitVec 64)).toNat = fn.numArgs := by bv_norm; omega
      have h2 : ((hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % (256 : BitVec 64)).toNat =
          fn.numRegs := by bv_norm; omega
      have h3 : (o + 1 - wo - (1 : BitVec 64)).toNat = fnOut.code.length := by bv_omega
      have hHdrWord : (hdr % (256 : BitVec 64) +
          (hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % (256 : BitVec 64) *
            (256 : BitVec 64) +
          (o + 1 - wo - (1 : BitVec 64)) * (4294967296 : BitVec 64)) =
          BitVec.ofNat 64 (fnOut.numArgs % 256 + 256 * (fnOut.numRegs % 256) +
            u32Mod * (fnOut.code.length % u32Mod)) := by
        apply BitVec.eq_of_toNat_eq
        change _ = (BitVec.ofNat 64 (fn.numArgs % 256 + 256 * (fn.numRegs % 256) +
          u32Mod * (fnOut.code.length % u32Mod))).toNat
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
          h1, h2, h3, BitVec.toNat_ofNat]
        rw [show BitVec.toNat (256 : BitVec 64) = 256 from rfl,
          show BitVec.toNat (4294967296 : BitVec 64) = 4294967296 from rfl]
        dsimp only [u32Mod] at hfncl ⊢
        rw [Nat.mod_eq_of_lt hna256, Nat.mod_eq_of_lt hnr256, Nat.mod_eq_of_lt hfncl,
          Nat.mod_eq_of_lt (a := fn.numRegs * 256) (by omega),
          Nat.mod_eq_of_lt (a := fn.numArgs + fn.numRegs * 256) (by omega),
          Nat.mod_eq_of_lt (a := fnOut.code.length * 4294967296) (by omega),
          Nat.mod_eq_of_lt
            (a := (fn.numArgs + fn.numRegs * 256) + fnOut.code.length * 4294967296) (by omega),
          Nat.mod_eq_of_lt
            (a := fn.numArgs + 256 * fn.numRegs + 4294967296 * fnOut.code.length) (by omega)]
        omega
      dsimp only [Arg.val] at hm3
      rw [show (hdr >>> (OfNat.ofNat 8 : Nat) : BitVec 64) =
          hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat) from rfl] at hm3
      rw [hHdrWord] at hm3
      have hm3' : (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆
          array64 wsPtr (ws.take wo.toNat ++ (encodeFn0Words fnOut).map (BitVec.ofNat 64) ++
            ws.drop (wo.toNat + (encodeFn0Words fnOut).length)) ⋆ R) m3 := by
        have hm3'' : (A_ro ⋆
            array64 wsPtr (ws.take wo.toNat ++ (encodeFn0Words fnOut).map (BitVec.ofNat 64) ++
              ws.drop (wo.toNat + (encodeFn0Words fnOut).length)) ⋆ R) m3 := by
          simpa only [encodeFn0Words, List.map_cons, List.map_map, Function.comp_def,
            List.length_cons, List.length_map, List.cons_append, List.append_assoc,
            Nat.add_comm 1 fnOut.code.length] using hm3
        dsimp only [A_ro] at hm3''; framecalc using hm3''
      have hoEq' : o + 1 = BitVec.ofNat 64 (wo.toNat + (encodeFn0Words fnOut).length) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [encodeFn0Words]; omega)]
        simp [encodeFn0Words]; omega
      rw [hoEq']
      exact hQ m3 hm3'

private theorem encodeFnsWords_append (xs ys : List FlatFn0) :
    encodeFnsWords (xs ++ ys) = encodeFnsWords xs ++ encodeFnsWords ys := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp only [List.cons_append, encodeFnsWords, List.append_assoc, ih]

private theorem getFn?_take_succ {fns : List FlatFn0} {k : Nat} {fn : FlatFn0}
    (h : getFn? fns k = some fn) : fns.take (k + 1) = fns.take k ++ [fn] := by
  induction fns generalizing k with
  | nil => cases h
  | cons x rest ih =>
    cases k with
    | zero => cases h; simp
    | succ p => simp only [List.take_succ_cons, List.cons_append]; rw [ih h]

private theorem getFn?_map {f : FlatFn0 → FlatFn0} {fns : List FlatFn0} {k : Nat} {fn : FlatFn0}
    (h : getFn? fns k = some fn) : getFn? (fns.map f) k = some (f fn) := by
  induction fns generalizing k with
  | nil => cases h
  | cons x rest ih =>
    cases k with
    | zero => cases h; rfl
    | succ p => exact ih h

private theorem encodeFnsWords_take_le (fns : List FlatFn0) (k : Nat) :
    (encodeFnsWords (fns.take k)).length ≤ (encodeFnsWords fns).length := by
  conv => rhs; rw [← List.take_append_drop k fns, encodeFnsWords_append]
  simp

private theorem wp_call_build_pc_map {Γ : Env}
    (hBuildPm : Γ.Has "sfi_build_pc_map" sfiBuildPcMapSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0)
    (fnOffs pm : List (BitVec 64)) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfnOffs : FnOffsOk m0 fnOffs)
    (hfn : getFn? m0.fns fi = some fn) (hnf : a3.val.toNat = m0.fns.length)
    (hwi : a4.val.toNat = fnWordOff m0.fns fi) (hpmLen : fn.code.length + 1 ≤ pm.length)
    (hoffs64 : 8 * fnOffs.length ≤ 2 ^ 64) (hpm64 : 8 * pm.length ≤ 2 ^ 64)
    (hm : (Eq (progBs.At a1.val) ⋆ array64 a2.val fnOffs ⋆ array64 a5.val pm ⋆ R) m)
    (hk : ∀ pm' m', pm'.length = pm.length → PcMapOk m0 fn pm' →
      (Eq (progBs.At a1.val) ⋆ array64 a2.val fnOffs ⋆ array64 a5.val pm' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "sfi_build_pc_map" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (a1, a2, a3, a4, a5, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hBuildPm (a1.val, a2.val, a3.val, a4.val, a5.val, ()) m _ X
      ⟨progBs, m0, fi, fn, fnOffs, pm, R, hv, hfnOffs, hfn, hnf, hwi, hpmLen, hoffs64, hpm64,
        hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_wrap_fn {Γ : Env} (hWrapFn : Γ.Has "sfi_wrap_fn" sfiWrapFnSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0)
    (fnOffs pm ws : List (BitVec 64)) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfnOffs : FnOffsOk m0 fnOffs) (hpmOk : PcMapOk m0 fn pm)
    (hfn : getFn? m0.fns fi = some fn) (hwi : a4.val.toNat = fnWordOff m0.fns fi)
    (hcap : a6.val.toNat + 2 * fn.code.length + 2 ≤ ws.length)
    (hoffs64 : 8 * fnOffs.length ≤ 2 ^ 64) (hpm64 : 8 * pm.length ≤ 2 ^ 64)
    (hws64 : 8 * ws.length ≤ 2 ^ 64)
    (hm : (Eq (progBs.At a1.val) ⋆ array64 a2.val fnOffs ⋆ array64 a3.val pm ⋆
      array64 a5.val ws ⋆ R) m)
    (hk : let words := encodeFn0Words (wrapFn m0.fns fn)
      ∀ m', (Eq (progBs.At a1.val) ⋆ array64 a2.val fnOffs ⋆ array64 a3.val pm ⋆
        array64 a5.val (ws.take a6.val.toNat ++ words.map (BitVec.ofNat 64) ++
          ws.drop (a6.val.toNat + words.length)) ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 (a6.val.toNat + words.length), ())) m') :
    wp Γ Q X (.call "sfi_wrap_fn" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hWrapFn (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
      ⟨progBs, m0, fi, fn, fnOffs, pm, ws, R, hv, hfnOffs, hpmOk, hfn, hwi, hcap, hoffs64,
        hpm64, hws64, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem sfi_wrap_mod_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hBuildPm : Γ.Has "sfi_build_pc_map" sfiBuildPcMapSpec)
    (hWrapFn : Γ.Has "sfi_wrap_fn" sfiWrapFnSpec) :
    ∀ xs m Q X, sfiWrapModSpec xs m Q X → Func.wp Γ sfi_wrap_mod_body xs m Q X := by
  rintro ⟨modPtr, fnOffsPtr, pmPtr, wsPtr, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fnOffs, pm, ws, R, hv, hfnOffs, hpmCap, hwsCap, hoffs64, hpm64, hws64, hm, hQ⟩
  unfold Func.wp sfi_wrap_mod_body
  obtain ⟨hlenLt, hmod8, hge2, -, -, -, -, -, hnfLt, -, -⟩ := validModBytes_props hv
  obtain ⟨hw0, hw1⟩ := valid_hdr_words hv
  have hwl := valid_words_length hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have hws4 : 4 ≤ ws.length := by omega
  c0_hfast_nogrp_nobound
  refine wp_call_load_le8 hLoad progBs _ modPtr 0 rfl (by decide) hfit (by omega)
    (by framecalc using hm) fun w0 hw0v => ?_
  c0_hfast_nogrp_nobound
  refine wp_call_load_le8 hLoad progBs _ modPtr 8 rfl (by decide) hfit (by omega)
    (by framecalc using hm) fun w1 hw1v => ?_
  c0_hfast_nogrp_nobound
  have hm0 : (array64 wsPtr ws ⋆
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆ R)) m := by
    framecalc using hm
  refine wp_store_vm 0 (by simp) (by omega) hm0 fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm1 fun m2 hm2 => ?_
  c0_hfast_nogrp_nobound
  have hset2 : ∀ (a b : BitVec 64) (xs : List (BitVec 64)), 2 ≤ xs.length →
      (xs.set 0 a).set 1 b = [a, b] ++ xs.drop 2 := by
    intro a b xs hx; match xs, hx with | _ :: _ :: _, _ => rfl
  rw [hset2 _ _ ws (by omega)] at hm2
  have hw0eq : w0 = BitVec.ofNat 64 (lqb0Magic % u32Mod + u32Mod * (m0.fns.length % u32Mod)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw0v, hw0, BitVec.toNat_ofNat]
    have hlt := loadLE_lt (bytesToNats progBs) 0 8
    rw [← hw0, Nat.mod_eq_of_lt hlt]
  have hw1eq : w1 = BitVec.ofNat 64 (m0.outLen % u32Mod + u32Mod * (m0.maxDepth % u32Mod)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw1v, hw1, BitVec.toNat_ofNat]
    have hlt := loadLE_lt (bytesToNats progBs) 8 8
    rw [← hw1, Nat.mod_eq_of_lt hlt]
  have hnfv : (w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = m0.fns.length := by
    rw [bvsh32, hw0v, hw0]; dsimp only [lqb0Magic, u32Mod] at hnfLt ⊢; omega
  let mOut : FlatMod0 := wrapMod0 m0
  let P : Nat → List (BitVec 64) := fun k =>
    [w0, w1] ++ (encodeFnsWords (mOut.fns.take k)).map (BitVec.ofNat 64)
  have hmOutLen : mOut.fns.length = m0.fns.length := by simp [mOut, wrapMod0]
  have hPbound : ∀ k, (encodeFnsWords (mOut.fns.take k)).length ≤
      2 * (encodeFnsWords (m0.fns.take k)).length := by
    intro k
    simp only [mOut, wrapMod0, ← List.map_take]
    exact encodeFnsWords_wrap_le m0.fns (m0.fns.take k)
  let Inv : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (wi, wo, fi, ()) m' =>
    fi.toNat ≤ m0.fns.length ∧
    wi.toNat = fnWordOff m0.fns fi.toNat ∧
    wo.toNat = (P fi.toNat).length ∧
    wo.toNat ≤ ws.length ∧
    ∃ pmCur : List (BitVec 64), pmCur.length = pm.length ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pmCur ⋆
        array64 wsPtr (P fi.toNat ++ ws.drop wo.toNat) ⋆ R) m'
  refine wp_loop_inv Inv (fun (_, _, fi, ()) _ => m0.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (wi, wo, fi, ()) m' hInv ih => ?_)
  · apply hJ
    refine ⟨Nat.zero_le _, ?_, ?_, ?_, pm, rfl, ?_⟩
    · show (2 : BitVec 64).toNat = fnWordOff m0.fns 0
      rw [fnWordOff_zero]; rfl
    · show (2 : BitVec 64).toNat = (P 0).length
      simp [P, encodeFnsWords]
    · show (2 : BitVec 64).toNat ≤ ws.length
      simp only [BitVec.reduceToNat]; omega
    · show (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr fnOffs ⋆ array64 pmPtr pm ⋆
        array64 wsPtr (P (0 : BitVec 64).toNat ++ ws.drop (2 : BitVec 64).toNat) ⋆ R) m2
      have hP0 : P (0 : BitVec 64).toNat = [w0, w1] := by
        dsimp only [P]; rw [show (0 : BitVec 64).toNat = 0 from rfl]; simp [encodeFnsWords]
      rw [hP0, show (2 : BitVec 64).toNat = 2 from rfl]
      dsimp only [Arg.val] at hm2
      framecalc using hm2
  · rcases hInv with ⟨hfiLe, hwiEq, hwoEq, hwoWs, pmCur, hpmCurLen, hmem⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < m0.fns.length := by bv_norm; omega
      obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
      obtain ⟨-, -, hoffLe, -, -, hclv, -⟩ := validModBytes_fn_props hv hfn
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi.toNat) rfl ?_ hfit
        (by omega) (by framecalc using hmem) fun hdr hhdr => ?_
      · show (wi * 8).toNat = _
        simp only [BitVec.toNat_mul, hwiEq, BitVec.reduceToNat]; omega
      obtain ⟨-, hcl, -⟩ := hdr_fields hv hfn hdr hhdr
      have hpmFit : fn.code.length + 1 ≤ pmCur.length := by
        rw [hpmCurLen]; exact hpmCap fn (getFn?_mem hfn)
      refine wp_call_build_pc_map hBuildPm progBs m0 fi.toNat fn fnOffs pmCur
        (array64 wsPtr (P fi.toNat ++ ws.drop wo.toNat) ⋆ R)
        hv hfnOffs hfn hnfv hwiEq hpmFit hoffs64 (by omega)
        (by dsimp only [Arg.val]; framecalc using hmem)
        fun pmNext m2 hpmNextLen hpmNextOk hm2 => ?_
      have hcapFn : wo.toNat + 2 * fn.code.length + 2 ≤ ws.length := by
        have h1 := hPbound fi.toNat
        have htk : (encodeFnsWords (m0.fns.take (fi.toNat + 1))).length =
            (encodeFnsWords (m0.fns.take fi.toNat)).length + 1 + fn.code.length := by
          rw [getFn?_take_succ hfn, encodeFnsWords_append]
          simp [encodeFnsWords, encodeFn0Words]; omega
        have htkLe := encodeFnsWords_take_le m0.fns (fi.toNat + 1)
        simp only [encodeMod0Words, List.length_cons] at hwl
        simp only [P, List.length_append, List.length_cons, List.length_nil, List.length_map]
          at hwoEq
        omega
      let fnOut := wrapFn m0.fns fn
      refine wp_call_wrap_fn hWrapFn progBs m0 fi.toNat fn fnOffs pmNext
        (P fi.toNat ++ ws.drop wo.toNat) R hv hfnOffs hpmNextOk hfn hwiEq
        (by dsimp only [Arg.val]; simp only [List.length_append, List.length_drop]; omega)
        hoffs64 (by omega) (by simp only [List.length_append, List.length_drop]; omega)
        (by dsimp only [Arg.val] at hm2 ⊢; framecalc using hm2) fun m3 hm3 => ?_
      dsimp only [Arg.val] at hm3 ⊢
      c0_hfast_nogrp_nobound
      have hfnOut : getFn? mOut.fns fi.toNat = some fnOut := getFn?_map hfn
      have hPs : P (fi.toNat + 1) =
          P fi.toNat ++ (encodeFn0Words fnOut).map (BitVec.ofNat 64) := by
        simp only [P, getFn?_take_succ hfnOut, encodeFnsWords_append, encodeFnsWords,
          List.append_nil, List.map_append, List.append_assoc]
      have hPl : (P (fi.toNat + 1)).length = wo.toNat + (encodeFn0Words fnOut).length := by
        rw [hPs, List.length_append, hwoEq, List.length_map]
      have hwoNextLt : wo.toNat + (encodeFn0Words fnOut).length ≤ ws.length := by
        have := wrapCodeAux_length_le m0.fns fn (pcMap m0.fns fn) fn.code
        simp only [fnOut, encodeFn0Words, wrapFn, List.length_cons, List.length_map]; omega
      dsimp only [u32Mod] at hnfLt
      have hfiN : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
      have hwiN : (wi + 1 + hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat =
          fnWordOff m0.fns (fi.toNat + 1) := by
        rw [fnWordOff_succ _ _ _ hfn]
        simp only [BitVec.toNat_add, bvsh32, hwiEq, BitVec.reduceToNat]; omega
      have hwoN : (BitVec.ofNat 64 (wo.toNat + (encodeFn0Words fnOut).length)).toNat =
          (P (fi.toNat + 1)).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hPl]
      have hArr : ((P fi.toNat ++ ws.drop wo.toNat).take wo.toNat ++
          (encodeFn0Words fnOut).map (BitVec.ofNat 64) ++
          (P fi.toNat ++ ws.drop wo.toNat).drop (wo.toNat + (encodeFn0Words fnOut).length)) =
          P (fi.toNat + 1) ++ ws.drop (wo.toNat + (encodeFn0Words fnOut).length) := by
        rw [List.take_left' hwoEq.symm, List.drop_append, ← hwoEq,
          List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
          List.drop_drop, hPs, List.append_assoc]
      refine ih _ _ (by dsimp only; rw [hfiN]; omega)
        ⟨by rw [hfiN]; omega, ?_, ?_, ?_, pmNext, by omega, ?_⟩
      · rw [hfiN]; exact hwiN
      · rw [hfiN]; exact hwoN
      · rw [hwoN, hPl]; exact hwoNextLt
      · rw [hfiN, hwoN, hPl]
        rwa [hArr] at hm3
    · have hfiEq : fi.toNat = m0.fns.length := by bv_norm; omega
      rw [hfiEq] at hwoEq hmem
      have hPend : P m0.fns.length = (encodeMod0Words mOut).map (BitVec.ofNat 64) := by
        have htk : mOut.fns.take m0.fns.length = mOut.fns := List.take_of_length_le (by omega)
        have hmMod : encodeMod0Words mOut =
            [lqb0Magic % u32Mod + u32Mod * (m0.fns.length % u32Mod),
             m0.outLen % u32Mod + u32Mod * (m0.maxDepth % u32Mod)] ++
              encodeFnsWords mOut.fns := by
          dsimp only [encodeMod0Words, mOut, wrapMod0]; rw [List.length_map]; rfl
        simp only [P, htk, hw0eq, hw1eq, hmMod, List.map_append, List.map_cons, List.map_nil]
      have hwoEnd : wo.toNat = (encodeMod0Words mOut).length := by
        rw [hwoEq, hPend, List.length_map]
      rw [hPend, hwoEnd] at hmem
      exact hQ pmCur m' hpmCurLen hmem

/-! ## 3. `sfi_materialize_mod` WP Proof (with `ws_cap_words` Bounds Check & 3-Way Split) -/

private theorem trapMod0_words_bv :
    (encodeMod0Words trapMod0).map (BitVec.ofNat 64) =
      [0x4142514C#64 + 4294967296#64, 0#64, 6#64 + 6#64 * 256#64 + 4294967296#64, 29#64] := by
  decide

private theorem list_set4 (ws : List (BitVec 64)) (a b c d : BitVec 64) (h : 4 ≤ ws.length) :
    (((ws.set 0 a).set 1 b).set 2 c).set 3 d = [a, b, c, d] ++ ws.drop 4 := by
  match ws, h with | _ :: _ :: _ :: _ :: _, _ => rfl

private theorem wp_call_validate_mod {Γ : Env}
    (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (R : Mem 64 → Prop) (hlen : progBs.length = a2.val.toNat)
    (hm : (Eq (progBs.At a1.val) ⋆ R) m)
    (hOk : ∀ m0, ValidModBytes progBs m0 → wp Γ Q X (k (1#64, ())) m)
    (hBad : (∀ m0, ¬ ValidModBytes progBs m0) → wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.call "lqb0_validate_mod" (as := [i64, i64]) (bs := [i64]) (a1, a2, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hVal (a1.val, a2.val, ()) m _ X ⟨progBs, R, hlen, hm, hOk, hBad⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem sfi_materialize_mod_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    (hBuildOffs : Γ.Has "sfi_build_fn_offs" sfiBuildFnOffsSpec)
    (hModOk : Γ.Has "sfi_module_ok" sfiModuleOkSpec)
    (hCopyMod : Γ.Has "sfi_copy_mod" sfiCopyModSpec)
    (hWrapMod : Γ.Has "sfi_wrap_mod" sfiWrapModSpec) :
    ∀ xs m Q X, sfiMaterializeModSpec xs m Q X → Func.wp Γ sfi_materialize_mod_body xs m Q X := by
  rintro ⟨modPtr, modLen, wsPtr, wsCap, ⟨⟩⟩ m Q X
    ⟨progBs, ws, R, hlen, hlenLt, hwsCap, hws64, hm, hQ0, hQok⟩
  unfold Func.wp sfi_materialize_mod_body
  c0_hfast_nogrp_nobound
  refine wp_call_validate_mod hVal progBs (array64 wsPtr ws ⋆ R) hlen.symm
    (by dsimp only [Arg.val]; framecalc using hm)
    (fun m0 hv => ?_) (fun hnot => ?_)
  · -- ValidModBytes progBs m0
    have hwh : wireHeaderOk progBs = true := (wireHeaderOk_iff_validModBytes hlenLt).mpr ⟨m0, hv⟩
    obtain ⟨_, hmod8, hge2, -, -, -, -, hnfPos, hnfLt, -, -⟩ := validModBytes_props hv
    have hwl := valid_words_length hv
    have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
    dsimp only [maxArenaLen, u32Mod] at hlenLt hnfLt
    have htw :
        (modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat)).toNat = progBs.length / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hlen]
    c0_hfast_nogrp_nobound
    all_goals try (exfalso; first | contradiction | (revert hc; decide))
    · -- ws_cap_words < 3 * total_words
      have hsmall : ws.length < 3 * (progBs.length / 8) := by
        have htw' : (modLen >>> (OfNat.ofNat 3 : Nat)).toNat = progBs.length / 8 := htw
        rw [hwsCap, htw'] at hc
        simp only [BitVec.reduceToNat] at hc
        omega
      exact hQ0 m (Or.inr ⟨hwh, hsmall⟩) hm
    · -- ws_cap_words ≥ 3 * total_words
      have hbig : 3 * (progBs.length / 8) ≤ ws.length := by
        have htw' : (modLen >>> (OfNat.ofNat 3 : Nat)).toNat = progBs.length / 8 := htw
        rw [hwsCap, htw'] at hc
        simp only [BitVec.reduceToNat] at hc
        omega
      refine wp_call_load_le8 hLoad progBs (array64 wsPtr ws ⋆ R) modPtr 0 rfl (by decide) hfit
        (by omega) (by framecalc using hm) fun w0 hw0v => ?_
      obtain ⟨hw0, -⟩ := valid_hdr_words hv
      have hnfv : (w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = m0.fns.length := by
        rw [bvsh32, hw0v, hw0]; dsimp only [lqb0Magic, u32Mod]; omega
      c0_hfast_nogrp_nobound
      -- Split `ws` into 3 disjoint contiguous slices: `wsOut`, `wsOffs`, `wsPm`
      let tw := progBs.length / 8
      have hnfLeTw : m0.fns.length + 2 ≤ tw := by
        obtain ⟨fn0, hfn0⟩ := getFn?_exists_of_lt hnfPos
        have := validModBytes_fn_code_le hv (getFn?_mem hfn0)
        omega
      let wsOut := ws.take (2 * tw)
      let wsTail := ws.drop (2 * tw)
      let wsOffs := wsTail.take m0.fns.length
      let wsPm := wsTail.drop m0.fns.length
      have hwsOutLen : wsOut.length = 2 * tw := by simp [wsOut]; omega
      have hwsOffsLen : wsOffs.length = m0.fns.length := by simp [wsOffs, wsTail]; omega
      have hwsPmLen : wsPm.length = ws.length - (2 * tw + m0.fns.length) := by
        simp [wsPm, wsTail]
      have hwsEq : ws = wsOut ++ (wsOffs ++ wsPm) := by
        simp only [wsOffs, wsPm, List.take_append_drop, wsOut, wsTail, List.take_append_drop]
      let pOffs : BitVec 64 := wsPtr + BitVec.ofNat 64 (8 * (2 * tw))
      let pPm : BitVec 64 := pOffs + BitVec.ofNat 64 (8 * m0.fns.length)
      have hpOffsEq : wsPtr + 2 * (modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat)) * 8 =
          pOffs := by
        dsimp only [pOffs]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, htw, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega
      have hpPmEq :
          wsPtr + 2 * (modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat)) * 8 +
            (w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)) * 8 = pPm := by
        rw [hpOffsEq]
        dsimp only [pPm]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, hnfv, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega
      have hsplit : array64 wsPtr ws =
          (array64 wsPtr wsOut ⋆ array64 pOffs wsOffs ⋆ array64 pPm wsPm) := by
        conv => lhs; rw [hwsEq]
        rw [array64_append, hwsOutLen, array64_append, hwsOffsLen, sep_assoc]
      rw [hsplit] at hm
      -- Call `sfi_build_fn_offs`
      refine ⟨fun r m1 => wp Γ Q X _ m1, X,
        hBuildOffs (modPtr, w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat),
          wsPtr + 2 * (modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat)) * 8, ()) m _ X
          ⟨progBs, m0, wsOffs, array64 wsPtr wsOut ⋆ array64 pPm wsPm ⋆ R,
            hv, hnfv, hwsOffsLen, by omega, by rw [hpOffsEq]; framecalc using hm,
            fun fnOffs' m1 hfnOffs' hm1 => ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      rw [hpOffsEq] at hm1
      -- Call `sfi_module_ok`
      refine ⟨fun r m2 => wp Γ Q X _ m2, X,
        hModOk (modPtr, wsPtr + 2 * (modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat)) * 8,
          w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat), ()) m1 _ X
          ⟨progBs, m0, fnOffs', array64 wsPtr wsOut ⋆ array64 pPm wsPm ⋆ R,
            hv, hfnOffs', hnfv, by rw [hfnOffs'.1]; omega, by rw [hpOffsEq]; exact hm1, ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      refine wp_join_group
        (fun _ m2 => ∃ ws', ws'.length = ws.length ∧ WsHolds ws' (emitMod progBs) ∧
          (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws' ⋆ R) m2)
        (fun J _ m2 hJ => ?_) (fun J hJ => ?_)
      · obtain ⟨ws', hlen', hholds', hm'⟩ := hJ
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        exact (hQok ws' m2 hlen' hholds' hm').2 hwh hbig
      · cases hmok : moduleOkBool m0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          c0_hfast_nogrp_nobound
        all_goals try (exfalso; revert hc; decide)
        · -- moduleOkBool m0 = false → call `sfi_wrap_mod`
          refine ⟨fun r m2 => wp Γ Q X _ m2, X,
            hWrapMod (modPtr,
              wsPtr + 2 * (modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat)) * 8,
              wsPtr + 2 * (modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat)) * 8 +
                (w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)) * 8,
              wsPtr, ()) m1 _ X
              ⟨progBs, m0, fnOffs', wsPm, wsOut, R, hv, hfnOffs',
                fun fn hfn => by have := validModBytes_fn_code_le hv hfn; omega,
                by omega, by rw [hfnOffs'.1]; omega, by omega, by omega,
                by rw [hpPmEq, hpOffsEq]; framecalc using hm1,
                fun pm' m2 hpm'Len hm2 => ?_⟩,
            fun _ _ h => h, fun _ _ _ _ h => h⟩
          rw [hpPmEq, hpOffsEq] at hm2
          c0_hfast_nogrp_nobound
          let words := encodeMod0Words (wrapMod0 m0)
          let wsOut' := words.map (BitVec.ofNat 64) ++ wsOut.drop words.length
          have hwordsLe : words.length ≤ 2 * tw := by
            have := encodeFnsWords_wrap_le m0.fns m0.fns
            simp only [words, encodeMod0Words, wrapMod0, List.length_cons] at hwl ⊢; omega
          have hwsOut'Len : wsOut'.length = 2 * tw := by simp [wsOut']; omega
          let ws' := wsOut' ++ (fnOffs' ++ pm')
          have hjoin : array64 wsPtr ws' =
              (array64 wsPtr wsOut' ⋆ array64 pOffs fnOffs' ⋆ array64 pPm pm') := by
            dsimp only [ws']
            rw [array64_append (xs := wsOut'), hwsOut'Len, array64_append (xs := fnOffs'),
              hfnOffs'.1, sep_assoc]
          have hmemFinal : (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws' ⋆ R) m2 := by
            rw [hjoin]; framecalc using hm2
          have hholds : WsHolds ws' (emitMod progBs) := by
            rw [emitMod_of_valid hv, hmok]
            simp only [Bool.false_eq_true, ↓reduceIte, WsHolds, ws', wsOut', words,
              List.append_assoc]
            exact ⟨wsOut.drop words.length ++ (fnOffs' ++ pm'), rfl⟩
          exact hJ () m2 ⟨ws', by simp [ws', hwsOut'Len, hfnOffs'.1, hpm'Len]; omega, hholds,
            hmemFinal⟩
        · -- moduleOkBool m0 = true → call `sfi_copy_mod`
          refine ⟨fun r m2 => wp Γ Q X _ m2, X,
            hCopyMod (modPtr, modLen >>> (OfNat.ofNat (OfNat.ofNat 3 : Nat) : Nat), wsPtr, ())
              m1 _ X
              ⟨progBs, m0, wsOut, array64 pOffs fnOffs' ⋆ array64 pPm wsPm ⋆ R,
                hv, htw, by omega, by omega, by framecalc using hm1, fun m2 hm2 => ?_⟩,
            fun _ _ h => h, fun _ _ _ _ h => h⟩
          c0_hfast_nogrp_nobound
          let words := encodeMod0Words m0
          let wsOut' := words.map (BitVec.ofNat 64) ++ wsOut.drop words.length
          have hwsOut'Len : wsOut'.length = 2 * tw := by simp [wsOut', words]; omega
          let ws' := wsOut' ++ (fnOffs' ++ wsPm)
          have hjoin : array64 wsPtr ws' =
              (array64 wsPtr wsOut' ⋆ array64 pOffs fnOffs' ⋆ array64 pPm wsPm) := by
            dsimp only [ws']
            rw [array64_append (xs := wsOut'), hwsOut'Len, array64_append (xs := fnOffs'),
              hfnOffs'.1, sep_assoc]
          have hmemFinal : (Eq (progBs.At modPtr) ⋆ array64 wsPtr ws' ⋆ R) m2 := by
            rw [hjoin]; framecalc using hm2
          have hholds : WsHolds ws' (emitMod progBs) := by
            rw [emitMod_of_valid hv, hmok]
            simp only [↓reduceIte, WsHolds, ws', wsOut', words, List.append_assoc]
            exact ⟨wsOut.drop words.length ++ (fnOffs' ++ wsPm), rfl⟩
          exact hJ () m2 ⟨ws', by simp [ws', hwsOut'Len, hfnOffs'.1]; omega, hholds, hmemFinal⟩
  · -- ∀ m0, ¬ ValidModBytes progBs m0 → trapMod0 fallback
    have hwh : wireHeaderOk progBs = false := by
      cases h : wireHeaderOk progBs
      · rfl
      · obtain ⟨m0, hv⟩ := (wireHeaderOk_iff_validModBytes hlenLt).mp h
        exact absurd hv (hnot m0)
    c0_hfast_nogrp_nobound
    all_goals try (exfalso; first | contradiction | (apply ‹¬ 0#64 = 0›; rfl))
    · have hsmall : ws.length < 4 := by bv_norm; omega
      exact hQ0 m (Or.inl ⟨hwh, hsmall⟩) hm
    · have hbig : 4 ≤ ws.length := by bv_norm; omega
      have hm0 : (array64 wsPtr ws ⋆ (Eq (progBs.At modPtr) ⋆ R)) m := by framecalc using hm
      refine wp_store_vm 0 (by simp) (by omega) hm0 fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm1 fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm 2 (by simp <;> decide) (by simp; omega) hm2 fun m3 hm3 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm 3 (by simp <;> decide) (by simp; omega) hm3 fun m4 hm4 => ?_
      c0_hfast_nogrp_nobound
      rw [list_set4 ws _ _ _ _ hbig] at hm4
      dsimp only [Arg.val] at hm4
      have hmem4 : (Eq (progBs.At modPtr) ⋆
          array64 wsPtr ((encodeMod0Words trapMod0).map (BitVec.ofNat 64) ++ ws.drop 4) ⋆
          R) m4 := by
        rw [trapMod0_words_bv]; framecalc using hm4
      have hholds : WsHolds ((encodeMod0Words trapMod0).map (BitVec.ofNat 64) ++ ws.drop 4)
          (emitMod progBs) := by
        rw [emitMod_of_not_valid hlenLt hnot]
        exact ⟨ws.drop 4, rfl⟩
      exact (hQok _ m4 (by simp [trapMod0_words_bv]; omega) hholds hmem4).1 hwh hbig

/-! ## 4. Closed `ModuleOk` & `<= std3` Axiom Hygiene Guards -/

theorem sfiWrapC0Specs_nodup : (sfiWrapC0Specs.map SpecEntry.name).Nodup := by decide

private theorem sfiWrapC0Env_has_of_mem {e : SpecEntry} (h : e ∈ sfiWrapC0Specs) :
    sfiWrapC0Env.Has e.name e.eff :=
  fun _ _ _ _ hs => Env.ofTable_of_mem h sfiWrapC0Specs_nodup hs

theorem sfiWrapC0Env_has_load_le : sfiWrapC0Env.Has "lqb0_load_le" lqb0LoadLeSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_mem_width : sfiWrapC0Env.Has "lqb0_mem_width" lqb0MemWidthSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"lqb0_mem_width", _, _, lqb0MemWidthSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_validate_mod : sfiWrapC0Env.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_build_fn_offs :
    sfiWrapC0Env.Has "sfi_build_fn_offs" sfiBuildFnOffsSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_build_fn_offs", _, _, sfiBuildFnOffsSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_instr_valid : sfiWrapC0Env.Has "sfi_instr_valid" sfiInstrValidSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_instr_valid", _, _, sfiInstrValidSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_guard_ok : sfiWrapC0Env.Has "sfi_guard_ok" sfiGuardOkSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_guard_ok", _, _, sfiGuardOkSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_jump_ok : sfiWrapC0Env.Has "sfi_jump_ok" sfiJumpOkSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_jump_ok", _, _, sfiJumpOkSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_module_ok : sfiWrapC0Env.Has "sfi_module_ok" sfiModuleOkSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_module_ok", _, _, sfiModuleOkSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_emit_len : sfiWrapC0Env.Has "sfi_emit_len" sfiEmitLenSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_emit_len", _, _, sfiEmitLenSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_build_pc_map : sfiWrapC0Env.Has "sfi_build_pc_map" sfiBuildPcMapSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_build_pc_map", _, _, sfiBuildPcMapSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_copy_mod : sfiWrapC0Env.Has "sfi_copy_mod" sfiCopyModSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_copy_mod", _, _, sfiCopyModSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_wrap_fn : sfiWrapC0Env.Has "sfi_wrap_fn" sfiWrapFnSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_wrap_fn", _, _, sfiWrapFnSpec, true⟩)
    (by simp [sfiWrapC0Specs])
theorem sfiWrapC0Env_has_wrap_mod : sfiWrapC0Env.Has "sfi_wrap_mod" sfiWrapModSpec :=
  sfiWrapC0Env_has_of_mem (e := ⟨"sfi_wrap_mod", _, _, sfiWrapModSpec, true⟩)
    (by simp [sfiWrapC0Specs])

theorem sfiWrapC0Mod_acyclic : sfiWrapC0_module.checkAcyclic = true := by t_kernel_rfl

/-- Closed architecture-free `ModuleOk` certificate for all 15 functions of `sfiWrapC0_module`
(reusing `CoreVM`'s 4 wire-helper WP proofs verbatim). -/
public theorem sfiWrapC0Mod_ok : LeanQbe.T.ModuleOk sfiWrapC0Env sfiWrapC0_module :=
  Env.ofTable_moduleOk sfiWrapC0Mod_acyclic
    ⟨ SfiWrapC0.lqb0_load_le_wf, SfiWrapC0.lqb0_store_le_wf, SfiWrapC0.lqb0_mem_width_wf,
      SfiWrapC0.lqb0_validate_mod_wf, sfi_build_fn_offs_wf, sfi_instr_valid_wf, sfi_guard_ok_wf,
      sfi_jump_ok_wf, sfi_module_ok_wf, sfi_emit_len_wf, sfi_build_pc_map_wf, sfi_copy_mod_wf,
      sfi_wrap_fn_wf, sfi_wrap_mod_wf, sfi_materialize_mod_wf, trivial ⟩
    ⟨ .of (CoreVM.lqb0_load_le_wp _),
      .of (CoreVM.lqb0_store_le_wp _),
      .of (CoreVM.lqb0_mem_width_wp _),
      .of (CoreVM.lqb0_validate_mod_wp _ sfiWrapC0Env_has_load_le),
      .of (sfi_build_fn_offs_wp _ sfiWrapC0Env_has_load_le),
      .of (sfi_instr_valid_wp _ sfiWrapC0Env_has_load_le),
      .of (sfi_guard_ok_wp _ sfiWrapC0Env_has_load_le sfiWrapC0Env_has_mem_width),
      .of (sfi_jump_ok_wp _ sfiWrapC0Env_has_load_le),
      .of (sfi_module_ok_wp _ sfiWrapC0Env_has_load_le sfiWrapC0Env_has_instr_valid
        sfiWrapC0Env_has_guard_ok sfiWrapC0Env_has_jump_ok),
      .of (sfi_emit_len_wp _ sfiWrapC0Env_has_instr_valid),
      .of (sfi_build_pc_map_wp _ sfiWrapC0Env_has_load_le sfiWrapC0Env_has_emit_len),
      .of (sfi_copy_mod_wp _ sfiWrapC0Env_has_load_le),
      .of (sfi_wrap_fn_wp _ sfiWrapC0Env_has_load_le sfiWrapC0Env_has_mem_width
        sfiWrapC0Env_has_instr_valid),
      .of (sfi_wrap_mod_wp _ sfiWrapC0Env_has_load_le sfiWrapC0Env_has_build_pc_map
        sfiWrapC0Env_has_wrap_fn),
      .of (sfi_materialize_mod_wp _ sfiWrapC0Env_has_load_le sfiWrapC0Env_has_validate_mod
        sfiWrapC0Env_has_build_fn_offs sfiWrapC0Env_has_module_ok sfiWrapC0Env_has_copy_mod
        sfiWrapC0Env_has_wrap_mod),
      trivial ⟩

/-- Single-pass `<= std3` audit bundle covering all headline `SfiWrapC0` theorems. -/
private theorem sfiWrapC0_std3_bundle : True :=
  let _ := @wireHeaderOk_iff_validModBytes
  let _ := @emitMod_jitModOk
  let _ := @emitMod_words_length
  let _ := @validModBytes_word_eq
  let _ := @sfi_materialize_mod_wp
  let _ := @sfiWrapC0Mod_ok
  True.intro

#assert_std3 sfiWrapC0_std3_bundle

end

end LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
