/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsVmBranches
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc

/-!
# `Bare.Vm.ProofsVmOpcs`: Opcode & Map-Step Branch Helpers for `bare_vm_exec` (`<= std3`)

Modular separation-logic branch lemmas (`set_option framecalc.check true`, `<= std3`, `0` sorry)
for the 7 remaining loop branches of `bare_vm_exec`:
* `vm_branch_ftag3_map_step` (`ftag = 3, fb ≠ 0`: key leaf + descriptor push + value push)
* `vm_branch_opc9_list_var` (`opListVar`)
* `vm_branch_opc10_list_fixed` (`opListFixed`)
* `vm_branch_opc11_map` (`opMap`)
* `vm_branch_opc12_union` (`opUnion`)
* `vm_branch_opc13_struct` (`opStruct`)
* `vm_branch_leaf` (all primitive/fixed/enum leaf opcodes)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

/-! ## 1. Common Address & `tmp4` Helpers (`<= std3`) -/

private theorem bv64_node_off_add (k : Nat) {tid n : Nat}
    (hk : k ≤ 8) (htid : tid < n) (hn : n < 2 ^ 32) :
    ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + BitVec.ofNat 64 k).toNat =
      24 + 16 * tid + k := by
  have htidNat : (BitVec.ofNat 64 tid).toNat = tid := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans htid hn) (by decide))]
  have h16lt : 16 * tid < 2 ^ 36 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_trans htid hn) (by decide)) (by decide)
  have hshl : (BitVec.ofNat 64 tid <<< (4 : Nat)).toNat = 16 * tid := by
    rw [BitVec.toNat_shiftLeft, htidNat, Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h16lt (by decide))
  have h24 : (24 + (BitVec.ofNat 64 tid <<< (4 : Nat))).toNat = 24 + 16 * tid := by
    rw [BitVec.toNat_add, hshl]; change (24 + 16 * tid) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h16lt 24) (by decide))
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide))]
  rw [BitVec.toNat_add, h24, hkNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left h16lt 24) 8) (by decide)))

private theorem bv64_node_off_add4 {tid n : Nat} (htid : tid < n) (hn : n < 2 ^ 32) :
    ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4).toNat = 24 + 16 * tid + 4 :=
  bv64_node_off_add 4 (by decide) htid hn

private theorem bv64_node_off_add8 {tid n : Nat} (htid : tid < n) (hn : n < 2 ^ 32) :
    ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 8).toNat = 24 + 16 * tid + 8 :=
  bv64_node_off_add 8 (by decide) htid hn

private theorem rom_node_off_le {r : BareRom} {tid k w : Nat} (htid : tid < r.nodes.size)
    (hkw : k + w ≤ 16) : 24 + 16 * tid + k + w ≤ (encodeRom r).data.toList.length := by
  rw [encodeRom_toList_length, Nat.add_assoc (24 + 16 * tid), Nat.add_assoc 24]
  have h1 : 16 * tid + (k + w) ≤ 16 * r.nodes.size :=
    Nat.le_trans (Nat.add_le_add_left hkw _) (Nat.mul_succ 16 tid ▸ Nat.mul_le_mul_left 16 htid)
  exact Nat.le_trans (Nat.add_le_add_left h1 24)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem rom_field_off_le {r : BareRom} {f : Nat} (hf : f < r.fields.size) :
    24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * f + 4 ≤ (encodeRom r).data.toList.length := by
  rw [encodeRom_toList_length, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_succ 4 f ▸ Nat.mul_le_mul_left 4 hf) _

private theorem rom_field_off_toNat {c : VmConst} {f : Nat} (hc : VmConstOk c)
    (hf : f < c.r.fields.size) :
    (c.fieldsBoff + (BitVec.ofNat 64 f <<< (2 : Nat))).toNat =
      24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * f := by
  have hF32 := (romWf_sizes_lt c.r hc.1).2.2.2.1
  have hfNat : (BitVec.ofNat 64 f).toNat = f := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hf hF32) (by decide))]
  have hshl : (BitVec.ofNat 64 f <<< (2 : Nat)).toNat = 4 * f := by
    rw [BitVec.toNat_shiftLeft, hfNat, Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_trans hf hF32) (by decide)) (by decide))
  rw [BitVec.toNat_add, hc.2.2.2.2.2.2.2.1, hshl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4)
    (rom_field_off_le hf)) (Nat.lt_trans hc.2.1 (by decide)))

private theorem bv64_ofNat_ne_max {n : Nat} (h : n < 2 ^ 60) :
    BitVec.ofNat 64 n ≠ 0xFFFFFFFFFFFFFFFF#64 := fun he => by
  have h1 := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))] at h1
  exact Nat.ne_of_lt (Nat.lt_trans h
    (by decide : 2 ^ 60 < (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat)) h1

private theorem bv64_ofNat_succ_sub1' (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h0 : BitVec.ofNat 64 1 + -(1 : BitVec 64) = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem stk_top_bounds {c : VmConst} {wsStk : List (BitVec 64)} {f : VmFrame}
    {rest : List VmFrame} (hc : VmConstOk c) (h3 : wsStk.length = 4 * c.stackCap)
    (hstk : StkEnc wsStk (f :: rest)) :
    ∀ k < 4, 4 * rest.length + k < wsStk.length ∧ 4 * rest.length + k < 2 ^ 60 := by
  intro k hk
  have hlen : 4 * (rest.length + 1) ≤ wsStk.length := hstk.1
  have hlt : 4 * rest.length + k < wsStk.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.mul_succ 4 rest.length ▸ hlen)
  have h60 : wsStk.length < 2 ^ 60 := by
    rw [h3]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (vmConst_stackCap_lt hc) (by decide))
      (by decide)
  exact ⟨hlt, Nat.lt_trans hlt h60⟩

private theorem stk_top0_bounds {c : VmConst} {wsStk : List (BitVec 64)} {f : VmFrame}
    {rest : List VmFrame} (hc : VmConstOk c) (h3 : wsStk.length = 4 * c.stackCap)
    (hstk : StkEnc wsStk (f :: rest)) :
    4 * rest.length < wsStk.length ∧ 4 * rest.length < 2 ^ 60 :=
  Nat.add_zero (4 * rest.length) ▸ stk_top_bounds hc h3 hstk 0 (by decide)

private theorem bv64_sub1_eq' {x : BitVec 64} {n : Nat} (h : x.toNat = n + 1) :
    (x - 1).toNat = n := by
  rw [bv64_sub1_toNat (h.symm ▸ Nat.succ_le_succ (Nat.zero_le _)), h]; exact Nat.add_sub_cancel n 1

private theorem bv64_add1_eq' {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hlt : n + 1 < 2 ^ 64) :
    (x + 1).toNat = n + 1 := by rw [bv64_add1_toNat (h.symm ▸ hlt), h]

private theorem load_tmp4_0 {p : BitVec 64} {a b c d : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [a, b, c, d] ⋆ R) m) :
    loadVal m i64 (p + 0 * 8) = some a := by
  have ha : p + BitVec.ofNat 64 (8 * 0) = p + 0 * 8 := rfl
  have hl := loadVal_array64 (a := p) (xs := [a, b, c, d]) (i := 0) (by simp) hm
  simpa [ha] using hl

private theorem load_tmp4_012 {p : BitVec 64} {a b c d : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [a, b, c, d] ⋆ R) m) :
    loadVal m i64 (p + 0 * 8) = some a ∧
    loadVal m i64 (p + 1 * 8) = some b ∧
    loadVal m i64 (p + 2 * 8) = some c := by
  have h0 := loadVal_array64 (a := p) (xs := [a, b, c, d]) (i := 0) (by simp) hm
  have h1 := loadVal_array64 (a := p) (xs := [a, b, c, d]) (i := 1) (by simp) hm
  have h2 := loadVal_array64 (a := p) (xs := [a, b, c, d]) (i := 2) (by simp) hm
  exact ⟨by simpa [show p + BitVec.ofNat 64 (8 * 0) = p + 0 * 8 from rfl] using h0,
         by simpa [show p + BitVec.ofNat 64 (8 * 1) = p + 1 * 8 from rfl] using h1,
         by simpa [show p + BitVec.ofNat 64 (8 * 2) = p + 2 * 8 from rfl] using h2⟩

private theorem tmp4_rejoin1 {p : BitVec 64} {a b c d : BitVec 64} :
    (array (t := i64) p [a] ⋆ array64 (p + 8) [b, c, d]) = array64 p [a, b, c, d] := by
  have h := array64_append p [a] [b, c, d]
  simpa [array64_eq_array] using h.symm

private theorem tmp4_rejoin3 {p : BitVec 64} {a b c d : BitVec 64} :
    (array (t := i64) p [a, b, c] ⋆ array64 (p + 24) [d]) = array64 p [a, b, c, d] := by
  have h := array64_append p [a, b, c] [d]
  simpa [array64_eq_array] using h.symm

private theorem vm_emit_noemit {c : VmConst}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {fs fs' : List VmFrame} {ks ks' : List (Nat × Nat)}
    {emitted : List TapeNode} {tn : TapeNode} {fuel w : Nat}
    {pos sp' pos' ktop' twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks fs)
    (hw : stackWeight c.B c.r fs = w) (hfuel : w < fuel) (hne : fs ≠ [])
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks fs).map fun (ep, r') => (ep, emitted ++ r'))
    (hstep : vmStep c.r (toBA c.wbs) pos.toNat ks fs = some (pos'.toNat, ks', fs', some tn))
    (hsp' : sp'.toNat = fs'.length) (hktop' : ktop'.toNat = ks'.length)
    (hstk' : StkEnc wsStk fs') (hks' : pairsSlice wsKdescs 0 ks'.length = ks')
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hem0 : c.emitTapeVal = 0) :
    J (sp', pos', ktop', twpos, tnodes, ()) m := by
  unfold VmConst.B at hw
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst (hw ▸ hfuel) hne
    hrun hstep
  have hEmit' : VmEmitInv c wsTape twpos tnodes (emitted ++ [tn]) := by
    unfold VmEmitInv at hEmit ⊢
    have hneg : ¬ (c.emitTapeVal ≠ 0) := fun h => h hem0
    simp only [eq_false hneg, ↓reduceIte] at hEmit ⊢; exact hEmit
  exact ih _ (hw ▸ hlt) _ m
    ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, fs', ks', emitted ++ [tn], fuel - 1,
     hh, hst', hsp', hktop', hstk', hks', rfl, hf', hrun', hEmit'⟩

private theorem vm_emit_both {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {fs fs' : List VmFrame} {ks ks' : List (Nat × Nat)}
    {emitted : List TapeNode} {tn : TapeNode} {fuel w : Nat}
    {pos sp' pos' ktop' twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks fs)
    (hw : stackWeight c.B c.r fs = w) (hfuel : w < fuel) (hne : fs ≠ [])
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks fs).map fun (ep, r') => (ep, emitted ++ r'))
    (hstep : vmStep c.r (toBA c.wbs) pos.toNat ks fs = some (pos'.toNat, ks', fs', some tn))
    (hsp' : sp'.toNat = fs'.length) (hktop' : ktop'.toNat = ks'.length)
    (hstk' : StkEnc wsStk fs') (hks' : pairsSlice wsKdescs 0 ks'.length = ks')
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m') :
    (∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
      (∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
        (res ≠ 0xFFFFFFFFFFFFFFFF#64 → J (sp', pos', ktop', res, tnodes + 1, ()) m')) →
        wp Γ Q X (kEmit (res, ())) m') →
      c.emitTapeVal ≠ 0 →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
        (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
          Arg.var tn.kind.toBitVec, Arg.var tn.a.toBitVec, Arg.var tn.b.toBitVec, ()) kEmit) m) ∧
    (c.emitTapeVal = 0 → J (sp', pos', ktop', twpos, tnodes, ()) m) :=
  ⟨fun _ hkEmit => (vm_emit_from_loop hET hc hRF hh hst hw hfuel hne hrun hstep hsp' hktop' hstk'
      hks' hEmit ih (Jemit := fun xs m' => J (sp', pos', ktop', xs.1, xs.2.1, ()) m')
      (fun _ _ _ h => h) hkEmit).1,
   vm_emit_noemit hc hh hst hw hfuel hne hrun hstep hsp' hktop' hstk' hks' hEmit ih⟩

/-! ## 2. `ftag == 3, fb ≠ 0`: Map Key/Value Step (`vm_branch_ftag3_map_step`) -/

public theorem vm_branch_ftag3_map_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {mtid foff k kbase : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kRd1 : Tup Val [i64] → Expr Val Cont [i64]}
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hEL : Γ.Has "bare_eval_leaf" evalLeafSpec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.map mtid foff (k + 1) kbase :: rest))
    (hsp : sp.toNat = rest.length + 1) (htop : top.toNat = 4 * rest.length)
    (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.map mtid foff (k + 1) kbase :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.map mtid foff (k + 1) kbase :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.map mtid foff (k + 1) kbase :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkRd1 : ∀ ktid,
      (∀ kRd2 : Tup Val [i64] → Expr Val Cont [i64],
        (∀ vtid,
          (∀ kLeaf : Tup Val [i64] → Expr Val Cont [i64],
            (∀ kend m1,
              ((kend = 0xFFFFFFFFFFFFFFFF#64 → Q (kend, ()) m1) ∧
               (kend ≠ 0xFFFFFFFFFFFFFFFF#64 →
                storeOk m1 i64 (c.kdescs + (ktop + ktop) * 8) ∧
                let mk1 := storeMem m1 i64 (c.kdescs + (ktop + ktop) * 8) pos
                storeOk mk1 i64 (c.kdescs + (ktop + ktop + 1) * 8) ∧
                let mk2 := storeMem mk1 i64 (c.kdescs + (ktop + ktop + 1) * 8) (kend - pos)
                storeOk mk2 i64 (c.stk + (top + 2) * 8) ∧
                let ms1 := storeMem mk2 i64 (c.stk + (top + 2) * 8) (BitVec.ofNat 64 (k + 1) - 1)
                let nt := sp <<< (2 : Nat)
                storeOk ms1 i64 (c.stk + nt * 8) ∧
                let ms2 := storeMem ms1 i64 (c.stk + nt * 8) 0
                storeOk ms2 i64 (c.stk + (nt + 1) * 8) ∧
                let ms3 := storeMem ms2 i64 (c.stk + (nt + 1) * 8) vtid
                storeOk ms3 i64 (c.stk + (nt + 2) * 8) ∧
                let ms4 := storeMem ms3 i64 (c.stk + (nt + 2) * 8) 0
                storeOk ms4 i64 (c.stk + (nt + 3) * 8) ∧
                let ms5 := storeMem ms4 i64 (c.stk + (nt + 3) * 8) 0
                (∃ t0 t1 t2,
                  loadVal ms5 i64 (c.tmp4 + 0 * 8) = some t0 ∧
                  loadVal ms5 i64 (c.tmp4 + 1 * 8) = some t1 ∧
                  loadVal ms5 i64 (c.tmp4 + 2 * 8) = some t2 ∧
                  ∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
                    (∀ res m',
                      ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
                       (res ≠ 0xFFFFFFFFFFFFFFFF#64 →
                        J (sp + 1, kend, ktop + 1, res, tnodes + 1, ()) m')) →
                      wp Γ Q X (kEmit (res, ())) m') →
                    c.emitTapeVal ≠ 0 →
                    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                      "bare_emit_tape"
                      (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
                        Arg.var t0, Arg.var t1, Arg.var t2, ()) kEmit) ms5) ∧
                (c.emitTapeVal = 0 → J (sp + 1, kend, ktop + 1, twpos, tnodes, ()) ms5))) →
              wp Γ Q X (kLeaf (kend, ())) m1) →
            wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
              "bare_eval_leaf"
              (Arg.var c.rom, Arg.var ktid, Arg.var c.wire, Arg.var pos, Arg.var c.wireLen,
                Arg.var c.tmp4, ()) kLeaf) m) →
          wp Γ Q X (kRd2 (vtid, ())) m) →
        wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
          (Arg.var c.rom, Arg.var (c.fieldsBoff + ((BitVec.ofNat 64 foff + 1) <<< (2 : Nat))), ())
          kRd2) m) →
      wp Γ Q X (kRd1 (ktid, ())) m) :
    let fa := BitVec.ofNat 64 foff
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
      (Arg.var c.rom, Arg.var (c.fieldsBoff + (fa <<< (2 : Nat))), ()) kRd1) m := by
  unfold VmConst.B at hw; have hfitW := vmConst_fitW hc
  have hN32 : c.r.nodes.size < 2 ^ 32 := (romWf_sizes_lt c.r hc.1).2.1
  have hscLt := vmConst_stackCap_lt hc
  rcases (hst.2.2.2.2.2 (.map mtid foff (k + 1) kbase) List.mem_cons_self).1 with
    ⟨hmtid, hopcM, hfoEq, _⟩
  obtain ⟨hfoBd0, hktLt0, hvtLt0⟩ := romWf_map_fields hc.1 hmtid rfl hopcM
  have hfoBd : foff + 2 ≤ c.r.fields.size := hfoEq ▸ hfoBd0
  have hfo1Lt : foff + 1 < c.r.fields.size := Nat.lt_of_succ_le hfoBd
  have hfo0Lt : foff < c.r.fields.size := Nat.lt_of_succ_lt hfo1Lt
  have hktLt : (c.r.fields[foff]'hfo0Lt).toNat < mtid := by
    have h1 : c.r.fields[foff]'hfo0Lt = c.r.fields[(c.r.nodes[mtid]'hmtid).a.toNat]'
        (Nat.lt_of_succ_lt (Nat.lt_of_succ_le hfoBd0)) := by congr 1; exact hfoEq.symm
    rw [h1]; exact hktLt0
  have hvtLt : (c.r.fields[foff + 1]'hfo1Lt).toNat < mtid := by
    have h1 : c.r.fields[foff + 1]'hfo1Lt =
        c.r.fields[(c.r.nodes[mtid]'hmtid).a.toNat + 1]'(Nat.lt_of_succ_le hfoBd0) := by
      congr 1; exact congrArg (· + 1) hfoEq.symm
    rw [h1]; exact hvtLt0
  have hktLtN0 : (c.r.fields[foff]'hfo0Lt).toNat < c.r.nodes.size := Nat.lt_trans hktLt hmtid
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  have hoff1 : (c.fieldsBoff + ((BitVec.ofNat 64 foff + 1) <<< (2 : Nat))).toNat =
      24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * (foff + 1) := by
    have hfa : BitVec.ofNat 64 foff + 1 = BitVec.ofNat 64 (foff + 1) :=
      (BitVec.ofNat_add foff 1).symm
    rw [hfa]; exact rom_field_off_toNat hc hfo1Lt
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    (fperm% hm) (rom_field_off_toNat hc hfo0Lt) (rom_field_off_le hfo0Lt) hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_field_u32 c.r hfo0Lt) ?_
  refine hkRd1 _ fun kRd2 hkRd2 => ?_
  refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    (fperm% hm) hoff1 (rom_field_off_le hfo1Lt) hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_field_u32 c.r hfo1Lt) ?_
  refine hkRd2 _ fun kLeaf hkLeaf => ?_
  obtain ⟨t0, t1, t2, t3, rfl, htsp⟩ := tmp4_split3 (p := c.tmp4) h2
  have hmL : (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
      array (t := i64) c.tmp4 [t0, t1, t2] ⋆
      (array64 (c.tmp4 + 24) [t3] ⋆ array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆
        array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)) m := by rw [htsp] at hm; fperm hm
  have hktNat : (BitVec.ofNat 64 (c.r.fields[foff]'hfo0Lt).toNat).toNat =
      (c.r.fields[foff]'hfo0Lt).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hktLtN0 hN32) (by decide))]
  have hktLtN : (BitVec.ofNat 64 (c.r.fields[foff]'hfo0Lt).toNat).toNat < c.r.nodes.size :=
    hktNat.symm ▸ hktLtN0
  have hposLe : pos.toNat ≤ c.wbs.length := by have := hst.1; rw [toBA_size] at this; exact this
  refine call_eval_leaf hEL hmL hc.1
    (by change (encodeRom c.r).data.toList.length < 2 ^ 60; exact hfitRL)
    hc.2.2.1 hposLe hfitW hktLtN ?_
  have hndEq : c.r.nodes[(BitVec.ofNat 64 (c.r.fields[foff]'hfo0Lt).toNat).toNat]'hktLtN =
      c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat]'hktLtN0 := by simp only [hktNat]
  rw [hndEq]
  cases hleaf : vmEvalLeaf c.r (c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat]'hktLtN0)
      (toBA c.wbs) pos.toNat with
  | none =>
    intro t0' t1' t2' m1 hm1
    refine hkLeaf _ m1 ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hm1' : VmHeap c wsTape [t0', t1', t2', t3] wsStk wsKdescs wsStmp m1 :=
      ⟨h1, rfl, h3, h4, h5, by rw [← tmp4_rejoin3]; fperm hm1⟩
    have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks
        (.map mtid foff (k + 1) kbase :: rest) = none := by
      unfold vmStep; simp only [hfo1Lt, ↓reduceDIte, hktLtN0, hleaf]
    exact vmHeap_fail_none hc hRF hm1' (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel)
      (List.cons_ne_nil _ _) hrun hstepN
  | some p =>
    rcases p with ⟨kend, ktn⟩
    intro m1 hm1
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks
        (.map mtid foff (k + 1) kbase :: rest) =
        some (kend, ks ++ [(pos.toNat, kend - pos.toNat)],
          .val (c.r.fields[foff + 1]'hfo1Lt).toNat :: .map mtid foff k kbase :: rest,
          some ktn) := by unfold vmStep; simp only [hfo1Lt, ↓reduceDIte, hktLtN0, hleaf]
    obtain ⟨hst', hlt', hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (hw ▸ hfuel)
      (List.cons_ne_nil _ _) hrun hstep
    have hkendLe : kend ≤ c.wbs.length := by have := hst'.1; rw [toBA_size] at this; exact this
    have hksLt : ks.length + 1 ≤ kend := by have := hst'.2.1; simp at this; exact this
    have hposLeK : pos.toNat ≤ kend := by
      obtain ⟨ty, hty, _, _, _⟩ := romToResolvedTy?_wf hc.1 (c.r.fields[foff]'hfo0Lt).toNat hktLtN0
      have hnonC : c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat].opc ≠ opOpt ∧
          c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat].opc ≠ opListVar ∧
          c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat].opc ≠ opListFixed ∧
          c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat].opc ≠ opMap ∧
          c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat].opc ≠ opUnion ∧
          c.r.nodes[(c.r.fields[foff]'hfo0Lt).toNat].opc ≠ opStruct := by
        unfold vmEvalLeaf at hleaf
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          simp [h, opUint, opInt, opFixed, opBool, opVoid, opStr, opDataVar, opEnum,
            opOpt, opListVar, opListFixed, opMap, opUnion, opStruct] at hleaf
      exact ((vmEvalLeaf_refines_decodeAt hc.1 hktLtN0 hty hnonC (toBA c.wbs)
        (by rw [toBA_size]; exact Nat.lt_trans hfitW (by decide)) pos.toNat).1 kend ktn hleaf).1
    have hkendLt60 : kend < 2 ^ 60 := Nat.lt_of_le_of_lt hkendLe hfitW
    have hkendNat : (BitVec.ofNat 64 kend).toNat = kend := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hkendLt60 (by decide))]
    refine hkLeaf _ m1 ⟨fun h => absurd h (bv64_ofNat_ne_max hkendLt60), fun _ => ?_⟩
    have hmKd0 : (array64 c.kdescs wsKdescs ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.tmp4 [ktn.kind.toBitVec, ktn.a.toBitVec,
            ktn.b.toBitVec, t3] ⋆ array64 c.stk wsStk ⋆ array64 c.stmp wsStmp ⋆
          array64 c.tail c.wsTail ⋆ c.R)) m1 := by rw [← tmp4_rejoin3]; fperm hm1
    have hksW : ks.length < c.wbs.length := Nat.lt_of_lt_of_le hksLt hkendLe
    have h2ks1 : 2 * ks.length + 1 < wsKdescs.length := by
      rw [h4]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
        (Nat.mul_succ 2 ks.length ▸ Nat.mul_le_mul_left 2 hksW)
    obtain ⟨hk0, hmk1⟩ := store_array64 pos (i := 2 * ks.length) (Nat.lt_of_succ_lt h2ks1) hmKd0
    have hak0 : c.kdescs + BitVec.ofNat 64 (8 * (2 * ks.length)) =
        c.kdescs + (ktop + ktop) * 8 := by rw [bv64_mul8_double_vm, hktop]
    rw [hak0] at hk0 hmk1
    have hdiffNat : (BitVec.ofNat 64 kend - pos).toNat = kend - pos.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hkendNat]; exact hposLeK), hkendNat]
    obtain ⟨hk1, hmk2⟩ := store_array64 (BitVec.ofNat 64 kend - pos) (i := 2 * ks.length + 1)
      (by rw [List.length_set]; exact h2ks1) hmk1
    have hak1 : c.kdescs + BitVec.ofNat 64 (8 * (2 * ks.length + 1)) =
        c.kdescs + (ktop + ktop + 1) * 8 := by rw [bv64_mul8_double_add1_vm, hktop]
    rw [hak1] at hk1 hmk2
    let wsKdescs' := (wsKdescs.set (2 * ks.length) pos).set (2 * ks.length + 1)
      (BitVec.ofNat 64 kend - pos)
    have hks' : pairsSlice wsKdescs' 0 (ks.length + 1) = ks ++ [(pos.toNat, kend - pos.toNat)] := by
      simpa [wsKdescs', hdiffNat] using
        pairsSlice_push_key (p0 := pos) (len0 := BitVec.ofNat 64 kend - pos) h2ks1 hks
    have hlenBound' : rest.length + 2 ≤ c.stackCap := by
      have hs := stackDepthOk_length_le _ hst'.2.2.2.1 (fun f hf => (hst'.2.2.2.2.2 f hf).2)
      simp only [List.length_cons] at hs; rw [hc.2.2.2.2.2.1]; exact hs
    have htop2 := stk_top_bounds hc h3 hstk 2 (by decide)
    obtain ⟨hs1, hms1⟩ := stk_store_at (idx := 4 * rest.length) (k := 2)
      (v := BitVec.ofNat 64 (k + 1) - 1) htop htop2.1 htop2.2 (fperm% hmk2)
    have hspLt30 : sp.toNat < 2 ^ 30 :=
      Nat.lt_of_le_of_lt (hsp.symm ▸ Nat.le_of_succ_le hlenBound') hscLt
    have hntNat : (sp <<< (2 : Nat)).toNat = 4 * (rest.length + 1) := by
      rw [bv64_shl2_toNat hspLt30, hsp]
    have hnt3Lt : 4 * (rest.length + 1) + 3 < 4 * c.stackCap :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
        (Nat.mul_succ 4 (rest.length + 1) ▸ Nat.mul_le_mul_left 4 hlenBound')
    have hntLt32 : 4 * (rest.length + 1) < 2 ^ 32 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hnt3Lt)
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hscLt (by decide)) (by decide))
    obtain ⟨hn0, hn1, hn2, hn3, hlenStk', hms5⟩ := array64_store4_at
      (top := sp <<< (2 : Nat)) (v0 := 0#64)
      (v1 := BitVec.ofNat 64 (c.r.fields[foff + 1]'hfo1Lt).toNat) (v2 := 0#64) (v3 := 0#64)
      (by rw [List.length_set, h3, hntNat]; exact hnt3Lt) (hntNat.symm ▸ hntLt32) hms1
    refine ⟨hk0, hk1, hs1, hn0, hn1, hn2, hn3, ?_⟩
    have hstk1 : StkEnc (wsStk.set (4 * rest.length + 2) (BitVec.ofNat 64 (k + 1) - 1))
        (.map mtid foff k kbase :: rest) := by
      rw [bv64_ofNat_succ_sub1']
      exact stkEnc_set_top_field2 (f' := .map mtid foff k kbase) hstk rfl rfl rfl
    have hstk2 := stkEnc_set4 hstk1 (f := .val (c.r.fields[foff + 1]'hfo1Lt).toNat)
      (by simp only [List.length_set, List.length_cons, h3]; exact Nat.mul_le_mul_left 4 hlenBound')
    simp only [List.length_cons, frameWords] at hstk2; rw [← hntNat] at hstk2
    have hsp' := bv64_add1_eq' hsp (Nat.lt_trans (Nat.lt_of_le_of_lt hlenBound' hscLt) (by decide))
    have hktop' := bv64_add1_eq' hktop
      (Nat.lt_trans (Nat.lt_of_le_of_lt hksLt hkendLt60) (by decide))
    let wsStk' :=
      (((((wsStk.set (4 * rest.length + 2) (BitVec.ofNat 64 (k + 1) - 1)).set
          (sp <<< (2 : Nat)).toNat 0#64).set
        ((sp <<< (2 : Nat)).toNat + 1)
        (BitVec.ofNat 64 (c.r.fields[foff + 1]'hfo1Lt).toNat)).set
        ((sp <<< (2 : Nat)).toNat + 2) 0#64).set ((sp <<< (2 : Nat)).toNat + 3) 0#64)
    let ms5 := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m1
      i64 (c.kdescs + (ktop + ktop) * 8) pos)
      i64 (c.kdescs + (ktop + ktop + 1) * 8) (BitVec.ofNat 64 kend - pos))
      i64 (c.stk + (top + 2) * 8) (BitVec.ofNat 64 (k + 1) - 1))
      i64 (c.stk + (sp <<< (2 : Nat)) * 8) 0)
      i64 (c.stk + ((sp <<< (2 : Nat)) + 1) * 8)
        (BitVec.ofNat 64 (c.r.fields[foff + 1]'hfo1Lt).toNat))
      i64 (c.stk + ((sp <<< (2 : Nat)) + 2) * 8) 0)
      i64 (c.stk + ((sp <<< (2 : Nat)) + 3) * 8) 0
    have hEmitRes := vm_emit_both (X := X)
      (wsTmp4 := [ktn.kind.toBitVec, ktn.a.toBitVec, ktn.b.toBitVec, t3])
      (wsStk := wsStk') (wsKdescs := wsKdescs')
      (sp' := sp + 1) (pos' := BitVec.ofNat 64 kend) (ktop' := ktop + 1) (m := ms5)
      hET hc hRF
      ⟨h1, rfl, by dsimp only [wsStk']; rw [hlenStk', List.length_set, h3],
        by simp [wsKdescs', h4], h5, by dsimp only [wsStk', ms5]; fperm hms5⟩
      hst (by unfold VmConst.B; exact hw) hfuel
      (List.cons_ne_nil _ _) hrun (by rw [hkendNat]; exact hstep)
      (by simp only [List.length_cons]; exact hsp')
      (by simp only [List.length_append, List.length_singleton]; exact hktop')
      hstk2 (by simpa using hks') hEmit ih
    have hmTmp : (array64 c.tmp4 [ktn.kind.toBitVec, ktn.a.toBitVec, ktn.b.toBitVec, t3] ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.stk wsStk' ⋆ array64 c.kdescs wsKdescs' ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) ms5 := by
      dsimp only [wsStk', ms5]; fperm hms5
    obtain ⟨hl0, hl1, hl2⟩ := load_tmp4_012 hmTmp
    exact ⟨⟨ktn.kind.toBitVec, ktn.a.toBitVec, ktn.b.toBitVec, hl0, hl1, hl2, hEmitRes.1⟩,
      hEmitRes.2⟩

/-! ## 4. `opc == 9, 10, 11`: `opListVar`, `opListFixed`, `opMap` -/

public theorem vm_branch_opc9_list_var {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kRU : Tup Val [i64] → Expr Val Cont [i64]}
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (htop : top.toNat = 4 * rest.length)
    (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size)
    (hopc : (c.r.nodes[tid]'htid).opc = opListVar)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkRU : ∀ ip m1,
      ((ip = 0xFFFFFFFFFFFFFFFF#64 → Q (ip, ()) m1) ∧
       (ip ≠ 0xFFFFFFFFFFFFFFFF#64 →
        ∃ cnt : Val i64, loadVal m1 i64 (c.tmp4 + 0 * 8) = some cnt ∧
          ((c.wireLen - ip).toNat < cnt.toNat → Q (0xFFFFFFFFFFFFFFFF#64, ()) m1) ∧
          (cnt.toNat ≤ (c.wireLen - ip).toNat →
            storeOk m1 i64 (c.stk + top * 8) ∧
            let m2 := storeMem m1 i64 (c.stk + top * 8) 1
            ∀ kRd : Tup Val [i64] → Expr Val Cont [i64],
              (∀ elemTid,
                (storeOk m2 i64 (c.stk + (top + 1) * 8) ∧
                 let m3 := storeMem m2 i64 (c.stk + (top + 1) * 8) elemTid
                 storeOk m3 i64 (c.stk + (top + 2) * 8) ∧
                 let m4 := storeMem m3 i64 (c.stk + (top + 2) * 8) cnt
                 storeOk m4 i64 (c.stk + (top + 3) * 8) ∧
                 let m5 := storeMem m4 i64 (c.stk + (top + 3) * 8) 0
                 (∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
                   (∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
                     (res ≠ 0xFFFFFFFFFFFFFFFF#64 →
                      J (sp, ip, ktop, res, tnodes + 1, ()) m')) →
                     wp Γ Q X (kEmit (res, ())) m') →
                   c.emitTapeVal ≠ 0 →
                   wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                     "bare_emit_tape"
                     (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
                       Arg.var (10#64), Arg.var (0#64), Arg.var cnt, ()) kEmit) m5) ∧
                 (c.emitTapeVal = 0 → J (sp, ip, ktop, twpos, tnodes, ()) m5)) →
                wp Γ Q X (kRd (elemTid, ())) m2) →
              wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
                (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4), ())
                kRd) m2))) →
      wp Γ Q X (kRU (ip, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var c.wire, Arg.var pos, Arg.var c.wireLen, Arg.var c.tmp4, ()) kRU) m := by
  have hfitW := vmConst_fitW hc; have hN32 := (romWf_sizes_lt c.r hc.1).2.1
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have htop0 := stk_top0_bounds hc h3 hstk; have htopB := stk_top_bounds hc h3 hstk
  obtain ⟨t0, t1, t2, t3, rfl, htsp⟩ := tmp4_split1 (p := c.tmp4) h2
  have hmU : (bytes c.wire c.wbs ⋆ array (t := i64) c.tmp4 [t0] ⋆
      (array64 (c.tmp4 + 8) [t1, t2, t3] ⋆ bytes c.rom (encodeRom c.r).data.toList ⋆
        array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
        array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by rw [htsp] at hm; fperm hm
  refine call_read_uint hRU hmU hc.2.2.1 hfitW ?_
  cases hdu : decodeUintAt (toBA c.wbs) pos.toNat with
  | none =>
    refine hkRU _ m ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
      unfold vmStep
      simp only [htid, ↓reduceDIte, hopc, show (opListVar == opOpt) = false by decide,
        Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hdu]
    exact vmHeap_fail_none hc hRF ⟨h1, rfl, h3, h4, h5, hm⟩
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) (List.cons_ne_nil _ _) hrun hstepN
  | some p =>
    rcases p with ⟨cnt, ip⟩
    have hipLe : ip ≤ c.wbs.length := by
      have := (encodeUint_of_decodeUintAt hdu).2.1; rw [toBA_size] at this; exact this
    have hipLt60 : ip < 2 ^ 60 := Nat.lt_of_le_of_lt hipLe hfitW
    have hipNat : (BitVec.ofNat 64 ip).toNat = ip := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hipLt60 (by decide))]
    intro m1 hm1
    have hmTmp : (array64 c.tmp4 [cnt.toBitVec, t1, t2, t3] ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m1 := by
      rw [← tmp4_rejoin1]; fperm hm1
    have hremNat : (c.wireLen - BitVec.ofNat 64 ip).toNat = c.wbs.length - ip := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc.2.2.1, hipNat]; exact hipLe),
        hc.2.2.1, hipNat]
    refine hkRU _ m1 ⟨fun h => absurd h (bv64_ofNat_ne_max hipLt60), fun _ =>
      ⟨cnt.toBitVec, load_tmp4_0 hmTmp, fun hgt => ?_, fun hle => ?_⟩⟩
    · have hgt' : ¬ cnt.toNat ≤ (toBA c.wbs).size - ip := by
        rw [toBA_size]; rw [hremNat] at hgt; simp only [UInt64.toNat_toBitVec] at hgt
        exact Nat.not_le_of_gt hgt
      have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
        unfold vmStep
        simp only [htid, ↓reduceDIte, hopc, show (opListVar == opOpt) = false by decide,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hdu, hgt']
      exact vmHeap_fail_none hc hRF ⟨h1, rfl, h3, h4, h5, fperm% hmTmp⟩
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) (List.cons_ne_nil _ _) hrun hstepN
    · have hle' : cnt.toNat ≤ (toBA c.wbs).size - ip := by
        rw [toBA_size]; rw [hremNat] at hle; simp only [UInt64.toNat_toBitVec] at hle; exact hle
      obtain ⟨hs0, hms0⟩ := stk_store0 (idx := 4 * rest.length) (v := 1#64)
        htop htop0.1 htop0.2 (fperm% hmTmp)
      refine ⟨hs0, fun kRd hkRd => ?_⟩
      refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
          array64 c.tmp4 [cnt.toBitVec, t1, t2, t3] ⋆
          array64 c.stk (wsStk.set (4 * rest.length) 1#64) ⋆
          array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
          array64 c.tail c.wsTail ⋆ c.R)
        (fperm% hms0) (bv64_node_off_add4 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
        (by rw [toBA_encodeRom]; exact encodeRom_node_a c.r htid) (hkRd _ ?_)
      obtain ⟨hs1, hms1⟩ := stk_store_at (idx := 4 * rest.length) (k := 1)
        (v := BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat) htop
        (by rw [List.length_set]; exact (htopB 1 (by decide)).1) (htopB 1 (by decide)).2 hms0
      obtain ⟨hs2, hms2⟩ := stk_store_at (idx := 4 * rest.length) (k := 2)
        (v := cnt.toBitVec) htop
        (by simp only [List.length_set]; exact (htopB 2 (by decide)).1) (htopB 2 (by decide)).2 hms1
      obtain ⟨hs3, hms3⟩ := stk_store_at (idx := 4 * rest.length) (k := 3)
        (v := 0#64) htop
        (by simp only [List.length_set]; exact (htopB 3 (by decide)).1) (htopB 3 (by decide)).2 hms2
      refine ⟨hs1, hs2, hs3, ?_⟩
      have hcntEq : cnt.toBitVec = BitVec.ofNat 64 cnt.toNat :=
        BitVec.eq_of_toNat_eq (by simp [UInt64.toNat_toBitVec])
      have hstk' : StkEnc
          ((((wsStk.set (4 * rest.length) 1#64).set (4 * rest.length + 1)
              (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat)).set
            (4 * rest.length + 2) cnt.toBitVec).set (4 * rest.length + 3) 0#64)
          (.list (c.r.nodes[tid]'htid).a.toNat cnt.toNat :: rest) := by
        rw [hcntEq]
        exact stkEnc_replace_top (f' := .list (c.r.nodes[tid]'htid).a.toNat cnt.toNat) hstk
      have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
          some ((BitVec.ofNat 64 ip).toNat, ks,
            .list (c.r.nodes[tid]'htid).a.toNat cnt.toNat :: rest,
            some ⟨tapeKindListVar, 0, cnt⟩) := by
        unfold vmStep
        simp only [htid, ↓reduceDIte, hopc, show (opListVar == opOpt) = false by decide,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hdu, hle', hipNat]
      exact vm_emit_both hET hc hRF
        ⟨h1, rfl, by simp only [List.length_set, h3], h4, h5, fperm% hms3⟩
        hst hw hfuel (List.cons_ne_nil _ _) hrun hstep hsp hktop hstk' hks hEmit ih

public theorem vm_branch_opc10_list_fixed {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kRd64 : Tup Val [i64] → Expr Val Cont [i64]}
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (htop : top.toNat = 4 * rest.length)
    (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size)
    (hopc : (c.r.nodes[tid]'htid).opc = opListFixed)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkRd64 : ∀ cnt,
      (((c.wireLen - pos).toNat < cnt.toNat → Q (0xFFFFFFFFFFFFFFFF#64, ()) m) ∧
       (cnt.toNat ≤ (c.wireLen - pos).toNat →
        storeOk m i64 (c.stk + top * 8) ∧
        let m1 := storeMem m i64 (c.stk + top * 8) 1
        ∀ kRd32 : Tup Val [i64] → Expr Val Cont [i64],
          (∀ elemTid,
            (storeOk m1 i64 (c.stk + (top + 1) * 8) ∧
             let m2 := storeMem m1 i64 (c.stk + (top + 1) * 8) elemTid
             storeOk m2 i64 (c.stk + (top + 2) * 8) ∧
             let m3 := storeMem m2 i64 (c.stk + (top + 2) * 8) cnt
             storeOk m3 i64 (c.stk + (top + 3) * 8) ∧
             let m4 := storeMem m3 i64 (c.stk + (top + 3) * 8) 0
             (∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
               (∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
                 (res ≠ 0xFFFFFFFFFFFFFFFF#64 →
                  J (sp, pos, ktop, res, tnodes + 1, ()) m')) →
                 wp Γ Q X (kEmit (res, ())) m') →
               c.emitTapeVal ≠ 0 →
               wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                 "bare_emit_tape"
                 (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
                   Arg.var (11#64), Arg.var (0#64), Arg.var cnt, ()) kEmit) m4) ∧
             (c.emitTapeVal = 0 → J (sp, pos, ktop, twpos, tnodes, ()) m4)) →
            wp Γ Q X (kRd32 (elemTid, ())) m1) →
          wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
            (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4), ())
            kRd32) m1)) →
      wp Γ Q X (kRd64 (cnt, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64"
      (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 8), ()) kRd64) m := by
  have hN32 := (romWf_sizes_lt c.r hc.1).2.1
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have htop0 := stk_top0_bounds hc h3 hstk; have htopB := stk_top_bounds hc h3 hstk
  refine call_rd_u64 hRD64 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    (fperm% hm) (bv64_node_off_add8 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_node_b c.r htid) ?_
  have hposLe : pos.toNat ≤ c.wbs.length := by have := hst.1; rw [toBA_size] at this; exact this
  have hremNat : (c.wireLen - pos).toNat = c.wbs.length - pos.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc.2.2.1]; exact hposLe), hc.2.2.1]
  refine hkRd64 _ ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hgt' : ¬ (c.r.nodes[tid]'htid).b.toNat ≤ (toBA c.wbs).size - pos.toNat := by
      rw [toBA_size]; rw [hremNat] at hgt; simp only [UInt64.toNat_toBitVec] at hgt
      exact Nat.not_le_of_gt hgt
    have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
      unfold vmStep
      simp only [htid, ↓reduceDIte, hopc, show (opListFixed == opOpt) = false by decide,
        show (opListFixed == opListVar) = false by decide, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, hgt']
    exact vmHeap_fail_none hc hRF ⟨h1, h2, h3, h4, h5, hm⟩
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) (List.cons_ne_nil _ _) hrun hstepN
  · have hle' : (c.r.nodes[tid]'htid).b.toNat ≤ (toBA c.wbs).size - pos.toNat := by
      rw [toBA_size]; rw [hremNat] at hle; simp only [UInt64.toNat_toBitVec] at hle; exact hle
    obtain ⟨hs0, hms0⟩ := stk_store0 (idx := 4 * rest.length) (v := 1#64)
      htop htop0.1 htop0.2 (fperm% hm)
    refine ⟨hs0, fun kRd32 hkRd32 => ?_⟩
    refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 wsTmp4 ⋆ array64 c.stk (wsStk.set (4 * rest.length) 1#64) ⋆
        array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)
      (fperm% hms0) (bv64_node_off_add4 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_node_a c.r htid) (hkRd32 _ ?_)
    obtain ⟨hs1, hms1⟩ := stk_store_at (idx := 4 * rest.length) (k := 1)
      (v := BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat) htop
      (by rw [List.length_set]; exact (htopB 1 (by decide)).1) (htopB 1 (by decide)).2 hms0
    obtain ⟨hs2, hms2⟩ := stk_store_at (idx := 4 * rest.length) (k := 2)
      (v := (c.r.nodes[tid]'htid).b.toBitVec) htop
      (by simp only [List.length_set]; exact (htopB 2 (by decide)).1) (htopB 2 (by decide)).2 hms1
    obtain ⟨hs3, hms3⟩ := stk_store_at (idx := 4 * rest.length) (k := 3)
      (v := 0#64) htop
      (by simp only [List.length_set]; exact (htopB 3 (by decide)).1) (htopB 3 (by decide)).2 hms2
    refine ⟨hs1, hs2, hs3, ?_⟩
    have hcntEq : (c.r.nodes[tid]'htid).b.toBitVec =
        BitVec.ofNat 64 (c.r.nodes[tid]'htid).b.toNat :=
      BitVec.eq_of_toNat_eq (by simp [UInt64.toNat_toBitVec])
    have hstk' : StkEnc
        ((((wsStk.set (4 * rest.length) 1#64).set (4 * rest.length + 1)
            (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat)).set
          (4 * rest.length + 2) (c.r.nodes[tid]'htid).b.toBitVec).set
          (4 * rest.length + 3) 0#64)
        (.list (c.r.nodes[tid]'htid).a.toNat (c.r.nodes[tid]'htid).b.toNat :: rest) := by
      rw [hcntEq]
      exact stkEnc_replace_top
        (f' := .list (c.r.nodes[tid]'htid).a.toNat (c.r.nodes[tid]'htid).b.toNat) hstk
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
        some (pos.toNat, ks,
          .list (c.r.nodes[tid]'htid).a.toNat (c.r.nodes[tid]'htid).b.toNat :: rest,
          some ⟨tapeKindListFixed, 0, (c.r.nodes[tid]'htid).b⟩) := by
      unfold vmStep
      simp only [htid, ↓reduceDIte, hopc, show (opListFixed == opOpt) = false by decide,
        show (opListFixed == opListVar) = false by decide, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, hle']
    exact vm_emit_both hET hc hRF
      ⟨h1, h2, by simp only [List.length_set, h3], h4, h5, fperm% hms3⟩
      hst hw hfuel (List.cons_ne_nil _ _) hrun hstep hsp hktop hstk' hks hEmit ih

public theorem vm_branch_opc11_map {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kRU : Tup Val [i64] → Expr Val Cont [i64]}
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (htop : top.toNat = 4 * rest.length)
    (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size)
    (hopc : (c.r.nodes[tid]'htid).opc = opMap)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkRU : ∀ ip m1,
      ((ip = 0xFFFFFFFFFFFFFFFF#64 → Q (ip, ()) m1) ∧
       (ip ≠ 0xFFFFFFFFFFFFFFFF#64 →
        ∃ cnt : Val i64, loadVal m1 i64 (c.tmp4 + 0 * 8) = some cnt ∧
          ((c.wireLen - ip).toNat < cnt.toNat → Q (0xFFFFFFFFFFFFFFFF#64, ()) m1) ∧
          (cnt.toNat ≤ (c.wireLen - ip).toNat →
            storeOk m1 i64 (c.stk + top * 8) ∧
            let m2 := storeMem m1 i64 (c.stk + top * 8) 3
            ∀ kRd : Tup Val [i64] → Expr Val Cont [i64],
              (∀ foff,
                (storeOk m2 i64 (c.stk + (top + 1) * 8) ∧
                 let m3 := storeMem m2 i64 (c.stk + (top + 1) * 8) foff
                 storeOk m3 i64 (c.stk + (top + 2) * 8) ∧
                 let m4 := storeMem m3 i64 (c.stk + (top + 2) * 8) cnt
                 storeOk m4 i64 (c.stk + (top + 3) * 8) ∧
                 let m5 := storeMem m4 i64 (c.stk + (top + 3) * 8) ktop
                 (∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
                   (∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
                     (res ≠ 0xFFFFFFFFFFFFFFFF#64 →
                      J (sp, ip, ktop, res, tnodes + 1, ()) m')) →
                     wp Γ Q X (kEmit (res, ())) m') →
                   c.emitTapeVal ≠ 0 →
                   wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                     "bare_emit_tape"
                     (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
                       Arg.var (12#64), Arg.var (0#64), Arg.var cnt, ()) kEmit) m5) ∧
                 (c.emitTapeVal = 0 → J (sp, ip, ktop, twpos, tnodes, ()) m5)) →
                wp Γ Q X (kRd (foff, ())) m2) →
              wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
                (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4), ())
                kRd) m2))) →
      wp Γ Q X (kRU (ip, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var c.wire, Arg.var pos, Arg.var c.wireLen, Arg.var c.tmp4, ()) kRU) m := by
  have hfitW := vmConst_fitW hc; have hN32 := (romWf_sizes_lt c.r hc.1).2.1
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have htop0 := stk_top0_bounds hc h3 hstk; have htopB := stk_top_bounds hc h3 hstk
  obtain ⟨t0, t1, t2, t3, rfl, htsp⟩ := tmp4_split1 (p := c.tmp4) h2
  have hmU : (bytes c.wire c.wbs ⋆ array (t := i64) c.tmp4 [t0] ⋆
      (array64 (c.tmp4 + 8) [t1, t2, t3] ⋆ bytes c.rom (encodeRom c.r).data.toList ⋆
        array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
        array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by rw [htsp] at hm; fperm hm
  refine call_read_uint hRU hmU hc.2.2.1 hfitW ?_
  cases hdu : decodeUintAt (toBA c.wbs) pos.toNat with
  | none =>
    refine hkRU _ m ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
      unfold vmStep
      simp only [htid, ↓reduceDIte, hopc, show (opMap == opOpt) = false by decide,
        show (opMap == opListVar) = false by decide,
        show (opMap == opListFixed) = false by decide, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, hdu]
    exact vmHeap_fail_none hc hRF ⟨h1, rfl, h3, h4, h5, hm⟩
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) (List.cons_ne_nil _ _) hrun hstepN
  | some p =>
    rcases p with ⟨cnt, ip⟩
    have hipLe : ip ≤ c.wbs.length := by
      have := (encodeUint_of_decodeUintAt hdu).2.1; rw [toBA_size] at this; exact this
    have hipLt60 : ip < 2 ^ 60 := Nat.lt_of_le_of_lt hipLe hfitW
    have hipNat : (BitVec.ofNat 64 ip).toNat = ip := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hipLt60 (by decide))]
    intro m1 hm1
    have hmTmp : (array64 c.tmp4 [cnt.toBitVec, t1, t2, t3] ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m1 := by
      rw [← tmp4_rejoin1]; fperm hm1
    have hremNat : (c.wireLen - BitVec.ofNat 64 ip).toNat = c.wbs.length - ip := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc.2.2.1, hipNat]; exact hipLe),
        hc.2.2.1, hipNat]
    refine hkRU _ m1 ⟨fun h => absurd h (bv64_ofNat_ne_max hipLt60), fun _ =>
      ⟨cnt.toBitVec, load_tmp4_0 hmTmp, fun hgt => ?_, fun hle => ?_⟩⟩
    · have hgt' : ¬ cnt.toNat ≤ (toBA c.wbs).size - ip := by
        rw [toBA_size]; rw [hremNat] at hgt; simp only [UInt64.toNat_toBitVec] at hgt
        exact Nat.not_le_of_gt hgt
      have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
        unfold vmStep
        simp only [htid, ↓reduceDIte, hopc, show (opMap == opOpt) = false by decide,
          show (opMap == opListVar) = false by decide,
          show (opMap == opListFixed) = false by decide, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte, hdu, hgt']
      exact vmHeap_fail_none hc hRF ⟨h1, rfl, h3, h4, h5, fperm% hmTmp⟩
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) (List.cons_ne_nil _ _) hrun hstepN
    · have hle' : cnt.toNat ≤ (toBA c.wbs).size - ip := by
        rw [toBA_size]; rw [hremNat] at hle; simp only [UInt64.toNat_toBitVec] at hle; exact hle
      obtain ⟨hs0, hms0⟩ := stk_store0 (idx := 4 * rest.length) (v := 3#64)
        htop htop0.1 htop0.2 (fperm% hmTmp)
      refine ⟨hs0, fun kRd hkRd => ?_⟩
      refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
          array64 c.tmp4 [cnt.toBitVec, t1, t2, t3] ⋆
          array64 c.stk (wsStk.set (4 * rest.length) 3#64) ⋆
          array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
          array64 c.tail c.wsTail ⋆ c.R)
        (fperm% hms0) (bv64_node_off_add4 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
        (by rw [toBA_encodeRom]; exact encodeRom_node_a c.r htid) (hkRd _ ?_)
      obtain ⟨hs1, hms1⟩ := stk_store_at (idx := 4 * rest.length) (k := 1)
        (v := BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat) htop
        (by rw [List.length_set]; exact (htopB 1 (by decide)).1) (htopB 1 (by decide)).2 hms0
      obtain ⟨hs2, hms2⟩ := stk_store_at (idx := 4 * rest.length) (k := 2)
        (v := cnt.toBitVec) htop
        (by simp only [List.length_set]; exact (htopB 2 (by decide)).1) (htopB 2 (by decide)).2 hms1
      obtain ⟨hs3, hms3⟩ := stk_store_at (idx := 4 * rest.length) (k := 3)
        (v := ktop) htop
        (by simp only [List.length_set]; exact (htopB 3 (by decide)).1) (htopB 3 (by decide)).2 hms2
      refine ⟨hs1, hs2, hs3, ?_⟩
      have hcntEq : cnt.toBitVec = BitVec.ofNat 64 cnt.toNat :=
        BitVec.eq_of_toNat_eq (by simp [UInt64.toNat_toBitVec])
      have hktopEq : ktop = BitVec.ofNat 64 ks.length :=
        BitVec.eq_of_toNat_eq (by rw [hktop, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hktop ▸ ktop.isLt)])
      have hstk' : StkEnc
          ((((wsStk.set (4 * rest.length) 3#64).set (4 * rest.length + 1)
              (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat)).set
            (4 * rest.length + 2) cnt.toBitVec).set (4 * rest.length + 3) ktop)
          (.map tid (c.r.nodes[tid]'htid).a.toNat cnt.toNat ks.length :: rest) := by
        rw [hcntEq, hktopEq]
        exact stkEnc_replace_top
          (f' := .map tid (c.r.nodes[tid]'htid).a.toNat cnt.toNat ks.length) hstk
      have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
          some ((BitVec.ofNat 64 ip).toNat, ks,
            .map tid (c.r.nodes[tid]'htid).a.toNat cnt.toNat ks.length :: rest,
            some ⟨tapeKindMap, 0, cnt⟩) := by
        unfold vmStep
        simp only [htid, ↓reduceDIte, hopc, show (opMap == opOpt) = false by decide,
          show (opMap == opListVar) = false by decide,
          show (opMap == opListFixed) = false by decide, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte, hdu, hle', hipNat]
      exact vm_emit_both hET hc hRF
        ⟨h1, rfl, by simp only [List.length_set, h3], h4, h5, fperm% hms3⟩
        hst hw hfuel (List.cons_ne_nil _ _) hrun hstep hsp hktop hstk' hks hEmit ih

/-! ## 5. `opc == 12, 13` & Leaf (`opUnion`, `opStruct`, `bare_eval_leaf`) -/

public theorem vm_branch_opc12_union {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kRU : Tup Val [i64] → Expr Val Cont [i64]}
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hUF : Γ.Has "bare_union_find_tag" unionFindTagSpec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (htop : top.toNat = 4 * rest.length)
    (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size)
    (hopc : (c.r.nodes[tid]'htid).opc = opUnion)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkRU : ∀ ap m1,
      ((ap = 0xFFFFFFFFFFFFFFFF#64 → Q (ap, ()) m1) ∧
       (ap ≠ 0xFFFFFFFFFFFFFFFF#64 →
        ∃ utag : Val i64, loadVal m1 i64 (c.tmp4 + 0 * 8) = some utag ∧
          ∀ kRd32 : Tup Val [i64] → Expr Val Cont [i64],
            (∀ aoff,
              (∀ kRd64 : Tup Val [i64] → Expr Val Cont [i64],
                (∀ acnt,
                  (∀ kUF : Tup Val [i64] → Expr Val Cont [i64],
                    (∀ armTid,
                      ((armTid = 0xFFFFFFFFFFFFFFFF#64 → Q (armTid, ()) m1) ∧
                       (armTid ≠ 0xFFFFFFFFFFFFFFFF#64 →
                        storeOk m1 i64 (c.stk + (top + 1) * 8) ∧
                        let m2 := storeMem m1 i64 (c.stk + (top + 1) * 8) armTid
                        (∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
                          (∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
                            (res ≠ 0xFFFFFFFFFFFFFFFF#64 →
                             J (sp, ap, ktop, res, tnodes + 1, ()) m')) →
                            wp Γ Q X (kEmit (res, ())) m') →
                          c.emitTapeVal ≠ 0 →
                          wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64])
                            (bs := [i64]) "bare_emit_tape"
                            (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
                              Arg.var (13#64), Arg.var armTid, Arg.var utag, ()) kEmit) m2) ∧
                        (c.emitTapeVal = 0 → J (sp, ap, ktop, twpos, tnodes, ()) m2))) →
                      wp Γ Q X (kUF (armTid, ())) m1) →
                    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                      "bare_union_find_tag"
                      (Arg.var c.rom, Arg.var c.tagsBoff, Arg.var aoff, Arg.var acnt,
                        Arg.var utag, ()) kUF) m1) →
                  wp Γ Q X (kRd64 (acnt, ())) m1) →
                wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64"
                  (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 8), ())
                  kRd64) m1) →
              wp Γ Q X (kRd32 (aoff, ())) m1) →
            wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
              (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4), ())
              kRd32) m1)) →
      wp Γ Q X (kRU (ap, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var c.wire, Arg.var pos, Arg.var c.wireLen, Arg.var c.tmp4, ()) kRU) m := by
  have hfitW := vmConst_fitW hc; have hN32 := (romWf_sizes_lt c.r hc.1).2.1
  have hT32 := (romWf_sizes_lt c.r hc.1).2.2.1
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  have hArmBd := romWf_union_arms_bd hc.1 htid rfl hopc
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have htop1 := stk_top_bounds hc h3 hstk 1 (by decide)
  obtain ⟨t0, t1, t2, t3, rfl, htsp⟩ := tmp4_split1 (p := c.tmp4) h2
  have hmU : (bytes c.wire c.wbs ⋆ array (t := i64) c.tmp4 [t0] ⋆
      (array64 (c.tmp4 + 8) [t1, t2, t3] ⋆ bytes c.rom (encodeRom c.r).data.toList ⋆
        array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
        array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by rw [htsp] at hm; fperm hm
  refine call_read_uint hRU hmU hc.2.2.1 hfitW ?_
  cases hdu : decodeUintAt (toBA c.wbs) pos.toNat with
  | none =>
    refine hkRU _ m ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
      unfold vmStep
      simp only [htid, ↓reduceDIte, hopc, show (opUnion == opOpt) = false by decide,
        show (opUnion == opListVar) = false by decide,
        show (opUnion == opListFixed) = false by decide,
        show (opUnion == opMap) = false by decide, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, hdu]
    exact vmHeap_fail_none hc hRF ⟨h1, rfl, h3, h4, h5, hm⟩
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) (List.cons_ne_nil _ _) hrun hstepN
  | some p =>
    rcases p with ⟨utag, ap⟩
    have hapLe : ap ≤ c.wbs.length := by
      have := (encodeUint_of_decodeUintAt hdu).2.1; rw [toBA_size] at this; exact this
    have hapLt60 : ap < 2 ^ 60 := Nat.lt_of_le_of_lt hapLe hfitW
    have hapNat : (BitVec.ofNat 64 ap).toNat = ap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hapLt60 (by decide))]
    intro m1 hm1
    have hmTmp : (array64 c.tmp4 [utag.toBitVec, t1, t2, t3] ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m1 := by
      rw [← tmp4_rejoin1]; fperm hm1
    refine hkRU _ m1 ⟨fun h => absurd h (bv64_ofNat_ne_max hapLt60), fun _ =>
      ⟨utag.toBitVec, load_tmp4_0 hmTmp, fun kRd32 hkRd32 => ?_⟩⟩
    refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 [utag.toBitVec, t1, t2, t3] ⋆ array64 c.stk wsStk ⋆
        array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)
      (fperm% hmTmp) (bv64_node_off_add4 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_node_a c.r htid) ?_
    refine hkRd32 _ fun kRd64 hkRd64 => ?_
    refine call_rd_u64 hRD64 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 [utag.toBitVec, t1, t2, t3] ⋆ array64 c.stk wsStk ⋆
        array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)
      (fperm% hmTmp) (bv64_node_off_add8 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_node_b c.r htid) ?_
    refine hkRd64 _ fun kUF hkUF => ?_
    have haoffNat : (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat).toNat =
        (c.r.nodes[tid]'htid).a.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right _ _) hArmBd) (Nat.lt_trans hT32 (by decide)))]
    have hufBd : (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat).toNat +
        2 * (c.r.nodes[tid]'htid).b.toBitVec.toNat ≤ c.r.tags.size := by
      rw [haoffNat]; simpa [UInt64.toNat_toBitVec] using hArmBd
    refine call_union_find_tag hUF (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 [utag.toBitVec, t1, t2, t3] ⋆ array64 c.stk wsStk ⋆
        array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)
      (fperm% hmTmp)
      (by change (encodeRom c.r).data.toList.length < 2 ^ 60; exact hfitRL)
      hc.2.2.2.2.2.2.1 hufBd ?_
    have hsearchEq : romUnionSearch c.r.tags
        (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat).toNat (UInt64.ofBitVec utag.toBitVec) 0
        (c.r.nodes[tid]'htid).b.toBitVec.toNat =
        romUnionFindTag? c.r (c.r.nodes[tid]'htid) utag := by
      simp only [romUnionFindTag?, hopc, beq_self_eq_true, ↓reduceIte, haoffNat]; rfl
    rw [hsearchEq]
    cases huf : romUnionFindTag? c.r (c.r.nodes[tid]'htid) utag with
    | none =>
      refine hkUF _ ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
        unfold vmStep
        simp only [htid, ↓reduceDIte, hopc, show (opUnion == opOpt) = false by decide,
          show (opUnion == opListVar) = false by decide,
          show (opUnion == opListFixed) = false by decide,
          show (opUnion == opMap) = false by decide, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte, hdu, huf]
      exact vmHeap_fail_none hc hRF ⟨h1, rfl, h3, h4, h5, fperm% hmTmp⟩
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) (List.cons_ne_nil _ _) hrun hstepN
    | some armTid =>
      have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
          some ((BitVec.ofNat 64 ap).toNat, ks, .val armTid :: rest,
            some ⟨tapeKindUnion, UInt64.ofNat armTid, utag⟩) := by
        unfold vmStep
        simp only [htid, ↓reduceDIte, hopc, show (opUnion == opOpt) = false by decide,
          show (opUnion == opListVar) = false by decide,
          show (opUnion == opListFixed) = false by decide,
          show (opUnion == opMap) = false by decide, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte, hdu, huf, hapNat]
      obtain ⟨hst', _, _, _⟩ := vm_step_advance hc.1 hfitW hst
        (by unfold VmConst.B at hw; exact hw ▸ hfuel) (List.cons_ne_nil _ _) hrun hstep
      have harmLt : armTid < c.r.nodes.size := (hst'.2.2.2.2.2 (.val armTid) List.mem_cons_self).1
      refine hkUF _ ⟨fun h => absurd h (bv64_ofNat_ne_max (Nat.lt_trans (Nat.lt_trans harmLt hN32)
        (by decide))), fun _ => ?_⟩
      obtain ⟨hs1, hms1⟩ := stk_store_at (idx := 4 * rest.length) (k := 1)
        (v := BitVec.ofNat 64 armTid) htop htop1.1 htop1.2 (fperm% hmTmp)
      refine ⟨hs1, ?_⟩
      have hstk' : StkEnc (wsStk.set (4 * rest.length + 1) (BitVec.ofNat 64 armTid))
          (.val armTid :: rest) :=
        stkEnc_set_top_field1 (f' := .val armTid) hstk rfl rfl rfl
      exact vm_emit_both hET hc hRF
        ⟨h1, rfl, by rw [List.length_set, h3], h4, h5, fperm% hms1⟩
        hst hw hfuel (List.cons_ne_nil _ _) hrun hstep hsp hktop hstk' hks hEmit ih

public theorem vm_branch_opc13_struct {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kRd32 : Tup Val [i64] → Expr Val Cont [i64]}
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (htop : top.toNat = 4 * rest.length)
    (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size)
    (hopc : (c.r.nodes[tid]'htid).opc = opStruct)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkRd32 : ∀ foff,
      (∀ kRd64 : Tup Val [i64] → Expr Val Cont [i64],
        (∀ fcnt,
          (storeOk m i64 (c.stk + top * 8) ∧
           let m1 := storeMem m i64 (c.stk + top * 8) 2
           storeOk m1 i64 (c.stk + (top + 1) * 8) ∧
           let m2 := storeMem m1 i64 (c.stk + (top + 1) * 8) foff
           storeOk m2 i64 (c.stk + (top + 2) * 8) ∧
           let m3 := storeMem m2 i64 (c.stk + (top + 2) * 8) fcnt
           storeOk m3 i64 (c.stk + (top + 3) * 8) ∧
           let m4 := storeMem m3 i64 (c.stk + (top + 3) * 8) (BitVec.ofNat 64 tid)
           (∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
             (∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
               (res ≠ 0xFFFFFFFFFFFFFFFF#64 →
                J (sp, pos, ktop, res, tnodes + 1, ()) m')) →
               wp Γ Q X (kEmit (res, ())) m') →
             c.emitTapeVal ≠ 0 →
             wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
               "bare_emit_tape"
               (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
                 Arg.var (14#64), Arg.var (0#64), Arg.var fcnt, ()) kEmit) m4) ∧
           (c.emitTapeVal = 0 → J (sp, pos, ktop, twpos, tnodes, ()) m4)) →
          wp Γ Q X (kRd64 (fcnt, ())) m) →
        wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64"
          (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 8), ())
          kRd64) m) →
      wp Γ Q X (kRd32 (foff, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
      (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4), ()) kRd32) m := by
  have hN32 := (romWf_sizes_lt c.r hc.1).2.1
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have htop0 := stk_top0_bounds hc h3 hstk; have htopB := stk_top_bounds hc h3 hstk
  refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    (fperm% hm) (bv64_node_off_add4 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_node_a c.r htid) ?_
  refine hkRd32 _ fun kRd64 hkRd64 => ?_
  refine call_rd_u64 hRD64 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    (fperm% hm) (bv64_node_off_add8 htid hN32) (rom_node_off_le htid (by decide)) hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_node_b c.r htid) (hkRd64 _ ?_)
  obtain ⟨hs0, hms0⟩ := stk_store0 (idx := 4 * rest.length) (v := 2#64)
    htop htop0.1 htop0.2 (fperm% hm)
  obtain ⟨hs1, hms1⟩ := stk_store_at (idx := 4 * rest.length) (k := 1)
    (v := BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat) htop
    (by rw [List.length_set]; exact (htopB 1 (by decide)).1) (htopB 1 (by decide)).2 hms0
  obtain ⟨hs2, hms2⟩ := stk_store_at (idx := 4 * rest.length) (k := 2)
    (v := (c.r.nodes[tid]'htid).b.toBitVec) htop
    (by simp only [List.length_set]; exact (htopB 2 (by decide)).1) (htopB 2 (by decide)).2 hms1
  obtain ⟨hs3, hms3⟩ := stk_store_at (idx := 4 * rest.length) (k := 3)
    (v := BitVec.ofNat 64 tid) htop
    (by simp only [List.length_set]; exact (htopB 3 (by decide)).1) (htopB 3 (by decide)).2 hms2
  refine ⟨hs0, hs1, hs2, hs3, ?_⟩
  have hfcntEq : (c.r.nodes[tid]'htid).b.toBitVec =
      BitVec.ofNat 64 (c.r.nodes[tid]'htid).b.toNat :=
    BitVec.eq_of_toNat_eq (by simp [UInt64.toNat_toBitVec])
  have hstk' : StkEnc
      ((((wsStk.set (4 * rest.length) 2#64).set (4 * rest.length + 1)
          (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat)).set
        (4 * rest.length + 2) (c.r.nodes[tid]'htid).b.toBitVec).set
        (4 * rest.length + 3) (BitVec.ofNat 64 tid))
      (.struct_ tid (c.r.nodes[tid]'htid).a.toNat (c.r.nodes[tid]'htid).b.toNat :: rest) := by
    rw [hfcntEq]
    exact stkEnc_replace_top
      (f' := .struct_ tid (c.r.nodes[tid]'htid).a.toNat (c.r.nodes[tid]'htid).b.toNat) hstk
  have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
      some (pos.toNat, ks,
        .struct_ tid (c.r.nodes[tid]'htid).a.toNat (c.r.nodes[tid]'htid).b.toNat :: rest,
        some ⟨tapeKindStruct, 0, (c.r.nodes[tid]'htid).b⟩) := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, show (opStruct == opOpt) = false by decide,
      show (opStruct == opListVar) = false by decide,
      show (opStruct == opListFixed) = false by decide,
      show (opStruct == opMap) = false by decide,
      show (opStruct == opUnion) = false by decide, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte]
  exact vm_emit_both hET hc hRF
    ⟨h1, h2, by simp only [List.length_set, h3], h4, h5, fperm% hms3⟩
    hst hw hfuel (List.cons_ne_nil _ _) hrun hstep hsp hktop hstk' hks hEmit ih

public theorem vm_branch_leaf {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kLeaf : Tup Val [i64] → Expr Val Cont [i64]}
    (hEL : Γ.Has "bare_eval_leaf" evalLeafSpec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size)
    (hleaf : (c.r.nodes[tid]'htid).opc ≠ opOpt ∧ (c.r.nodes[tid]'htid).opc ≠ opListVar ∧
      (c.r.nodes[tid]'htid).opc ≠ opListFixed ∧ (c.r.nodes[tid]'htid).opc ≠ opMap ∧
      (c.r.nodes[tid]'htid).opc ≠ opUnion ∧ (c.r.nodes[tid]'htid).opc ≠ opStruct)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkLeaf : ∀ ep m1,
      ((ep = 0xFFFFFFFFFFFFFFFF#64 → Q (ep, ()) m1) ∧
       (ep ≠ 0xFFFFFFFFFFFFFFFF#64 →
        (∃ t0 t1 t2,
          loadVal m1 i64 (c.tmp4 + 0 * 8) = some t0 ∧
          loadVal m1 i64 (c.tmp4 + 1 * 8) = some t1 ∧
          loadVal m1 i64 (c.tmp4 + 2 * 8) = some t2 ∧
          ∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
            (∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
              (res ≠ 0xFFFFFFFFFFFFFFFF#64 →
               J (sp - 1, ep, ktop, res, tnodes + 1, ()) m')) →
              wp Γ Q X (kEmit (res, ())) m') →
            c.emitTapeVal ≠ 0 →
            wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
              "bare_emit_tape"
              (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
                Arg.var t0, Arg.var t1, Arg.var t2, ()) kEmit) m1) ∧
        (c.emitTapeVal = 0 → J (sp - 1, ep, ktop, twpos, tnodes, ()) m1))) →
      wp Γ Q X (kLeaf (ep, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_eval_leaf"
      (Arg.var c.rom, Arg.var (BitVec.ofNat 64 tid), Arg.var c.wire, Arg.var pos,
        Arg.var c.wireLen, Arg.var c.tmp4, ()) kLeaf) m := by
  have hfitW := vmConst_fitW hc; have hN32 := (romWf_sizes_lt c.r hc.1).2.1
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  obtain ⟨t0, t1, t2, t3, rfl, htsp⟩ := tmp4_split3 (p := c.tmp4) h2
  have hmL : (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
      array (t := i64) c.tmp4 [t0, t1, t2] ⋆
      (array64 (c.tmp4 + 24) [t3] ⋆ array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆
        array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)) m := by rw [htsp] at hm; fperm hm
  have htidNat : (BitVec.ofNat 64 tid).toNat = tid := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans htid hN32) (by decide))]
  have htidLt : (BitVec.ofNat 64 tid).toNat < c.r.nodes.size := htidNat.symm ▸ htid
  have hposLe : pos.toNat ≤ c.wbs.length := by have := hst.1; rw [toBA_size] at this; exact this
  refine call_eval_leaf hEL hmL hc.1
    (by change (encodeRom c.r).data.toList.length < 2 ^ 60; exact hfitRL)
    hc.2.2.1 hposLe hfitW htidLt ?_
  have hndEq : c.r.nodes[(BitVec.ofNat 64 tid).toNat]'htidLt = c.r.nodes[tid]'htid := by
    simp only [htidNat]
  rw [hndEq]
  rcases hleaf with ⟨h8, h9, h10, h11, h12, h13⟩
  have h8b := beq_false_of_ne h8; have h9b := beq_false_of_ne h9
  have h10b := beq_false_of_ne h10; have h11b := beq_false_of_ne h11
  have h12b := beq_false_of_ne h12; have h13b := beq_false_of_ne h13
  cases hev : vmEvalLeaf c.r (c.r.nodes[tid]'htid) (toBA c.wbs) pos.toNat with
  | none =>
    intro t0' t1' t2' m1 hm1
    refine hkLeaf _ m1 ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hm1' : VmHeap c wsTape [t0', t1', t2', t3] wsStk wsKdescs wsStmp m1 :=
      ⟨h1, rfl, h3, h4, h5, by rw [← tmp4_rejoin3]; fperm hm1⟩
    have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
      unfold vmStep
      simp only [htid, ↓reduceDIte, h8b, h9b, h10b, h11b, h12b, h13b, Bool.false_eq_true,
        ↓reduceIte, hev]
    exact vmHeap_fail_none hc hRF hm1' (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel)
      (List.cons_ne_nil _ _) hrun hstepN
  | some p =>
    rcases p with ⟨ep, tn⟩
    intro m1 hm1
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
        some (ep, ks, rest, some tn) := by
      unfold vmStep
      simp only [htid, ↓reduceDIte, h8b, h9b, h10b, h11b, h12b, h13b, Bool.false_eq_true,
        ↓reduceIte, hev]
    obtain ⟨hst', _, _, _⟩ := vm_step_advance hc.1 hfitW hst
      (by unfold VmConst.B at hw; exact hw ▸ hfuel) (List.cons_ne_nil _ _) hrun hstep
    have hepLe : ep ≤ c.wbs.length := by have := hst'.1; rw [toBA_size] at this; exact this
    have hepLt60 : ep < 2 ^ 60 := Nat.lt_of_le_of_lt hepLe hfitW
    have hepNat : (BitVec.ofNat 64 ep).toNat = ep := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hepLt60 (by decide))]
    refine hkLeaf _ m1 ⟨fun h => absurd h (bv64_ofNat_ne_max hepLt60), fun _ => ?_⟩
    have hmTmp : (array64 c.tmp4 [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec, t3] ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m1 := by
      rw [← tmp4_rejoin3]; fperm hm1
    have hEmitRes := vm_emit_both (X := X) hET hc hRF ⟨h1, rfl, h3, h4, h5, fperm% hmTmp⟩
      hst hw hfuel (List.cons_ne_nil _ _) hrun (by rw [hepNat]; exact hstep)
      (bv64_sub1_eq' hsp) hktop (stkEnc_pop hstk) hks hEmit ih
    obtain ⟨hl0, hl1, hl2⟩ := load_tmp4_012 hmTmp
    exact ⟨⟨tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec, hl0, hl1, hl2, hEmitRes.1⟩,
      hEmitRes.2⟩

end LeanQbe.T.Frontend.Bare.Vm
