/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsVmHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc

/-!
# `Bare.Vm.ProofsVmBranches`: Per-Opcode & Per-Frame WP Lemmas for `bare_vm_exec` (`<= std3`)

Defines the bundled VM loop invariant (`VmConst`, `VmConstOk`, `VmHeap`, `VmLoopInv`) and proves
modular per-frame / per-opcode step lemmas used by `bare_vm_exec_wp` in `ProofsExec.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Bundled VM Constants, 6-Slice Heap, & Loop Invariant (`<= std3`) -/

/-- Immutable parameters of a single `bare_vm_exec` run after header validation. -/
structure VmConst where
  r : BareRom
  wbs : List UInt8
  wsTail : List (BitVec 64)
  rom : Val i64
  wire : Val i64
  wireLen : Val i64
  work : Val i64
  twlim : Val i64
  emitTapeVal : Val i64
  tagsBoff : Val i64
  fieldsBoff : Val i64
  workWords : Nat
  rootTid : Nat
  stackCap : Nat
  tapeWlim : Nat
  totalLen : Nat
  R : Mem 64 → Prop

@[expose] def VmConst.tmp4 (c : VmConst) : BitVec 64 := c.work + BitVec.ofNat 64 (8 * c.tapeWlim)
@[expose] def VmConst.stk (c : VmConst) : BitVec 64 := c.tmp4 + BitVec.ofNat 64 (8 * 4)
@[expose] def VmConst.kdescs (c : VmConst) : BitVec 64 :=
  c.stk + BitVec.ofNat 64 (8 * (4 * c.stackCap))
@[expose] def VmConst.stmp (c : VmConst) : BitVec 64 :=
  c.kdescs + BitVec.ofNat 64 (8 * (2 * c.wbs.length))
@[expose] def VmConst.tail (c : VmConst) : BitVec 64 :=
  c.stmp + BitVec.ofNat 64 (8 * (2 * c.wbs.length))
@[expose] def VmConst.B (c : VmConst) : Nat := c.wbs.length + c.r.fields.size + 2

/-- Static well-formedness & address bounds for `c : VmConst`. -/
@[expose] def VmConstOk (c : VmConst) : Prop :=
  c.r.Wf ∧ (encodeRom c.r).size < 2 ^ 60 ∧
  c.wireLen.toNat = c.wbs.length ∧ c.wbs.length ≤ 0x0FFFFFFF ∧
  c.rootTid < c.r.nodes.size ∧ c.stackCap = c.r.maxDepth.toNat + 1 ∧
  c.tagsBoff.toNat = 24 + 16 * c.r.nodes.size ∧
  c.fieldsBoff.toNat = 24 + 16 * c.r.nodes.size + 8 * c.r.tags.size ∧
  c.twlim.toNat = c.tapeWlim ∧
  vmScratchWords c.r c.wbs.length ≤ c.workWords ∧
  c.tapeWlim = (if c.emitTapeVal ≠ 0 then c.workWords - vmScratchWords c.r c.wbs.length else 0) ∧
  c.tapeWlim + vmScratchWords c.r c.wbs.length ≤ c.totalLen ∧ c.totalLen < 2 ^ 32 ∧
  c.wsTail.length = c.totalLen - (c.tapeWlim + vmScratchWords c.r c.wbs.length)

/-- Exact 6-slice separation-logic heap invariant during the `bare_vm_exec` loop. -/
@[expose] def VmHeap (c : VmConst) (wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64))
    (m : Mem 64) : Prop :=
  wsTape.length = c.tapeWlim ∧ wsTmp4.length = 4 ∧ wsStk.length = 4 * c.stackCap ∧
  wsKdescs.length = 2 * c.wbs.length ∧ wsStmp.length = 2 * c.wbs.length ∧
  (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
    array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆
    array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R) m

/-- Emitted tape invariant matching `wsTape` to `emitted : List TapeNode`. -/
@[expose] def VmEmitInv (c : VmConst) (wsTape : List (BitVec 64)) (twpos tnodes : Val i64)
    (emitted : List TapeNode) : Prop :=
  if c.emitTapeVal ≠ 0 then
    tnodes.toNat = emitted.length ∧ twpos.toNat = 3 * emitted.length ∧
    twpos.toNat ≤ c.tapeWlim ∧
    bytesOf (t := i64) (wsTape.take (3 * emitted.length)) =
      (tapeNodesToBytes emitted).data.toList
  else twpos = 0#64 ∧ tnodes = 0#64

/-- Full loop invariant of `bare_vm_exec`, indexed by exact termination weight `w`. -/
@[expose] def VmLoopInv (c : VmConst) (w : Nat) (xs : Tup Val [i64, i64, i64, i64, i64])
    (m : Mem 64) : Prop :=
  let (sp, pos, ktop, twpos, tnodes, ()) := xs
  ∃ (wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64))
    (fs : List VmFrame) (ks : List (Nat × Nat)) (emitted : List TapeNode) (fuel : Nat),
    VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m ∧
    VmStateWf c.r (toBA c.wbs) pos.toNat ks fs ∧
    sp.toNat = fs.length ∧ ktop.toNat = ks.length ∧
    StkEnc wsStk fs ∧ pairsSlice wsKdescs 0 ks.length = ks ∧
    stackWeight c.B c.r fs = w ∧ w < fuel ∧
    vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks fs).map (fun (ep, rest) =>
        (ep, emitted ++ rest)) ∧
    VmEmitInv c wsTape twpos tnodes emitted

/-- Failure-return obligation used uniformly across all VM error paths. -/
@[expose] def VmRetFail (c : VmConst) (Q : Post [i64]) : Prop :=
  ∀ ws' m', ws'.length = c.totalLen →
    (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
      array (t := i64) c.work ws' ⋆ c.R) m' →
    (∀ ty, romToResolvedTy? c.r c.rootTid = some ty →
      (∀ tape, vmRunExact c.r (toBA c.wbs) c.rootTid = some tape →
        c.emitTapeVal ≠ 0 → vmScratchWords c.r c.wbs.length + 3 * tape.length ≤ c.workWords) →
      decodeExact ty (toBA c.wbs) = none) →
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m'

private theorem bv64_sub1_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n + 1) :
    (x - 1).toNat = n := by
  rw [bv64_sub1_toNat (h.symm ▸ Nat.succ_le_succ (Nat.zero_le _)), h]; exact Nat.add_sub_cancel n 1
private theorem bv64_add1_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hlt : n + 1 < 2 ^ 64) :
    (x + 1).toNat = n + 1 := by rw [bv64_add1_toNat (h.symm ▸ hlt), h]
private theorem bv64_ofNat_succ_sub1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h0 : BitVec.ofNat 64 1 + -(1 : BitVec 64) = 0#64 := by decide
  rw [h0, BitVec.add_zero]
private theorem nat_mul4_add_lt_mul4 {a b k : Nat} (hab : a + 1 ≤ b) (hk : k < 4) :
    4 * a + k < 4 * b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (4 * a)) (Nat.mul_succ 4 a ▸ Nat.mul_le_mul_left 4 hab)
private theorem nat_mul2_1_lt {a b : Nat} (hab : a < b) : 2 * a + 1 < 2 * b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) (2 * a))
    (Nat.mul_succ 2 a ▸ Nat.mul_le_mul_left 2 hab)
private theorem nat_mul2_lt {a b : Nat} (hab : a < b) : 2 * a < 2 * b :=
  Nat.lt_of_succ_lt (nat_mul2_1_lt hab)
private theorem pairAt_of_pairsSlice {ws : List (BitVec 64)} {ks : List (Nat × Nat)} {i : Nat}
    (hks : pairsSlice ws 0 ks.length = ks) (hi : i < ks.length) : pairAt ws i = ks[i]'hi := by
  have h := congrArg (fun l => l[i]?) hks
  rw [List.getElem?_eq_getElem (by rw [pairsSlice_length]; exact hi),
      List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq, pairsSlice_getElem, Nat.zero_add] at h; exact h
private theorem nat_mul_lt_2_64 {a m : Nat} (ha : a < 2 ^ 30) (hm : m ≤ 4) : m * a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a hm)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha (by decide)) (by decide))

theorem vmConst_fitW {c : VmConst} (hc : VmConstOk c) : c.wbs.length < 2 ^ 60 :=
  Nat.lt_of_le_of_lt hc.2.2.2.1 (by decide)

theorem vmConst_stackCap_lt {c : VmConst} (hc : VmConstOk c) : c.stackCap < 2 ^ 30 := by
  rcases hc with ⟨_, _, _, _, _, hsc, _, _, _, _, _, hbd, htot, _⟩
  unfold vmScratchWords at hbd; rw [← hsc] at hbd
  have h4 : 4 * c.stackCap < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ 4)
      (Nat.le_add_right _ _)) (Nat.le_trans (Nat.le_add_left _ _) hbd)) htot
  exact Nat.lt_of_mul_lt_mul_left (a := 4) (Nat.lt_of_lt_of_le h4 (by decide))

private theorem stk_push_bounds {c : VmConst} {sp : Val i64} {n : Nat}
    (hc : VmConstOk c) (hsp : sp.toNat = n + 1) (hlen : n + 2 ≤ c.stackCap) :
    4 * (n + 1) + 3 < 2 ^ 32 ∧ 4 * n + 3 < 2 ^ 60 ∧
    (sp <<< (2 : Nat)).toNat = 4 * (n + 1) ∧ (sp + 1).toNat = n + 2 := by
  have hscLt := vmConst_stackCap_lt hc
  have h32 : 4 * (n + 1) + 3 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (nat_mul4_add_lt_mul4 hlen (by decide))
      (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hscLt (by decide)) (by decide)))
  have h60 : 4 * n + 3 < 2 ^ 60 := Nat.lt_trans (Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_succ _)) 3) h32) (by decide)
  have hshl : (sp <<< (2 : Nat)).toNat = 4 * (n + 1) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, hsp]
    exact Nat.mod_eq_of_lt (nat_mul_lt_2_64
      (Nat.lt_of_le_of_lt (Nat.le_of_succ_le hlen) hscLt) (by decide))
  exact ⟨h32, h60, hshl, bv64_add1_eq hsp
    (Nat.lt_trans (Nat.lt_of_le_of_lt hlen hscLt) (by decide))⟩

theorem vmHeap_reassemble {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {m : Mem 64} (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m) :
    let ws' := wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ c.wsTail
    ws'.length = c.totalLen ∧ ws'.take c.tapeWlim = wsTape ∧
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
        array (t := i64) c.work ws' ⋆ c.R) m := by
  rcases hc with ⟨_, _, _, _, _, hsc, _, _, _, _, _, hbd, _, htail⟩
  obtain ⟨h1, h2, h3, h4, h5, hm⟩ := hh
  have hscrEq : vmScratchWords c.r c.wbs.length = 4 + 4 * c.stackCap + 4 * c.wbs.length := by
    unfold vmScratchWords; rw [hsc]
  rw [hscrEq] at hbd htail
  dsimp only [VmConst.tmp4, VmConst.stk, VmConst.kdescs, VmConst.stmp, VmConst.tail] at hm
  obtain ⟨hl, ht, hr⟩ := work_reassemble (work := c.work) (m := m) h1 h2 h3 h4 h5 htail hbd
    (R := bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆ c.R) (by fperm hm)
  exact ⟨hl, ht, by fperm hr⟩

theorem vmHeap_fail_none {c : VmConst} {Q : Post [i64]}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {fs : List VmFrame} {ks : List (Nat × Nat)} {emitted : List TapeNode} {fuel pos : Nat}
    {m : Mem 64} (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m) (hfuel : 0 < fuel) (hne : fs ≠ [])
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos ks fs).map fun (ep, rest) => (ep, emitted ++ rest))
    (hstep : vmStep c.r (toBA c.wbs) pos ks fs = none) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m := by
  obtain ⟨hl, _, hr⟩ := vmHeap_reassemble hc hh
  exact hRF _ m hl hr fun ty hty _ =>
    vm_step_none_decodeExact_none hc.1 hc.2.2.2.2.1 hty (vmConst_fitW hc) hfuel hne hrun hstep

/-! ## 2. Small `tmp4`, `stk`, `kdescs`, & ROM Node Helpers (`<= std3`) -/

theorem tmp4_split1 {p : BitVec 64} {ws : List (BitVec 64)} (h : ws.length = 4) :
    ∃ a b c d, ws = [a, b, c, d] ∧
      array64 p ws = (array (t := i64) p [a] ⋆ array64 (p + 8) [b, c, d]) := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, rfl, by simpa [array64_eq_array] using array64_append p [a] [b, c, d]⟩

theorem tmp4_split3 {p : BitVec 64} {ws : List (BitVec 64)} (h : ws.length = 4) :
    ∃ a b c d, ws = [a, b, c, d] ∧
      array64 p ws = (array (t := i64) p [a, b, c] ⋆ array64 (p + 24) [d]) := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, rfl, by simpa [array64_eq_array] using array64_append p [a, b, c] [d]⟩

theorem bv64_shl2_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (nat_mul_lt_2_64 hx (by decide))

theorem bv64_mul8_shl2 {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    ((x <<< (2 : Nat)) * 8) = BitVec.ofNat 64 (8 * (4 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, bv64_shl2_toNat hx, BitVec.toNat_ofNat]
  change 4 * x.toNat * 8 % 2 ^ 64 = _; rw [Nat.mul_comm]

theorem bv64_shl1_mul8 {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    ((x <<< (1 : Nat)) * 8) = BitVec.ofNat 64 (8 * (2 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  have hs : (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (nat_mul_lt_2_64 hx (by decide))
  rw [BitVec.toNat_mul, hs, BitVec.toNat_ofNat]
  change 2 * x.toNat * 8 % 2 ^ 64 = _; rw [Nat.mul_comm]

theorem bv64_mul8_double_vm (x : BitVec 64) :
    (x + x) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  change (x.toNat + x.toNat) % 2 ^ 64 * 8 % 2 ^ 64 = _
  rw [Nat.mod_mul_mod, Nat.mul_comm, ← Nat.two_mul]

theorem bv64_mul8_double_add1_vm (x : BitVec 64) :
    (x + x + 1) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  change ((x.toNat + x.toNat) % 2 ^ 64 + 1) % 2 ^ 64 * 8 % 2 ^ 64 = _
  rw [Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mul_comm, ← Nat.two_mul]

theorem romWf_union_arms_bd {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opUnion) : nd.a.toNat + 2 * nd.b.toNat ≤ r.tags.size := by
  have hn := romWf_node hwf htid; rw [hnd] at hn; unfold romNodeWfB at hn
  rw [hopc] at hn; (repeat rw [ite_eq_right (by decide)] at hn); rw [ite_eq_left (by decide)] at hn
  exact (unionArmsSliceB_props (Bool.and_eq_true .. |>.mp hn).2).2.1

theorem stk_store0 {stk : BitVec 64} {wsStk : List (BitVec 64)} {top : BitVec 64}
    {idx : Nat} {v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (htop : top.toNat = idx) (hi : idx < wsStk.length) (_hbd : idx < 2 ^ 60)
    (hm : (array64 stk wsStk ⋆ R) m) :
    storeOk m i64 (stk + top * 8) ∧
    (array64 stk (wsStk.set idx v) ⋆ R) (storeMem m i64 (stk + top * 8) v) := by
  obtain ⟨hs, hm'⟩ := store_array64 v (i := idx) hi hm
  have ha : stk + BitVec.ofNat 64 (8 * idx) = stk + top * 8 := congrArg (stk + ·)
    (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_mul, htop, BitVec.toNat_ofNat]
      change _ = idx * 8 % 2 ^ 64; rw [Nat.mul_comm]))
  rw [ha] at hs hm'; exact ⟨hs, hm'⟩

theorem stk_store_at {stk : BitVec 64} {wsStk : List (BitVec 64)} {top : BitVec 64}
    {idx k : Nat} {v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (htop : top.toNat = idx) (hi : idx + k < wsStk.length) (_hbd : idx + k < 2 ^ 60)
    (hm : (array64 stk wsStk ⋆ R) m) :
    storeOk m i64 (stk + (top + BitVec.ofNat 64 k) * 8) ∧
    (array64 stk (wsStk.set (idx + k) v) ⋆ R)
      (storeMem m i64 (stk + (top + BitVec.ofNat 64 k) * 8) v) := by
  obtain ⟨hs, hm'⟩ := store_array64 v (i := idx + k) hi hm
  have ha : stk + BitVec.ofNat 64 (8 * (idx + k)) = stk + (top + BitVec.ofNat 64 k) * 8 :=
    congrArg (stk + ·) (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_mul, BitVec.toNat_add, htop, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      change _ = (idx + k % 2 ^ 64) % 2 ^ 64 * 8 % 2 ^ 64
      rw [Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_comm]))
  rw [ha] at hs hm'; exact ⟨hs, hm'⟩

theorem array64_store4_at {base : BitVec 64} {xs : List (BitVec 64)} {top : Val i64}
    {v0 v1 v2 v3 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hbd : top.toNat + 3 < xs.length) (htop : top.toNat < 2 ^ 32)
    (hm : (array64 base xs ⋆ R) m) :
    let m1 := storeMem m i64 (base + top * 8) v0
    let m2 := storeMem m1 i64 (base + (top + 1) * 8) v1
    let m3 := storeMem m2 i64 (base + (top + 2) * 8) v2
    let m4 := storeMem m3 i64 (base + (top + 3) * 8) v3
    let xs' := (((xs.set top.toNat v0).set (top.toNat + 1) v1).set
      (top.toNat + 2) v2).set (top.toNat + 3) v3
    storeOk m i64 (base + top * 8) ∧ storeOk m1 i64 (base + (top + 1) * 8) ∧
    storeOk m2 i64 (base + (top + 2) * 8) ∧ storeOk m3 i64 (base + (top + 3) * 8) ∧
    xs'.length = xs.length ∧ (array64 base xs' ⋆ R) m4 := by
  have h60 : top.toNat + 3 < 2 ^ 60 := Nat.lt_of_lt_of_le (Nat.add_lt_add_right htop 3) (by decide)
  have hle : ∀ k ≤ 3, top.toNat + k < xs.length ∧ top.toNat + k < 2 ^ 60 := fun _ hk =>
    ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hbd,
     Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) h60⟩
  obtain ⟨h0, hm1⟩ := stk_store0 (top := top) (v := v0) rfl (hle 0 (by decide)).1
    (Nat.lt_trans htop (by decide)) hm
  obtain ⟨h1, hm2⟩ := stk_store_at (top := top) (k := 1) (v := v1) rfl
    (by rw [List.length_set]; exact (hle 1 (by decide)).1) (hle 1 (by decide)).2 hm1
  obtain ⟨h2, hm3⟩ := stk_store_at (top := top) (k := 2) (v := v2) rfl
    (by simp only [List.length_set]; exact (hle 2 (by decide)).1) (hle 2 (by decide)).2 hm2
  obtain ⟨h3, hm4⟩ := stk_store_at (top := top) (k := 3) (v := v3) rfl
    (by simp only [List.length_set]; exact hbd) h60 hm3
  exact ⟨h0, h1, h2, h3, by simp only [List.length_set], hm4⟩

/-- Helper invoking `vm_emit_tape_step` directly from `VmConstOk` + `VmHeap`. -/
private theorem vm_emit_and_cont {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {emitted : List TapeNode} {tn : TapeNode} {fs' : List VmFrame} {ks' : List (Nat × Nat)}
    {twpos tnodes : Val i64} {fuel pos' : Nat} {m : Mem 64}
    {Jcont : Tup Val [i64, i64] → Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec) (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos' ks' fs').map fun (ep, rest) =>
        (ep, (emitted ++ [tn]) ++ rest))
    (hk : ∀ res m', ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
      (res ≠ 0xFFFFFFFFFFFFFFFF#64 → Jcont (res, tnodes + 1, ()) m')) → wp Γ Q X (k (res, ())) m')
    (hNext : ∀ wsTape' twpos' tnodes' m', VmHeap c wsTape' wsTmp4 wsStk wsKdescs wsStmp m' →
      VmEmitInv c wsTape' twpos' tnodes' (emitted ++ [tn]) → Jcont (twpos', tnodes', ()) m') :
    (c.emitTapeVal ≠ 0 →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
        (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
          Arg.var tn.kind.toBitVec, Arg.var tn.a.toBitVec, Arg.var tn.b.toBitVec, ()) k) m) ∧
    (c.emitTapeVal = 0 → Jcont (twpos, tnodes, ()) m) := by
  rcases hc with ⟨hwf, _, _, hwBd, hroot, hsc, _, _, htwlim, hww, htapeDef, hbd, htot, htail⟩
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have hscrEq : vmScratchWords c.r c.wbs.length = 4 + 4 * c.stackCap + 4 * c.wbs.length := by
    unfold vmScratchWords; rw [hsc]
  rw [hscrEq] at hbd htail
  exact vm_emit_tape_step hET hm hwf hroot (Nat.lt_of_le_of_lt hwBd (by decide))
    h1 h2 h3 h4 h5 htail hbd htot hww htwlim htapeDef hEmit hrun hk hRF
    (fun wsTape' twpos' tnodes' m' hlen' hm' hEm' =>
      hNext wsTape' twpos' tnodes' m' ⟨hlen', h2, h3, h4, h5, hm'⟩ hEm')

/-! ## 3. Non-Val Frame Handlers (`ftag = 1, 2, 3`) (`<= std3`) -/

theorem vm_branch_ftag1_list {c : VmConst} {Q : Post [i64]}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {etid rem : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.list etid rem :: rest))
    (hsp : sp.toNat = rest.length + 1) (hktop : ktop.toNat = ks.length)
    (htop : top.toNat = 4 * rest.length)
    (hstk : StkEnc wsStk (.list etid rem :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.list etid rem :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.list etid rem :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m') :
    let fa := BitVec.ofNat 64 etid
    let fb := BitVec.ofNat 64 rem
    (fb = 0 → J (sp - 1, pos, ktop, twpos, tnodes, ()) m) ∧
    (fb ≠ 0 →
      storeOk m i64 (c.stk + (top + 2) * 8) ∧
      let m1 := storeMem m i64 (c.stk + (top + 2) * 8) (fb - 1)
      let nt := sp <<< (2 : Nat)
      storeOk m1 i64 (c.stk + nt * 8) ∧
      storeOk (storeMem m1 i64 (c.stk + nt * 8) 0) i64 (c.stk + (nt + 1) * 8) ∧
      storeOk (storeMem (storeMem m1 i64 (c.stk + nt * 8) 0) i64 (c.stk + (nt + 1) * 8) fa)
        i64 (c.stk + (nt + 2) * 8) ∧
      storeOk (storeMem (storeMem (storeMem m1 i64 (c.stk + nt * 8) 0)
        i64 (c.stk + (nt + 1) * 8) fa) i64 (c.stk + (nt + 2) * 8) 0)
        i64 (c.stk + (nt + 3) * 8) ∧
      J (sp + 1, pos, ktop, twpos, tnodes, ())
        (storeMem (storeMem (storeMem (storeMem m1 i64 (c.stk + nt * 8) 0)
          i64 (c.stk + (nt + 1) * 8) fa) i64 (c.stk + (nt + 2) * 8) 0)
          i64 (c.stk + (nt + 3) * 8) 0)) := by
  have _ := Q; unfold VmConst.B at hw; have hfitW := vmConst_fitW hc
  rcases (hst.2.2.2.2.2 (.list etid rem) List.mem_cons_self).1 with ⟨_, _, hremLe⟩
  rw [toBA_size] at hremLe
  have hfbNat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hremLe (Nat.lt_trans hfitW (by decide)))]
  refine ⟨fun hfb0 => ?_, fun hfbNe => ?_⟩
  · have hr0 : rem = 0 := by rw [← hfbNat, hfb0]; rfl
    subst hr0
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (hw ▸ hfuel)
      (List.cons_ne_nil _ _) hrun
      (rfl : vmStep c.r (toBA c.wbs) pos.toNat ks (.list etid 0 :: rest) = _)
    exact ih _ (hw ▸ hlt) _ m ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, rest, ks, emitted,
      fuel - 1, hh, hst', bv64_sub1_eq hsp, hktop, stkEnc_pop hstk, hks, rfl, hf', hrun', hEmit⟩
  · obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 :=
      ⟨rem - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h0 => hfbNe (by subst h0; rfl))).symm⟩
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (hw ▸ hfuel)
      (List.cons_ne_nil _ _) hrun
      (rfl : vmStep c.r (toBA c.wbs) pos.toNat ks (.list etid (k + 1) :: rest) = _)
    have hlenBound' : rest.length + 2 ≤ c.stackCap := by
      have hs := stackDepthOk_length_le _ hst'.2.2.2.1 (fun f hf => (hst'.2.2.2.2.2 f hf).2)
      simp only [List.length_cons] at hs; rw [hc.2.2.2.2.2.1]; exact hs
    obtain ⟨h32, h60, hntNat, hsp1⟩ := stk_push_bounds hc hsp hlenBound'
    rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
    obtain ⟨hs0, hm1⟩ := stk_store_at (idx := 4 * rest.length) (k := 2)
      (v := BitVec.ofNat 64 (k + 1) - 1) htop
      (h3.symm ▸ nat_mul4_add_lt_mul4 (Nat.le_of_succ_le hlenBound') (by decide))
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h60) (by fperm hm)
    obtain ⟨hn0, hn1, hn2, hn3, hlenStk', hm5⟩ := array64_store4_at
      (top := sp <<< (2 : Nat)) (v0 := 0#64) (v1 := BitVec.ofNat 64 etid) (v2 := 0#64) (v3 := 0#64)
      (by rw [List.length_set, h3, hntNat]; exact nat_mul4_add_lt_mul4 hlenBound' (by decide))
      (hntNat.symm ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) h32) hm1
    refine ⟨hs0, hn0, hn1, hn2, hn3, ?_⟩
    have hstk1 : StkEnc (wsStk.set (4 * rest.length + 2) (BitVec.ofNat 64 (k + 1) - 1))
        (.list etid k :: rest) := by
      rw [bv64_ofNat_succ_sub1]; exact stkEnc_set_top_field2 (f' := .list etid k) hstk rfl rfl rfl
    have hstk2 := stkEnc_set4 hstk1 (f := .val etid)
      (by simp only [List.length_set, List.length_cons, h3]; exact Nat.mul_le_mul_left 4 hlenBound')
    simp only [List.length_cons, frameWords] at hstk2; rw [← hntNat] at hstk2
    exact ih _ (hw ▸ hlt) _ _ ⟨wsTape, wsTmp4, _, wsKdescs, wsStmp,
      .val etid :: .list etid k :: rest, ks, emitted, fuel - 1,
      ⟨h1, h2, by rw [hlenStk', List.length_set, h3], h4, h5, by fperm hm5⟩,
      hst', hsp1, hktop, hstk2, hks, rfl, hf', hrun', hEmit⟩

theorem vm_branch_ftag2_struct {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {stid foff rem : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kCall : Tup Val [i64] → Expr Val Cont [i64]}
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff rem :: rest))
    (hsp : sp.toNat = rest.length + 1) (hktop : ktop.toNat = ks.length)
    (htop : top.toNat = 4 * rest.length)
    (hstk : StkEnc wsStk (.struct_ stid foff rem :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.struct_ stid foff rem :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.struct_ stid foff rem :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkCall : ∀ ftid : Val i64,
      (storeOk m i64 (c.stk + (top + 1) * 8) ∧
       let m1 := storeMem m i64 (c.stk + (top + 1) * 8) (BitVec.ofNat 64 foff + 1)
       storeOk m1 i64 (c.stk + (top + 2) * 8) ∧
       let m2 := storeMem m1 i64 (c.stk + (top + 2) * 8) (BitVec.ofNat 64 rem - 1)
       let nt := sp <<< (2 : Nat)
       storeOk m2 i64 (c.stk + nt * 8) ∧
       storeOk (storeMem m2 i64 (c.stk + nt * 8) 0) i64 (c.stk + (nt + 1) * 8) ∧
       storeOk (storeMem (storeMem m2 i64 (c.stk + nt * 8) 0) i64 (c.stk + (nt + 1) * 8) ftid)
         i64 (c.stk + (nt + 2) * 8) ∧
       storeOk (storeMem (storeMem (storeMem m2 i64 (c.stk + nt * 8) 0)
         i64 (c.stk + (nt + 1) * 8) ftid) i64 (c.stk + (nt + 2) * 8) 0)
         i64 (c.stk + (nt + 3) * 8) ∧
       J (sp + 1, pos, ktop, twpos, tnodes, ())
         (storeMem (storeMem (storeMem (storeMem m2 i64 (c.stk + nt * 8) 0)
           i64 (c.stk + (nt + 1) * 8) ftid) i64 (c.stk + (nt + 2) * 8) 0)
           i64 (c.stk + (nt + 3) * 8) 0)) →
      wp Γ Q X (kCall (ftid, ())) m) :
    let fa := BitVec.ofNat 64 foff
    let fb := BitVec.ofNat 64 rem
    (fb = 0 → J (sp - 1, pos, ktop, twpos, tnodes, ()) m) ∧
    (fb ≠ 0 →
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
        (Arg.var c.rom, Arg.var (c.fieldsBoff + (fa <<< (2 : Nat))), ()) kCall) m) := by
  unfold VmConst.B at hw; have hfitW := vmConst_fitW hc
  have hF32 : c.r.fields.size < 2 ^ 32 := (romWf_sizes_lt c.r hc.1).2.2.2.1
  rcases (hst.2.2.2.2.2 (.struct_ stid foff rem) List.mem_cons_self).1 with ⟨_, _, _, _, hfoBd⟩
  have hfbNat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ _) hfoBd) (Nat.lt_trans hF32 (by decide)))]
  have hlenR := encodeRom_toList_length c.r
  refine ⟨fun hfb0 => ?_, fun hfbNe => ?_⟩
  · have hr0 : rem = 0 := by rw [← hfbNat, hfb0]; rfl
    subst hr0
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (hw ▸ hfuel)
      (List.cons_ne_nil _ _) hrun
      (rfl : vmStep c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff 0 :: rest) = _)
    exact ih _ (hw ▸ hlt) _ m ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, rest, ks, emitted,
      fuel - 1, hh, hst', bv64_sub1_eq hsp, hktop, stkEnc_pop hstk, hks, rfl, hf', hrun', hEmit⟩
  · obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 :=
      ⟨rem - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h0 => hfbNe (by subst h0; rfl))).symm⟩
    have hfidx : foff < c.r.fields.size :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hfoBd
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff (k + 1) :: rest) =
        some (pos.toNat, ks, .val (c.r.fields[foff]'hfidx).toNat ::
          .struct_ stid (foff + 1) k :: rest, none) := by
      unfold vmStep; simp only [hfidx, ↓reduceDIte]
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (hw ▸ hfuel)
      (List.cons_ne_nil _ _) hrun hstep
    have hlenBound' : rest.length + 2 ≤ c.stackCap := by
      have hs := stackDepthOk_length_le _ hst'.2.2.2.1 (fun f hf => (hst'.2.2.2.2.2 f hf).2)
      simp only [List.length_cons] at hs; rw [hc.2.2.2.2.2.1]; exact hs
    obtain ⟨h32, h60, hntNat, hsp1⟩ := stk_push_bounds hc hsp hlenBound'
    rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
    have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
    have hfoEndLe : 24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * foff + 4 ≤
        (encodeRom c.r).data.toList.length := by
      rw [hlenR, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.mul_succ 4 foff ▸ Nat.mul_le_mul_left 4 hfidx) _
    have hoffEq : (c.fieldsBoff + (BitVec.ofNat 64 foff <<< (2 : Nat))).toNat =
        24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * foff := by
      have hfoNat : (BitVec.ofNat 64 foff).toNat = foff := by
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hfidx hF32) (by decide))]
      rw [BitVec.toNat_add, hc.2.2.2.2.2.2.2.1, BitVec.toNat_shiftLeft, hfoNat, Nat.shiftLeft_eq,
        Nat.mul_comm foff (2 ^ 2), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
          (Nat.lt_trans hfidx hF32) (by decide)) (by decide))]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hfoEndLe)
        (Nat.lt_trans hfitRL (by decide)))
    refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
        array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
      (by fperm hm) hoffEq hfoEndLe hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_field_u32 c.r hfidx) (hkCall _ ?_)
    obtain ⟨hs1, hm1⟩ := stk_store_at (idx := 4 * rest.length) (k := 1)
      (v := BitVec.ofNat 64 foff + 1) htop
      (h3.symm ▸ nat_mul4_add_lt_mul4 (Nat.le_of_succ_le hlenBound') (by decide))
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h60) (by fperm hm)
    obtain ⟨hs2, hm2⟩ := stk_store_at (idx := 4 * rest.length) (k := 2)
      (v := BitVec.ofNat 64 (k + 1) - 1) htop
      (by rw [List.length_set, h3]
          exact nat_mul4_add_lt_mul4 (Nat.le_of_succ_le hlenBound') (by decide))
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h60) hm1
    obtain ⟨hn0, hn1, hn2, hn3, hlenStk', hm6⟩ := array64_store4_at
      (top := sp <<< (2 : Nat)) (v0 := 0#64)
      (v1 := BitVec.ofNat 64 (c.r.fields[foff]'hfidx).toNat) (v2 := 0#64) (v3 := 0#64)
      (by simp only [List.length_set, h3, hntNat]
          exact nat_mul4_add_lt_mul4 hlenBound' (by decide))
      (hntNat.symm ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) h32) hm2
    refine ⟨hs1, hs2, hn0, hn1, hn2, hn3, ?_⟩
    have hstk1 : StkEnc ((wsStk.set (4 * rest.length + 1) (BitVec.ofNat 64 foff + 1)).set
        (4 * rest.length + 2) (BitVec.ofNat 64 (k + 1) - 1))
        (.struct_ stid (foff + 1) k :: rest) := by
      have hfaAdd : BitVec.ofNat 64 foff + 1 = BitVec.ofNat 64 (foff + 1) :=
        (BitVec.ofNat_add foff 1).symm
      rw [hfaAdd, bv64_ofNat_succ_sub1]
      exact stkEnc_set_top_field12 (f' := .struct_ stid (foff + 1) k) hstk rfl rfl
    have hstk2 := stkEnc_set4 hstk1 (f := .val (c.r.fields[foff]'hfidx).toNat)
      (by simp only [List.length_set, List.length_cons, h3]; exact Nat.mul_le_mul_left 4 hlenBound')
    simp only [List.length_cons, frameWords] at hstk2; rw [← hntNat] at hstk2
    exact ih _ (hw ▸ hlt) _ _ ⟨wsTape, wsTmp4, _, wsKdescs, wsStmp,
      .val (c.r.fields[foff]'hfidx).toNat :: .struct_ stid (foff + 1) k :: rest, ks, emitted,
      fuel - 1, ⟨h1, h2, by rw [hlenStk', List.length_set, List.length_set, h3], h4, h5,
        by fperm hm6⟩, hst', hsp1, hktop, hstk2, hks, rfl, hf', hrun', hEmit⟩

theorem vm_branch_ftag3_map_done {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {mtid foff kbase : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kDup : Tup Val [i64] → Expr Val Cont [i64]}
    (hDUP : Γ.Has "bare_check_no_dup_keys" checkNoDupKeysSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.map mtid foff 0 kbase :: rest))
    (hsp : sp.toNat = rest.length + 1) (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.map mtid foff 0 kbase :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.map mtid foff 0 kbase :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.map mtid foff 0 kbase :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkDup : ∀ res m',
      ((res = 0 → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') ∧
       (res ≠ 0 → J (sp - 1, pos, BitVec.ofNat 64 kbase, twpos, tnodes, ()) m')) →
      wp Γ Q X (kDup (res, ())) m') :
    let fc := BitVec.ofNat 64 kbase
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_check_no_dup_keys"
      (Arg.var c.wire, Arg.var (c.kdescs + (fc <<< (1 : Nat)) * 8), Arg.var c.stmp,
        Arg.var (ktop - fc), ()) kDup) m := by
  unfold VmConst.B at hw; have hfitW := vmConst_fitW hc
  have hkbLe : kbase ≤ ks.length := hst.2.2.2.2.1.1
  have hksLeW : ks.length ≤ c.wbs.length := by
    have hp := hst.1; rw [toBA_size] at hp; exact Nat.le_trans hst.2.1 hp
  have hkbLeW : kbase ≤ c.wbs.length := Nat.le_trans hkbLe hksLeW
  have hkbLt30 : kbase < 2 ^ 30 :=
    Nat.lt_of_le_of_lt hkbLeW (Nat.lt_of_le_of_lt hc.2.2.2.1 (by decide))
  have hfcNat : (BitVec.ofNat 64 kbase).toNat = kbase := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hkbLt30 (by decide))]
  have hkcntNat : (ktop - BitVec.ofNat 64 kbase).toNat = ks.length - kbase := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hktop, hfcNat]; exact hkbLe), hktop, hfcNat]
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  let cap := c.wbs.length - kbase
  have h2kbLe : 2 * kbase ≤ wsKdescs.length := h4.symm ▸ Nat.mul_le_mul_left 2 hkbLeW
  have h2capLe : 2 * cap ≤ wsStmp.length := h5.symm ▸ Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
  have hkdSp := array64_append c.kdescs (wsKdescs.take (2 * kbase)) (wsKdescs.drop (2 * kbase))
  rw [List.take_append_drop, List.length_take_of_le h2kbLe] at hkdSp
  have hstSp := array64_append c.stmp (wsStmp.take (2 * cap)) (wsStmp.drop (2 * cap))
  rw [List.take_append_drop, List.length_take_of_le h2capLe] at hstSp
  have haddrKd : c.kdescs + ((BitVec.ofNat 64 kbase <<< (1 : Nat)) * 8) =
      c.kdescs + BitVec.ofNat 64 (8 * (2 * kbase)) := by
    rw [bv64_shl1_mul8 (hfcNat.symm ▸ hkbLt30), hfcNat]
  have hdropEq : pairsSlice (wsKdescs.drop (2 * kbase)) 0 (ks.length - kbase) = ks.drop kbase := by
    refine List.ext_getElem (by simp only [pairsSlice_length, List.length_drop]) fun i hi1 _ => ?_
    simp only [pairsSlice_length] at hi1; rw [pairsSlice_getElem, List.getElem_drop]
    have hkiLt : kbase + i < ks.length := Nat.add_lt_of_lt_sub' hi1
    have hkiW : kbase + i < c.wbs.length := Nat.lt_of_lt_of_le hkiLt hksLeW
    rw [← pairAt_of_pairsSlice hks hkiLt]; unfold pairAt
    have hdropLen : 2 * (0 + i) + 1 < (wsKdescs.drop (2 * kbase)).length := by
      rw [List.length_drop, h4, Nat.zero_add, ← Nat.mul_sub]
      exact nat_mul2_1_lt (Nat.lt_of_lt_of_le hi1 (Nat.sub_le_sub_right hksLeW kbase))
    rw [getD0_eq_getElem _ (2 * (0 + i)) (Nat.lt_of_succ_lt hdropLen),
        getD0_eq_getElem _ (2 * (0 + i) + 1) hdropLen,
        getD0_eq_getElem _ (2 * (kbase + i)) (h4.symm ▸ nat_mul2_lt hkiW),
        getD0_eq_getElem _ (2 * (kbase + i) + 1) (h4.symm ▸ nat_mul2_1_lt hkiW),
        List.getElem_drop, List.getElem_drop]
    have he0 : 2 * kbase + 2 * (0 + i) = 2 * (kbase + i) := by rw [Nat.zero_add, Nat.mul_add]
    have he1 : 2 * kbase + (2 * (0 + i) + 1) = 2 * (kbase + i) + 1 := by rw [← Nat.add_assoc, he0]
    simp only [he0, he1]
  have hbdSlice : PairsInBounds c.wbs.length
      (pairsSlice (wsKdescs.drop (2 * kbase)) 0 (ks.length - kbase)) := by
    rw [hdropEq]; intro d hd
    have hp := hst.1; rw [toBA_size] at hp
    exact Nat.le_trans (hst.2.2.1 d (List.mem_of_mem_drop hd)) hp
  refine call_check_no_dup_keys hDUP
    (R := bytes c.rom (encodeRom c.r).data.toList ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs (wsKdescs.take (2 * kbase)) ⋆
      array64 (c.stmp + BitVec.ofNat 64 (8 * (2 * cap))) (wsStmp.drop (2 * cap)) ⋆
      array64 c.tail c.wsTail ⋆ c.R)
    (by rw [haddrKd]; rw [hkdSp, hstSp] at hm; rw [← array64_eq_array, ← array64_eq_array]
        fperm hm) hfitW (cap := cap)
    (by rw [List.length_drop, h4, ← Nat.mul_sub]) (List.length_take_of_le h2capLe)
    (by rw [hkcntNat]; exact Nat.sub_le_sub_right hksLeW kbase)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hc.2.2.2.1 (by decide)))
    (by rw [hkcntNat]; exact hbdSlice) fun ds' ts' m1 hds'Len hts'Len hm1 => ?_
  have hmRejoin : VmHeap c wsTape wsTmp4 wsStk (wsKdescs.take (2 * kbase) ++ ds')
      (ts' ++ wsStmp.drop (2 * cap)) m1 := by
    have ha1 := array64_append c.kdescs (wsKdescs.take (2 * kbase)) ds'
    rw [List.length_take_of_le h2kbLe] at ha1
    have ha2 := array64_append c.stmp ts' (wsStmp.drop (2 * cap))
    rw [hts'Len, List.length_take_of_le h2capLe] at ha2
    refine ⟨h1, h2, h3,
      by rw [List.length_append, hds'Len, List.length_take_of_le h2kbLe, List.length_drop,
        Nat.add_sub_of_le h2kbLe, h4],
      by rw [List.length_append, hts'Len, List.length_take_of_le h2capLe, List.length_drop,
        Nat.add_sub_of_le h2capLe, h5], ?_⟩
    rw [haddrKd, ← array64_eq_array, ← array64_eq_array] at hm1; rw [ha1, ha2]; fperm hm1
  rw [hkcntNat, hdropEq]; refine hkDup _ m1 ?_
  cases hnd : hasNoDupsB ((ks.drop kbase).map (wireSlice (toBA c.wbs)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => vmHeap_fail_none hc hRF hmRejoin (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel)
      (List.cons_ne_nil _ _) hrun
      (by unfold vmStep; dsimp only; simp only [hnd, Bool.false_eq_true, ↓reduceIte]),
      fun h => absurd rfl h⟩
  · simp only [↓reduceIte]
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (hw ▸ hfuel)
      (List.cons_ne_nil _ _) hrun
      (by unfold vmStep; dsimp only; simp only [hnd, ↓reduceIte]; rfl)
    have hks' : pairsSlice (wsKdescs.take (2 * kbase) ++ ds') 0 (ks.take kbase).length =
        ks.take kbase := by
      rw [List.length_take_of_le hkbLe]
      refine List.ext_getElem (by simp only [pairsSlice_length, List.length_take_of_le hkbLe])
        fun i hi1 _ => ?_
      simp only [pairsSlice_length] at hi1; rw [pairsSlice_getElem, List.getElem_take]
      have hiKs : i < ks.length := Nat.lt_of_lt_of_le hi1 hkbLe
      have hiW : i < c.wbs.length := Nat.lt_of_lt_of_le hiKs hksLeW
      rw [← pairAt_of_pairsSlice hks hiKs]; unfold pairAt
      have h2i1 : 2 * i + 1 < (wsKdescs.take (2 * kbase)).length :=
        (List.length_take_of_le h2kbLe).symm ▸ nat_mul2_1_lt hi1
      have happ1 : 2 * i + 1 < (wsKdescs.take (2 * kbase) ++ ds').length :=
        Nat.lt_of_lt_of_le h2i1 (List.length_append .. ▸ Nat.le_add_right _ _)
      rw [Nat.zero_add, getD0_eq_getElem _ (2 * i) (Nat.lt_of_succ_lt happ1),
          getD0_eq_getElem _ (2 * i + 1) happ1,
          getD0_eq_getElem _ (2 * i) (h4.symm ▸ nat_mul2_lt hiW),
          getD0_eq_getElem _ (2 * i + 1) (h4.symm ▸ nat_mul2_1_lt hiW),
          List.getElem_append_left (Nat.lt_of_succ_lt h2i1), List.getElem_append_left h2i1,
          List.getElem_take, List.getElem_take]
    exact ih _ (hw ▸ hlt) _ m1 ⟨wsTape, wsTmp4, wsStk,
      wsKdescs.take (2 * kbase) ++ ds', ts' ++ wsStmp.drop (2 * cap), rest, ks.take kbase,
      emitted, fuel - 1, hmRejoin, hst', bv64_sub1_eq hsp,
      by rw [hfcNat, List.length_take_of_le hkbLe], stkEnc_pop hstk, hks',
      rfl, hf', hrun', hEmit⟩

theorem pairsSlice_push_key {wsK : List (BitVec 64)} {ks : List (Nat × Nat)}
    {p0 len0 : BitVec 64}
    (hbd : 2 * ks.length + 1 < wsK.length)
    (hks : pairsSlice wsK 0 ks.length = ks) :
    pairsSlice ((wsK.set (2 * ks.length) p0).set (2 * ks.length + 1) len0) 0 (ks.length + 1) =
      ks ++ [(p0.toNat, len0.toNat)] := by
  rw [pairsSlice_succ, Nat.zero_add, pairAt_set_two_eq hbd]; congr 1
  exact Eq.trans (pairsSlice_ext fun i hi =>
    pairAt_set_two_ne (by rw [Nat.zero_add]; exact Nat.ne_of_lt hi)) hks

/-! ## 4. `ftag == 0` (`.val tid`) Pure Helpers (`<= std3`) -/

theorem romWf_map_fields {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opMap) :
    ∃ hbd : nd.a.toNat + 2 ≤ r.fields.size,
      (r.fields[nd.a.toNat]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_le hbd))).toNat < tid ∧
      (r.fields[nd.a.toNat + 1]'(Nat.lt_of_succ_le hbd)).toNat < tid := by
  have hn := romWf_node hwf htid; rw [hnd] at hn; unfold romNodeWfB at hn
  rw [hopc] at hn; (repeat rw [ite_eq_right (by decide)] at hn); rw [ite_eq_left (by decide)] at hn
  have h2 := (Bool.and_eq_true .. |>.mp hn).2
  by_cases hbd : nd.a.toNat + 2 ≤ r.fields.size
  · simp only [hbd, ↓reduceDIte] at h2
    by_cases hk : (r.fields[nd.a.toNat]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_le hbd))).toNat < tid
    · by_cases hv : (r.fields[nd.a.toNat + 1]'(Nat.lt_of_succ_le hbd)).toNat < tid
      · exact ⟨hbd, hk, hv⟩
      · simp [hk, hv] at h2
    · simp [hk] at h2
  · simp [hbd] at h2

theorem vm_emit_from_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {fs fs' : List VmFrame} {ks ks' : List (Nat × Nat)}
    {emitted : List TapeNode} {tn : TapeNode} {fuel w : Nat}
    {pos sp' pos' ktop' twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]} {Jemit : Cont [i64, i64]}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec) (hc : VmConstOk c) (hRF : VmRetFail c Q)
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
    (hJemit : ∀ tw tn' m', J (sp', pos', ktop', tw, tn', ()) m' → Jemit (tw, tn', ()) m')
    (hk : ∀ res m',
      ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
       (res ≠ 0xFFFFFFFFFFFFFFFF#64 → Jemit (res, tnodes + 1, ()) m')) →
      wp Γ Q X (k (res, ())) m') :
    (c.emitTapeVal ≠ 0 →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
        (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
          Arg.var tn.kind.toBitVec, Arg.var tn.a.toBitVec, Arg.var tn.b.toBitVec, ()) k) m) ∧
    (c.emitTapeVal = 0 → Jemit (twpos, tnodes, ()) m) := by
  unfold VmConst.B at hw
  obtain ⟨hst', hlt, hf', hrun'⟩ :=
    vm_step_advance hc.1 (vmConst_fitW hc) hst (hw ▸ hfuel) hne hrun hstep
  exact vm_emit_and_cont hET hc hRF hh hEmit hrun' hk fun wsTape' twpos' tnodes' m' hh' hEmit' =>
    hJemit twpos' tnodes' m' (ih _ (hw ▸ hlt) _ m'
      ⟨wsTape', wsTmp4, wsStk, wsKdescs, wsStmp, fs', ks', emitted ++ [tn], fuel - 1,
       hh', hst', hsp', hktop', hstk', hks', rfl, hf', hrun', hEmit'⟩)

end

end LeanQbe.T.Frontend.Bare.Vm
