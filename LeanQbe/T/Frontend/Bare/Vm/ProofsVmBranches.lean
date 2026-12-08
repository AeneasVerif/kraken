/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsVmHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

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

theorem vmConst_fitW {c : VmConst} (hc : VmConstOk c) : c.wbs.length < 2 ^ 60 := by
  have := hc.2.2.2.1; omega

theorem vmConst_stackCap_lt {c : VmConst} (hc : VmConstOk c) : c.stackCap < 2 ^ 30 := by
  rcases hc with ⟨_, _, _, _, _, hsc, _, _, _, _, _, hbd, htot, _⟩
  unfold vmScratchWords at hbd; rw [← hsc] at hbd; omega

theorem vmHeap_reassemble {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {m : Mem 64} (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m) :
    let ws' := wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ c.wsTail
    ws'.length = c.totalLen ∧ ws'.take c.tapeWlim = wsTape ∧
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
        array (t := i64) c.work ws' ⋆ c.R) m := by
  rcases hc with ⟨_, _, _, _, _, hsc, _, _, _, _, _, hbd, _, htail⟩
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have hscrEq : vmScratchWords c.r c.wbs.length = 4 + 4 * c.stackCap + 4 * c.wbs.length := by
    unfold vmScratchWords; rw [hsc]
  rw [hscrEq] at hbd htail
  dsimp only [VmConst.tmp4, VmConst.stk, VmConst.kdescs, VmConst.stmp, VmConst.tail] at hm
  obtain ⟨hl, ht, hr⟩ := work_reassemble (work := c.work) (m := m) h1 h2 h3 h4 h5 htail hbd
    (R := bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆ c.R)
    (by framecalc using hm)
  exact ⟨hl, ht, by framecalc using hr⟩

theorem vmHeap_fail_none {c : VmConst} {Q : Post [i64]}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {fs : List VmFrame} {ks : List (Nat × Nat)} {emitted : List TapeNode} {fuel pos : Nat}
    {m : Mem 64}
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hfuel : 0 < fuel) (hne : fs ≠ [])
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos ks fs).map fun (ep, rest) => (ep, emitted ++ rest))
    (hstep : vmStep c.r (toBA c.wbs) pos ks fs = none) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m := by
  obtain ⟨hl, _, hr⟩ := vmHeap_reassemble hc hh
  refine hRF _ m hl hr fun ty hty _ => ?_
  have hfitW : c.wbs.length < 2 ^ 60 := by have := hc.2.2.2.1; omega
  exact vm_step_none_decodeExact_none hc.1 hc.2.2.2.2.1 hty hfitW hfuel hne hrun hstep

/-! ## 2. Small `tmp4`, `stk`, `kdescs`, & ROM Node Helpers (`<= std3`) -/

theorem tmp4_split1 {p : BitVec 64} {ws : List (BitVec 64)} (h : ws.length = 4) :
    ∃ a b c d, ws = [a, b, c, d] ∧
      array64 p ws = (array (t := i64) p [a] ⋆ array64 (p + 8) [b, c, d]) := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h
  refine ⟨a, b, c, d, rfl, ?_⟩
  have h1 := array64_append p [a] [b, c, d]
  simpa [array64_eq_array] using h1

theorem tmp4_split3 {p : BitVec 64} {ws : List (BitVec 64)} (h : ws.length = 4) :
    ∃ a b c d, ws = [a, b, c, d] ∧
      array64 p ws = (array (t := i64) p [a, b, c] ⋆ array64 (p + 24) [d]) := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h
  refine ⟨a, b, c, d, rfl, ?_⟩
  have h1 := array64_append p [a, b, c] [d]
  simpa [array64_eq_array] using h1

theorem bv64_mul8_shl2 {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    ((x <<< (2 : Nat)) * 8) = BitVec.ofNat 64 (8 * (4 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hsh, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv64_mul8_shl2_add {x : BitVec 64} {k : Nat} (hx : x.toNat < 2 ^ 30) (hk : k < 4) :
    (((x <<< (2 : Nat)) + BitVec.ofNat 64 k) * 8) = BitVec.ofNat 64 (8 * (4 * x.toNat + k)) := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((x <<< (2 : Nat)) + BitVec.ofNat 64 k).toNat = 4 * x.toNat + k := by
    rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hadd, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv64_shl2_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv64_shl1_mul8 {x : BitVec 64} (hx : x.toNat < 2 ^ 30) :
    ((x <<< (1 : Nat)) * 8) = BitVec.ofNat 64 (8 * (2 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hsh, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem bv64_mul8_double_vm (x : BitVec 64) :
    (x + x) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

theorem bv64_mul8_double_add1_vm (x : BitVec 64) :
    (x + x + 1) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 1)) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

theorem romWf_union_arms_bd {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opUnion) : nd.a.toNat + 2 * nd.b.toNat ≤ r.tags.size := by
  have hn := romWf_node hwf htid
  rw [hnd] at hn
  unfold romNodeWfB at hn
  simp only [hopc, show (opUnion == opUint) = false by decide,
    show (opUnion == opInt) = false by decide, show (opUnion == opBool) = false by decide,
    show (opUnion == opStr) = false by decide, show (opUnion == opDataVar) = false by decide,
    show (opUnion == opVoid) = false by decide, show (opUnion == opFixed) = false by decide,
    show (opUnion == opEnum) = false by decide, show (opUnion == opOpt) = false by decide,
    show (opUnion == opListVar) = false by decide, show (opUnion == opListFixed) = false by decide,
    show (opUnion == opMap) = false by decide, show (opUnion == opUnion) = true by decide,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
  exact (unionArmsSliceB_props hn.2).2.1

theorem array64_store4_at {base : BitVec 64} {xs : List (BitVec 64)} {top : Val i64}
    {v0 v1 v2 v3 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hbd : top.toNat + 3 < xs.length) (_htop : top.toNat < 2 ^ 32)
    (hm : (array64 base xs ⋆ R) m) :
    let m1 := storeMem m i64 (base + top * 8) v0
    let m2 := storeMem m1 i64 (base + (top + 1) * 8) v1
    let m3 := storeMem m2 i64 (base + (top + 2) * 8) v2
    let m4 := storeMem m3 i64 (base + (top + 3) * 8) v3
    let xs' := (((xs.set top.toNat v0).set (top.toNat + 1) v1).set
      (top.toNat + 2) v2).set (top.toNat + 3) v3
    storeOk m i64 (base + top * 8) ∧
    storeOk m1 i64 (base + (top + 1) * 8) ∧
    storeOk m2 i64 (base + (top + 2) * 8) ∧
    storeOk m3 i64 (base + (top + 3) * 8) ∧
    xs'.length = xs.length ∧
    (array64 base xs' ⋆ R) m4 := by
  have ha0 : base + BitVec.ofNat 64 (8 * top.toNat) = base + top * 8 := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  have ha1 : base + BitVec.ofNat 64 (8 * (top.toNat + 1)) = base + (top + 1) * 8 := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  have ha2 : base + BitVec.ofNat 64 (8 * (top.toNat + 2)) = base + (top + 2) * 8 := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  have ha3 : base + BitVec.ofNat 64 (8 * (top.toNat + 3)) = base + (top + 3) * 8 := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  obtain ⟨h0, hm1⟩ := store_array64 v0 (i := top.toNat) (by omega) hm
  rw [ha0] at h0 hm1
  obtain ⟨h1, hm2⟩ := store_array64 v1 (i := top.toNat + 1) (by simp; omega) hm1
  rw [ha1] at h1 hm2
  obtain ⟨h2, hm3⟩ := store_array64 v2 (i := top.toNat + 2) (by simp; omega) hm2
  rw [ha2] at h2 hm3
  obtain ⟨h3, hm4⟩ := store_array64 v3 (i := top.toNat + 3) (by simp; omega) hm3
  rw [ha3] at h3 hm4
  exact ⟨h0, h1, h2, h3, by simp [List.length_set], hm4⟩

/-- Helper invoking `vm_emit_tape_step` directly from `VmConstOk` + `VmHeap`. -/
theorem vm_emit_and_cont {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {emitted : List TapeNode} {tn : TapeNode} {fs' : List VmFrame} {ks' : List (Nat × Nat)}
    {twpos tnodes : Val i64} {fuel pos' : Nat} {m : Mem 64}
    {Jcont : Tup Val [i64, i64] → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos' ks' fs').map fun (ep, rest) =>
        (ep, (emitted ++ [tn]) ++ rest))
    (hk : ∀ res m',
      ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
       (res ≠ 0xFFFFFFFFFFFFFFFF#64 → Jcont (res, tnodes + 1, ()) m')) →
      wp Γ Q X (k (res, ())) m')
    (hNext : ∀ wsTape' twpos' tnodes' m',
      VmHeap c wsTape' wsTmp4 wsStk wsKdescs wsStmp m' →
      VmEmitInv c wsTape' twpos' tnodes' (emitted ++ [tn]) →
      Jcont (twpos', tnodes', ()) m') :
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
  refine vm_emit_tape_step (r := c.r) (wbs := c.wbs) (romBs := (encodeRom c.r).data.toList)
    (wsTape := wsTape) (wsTmp4 := wsTmp4) (wsStk := wsStk) (wsKdescs := wsKdescs)
    (wsStmp := wsStmp) (wsTail := c.wsTail) (emitted := emitted) (tn := tn)
    (fs' := fs') (ks' := ks') (rom := c.rom) (wire := c.wire) (work := c.work)
    (twpos := twpos) (twlim := c.twlim) (tnodes := tnodes) (emitTapeVal := c.emitTapeVal)
    (workWords := c.workWords) (rootTid := c.rootTid) (stackCap := c.stackCap)
    (tapeWlim := c.tapeWlim) (totalLen := c.totalLen) (fuel := fuel) (pos' := pos')
    (R := c.R) (m := m) (Jcont := Jcont) (k := k)
    hET hm hwf hroot (by omega) h1 h2 h3 h4 h5 htail hbd htot hww htwlim htapeDef hEmit hrun hk
    hRF (fun wsTape' twpos' tnodes' m' hlen' hm' hEm' =>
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
  have _ := Q
  unfold VmConst.B at hw
  have hfitW := vmConst_fitW hc
  have hwfE := (hst.2.2.2.2.2 (.list etid rem) List.mem_cons_self).1
  rcases hwfE with ⟨_, _, hremLe⟩
  rw [toBA_size] at hremLe
  have hrem64 : rem < 2 ^ 64 := by have := hc.2.2.2.1; omega
  have hfbNat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem64]
  have hlenBound : rest.length + 1 ≤ c.stackCap := by
    have hs := stackDepthOk_length_le (.list etid rem :: rest) hst.2.2.2.1
      (fun f hf => (hst.2.2.2.2.2 f hf).2)
    simp only [List.length_cons] at hs; rw [hc.2.2.2.2.2.1]; exact hs
  have hscLt := vmConst_stackCap_lt hc
  refine ⟨fun hfb0 => ?_, fun hfbNe => ?_⟩
  · have hr0 : rem = 0 := by rw [← hfbNat, hfb0]; rfl
    subst hr0
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.list etid 0 :: rest) =
        some (pos.toNat, ks, rest, none) := rfl
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (by omega)
      (List.cons_ne_nil _ _) hrun hstep
    have hsp1 : (sp - 1).toNat = rest.length := by bv_omega
    exact ih _ (by unfold VmConst.B; omega) _ m ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, rest,
      ks, emitted, fuel - 1, hh, hst', hsp1, hktop, stkEnc_pop hstk, hks, rfl, hf', hrun', hEmit⟩
  · have hrPos : 0 < rem := by
      by_cases h0 : rem = 0
      · exact absurd (by subst h0; rfl) hfbNe
      · omega
    obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.list etid (k + 1) :: rest) =
        some (pos.toNat, ks, .val etid :: .list etid k :: rest, none) := rfl
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (by omega)
      (List.cons_ne_nil _ _) hrun hstep
    have hlenBound' : rest.length + 2 ≤ c.stackCap := by
      have hs := stackDepthOk_length_le (.val etid :: .list etid k :: rest) hst'.2.2.2.1
        (fun f hf => (hst'.2.2.2.2.2 f hf).2)
      simp only [List.length_cons] at hs; rw [hc.2.2.2.2.2.1]; exact hs
    rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
    have hmStk : (array64 c.stk wsStk ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by framecalc using hm
    have hfbSub : BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; bv_omega
    obtain ⟨hs0, hm1⟩ := store_array64 (BitVec.ofNat 64 (k + 1) - 1)
      (i := 4 * rest.length + 2) (by omega) hmStk
    have ha0 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length + 2)) = c.stk + (top + 2) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [ha0] at hs0 hm1
    have hntNat : (sp <<< (2 : Nat)).toNat = 4 * (rest.length + 1) := by
      rw [bv64_shl2_toNat (by omega), hsp]
    obtain ⟨hn0, hn1, hn2, hn3, hlenStk', hm5⟩ := array64_store4_at
      (top := sp <<< (2 : Nat)) (v0 := 0#64) (v1 := BitVec.ofNat 64 etid) (v2 := 0#64)
      (v3 := 0#64) (by rw [List.length_set, h3, hntNat]; omega) (by rw [hntNat]; omega) hm1
    refine ⟨hs0, hn0, hn1, hn2, hn3, ?_⟩
    have hstk1 : StkEnc (wsStk.set (4 * rest.length + 2) (BitVec.ofNat 64 (k + 1) - 1))
        (.list etid k :: rest) := by
      rw [hfbSub]
      exact stkEnc_set_top_field2 (f' := .list etid k) hstk rfl rfl rfl
    have hstk2 := stkEnc_set4 hstk1 (f := .val etid) (by simp [List.length_set, h3]; omega)
    simp only [List.length_cons, frameWords] at hstk2
    rw [← hntNat] at hstk2
    have hsp1 : (sp + 1).toNat = rest.length + 2 := by bv_omega
    exact ih _ (by unfold VmConst.B; omega) _ _ ⟨wsTape, wsTmp4, _, wsKdescs, wsStmp,
      .val etid :: .list etid k :: rest, ks, emitted, fuel - 1,
      ⟨h1, h2, by rw [hlenStk', List.length_set, h3], h4, h5, by framecalc using hm5⟩,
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
  unfold VmConst.B at hw
  have hfitW := vmConst_fitW hc
  have hF32 : c.r.fields.size < 2 ^ 32 := (romWf_sizes_lt c.r hc.1).2.2.2.1
  have hwfS := (hst.2.2.2.2.2 (.struct_ stid foff rem) List.mem_cons_self).1
  rcases hwfS with ⟨_, _, _, _, hfoBd⟩
  have hfbNat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfaNat : (BitVec.ofNat 64 foff).toNat = foff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hscLt := vmConst_stackCap_lt hc
  have hlenR : (encodeRom c.r).data.toList.length =
      24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * c.r.fields.size :=
    encodeRom_toList_length c.r
  refine ⟨fun hfb0 => ?_, fun hfbNe => ?_⟩
  · have hr0 : rem = 0 := by rw [← hfbNat, hfb0]; rfl
    subst hr0
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff 0 :: rest) =
        some (pos.toNat, ks, rest, none) := rfl
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (by omega)
      (List.cons_ne_nil _ _) hrun hstep
    have hsp1 : (sp - 1).toNat = rest.length := by bv_omega
    exact ih _ (by unfold VmConst.B; omega) _ m ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, rest,
      ks, emitted, fuel - 1, hh, hst', hsp1, hktop, stkEnc_pop hstk, hks, rfl, hf', hrun', hEmit⟩
  · have hrPos : 0 < rem := by
      by_cases h0 : rem = 0
      · exact absurd (by subst h0; rfl) hfbNe
      · omega
    obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
    have hfidx : foff < c.r.fields.size := by omega
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff (k + 1) :: rest) =
        some (pos.toNat, ks, .val (c.r.fields[foff]'hfidx).toNat ::
          .struct_ stid (foff + 1) k :: rest, none) := by
      unfold vmStep; simp only [hfidx, ↓reduceDIte]
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (by omega)
      (List.cons_ne_nil _ _) hrun hstep
    have hlenBound' : rest.length + 2 ≤ c.stackCap := by
      have hs := stackDepthOk_length_le _ hst'.2.2.2.1 (fun f hf => (hst'.2.2.2.2.2 f hf).2)
      simp only [List.length_cons] at hs; rw [hc.2.2.2.2.2.1]; exact hs
    rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
    have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
    have hoffEq : (c.fieldsBoff + (BitVec.ofNat 64 foff <<< (2 : Nat))).toNat =
        24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * foff := by
      have hsh : (BitVec.ofNat 64 foff <<< (2 : Nat)).toNat = 4 * foff := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, hfaNat,
          Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, hc.2.2.2.2.2.2.2.1, hsh, Nat.mod_eq_of_lt (by omega)]
    refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
        array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
      (by framecalc using hm) hoffEq (by omega) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_field_u32 c.r hfidx) ?_
    refine hkCall _ ?_
    have hmStk : (array64 c.stk wsStk ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by framecalc using hm
    have hfaAdd : BitVec.ofNat 64 foff + 1 = BitVec.ofNat 64 (foff + 1) := by
      apply BitVec.eq_of_toNat_eq; bv_omega
    have hfbSub : BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; bv_omega
    obtain ⟨hs1, hm1⟩ := store_array64 (BitVec.ofNat 64 foff + 1)
      (i := 4 * rest.length + 1) (by omega) hmStk
    have ha1 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length + 1)) = c.stk + (top + 1) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [ha1] at hs1 hm1
    obtain ⟨hs2, hm2⟩ := store_array64 (BitVec.ofNat 64 (k + 1) - 1)
      (i := 4 * rest.length + 2) (by simp; omega) hm1
    have ha2 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length + 2)) = c.stk + (top + 2) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [ha2] at hs2 hm2
    have hntNat : (sp <<< (2 : Nat)).toNat = 4 * (rest.length + 1) := by
      rw [bv64_shl2_toNat (by omega), hsp]
    obtain ⟨hn0, hn1, hn2, hn3, hlenStk', hm6⟩ := array64_store4_at
      (top := sp <<< (2 : Nat)) (v0 := 0#64)
      (v1 := BitVec.ofNat 64 (c.r.fields[foff]'hfidx).toNat) (v2 := 0#64) (v3 := 0#64)
      (by simp [List.length_set, h3, hntNat]; omega) (by rw [hntNat]; omega) hm2
    refine ⟨hs1, hs2, hn0, hn1, hn2, hn3, ?_⟩
    have hstk1 : StkEnc ((wsStk.set (4 * rest.length + 1) (BitVec.ofNat 64 foff + 1)).set
        (4 * rest.length + 2) (BitVec.ofNat 64 (k + 1) - 1))
        (.struct_ stid (foff + 1) k :: rest) := by
      rw [hfaAdd, hfbSub]
      exact stkEnc_set_top_field12 (f' := .struct_ stid (foff + 1) k) hstk rfl rfl
    have hstk2 := stkEnc_set4 hstk1 (f := .val (c.r.fields[foff]'hfidx).toNat)
      (by simp [List.length_set, h3]; omega)
    simp only [List.length_cons, frameWords] at hstk2
    rw [← hntNat] at hstk2
    have hsp1 : (sp + 1).toNat = rest.length + 2 := by bv_omega
    exact ih _ (by unfold VmConst.B; omega) _ _ ⟨wsTape, wsTmp4, _, wsKdescs, wsStmp,
      .val (c.r.fields[foff]'hfidx).toNat :: .struct_ stid (foff + 1) k :: rest, ks, emitted,
      fuel - 1, ⟨h1, h2, by rw [hlenStk', List.length_set, List.length_set, h3], h4, h5,
        by framecalc using hm6⟩, hst', hsp1, hktop, hstk2, hks, rfl, hf', hrun', hEmit⟩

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
  unfold VmConst.B at hw
  have hfitW := vmConst_fitW hc
  have hkbLe : kbase ≤ ks.length := hst.2.2.2.2.1.1
  have hksLeW : ks.length ≤ c.wbs.length := by
    have hposLe := hst.1; have hkl := hst.2.1; rw [toBA_size] at hposLe; omega
  have hfcNat : (BitVec.ofNat 64 kbase).toNat = kbase := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.2.2.2.1; omega)]
  have hkcntNat : (ktop - BitVec.ofNat 64 kbase).toNat = ks.length - kbase := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hktop, hfcNat]; exact hkbLe), hktop, hfcNat]
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  let cap := c.wbs.length - kbase
  have hkdSp : array64 c.kdescs wsKdescs =
      (array64 c.kdescs (wsKdescs.take (2 * kbase)) ⋆
       array64 (c.kdescs + BitVec.ofNat 64 (8 * (2 * kbase))) (wsKdescs.drop (2 * kbase))) := by
    have h := array64_append c.kdescs (wsKdescs.take (2 * kbase)) (wsKdescs.drop (2 * kbase))
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h; exact h
  have hstSp : array64 c.stmp wsStmp =
      (array64 c.stmp (wsStmp.take (2 * cap)) ⋆
       array64 (c.stmp + BitVec.ofNat 64 (8 * (2 * cap))) (wsStmp.drop (2 * cap))) := by
    have h := array64_append c.stmp (wsStmp.take (2 * cap)) (wsStmp.drop (2 * cap))
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h; exact h
  have haddrKd : c.kdescs + ((BitVec.ofNat 64 kbase <<< (1 : Nat)) * 8) =
      c.kdescs + BitVec.ofNat 64 (8 * (2 * kbase)) := by
    rw [bv64_shl1_mul8 (by rw [hfcNat]; have := hc.2.2.2.1; omega), hfcNat]
  have hdropEq : pairsSlice (wsKdescs.drop (2 * kbase)) 0 (ks.length - kbase) = ks.drop kbase := by
    apply List.ext_getElem
    · simp [pairsSlice_length]
    · intro i hi1 _
      simp only [pairsSlice_length] at hi1
      rw [pairsSlice_getElem, List.getElem_drop]
      have hg : pairAt wsKdescs (kbase + i) = ks[kbase + i]'(by omega) := by
        have h := congrArg (fun l => l[kbase + i]?) hks
        rw [List.getElem?_eq_getElem (by rw [pairsSlice_length]; omega),
            List.getElem?_eq_getElem (by omega)] at h
        simp only [Option.some.injEq, pairsSlice_getElem, Nat.zero_add] at h; exact h
      rw [← hg]; unfold pairAt
      rw [getD0_eq_getElem _ (2 * (0 + i)) (by simp [h4]; omega),
          getD0_eq_getElem _ (2 * (0 + i) + 1) (by simp [h4]; omega),
          getD0_eq_getElem _ (2 * (kbase + i)) (by omega),
          getD0_eq_getElem _ (2 * (kbase + i) + 1) (by omega),
          List.getElem_drop, List.getElem_drop]
      simp only [show 2 * kbase + 2 * (0 + i) = 2 * (kbase + i) by omega,
        show 2 * kbase + (2 * (0 + i) + 1) = 2 * (kbase + i) + 1 by omega]
  have hbdSlice : PairsInBounds c.wbs.length
      (pairsSlice (wsKdescs.drop (2 * kbase)) 0 (ks.length - kbase)) := by
    rw [hdropEq]; intro d hd
    have hle := hst.2.2.1 d (List.mem_of_mem_drop hd)
    have hp := hst.1; rw [toBA_size] at hp; omega
  have hmSplit : (bytes c.wire c.wbs ⋆
      array (t := i64) (c.kdescs + (BitVec.ofNat 64 kbase <<< (1 : Nat)) * 8)
        (wsKdescs.drop (2 * kbase)) ⋆
      array (t := i64) c.stmp (wsStmp.take (2 * cap)) ⋆
      (bytes c.rom (encodeRom c.r).data.toList ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆
        array64 c.kdescs (wsKdescs.take (2 * kbase)) ⋆
        array64 (c.stmp + BitVec.ofNat 64 (8 * (2 * cap))) (wsStmp.drop (2 * cap)) ⋆
        array64 c.tail c.wsTail ⋆ c.R)) m := by
    rw [haddrKd]; rw [hkdSp, hstSp] at hm; framecalc using hm
  refine call_check_no_dup_keys hDUP hmSplit hfitW (cap := cap) (by simp [h4, cap]; omega)
    (by simp [h5, cap]) (by rw [hkcntNat]; omega) (by have := hc.2.2.2.1; omega)
    (by rw [hkcntNat]; exact hbdSlice) ?_
  intro ds' ts' m1 hds'Len hts'Len hm1
  have hmRejoin : VmHeap c wsTape wsTmp4 wsStk (wsKdescs.take (2 * kbase) ++ ds')
      (ts' ++ wsStmp.drop (2 * cap)) m1 := by
    have hkdLen' : (wsKdescs.take (2 * kbase) ++ ds').length = 2 * c.wbs.length := by
      rw [List.length_append, hds'Len]; simp [h4]; omega
    have hstLen' : (ts' ++ wsStmp.drop (2 * cap)).length = 2 * c.wbs.length := by
      rw [List.length_append, hts'Len]; simp [h5, cap]; omega
    refine ⟨h1, h2, h3, hkdLen', hstLen', ?_⟩
    have ha1 := array64_append c.kdescs (wsKdescs.take (2 * kbase)) ds'
    rw [List.length_take, Nat.min_eq_left (by omega)] at ha1
    have ha2 := array64_append c.stmp ts' (wsStmp.drop (2 * cap))
    rw [hts'Len, List.length_take, Nat.min_eq_left (by omega)] at ha2
    rw [haddrKd] at hm1; rw [ha1, ha2]; framecalc using hm1
  rw [hkcntNat, hdropEq]
  refine hkDup _ m1 ?_
  cases hnd : hasNoDupsB ((ks.drop kbase).map (wireSlice (toBA c.wbs)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.map mtid foff 0 kbase :: rest) = none := by
      unfold vmStep; dsimp only; simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    exact vmHeap_fail_none hc hRF hmRejoin (by omega) (List.cons_ne_nil _ _) hrun hstep
  · simp only [↓reduceIte]
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.map mtid foff 0 kbase :: rest) =
        some (pos.toNat, ks.take kbase, rest, none) := by
      unfold vmStep; dsimp only; simp only [hnd, ↓reduceIte]
    obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 hfitW hst (by omega)
      (List.cons_ne_nil _ _) hrun hstep
    have hks' : pairsSlice (wsKdescs.take (2 * kbase) ++ ds') 0 (ks.take kbase).length =
        ks.take kbase := by
      rw [List.length_take, Nat.min_eq_left hkbLe]
      apply List.ext_getElem
      · simp [pairsSlice_length, hkbLe]
      · intro i hi1 _
        simp only [pairsSlice_length] at hi1
        rw [pairsSlice_getElem, List.getElem_take]
        have hg : pairAt wsKdescs i = ks[i]'(by omega) := by
          have h := congrArg (fun l => l[i]?) hks
          rw [List.getElem?_eq_getElem (by rw [pairsSlice_length]; omega),
              List.getElem?_eq_getElem (by omega)] at h
          simp only [Option.some.injEq, pairsSlice_getElem, Nat.zero_add] at h; exact h
        rw [← hg]; unfold pairAt
        rw [getD0_eq_getElem _ (2 * (0 + i)) (by simp [h4]; omega),
            getD0_eq_getElem _ (2 * (0 + i) + 1) (by simp [h4]; omega),
            getD0_eq_getElem _ (2 * i) (by omega),
            getD0_eq_getElem _ (2 * i + 1) (by omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_take, List.getElem_take]
        simp
    have hsp1 : (sp - 1).toNat = rest.length := by bv_omega
    exact ih _ (by unfold VmConst.B; omega) _ m1 ⟨wsTape, wsTmp4, wsStk,
      wsKdescs.take (2 * kbase) ++ ds', ts' ++ wsStmp.drop (2 * cap), rest, ks.take kbase,
      emitted, fuel - 1, hmRejoin, hst', hsp1,
      by rw [hfcNat, List.length_take, Nat.min_eq_left hkbLe], stkEnc_pop hstk, hks',
      rfl, hf', hrun', hEmit⟩

theorem pairsSlice_push_key {wsK : List (BitVec 64)} {ks : List (Nat × Nat)}
    {p0 len0 : BitVec 64}
    (hbd : 2 * ks.length + 1 < wsK.length)
    (hks : pairsSlice wsK 0 ks.length = ks) :
    pairsSlice ((wsK.set (2 * ks.length) p0).set (2 * ks.length + 1) len0) 0 (ks.length + 1) =
      ks ++ [(p0.toNat, len0.toNat)] := by
  rw [pairsSlice_succ, Nat.zero_add, pairAt_set_two_eq hbd]
  congr 1
  exact Eq.trans (pairsSlice_ext fun i hi => pairAt_set_two_ne (by omega)) hks

/-! ## 4. `ftag == 0` (`.val tid`) Pure Helpers (`<= std3`) -/

theorem romWf_opt_child {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opOpt ∨ nd.opc = opListVar ∨ nd.opc = opListFixed) :
    nd.a.toNat < tid ∧ nd.a.toNat < r.nodes.size := by
  have hn := romWf_node hwf htid
  rw [hnd] at hn
  unfold romNodeWfB at hn
  rcases hopc with h | h | h
  · simp only [h, show (opOpt == opUint) = false by decide, show (opOpt == opInt) = false by decide,
      show (opOpt == opBool) = false by decide, show (opOpt == opStr) = false by decide,
      show (opOpt == opDataVar) = false by decide, show (opOpt == opVoid) = false by decide,
      show (opOpt == opFixed) = false by decide, show (opOpt == opEnum) = false by decide,
      beq_self_eq_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
    by_cases h1 : nd.a.toNat < tid
    · exact ⟨h1, by omega⟩
    · simp [h1] at hn
  · simp only [h, show (opListVar == opUint) = false by decide,
      show (opListVar == opInt) = false by decide, show (opListVar == opBool) = false by decide,
      show (opListVar == opStr) = false by decide, show (opListVar == opDataVar) = false by decide,
      show (opListVar == opVoid) = false by decide, show (opListVar == opFixed) = false by decide,
      show (opListVar == opEnum) = false by decide, show (opListVar == opOpt) = false by decide,
      beq_self_eq_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
    by_cases h1 : nd.a.toNat < tid
    · exact ⟨h1, by omega⟩
    · simp [h1] at hn
  · simp only [h, show (opListFixed == opUint) = false by decide,
      show (opListFixed == opInt) = false by decide,
      show (opListFixed == opBool) = false by decide,
      show (opListFixed == opStr) = false by decide,
      show (opListFixed == opDataVar) = false by decide,
      show (opListFixed == opVoid) = false by decide,
      show (opListFixed == opFixed) = false by decide,
      show (opListFixed == opEnum) = false by decide,
      show (opListFixed == opOpt) = false by decide,
      show (opListFixed == opListVar) = false by decide,
      beq_self_eq_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
    by_cases h1 : nd.a.toNat < tid
    · exact ⟨h1, by omega⟩
    · simp [h1] at hn

theorem romWf_map_fields {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opMap) :
    ∃ hbd : nd.a.toNat + 2 ≤ r.fields.size,
      (r.fields[nd.a.toNat]'(by omega)).toNat < tid ∧
      (r.fields[nd.a.toNat + 1]'(by omega)).toNat < tid := by
  have hn := romWf_node hwf htid
  rw [hnd] at hn
  unfold romNodeWfB at hn
  simp only [hopc, show (opMap == opUint) = false by decide,
    show (opMap == opInt) = false by decide, show (opMap == opBool) = false by decide,
    show (opMap == opStr) = false by decide, show (opMap == opDataVar) = false by decide,
    show (opMap == opVoid) = false by decide, show (opMap == opFixed) = false by decide,
    show (opMap == opEnum) = false by decide, show (opMap == opOpt) = false by decide,
    show (opMap == opListVar) = false by decide, show (opMap == opListFixed) = false by decide,
    beq_self_eq_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
  by_cases hbd : nd.a.toNat + 2 ≤ r.fields.size
  · simp only [hbd, ↓reduceDIte] at hn
    by_cases hk : (r.fields[nd.a.toNat]'(by omega)).toNat < tid
    · by_cases hv : (r.fields[nd.a.toNat + 1]'(by omega)).toNat < tid
      · exact ⟨hbd, hk, hv⟩
      · simp [hk, hv] at hn
    · simp [hk] at hn
  · simp [hbd] at hn

theorem vm_emit_from_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {fs fs' : List VmFrame} {ks ks' : List (Nat × Nat)}
    {emitted : List TapeNode} {tn : TapeNode} {fuel w : Nat}
    {pos sp' pos' ktop' twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {Jemit : Cont [i64, i64]}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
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
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst (by omega) hne
    hrun hstep
  refine vm_emit_and_cont hET hc hRF hh hEmit hrun' hk ?_
  intro wsTape' twpos' tnodes' m' hh' hEmit'
  exact hJemit twpos' tnodes' m' (ih _ (by unfold VmConst.B; omega) _ m'
    ⟨wsTape', wsTmp4, wsStk, wsKdescs, wsStmp, fs', ks', emitted ++ [tn], fuel - 1,
     hh', hst', hsp', hktop', hstk', hks', rfl, hf', hrun', hEmit'⟩)

end

end LeanQbe.T.Frontend.Bare.Vm
