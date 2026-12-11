/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.CompileSound
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas

/-!
# Verified MiniRust Examples & Arch-Free `QbeUnit` (`MiniRust.Examples`)

Builds all four end-to-end verified MiniRust examples (`mrCheckedAdd`, `mrSumArray`,
`mrMutRefSwap`, and `mrOptionAdd`) exercising checked arithmetic with `panic=abort`, pointer loops,
stack-allocated locals, mutable references (`&mut local`), `StorageLive`/`StorageDead`, and Rust
`Option<u64>` enums (`SetDiscriminant`, `Downcast`, `readDiscriminant`, `switchInt`), and packages
all four into an arch-free `LeanQbe.T.Native.QbeUnit` (`miniRustDemoUnit`) ready for closed
x86-64 / AArch64 machine-code realization via `qbe_realize` (`<= std3`, `0` sorry, `0` warnings):

1. `mr_checked_add`: checked `u64` addition (`panic=abort` / trap on overflow).
2. `mr_sum_array`: loop summing `u64` words from an input byte buffer.
3. `mr_mut_ref_swap`: stack locals `x, y : u64`, `&mut x` / `&mut y` swap via pointers,
   `StorageLive`/`StorageDead`.
4. `mr_option_add`: stack-allocated Rust `Option<u64>` enum with `SetDiscriminant`, `Downcast`,
   `readDiscriminant`, and `switchInt` tag dispatch.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

public section

/-! ## 1. Single-Allocation `MrMem` & `MemRel` Helpers -/

/-- Single live block allocation at `base` holding `bs : List MrByte`. -/
@[expose] def mrMemSingle (base : BitVec 64) (bs : List MrByte) : MrMem :=
  ⟨[⟨0, base, bs, true⟩], 1⟩

private theorem memRel_empty (km : Mem 64) : MemRel MrMem.empty km :=
  ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩

private theorem memRel_single_of_sep_At {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {km : Mem 64}
    (hfit : base.toNat + bs.length < 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) km) :
    MemRel (mrMemSingle base (initBytes bs)) km := by
  obtain ⟨m1, m2, hm_eq, hd, rfl, _⟩ := sep_iff.mp hm
  subst hm_eq
  refine ⟨by simp only [mrMemSingle, List.map_cons, List.map_nil, List.nodup_cons,
    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self], ?_, ?_⟩
  · intro a ha
    simp only [mrMemSingle, List.mem_singleton] at ha
    subst ha
    refine fun _ => ⟨by simpa only [initBytes, List.length_map] using hfit, fun i hi => ?_⟩
    have hi' : i < bs.length := by simpa only [initBytes, List.length_map] using hi
    have hlen : bs.length ≤ 2 ^ 64 := by omega
    have hmem : base + BitVec.ofNat 64 i ∈ bs.At base :=
      (mem_At_iff bs base _).mpr ⟨i, hi', rfl⟩
    have hnot : base + BitVec.ofNat 64 i ∉ m2 := fun h2 =>
      (ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmem, h2⟩)
    have hget : (bs.At base ∪ m2).get? (base + BitVec.ofNat 64 i) = some bs[i] := by
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hnot, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
        get?_At_idx bs base i (Nat.lt_of_lt_of_le hi' hlen) hlen, List.getElem?_eq_getElem hi']
    refine ⟨⟨bs[i], hget⟩, fun b hb => ?_⟩
    simp only [initBytes, List.getElem_map, MrByte.init.injEq] at hb
    rw [← hb]; exact hget
  · intro a₁ a₂ h1 h2 _ _ hne
    simp only [mrMemSingle, List.mem_singleton] at h1 h2
    subst h1; subst h2; exact absurd rfl hne

private theorem mrMemSingle_inAlloc {base : BitVec 64} {bs : List MrByte} {off len : Nat}
    (hfit : base.toNat + bs.length < 2 ^ 64) (hb : off + len ≤ bs.length) :
    MrMem.inAlloc ⟨0, base, bs, true⟩ (base + BitVec.ofNat 64 off) len = true := by
  have hadd : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  delta MrMem.inAlloc
  dsimp only
  rw [hadd]
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem mrMemSingle_storeBytes {base : BitVec 64} {bs : List MrByte}
    {off : Nat} {newBs : List UInt8}
    (hfit : base.toNat + bs.length < 2 ^ 64) (hb : off + newBs.length ≤ bs.length) :
    (mrMemSingle base bs).storeBytes (base + BitVec.ofNat 64 off) newBs =
      some (mrMemSingle base (MrMem.writeSlice bs off newBs)) := by
  have hin := mrMemSingle_inAlloc hfit hb
  have hsub : (base + BitVec.ofNat 64 off).toNat - base.toNat = off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hfind : [MrAlloc.mk 0 base bs true].find?
      (fun a => MrMem.inAlloc a (base + BitVec.ofNat 64 off) newBs.length) =
      some ⟨0, base, bs, true⟩ := by
    rw [List.find?_cons, hin]
  delta mrMemSingle MrMem.storeBytes
  dsimp only
  rw [hfind]
  dsimp only
  rw [hsub]
  rfl

private theorem mrMemSingle_loadBytes {base : BitVec 64} {bs : List MrByte}
    {off n : Nat} {out : List UInt8}
    (hfit : base.toNat + bs.length < 2 ^ 64) (hb : off + n ≤ bs.length)
    (hslice : (bs.drop off).take n = initBytes out) (hout : out.length = n) :
    (mrMemSingle base bs).loadBytes (base + BitVec.ofNat 64 off) n = some out := by
  have hin := mrMemSingle_inAlloc hfit hb
  have hsub : (base + BitVec.ofNat 64 off).toNat - base.toNat = off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hfind : [MrAlloc.mk 0 base bs true].find?
      (fun a => MrMem.inAlloc a (base + BitVec.ofNat 64 off) n) =
      some ⟨0, base, bs, true⟩ := by
    rw [List.find?_cons, hin]
  have hread : MrMem.readSlice bs off n = some out := by
    delta MrMem.readSlice
    rw [hslice, readInitBytes_initBytes]
  delta mrMemSingle MrMem.loadBytes
  dsimp only
  rw [hfind]
  dsimp only
  rw [hsub, hread]
  dsimp only
  rw [hout]
  change (if (n == n) = true then some out else none) = some out
  rw [beq_self_eq_true]
  rfl

private theorem writeSlice_read_self {bs : List MrByte} {off : Nat} {newBs : List UInt8}
    (hb : off + newBs.length ≤ bs.length) :
    ((MrMem.writeSlice bs off newBs).drop off).take newBs.length = initBytes newBs := by
  unfold MrMem.writeSlice
  have h1 : (bs.take off).length = off := by simp only [List.length_take]; omega
  rw [List.append_assoc, List.drop_append, h1, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by omega), List.nil_append, List.take_append,
    List.take_of_length_le (by simp only [initBytes, List.length_map]; exact Nat.le_refl _)]
  simp only [initBytes, List.length_map, Nat.sub_self, List.take_zero, List.append_nil]

private theorem writeSlice_read_left {bs : List MrByte} {off1 n1 off2 : Nat} {newBs : List UInt8}
    (hle : off1 + n1 ≤ off2) (h2 : off2 ≤ bs.length) :
    ((MrMem.writeSlice bs off2 newBs).drop off1).take n1 = (bs.drop off1).take n1 := by
  unfold MrMem.writeSlice
  rw [List.append_assoc,
    List.drop_append_of_le_length (by simp only [List.length_take]; omega)]
  have hlen : ((bs.take off2).drop off1).length = off2 - off1 := by
    simp only [List.length_drop, List.length_take]; omega
  rw [List.take_append_of_le_length (by omega)]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- Decode a byte list into little-endian 64-bit words (8 bytes per word). -/
@[expose] def decodeU64Words : List UInt8 → List (BitVec 64)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      (match decodeInt .b64 [b0, b1, b2, b3, b4, b5, b6, b7] with
       | some w => w
       | none => 0#64) :: decodeU64Words rest
  | _ => []

private theorem loadMrVal_int {tgt : TargetSpec} {m : MrMem} {it : IntType}
    {addr : BitVec 64} {bs : List UInt8} {bv : BitVec it.bits}
    (hld : m.loadBytes addr it.bytes = some bs) (hdec : decodeInt it.size bs = some bv) :
    loadMrVal tgt m (.int it) addr = some (.int it bv) := by
  change (m.loadBytes addr it.bytes).bind
    (fun bs => (decodeInt it.size bs).map (MrVal.int it)) = _
  rw [hld]
  change (decodeInt it.size bs).map (MrVal.int it) = _
  rw [hdec]
  rfl

private theorem evalValue_constInt (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (it : IntType) (v : BitVec it.bits) :
    evalValue tgt env mem (.constInt it v) = some (.int it v) := by rw [evalValue]

private theorem evalValue_load (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (p : PlaceExpr) :
    evalValue tgt env mem (.load p) = evalPlaceLoad tgt env mem p := by rw [evalValue]

private theorem evalValue_binOp (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (op : BinOp) (e1 e2 : ValueExpr) :
    evalValue tgt env mem (.binOp op e1 e2) =
      (evalValue tgt env mem e1).bind fun v1 =>
        (evalValue tgt env mem e2).bind fun v2 => evalBinOp op v1 v2 := by rw [evalValue]

private theorem evalValue_cast (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (op : CastOp) (e : ValueExpr) :
    evalValue tgt env mem (.cast op e) = (evalValue tgt env mem e).bind (evalCast op) := by
  rw [evalValue]

private theorem evalValue_addrOf (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (p : PlaceExpr) :
    evalValue tgt env mem (.addrOf p) = (evalPlaceAddr tgt env mem p).map MrVal.ptr := by
  rw [evalValue]

private theorem evalValue_readDiscriminant (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (p : PlaceExpr) (tagTy : IntType) :
    evalValue tgt env mem (.readDiscriminant p tagTy) =
      (evalPlaceAddr tgt env mem p).bind fun a => loadMrVal tgt mem (.int tagTy) a := by
  rw [evalValue]

private theorem evalPlaceLoad_local (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (id : LocalId) :
    evalPlaceLoad tgt env mem (.local id) =
      match getLocal env id with
      | some (.val v) => some v
      | some (.inMem addr ty) => loadMrVal tgt mem ty addr
      | _ => none := by
  rw [evalPlaceLoad]; rfl

private theorem evalPlaceLoad_deref (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (ptrExpr : ValueExpr) (ty : MrType) :
    evalPlaceLoad tgt env mem (.deref ptrExpr ty) =
      match evalValue tgt env mem ptrExpr with
      | some (.ptr a) => loadMrVal tgt mem ty a
      | _ => none := by
  rw [evalPlaceLoad]; rfl

private theorem evalPlaceLoad_downcast (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (base : PlaceExpr) (tagTy : IntType) (variant : Nat) (payloadTy : MrType) :
    evalPlaceLoad tgt env mem (.downcast base tagTy variant payloadTy) =
      (evalPlaceAddr tgt env mem (.downcast base tagTy variant payloadTy)).bind fun a =>
        loadMrVal tgt mem payloadTy a := by
  rw [evalPlaceLoad]

private theorem evalPlaceAddr_local (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (id : LocalId) :
    evalPlaceAddr tgt env mem (.local id) =
      match getLocal env id with | some (.inMem a _) => some a | _ => none := by
  rw [evalPlaceAddr]; rfl

private theorem evalPlaceAddr_downcast (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (base : PlaceExpr) (tagTy : IntType) (variant : Nat) (payloadTy : MrType) :
    evalPlaceAddr tgt env mem (.downcast base tagTy variant payloadTy) =
      (evalPlaceAddr tgt env mem base).map fun a =>
        a + BitVec.ofNat 64 (enumPayloadOffset tgt tagTy payloadTy) := by
  rw [evalPlaceAddr]

private theorem step_storageLive_mem {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {id : LocalId} {addr : BitVec 64} {ty : MrType}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.storageLive id))
    (hslot : getLocal locs id = some (.inMem addr ty))
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A
      ⟨bb, stmtIdx + 1, setLocal locs id (.inMem addr ty), mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hstmt]; delta stepStmt; dsimp only
  rw [hslot]; exact hnext

private theorem step_storageDead {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {id : LocalId}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.storageDead id))
    (hlt : id < locs.length)
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A
      ⟨bb, stmtIdx + 1, setLocal locs id .dead, mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hstmt]; delta stepStmt; dsimp only
  rw [ite_eq_left hlt]; exact hnext

private theorem step_assign_reg {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {id : LocalId} {rhs : ValueExpr}
    {v : MrVal} {sl : MrSlot} {ty : MrType}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.assign (.local id) rhs))
    (heval : evalValue TargetSpec.x64 locs mm rhs = some v)
    (hslot : getLocal locs id = some sl)
    (hlive : sl = .uninit ∨ ∃ v0, sl = .val v0)
    (hty : f.locals[id]? = some ty)
    (hhas : v.hasType ty = true)
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A
      ⟨bb, stmtIdx + 1, setLocal locs id (.val v), mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hstmt]; delta stepStmt; dsimp only
  rw [heval]; dsimp only
  rw [hslot, hty]
  rcases hlive with rfl | ⟨_, rfl⟩ <;>
    (dsimp only; rw [ite_eq_left hhas]; exact hnext)

private theorem step_assign_mem {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm mm' : MrMem}
    {blk : BasicBlock} {id : LocalId} {rhs : ValueExpr}
    {v : MrVal} {addr : BitVec 64} {sty ty : MrType}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.assign (.local id) rhs))
    (heval : evalValue TargetSpec.x64 locs mm rhs = some v)
    (hslot : getLocal locs id = some (.inMem addr sty))
    (hty : f.locals[id]? = some ty)
    (hstore : storeMrVal TargetSpec.x64 mm ty addr v = some mm')
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx + 1, locs, mm'⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hstmt]; delta stepStmt; dsimp only
  rw [heval]; dsimp only
  rw [hslot, hty]; dsimp only
  rw [hstore]; exact hnext

private theorem step_assign_deref {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm mm' : MrMem}
    {blk : BasicBlock} {ptrExpr rhs : ValueExpr} {ty : MrType}
    {v : MrVal} {addr : BitVec 64}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.assign (.deref ptrExpr ty) rhs))
    (heval : evalValue TargetSpec.x64 locs mm rhs = some v)
    (hptr : evalValue TargetSpec.x64 locs mm ptrExpr = some (.ptr addr))
    (hstore : storeMrVal TargetSpec.x64 mm ty addr v = some mm')
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx + 1, locs, mm'⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hstmt]; delta stepStmt; dsimp only
  rw [heval]; dsimp only
  rw [hptr]; dsimp only
  rw [hstore]; exact hnext

private theorem step_assign_downcast {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm mm' : MrMem}
    {blk : BasicBlock} {base : PlaceExpr} {tagTy : IntType} {variant : Nat}
    {payloadTy : MrType} {rhs : ValueExpr} {v : MrVal} {addr : BitVec 64}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.assign (.downcast base tagTy variant payloadTy) rhs))
    (heval : evalValue TargetSpec.x64 locs mm rhs = some v)
    (haddr : evalPlaceAddr TargetSpec.x64 locs mm (.downcast base tagTy variant payloadTy) =
      some addr)
    (hstore : storeMrVal TargetSpec.x64 mm payloadTy addr v = some mm')
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx + 1, locs, mm'⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hstmt]; delta stepStmt; dsimp only
  rw [heval]; dsimp only
  rw [haddr]; dsimp only
  rw [hstore]; exact hnext

private theorem step_setDiscriminant {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm mm' : MrMem}
    {blk : BasicBlock} {dst : PlaceExpr} {tagTy : IntType} {tagVal : BitVec tagTy.bits}
    {addr : BitVec 64}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.setDiscriminant dst tagTy tagVal))
    (haddr : evalPlaceAddr TargetSpec.x64 locs mm dst = some addr)
    (hstore : storeMrVal TargetSpec.x64 mm (.int tagTy) addr (.int tagTy tagVal) = some mm')
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx + 1, locs, mm'⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hstmt]; delta stepStmt; dsimp only
  rw [haddr]; dsimp only
  rw [hstore]; exact hnext

private theorem step_term_goto {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {target : BbId}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .goto target)
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨target, 0, locs, mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  exact hnext

private theorem step_term_switchInt {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {discr : ValueExpr} {it : IntType}
    {targets : List (BitVec it.bits × BbId)} {otherwise target : BbId} {v : BitVec it.bits}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .switchInt discr it targets otherwise)
    (heval : evalValue TargetSpec.x64 locs mm discr = some (.int it v))
    (hlookup : lookupSwitchTarget v targets otherwise = target)
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨target, 0, locs, mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  delta stepTerm; dsimp only
  rw [heval]; dsimp only
  rw [dite_eq_left rfl, hlookup]
  exact hnext

private theorem step_term_ret_reg {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {v : MrVal} {ty : MrType}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .ret)
    (hslot : getLocal locs f.retLocal = some (.val v))
    (hty : f.locals[f.retLocal]? = some ty)
    (hhas : v.hasType ty = true)
    (hpost : Q v mm) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  delta stepTerm; dsimp only
  rw [hslot, hty]; dsimp only
  rw [ite_eq_left hhas]
  exact hpost

private theorem step_term_abort {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem} {blk : BasicBlock}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .abort)
    (habort : A mm) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  delta step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  exact habort

/-! ## 2. Verified Example 1: `mrCheckedAdd` (Checked `u64` Addition with `panic=abort`) -/

/-- Checked `u64` addition in MiniRust (`mr_checked_add(a, b)`):
- local 0: return value (`u64`)
- local 1: `a` (`u64`)
- local 2: `b` (`u64`)
- local 3: `ov_u8` (`u8`: `1` if `a + b < a`, else `0`)
- bb0: `_0 = _1 + _2; _3 = (_0 < _1) as u8; switchInt(_3) { 0 => bb1, _ => bb2 }`
- bb1: `ret`
- bb2: `abort` (`panic=abort` on overflow!) -/
@[expose] def mrCheckedAdd : MrFunc where
  name := "mr_checked_add"
  locals := [.int .u64, .int .u64, .int .u64, .int .u8]
  args := [1, 2]
  retLocal := 0
  start := 0
  blocks := [
    { stmts := [
        .assign (.local 0) (.binOp (.add .u64) (.load (.local 1)) (.load (.local 2))),
        .assign (.local 3)
          (.cast (.boolToInt .u8) (.binOp (.lt .u64) (.load (.local 0)) (.load (.local 1))))
      ],
      term := .switchInt (.load (.local 3)) .u8 [(0#8, 1)] 2 },
    { stmts := [], term := .ret },
    { stmts := [], term := .abort }
  ]

/-- Parsed metadata for `mrCheckedAdd`. -/
@[expose] def mrCheckedAddParsed : ParsedFunc :=
  ⟨mrCheckedAdd, [.int .u64, .int .u64, .int .u64, .int .u8],
    [.int .u64, .int .u64], .int .u64, [], 0⟩

private theorem mrCheckedAdd_parse : parseFunc mrCheckedAdd = some mrCheckedAddParsed := rfl

/-- Compiled `LeanQbe.T.Fn` for `mrCheckedAdd`. -/
@[expose] def mrCheckedAddFn : Fn := compileParsedFn [] mrCheckedAddParsed

/-- Source-level MiniRust proof: `mrCheckedAdd(a, b)` returns `a + b` when `a + b ≥ a`
(no overflow) and aborts when `a + b < a`, never hitting UB. -/
private theorem mrCheckedAdd_mrWp (a b : BitVec 64) (mm : MrMem) :
    MrWp TargetSpec.x64 MrFnEnv.empty mrCheckedAdd [.int .u64 a, .int .u64 b] mm
      (fun rv mm' => mm' = mm ∧ ¬ (a + b).ult a = true ∧ rv = .int .u64 (a + b))
      (fun mm' => mm' = mm ∧ (a + b).ult a = true) := by
  unfold MrWp
  change MrSafeExec TargetSpec.x64 MrFnEnv.empty mrCheckedAdd _ _
    ⟨0, 0, [.uninit, .val (.int .u64 a), .val (.int .u64 b), .uninit], mm⟩
  refine step_assign_reg (v := .int .u64 (a + b)) rfl rfl ?_ rfl (Or.inl rfl) rfl rfl ?_
  · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local,
        evalValue_load, evalPlaceLoad_local]
    rfl
  · refine step_assign_reg (v := .int .u8 (if (a + b).ult a then 1#8 else 0#8))
      rfl rfl ?_ rfl (Or.inl rfl) rfl rfl ?_
    · rw [evalValue_cast, evalValue_binOp, evalValue_load, evalPlaceLoad_local,
          evalValue_load, evalPlaceLoad_local]
      rfl
    · refine step_term_switchInt (v := if (a + b).ult a then 1#8 else 0#8)
        rfl rfl rfl rfl ?_ rfl ?_
      · rw [evalValue_load, evalPlaceLoad_local]; rfl
      · cases hov : (a + b).ult a with
        | false =>
            exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl
              ⟨rfl, Bool.false_ne_true, rfl⟩
        | true =>
            exact step_term_abort rfl rfl rfl rfl ⟨rfl, rfl⟩

/-- End-to-end verified lowering of `mrCheckedAdd` preserving `MemRel mm km'` (`<= std3`). -/
theorem mrCheckedAdd_compiled_wp (Γ : Env) (a b : BitVec 64) (mm : MrMem) (km : Mem 64)
    (hmem : MemRel mm km) :
    LeanQbe.T.Func.wp Γ mrCheckedAddFn.body (a, b, ()) km
      (fun (r, ()) km' => MemRel mm km' ∧ ¬ (a + b).ult a = true ∧ r = a + b)
      (fun sym cs _ km' => sym = mrAbortSym ∧ cs = [] ∧ MemRel mm km' ∧ (a + b).ult a = true) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrCheckedAddParsed.argTys [.int .u64 a, .int .u64 b] (a, b, ()) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound mrCheckedAdd_parse rfl hcallees hargs hmem
    (mrCheckedAdd_mrWp a b mm)
    (fun mv (rv, ()) mm' km' hrv hm' ⟨hmm, hno, hmv⟩ => by
      subst hmm; subst hmv
      obtain ⟨_, hEq⟩ := hrv
      exact ⟨hm', hno, hEq⟩)
    (fun mm' km' hm' ⟨hmm, hov⟩ => by subst hmm; exact ⟨rfl, rfl, hm', hov⟩)

/-! ## 3. Verified Example 2: `mrSumArray` (Pointer Loop Summing `u64` Words) -/

/-- Loop-based MiniRust sum of `n` `u64` words starting at pointer `ptr` (`mr_sum_array(ptr, n)`):
- local 0: `acc` / return (`u64`)
- local 1: `ptr` (`*const u64`)
- local 2: `n` (remaining count, `u64`)
- local 3: `elem` (`u64`)
- bb0: `_0 = 0; goto bb1`
- bb1: `switchInt(_2) { 0 => bb3, _ => bb2 }`
- bb2: `_3 = *_1; _0 = _0 + _3; _1 = ptrAdd(_1, 8); _2 = _2 - 1; goto bb1`
- bb3: `ret` -/
@[expose] def mrSumArray : MrFunc where
  name := "mr_sum_array"
  locals := [.int .u64, .ptr, .int .u64, .int .u64]
  args := [1, 2]
  retLocal := 0
  start := 0
  blocks := [
    { stmts := [.assign (.local 0) (.constInt .u64 0#64)],
      term := .goto 1 },
    { stmts := [],
      term := .switchInt (.load (.local 2)) .u64 [(0#64, 3)] 2 },
    { stmts := [
        .assign (.local 3) (.load (.deref (.load (.local 1)) (.int .u64))),
        .assign (.local 0) (.binOp (.add .u64) (.load (.local 0)) (.load (.local 3))),
        .assign (.local 1) (.binOp .ptrAdd (.load (.local 1)) (.constInt .u64 8#64)),
        .assign (.local 2) (.binOp (.sub .u64) (.load (.local 2)) (.constInt .u64 1#64))
      ],
      term := .goto 1 },
    { stmts := [], term := .ret }
  ]

/-- Parsed metadata for `mrSumArray`. -/
@[expose] def mrSumArrayParsed : ParsedFunc :=
  ⟨mrSumArray, [.int .u64, .ptr, .int .u64, .int .u64],
    [.ptr, .int .u64], .int .u64, [], 0⟩

private theorem mrSumArray_parse : parseFunc mrSumArray = some mrSumArrayParsed := rfl

/-- Compiled `LeanQbe.T.Fn` for `mrSumArray`. -/
@[expose] def mrSumArrayFn : Fn := compileParsedFn [] mrSumArrayParsed

private theorem mrSumArray_wf : mrSumArrayFn.Wf :=
  compileParsedFn_wf [] mrSumArrayParsed

/-- Pure mathematical sum of a list of 64-bit words. -/
@[expose] def sumU64 : List (BitVec 64) → BitVec 64
  | [] => 0#64
  | w :: ws => w + sumU64 ws

/-- Memory predicate: `words` are stored contiguously as little-endian `u64`s at `ptr` in `mm`. -/
@[expose] def arrayInMrMem (mm : MrMem) : BitVec 64 → List (BitVec 64) → Prop
  | _, [] => True
  | p, w :: ws =>
      loadMrVal TargetSpec.x64 mm (.int .u64) p = some (.int .u64 w) ∧
      arrayInMrMem mm (p + 8#64) ws

private theorem mrSumArray_loop_mrWp (mm : MrMem) (words : List (BitVec 64)) :
    ∀ (ptr acc : BitVec 64) (elemSlot : MrSlot),
      (elemSlot = .uninit ∨ ∃ v, elemSlot = .val v) →
      words.length < 2 ^ 64 →
      arrayInMrMem mm ptr words →
      MrSafeExec TargetSpec.x64 MrFnEnv.empty mrSumArray
        (fun rv mm' => mm' = mm ∧ rv = .int .u64 (acc + sumU64 words))
        (fun _ => False)
        ⟨1, 0, [.val (.int .u64 acc), .val (.ptr ptr),
          .val (.int .u64 (BitVec.ofNat 64 words.length)), elemSlot], mm⟩ := by
  induction words with
  | nil =>
      intro ptr acc elemSlot _ _ _
      refine step_term_switchInt (v := 0#64) rfl rfl rfl rfl ?_ rfl ?_
      · rw [evalValue_load, evalPlaceLoad_local]; rfl
      · exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl
          ⟨rfl, by dsimp only [sumU64]; rw [BitVec.add_zero]⟩
  | cons w ws ih =>
      intro ptr acc elemSlot hElem hlen ⟨hw, hws⟩
      have hlenSucc : ws.length + 1 < 2 ^ 64 := by
        simpa only [List.length_cons] using hlen
      have hne : ¬ (BitVec.ofNat 64 (ws.length + 1) == 0#64) = true := by
        intro h0
        have htn := congrArg BitVec.toNat (beq_iff_eq.mp h0)
        simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt hlenSucc] at htn
        omega
      refine step_term_switchInt (v := BitVec.ofNat 64 (ws.length + 1)) rfl rfl rfl rfl ?_ rfl ?_
      · rw [evalValue_load, evalPlaceLoad_local]; rfl
      · dsimp only [lookupSwitchTarget]
        rw [ite_eq_right hne]
        -- Step 1: `_3 = *_1`
        refine step_assign_reg (v := .int .u64 w) rfl rfl ?_ rfl hElem rfl rfl ?_
        · rw [evalValue_load, evalPlaceLoad_deref, evalValue_load, evalPlaceLoad_local]
          exact hw
        · -- Step 2: `_0 = _0 + _3`
          refine step_assign_reg (v := .int .u64 (acc + w))
            rfl rfl ?_ rfl (Or.inr ⟨_, rfl⟩) rfl rfl ?_
          · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local,
                evalValue_load, evalPlaceLoad_local]
            rfl
          · -- Step 3: `_1 = ptrAdd(_1, 8)`
            refine step_assign_reg (v := .ptr (ptr + 8#64))
              rfl rfl ?_ rfl (Or.inr ⟨_, rfl⟩) rfl rfl ?_
            · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local, evalValue_constInt]
              rfl
            · -- Step 4: `_2 = _2 - 1`
              refine step_assign_reg (v := .int .u64 (BitVec.ofNat 64 (ws.length + 1) - 1#64))
                rfl rfl ?_ rfl (Or.inr ⟨_, rfl⟩) rfl rfl ?_
              · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local, evalValue_constInt]
                rfl
              · -- Step 5: `goto bb1`
                refine step_term_goto rfl rfl rfl rfl ?_
                dsimp only [setLocal, List.set]
                have hsub : BitVec.ofNat 64 (ws.length + 1) - 1#64 = BitVec.ofNat 64 ws.length := by
                  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
                rw [hsub]
                have hih := ih (ptr + 8#64) (acc + w) (.val (.int .u64 w))
                  (Or.inr ⟨_, rfl⟩) (by omega) hws
                have hsum : acc + w + sumU64 ws = acc + sumU64 (w :: ws) := by
                  dsimp only [sumU64]; rw [BitVec.add_assoc]
                rwa [hsum] at hih

/-- Source-level MiniRust proof: `mrSumArray(ptr, words.length)` safely sums `words` without UB
or abort. -/
private theorem mrSumArray_mrWp (mm : MrMem) (ptr : BitVec 64) (words : List (BitVec 64))
    (hlen : words.length < 2 ^ 64) (harr : arrayInMrMem mm ptr words) :
    MrWp TargetSpec.x64 MrFnEnv.empty mrSumArray
      [.ptr ptr, .int .u64 (BitVec.ofNat 64 words.length)] mm
      (fun rv mm' => mm' = mm ∧ rv = .int .u64 (sumU64 words))
      (fun _ => False) := by
  unfold MrWp
  change MrSafeExec TargetSpec.x64 MrFnEnv.empty mrSumArray _ _
    ⟨0, 0, [.uninit, .val (.ptr ptr),
      .val (.int .u64 (BitVec.ofNat 64 words.length)), .uninit], mm⟩
  refine step_assign_reg (v := .int .u64 0#64)
    rfl rfl (evalValue_constInt ..) rfl (Or.inl rfl) rfl rfl ?_
  refine step_term_goto rfl rfl rfl rfl ?_
  have hloop := mrSumArray_loop_mrWp mm words ptr 0#64 .uninit (Or.inl rfl) hlen harr
  rw [BitVec.zero_add] at hloop
  exact hloop

/-- End-to-end verified lowering of `mrSumArray` to `LeanQbe.T.Func.wp` (`<= std3`). -/
theorem mrSumArray_compiled_wp (Γ : Env) (mm : MrMem) (km : Mem 64) (ptr : BitVec 64)
    (words : List (BitVec 64)) (hmem : MemRel mm km) (hlen : words.length < 2 ^ 64)
    (harr : arrayInMrMem mm ptr words) :
    LeanQbe.T.Func.wp Γ mrSumArrayFn.body (ptr, BitVec.ofNat 64 words.length, ()) km
      (fun (r, ()) km' => MemRel mm km' ∧ r = sumU64 words)
      (fun _ _ _ _ => False) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrSumArrayParsed.argTys
      [.ptr ptr, .int .u64 (BitVec.ofNat 64 words.length)]
      (ptr, BitVec.ofNat 64 words.length, ()) :=
    ⟨rfl, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound mrSumArray_parse rfl hcallees hargs hmem
    (mrSumArray_mrWp mm ptr words hlen harr)
    (fun mv (rv, ()) mm' km' hrv hm' ⟨hmm, hmv⟩ => by
      subst hmm; subst hmv
      obtain ⟨_, hEq⟩ := hrv
      exact ⟨hm', hEq⟩)
    (fun _ _ _ hf => False.elim hf)

/-! ## 4. Verified Example 3: `mrMutRefSwap` (`&mut local` + Stack Frame + `StorageLive`/`Dead`) -/

/-- Rust-style mutable-reference swap in MiniRust (`mr_mut_ref_swap(a, b)`):
allocates `x, y : u64` in the 16-byte stack frame, takes `px = &mut x`, `py = &mut y`, swaps
`*px ↔ *py`, and returns `x` (`= b`). -/
@[expose] def mrMutRefSwap : MrFunc where
  name := "mr_mut_ref_swap"
  locals := [
    .int .u64, -- 0: ret
    .int .u64, -- 1: a
    .int .u64, -- 2: b
    .int .u64, -- 3: x (stack, offset 0)
    .int .u64, -- 4: y (stack, offset 8)
    .ptr,      -- 5: px = &mut x
    .ptr,      -- 6: py = &mut y
    .int .u64  -- 7: tmp
  ]
  args := [1, 2]
  retLocal := 0
  start := 0
  stackLocals := [3, 4]
  blocks := [
    { stmts := [
        .storageLive 3,
        .storageLive 4,
        .assign (.local 3) (.load (.local 1)),
        .assign (.local 4) (.load (.local 2)),
        .assign (.local 5) (.addrOf (.local 3)),
        .assign (.local 6) (.addrOf (.local 4)),
        .assign (.local 7) (.load (.deref (.load (.local 5)) (.int .u64))),
        .assign (.deref (.load (.local 5)) (.int .u64))
          (.load (.deref (.load (.local 6)) (.int .u64))),
        .assign (.deref (.load (.local 6)) (.int .u64)) (.load (.local 7)),
        .assign (.local 0) (.load (.local 3)),
        .storageDead 4,
        .storageDead 3
      ],
      term := .ret }
  ]

/-- Parsed metadata for `mrMutRefSwap` (16-byte stack frame at offsets 0 and 8). -/
@[expose] def mrMutRefSwapParsed : ParsedFunc :=
  ⟨mrMutRefSwap,
    [.int .u64, .int .u64, .int .u64, .unit, .unit, .ptr, .ptr, .int .u64],
    [.int .u64, .int .u64],
    .int .u64,
    [(3, 0, .int .u64), (4, 8, .int .u64)],
    16⟩

private theorem mrMutRefSwap_parse : parseFunc mrMutRefSwap = some mrMutRefSwapParsed := rfl

/-- Compiled `LeanQbe.T.Fn` for `mrMutRefSwap` (takes `(a, b, framePtr) -> ret`). -/
@[expose] def mrMutRefSwapFn : Fn := compileParsedFn [] mrMutRefSwapParsed

private theorem mrMutRefSwap_wf : mrMutRefSwapFn.Wf :=
  compileParsedFn_wf [] mrMutRefSwapParsed

/-- Source-level MiniRust proof: `mrMutRefSwap(a, b)` swaps stack locals `x, y` via `&mut`
pointers and returns `b` with zero UB and zero abort on any 16-byte stack frame. -/
private theorem mrMutRefSwap_mrWp (a b frameBase : BitVec 64) (bs : List MrByte)
    (hlen : bs.length = 16) (hfit : frameBase.toNat + 16 < 2 ^ 64) :
    MrWpFrame TargetSpec.x64 MrFnEnv.empty mrMutRefSwap
      mrMutRefSwapParsed.frameSlots frameBase [.int .u64 a, .int .u64 b]
      (mrMemSingle frameBase bs)
      (fun rv _ => rv = .int .u64 b)
      (fun _ => False) := by
  unfold MrWpFrame
  have hinit : initFrameWithFrame mrMutRefSwap mrMutRefSwapParsed.frameSlots frameBase
      [.int .u64 a, .int .u64 b] (mrMemSingle frameBase bs) =
      ⟨0, 0,
        [.uninit, .val (.int .u64 a), .val (.int .u64 b),
         .inMem (frameBase + 0#64) (.int .u64),
         .inMem (frameBase + 8#64) (.int .u64),
         .uninit, .uninit, .uninit], mrMemSingle frameBase bs⟩ := rfl
  rw [hinit]
  have hfit0 : frameBase.toNat + bs.length < 2 ^ 64 := by omega
  have hea : (encodeInt .b64 a).length = 8 := encodeInt_length .b64 a
  have heb : (encodeInt .b64 b).length = 8 := encodeInt_length .b64 b
  let bs1 := MrMem.writeSlice bs 0 (encodeInt .b64 a)
  have hlen1 : bs1.length = 16 :=
    (writeSlice_length bs 0 (encodeInt .b64 a) (by omega)).trans hlen
  let bs2 := MrMem.writeSlice bs1 8 (encodeInt .b64 b)
  have hlen2 : bs2.length = 16 :=
    (writeSlice_length bs1 8 (encodeInt .b64 b) (by omega)).trans hlen1
  let bs3 := MrMem.writeSlice bs2 0 (encodeInt .b64 b)
  have hlen3 : bs3.length = 16 :=
    (writeSlice_length bs2 0 (encodeInt .b64 b) (by omega)).trans hlen2
  let bs4 := MrMem.writeSlice bs3 8 (encodeInt .b64 a)
  have hlen4 : bs4.length = 16 :=
    (writeSlice_length bs3 8 (encodeInt .b64 a) (by omega)).trans hlen3
  have hfit1 : frameBase.toNat + bs1.length < 2 ^ 64 := by rw [hlen1]; exact hfit
  have hfit2 : frameBase.toNat + bs2.length < 2 ^ 64 := by rw [hlen2]; exact hfit
  have hfit3 : frameBase.toNat + bs3.length < 2 ^ 64 := by rw [hlen3]; exact hfit
  have hfit4 : frameBase.toNat + bs4.length < 2 ^ 64 := by rw [hlen4]; exact hfit
  have hst1 : storeMrVal TargetSpec.x64 (mrMemSingle frameBase bs) (.int .u64)
      (frameBase + 0#64) (.int .u64 a) = some (mrMemSingle frameBase bs1) :=
    mrMemSingle_storeBytes (off := 0) (newBs := encodeInt .b64 a) hfit0 (by omega)
  have hst2 : storeMrVal TargetSpec.x64 (mrMemSingle frameBase bs1) (.int .u64)
      (frameBase + 8#64) (.int .u64 b) = some (mrMemSingle frameBase bs2) :=
    mrMemSingle_storeBytes (off := 8) (newBs := encodeInt .b64 b) hfit1 (by omega)
  have hld2_a : loadMrVal TargetSpec.x64 (mrMemSingle frameBase bs2) (.int .u64)
      (frameBase + 0#64) = some (.int .u64 a) := by
    have hsl : (bs2.drop 0).take 8 = initBytes (encodeInt .b64 a) := by
      rw [writeSlice_read_left (by omega) (by omega), ← hea]
      exact writeSlice_read_self (bs := bs) (off := 0) (newBs := encodeInt .b64 a) (by omega)
    exact loadMrVal_int (mrMemSingle_loadBytes (n := 8) hfit2 (by omega) hsl hea)
      (decodeInt_encodeInt .b64 a)
  have hld2_b : loadMrVal TargetSpec.x64 (mrMemSingle frameBase bs2) (.int .u64)
      (frameBase + 8#64) = some (.int .u64 b) := by
    have hsl : (bs2.drop 8).take 8 = initBytes (encodeInt .b64 b) := by
      rw [← heb]
      exact writeSlice_read_self (bs := bs1) (off := 8) (newBs := encodeInt .b64 b) (by omega)
    exact loadMrVal_int (mrMemSingle_loadBytes (n := 8) hfit2 (by omega) hsl heb)
      (decodeInt_encodeInt .b64 b)
  have hst3 : storeMrVal TargetSpec.x64 (mrMemSingle frameBase bs2) (.int .u64)
      (frameBase + 0#64) (.int .u64 b) = some (mrMemSingle frameBase bs3) :=
    mrMemSingle_storeBytes (off := 0) (newBs := encodeInt .b64 b) hfit2 (by omega)
  have hst4 : storeMrVal TargetSpec.x64 (mrMemSingle frameBase bs3) (.int .u64)
      (frameBase + 8#64) (.int .u64 a) = some (mrMemSingle frameBase bs4) :=
    mrMemSingle_storeBytes (off := 8) (newBs := encodeInt .b64 a) hfit3 (by omega)
  have hld4_b : loadMrVal TargetSpec.x64 (mrMemSingle frameBase bs4) (.int .u64)
      (frameBase + 0#64) = some (.int .u64 b) := by
    have hsl : (bs4.drop 0).take 8 = initBytes (encodeInt .b64 b) := by
      rw [writeSlice_read_left (by omega) (by omega), ← heb]
      exact writeSlice_read_self (bs := bs2) (off := 0) (newBs := encodeInt .b64 b) (by omega)
    exact loadMrVal_int (mrMemSingle_loadBytes (n := 8) hfit4 (by omega) hsl heb)
      (decodeInt_encodeInt .b64 b)
  -- 1. storageLive 3
  refine step_storageLive_mem rfl rfl rfl ?_
  -- 2. storageLive 4
  refine step_storageLive_mem rfl rfl rfl ?_
  -- 3. x = a
  refine step_assign_mem rfl rfl (by rw [evalValue_load, evalPlaceLoad_local]; rfl)
    rfl rfl hst1 ?_
  -- 4. y = b
  refine step_assign_mem rfl rfl (by rw [evalValue_load, evalPlaceLoad_local]; rfl)
    rfl rfl hst2 ?_
  -- 5. px = &mut x
  refine step_assign_reg rfl rfl (by rw [evalValue_addrOf, evalPlaceAddr_local]; rfl)
    rfl (Or.inl rfl) rfl rfl ?_
  -- 6. py = &mut y
  refine step_assign_reg rfl rfl (by rw [evalValue_addrOf, evalPlaceAddr_local]; rfl)
    rfl (Or.inl rfl) rfl rfl ?_
  -- 7. tmp = *px
  refine step_assign_reg rfl rfl
    (by rw [evalValue_load, evalPlaceLoad_deref, evalValue_load, evalPlaceLoad_local]
        exact hld2_a)
    rfl (Or.inl rfl) rfl rfl ?_
  -- 8. *px = *py
  refine step_assign_deref rfl rfl
    (by rw [evalValue_load, evalPlaceLoad_deref, evalValue_load, evalPlaceLoad_local]
        exact hld2_b)
    (by rw [evalValue_load, evalPlaceLoad_local]; rfl) hst3 ?_
  -- 9. *py = tmp
  refine step_assign_deref rfl rfl
    (by rw [evalValue_load, evalPlaceLoad_local]; rfl)
    (by rw [evalValue_load, evalPlaceLoad_local]; rfl) hst4 ?_
  -- 10. _0 = x
  refine step_assign_reg rfl rfl
    (by rw [evalValue_load, evalPlaceLoad_local]; exact hld4_b)
    rfl (Or.inl rfl) rfl rfl ?_
  -- 11. storageDead 4
  refine step_storageDead rfl rfl (by change 4 < 8; decide) ?_
  -- 12. storageDead 3
  refine step_storageDead rfl rfl (by change 3 < 8; decide) ?_
  -- 13. ret
  exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl rfl

/-- End-to-end verified lowering of `mrMutRefSwap` to `LeanQbe.T.Func.wp` (`<= std3`). -/
theorem mrMutRefSwap_compiled_wp (Γ : Env) (a b frameBase : BitVec 64)
    (bs : List MrByte) (km : Mem 64)
    (hmem : MemRel (mrMemSingle frameBase bs) km)
    (hlen : bs.length = 16) (hfit : frameBase.toNat + 16 < 2 ^ 64) :
    LeanQbe.T.Func.wp Γ mrMutRefSwapFn.body (a, b, frameBase, ()) km
      (fun (r, ()) _ => r = b)
      (fun _ _ _ _ => False) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrMutRefSwapParsed.argTys [.int .u64 a, .int .u64 b] (a, b, ()) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound_frame (pf := mrMutRefSwapParsed) mrMutRefSwap_parse rfl hcallees
    hargs hmem (mrMutRefSwap_mrWp a b frameBase bs hlen hfit)
    (fun mv (rv, ()) _ _ hrv _ hmv => by
      subst hmv; obtain ⟨_, hEq⟩ := hrv; exact hEq)
    (fun _ _ _ hf => False.elim hf)

/-! ## 5. Verified Example 4: `mrOptionAdd` (`Option<u64>` Enum + `SetDiscriminant`/`Downcast`) -/

/-- Rust `Option<u64>` represented as a tagged union: `u8` tag (0 = `None`, 1 = `Some`)
followed by 7 bytes padding and 8-byte `u64` payload (total size 16, align 8). -/
@[expose] def optionU64Ty : MrType :=
  .enum .u8 [[], [.int .u64]]

/-- Rust `Option<u64>` construction & pattern match in MiniRust (`mr_option_add(hasVal, x, y)`):
constructs `None` if `hasVal == 0` else `Some(x)` in a 16-byte stack frame using
`SetDiscriminant` + `Downcast`, then dispatches on `readDiscriminant` via `switchInt`. -/
@[expose] def mrOptionAdd : MrFunc where
  name := "mr_option_add"
  locals := [
    .int .u64,   -- 0: ret
    .int .u64,   -- 1: hasVal
    .int .u64,   -- 2: x
    .int .u64,   -- 3: y
    optionU64Ty, -- 4: opt : Option<u64> (stack, offset 0, size 16)
    .int .u8,    -- 5: tag
    .int .u64    -- 6: payload v
  ]
  args := [1, 2, 3]
  retLocal := 0
  start := 0
  stackLocals := [4]
  blocks := [
    { stmts := [.storageLive 4],
      term := .switchInt (.load (.local 1)) .u64 [(0#64, 1)] 2 },
    { stmts := [.setDiscriminant (.local 4) .u8 0#8],
      term := .goto 3 },
    { stmts := [
        .setDiscriminant (.local 4) .u8 1#8,
        .assign (.downcast (.local 4) .u8 1 (.int .u64)) (.load (.local 2))
      ],
      term := .goto 3 },
    { stmts := [.assign (.local 5) (.readDiscriminant (.local 4) .u8)],
      term := .switchInt (.load (.local 5)) .u8 [(1#8, 4)] 5 },
    { stmts := [
        .assign (.local 6) (.load (.downcast (.local 4) .u8 1 (.int .u64))),
        .assign (.local 0) (.binOp (.add .u64) (.load (.local 6)) (.load (.local 3))),
        .storageDead 4
      ],
      term := .ret },
    { stmts := [
        .assign (.local 0) (.constInt .u64 0#64),
        .storageDead 4
      ],
      term := .ret }
  ]

/-- Parsed metadata for `mrOptionAdd` (16-byte stack frame for `Option<u64>`). -/
@[expose] def mrOptionAddParsed : ParsedFunc :=
  ⟨mrOptionAdd,
    [.int .u64, .int .u64, .int .u64, .int .u64, .unit, .int .u8, .int .u64],
    [.int .u64, .int .u64, .int .u64],
    .int .u64,
    [(4, 0, optionU64Ty)],
    16⟩

private theorem mrOptionAdd_parse : parseFunc mrOptionAdd = some mrOptionAddParsed := rfl

/-- Compiled `LeanQbe.T.Fn` for `mrOptionAdd` (takes `(hasVal, x, y, framePtr) -> ret`). -/
@[expose] def mrOptionAddFn : Fn := compileParsedFn [] mrOptionAddParsed

private theorem mrOptionAdd_wf : mrOptionAddFn.Wf :=
  compileParsedFn_wf [] mrOptionAddParsed

/-- Pure specification of `mrOptionAdd`. -/
@[expose] def optionAddSpec (hasVal x y : BitVec 64) : BitVec 64 :=
  if hasVal == 0#64 then 0#64 else x + y

/-- Source-level MiniRust proof: `mrOptionAdd(hasVal, x, y)` returns `optionAddSpec hasVal x y`
with zero UB and zero abort on any 16-byte stack frame. -/
private theorem mrOptionAdd_mrWp (hasVal x y frameBase : BitVec 64) (bs : List MrByte)
    (hlen : bs.length = 16) (hfit : frameBase.toNat + 16 < 2 ^ 64) :
    MrWpFrame TargetSpec.x64 MrFnEnv.empty mrOptionAdd
      mrOptionAddParsed.frameSlots frameBase
      [.int .u64 hasVal, .int .u64 x, .int .u64 y] (mrMemSingle frameBase bs)
      (fun rv _ => rv = .int .u64 (optionAddSpec hasVal x y))
      (fun _ => False) := by
  unfold MrWpFrame
  have hinit : initFrameWithFrame mrOptionAdd mrOptionAddParsed.frameSlots frameBase
      [.int .u64 hasVal, .int .u64 x, .int .u64 y] (mrMemSingle frameBase bs) =
      ⟨0, 0,
        [.uninit, .val (.int .u64 hasVal), .val (.int .u64 x), .val (.int .u64 y),
         .inMem (frameBase + 0#64) optionU64Ty,
         .uninit, .uninit], mrMemSingle frameBase bs⟩ := rfl
  rw [hinit]
  have hfit0 : frameBase.toNat + bs.length < 2 ^ 64 := by omega
  -- bb0: storageLive 4
  refine step_storageLive_mem rfl rfl rfl ?_
  by_cases hhv : hasVal = 0#64
  · subst hhv
    -- bb0: switchInt(0) => bb1
    refine step_term_switchInt rfl rfl rfl rfl
      (by rw [evalValue_load, evalPlaceLoad_local]; rfl) rfl ?_
    have ht0 : (encodeInt .b8 0#8).length = 1 := encodeInt_length .b8 0#8
    let bs1 := MrMem.writeSlice bs 0 (encodeInt .b8 0#8)
    have hlen1 : bs1.length = 16 :=
      (writeSlice_length bs 0 (encodeInt .b8 0#8) (by omega)).trans hlen
    have hfit1 : frameBase.toNat + bs1.length < 2 ^ 64 := by rw [hlen1]; exact hfit
    have hstTag : storeMrVal TargetSpec.x64 (mrMemSingle frameBase bs) (.int .u8)
        (frameBase + 0#64) (.int .u8 0#8) = some (mrMemSingle frameBase bs1) :=
      mrMemSingle_storeBytes (off := 0) (newBs := encodeInt .b8 0#8) hfit0 (by omega)
    have hldTag : loadMrVal TargetSpec.x64 (mrMemSingle frameBase bs1) (.int .u8)
        (frameBase + 0#64) = some (.int .u8 0#8) := by
      have hsl : (bs1.drop 0).take 1 = initBytes (encodeInt .b8 0#8) := by
        rw [← ht0]
        exact writeSlice_read_self (bs := bs) (off := 0) (newBs := encodeInt .b8 0#8) (by omega)
      exact loadMrVal_int (mrMemSingle_loadBytes (n := 1) hfit1 (by omega) hsl ht0)
        (decodeInt_encodeInt .b8 0#8)
    -- bb1: setDiscriminant 0
    refine step_setDiscriminant rfl rfl (by rw [evalPlaceAddr_local]; rfl) hstTag ?_
    -- bb1: goto 3
    refine step_term_goto rfl rfl rfl rfl ?_
    -- bb3: tag = readDiscriminant
    refine step_assign_reg rfl rfl
      (by rw [evalValue_readDiscriminant, evalPlaceAddr_local]; exact hldTag)
      rfl (Or.inl rfl) rfl rfl ?_
    -- bb3: switchInt(tag = 0) => bb5
    refine step_term_switchInt rfl rfl rfl rfl
      (by rw [evalValue_load, evalPlaceLoad_local]; rfl) rfl ?_
    -- bb5: _0 = 0
    refine step_assign_reg rfl rfl (evalValue_constInt ..) rfl (Or.inl rfl) rfl rfl ?_
    -- bb5: storageDead 4
    refine step_storageDead rfl rfl (by change 4 < 7; decide) ?_
    -- bb5: ret
    exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl rfl
  · have hbeq : (hasVal == 0#64) = false := beq_false_of_ne hhv
    have hspec : optionAddSpec hasVal x y = x + y := by
      delta optionAddSpec; rw [hbeq]; rfl
    rw [hspec]
    -- bb0: switchInt(hasVal != 0) => bb2
    refine step_term_switchInt rfl rfl rfl rfl
      (by rw [evalValue_load, evalPlaceLoad_local]; rfl)
      (by change (if (hasVal == 0#64) = true then 1 else 2) = 2; rw [hbeq]; rfl) ?_
    have ht1 : (encodeInt .b8 1#8).length = 1 := encodeInt_length .b8 1#8
    have hex : (encodeInt .b64 x).length = 8 := encodeInt_length .b64 x
    let bs1 := MrMem.writeSlice bs 0 (encodeInt .b8 1#8)
    have hlen1 : bs1.length = 16 :=
      (writeSlice_length bs 0 (encodeInt .b8 1#8) (by omega)).trans hlen
    let bs2 := MrMem.writeSlice bs1 8 (encodeInt .b64 x)
    have hlen2 : bs2.length = 16 :=
      (writeSlice_length bs1 8 (encodeInt .b64 x) (by omega)).trans hlen1
    have hfit1 : frameBase.toNat + bs1.length < 2 ^ 64 := by rw [hlen1]; exact hfit
    have hfit2 : frameBase.toNat + bs2.length < 2 ^ 64 := by rw [hlen2]; exact hfit
    have hstTag : storeMrVal TargetSpec.x64 (mrMemSingle frameBase bs) (.int .u8)
        (frameBase + 0#64) (.int .u8 1#8) = some (mrMemSingle frameBase bs1) :=
      mrMemSingle_storeBytes (off := 0) (newBs := encodeInt .b8 1#8) hfit0 (by omega)
    have hstPay : storeMrVal TargetSpec.x64 (mrMemSingle frameBase bs1) (.int .u64)
        (frameBase + 0#64 + 8#64) (.int .u64 x) = some (mrMemSingle frameBase bs2) := by
      rw [BitVec.add_zero]
      exact mrMemSingle_storeBytes (off := 8) (newBs := encodeInt .b64 x) hfit1 (by omega)
    have hldTag2 : loadMrVal TargetSpec.x64 (mrMemSingle frameBase bs2) (.int .u8)
        (frameBase + 0#64) = some (.int .u8 1#8) := by
      have hsl : (bs2.drop 0).take 1 = initBytes (encodeInt .b8 1#8) := by
        rw [writeSlice_read_left (by omega) (by omega), ← ht1]
        exact writeSlice_read_self (bs := bs) (off := 0) (newBs := encodeInt .b8 1#8) (by omega)
      exact loadMrVal_int (mrMemSingle_loadBytes (n := 1) hfit2 (by omega) hsl ht1)
        (decodeInt_encodeInt .b8 1#8)
    have hldPay : loadMrVal TargetSpec.x64 (mrMemSingle frameBase bs2) (.int .u64)
        (frameBase + 0#64 + 8#64) = some (.int .u64 x) := by
      rw [BitVec.add_zero]
      have hsl : (bs2.drop 8).take 8 = initBytes (encodeInt .b64 x) := by
        rw [← hex]
        exact writeSlice_read_self (bs := bs1) (off := 8) (newBs := encodeInt .b64 x) (by omega)
      exact loadMrVal_int (mrMemSingle_loadBytes (n := 8) hfit2 (by omega) hsl hex)
        (decodeInt_encodeInt .b64 x)
    -- bb2: setDiscriminant 1
    refine step_setDiscriminant rfl rfl (by rw [evalPlaceAddr_local]; rfl) hstTag ?_
    -- bb2: downcast(opt, Some) = x
    refine step_assign_downcast rfl rfl
      (by rw [evalValue_load, evalPlaceLoad_local]; rfl)
      (by rw [evalPlaceAddr_downcast, evalPlaceAddr_local]; rfl) hstPay ?_
    -- bb2: goto 3
    refine step_term_goto rfl rfl rfl rfl ?_
    -- bb3: tag = readDiscriminant
    refine step_assign_reg rfl rfl
      (by rw [evalValue_readDiscriminant, evalPlaceAddr_local]; exact hldTag2)
      rfl (Or.inl rfl) rfl rfl ?_
    -- bb3: switchInt(tag = 1) => bb4
    refine step_term_switchInt rfl rfl rfl rfl
      (by rw [evalValue_load, evalPlaceLoad_local]; rfl) rfl ?_
    -- bb4: v = load (downcast(opt, Some))
    refine step_assign_reg rfl rfl
      (by rw [evalValue_load, evalPlaceLoad_downcast, evalPlaceAddr_downcast,
              evalPlaceAddr_local]
          exact hldPay)
      rfl (Or.inl rfl) rfl rfl ?_
    -- bb4: _0 = v + y
    refine step_assign_reg rfl rfl
      (by rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local,
              evalValue_load, evalPlaceLoad_local]
          rfl)
      rfl (Or.inl rfl) rfl rfl ?_
    -- bb4: storageDead 4
    refine step_storageDead rfl rfl (by change 4 < 7; decide) ?_
    -- bb4: ret
    exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl rfl

/-- End-to-end verified lowering of `mrOptionAdd` to `LeanQbe.T.Func.wp` (`<= std3`). -/
theorem mrOptionAdd_compiled_wp (Γ : Env) (hasVal x y frameBase : BitVec 64)
    (bs : List MrByte) (km : Mem 64)
    (hmem : MemRel (mrMemSingle frameBase bs) km)
    (hlen : bs.length = 16) (hfit : frameBase.toNat + 16 < 2 ^ 64) :
    LeanQbe.T.Func.wp Γ mrOptionAddFn.body (hasVal, x, y, frameBase, ()) km
      (fun (r, ()) _ => r = optionAddSpec hasVal x y)
      (fun _ _ _ _ => False) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrOptionAddParsed.argTys
      [.int .u64 hasVal, .int .u64 x, .int .u64 y] (hasVal, x, y, ()) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound_frame (pf := mrOptionAddParsed) mrOptionAdd_parse rfl hcallees
    hargs hmem (mrOptionAdd_mrWp hasVal x y frameBase bs hlen hfit)
    (fun mv (rv, ()) _ _ hrv _ hmv => by
      subst hmv; obtain ⟨_, hEq⟩ := hrv; exact hEq)
    (fun _ _ _ hf => False.elim hf)

/-! ## 6. Arch-Free Verified `QbeUnit`, `QbeCallSpec`s & `NativeProc`s for All 4 Functions -/

/-- Native-realizable checked `u64` addition in MiniRust (`mr_checked_add(a, b)`):
returns `a + b` when no overflow occurs and traps (`unreachable` → x86-64 `ud2`) on overflow,
requiring zero external exit symbols (`exits := []`). -/
@[expose] def mrCheckedAddTrap : MrFunc where
  name := "mr_checked_add"
  locals := [.int .u64, .int .u64, .int .u64, .int .u8]
  args := [1, 2]
  retLocal := 0
  start := 0
  blocks := [
    { stmts := [
        .assign (.local 0) (.binOp (.add .u64) (.load (.local 1)) (.load (.local 2))),
        .assign (.local 3)
          (.cast (.boolToInt .u8) (.binOp (.lt .u64) (.load (.local 0)) (.load (.local 1))))
      ],
      term := .switchInt (.load (.local 3)) .u8 [(0#8, 1)] 2 },
    { stmts := [], term := .ret },
    { stmts := [], term := .unreachable }
  ]

@[expose] def mrCheckedAddTrapParsed : ParsedFunc :=
  ⟨mrCheckedAddTrap, [.int .u64, .int .u64, .int .u64, .int .u8],
    [.int .u64, .int .u64], .int .u64, [], 0⟩

private theorem mrCheckedAddTrap_parse :
    parseFunc mrCheckedAddTrap = some mrCheckedAddTrapParsed := rfl

@[expose] def mrCheckedAddTrapFn : Fn := compileParsedFn [] mrCheckedAddTrapParsed

private theorem mrCheckedAddTrap_wf : mrCheckedAddTrapFn.Wf :=
  compileParsedFn_wf [] mrCheckedAddTrapParsed

private theorem mrCheckedAddTrap_mrWp (a b : BitVec 64) (mm : MrMem)
    (hnoOv : ¬ (a + b).ult a = true) :
    MrWp TargetSpec.x64 MrFnEnv.empty mrCheckedAddTrap [.int .u64 a, .int .u64 b] mm
      (fun rv mm' => mm' = mm ∧ rv = .int .u64 (a + b))
      (fun _ => False) := by
  unfold MrWp
  have hinit : initFrame mrCheckedAddTrap [.int .u64 a, .int .u64 b] mm =
      ⟨0, 0, [.uninit, .val (.int .u64 a), .val (.int .u64 b), .uninit], mm⟩ := rfl
  rw [hinit]
  have hf : (a + b).ult a = false := Bool.eq_false_iff.mpr hnoOv
  refine step_assign_reg rfl rfl
    (by rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local,
            evalValue_load, evalPlaceLoad_local]
        rfl)
    rfl (Or.inl rfl) rfl rfl ?_
  refine step_assign_reg rfl rfl
    (by rw [evalValue_cast, evalValue_binOp, evalValue_load, evalPlaceLoad_local,
            evalValue_load, evalPlaceLoad_local]
        change some (MrVal.int .u8 (if (a + b).ult a = true then 1#8 else 0#8)) =
          some (MrVal.int .u8 0#8)
        rw [hf]; rfl)
    rfl (Or.inl rfl) rfl rfl ?_
  refine step_term_switchInt rfl rfl rfl rfl
    (by rw [evalValue_load, evalPlaceLoad_local]; rfl) rfl ?_
  exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩

private theorem mrCheckedAddTrap_compiled_wp (Γ : Env) (a b : BitVec 64) (mm : MrMem)
    (km : Mem 64) (hmem : MemRel mm km) (hnoOv : ¬ (a + b).ult a = true) :
    LeanQbe.T.Func.wp Γ mrCheckedAddTrapFn.body (a, b, ()) km
      (fun (r, ()) km' => MemRel mm km' ∧ r = a + b)
      (fun _ _ _ _ => False) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrCheckedAddTrapParsed.argTys [.int .u64 a, .int .u64 b] (a, b, ()) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound mrCheckedAddTrap_parse rfl hcallees hargs hmem
    (mrCheckedAddTrap_mrWp a b mm hnoOv)
    (fun mv (rv, ()) mm' km' hrv hm' ⟨hmm, hmv⟩ => by
      subst hmm; subst hmv; obtain ⟨_, hEq⟩ := hrv; exact ⟨hm', hEq⟩)
    (fun _ _ _ hf => False.elim hf)

/-- Self-contained QBE module combining all 4 verified MiniRust functions (`exits := []`). -/
@[expose] def miniRustDemoMod : Module where
  fns := [mrCheckedAddTrapFn, mrSumArrayFn, mrMutRefSwapFn, mrOptionAddFn]
  externs := []
  exits := []

/-- Contract environment for `miniRustDemoMod` (all 4 functions are leaf functions). -/
@[expose] def miniRustDemoEnv : Env := fun _ _ _ _ _ _ _ => False

theorem miniRustDemoMod_ok : ModuleOk miniRustDemoEnv miniRustDemoMod := by
  refine ⟨LeanQbe.T.listNodup_nodup (by decide), ?_⟩
  intro pre fn post hsp
  have hmem : fn ∈ miniRustDemoMod.fns := hsp ▸ List.mem_append_right _ (List.mem_cons_self ..)
  simp only [miniRustDemoMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨mrCheckedAddTrap_wf,
      compileParsedFn_callsOk_noAbort mrCheckedAddTrapParsed (fun _ _ _ h => nomatch h)
        (by intro b hb
            simp only [mrCheckedAddTrapParsed, mrCheckedAddTrap, List.mem_cons,
              List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;> intro h <;> cases h),
      fun _ _ _ _ h => False.elim h⟩
  · exact ⟨mrSumArray_wf,
      compileParsedFn_callsOk_noAbort mrSumArrayParsed (fun _ _ _ h => nomatch h)
        (by intro b hb
            simp only [mrSumArrayParsed, mrSumArray, List.mem_cons,
              List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> intro h <;> cases h),
      fun _ _ _ _ h => False.elim h⟩
  · exact ⟨mrMutRefSwap_wf,
      compileParsedFn_callsOk_noAbort mrMutRefSwapParsed (fun _ _ _ h => nomatch h)
        (by intro b hb
            simp only [mrMutRefSwapParsed, mrMutRefSwap, List.mem_singleton] at hb
            subst hb; intro h; cases h),
      fun _ _ _ _ h => False.elim h⟩
  · exact ⟨mrOptionAdd_wf,
      compileParsedFn_callsOk_noAbort mrOptionAddParsed (fun _ _ _ h => nomatch h)
        (by intro b hb
            simp only [mrOptionAddParsed, mrOptionAdd, List.mem_cons,
              List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h),
      fun _ _ _ _ h => False.elim h⟩

/-- Arch-free verified `QbeUnit` for the 4-function MiniRust showcase module. -/
@[expose] def miniRustDemoUnit : QbeUnit :=
  ⟨miniRustDemoMod, miniRustDemoEnv, miniRustDemoMod_ok⟩

/-! ### 6a. `mr_checked_add` `QbeCallSpec` & `NativeProc` -/

@[expose] def mrCheckedAddAbi (a b : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm a, .imm b]

@[expose] def mrCheckedAddDom (a b : UInt64) : NativeDom :=
  nativeArenaDom (mrCheckedAddAbi a b)

@[expose] def mrCheckedAddPost (a b : UInt64) : NativePost :=
  fun _ obs => obs.rc = a.toBitVec + b.toBitVec

theorem mrCheckedAdd_callSpec (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) :
    QbeCallSpec miniRustDemoUnit "mr_checked_add" (mrCheckedAddAbi a b)
      (mrCheckedAddDom a b) (mrCheckedAddPost a b) := by
  refine ⟨mrCheckedAddTrapFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  have hwp := mrCheckedAddTrap_compiled_wp miniRustDemoEnv a.toBitVec b.toBitVec
    MrMem.empty m (memRel_empty m) hnoOv
  exact LeanQbe.T.wp_mono (e := mrCheckedAddTrapFn.body Val Cont (a.toBitVec, b.toBitVec, ()))
    (fun (r, ()) _ ⟨_, hr⟩ => ⟨#[], ArenaReadsOuts.empty, hr⟩)
    (fun _ _ _ _ hf => False.elim hf)
    m hwp

@[expose] def mrCheckedAddProc (a b : UInt64)
    (hnoOv : ¬ (a.toBitVec + b.toBitVec).ult a.toBitVec = true) : NativeProc where
  unit := miniRustDemoUnit
  fn := "mr_checked_add"
  abi := mrCheckedAddAbi a b
  dom := mrCheckedAddDom a b
  post := mrCheckedAddPost a b
  spec := mrCheckedAdd_callSpec a b hnoOv

theorem mrCheckedAddDom_empty (a b : UInt64) : mrCheckedAddDom a b #[] = true := rfl

/-! ### 6b. `mr_sum_array` `QbeCallSpec` & `NativeProc` -/

/-- Native ABI for `mr_sum_array(ptr, wordCount)` over 1 input byte buffer. -/
@[expose] def mrSumArrayAbi (wordCount : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .imm wordCount]

/-- Domain guard: 1 input buffer of length `wordCount * 8` fitting in `maxNativeArenaBytes`. -/
@[expose] def mrSumArrayDom (wordCount : UInt64) : NativeDom :=
  fun ins =>
    nativeArenaDom (mrSumArrayAbi wordCount) maxNativeArenaBytes ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (bs.length = wordCount.toNat * 8)
    | none => false

@[expose] def mrSumArrayPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some bs => obs.rc = sumU64 (decodeU64Words bs)
    | none => True

private theorem arrayInMrMem_single (base : BitVec 64) (full : List UInt8)
    (hfit : base.toNat + full.length < 2 ^ 64) :
    ∀ (off : Nat) (bs : List UInt8),
      full.drop off = bs →
      off + bs.length ≤ full.length →
      arrayInMrMem (mrMemSingle base (initBytes full)) (base + BitVec.ofNat 64 off)
        (decodeU64Words bs)
  | off, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, hdrop, hle => by
      have hfit' : base.toNat + (initBytes full).length < 2 ^ 64 := by
        simpa only [initBytes, List.length_map] using hfit
      have h8 : [b0, b1, b2, b3, b4, b5, b6, b7].length = 8 := rfl
      have hslice : ((initBytes full).drop off).take 8 =
          initBytes [b0, b1, b2, b3, b4, b5, b6, b7] := by
        unfold initBytes
        rw [← List.map_drop, hdrop, ← List.map_take]
        rfl
      have hle' : off + (rest.length + 8) ≤ full.length := by
        simp only [List.length_cons] at hle; omega
      have hld : (mrMemSingle base (initBytes full)).loadBytes (base + BitVec.ofNat 64 off) 8 =
          some [b0, b1, b2, b3, b4, b5, b6, b7] :=
        mrMemSingle_loadBytes hfit' (by simp only [initBytes, List.length_map]; omega) hslice h8
      have hdec : ∃ w, decodeInt .b64 [b0, b1, b2, b3, b4, b5, b6, b7] = some w := by
        exact ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := hdec
      change loadMrVal TargetSpec.x64 (mrMemSingle base (initBytes full)) (.int .u64)
          (base + BitVec.ofNat 64 off) = some (.int .u64
            (match decodeInt .b64 [b0, b1, b2, b3, b4, b5, b6, b7] with
             | some w => w | none => 0#64)) ∧
        arrayInMrMem (mrMemSingle base (initBytes full)) (base + BitVec.ofNat 64 off + 8#64)
          (decodeU64Words rest)
      rw [hw]
      constructor
      · exact loadMrVal_int hld hw
      · have hadd : (base + BitVec.ofNat 64 off) + 8#64 = base + BitVec.ofNat 64 (off + 8) := by
          rw [BitVec.add_assoc, BitVec.ofNat_add]
        rw [hadd]
        have hdrop' : full.drop (off + 8) = rest := by
          rw [← List.drop_drop, hdrop]; rfl
        exact arrayInMrMem_single base full hfit (off + 8) rest hdrop' (by omega)
  | _, [], _, _ => trivial
  | _, [_], _, _ => trivial
  | _, [_, _], _, _ => trivial
  | _, [_, _, _], _, _ => trivial
  | _, [_, _, _, _], _, _ => trivial
  | _, [_, _, _, _, _], _, _ => trivial
  | _, [_, _, _, _, _, _], _, _ => trivial
  | _, [_, _, _, _, _, _, _], _, _ => trivial

private theorem decodeU64Words_length_of_mul8 :
    ∀ (k : Nat) (bs : List UInt8), bs.length = k * 8 → (decodeU64Words bs).length = k
  | 0, bs, hlen => by
      cases bs with
      | nil => rfl
      | cons _ _ => simp only [List.length_cons, Nat.zero_mul] at hlen; omega
  | k + 1, bs, hlen => by
      match bs with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
          simp only [List.length_cons] at hlen
          exact congrArg Nat.succ (decodeU64Words_length_of_mul8 k rest (by omega))
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
      | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
          simp only [List.length_nil, List.length_cons] at hlen; omega

theorem mrSumArray_callSpec (wordCount : UInt64) :
    QbeCallSpec miniRustDemoUnit "mr_sum_array" (mrSumArrayAbi wordCount)
      (mrSumArrayDom wordCount) mrSumArrayPost := by
  refine ⟨mrSumArrayFn.body,
    List.mem_cons_of_mem _ List.mem_cons_self, rfl, ?_, ?_⟩
  · intro ins hdom
    delta mrSumArrayDom at hdom
    rw [Bool.and_eq_true, Bool.and_eq_true] at hdom
    exact hdom.1.1
  · intro ins hdom inBufs scrBufs hinMatch _ hinNoWrap _ m hm
    delta mrSumArrayDom at hdom
    rw [Bool.and_eq_true, Bool.and_eq_true] at hdom
    obtain ⟨⟨_, hsz1'⟩, hlen0⟩ := hdom
    have hsz1 : ins.size = 1 := of_decide_eq_true hsz1'
    have h0lt : 0 < ins.size := by omega
    have hins0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
    rw [hins0] at hlen0
    have hlenEq : ins[0].length = wordCount.toNat * 8 := of_decide_eq_true hlen0
    obtain ⟨hinLen, hinGet⟩ := hinMatch
    cases inBufs with
    | nil => simp only [List.length_nil, hsz1] at hinLen; omega
    | cons b0 rest =>
        rcases b0 with ⟨ptr, bs⟩
        have hbsEq : bs = ins[0] := hinGet 0 h0lt
        subst hbsEq
        have hnoWrap0 : ptr.toNat + ins[0].length < 2 ^ 64 :=
          hinNoWrap (ptr, ins[0]) (List.mem_cons_self ..)
        have hmAt : (Eq (ins[0].At ptr) ⋆ (arenaMem rest ⋆ arenaMem scrBufs)) m := by
          simpa only [arenaMem, sep_assoc] using hm
        have hmemRel := memRel_single_of_sep_At hnoWrap0 hmAt
        have harr : arrayInMrMem (mrMemSingle ptr (initBytes ins[0])) ptr
            (decodeU64Words ins[0]) := by
          have h := arrayInMrMem_single ptr ins[0] hnoWrap0 0 ins[0] rfl (by omega)
          rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
        have hwordsLen : (decodeU64Words ins[0]).length = wordCount.toNat :=
          decodeU64Words_length_of_mul8 wordCount.toNat ins[0] hlenEq
        have hbvEq : BitVec.ofNat 64 (decodeU64Words ins[0]).length = wordCount.toBitVec := by
          rw [hwordsLen]
          exact BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt wordCount.toBitVec.isLt)
        have hwp := mrSumArray_compiled_wp miniRustDemoEnv
          (mrMemSingle ptr (initBytes ins[0])) m ptr
          (decodeU64Words ins[0]) hmemRel
          (by rw [hwordsLen]; exact wordCount.toBitVec.isLt) harr
        rw [hbvEq] at hwp
        exact LeanQbe.T.wp_mono
          (e := mrSumArrayFn.body Val Cont (ptr, wordCount.toBitVec, ()))
          (fun (r, ()) _ ⟨_, hr⟩ =>
            ⟨#[], ArenaReadsOuts.empty, by delta mrSumArrayPost; dsimp only; rw [hins0]; exact hr⟩)
          (fun _ _ _ _ hf => False.elim hf)
          m hwp

@[expose] def mrSumArrayProc (wordCount : UInt64) : NativeProc where
  unit := miniRustDemoUnit
  fn := "mr_sum_array"
  abi := mrSumArrayAbi wordCount
  dom := mrSumArrayDom wordCount
  post := mrSumArrayPost
  spec := mrSumArray_callSpec wordCount

/-! ### 6c. `mr_mut_ref_swap` `QbeCallSpec` & `NativeProc` -/

/-- Native ABI for `mr_mut_ref_swap(a, b, framePtr)`: 16-byte scratch stack frame. -/
@[expose] def mrMutRefSwapAbi (a b : UInt64) : NativeAbi where
  args := #[.imm a, .imm b, .scratchPtr 0]
  scratch := #[16]
  outs := #[]

@[expose] def mrMutRefSwapDom (a b : UInt64) : NativeDom :=
  nativeArenaDom (mrMutRefSwapAbi a b)

@[expose] def mrMutRefSwapPost (_a b : UInt64) : NativePost :=
  fun _ obs => obs.rc = b.toBitVec

theorem mrMutRefSwap_callSpec (a b : UInt64) :
    QbeCallSpec miniRustDemoUnit "mr_mut_ref_swap" (mrMutRefSwapAbi a b)
      (mrMutRefSwapDom a b) (mrMutRefSwapPost a b) := by
  refine ⟨mrMutRefSwapFn.body,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    rfl, fun _ h => h, ?_⟩
  intro _ _ inBufs scrBufs _ hscrMatch _ hscrNoWrap m hm
  obtain ⟨hscrLen, hscrGet⟩ := hscrMatch
  cases scrBufs with
  | nil => cases hscrLen
  | cons s0 srest =>
      rcases s0 with ⟨fp, bs⟩
      have hbs : bs = List.replicate 16 0 := hscrGet 0 Nat.zero_lt_one
      subst hbs
      have hfit : fp.toNat + 16 < 2 ^ 64 := by
        have h := hscrNoWrap (fp, List.replicate 16 0) (List.mem_cons_self ..)
        simpa only [List.length_replicate] using h
      have hmAt : (Eq ((List.replicate 16 0).At fp) ⋆ (arenaMem srest ⋆ arenaMem inBufs)) m := by
        rw [sep_comm] at hm
        simpa only [arenaMem, sep_assoc] using hm
      have hmemRel :=
        memRel_single_of_sep_At (by simpa only [List.length_replicate] using hfit) hmAt
      have hwp := mrMutRefSwap_compiled_wp miniRustDemoEnv a.toBitVec b.toBitVec fp
        (initBytes (List.replicate 16 0)) m hmemRel
        (by simp only [initBytes, List.length_map, List.length_replicate]) hfit
      exact LeanQbe.T.wp_mono
        (e := mrMutRefSwapFn.body Val Cont (a.toBitVec, b.toBitVec, fp, ()))
        (fun (r, ()) _ hr => ⟨#[], ArenaReadsOuts.empty, hr⟩)
        (fun _ _ _ _ hf => False.elim hf)
        m hwp

@[expose] def mrMutRefSwapProc (a b : UInt64) : NativeProc where
  unit := miniRustDemoUnit
  fn := "mr_mut_ref_swap"
  abi := mrMutRefSwapAbi a b
  dom := mrMutRefSwapDom a b
  post := mrMutRefSwapPost a b
  spec := mrMutRefSwap_callSpec a b

theorem mrMutRefSwapDom_empty (a b : UInt64) : mrMutRefSwapDom a b #[] = true := rfl

/-! ### 6d. `mr_option_add` `QbeCallSpec` & `NativeProc` -/

/-- Native ABI for `mr_option_add(hasVal, x, y, framePtr)`: 16-byte scratch stack frame. -/
@[expose] def mrOptionAddAbi (hasVal x y : UInt64) : NativeAbi where
  args := #[.imm hasVal, .imm x, .imm y, .scratchPtr 0]
  scratch := #[16]
  outs := #[]

@[expose] def mrOptionAddDom (hasVal x y : UInt64) : NativeDom :=
  nativeArenaDom (mrOptionAddAbi hasVal x y)

@[expose] def mrOptionAddPost (hasVal x y : UInt64) : NativePost :=
  fun _ obs => obs.rc = optionAddSpec hasVal.toBitVec x.toBitVec y.toBitVec

theorem mrOptionAdd_callSpec (hasVal x y : UInt64) :
    QbeCallSpec miniRustDemoUnit "mr_option_add" (mrOptionAddAbi hasVal x y)
      (mrOptionAddDom hasVal x y) (mrOptionAddPost hasVal x y) := by
  refine ⟨mrOptionAddFn.body,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    rfl, fun _ h => h, ?_⟩
  intro _ _ inBufs scrBufs _ hscrMatch _ hscrNoWrap m hm
  obtain ⟨hscrLen, hscrGet⟩ := hscrMatch
  cases scrBufs with
  | nil => cases hscrLen
  | cons s0 srest =>
      rcases s0 with ⟨fp, bs⟩
      have hbs : bs = List.replicate 16 0 := hscrGet 0 Nat.zero_lt_one
      subst hbs
      have hfit : fp.toNat + 16 < 2 ^ 64 := by
        have h := hscrNoWrap (fp, List.replicate 16 0) (List.mem_cons_self ..)
        simpa only [List.length_replicate] using h
      have hmAt : (Eq ((List.replicate 16 0).At fp) ⋆ (arenaMem srest ⋆ arenaMem inBufs)) m := by
        rw [sep_comm] at hm
        simpa only [arenaMem, sep_assoc] using hm
      have hmemRel :=
        memRel_single_of_sep_At (by simpa only [List.length_replicate] using hfit) hmAt
      have hwp := mrOptionAdd_compiled_wp miniRustDemoEnv
        hasVal.toBitVec x.toBitVec y.toBitVec fp
        (initBytes (List.replicate 16 0)) m hmemRel
        (by simp only [initBytes, List.length_map, List.length_replicate]) hfit
      exact LeanQbe.T.wp_mono
        (e := mrOptionAddFn.body Val Cont (hasVal.toBitVec, x.toBitVec, y.toBitVec, fp, ()))
        (fun (r, ()) _ hr => ⟨#[], ArenaReadsOuts.empty, hr⟩)
        (fun _ _ _ _ hf => False.elim hf)
        m hwp

@[expose] def mrOptionAddProc (hasVal x y : UInt64) : NativeProc where
  unit := miniRustDemoUnit
  fn := "mr_option_add"
  abi := mrOptionAddAbi hasVal x y
  dom := mrOptionAddDom hasVal x y
  post := mrOptionAddPost hasVal x y
  spec := mrOptionAdd_callSpec hasVal x y

theorem mrOptionAddDom_empty (hasVal x y : UInt64) : mrOptionAddDom hasVal x y #[] = true := rfl

end

/-! ## 7. Strict `<= std3` Axiom Verification -/

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrCheckedAdd_compiled_wp' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrCheckedAdd_compiled_wp

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrSumArray_compiled_wp' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSumArray_compiled_wp

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrMutRefSwap_compiled_wp' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrMutRefSwap_compiled_wp

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrOptionAdd_compiled_wp' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrOptionAdd_compiled_wp

/--
info: 'LeanQbe.T.Frontend.MiniRust.miniRustDemoMod_ok' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms miniRustDemoMod_ok

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrMutRefSwap_callSpec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrMutRefSwap_callSpec

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrOptionAdd_callSpec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrOptionAdd_callSpec

end LeanQbe.T.Frontend.MiniRust
