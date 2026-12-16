/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0FastProt
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Reusable Symbolic `val_copy_vk` Transfer (`FiveCoreBoot0VkCopy`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
Encodes symbolic `ExtPoint` words `w 0 .. w 39` as closed `Nat` tags `FUnk + 1 + i` inside `FSram`
and `FR32`, runs all `857` real instructions (`479 + 1 + 377`, `0x6000_ad70 → 0x6000_ae36 →
0x6000_ae3a → 0x6000_ae9a`) on all `4` burned-in root keys (`k : Fin 4`) by closed-term `decide`
in ~22s total, and lifts soundness directly through `rxExecOp_sound` to prove
`MemHasVerifyingKey st'.mach.data.dmem 0x611f_f5c4#32 (bao1xBoot0Pubkeys k).pk` for arbitrary
`A : ExtPoint` across all `5` real-boot calls (`sc1` + `validate_image` slots `0..3`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Closed Symbolic Tag Executor `vRun` Over `FCache` (`@[expose] public`) -/

@[expose] public section

/-- All `31` compact code ranges (`312` unique PCs) executed by `val_copy_vk` (`857` steps). -/
def vkCopyRanges : FChunks (Nat × Nat) :=
  .node
    (.node
      (.node
        (.leaf [(0x6000750c, 16), (0x6000752e, 1), (0x6000ad70, 16), (0x6000ada6, 16)])
        (.leaf [(0x6000add8, 16), (0x6000ae00, 16), (0x6000ae34, 16), (0x6000ae62, 16)]))
      (.node
        (.leaf [(0x6000ae96, 1), (0x6001392e, 12), (0x6001398a, 8), (0x600139c8, 16)])
        (.leaf [(0x600139f0, 3), (0x60013a0e, 16), (0x60013a3c, 4), (0x60013a5a, 9)])))
    (.node
      (.node
        (.leaf [(0x60013a7c, 16), (0x60013aa2, 6), (0x60013ac2, 4), (0x60013ade, 5)])
        (.leaf [(0x60013af0, 16), (0x60013b32, 16), (0x60013b64, 8), (0x60013bea, 16)]))
      (.node
        (.leaf [(0x60013c10, 1), (0x60013c2a, 10), (0x60013df4, 2), (0x60013e68, 8)])
        (.leaf [(0x60013e98, 16), (0x60013ece, 2), (0x60013ede, 9)])))

/-- Pre-decoded `FCache` for `val_copy_vk` (`312` PCs). -/
def vkFCache : FCache := fCachePopTree (fun _ => true) vkCopyRanges (.leaf none)

/-- Decode a tagged `Nat` value under symbolic word table `w`:
`< FUnk` is concrete, `FUnk` is unknown (`none`), `FUnk + 1 + i` is symbolic `some (w i)`. -/
def vValToOpt (w : Nat → BitVec 32) (v : Nat) : Option (BitVec 32) :=
  if v < FUnk then some (BitVec.ofNat 32 v)
  else if v == FUnk then none
  else some (w (v - FUnk - 1))

/-- Strict symbolic-tag single-op executor covering all `val_copy_vk` opcodes. -/
def vExecOp (fop : FOp) (_dt dt' : Nat) (r : FR32) (lo hi : FSram) : Option FState :=
  match fop with
  | .lw rd rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      if addr % 4 != 0 then none
      else if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
        match r.set rd (hi.get 6 ((addr - 0x611f_c000) / 4)) with
        | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
      else if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
        match r.set rd (lo.get 7 ((addr - 0x6100_0000) / 4)) with
        | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
      else if 0x6000_0000 ≤ addr && addr + 4 ≤ 0x6000_0000 + 93296 then
        let off := addr - 0x6000_0000
        let v := (boot0ByteAt off).toNat ||| ((boot0ByteAt (off + 1)).toNat <<< 8) |||
                 ((boot0ByteAt (off + 2)).toNat <<< 16) ||| ((boot0ByteAt (off + 3)).toNat <<< 24)
        match r.set rd v with
        | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
      else none
    else none
  | .sw rs2 rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      if addr % 4 != 0 then none
      else if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
        hi.withSet 6 ((addr - 0x611f_c000) / 4) (r.get rs2) fun hi' => some ⟨nxt, dt', r, lo, hi'⟩
      else if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
        lo.withSet 7 ((addr - 0x6100_0000) / 4) (r.get rs2) fun lo' => some ⟨nxt, dt', r, lo', hi⟩
      else none
    else none
  | .setImm rd imm nxt =>
    match r.set rd imm with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .addi rd rs1 imm nxt =>
    let v := r.get rs1
    let res := if imm == 0 then v else if v < FUnk then (v + imm) % FUnk else FUnk
    match r.set rd res with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .andi rd rs1 imm nxt =>
    let v := r.get rs1
    let res := if v < FUnk then v &&& imm else FUnk
    match r.set rd res with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .slli rd rs1 sh nxt =>
    let v := r.get rs1
    let res := if v < FUnk then (v <<< sh) % FUnk else FUnk
    match r.set rd res with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .add rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let res := if a < FUnk && b < FUnk then (a + b) % FUnk else FUnk
    match r.set rd res with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .sub rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let res := if a < FUnk && b < FUnk then (a + (FUnk - b)) % FUnk else FUnk
    match r.set rd res with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .andOp rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let res := if a < FUnk && b < FUnk then a &&& b else FUnk
    match r.set rd res with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .orOp rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let res := if a < FUnk && b < FUnk then a ||| b else FUnk
    match r.set rd res with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .jal rd tgt nxt =>
    match r.set rd nxt with | ⟨rl, rh⟩ => some ⟨tgt, dt', ⟨rl, rh⟩, lo, hi⟩
  | .jalr rd rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let tgt := ((b + imm) % FUnk) &&& 0xFFFF_FFFE
      match r.set rd nxt with | ⟨rl, rh⟩ => some ⟨tgt, dt', ⟨rl, rh⟩, lo, hi⟩
    else none
  | .beq r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if a == b then tgt else nxt, dt', r, lo, hi⟩ else none
  | .bne r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if a != b then tgt else nxt, dt', r, lo, hi⟩ else none
  | .bltu r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if a < b then tgt else nxt, dt', r, lo, hi⟩ else none
  | .bgeu r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if b ≤ a then tgt else nxt, dt', r, lo, hi⟩ else none
  | .loadSub .W8 false rd rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      if 0x6000_0000 ≤ addr && addr < 0x6000_0000 + 93296 then
        match r.set rd (boot0ByteAt (addr - 0x6000_0000)).toNat with
        | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
      else if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
        let v := fReadSram .W8 false addr 7 0x6100_0000 lo
        match r.set rd v with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
      else if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
        let v := fReadSram .W8 false addr 6 0x611f_c000 hi
        match r.set rd v with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo, hi⟩
      else none
    else none
  | .storeSub .W8 rs2 rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      let sv := r.get rs2
      if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
        let nw := fSpliceSram .W8 addr 7 0x6100_0000 lo sv
        if nw == 0x2_0000_0000 then none
        else lo.withSet 7 ((addr - 0x6100_0000) / 4) nw fun lo' => some ⟨nxt, dt', r, lo', hi⟩
      else if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
        let nw := fSpliceSram .W8 addr 6 0x611f_c000 hi sv
        if nw == 0x2_0000_0000 then none
        else hi.withSet 6 ((addr - 0x611f_c000) / 4) nw fun hi' => some ⟨nxt, dt', r, lo, hi'⟩
      else none
    else none
  | .amoOr rd rs1 rs2 nxt =>
    let addr := r.get rs1
    if addr < FUnk && addr % 4 == 0 then
      if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
        let idx := (addr - 0x6100_0000) / 4
        let old := lo.get 7 idx; let sv := r.get rs2
        let nv := if old < FUnk && sv < FUnk then old ||| sv else FUnk
        let oldOut := if old < FUnk then old else FUnk
        lo.withSet 7 idx nv fun lo' =>
          match r.set rd oldOut with | ⟨rl, rh⟩ => some ⟨nxt, dt', ⟨rl, rh⟩, lo', hi⟩
      else none
    else none
  | .nop nxt => some ⟨nxt, dt', r, lo, hi⟩
  | _ => none

def vStep (c : FCache) (s : FState) : Option FState :=
  match s with
  | ⟨pc, dt, r, lo, hi⟩ =>
    if !(0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0) then none
    else match c.get 8 ((pc - 0x6000_0000) / 2) with
      | none => none
      | some fop =>
        let dt' := dt + 1
        if dt' == 999999999 then none
        else vExecOp fop dt dt' r lo hi

def vRunSmall (c : FCache) : Nat → FState → Option FState
  | 0, s => some s
  | n + 1, s => match vStep c s with | none => none | some s1 => vRunSmall c n s1

def vRun (c : FCache) : Nat → Nat → FState → Option FState
  | 0, n, s => if n == 0 then some s else none
  | f + 1, n, s =>
    if n ≤ 16 then vRunSmall c n s
    else let half := n / 2
      match vRun c f half s with | none => none | some s1 => vRun c f (n - half) s1

def vSymHiTree : FChunks (Nat × Nat) :=
  .node
    (.node
      (.leaf [(3599, 1), (3600, FUnk+1), (3601, FUnk+2), (3602, FUnk+3), (3603, FUnk+4),
            (3604, FUnk+5), (3605, FUnk+6), (3606, FUnk+7)])
      (.leaf [(3607, FUnk+8), (3608, FUnk+9), (3609, FUnk+10), (3610, FUnk+11), (3611, FUnk+12),
            (3612, FUnk+13), (3613, FUnk+14), (3614, FUnk+15)]))
    (.node
      (.node
        (.leaf [(3615, FUnk+16), (3616, FUnk+17), (3617, FUnk+18), (3618, FUnk+19), (3619, FUnk+20),
              (3620, FUnk+21), (3621, FUnk+22), (3622, FUnk+23)])
        (.leaf [(3623, FUnk+24), (3624, FUnk+25), (3625, FUnk+26), (3626, FUnk+27), (3627, FUnk+28),
              (3628, FUnk+29), (3629, FUnk+30), (3630, FUnk+31)]))
      (.leaf [(3631, FUnk+32), (3632, FUnk+33), (3633, FUnk+34), (3634, FUnk+35), (3635, FUnk+36),
            (3636, FUnk+37), (3637, FUnk+38), (3638, FUnk+39), (3639, FUnk+40)]))

def vSymLoTree : FChunks (Nat × Nat) :=
  .leaf [(2, 0), (3, 0), (5, 0x6100_6000), (6, 0x6100_6000), (7, 0x6104_6000), (6144, 0x40000),
        (6145, 0)]

def vInitState (k : Fin 4) : FState :=
  mkFSnapTree 0x6000_ad70 0
    (.leaf [(2, 0x611f_f42c), (8, 0), (24, 0x611f_f9ec), (27, 0x6000_00bc + 36 * k.val)])
    vSymLoTree vSymHiTree

def vkPkWordsNat (k : Fin 4) : List Nat :=
  match k.val with
  | 0 =>
      [0x985f7aa8, 0x51fbabda, 0xe5c2c32f, 0xeb3b9b74, 0xd2882319, 0xdda76001, 0x9dfb8858,
      0x3a5209a4]
  | 1 =>
      [0xc65d1379, 0xf7f4af67, 0x03b952d3, 0xbf8e7828, 0x7886c792, 0x77b33821, 0x19150b37,
      0x8828314e]
  | 2 =>
      [0x29999780, 0x404ed0ed, 0xca524b12, 0xb254aee9, 0x2af7df4b, 0x4c008a7b, 0xd15b0641,
      0xa7782040]
  | _ =>
      [0xe3ea9b1c, 0x75c8ea2a, 0x9480c107, 0x1cff7e38, 0x82426174, 0x5281fdaf, 0x2e3571d8,
      0xbb583fdf]

def vExtIdxTree : FChunks Nat :=
  .node
    (.node (.leaf [0, 1, 2, 3, 4, 5, 6, 7]) (.leaf [8, 9, 10, 11, 12, 13, 14, 15]))
    (.node (.node (.leaf [16, 17, 18, 19, 20, 21, 22, 23]) (.leaf [24, 25, 26, 27, 28, 29, 30, 31]))
      (.leaf [32, 33, 34, 35, 36, 37, 38, 39]))

def vCheckKey (k : Fin 4) : Bool :=
  match vRun vkFCache 10 479 (vInitState k) with
  | none => false
  | some s1 =>
    if s1.pc != 0x6000_ae36 || s1.regs.get 20 != 1 then false
    else match vRun vkFCache 2 1 s1 with
      | none => false
      | some s2 =>
        if s2.pc != 0x6000_ae3a then false
        else match vRun vkFCache 10 377 s2 with
          | none => false
          | some s3 =>
            s3.pc == 0x6000_ae9a &&
            ([0, 1, 2, 3, 4, 5, 6,
              7].all fun j => s3.sramHi.get 6 (3441 + j) == (vkPkWordsNat k).getD j 0) &&
            vExtIdxTree.all (fun i => s3.sramHi.get 6 (3449 + i) == FUnk + 1 + i)

end -- @[expose] public section

/-! ## 2. Soundness of `vRun` via `rxExecOp_sound` (`<= std3`) -/

private def vTreeMap {α β : Type} (f : α → β) : Tree4 α → Tree4 β
  | .leaf v => .leaf (f v)
  | .node c0 c1 c2 c3 => .node (vTreeMap f c0) (vTreeMap f c1) (vTreeMap f c2) (vTreeMap f c3)

private theorem vTreeMap_get {α β : Type} (f : α → β) :
    ∀ (d : Nat) (t : Tree4 α) (i : Nat), (vTreeMap f t).get d i = f (t.get d i)
  | 0, .leaf _, _ => rfl
  | 0, .node c0 _ _ _, _ => vTreeMap_get f 0 c0 0
  | _ + 1, .leaf _, _ => rfl
  | d + 1, .node c0 c1 c2 c3, i => by
    unfold vTreeMap Tree4.get
    cases i % 4 with
    | zero => exact vTreeMap_get f d c0 (i / 4)
    | succ r1 => cases r1 with
      | zero => exact vTreeMap_get f d c1 (i / 4)
      | succ r2 => cases r2 with
        | zero => exact vTreeMap_get f d c2 (i / 4)
        | succ _ => exact vTreeMap_get f d c3 (i / 4)

@[expose] public def VStateMatches (t0 : Nat) (w : Nat →
  BitVec 32) (fs : FState) (st : MmioState 32) : Prop :=
  fs.pc < FUnk ∧
  st.mach.pc = pc64 (BitVec.ofNat 32 fs.pc) ∧
  st.tick = t0 + fs.dt ∧
  (∀ (r : Reg) (v : BitVec 32),
    vValToOpt w (fs.regs.get r.toFin.val) = some v → st.mach.data.regs.get r = v) ∧
  (∀ (i : Nat) (v : BitVec 32), i < 4 ^ 7 → vValToOpt w (fs.sramLo.get 7 i) = some v →
    Mem.loadInt st.mach.data.dmem (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * i)) 4 =
      some (v.toNat : Int)) ∧
  (∀ (i : Nat) (v : BitVec 32), i < 4 ^ 6 → vValToOpt w (fs.sramHi.get 6 i) = some v →
    Mem.loadInt st.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * i)) 4 =
      some (v.toNat : Int))

public def vSramToRx (w : Nat → BitVec 32) (t : FSram) : RxSram :=
  vTreeMap (vValToOpt w) t

@[expose] public def vToRx (w : Nat → BitVec 32) (fs : FState) : RxState where
  pc := BitVec.ofNat 32 fs.pc
  dt := fs.dt
  regs := Tree4.ofFn 3 (fun i => vValToOpt w (fs.regs.get i))
  sramLo := vSramToRx w fs.sramLo
  sramHi := vSramToRx w fs.sramHi

public theorem vToRx_regs_get (w : Nat → BitVec 32) (fs : FState) (r : Reg) :
    (vToRx w fs).regs.get r = vValToOpt w (fs.regs.get r.toFin.val) := by
  unfold vToRx RxRegs.get; dsimp only
  by_cases h0 : r.toFin.val = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    have hZ : fs.regs.get 0 = 0 := by cases fs.regs; rfl
    rw [hZ]; rfl
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    exact Tree4.get_ofFn 3 _ r.toFin.val (by have := r.toFin.isLt; omega)

public theorem vToRx_matches {t0 : Nat} {w : Nat → BitVec 32} {fs : FState} {st : MmioState 32}
    (h : VStateMatches t0 w fs st) : RxStateMatches t0 (vToRx w fs) st := by
  refine ⟨h.2.1, h.2.2.1, fun r v hv => ?_, fun i v hi hv => ?_, fun i v hi hv => ?_⟩
  · rw [vToRx_regs_get] at hv; exact h.2.2.2.1 r v hv
  · dsimp only [vToRx, vSramToRx] at hv; rw [vTreeMap_get] at hv; exact h.2.2.2.2.1 i v hi hv
  · dsimp only [vToRx, vSramToRx] at hv; rw [vTreeMap_get] at hv; exact h.2.2.2.2.2 i v hi hv

public theorem vValToOpt_lt {w : Nat → BitVec 32} {v : Nat} (h : v < FUnk) :
    vValToOpt w v = some (BitVec.ofNat 32 v) := by
  unfold vValToOpt; rw [ite_eq_left h]

public theorem vValToOpt_unk (w : Nat → BitVec 32) : vValToOpt w FUnk = none := rfl

public theorem v_bv32_add_nat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 ((a + b) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_mod _ _).symm

public theorem v_nextPc_eq (pc sz : Nat) :
    BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 ((pc + sz) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact (Nat.add_mod pc sz (2 ^ 32)).symm.trans (Nat.mod_mod _ _).symm

public theorem v_bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem v_isAligned_w32 {addr : Nat} (hLt : addr < FUnk) (hAl : addr % 4 = 0) :
    isAligned .W32 (BitVec.ofNat 32 addr) = true := by
  unfold isAligned; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hLt, hAl]

private theorem v_rxPackU32_eq (b0 b1 b2 b3 : UInt8) :
    rxPackU32 b0 b1 b2 b3 = BitVec.ofNat 32
      (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)) := by
  unfold rxPackU32; apply BitVec.eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hS1 : b1.toNat <<< 8 < 2 ^ 32 := by simp only [Nat.shiftLeft_eq]; omega
  have hS2 : b2.toNat <<< 16 < 2 ^ 32 := by simp only [Nat.shiftLeft_eq]; omega
  have hS3 : b3.toNat <<< 24 < 2 ^ 32 := by simp only [Nat.shiftLeft_eq]; omega
  have hOrLt : (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) |||
    (b3.toNat <<< 24)) < 2 ^ 32 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) hS1) hS2) hS3
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt hOrLt]
  rw [Nat.or_comm (b3.toNat <<< 24), Nat.or_comm (b2.toNat <<< 16), Nat.or_comm (b1.toNat <<< 8)]

private theorem v_realUnmapped_false_sram {addr : Nat}
    (hSram : 0x6100_0000 ≤ addr ∧ addr < 0x6120_0000) :
    realUnmappedAddrB (BitVec.ofNat 32 addr) = false := by
  have hLt : addr < 2 ^ 32 := by omega
  have hN : (BitVec.ofNat 32 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  unfold realUnmappedAddrB; simp [hN, hSram.1, hSram.2]

private theorem v_realUnmapped_false_rom {addr : Nat}
    (hRom : 0x6000_0000 ≤ addr ∧ addr < 0x6000_0000 + 93296) :
    realUnmappedAddrB (BitVec.ofNat 32 addr) = false := by
  have hLt : addr < 2 ^ 32 := by omega
  have hN : (BitVec.ofNat 32 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  unfold realUnmappedAddrB; simp [hN, hRom.1, hRom.2]

private theorem v_readRoByte_none_sram (x : BitVec 32) {addr : Nat}
    (hSram : 0x6100_0000 ≤ addr ∧ addr < 0x6120_0000) :
    rxReadRoByte x (BitVec.ofNat 32 addr) = none := by
  have hLt : addr < 2 ^ 32 := by omega
  have hN : (BitVec.ofNat 32 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  unfold rxReadRoByte rxReadRoByteGen; dsimp only; rw [hN]
  rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
      ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]

private theorem v_readRoByte_rom_gen (stage1 : ByteArray) (x : BitVec 32) {addr : Nat}
    (hRom : 0x6000_0000 ≤ addr ∧ addr < 0x6000_0000 + 93296) :
    rxReadRoByteGen stage1 x (BitVec.ofNat 32 addr) = some (boot0ByteAt (addr - 0x6000_0000)) := by
  have hLt : addr < 2 ^ 32 := by omega
  have hN : (BitVec.ofNat 32 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  unfold rxReadRoByteGen; dsimp only; rw [hN]
  rw [show (0x6000_0000 ≤ addr && addr < 0x6000_0000 + 93296) = true by simp; omega]
  rfl

private theorem v_readRo_rom_w8 (x : BitVec 32) {addr : Nat}
    (hRom : 0x6000_0000 ≤ addr ∧ addr < 0x6000_0000 + 93296) :
    rxReadRo x (BitVec.ofNat 32 addr) .W8 =
      some (BitVec.ofNat 32 (boot0ByteAt (addr - 0x6000_0000)).toNat) := by
  unfold rxReadRo rxReadRoByte; rw [v_readRoByte_rom_gen vexStage1Bytes x hRom]
  simp only [Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  have hB256 : (boot0ByteAt (addr - 0x6000_0000)).toNat < 2 ^ 32 :=
    Nat.lt_trans (boot0ByteAt _).toBitVec.isLt (by decide)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt hB256]

private theorem v_readRo_none_sram (x : BitVec 32) {addr : Nat} (mw : MemWidth)
    (hSram : 0x6100_0000 ≤ addr ∧ addr < 0x6120_0000) :
    rxReadRo x (BitVec.ofNat 32 addr) mw = none := by
  cases mw <;> simp only [rxReadRo, v_readRoByte_none_sram x hSram, Option.map_none]

private theorem v_bool_and_le_true {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    (decide (a ≤ b) && decide (c ≤ d)) = true := by simp [h1, h2]

private theorem v_bool_and_le_false {a b c d : Nat} (h : ¬(a ≤ b ∧ c ≤ d)) :
    (decide (a ≤ b) && decide (c ≤ d)) = false := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem v_regs_of_rx_reg {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram}
    {rf : RegFile 32} {rd : Reg} {newV : Nat} {rxV : Option (BitVec 32)}
    (hMRx : RxRegsAgrees ((vToRx w ⟨0, 0, r, lo, hi⟩).regs.set rd rxV) rf)
    (hNew : ∀ v, vValToOpt w newV = some v → rxV = some v) :
    ∀ (reg : Reg) (v : BitVec 32),
      vValToOpt w ((r.set rd.toFin.val newV).get reg.toFin.val) = some v →
      rf.get reg = v := by
  intro reg v hv
  rw [fr32_get_set _ rd.toFin.val reg.toFin.val newV rd.toFin.isLt reg.toFin.isLt] at hv
  by_cases h0 : reg.toFin.val = 0
  · simp only [h0, ↓reduceIte] at hv
    have hZ : vValToOpt w 0 = some 0#32 := rfl
    rw [hZ] at hv; injection hv with he; subst he
    have hrx : reg = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx; exact regFile_get_x0 _
  · simp only [h0, ↓reduceIte] at hv
    by_cases hEq : reg.toFin.val = rd.toFin.val
    · simp only [hEq, ↓reduceIte] at hv
      have hrx : reg = rd := Reg.toFin_inj.mp (Fin.ext hEq); subst hrx
      have hRx : ((vToRx w ⟨0, 0, r, lo, hi⟩).regs.set reg rxV).get reg = some v := by
        unfold RxRegs.get RxRegs.set
        simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        rw [Tree4.get_set_same]; exact hNew v hv
      exact hMRx reg v hRx
    · simp only [hEq, ↓reduceIte] at hv
      have hRx : ((vToRx w ⟨0, 0, r, lo, hi⟩).regs.set rd rxV).get reg = some v := by
        unfold RxRegs.get RxRegs.set
        simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        by_cases hrd0 : rd.toFin.val = 0
        · simp only [hrd0, beq_self_eq_true, ↓reduceIte]
          dsimp only [vToRx]
          rw [Tree4.get_ofFn 3 _ reg.toFin.val (by have := reg.toFin.isLt; omega)]; exact hv
        · simp only [beq_false_of_ne hrd0, Bool.false_eq_true, ↓reduceIte]
          rw [Tree4.get_set_ne 3 _ rd.toFin.val reg.toFin.val _ (by have := rd.toFin.isLt; omega)
            (by have := reg.toFin.isLt; omega) (Ne.symm hEq)]
          dsimp only [vToRx]
          rw [Tree4.get_ofFn 3 _ reg.toFin.val (by have := reg.toFin.isLt; omega)]; exact hv
      exact hMRx reg v hRx

public theorem v_matches_of_rx_reg {t0 pc' dt' : Nat} {w : Nat → BitVec 32}
    {r : FR32} {lo hi : FSram} {st' : MmioState 32} {rd : Reg} {newV : Nat}
      {rxV : Option (BitVec 32)}
    (hPcLt : pc' < FUnk)
    (hMRx : RxStateMatches t0
      { pc := BitVec.ofNat 32 pc', dt := dt', regs := (vToRx w ⟨0, 0, r, lo, hi⟩).regs.set rd rxV,
        sramLo := (vToRx w ⟨0, 0, r, lo, hi⟩).sramLo, sramHi :=
          (vToRx w ⟨0, 0, r, lo, hi⟩).sramHi } st')
    (hNew : ∀ v, vValToOpt w newV = some v → rxV = some v) :
    VStateMatches t0 w ⟨pc', dt', r.set rd.toFin.val newV, lo, hi⟩ st' :=
  ⟨hPcLt, hMRx.1, hMRx.2.1, v_regs_of_rx_reg hMRx.2.2.1 hNew,
    fun i v hi' hv =>
      hMRx.2.2.2.1 i v hi' (by dsimp only [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv),
    fun i v hi' hv =>
      hMRx.2.2.2.2 i v hi' (by dsimp only [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv)⟩

private theorem v_matches_of_rx_sramHi {t0 pc' dt' idx newV : Nat} {w : Nat → BitVec 32}
    {r : FR32} {lo hi : FSram} {st' : MmioState 32} {rxV : Option (BitVec 32)}
    (hPcLt : pc' < FUnk) (hIdx : idx < 4 ^ 6)
    (hMRx : RxStateMatches t0
      { pc := BitVec.ofNat 32 pc', dt := dt', regs := (vToRx w ⟨0, 0, r, lo, hi⟩).regs,
        sramLo := (vToRx w ⟨0, 0, r, lo, hi⟩).sramLo,
        sramHi := (vToRx w ⟨0, 0, r, lo, hi⟩).sramHi.set 6 idx rxV } st')
    (hNew : ∀ v, vValToOpt w newV = some v → rxV = some v) :
    VStateMatches t0 w ⟨pc', dt', r, lo, hi.set 6 idx newV⟩ st' := by
  refine ⟨hPcLt, hMRx.1, hMRx.2.1, fun reg v hv => ?_, fun i v hi' hv => ?_, fun i v hi' hv => ?_⟩
  · exact hMRx.2.2.1 reg v (by rw [vToRx_regs_get]; exact hv)
  · exact hMRx.2.2.2.1 i v hi' (by dsimp only [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv)
  · by_cases hEq : idx = i
    · subst hEq; rw [Tree4.get_set_same] at hv
      exact hMRx.2.2.2.2 idx v hi' (by rw [Tree4.get_set_same]; exact hNew v hv)
    · rw [Tree4.get_set_ne 6 _ idx i _ hIdx hi' hEq] at hv
      exact hMRx.2.2.2.2 i v hi'
        (by
        rw [Tree4.get_set_ne 6 _ idx i _ hIdx hi' hEq]; dsimp only [vToRx,
        vSramToRx]; rw [vTreeMap_get]; exact hv)

private theorem v_matches_of_rx_sramLo {t0 pc' dt' idx newV : Nat} {w : Nat → BitVec 32}
    {r : FR32} {lo hi : FSram} {st' : MmioState 32} {rxV : Option (BitVec 32)}
    (hPcLt : pc' < FUnk) (hIdx : idx < 4 ^ 7)
    (hMRx : RxStateMatches t0
      { pc := BitVec.ofNat 32 pc', dt := dt', regs := (vToRx w ⟨0, 0, r, lo, hi⟩).regs,
        sramLo := (vToRx w ⟨0, 0, r, lo, hi⟩).sramLo.set 7 idx rxV,
        sramHi := (vToRx w ⟨0, 0, r, lo, hi⟩).sramHi } st')
    (hNew : ∀ v, vValToOpt w newV = some v → rxV = some v) :
    VStateMatches t0 w ⟨pc', dt', r, lo.set 7 idx newV, hi⟩ st' := by
  refine ⟨hPcLt, hMRx.1, hMRx.2.1, fun reg v hv => ?_, fun i v hi' hv => ?_, fun i v hi' hv => ?_⟩
  · exact hMRx.2.2.1 reg v (by rw [vToRx_regs_get]; exact hv)
  · by_cases hEq : idx = i
    · subst hEq; rw [Tree4.get_set_same] at hv
      exact hMRx.2.2.2.1 idx v hi' (by rw [Tree4.get_set_same]; exact hNew v hv)
    · rw [Tree4.get_set_ne 7 _ idx i _ hIdx hi' hEq] at hv
      exact hMRx.2.2.2.1 i v hi'
        (by
        rw [Tree4.get_set_ne 7 _ idx i _ hIdx hi' hEq]; dsimp only [vToRx,
        vSramToRx]; rw [vTreeMap_get]; exact hv)
  · exact hMRx.2.2.2.2 i v hi' (by dsimp only [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv)

public theorem v_matches_of_rx_plain {t0 pc' dt' : Nat} {w : Nat → BitVec 32}
    {r : FR32} {lo hi : FSram} {st' : MmioState 32}
    (hPcLt : pc' < FUnk)
    (hMRx : RxStateMatches t0
      { pc := BitVec.ofNat 32 pc', dt := dt', regs := (vToRx w ⟨0, 0, r, lo, hi⟩).regs,
        sramLo := (vToRx w ⟨0, 0, r, lo, hi⟩).sramLo, sramHi :=
          (vToRx w ⟨0, 0, r, lo, hi⟩).sramHi } st') :
    VStateMatches t0 w ⟨pc', dt', r, lo, hi⟩ st' :=
  ⟨hPcLt, hMRx.1, hMRx.2.1,
    fun reg v hv => hMRx.2.2.1 reg v (by rw [vToRx_regs_get]; exact hv),
    fun i v hi' hv =>
      hMRx.2.2.2.1 i v hi' (by dsimp only [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv),
    fun i v hi' hv =>
      hMRx.2.2.2.2 i v hi' (by dsimp only [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv)⟩

public theorem v_step_lw_sound (env : MmioEnv 32) {t0 pc dt sz : Nat} {x : BitVec 32}
    {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram} {s' : FState} {st : MmioState 32}
    {rd rs1 : Reg} {imm : Int64}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w ⟨pc, dt, r, lo, hi⟩ st)
    (hd : boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨.LW rd ⟨rs1, .int64 imm⟩⟩))
    (hStep : vExecOp (.lw rd.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat ((pc +
      sz) % FUnk))
      dt (dt + 1) r lo hi = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtEq := v_nextPc_eq pc sz
  have hEnvN : RxEnvAgrees t0 env (fun _ _ _ => none) := fun _ _ _ _ h => by cases h
  have hMRx0 := vToRx_matches hM
  unfold vExecOp at hStep; dsimp only at hStep
  by_cases hb : r.get rs1.toFin.val < FUnk
  · rw [ite_eq_left hb] at hStep
    let addr := (r.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
    have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
    have hAddrEq : BitVec.ofNat 32 (r.get rs1.toFin.val) + imm.toBitVec.setWidth 32 =
      BitVec.ofNat 32 addr :=
      (congrArg (BitVec.ofNat 32 (r.get rs1.toFin.val) + ·) (v_bv32_ofNat_toNat _)).symm.trans
        (v_bv32_add_nat hb (BitVec.isLt _))
    split at hStep
    · cases hStep
    · rename_i hAlF
      have hAl : addr % 4 = 0 := by
        by_cases h : addr % 4 = 0; exact h
        exfalso; exact hAlF (by change (addr % 4 != 0) = true; simp [bne_iff_ne, h])
      have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true := v_isAligned_w32 hAddrLt hAl
      have hAddrNat : (BitVec.ofNat 32 addr).toNat = addr := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]
      split at hStep
      · rename_i hHi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi
        change 0x611f_c000 ≤ addr ∧ addr < 0x6120_0000 at hHi
        cases hSet : r.set rd.toFin.val (hi.get 6 ((addr - 0x611f_c000) / 4)) with
        | mk rl rh =>
          rw [hSet] at hStep; injection hStep with hEq; subst hEq
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.LW rd ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
                regs :=
                  (vToRx w ⟨pc, dt, r, lo,
                  hi⟩).regs.set rd (vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4))) } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
            rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
            have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
            rw [hPcRx, hNxtEq, hAddrEq, hAlBv]
            have hNotUnm := v_realUnmapped_false_sram (addr := addr) (by omega)
            have hNotRo := v_readRo_none_sram x (addr := addr) .W32 (by omega)
            have hSr : rxSramLoad (vToRx w ⟨pc, dt, r, lo, hi⟩).sramLo (vToRx w ⟨pc, dt, r, lo,
              hi⟩).sramHi
                (BitVec.ofNat 32 addr) .W32 =
                  some (vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4))) := by
              unfold rxSramLoad; dsimp only [vToRx, vSramToRx, MemWidth.bytes]
              rw [hAddrNat, v_bool_and_le_false (by omega),
                v_bool_and_le_true (by omega) (by omega)]
              simp only [Bool.false_eq_true, ↓reduceIte, vTreeMap_get]
              cases vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4)) <;> rfl
            rw [hNotUnm, hNotRo, hSr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hMap : Option.map (rxSextVal .W32 false)
              (vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4))) =
                vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4)) := by
              cases vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4)) <;> rfl
            rw [hMap]; rfl
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          have hM'' := v_matches_of_rx_reg hNxtLt hM' (fun _ h => h)
          rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
      · split at hStep
        · rename_i hLo
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo
          change 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 at hLo
          cases hSet : r.set rd.toFin.val (lo.get 7 ((addr - 0x6100_0000) / 4)) with
          | mk rl rh =>
            rw [hSet] at hStep; injection hStep with hEq; subst hEq
            have hEx : rxExecOp x (fun _ _ _ => none) sz (.LW rd ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc,
              dt, r, lo, hi⟩) =
                some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                  pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
                  regs :=
                    (vToRx w ⟨pc, dt, r, lo,
                    hi⟩).regs.set rd (vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4))) } := by
              unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
              rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
              have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
              rw [hPcRx, hNxtEq, hAddrEq, hAlBv]
              have hNotUnm := v_realUnmapped_false_sram (addr := addr) (by omega)
              have hNotRo := v_readRo_none_sram x (addr := addr) .W32 (by omega)
              have hSr : rxSramLoad (vToRx w ⟨pc, dt, r, lo, hi⟩).sramLo (vToRx w ⟨pc, dt, r, lo,
                hi⟩).sramHi
                  (BitVec.ofNat 32 addr) .W32 =
                    some (vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4))) := by
                unfold rxSramLoad; dsimp only [vToRx, vSramToRx, MemWidth.bytes]
                rw [hAddrNat, v_bool_and_le_true (by omega) (by omega)]
                simp only [↓reduceIte, vTreeMap_get]
                cases vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4)) <;> rfl
              rw [hNotUnm, hNotRo, hSr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hMap : Option.map (rxSextVal .W32 false)
                (vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4))) =
                  vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4)) := by
                cases vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4)) <;> rfl
              rw [hMap]; rfl
            obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
            have hM'' := v_matches_of_rx_reg hNxtLt hM' (fun _ h => h)
            rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
        · split at hStep
          · rename_i hRom
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hRom
            change 0x6000_0000 ≤ addr ∧ addr + 4 ≤ 0x6000_0000 + 93296 at hRom
            let off := addr - 0x6000_0000
            have hVLt0 : ((boot0ByteAt off).toNat ||| ((boot0ByteAt (off + 1)).toNat <<< 8) |||
                ((boot0ByteAt (off + 2)).toNat <<< 16) |||
                  ((boot0ByteAt (off + 3)).toNat <<< 24)) < FUnk := by
              have h0 := (boot0ByteAt off).toBitVec.isLt
              have h1 := (boot0ByteAt (off + 1)).toBitVec.isLt
              have h2 := (boot0ByteAt (off + 2)).toBitVec.isLt
              have h3 := (boot0ByteAt (off + 3)).toBitVec.isLt
              have hS1 : (boot0ByteAt (off + 1)).toNat <<< 8 < 2 ^ 32 := by
                simp only [Nat.shiftLeft_eq, UInt8.toNat]; omega
              have hS2 : (boot0ByteAt (off + 2)).toNat <<< 16 < 2 ^ 32 := by
                simp only [Nat.shiftLeft_eq, UInt8.toNat]; omega
              have hS3 : (boot0ByteAt (off + 3)).toNat <<< 24 < 2 ^ 32 := by
                simp only [Nat.shiftLeft_eq, UInt8.toNat]; omega
              exact Nat.or_lt_two_pow
                (Nat.or_lt_two_pow
                (Nat.or_lt_two_pow (by change _ < 2 ^ 32; unfold UInt8.toNat; omega) hS1) hS2) hS3
            have hRo0 : rxReadRo x (BitVec.ofNat 32 addr) .W32 =
                some (BitVec.ofNat 32 ((boot0ByteAt off).toNat |||
                  ((boot0ByteAt (off + 1)).toNat <<< 8) |||
                  ((boot0ByteAt (off + 2)).toNat <<< 16) |||
                    ((boot0ByteAt (off + 3)).toNat <<< 24))) := by
              unfold rxReadRo rxReadRoByte rxReadRoByteGen
              have hA1 : (BitVec.ofNat 32 addr + 1#32).toNat = addr + 1 := by
                rw [BitVec.toNat_add,
                  hAddrNat]; exact Nat.mod_eq_of_lt (by change addr + 1 < 2 ^ 32; omega)
              have hA2 : (BitVec.ofNat 32 addr + 2#32).toNat = addr + 2 := by
                rw [BitVec.toNat_add,
                  hAddrNat]; exact Nat.mod_eq_of_lt (by change addr + 2 < 2 ^ 32; omega)
              have hA3 : (BitVec.ofNat 32 addr + 3#32).toNat = addr + 3 := by
                rw [BitVec.toNat_add,
                  hAddrNat]; exact Nat.mod_eq_of_lt (by change addr + 3 < 2 ^ 32; omega)
              simp only [hAddrNat, hA1, hA2, hA3,
                show (0x6000_0000 ≤ addr && addr < 0x6000_0000 + 93296) = true by simp; omega,
                show (0x6000_0000 ≤ addr + 1 &&
                  addr + 1 < 0x6000_0000 + 93296) = true by simp; omega,
                show (0x6000_0000 ≤ addr + 2 &&
                  addr + 2 < 0x6000_0000 + 93296) = true by simp; omega,
                show (0x6000_0000 ≤ addr + 3 &&
                  addr + 3 < 0x6000_0000 + 93296) = true by simp; omega,
                ↓reduceIte, show addr + 1 - 0x6000_0000 = off + 1 by omega,
                show addr + 2 - 0x6000_0000 = off + 2 by omega,
                show addr + 3 - 0x6000_0000 = off + 3 by omega, Option.some.injEq]
              exact v_rxPackU32_eq _ _ _ _
            generalize hvN : ((boot0ByteAt off).toNat ||| ((boot0ByteAt (off + 1)).toNat <<< 8) |||
              ((boot0ByteAt (off + 2)).toNat <<< 16) |||
                ((boot0ByteAt (off + 3)).toNat <<< 24)) = vN at hStep hVLt0 hRo0
            cases hSet : r.set rd.toFin.val vN with
            | mk rl rh =>
              rw [hSet] at hStep; injection hStep with hEq; subst hEq
              have hEx : rxExecOp x (fun _ _ _ => none) sz (.LW rd ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc,
                dt, r, lo, hi⟩) =
                  some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                    pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
                    regs :=
                      (vToRx w ⟨pc, dt, r, lo, hi⟩).regs.set rd (some (BitVec.ofNat 32 vN)) } := by
                unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
                rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
                have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
                rw [hPcRx, hNxtEq, hAddrEq, hAlBv, hRo0]
                have hNotUnm := v_realUnmapped_false_rom (addr := addr) (by omega)
                rw [hNotUnm]; rfl
              obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
              have hM'' :=
                v_matches_of_rx_reg hNxtLt hM'
                (fun v hv => by rw [vValToOpt_lt hVLt0] at hv; exact hv)
              rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
          · cases hStep
  · rw [ite_eq_right hb] at hStep; cases hStep

public theorem v_step_sw_sound (env : MmioEnv 32) {t0 pc dt sz : Nat} {x : BitVec 32}
    {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram} {s' : FState} {st : MmioState 32}
    {rs2 rs1 : Reg} {imm : Int64}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w ⟨pc, dt, r, lo, hi⟩ st)
    (hd : boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩))
    (hStep : vExecOp (.sw rs2.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat ((pc +
      sz) % FUnk))
      dt (dt + 1) r lo hi = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtEq := v_nextPc_eq pc sz
  have hEnvN : RxEnvAgrees t0 env (fun _ _ _ => none) := fun _ _ _ _ h => by cases h
  have hMRx0 := vToRx_matches hM
  unfold vExecOp at hStep; dsimp only at hStep
  by_cases hb : r.get rs1.toFin.val < FUnk
  · rw [ite_eq_left hb] at hStep
    let addr := (r.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
    have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
    have hAddrEq : BitVec.ofNat 32 (r.get rs1.toFin.val) + imm.toBitVec.setWidth 32 =
      BitVec.ofNat 32 addr :=
      (congrArg (BitVec.ofNat 32 (r.get rs1.toFin.val) + ·) (v_bv32_ofNat_toNat _)).symm.trans
        (v_bv32_add_nat hb (BitVec.isLt _))
    split at hStep
    · cases hStep
    · rename_i hAlF
      have hAl : addr % 4 = 0 := by
        by_cases h : addr % 4 = 0; exact h
        exfalso; exact hAlF (by change (addr % 4 != 0) = true; simp [bne_iff_ne, h])
      have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true := v_isAligned_w32 hAddrLt hAl
      have hAddrNat : (BitVec.ofNat 32 addr).toNat = addr := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]
      split at hStep
      · rename_i hHi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi
        change 0x611f_c000 ≤ addr ∧ addr < 0x6120_0000 at hHi
        rw [Tree4.withSet_eq] at hStep; injection hStep with hEq; subst hEq
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.SW rs2 ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc, dt,
          r, lo, hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
              sramHi :=
                (vToRx w ⟨pc, dt, r, lo,
                hi⟩).sramHi.set 6 ((addr - 0x611f_c000) / 4)
                (vValToOpt w (r.get rs2.toFin.val)) } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
          rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
          have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
          rw [hPcRx, hNxtEq, hAddrEq, hAlBv, vToRx_regs_get]
          have hNotUnm := v_realUnmapped_false_sram (addr := addr) (by omega)
          rw [hNotUnm]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold rxSramStore rxSramUpdateOne; dsimp only [MemWidth.bytes]
          rw [hAddrNat, v_bool_and_le_false (by omega), v_bool_and_le_true (by omega) (by omega)]
          rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        exact ⟨st', hB, hInv',
          v_matches_of_rx_sramHi hNxtLt (by change _ < 4096; omega) hM' (fun _ h => h)⟩
      · split at hStep
        · rename_i hLo
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo
          change 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 at hLo
          rw [Tree4.withSet_eq] at hStep; injection hStep with hEq; subst hEq
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.SW rs2 ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
                sramLo :=
                  (vToRx w ⟨pc, dt, r, lo,
                  hi⟩).sramLo.set 7 ((addr - 0x6100_0000) / 4)
                  (vValToOpt w (r.get rs2.toFin.val)) } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
            rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
            have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
            rw [hPcRx, hNxtEq, hAddrEq, hAlBv, vToRx_regs_get]
            have hNotUnm := v_realUnmapped_false_sram (addr := addr) (by omega)
            rw [hNotUnm]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            unfold rxSramStore rxSramUpdateOne; dsimp only [MemWidth.bytes]
            rw [hAddrNat, v_bool_and_le_true (by omega) (by omega)]
            rfl
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          exact ⟨st', hB, hInv',
            v_matches_of_rx_sramLo hNxtLt (by change _ < 16384; omega) hM' (fun _ h => h)⟩
        · cases hStep
  · rw [ite_eq_right hb] at hStep; cases hStep

private theorem v_lbu_extract_eq (wVal bOff : Nat) (hWLt : wVal < FUnk) :
    ((BitVec.ofNat 32 wVal).extractLsb' (8 * bOff) 8).zeroExtend 32 =
      BitVec.ofNat 32 ((wVal >>> (8 * bOff)) % 256) := by
  apply BitVec.eq_of_toNat_eq
  have hMod : (wVal >>> (8 * bOff)) % 256 < 2 ^ 32 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hWLt, show (2 ^ 8 : Nat) = 256 from rfl,
      Nat.mod_eq_of_lt hMod]

public theorem v_step_lbu_sound (env : MmioEnv 32) {t0 pc dt sz : Nat} {x : BitVec 32}
    {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram} {s' : FState} {st : MmioState 32}
    {rd rs1 : Reg} {imm : Int64}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w ⟨pc, dt, r, lo, hi⟩ st)
    (hd : boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨.LBU rd ⟨rs1, .int64 imm⟩⟩))
    (hStep : vExecOp (.loadSub .W8 false rd.toFin.val rs1.toFin.val
      (imm.toBitVec.setWidth 32).toNat ((pc + sz) % FUnk)) dt (dt + 1) r lo hi = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtEq := v_nextPc_eq pc sz
  have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
  have hEnvN : RxEnvAgrees t0 env (fun _ _ _ => none) := fun _ _ _ _ h => by cases h
  have hMRx0 := vToRx_matches hM
  unfold vExecOp at hStep; dsimp only at hStep
  by_cases hb : r.get rs1.toFin.val < FUnk
  · rw [ite_eq_left hb] at hStep
    let addr := (r.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
    have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
    have hAddrEq : BitVec.ofNat 32 (r.get rs1.toFin.val) + imm.toBitVec.setWidth 32 =
      BitVec.ofNat 32 addr :=
      (congrArg (BitVec.ofNat 32 (r.get rs1.toFin.val) + ·) (v_bv32_ofNat_toNat _)).symm.trans
        (v_bv32_add_nat hb (BitVec.isLt _))
    have hAddrNat : (BitVec.ofNat 32 addr).toNat = addr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]
    have hAlBv : isAligned .W8 (BitVec.ofNat 32 addr) = true := rfl
    split at hStep
    · rename_i hRom
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRom
      change 0x6000_0000 ≤ addr ∧ addr < 0x6000_0000 + 93296 at hRom
      have hBLt0 : (boot0ByteAt (addr - 0x6000_0000)).toNat < FUnk :=
        Nat.lt_trans (boot0ByteAt _).toBitVec.isLt (by decide)
      have hRo0 := v_readRo_rom_w8 x hRom
      generalize hbN : (boot0ByteAt (addr - 0x6000_0000)).toNat = bVal at hStep hBLt0 hRo0
      cases hSet : r.set rd.toFin.val bVal with
      | mk rl rh =>
        rw [hSet] at hStep; injection hStep with hEq; subst hEq
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.LBU rd ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc, dt,
          r, lo, hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
              regs := (vToRx w ⟨pc, dt, r, lo, hi⟩).regs.set rd (some (BitVec.ofNat 32 bVal)) } :=
                by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
          rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
          rw [hPcRx, hNxtEq, hAddrEq, hAlBv, hRo0]
          have hNotUnm := v_realUnmapped_false_rom (addr := addr) hRom
          rw [hNotUnm]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        have hM'' :=
          v_matches_of_rx_reg (newV := bVal) hNxtLt hM'
          (fun v hv => by rw [vValToOpt_lt hBLt0] at hv; exact hv)
        rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
    · split at hStep
      · rename_i hLo
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo
        change 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 at hLo
        let vRead := fReadSram .W8 false addr 7 0x6100_0000 lo
        cases hSet : r.set rd.toFin.val vRead with
        | mk rl rh =>
          rw [hSet] at hStep; injection hStep with hEq; subst hEq
          let rxOut := (vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4))).map
            (fun bv => (bv.extractLsb' (8 * ((addr - 0x6100_0000) % 4)) 8).zeroExtend 32)
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.LBU rd ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
                regs := (vToRx w ⟨pc, dt, r, lo, hi⟩).regs.set rd rxOut } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
            rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
            rw [hPcRx, hNxtEq, hAddrEq, hAlBv]
            have hNotUnm := v_realUnmapped_false_sram (addr := addr) (by omega)
            have hNotRo := v_readRo_none_sram x (addr := addr) .W8 (by omega)
            have hSr : rxSramLoad (vToRx w ⟨pc, dt, r, lo, hi⟩).sramLo (vToRx w ⟨pc, dt, r, lo,
              hi⟩).sramHi
                (BitVec.ofNat 32 addr) .W8 = some rxOut := by
              unfold rxSramLoad; dsimp only [vToRx, vSramToRx, MemWidth.bytes, rxOut]
              rw [hAddrNat, v_bool_and_le_true (by omega) (by omega)]
              simp only [↓reduceIte, vTreeMap_get]
              cases vValToOpt w (lo.get 7 ((addr - 0x6100_0000) / 4)) <;> rfl
            rw [hNotUnm, hNotRo, hSr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hM1 : Option.map (rxSextVal .W8 false) rxOut = rxOut := by cases rxOut <;> rfl
            rw [hM1]; rfl
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          have hM'' := v_matches_of_rx_reg (newV := vRead) hNxtLt hM' (fun v hv => by
            dsimp only [vRead] at hv; unfold fReadSram at hv; dsimp only at hv
            by_cases hWLt : lo.get 7 ((addr - 0x6100_0000) / 4) < FUnk
            · simp only [hWLt, ↓reduceIte, fSextNat, Bool.not_false] at hv
              have hRLt : (lo.get 7 ((addr -
                0x6100_0000) / 4) >>> (8 * ((addr - 0x6100_0000) % 4))) % 256 < FUnk :=
                Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
              rw [ite_eq_left hRLt, vValToOpt_lt hRLt] at hv; injection hv with he; subst he
              dsimp only [rxOut]; rw [vValToOpt_lt hWLt]; simp only [Option.map_some,
                Option.some.injEq]
              exact v_lbu_extract_eq _ _ hWLt
            · simp only [hWLt, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
          rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
      · split at hStep
        · rename_i hHi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi
          change 0x611f_c000 ≤ addr ∧ addr < 0x6120_0000 at hHi
          let vRead := fReadSram .W8 false addr 6 0x611f_c000 hi
          cases hSet : r.set rd.toFin.val vRead with
          | mk rl rh =>
            rw [hSet] at hStep; injection hStep with hEq; subst hEq
            let rxOut := (vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4))).map
              (fun bv => (bv.extractLsb' (8 * ((addr - 0x611f_c000) % 4)) 8).zeroExtend 32)
            have hEx : rxExecOp x (fun _ _ _ => none) sz (.LBU rd ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc,
              dt, r, lo, hi⟩) =
                some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                  pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
                  regs := (vToRx w ⟨pc, dt, r, lo, hi⟩).regs.set rd rxOut } := by
              unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
              rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
              rw [hPcRx, hNxtEq, hAddrEq, hAlBv]
              have hNotUnm := v_realUnmapped_false_sram (addr := addr) (by omega)
              have hNotRo := v_readRo_none_sram x (addr := addr) .W8 (by omega)
              have hSr : rxSramLoad (vToRx w ⟨pc, dt, r, lo, hi⟩).sramLo (vToRx w ⟨pc, dt, r, lo,
                hi⟩).sramHi
                  (BitVec.ofNat 32 addr) .W8 = some rxOut := by
                unfold rxSramLoad; dsimp only [vToRx, vSramToRx, MemWidth.bytes, rxOut]
                rw [hAddrNat, v_bool_and_le_false (by omega),
                  v_bool_and_le_true (by omega) (by omega)]
                simp only [Bool.false_eq_true, ↓reduceIte, vTreeMap_get]
                cases vValToOpt w (hi.get 6 ((addr - 0x611f_c000) / 4)) <;> rfl
              rw [hNotUnm, hNotRo, hSr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hM1 : Option.map (rxSextVal .W8 false) rxOut = rxOut := by cases rxOut <;> rfl
              rw [hM1]; rfl
            obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
            have hM'' := v_matches_of_rx_reg (newV := vRead) hNxtLt hM' (fun v hv => by
              dsimp only [vRead] at hv; unfold fReadSram at hv; dsimp only at hv
              by_cases hWLt : hi.get 6 ((addr - 0x611f_c000) / 4) < FUnk
              · simp only [hWLt, ↓reduceIte, fSextNat, Bool.not_false] at hv
                have hRLt : (hi.get 6 ((addr -
                  0x611f_c000) / 4) >>> (8 * ((addr - 0x611f_c000) % 4))) % 256 < FUnk :=
                  Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
                rw [ite_eq_left hRLt, vValToOpt_lt hRLt] at hv; injection hv with he; subst he
                dsimp only [rxOut]; rw [vValToOpt_lt hWLt]; simp only [Option.map_some,
                  Option.some.injEq]
                exact v_lbu_extract_eq _ _ hWLt
              · simp only [hWLt, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
            rw [hSet] at hM''; exact ⟨st', hB, hInv', hM''⟩
        · cases hStep
  · rw [ite_eq_right hb] at hStep; cases hStep

public theorem v_step_sb_sound (env : MmioEnv 32) {t0 pc dt sz : Nat} {x : BitVec 32}
    {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram} {s' : FState} {st : MmioState 32}
    {rs2 rs1 : Reg} {imm : Int64}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w ⟨pc, dt, r, lo, hi⟩ st)
    (hd : boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨.SB rs2 ⟨rs1, .int64 imm⟩⟩))
    (hStep : vExecOp (.storeSub .W8 rs2.toFin.val rs1.toFin.val
      (imm.toBitVec.setWidth 32).toNat ((pc + sz) % FUnk)) dt (dt + 1) r lo hi = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtEq := v_nextPc_eq pc sz
  have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
  have hEnvN : RxEnvAgrees t0 env (fun _ _ _ => none) := fun _ _ _ _ h => by cases h
  have hMRx0 := vToRx_matches hM
  unfold vExecOp at hStep; dsimp only at hStep
  by_cases hb : r.get rs1.toFin.val < FUnk
  · rw [ite_eq_left hb] at hStep
    let addr := (r.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
    have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
    have hAddrEq : BitVec.ofNat 32 (r.get rs1.toFin.val) + imm.toBitVec.setWidth 32 =
      BitVec.ofNat 32 addr :=
      (congrArg (BitVec.ofNat 32 (r.get rs1.toFin.val) + ·) (v_bv32_ofNat_toNat _)).symm.trans
        (v_bv32_add_nat hb (BitVec.isLt _))
    have hAddrNat : (BitVec.ofNat 32 addr).toNat = addr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]
    have hAlBv : isAligned .W8 (BitVec.ofNat 32 addr) = true := rfl
    have hSplEq : ∀ (old sv bOff : Nat),
        rxSpliceWord (BitVec.ofNat 32 old) bOff .W8 (BitVec.ofNat 32 sv) =
          BitVec.ofNat 32 ((BitVec.ofNat 32 old &&& ~~~(0xFF#32 <<< (8 * bOff))) |||
            ((BitVec.ofNat 32 sv &&& 0xFF#32) <<< (8 * bOff))).toNat :=
              fun _ _ _ => (v_bv32_ofNat_toNat _).symm
    split at hStep
    · rename_i hLo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo
      change 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 at hLo
      split at hStep
      · cases hStep
      · rw [Tree4.withSet_eq] at hStep; injection hStep with hEq; subst hEq
        let idx := (addr - 0x6100_0000) / 4; let bOff := (addr - 0x6100_0000) % 4
        let rxNw := match vValToOpt w (lo.get 7 idx), vValToOpt w (r.get rs2.toFin.val) with
          | some o, some v => some (rxSpliceWord o bOff .W8 v) | _, _ => none
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.SB rs2 ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc, dt,
          r, lo, hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
              sramLo := (vToRx w ⟨pc, dt, r, lo, hi⟩).sramLo.set 7 idx rxNw } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
          rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
          rw [hPcRx, hNxtEq, hAddrEq, hAlBv, vToRx_regs_get]
          have hNU := v_realUnmapped_false_sram (addr := addr) (by omega)
          rw [hNU]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold rxSramStore rxSramUpdateOne
          dsimp only [MemWidth.bytes, vToRx, vSramToRx, idx, bOff, rxNw]
          rw [hAddrNat, v_bool_and_le_true (by omega) (by omega)]
          simp only [↓reduceIte, vTreeMap_get]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        refine ⟨st', hB, hInv', v_matches_of_rx_sramLo hNxtLt (by change _ < 16384; omega) hM' ?_⟩
        intro v hv; unfold fSpliceSram at hv; dsimp only [idx, bOff, rxNw] at hv ⊢
        by_cases hBoth : lo.get 7 ((addr - 0x6100_0000) / 4) < FUnk ∧ r.get rs2.toFin.val < FUnk
        · have hT : (decide (lo.get 7 ((addr - 0x6100_0000) / 4) < FUnk) &&
            decide (r.get rs2.toFin.val < FUnk)) = true := by
            simp [hBoth.1, hBoth.2]
          rw [hT] at hv; simp only [↓reduceIte] at hv
          unfold fSpliceNat at hv; rw [vValToOpt_lt (BitVec.isLt _)] at hv; injection hv with he
          subst he
          rw [vValToOpt_lt hBoth.1, vValToOpt_lt hBoth.2]; exact congrArg some (hSplEq _ _ _)
        · have hF : (decide (lo.get 7 ((addr - 0x6100_0000) / 4) < FUnk) &&
            decide (r.get rs2.toFin.val < FUnk)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases h1 : lo.get 7 ((addr - 0x6100_0000) / 4) < FUnk
            · exact Or.inr (fun h2 => hBoth ⟨h1, h2⟩)
            · exact Or.inl h1
          rw [hF] at hv; simp only [Bool.false_eq_true, ↓reduceIte, vValToOpt_unk] at hv; cases hv
    · split at hStep
      · rename_i hHi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi
        change 0x611f_c000 ≤ addr ∧ addr < 0x6120_0000 at hHi
        split at hStep
        · cases hStep
        · rw [Tree4.withSet_eq] at hStep; injection hStep with hEq; subst hEq
          let idx := (addr - 0x611f_c000) / 4; let bOff := (addr - 0x611f_c000) % 4
          let rxNw := match vValToOpt w (hi.get 6 idx), vValToOpt w (r.get rs2.toFin.val) with
            | some o, some v => some (rxSpliceWord o bOff .W8 v) | _, _ => none
          have hEx : rxExecOp x (fun _ _ _ => none) sz (.SB rs2 ⟨rs1, .int64 imm⟩) (vToRx w ⟨pc, dt,
            r, lo, hi⟩) =
              some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
                pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
                sramHi := (vToRx w ⟨pc, dt, r, lo, hi⟩).sramHi.set 6 idx rxNw } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
            rw [vToRx_regs_get, vValToOpt_lt hb]; dsimp only
            rw [hPcRx, hNxtEq, hAddrEq, hAlBv, vToRx_regs_get]
            have hNU := v_realUnmapped_false_sram (addr := addr) (by omega)
            rw [hNU]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            unfold rxSramStore rxSramUpdateOne
            dsimp only [MemWidth.bytes, vToRx, vSramToRx, idx, bOff, rxNw]
            rw [hAddrNat, v_bool_and_le_false (by omega), v_bool_and_le_true (by omega) (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, vTreeMap_get]; rfl
          obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
          refine ⟨st', hB, hInv', v_matches_of_rx_sramHi hNxtLt (by change _ < 4096; omega) hM' ?_⟩
          intro v hv; unfold fSpliceSram at hv; dsimp only [idx, bOff, rxNw] at hv ⊢
          by_cases hBoth : hi.get 6 ((addr - 0x611f_c000) / 4) < FUnk ∧ r.get rs2.toFin.val < FUnk
          · have hT : (decide (hi.get 6 ((addr - 0x611f_c000) / 4) < FUnk) &&
              decide (r.get rs2.toFin.val < FUnk)) = true := by
              simp [hBoth.1, hBoth.2]
            rw [hT] at hv; simp only [↓reduceIte] at hv
            unfold fSpliceNat at hv; rw [vValToOpt_lt (BitVec.isLt _)] at hv; injection hv with he
            subst he
            rw [vValToOpt_lt hBoth.1, vValToOpt_lt hBoth.2]; exact congrArg some (hSplEq _ _ _)
          · have hF : (decide (hi.get 6 ((addr - 0x611f_c000) / 4) < FUnk) &&
              decide (r.get rs2.toFin.val < FUnk)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              by_cases h1 : hi.get 6 ((addr - 0x611f_c000) / 4) < FUnk
              · exact Or.inr (fun h2 => hBoth ⟨h1, h2⟩)
              · exact Or.inl h1
            rw [hF] at hv; simp only [Bool.false_eq_true, ↓reduceIte, vValToOpt_unk] at hv; cases hv
      · cases hStep
  · rw [ite_eq_right hb] at hStep; cases hStep

public theorem v_step_amo_sound (env : MmioEnv 32) {t0 pc dt sz : Nat} {x : BitVec 32}
    {w : Nat → BitVec 32} {r : FR32} {lo hi : FSram} {s' : FState} {st : MmioState 32}
    {rd r1 r2 : Reg}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : VStateMatches t0 w ⟨pc, dt, r, lo, hi⟩ st)
    (hd : boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨.AMO_W .or rd r1 r2⟩))
    (hStep : vExecOp (.amoOr rd.toFin.val r1.toFin.val r2.toFin.val ((pc + sz) % FUnk))
      dt (dt + 1) r lo hi = some s') :
    ∃ st',
      Boot0Step env st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧ VStateMatches t0 w s' st' :=
      by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtEq := v_nextPc_eq pc sz
  have hPcRx : (vToRx w ⟨pc, dt, r, lo, hi⟩).pc = BitVec.ofNat 32 pc := rfl
  have hEnvN : RxEnvAgrees t0 env (fun _ _ _ => none) := fun _ _ _ _ h => by cases h
  have hMRx0 := vToRx_matches hM
  unfold vExecOp at hStep; dsimp only at hStep
  by_cases hCond : (r.get r1.toFin.val < FUnk && r.get r1.toFin.val % 4 == 0) = true
  · rw [ite_eq_left hCond] at hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
    let addr := r.get r1.toFin.val
    have hAddrNat : (BitVec.ofNat 32 addr).toNat = addr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCond.1]
    have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true := v_isAligned_w32 hCond.1 hCond.2
    split at hStep
    · rename_i hLo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo
      change 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 at hLo
      let idx := (addr - 0x6100_0000) / 4
      let oldOut := if lo.get 7 idx < FUnk then lo.get 7 idx else FUnk
      rw [Tree4.withSet_eq] at hStep
      cases hSet : r.set rd.toFin.val oldOut with
      | mk rl rh =>
        rw [hSet] at hStep; injection hStep with hEq; subst hEq
        let rxOld := vValToOpt w (lo.get 7 idx)
        let rxNv := rxOptBin (· ||| ·) rxOld (vValToOpt w (r.get r2.toFin.val))
        have hEx : rxExecOp x (fun _ _ _ => none) sz (.AMO_W .or rd r1 r2) (vToRx w ⟨pc, dt, r, lo,
          hi⟩) =
            some { vToRx w ⟨pc, dt, r, lo, hi⟩ with
              pc := BitVec.ofNat 32 ((pc + sz) % FUnk), dt := dt + 1,
              regs := (vToRx w ⟨pc, dt, r, lo, hi⟩).regs.set rd rxOld,
              sramLo := (vToRx w ⟨pc, dt, r, lo, hi⟩).sramLo.set 7 idx rxNv } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only
          rw [vToRx_regs_get, vValToOpt_lt hCond.1]; dsimp only
          rw [hPcRx, hNxtEq, hAlBv, vToRx_regs_get]
          have hSr : rxSramLoad (vToRx w ⟨pc, dt, r, lo, hi⟩).sramLo (vToRx w ⟨pc, dt, r, lo,
            hi⟩).sramHi
              (BitVec.ofNat 32 addr) .W32 = some rxOld := by
            unfold rxSramLoad; dsimp only [vToRx, vSramToRx, MemWidth.bytes, rxOld, idx]
            rw [hAddrNat, v_bool_and_le_true (by omega) (by omega)]
            simp only [↓reduceIte, vTreeMap_get]; cases vValToOpt w (lo.get 7 idx) <;> rfl
          rw [hSr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold rxSramStore rxSramUpdateOne; dsimp only [MemWidth.bytes, idx, rxNv]
          rw [hAddrNat, v_bool_and_le_true (by omega) (by omega)]; rfl
        obtain ⟨st', hB, hInv', _, _, _, hM'⟩ := rxExecOp_sound env hEnvN hInv hMRx0 hd hEx
        refine ⟨st', hB, hInv', hNxtLt, hM'.1, hM'.2.1, ?_, ?_, ?_⟩
        · have hMReg :=
            v_regs_of_rx_reg (lo := lo) (hi := hi) (rd := rd) (newV := oldOut)
            (rxV := rxOld) hM'.2.2.1
            (fun v hv => by
              dsimp only [oldOut] at hv; by_cases h1 : lo.get 7 idx < FUnk
              · simp only [h1,
                  ↓reduceIte] at hv; dsimp only [rxOld]; rw [vValToOpt_lt h1] at hv ⊢; exact hv
              · simp only [h1, ↓reduceIte, vValToOpt_unk] at hv; cases hv)
          rw [hSet] at hMReg; exact hMReg
        · intro i v hi' hv
          by_cases hEq : idx = i
          · subst hEq; rw [Tree4.get_set_same] at hv
            apply hM'.2.2.2.1 idx v hi'; rw [Tree4.get_set_same]
            by_cases hB2 : lo.get 7 ((r.get r1.toFin.val - 0x6100_0000) / 4) < FUnk ∧
              r.get r2.toFin.val < FUnk
            · simp only [hB2.1, hB2.2, decide_true, Bool.and_self, ↓reduceIte] at hv
              have hOLt : (lo.get 7 ((r.get r1.toFin.val - 0x6100_0000) / 4) |||
                r.get r2.toFin.val) < FUnk :=
                Nat.or_lt_two_pow (show _ < 2 ^ 32 from hB2.1) (show _ < 2 ^ 32 from hB2.2)
              rw [vValToOpt_lt hOLt] at hv; injection hv with he; subst he
              dsimp only [rxNv, rxOld, idx, addr]
              rw [vValToOpt_lt hB2.1, vValToOpt_lt hB2.2]; unfold rxOptBin; dsimp only; congr 1
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB2.1,
                Nat.mod_eq_of_lt hB2.2]
            · have hF : (decide (lo.get 7 ((r.get r1.toFin.val - 0x6100_0000) / 4) < FUnk) &&
                decide (r.get r2.toFin.val < FUnk)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                by_cases h1 : lo.get 7 ((r.get r1.toFin.val - 0x6100_0000) / 4) < FUnk
                · exact Or.inr (fun h2 => hB2 ⟨h1, h2⟩)
                · exact Or.inl h1
              simp only [hF, Bool.false_eq_true, ↓reduceIte, vValToOpt_unk] at hv; cases hv
          · rw [Tree4.get_set_ne 7 _ idx i _ (by change _ < 16384; omega) hi' hEq] at hv
            exact hM'.2.2.2.1 i v hi'
              (by
              rw [Tree4.get_set_ne 7 _ idx i _ (by change _ < 16384; omega) hi' hEq]; dsimp only
              [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv)
        · intro i v hi' hv
          exact hM'.2.2.2.2 i v hi' (by dsimp only [vToRx, vSramToRx]; rw [vTreeMap_get]; exact hv)
    · cases hStep
  · rw [ite_eq_right hCond] at hStep; cases hStep


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
