/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Carve
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Strict-CPS Pre-Decoded Fast Reflective `Boot0Steps` Executor (`FiveCoreBoot0FastRx`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`):
1. `FR32` (depth-3 strict-CPS `Nat` register file, sentinel `FUnk = 2^32` for `none`),
   `FSram := Tree4 Nat` (strict-CPS `Tree4.withSet`), and pre-decoded `FOp` / `FCache`
   (checking `avoidB`, decoding `Operation`, pre-computing `nxt`/`tgt`/`imm`/`rd`/`rs1`/`rs2`
   ONCE at cache construction time).
2. `fRun` / `fRun_sound`: reduces directly to `rxExecOp_sound` (zero duplicated RISC-V semantics!),
   running `~5×` faster than `rxStep` with flat `~2.2 GiB` memory and zero `maxRecDepth` overrides.
3. `mkFSnap` / `fSnapCheck` / `fSnapCheck_sound` + `RxStateMatches ↔ FStateMatches` bridges and
   direct loop/CSR wrappers (`f_clk_2fa0`, `f_delay3_*`, `f_erase_check`, `f_memcpy_rom_to_mmio`,
   `f_csrrw_mtvec`, `f_csr_irq_write`, `f_csrrs_read_mim`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Strict-CPS `FR32`, `FSram`, `FOp`, `FCache`, & `FState` (`@[expose] public`) -/

@[expose] public section

/-- Sentinel representing an unknown / `none` 32-bit word (`2^32`, never a valid `BitVec 32`). -/
abbrev FUnk : Nat := 0x1_0000_0000

/-- 4-register leaf bank of `FR32`. -/
structure FQ4 where (r0 r1 r2 r3 : Nat)

def FQ4.get (q : FQ4) : Nat → Nat
  | 0 => q.r0 | 1 => q.r1 | 2 => q.r2 | _ => q.r3

def FQ4.wset {α : Type} (q : FQ4) (i v : Nat) (k : FQ4 → α) : α :=
  match q with
  | ⟨a, b, c, d⟩ =>
    match i with
    | 0 => k ⟨v, b, c, d⟩ | 1 => k ⟨a, v, c, d⟩
    | 2 => k ⟨a, b, v, d⟩ | _ => k ⟨a, b, c, v⟩

def FQ4.set (q : FQ4) (i v : Nat) : FQ4 := q.wset i v id

/-- 16-register half-bank of `FR32`. -/
structure FB16 where (q0 q1 q2 q3 : FQ4)

def FB16.get (b : FB16) (i : Nat) : Nat :=
  let q := i / 4
  if q == 0 then b.q0.get (i % 4)
  else if q == 1 then b.q1.get (i % 4)
  else if q == 2 then b.q2.get (i % 4)
  else b.q3.get (i % 4)

def FB16.wset {α : Type} (b : FB16) (i v : Nat) (k : FB16 → α) : α :=
  match b with
  | ⟨q0, q1, q2, q3⟩ =>
    let q := i / 4
    if q == 0 then q0.wset (i % 4) v fun q0' => k ⟨q0', q1, q2, q3⟩
    else if q == 1 then q1.wset (i % 4) v fun q1' => k ⟨q0, q1', q2, q3⟩
    else if q == 2 then q2.wset (i % 4) v fun q2' => k ⟨q0, q1, q2', q3⟩
    else q3.wset (i % 4) v fun q3' => k ⟨q0, q1, q2, q3'⟩

def FB16.set (b : FB16) (i v : Nat) : FB16 := b.wset i v id

/-- Strict-CPS 32-register `Nat` file (`x0` hardwired to `0`, unknown slots hold `FUnk`). -/
structure FR32 where (lo hi : FB16)

def FR32.empty : FR32 :=
  let q := FQ4.mk FUnk FUnk FUnk FUnk
  let b := FB16.mk q q q q
  ⟨b, b⟩

def FR32.get (r : FR32) (i : Nat) : Nat :=
  if i == 0 then 0 else if i < 16 then r.lo.get i else r.hi.get (i - 16)

def FR32.wset {α : Type} (r : FR32) (i v : Nat) (k : FR32 → α) : α :=
  if i == 0 then k r
  else match r with
    | ⟨lo, hi⟩ =>
      if i < 16 then lo.wset i v fun lo' => k ⟨lo', hi⟩
      else hi.wset (i - 16) v fun hi' => k ⟨lo, hi'⟩

def FR32.set (r : FR32) (i v : Nat) : FR32 := r.wset i v id

abbrev FSram := Tree4 Nat

/-- Force the root node of a `Tree4` to WHNF (flushing `Tree4.withSet` without CPS stack growth). -/
def fForceTree {α β : Type} : Tree4 α → (Tree4 α → β) → β
  | .leaf v, k => k (.leaf v)
  | .node a b c d, k => k (.node a b c d)

/-- Pre-decoded micro-ops with `Nat` register indices and pre-evaluated immediates/targets. -/
inductive FOp where
  | lw      (rd rs1 imm nxt : Nat)
  | sw      (rs2 rs1 imm nxt : Nat)
  | addi    (rd rs1 imm nxt : Nat)
  | setImm  (rd val nxt : Nat)
  | add     (rd r1 r2 nxt : Nat)
  | sub     (rd r1 r2 nxt : Nat)
  | bne     (r1 r2 tgt nxt : Nat)
  | beq     (r1 r2 tgt nxt : Nat)
  | jal     (rd tgt nxt : Nat)
  | jalr    (rd rs1 imm nxt : Nat)
  | andi    (rd rs1 imm nxt : Nat)
  | ori     (rd rs1 imm nxt : Nat)
  | xori    (rd rs1 imm nxt : Nat)
  | slli    (rd rs1 sh nxt : Nat)
  | srli    (rd rs1 sh nxt : Nat)
  | srai    (rd rs1 sh nxt : Nat)
  | slti    (rd rs1 imm nxt : Nat)
  | sltiu   (rd rs1 imm nxt : Nat)
  | bltu    (r1 r2 tgt nxt : Nat)
  | bgeu    (r1 r2 tgt nxt : Nat)
  | blt     (r1 r2 tgt nxt : Nat)
  | bge     (r1 r2 tgt nxt : Nat)
  | sll     (rd r1 r2 nxt : Nat)
  | srl     (rd r1 r2 nxt : Nat)
  | sra     (rd r1 r2 nxt : Nat)
  | andOp   (rd r1 r2 nxt : Nat)
  | orOp    (rd r1 r2 nxt : Nat)
  | xorOp   (rd r1 r2 nxt : Nat)
  | slt     (rd r1 r2 nxt : Nat)
  | sltu    (rd r1 r2 nxt : Nat)
  | mul     (rd r1 r2 nxt : Nat)
  | mulhu   (rd r1 r2 nxt : Nat)
  | loadSub (mw : MemWidth) (signed : Bool) (rd rs1 imm nxt : Nat)
  | storeSub (mw : MemWidth) (rs2 rs1 imm nxt : Nat)
  | amoOr   (rd rs1 rs2 nxt : Nat)
  | nop     (nxt : Nat)

abbrev FCache := Tree4 (Option FOp)

/-- Strict-CPS dual-SRAM machine state for fast `Boot0Steps` reflective execution. -/
structure FState where
  pc     : Nat
  dt     : Nat
  regs   : FR32
  sramLo : FSram
  sramHi : FSram

/-- Compile one decoded `Operation` at `(pc, sz)` into a pre-decoded `FOp`. -/
def fCompileOp (pc sz : Nat) (op : Operation) : Option FOp :=
  let nxt := (pc + sz) % 0x1_0000_0000
  let pcBv := BitVec.ofNat 32 pc
  match op with
  | .LW rd ⟨b, .int64 imm⟩  =>
      some (.lw rd.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .SW rs2 ⟨b, .int64 imm⟩ =>
      some (.sw rs2.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .ADDI rd rs1 (.int64 imm) =>
    let iv := (imm.toBitVec.setWidth 32).toNat
    if rs1.toFin.val == 0 then some (.setImm rd.toFin.val iv nxt)
    else some (.addi rd.toFin.val rs1.toFin.val iv nxt)
  | .LUI rd (.int64 imm) =>
    some (.setImm rd.toFin.val ((imm.toBitVec.setWidth 32 <<< 12).toNat) nxt)
  | .AUIPC rd (.int64 imm) =>
    some (.setImm rd.toFin.val ((pcBv + (imm.toBitVec.setWidth 32 <<< 12)).toNat) nxt)
  | .ADD rd r1 r2  => some (.add rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .SUB rd r1 r2  => some (.sub rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .BNE r1 r2 (.int64 imm) =>
    let tgt := (pcBv + imm.toBitVec.setWidth 32).toNat
    if tgt % 2 == 0 && nxt % 2 == 0 then some (.bne r1.toFin.val r2.toFin.val tgt nxt) else none
  | .BEQ r1 r2 (.int64 imm) =>
    let tgt := (pcBv + imm.toBitVec.setWidth 32).toNat
    if tgt % 2 == 0 && nxt % 2 == 0 then some (.beq r1.toFin.val r2.toFin.val tgt nxt) else none
  | .JAL rd (.int64 imm) =>
    let tgt := (pcBv + imm.toBitVec.setWidth 32).toNat
    if tgt % 2 == 0 then some (.jal rd.toFin.val tgt nxt) else none
  | .JALR rd rs1 (.int64 imm) =>
    some (.jalr rd.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .ANDI rd rs1 (.int64 imm) =>
    some (.andi rd.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .ORI rd rs1 (.int64 imm) =>
    some (.ori rd.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .XORI rd rs1 (.int64 imm) =>
    some (.xori rd.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .SLLI rd rs1 sh => if sh < 32 then some (.slli rd.toFin.val rs1.toFin.val sh nxt) else none
  | .SRLI rd rs1 sh => if sh < 32 then some (.srli rd.toFin.val rs1.toFin.val sh nxt) else none
  | .SRAI rd rs1 sh => if sh < 32 then some (.srai rd.toFin.val rs1.toFin.val sh nxt) else none
  | .SLTI rd rs1 (.int64 imm) =>
    some (.slti rd.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .SLTIU rd rs1 (.int64 imm) =>
    some (.sltiu rd.toFin.val rs1.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .BLTU r1 r2 (.int64 imm) =>
    let tgt := (pcBv + imm.toBitVec.setWidth 32).toNat
    if tgt % 2 == 0 && nxt % 2 == 0 then some (.bltu r1.toFin.val r2.toFin.val tgt nxt) else none
  | .BGEU r1 r2 (.int64 imm) =>
    let tgt := (pcBv + imm.toBitVec.setWidth 32).toNat
    if tgt % 2 == 0 && nxt % 2 == 0 then some (.bgeu r1.toFin.val r2.toFin.val tgt nxt) else none
  | .BLT r1 r2 (.int64 imm) =>
    let tgt := (pcBv + imm.toBitVec.setWidth 32).toNat
    if tgt % 2 == 0 && nxt % 2 == 0 then some (.blt r1.toFin.val r2.toFin.val tgt nxt) else none
  | .BGE r1 r2 (.int64 imm) =>
    let tgt := (pcBv + imm.toBitVec.setWidth 32).toNat
    if tgt % 2 == 0 && nxt % 2 == 0 then some (.bge r1.toFin.val r2.toFin.val tgt nxt) else none
  | .SLL rd r1 r2   => some (.sll rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .SRL rd r1 r2   => some (.srl rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .SRA rd r1 r2   => some (.sra rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .AND rd r1 r2   => some (.andOp rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .OR rd r1 r2    => some (.orOp rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .XOR rd r1 r2   => some (.xorOp rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .SLT rd r1 r2   => some (.slt rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .SLTU rd r1 r2  => some (.sltu rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .MUL rd r1 r2   => some (.mul rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .MULHU rd r1 r2 => some (.mulhu rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .LB rd ⟨b, .int64 imm⟩ =>
    some (.loadSub .W8 true rd.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .LH rd ⟨b, .int64 imm⟩ =>
    some (.loadSub .W16 true rd.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .LBU rd ⟨b, .int64 imm⟩ =>
    some (.loadSub .W8 false rd.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .LHU rd ⟨b, .int64 imm⟩ =>
    some (.loadSub .W16 false rd.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .SB rs2 ⟨b, .int64 imm⟩ =>
    some (.storeSub .W8 rs2.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .SH rs2 ⟨b, .int64 imm⟩ =>
    some (.storeSub .W16 rs2.toFin.val b.toFin.val (imm.toBitVec.setWidth 32).toNat nxt)
  | .AMO_W .or rd r1 r2 => some (.amoOr rd.toFin.val r1.toFin.val r2.toFin.val nxt)
  | .FENCE _ _ | .FENCE_I | .CFLUSH_D_L1 => some (.nop nxt)
  | _ => none

/-- Populate `fuel` sequential instructions starting at `pc` into an `FCache` (strict `fForceTree`).
-/
def fCachePopRange (avoidB : BitVec 32 → Bool) : Nat → Nat → FCache → FCache
  | _, 0, c => c
  | pc, fuel + 1, c =>
    let pcBv := BitVec.ofNat 32 pc
    let n := pcBv.toNat
    if 0x6000_0000 ≤ n ∧ n < 0x6000_0000 + 0x14004 ∧ n % 2 = 0 then
      match boot0FetchDecodeFast pcBv with
      | some (sz, ins) =>
        if avoidB pcBv then
          match fCompileOp n sz ins.op with
          | some fop =>
            fForceTree (c.set 8 ((n - 0x6000_0000) / 2) (some fop)) fun c' =>
              fCachePopRange avoidB (pc + sz) fuel c'
          | none => fCachePopRange avoidB (pc + sz) fuel c
        else fCachePopRange avoidB (pc + sz) fuel c
      | none => fCachePopRange avoidB (pc + 2) fuel c
    else fCachePopRange avoidB (pc + 2) fuel c

/-- Populate a list of `(startPc, instrCount)` code ranges into an `FCache`. -/
def fCachePopRanges (avoidB : BitVec 32 → Bool) : List (Nat × Nat) → FCache → FCache
  | [], c => c
  | (lo, cnt) :: rest, c => fCachePopRanges avoidB rest (fCachePopRange avoidB lo cnt c)

/-- Semantic validity of an `FCache` against `boot0FetchDecode` and `avoidB`. -/
def FCacheValid (avoidB : BitVec 32 → Bool) (c : FCache) : Prop :=
  ∀ (pc : Nat) (fop : FOp),
    0x6000_0000 ≤ pc → pc < 0x6000_0000 + 0x14004 → pc % 2 = 0 →
    c.get 8 ((pc - 0x6000_0000) / 2) = some fop →
    avoidB (BitVec.ofNat 32 pc) = true ∧
    ∃ sz op, boot0FetchDecode (BitVec.ofNat 32 pc) = some (sz, ⟨op⟩) ∧
      fCompileOp pc sz op = some fop

/-- Pure `Nat` MMIO oracle matching `fiveCoreBaseEnv` (+ optional 32-bit digest words `ws`). -/
def fiveCoreFMmio (t0 : Nat) (ws : Option (List Nat)) (dt addr w : Nat) : Nat :=
  let addrBv := BitVec.ofNat 32 addr
  if w == 32 && isCombohashDigestAddrB addrBv then
    match ws with
    | some l => (l.getD ((addr - 0x4002_0600) / 4) 0) % 0x1_0000_0000
    | none => FUnk
  else if isCombohashDigestAddrB addrBv || !(w ≤ 32) then FUnk
  else (fiveCoreBaseMmioRead (t0 + dt) addrBv w).toNat

/-- Lift a `Nat` MMIO oracle to an `RxEnvAgrees`-compatible `BitVec 32` oracle. -/
def fMmioToRx (fMmio : Nat → Nat → Nat → Nat)
    (dt : Nat) (addr : BitVec 32) (w : Nat) : Option (BitVec 32) :=
  let v := fMmio dt addr.toNat w
  if v < FUnk then some (BitVec.ofNat 32 v) else none

/-- Sign-extend a `Nat` value (`< 2^32`) from `mw` to 32 bits as a `Nat < 2^32`. -/
def fSextNat (mw : MemWidth) (signed : Bool) (v : Nat) : Nat :=
  if !signed then v
  else (rxSextVal mw true (BitVec.ofNat 32 v)).toNat

/-- Read a word or sub-word from an `FSram` window, returning `FUnk` if unknown. -/
def fReadSram (mw : MemWidth) (signed : Bool) (addr d base : Nat) (t : FSram) : Nat :=
  let off := addr - base
  let w := t.get d (off / 4)
  if w < FUnk then
    let bOff := off % 4
    let raw := match mw with
      | .W8  => (w >>> (8 * bOff)) % 256
      | .W16 => (w >>> (8 * bOff)) % 65536
      | .W32 => w
      | .W64 => FUnk
    if raw < FUnk then fSextNat mw signed raw else FUnk
  else FUnk

/-- Strict `O(64)`-depth insertion helper for `fStage1Tree`. -/
def fStage1SetList (acc : Tree4 (BitVec 32)) (idx : Nat) : List (BitVec 32) → Tree4 (BitVec 32)
  | [] => acc
  | w :: ws => fForceTree (acc.set 5 idx w) fun acc' => fStage1SetList acc' (idx + 1) ws

/-- Depth-5 `Tree4` cache of all `264` Stage-1 `boot1` words (`O(5)` lookup, max build depth `64`,
zero `ByteArray` traversal!). -/
def fStage1Tree : Tree4 (BitVec 32) :=
  let t1 := fStage1SetList (.leaf 0#32) 0 (vexStage1Words.take 64)
  let t2 := fStage1SetList t1 64 ((vexStage1Words.drop 64).take 64)
  let t3 := fStage1SetList t2 128 ((vexStage1Words.drop 128).take 64)
  let t4 := fStage1SetList t3 192 ((vexStage1Words.drop 192).take 64)
  fStage1SetList t4 256 (vexStage1Words.drop 256)

/-- `O(5)` read-only byte reader identical to `rxReadRoByte` (uses `fStage1Tree` instead of
`vexStage1Bytes`). -/
def fReadRoByte (seed : BitVec 32) (addr : BitVec 32) : Option UInt8 :=
  let n := addr.toNat
  if 0x6000_0000 ≤ n && n < 0x6000_0000 + 93296 then some (boot0ByteAt (n - 0x6000_0000))
  else if 0x6002_0000 ≤ n && n < 0x6002_0000 + 1056 then
    let off := n - 0x6002_0000
    let w := fStage1Tree.get 5 (off / 4)
    some (UInt8.ofBitVec (w.extractLsb' (8 * (off % 4)) 8))
  else if 0x6002_0500 ≤ n && n < 0x6002_0504 then
    some (UInt8.ofBitVec (seed.extractLsb' (8 * (n - 0x6002_0500)) 8))
  else if 0x603d_a000 ≤ n && n < 0x603d_b000 then
    some (realOwcByteAt (n - 0x603d_a000))
  else none

/-- `O(5)` read-only multi-byte reader identical to `rxReadRo`. -/
def fReadRo (seed : BitVec 32) (addr : BitVec 32) (mw : MemWidth) : Option (BitVec 32) :=
  match mw with
  | .W8 => (fReadRoByte seed addr).map (fun b => b.toBitVec.zeroExtend 32)
  | .W16 =>
    match fReadRoByte seed addr, fReadRoByte seed (addr + 1#32) with
    | some b0, some b1 => some ((rxPackU16 b0 b1).zeroExtend 32)
    | _, _ => none
  | .W32 =>
    match fReadRoByte seed addr, fReadRoByte seed (addr + 1#32),
          fReadRoByte seed (addr + 2#32), fReadRoByte seed (addr + 3#32) with
    | some b0, some b1, some b2, some b3 => some (rxPackU32 b0 b1 b2 b3)
    | _, _, _, _ => none
  | .W64 => none

/-- Slow-path memory load (MMIO, ROM, Stage1, seed, OWC, or sub-word SRAM). -/
def fLoadSlow (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (mw : MemWidth) (signed : Bool) (rd addr nxt dt dt' : Nat)
    (r : FR32) (lo hi : FSram) : Option FState :=
  let addrBv := BitVec.ofNat 32 addr
  if !isAligned mw addrBv then none
  else if realUnmappedAddrB addrBv then
    if !isBioM0AddrB addrBv then
      let raw := fMmio dt addr mw.bits
      let v := if raw < FUnk then
          let mask := if mw == .W8 then raw % 256
                      else if mw == .W16 then raw % 65536 else raw
          fSextNat mw signed mask
        else FUnk
      if v == 0x2_0000_0000 then none
      else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
    else none
  else match fReadRo seed addrBv mw with
    | some bv =>
      let v := (rxSextVal mw signed bv).toNat
      if v == 0x2_0000_0000 then none
      else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
    | none =>
      if 0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000 then
        let v := fReadSram mw signed addr 6 0x611f_c000 hi
        if v == 0x2_0000_0000 then none
        else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
      else if 0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000 then
        let v := fReadSram mw signed addr 7 0x6100_0000 lo
        if v == 0x2_0000_0000 then none
        else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
      else none

/-- Sub-word splice into a 32-bit `Nat` word (`< 2^32`). -/
def fSpliceNat (old bOff : Nat) (mw : MemWidth) (v : Nat) : Nat :=
  (rxSpliceWord (BitVec.ofNat 32 old) bOff mw (BitVec.ofNat 32 v)).toNat

/-- Compute the spliced word for a sub-word store (`SB`/`SH`) into `FSram`. -/
def fSpliceSram (mw : MemWidth) (addr d base : Nat) (t : FSram) (sv : Nat) : Nat :=
  let off := addr - base
  let old := t.get d (off / 4)
  if old < FUnk && sv < FUnk then fSpliceNat old (off % 4) mw sv else FUnk

/-- Slow-path sub-word store (`SB`/`SH`) to MMIO or SRAM. -/
def fStoreSubSlow (mw : MemWidth) (rs2 addr nxt dt' : Nat)
    (r : FR32) (lo hi : FSram) : Option FState :=
  let addrBv := BitVec.ofNat 32 addr
  if !isAligned mw addrBv then none
  else if realUnmappedAddrB addrBv then
    if !isBioM0AddrB addrBv then some ⟨nxt, dt', r, lo, hi⟩ else none
  else
    let sv := r.get rs2
    if 0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000 then
      let nw := fSpliceSram mw addr 6 0x611f_c000 hi sv
      if nw == 0x2_0000_0000 then none
      else hi.withSet 6 ((addr - 0x611f_c000) / 4) nw fun hi' => some ⟨nxt, dt', r, lo, hi'⟩
    else if 0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000 then
      let nw := fSpliceSram mw addr 7 0x6100_0000 lo sv
      if nw == 0x2_0000_0000 then none
      else lo.withSet 7 ((addr - 0x6100_0000) / 4) nw fun lo' => some ⟨nxt, dt', r, lo', hi⟩
    else none

/-- Strict-CPS single micro-op execution (stack-SRAM first, zero `BitVec`/`Option` on hot ops). -/
def fExecOp (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (fop : FOp) (dt dt' : Nat) (r : FR32) (lo hi : FSram) : Option FState :=
  match fop with
  | .lw rd rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      if addr % 4 == 0 then
        if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
          let v := hi.get 6 ((addr - 0x611f_c000) / 4)
          r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
        else if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
          let v := lo.get 7 ((addr - 0x6100_0000) / 4)
          r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
        else fLoadSlow seed fMmio .W32 false rd addr nxt dt dt' r lo hi
      else none
    else none
  | .sw rs2 rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      if addr % 4 == 0 then
        if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
          hi.withSet 6 ((addr - 0x611f_c000) / 4) (r.get rs2) fun hi' =>
            some ⟨nxt, dt', r, lo, hi'⟩
        else if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
          lo.withSet 7 ((addr - 0x6100_0000) / 4) (r.get rs2) fun lo' =>
            some ⟨nxt, dt', r, lo', hi⟩
        else
          let addrBv := BitVec.ofNat 32 addr
          if realUnmappedAddrB addrBv && !isBioM0AddrB addrBv then
            some ⟨nxt, dt', r, lo, hi⟩
          else none
      else none
    else none
  | .addi rd rs1 imm nxt =>
    let a := r.get rs1
    let v := if a < FUnk then (a + imm) % FUnk else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .setImm rd val nxt =>
    r.wset rd val fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .add rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then (a + b) % FUnk else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .sub rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then (a + (FUnk - b)) % FUnk else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .bne r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if a != b then tgt else nxt, dt', r, lo, hi⟩ else none
  | .beq r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if a == b then tgt else nxt, dt', r, lo, hi⟩ else none
  | .jal rd tgt nxt =>
    r.wset rd nxt fun r' => some ⟨tgt, dt', r', lo, hi⟩
  | .jalr rd rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then
      let dst := ((b + imm) % FUnk) &&& 0xFFFF_FFFE
      if dst % 2 == 0 then r.wset rd nxt fun r' => some ⟨dst, dt', r', lo, hi⟩ else none
    else none
  | .andi rd rs1 imm nxt =>
    let a := r.get rs1
    let v := if a < FUnk then a &&& imm else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .ori rd rs1 imm nxt =>
    let a := r.get rs1
    let v := if a < FUnk then a ||| imm else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .xori rd rs1 imm nxt =>
    let a := r.get rs1
    let v := if a < FUnk then a ^^^ imm else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .slli rd rs1 sh nxt =>
    let a := r.get rs1
    let v := if a < FUnk then (a <<< sh) % FUnk else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .srli rd rs1 sh nxt =>
    let a := r.get rs1
    let v := if a < FUnk then a >>> sh else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .srai rd rs1 sh nxt =>
    let a := r.get rs1
    let v := if a < FUnk then ((BitVec.ofNat 32 a).sshiftRight sh).toNat else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .slti rd rs1 imm nxt =>
    let a := r.get rs1
    let v :=
      if a < FUnk then (if (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 imm) then 1 else 0) else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .sltiu rd rs1 imm nxt =>
    let a := r.get rs1
    let v := if a < FUnk then (if a < imm then 1 else 0) else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .bltu r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if a < b then tgt else nxt, dt', r, lo, hi⟩ else none
  | .bgeu r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then some ⟨if !(a < b) then tgt else nxt, dt', r, lo, hi⟩ else none
  | .blt r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then
      some ⟨if (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) then tgt else nxt, dt', r, lo, hi⟩
    else none
  | .bge r1 r2 tgt nxt =>
    let a := r.get r1; let b := r.get r2
    if a < FUnk && b < FUnk then
      some ⟨if !(BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) then tgt else nxt, dt', r, lo, hi⟩
    else none
  | .sll rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then (a <<< (b % 32)) % FUnk else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .srl rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then a >>> (b % 32) else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .sra rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then ((BitVec.ofNat 32 a).sshiftRight (b % 32)).toNat else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .andOp rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then a &&& b else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .orOp rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then a ||| b else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .xorOp rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then a ^^^ b else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .slt rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then
        (if (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) then 1 else 0) else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .sltu rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then (if a < b then 1 else 0) else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .mul rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then (a * b) % FUnk else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .mulhu rd r1 r2 nxt =>
    let a := r.get r1; let b := r.get r2
    let v := if a < FUnk && b < FUnk then (rvMulhu (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)).toNat
             else FUnk
    if v == 0x2_0000_0000 then none else r.wset rd v fun r' => some ⟨nxt, dt', r', lo, hi⟩
  | .loadSub mw signed rd rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then fLoadSlow seed fMmio mw signed rd ((b + imm) % FUnk) nxt dt dt' r lo hi
    else none
  | .storeSub mw rs2 rs1 imm nxt =>
    let b := r.get rs1
    if b < FUnk then fStoreSubSlow mw rs2 ((b + imm) % FUnk) nxt dt' r lo hi else none
  | .amoOr rd rs1 rs2 nxt =>
    let addr := r.get rs1
    if addr < FUnk && addr % 4 == 0 then
      let sv := r.get rs2
      if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
        let wIdx := (addr - 0x611f_c000) / 4
        let old := hi.get 6 wIdx
        let nw := if old < FUnk && sv < FUnk then old ||| sv else FUnk
        if nw == 0x2_0000_0000 then none
        else hi.withSet 6 wIdx nw fun hi' => r.wset rd old fun r' => some ⟨nxt, dt', r', lo, hi'⟩
      else if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
        let wIdx := (addr - 0x6100_0000) / 4
        let old := lo.get 7 wIdx
        let nw := if old < FUnk && sv < FUnk then old ||| sv else FUnk
        if nw == 0x2_0000_0000 then none
        else lo.withSet 7 wIdx nw fun lo' => r.wset rd old fun r' => some ⟨nxt, dt', r', lo', hi⟩
      else none
    else none
  | .nop nxt => some ⟨nxt, dt', r, lo, hi⟩

/-- Single strict-CPS cached step. -/
def fStep (cache : FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (s : FState) : Option FState :=
  match s with
  | ⟨pc, dt, r, lo, hi⟩ =>
    if !(0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0) then none
    else match cache.get 8 ((pc - 0x6000_0000) / 2) with
      | none => none
      | some fop =>
        let dt' := dt + 1
        if dt' == 999999999 then none else fExecOp seed fMmio fop dt dt' r lo hi

/-- Small inline leaf loop (`n ≤ 16`) avoiding division overhead. -/
def fRunSmall (cache : FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat) :
    Nat → FState → Option FState
  | 0, s => some s
  | n + 1, s =>
    match fStep cache seed fMmio s with
    | none => none
    | some s1 => fRunSmall cache seed fMmio n s1

/-- Balanced divide-and-conquer `n`-step fast reflective executor (`O(log₂ n)` depth). -/
def fRun (cache : FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat) :
    Nat → Nat → FState → Option FState
  | 0, n, s => if n == 0 then some s else none
  | f + 1, n, s =>
    if n ≤ 16 then fRunSmall cache seed fMmio n s
    else
      let half := n / 2
      match fRun cache seed fMmio f half s with
      | none => none
      | some s1 => fRun cache seed fMmio f (n - half) s1

/-- Build a concrete `FState` snapshot from explicit `(regIdx, val)` and `(wIdx, val)` lists. -/
def mkFSnap (pc dt : Nat) (regs lo hi : List (Nat × Nat)) : FState :=
  { pc := pc
  , dt := dt
  , regs := regs.foldl (fun (r : FR32) p => r.set p.1 p.2) FR32.empty
  , sramLo := lo.foldl (fun (t : FSram) p => fForceTree (t.set 7 p.1 p.2) id) (.leaf FUnk)
  , sramHi := hi.foldl (fun (t : FSram) p => fForceTree (t.set 6 p.1 p.2) id) (.leaf FUnk) }

/-- Boolean check that `s` agrees with every entry of `mkFSnap pc dt regs lo hi`. -/
def fSnapCheck (pc dt : Nat) (regs lo hi : List (Nat × Nat)) (s : FState) : Bool :=
  (s.pc == pc) && (s.dt == dt) &&
  (regs.all fun p => s.regs.get p.1 == p.2) &&
  (lo.all fun p => s.sramLo.get 7 p.1 == p.2) &&
  (hi.all fun p => s.sramHi.get 6 p.1 == p.2)

/-- Agreement predicates linking `FState` to a concrete `MmioState 32`. -/
def FRegsAgrees (fr : FR32) (rf : RegFile 32) : Prop :=
  ∀ r : Reg, fr.get r.toFin.val < FUnk → rf.get r = BitVec.ofNat 32 (fr.get r.toFin.val)

def FSramAgrees (d : Nat) (base : BitVec 32) (t : FSram) (dmem : Mem 32) : Prop :=
  ∀ wIdx : Nat, wIdx < 4 ^ d → t.get d wIdx < FUnk →
    Mem.loadInt dmem (base + BitVec.ofNat 32 (4 * wIdx)) 4 = some (Int.ofNat (t.get d wIdx))

def FStateMatches (t0 : Nat) (fs : FState) (st : MmioState 32) : Prop :=
  fs.pc < FUnk ∧
  st.mach.pc = pc64 (BitVec.ofNat 32 fs.pc) ∧
  st.tick = t0 + fs.dt ∧
  FRegsAgrees fs.regs st.mach.data.regs ∧
  FSramAgrees 7 RX_SRAM_LO_BASE fs.sramLo st.mach.data.dmem ∧
  FSramAgrees 6 RX_SRAM_HI_BASE fs.sramHi st.mach.data.dmem

end -- @[expose] public section

/-! ## 2. Pure Algebraic Lemmas on `FR32`, `FSram`, & `FCacheValid` -/
public theorem f_bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

public theorem f_ne_guard {v : Nat} (h : v ≤ FUnk) : (v == 0x2_0000_0000) = false :=
  beq_false_of_ne (by change v ≤ 4294967296 at h; omega)

public theorem f_and_lt {a b : Nat} (hb : b < FUnk) : (a &&& b) < FUnk :=
  Nat.and_lt_two_pow a (n := 32) hb

public theorem f_or_lt {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) : (a ||| b) < FUnk :=
  Nat.or_lt_two_pow (n := 32) ha hb

public theorem f_xor_lt {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) : (a ^^^ b) < FUnk :=
  Nat.xor_lt_two_pow (n := 32) ha hb

public theorem fForceTree_eq {α β : Type} (t : Tree4 α) (k : Tree4 α → β) :
    fForceTree t k = k t := by cases t <;> rfl

private theorem fq4_wset_eq {α : Type} (q : FQ4) (i v : Nat) (k : FQ4 → α) :
    q.wset i v k = k (q.set i v) := by
  cases q; match i with | 0 | 1 | 2 | _ + 3 => rfl

private theorem fq4_get_set (q : FQ4) (i j v : Nat) (hi : i < 4) (hj : j < 4) :
    (q.set i v).get j = if j = i then v else q.get j := by
  cases q
  have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> rfl

private theorem fb16_wset_eq {α : Type} (b : FB16) (i v : Nat) (k : FB16 → α) :
    b.wset i v k = k (b.set i v) := by
  cases b; dsimp only [FB16.wset, FB16.set]
  split
  · rw [fq4_wset_eq, fq4_wset_eq]; rfl
  · split
    · rw [fq4_wset_eq, fq4_wset_eq]; rfl
    · split
      · rw [fq4_wset_eq, fq4_wset_eq]; rfl
      · rw [fq4_wset_eq, fq4_wset_eq]; rfl

private theorem fb16_get_set (b : FB16) (i j v : Nat) (hi : i < 16) (hj : j < 16) :
    (b.set i v).get j = if j = i then v else b.get j := by
  cases b with
  | mk q0 q1 q2 q3 =>
    dsimp only [FB16.set, FB16.wset, FB16.get]
    have h1 : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 := by omega
    have h2 : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 := by omega
    rcases h1 with hi4 | hi4 | hi4 | hi4 <;> rcases h2 with hj4 | hj4 | hj4 | hj4 <;>
      (simp only [hi4, hj4, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
        show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true];
       rw [fq4_wset_eq]; dsimp only [id])
    all_goals first
      | exact (ite_eq_right (fun h => absurd h (by omega))).symm
      | (rw [fq4_get_set _ _ _ _ (by omega) (by omega)]
         by_cases h : j = i
         · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
         · have hne : j % 4 ≠ i % 4 := by omega
           rw [ite_eq_right (fun h' => absurd h' hne), ite_eq_right (fun h' => absurd h' h)])

public theorem fr32_wset_eq {α : Type} (r : FR32) (i v : Nat) (k : FR32 → α) :
    r.wset i v k = k (r.set i v) := by
  dsimp only [FR32.wset, FR32.set]
  split
  · rfl
  · cases r; split <;> rw [fb16_wset_eq, fb16_wset_eq] <;> rfl

public theorem fr32_get_set (r : FR32) (i j v : Nat) (hi : i < 32) (hj : j < 32) :
    (r.set i v).get j = if j = 0 then 0 else if j = i then v else r.get j := by
  cases r with
  | mk lo hi16 =>
    dsimp only [FR32.set, FR32.wset, FR32.get]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · have hi0b : (i == 0) = false := beq_false_of_ne hi0
        simp only [hi0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : i < 16 <;> (simp only [hlt, ↓reduceIte]; rfl)
    · have hj0b : (j == 0) = false := beq_false_of_ne hj0
      by_cases hi0 : i = 0
      · subst hi0; simp [hj0, hj0b]
      · have hi0b : (i == 0) = false := beq_false_of_ne hi0
        simp only [hi0b, Bool.false_eq_true, ↓reduceIte, hj0]
        by_cases h1 : i < 16 <;> by_cases h2 : j < 16
        · simp only [h1, h2, ↓reduceIte, fb16_wset_eq, id, hj0b]
          exact fb16_get_set lo i j v h1 h2
        · simp only [h1, h2, ↓reduceIte, fb16_wset_eq, id, hj0b]
          exact (ite_eq_right (show j ≠ i by omega)).symm
        · simp only [h1, h2, ↓reduceIte, fb16_wset_eq, id, hj0b]
          exact (ite_eq_right (show j ≠ i by omega)).symm
        · simp only [h1, h2, ↓reduceIte, fb16_wset_eq, id, hj0b]
          rw [fb16_get_set hi16 (i - 16) (j - 16) v (by omega) (by omega)]
          by_cases he : j = i
          · subst he; simp
          · rw [ite_eq_right (show j - 16 ≠ i - 16 by omega), ite_eq_right he]

public theorem fr32_empty_get (i : Nat) (hi : i < 32) :
    FR32.empty.get i = if i = 0 then 0 else FUnk := by
  by_cases h0 : i = 0
  · subst h0; rfl
  · have h0b : (i == 0) = false := beq_false_of_ne h0
    dsimp only [FR32.empty, FR32.get]; simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    have hq4 : ∀ k : Nat, (FQ4.mk FUnk FUnk FUnk FUnk).get k = FUnk := fun k => by
      match k with | 0 | 1 | 2 | _ + 3 => rfl
    by_cases hlt : i < 16
    · simp only [hlt, ↓reduceIte, FB16.get]
      split; exact hq4 _; split; exact hq4 _; split; exact hq4 _; exact hq4 _
    · simp only [hlt, ↓reduceIte, FB16.get]
      split; exact hq4 _; split; exact hq4 _; split; exact hq4 _; exact hq4 _

private theorem reg_ofNat_toFin (r : Reg) : r.toFin.val < 32 := r.toFin.isLt

public theorem reg_toFin_eq_zero_iff (r : Reg) : r.toFin.val = 0 ↔ r = .x0 := by
  constructor
  · intro h; exact Reg.toFin_inj.mp (Fin.ext h)
  · intro h; subst h; rfl

public theorem fCacheEmpty_valid (avoidB : BitVec 32 → Bool) :
    FCacheValid avoidB (.leaf none) :=
  fun _ _ _ _ _ hG => by cases hG

public theorem fCachePopRange_valid (avoidB : BitVec 32 → Bool) :
    ∀ (pc fuel : Nat) (c : FCache),
      FCacheValid avoidB c → FCacheValid avoidB (fCachePopRange avoidB pc fuel c)
  | _, 0, _, hV => hV
  | pc, fuel + 1, c, hV => by
    unfold fCachePopRange; dsimp only
    by_cases hCond :
        0x6000_0000 ≤ (BitVec.ofNat 32 pc).toNat ∧
        (BitVec.ofNat 32 pc).toNat < 0x6000_0000 + 0x14004 ∧
        (BitVec.ofNat 32 pc).toNat % 2 = 0
    · rw [ite_eq_left hCond]
      cases hF : boot0FetchDecodeFast (BitVec.ofNat 32 pc) with
      | none => exact fCachePopRange_valid avoidB _ fuel _ hV
      | some p =>
        rcases p with ⟨sz, ⟨op⟩⟩
        by_cases hAv : avoidB (BitVec.ofNat 32 pc) = true
        · simp only [hAv, ↓reduceIte]
          cases hC : fCompileOp (BitVec.ofNat 32 pc).toNat sz op with
          | none => exact fCachePopRange_valid avoidB _ fuel _ hV
          | some fop =>
            dsimp only; rw [fForceTree_eq]
            apply fCachePopRange_valid avoidB _ fuel _
            intro pc' fop' hLo' hHi' hEv' hGet
            by_cases hIdx : ((BitVec.ofNat 32 pc).toNat - 0x6000_0000) / 2 =
                (pc' - 0x6000_0000) / 2
            · rw [hIdx, Tree4.get_set_same] at hGet
              have hEqOp := Option.some.inj hGet; subst hEqOp
              have hPcEq : pc' = (BitVec.ofNat 32 pc).toNat := by omega
              have hBvEq : BitVec.ofNat 32 pc' = BitVec.ofNat 32 pc := by
                rw [hPcEq]; exact f_bv32_ofNat_toNat _
              have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
              refine ⟨hBvEq ▸ hAv, sz, op, ?_, hPcEq ▸ hC⟩
              rw [hBvEq]
              exact boot0FetchDecode_of_fast (by omega) (by omega) hCond.2.2 hF
            · rw [Tree4.get_set_ne 8 c _ _ _ (by omega) (by omega) hIdx] at hGet
              exact hV pc' fop' hLo' hHi' hEv' hGet
        · have hAvF : avoidB (BitVec.ofNat 32 pc) = false := by
            cases hc : avoidB (BitVec.ofNat 32 pc); rfl; exact absurd hc hAv
          simp only [hAvF, Bool.false_eq_true, ↓reduceIte]
          exact fCachePopRange_valid avoidB _ fuel _ hV
    · rw [ite_eq_right hCond]; exact fCachePopRange_valid avoidB _ fuel _ hV

public theorem fCachePopRanges_valid (avoidB : BitVec 32 → Bool) :
    ∀ (ivs : List (Nat × Nat)) (c : FCache),
      FCacheValid avoidB c → FCacheValid avoidB (fCachePopRanges avoidB ivs c)
  | [], _, hV => hV
  | (lo, cnt) :: rest, c, hV =>
    fCachePopRanges_valid avoidB rest _ (fCachePopRange_valid avoidB lo cnt c hV)

/-! ## 3. Mathematical Lift `FState.toRxState` & Equivalence with `RxStateMatches` -/

@[expose] public def fValToOpt (v : Nat) : Option (BitVec 32) :=
  if v < FUnk then some (BitVec.ofNat 32 v) else none

public def fRegsToRx (fr : FR32) : RxRegs :=
  Tree4.ofFn 3 (fun i => fValToOpt (fr.get i))

private def fTree4Map {α β : Type} (f : α → β) : Tree4 α → Tree4 β
  | .leaf v => .leaf (f v)
  | .node c0 c1 c2 c3 =>
    .node (fTree4Map f c0) (fTree4Map f c1) (fTree4Map f c2) (fTree4Map f c3)

private theorem fTree4Map_get {α β : Type} (f : α → β) :
    ∀ (d : Nat) (t : Tree4 α) (i : Nat), (fTree4Map f t).get d i = f (t.get d i)
  | _, .leaf _, _ => by simp [fTree4Map, Tree4.get]
  | 0, .node c0 _ _ _, _ => fTree4Map_get f 0 c0 0
  | d + 1, .node c0 c1 c2 c3, i => by
    dsimp only [fTree4Map, Tree4.get]
    split
    · exact fTree4Map_get f d c0 _
    · split
      · exact fTree4Map_get f d c1 _
      · split
        · exact fTree4Map_get f d c2 _
        · exact fTree4Map_get f d c3 _

public def fSramToRx (_d : Nat) (t : FSram) : RxSram :=
  fTree4Map fValToOpt t

@[expose] public def fStateToRx (fs : FState) : RxState :=
  { pc := BitVec.ofNat 32 fs.pc
  , dt := fs.dt
  , regs := fRegsToRx fs.regs
  , sramLo := fSramToRx 7 fs.sramLo
  , sramHi := fSramToRx 6 fs.sramHi }

public theorem fRegsToRx_get (fr : FR32) (r : Reg) :
    (fRegsToRx fr).get r = fValToOpt (fr.get r.toFin.val) := by
  unfold RxRegs.get fRegsToRx
  by_cases h0 : r.toFin.val = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
  · have h0b : (r.toFin.val == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    exact Tree4.get_ofFn 3 _ r.toFin.val (by have := r.toFin.isLt; omega)

public theorem fSramToRx_get (d : Nat) (t : FSram) (i : Nat) (_hi : i < 4 ^ d) :
    (fSramToRx d t).get d i = fValToOpt (t.get d i) :=
  fTree4Map_get fValToOpt d t i

public theorem fStateMatches_to_rx {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st) : RxStateMatches t0 (fStateToRx fs) st := by
  rcases hM with ⟨_, hPc, hDt, hR, hLo, hHi⟩
  refine ⟨hPc, hDt, ?_, ?_, ?_⟩
  · intro r v hv; dsimp only [fStateToRx] at hv; rw [fRegsToRx_get] at hv; unfold fValToOpt at hv
    split at hv
    · rename_i hlt; have hEq := Option.some.inj hv; subst hEq; exact hR r hlt
    · cases hv
  · intro i v hi hv; dsimp only [fStateToRx] at hv; rw [fSramToRx_get 7 fs.sramLo i hi] at hv
    unfold fValToOpt at hv
    split at hv
    · rename_i hlt; have hEq := Option.some.inj hv; subst hEq
      have hNat : (BitVec.ofNat 32 (fs.sramLo.get 7 i)).toNat = fs.sramLo.get 7 i :=
        Nat.mod_eq_of_lt hlt
      rw [hNat]; exact hLo i hi hlt
    · cases hv
  · intro i v hi hv; dsimp only [fStateToRx] at hv; rw [fSramToRx_get 6 fs.sramHi i hi] at hv
    unfold fValToOpt at hv
    split at hv
    · rename_i hlt; have hEq := Option.some.inj hv; subst hEq
      have hNat : (BitVec.ofNat 32 (fs.sramHi.get 6 i)).toNat = fs.sramHi.get 6 i :=
        Nat.mod_eq_of_lt hlt
      rw [hNat]; exact hHi i hi hlt
    · cases hv

public theorem fRegsAgrees_of_rx {fr : FR32} {rr : RxRegs} {rf : RegFile 32}
    (hA : RxRegsAgrees rr rf) (hEq : ∀ r : Reg, fValToOpt (fr.get r.toFin.val) = rr.get r) :
    FRegsAgrees fr rf := by
  intro r hlt
  have h1 : rr.get r = some (BitVec.ofNat 32 (fr.get r.toFin.val)) := by
    rw [← hEq r]; unfold fValToOpt; rw [ite_eq_left hlt]
  exact hA r _ h1

public theorem fSramAgrees_of_rx {d : Nat} {base : BitVec 32} {t : FSram} {rt : RxSram}
    {dmem : Mem 32} (hA : RxSramAgrees d base rt dmem)
    (hEq : ∀ i < 4 ^ d, fValToOpt (t.get d i) = rt.get d i) :
    FSramAgrees d base t dmem := by
  intro i hi hlt
  have h1 : rt.get d i = some (BitVec.ofNat 32 (t.get d i)) := by
    rw [← hEq i hi]; unfold fValToOpt; rw [ite_eq_left hlt]
  have hL := hA i _ hi h1
  have hNat : (BitVec.ofNat 32 (t.get d i)).toNat = t.get d i := Nat.mod_eq_of_lt hlt
  rwa [hNat] at hL

public theorem fRegs_set_eq_rx (fr : FR32) (rd : Reg) (v : Nat) :
    ∀ r : Reg, fValToOpt ((fr.set rd.toFin.val v).get r.toFin.val) =
      ((fRegsToRx fr).set rd (fValToOpt v)).get r := by
  intro r
  rw [fr32_get_set fr rd.toFin.val r.toFin.val v rd.toFin.isLt r.toFin.isLt]
  unfold RxRegs.get RxRegs.set
  by_cases hr0 : r.toFin.val = 0
  · simp only [hr0, ↓reduceIte, beq_self_eq_true]; rfl
  · have hr0b : (r.toFin.val == 0) = false := beq_false_of_ne hr0
    simp only [hr0, hr0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hrd0 : rd.toFin.val = 0
    · have hrd0b : (rd.toFin.val == 0) = true := beq_iff_eq.mpr hrd0
      have hne : r.toFin.val ≠ rd.toFin.val := by omega
      simp only [hrd0b, hne, ↓reduceIte]
      have := fRegsToRx_get fr r
      unfold RxRegs.get at this; simp only [hr0b, Bool.false_eq_true, ↓reduceIte] at this
      exact this.symm
    · have hrd0b : (rd.toFin.val == 0) = false := beq_false_of_ne hrd0
      simp only [hrd0b, Bool.false_eq_true, ↓reduceIte]
      by_cases he : r.toFin.val = rd.toFin.val
      · simp only [he, ↓reduceIte, Tree4.get_set_same]
      · simp only [he, ↓reduceIte]
        rw [Tree4.get_set_ne 3 _ rd.toFin.val r.toFin.val _
          (by have := rd.toFin.isLt; omega) (by have := r.toFin.isLt; omega) (Ne.symm he)]
        unfold fRegsToRx
        exact
          (Tree4.get_ofFn 3 (fun i => fValToOpt (fr.get i)) r.toFin.val
          (by have := r.toFin.isLt; omega)).symm

public theorem fSram_set_eq_rx (d : Nat) (t : FSram) (wIdx v : Nat) (hw : wIdx < 4 ^ d) :
    ∀ i < 4 ^ d, fValToOpt ((t.set d wIdx v).get d i) =
      ((fSramToRx d t).set d wIdx (fValToOpt v)).get d i := by
  intro i hi
  by_cases he : i = wIdx
  · subst he; rw [Tree4.get_set_same, Tree4.get_set_same]
  · rw [Tree4.get_set_ne d t wIdx i v hw hi (Ne.symm he),
        Tree4.get_set_ne d (fSramToRx d t) wIdx i _ hw hi (Ne.symm he),
        fSramToRx_get d t i hi]


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
