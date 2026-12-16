/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0EarlySnaps
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Write-Protected & COMBOHASH-Logging Fast Reflective Executor (`FiveCoreBoot0FastProt`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
1. `memHasExtPoint160_extract40` & `memHasVerifyingKey_of_eq`: pure `MemHasExtPoint160` /
   `MemHasVerifyingKey` transfer and range-preservation lemmas.
2. `fRunProt` / `fRunProt_sound`: full `FastRx`-speed reflective executor that simultaneously
   verifies:
   - every SRAM write stays disjoint from `[pLo, pHi)` (preserving `st'.dmem.get? a = st.dmem.get?
     a`
     on `[pLo, pHi)` — e.g. `[0x611f_f5c4, 0x611f_f684)` for `MemHasVerifyingKey`), AND
   - when `trackCh = true`, records every 32-bit `COMBOHASH` MMIO write in chronological order and
     proves `HasOrderedMmio st'.mmioLog (evs.map fun p => MmioEvent.write p.1 p.2 32)` (for the
     `231` ordered `Sha512::update` writes in `validate_image` slot `3`).
3. `f_memcpy_rom_to_mmio_pres`: `O(1)` `5 * n`-step loop lemma preserving `st'.dmem = st.dmem`
   (for `181×` `sc1` ROM-to-COMBOHASH copy).
4. `f_erase_check_loop`: `O(1)` `5 * n + 1`-step `FStateMatches` adapter over
   `rx_erase_check_loop_sound` (for all `48` erase-check loops across `erase1`, `erase2`, `erase3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. `MemHasExtPoint160` / `MemHasVerifyingKey` Transfer & Preservation -/

public section

theorem memHasFe2625_of_eq {d1 d2 : Mem 32} {p1 p2 : BitVec 32} {val : Nat}
    (h : MemHasFe2625 d1 p1 val)
    (hEq : ∀ i < 10, Mem.loadInt d2 (p2 + BitVec.ofNat 32 (4 * i)) 4 =
      Mem.loadInt d1 (p1 + BitVec.ofNat 32 (4 * i)) 4) :
    MemHasFe2625 d2 p2 val := by
  rcases h with ⟨limbs, hL, hB, hV⟩
  exact ⟨limbs, fun i => by unfold memLoadU32; rw [hEq i.val i.isLt]; exact hL i, hB, hV⟩

theorem memHasExtPoint160_of_eq {d1 d2 : Mem 32} {p1 p2 : BitVec 32} {A : ExtPoint}
    (h : MemHasExtPoint160 d1 p1 A)
    (hEq : ∀ i < 40, Mem.loadInt d2 (p2 + BitVec.ofNat 32 (4 * i)) 4 =
      Mem.loadInt d1 (p1 + BitVec.ofNat 32 (4 * i)) 4) :
    MemHasExtPoint160 d2 p2 A := by
  rcases h with ⟨P, hOn, hZ, hEquiv, hX, hY, hZfe, hT⟩
  have hSub : ∀ (off : Nat) (hOff : off + 10 ≤ 40),
      ∀ i < 10, Mem.loadInt d2 (p2 + BitVec.ofNat 32 (4 * off) + BitVec.ofNat 32 (4 * i)) 4 =
        Mem.loadInt d1 (p1 + BitVec.ofNat 32 (4 * off) + BitVec.ofNat 32 (4 * i)) 4 := by
    intro off hOff i hi
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 4 * off + 4 * i = 4 * (off + i) by omega]
    exact hEq (off + i) (by omega)
  exact ⟨P, hOn, hZ, hEquiv,
    memHasFe2625_of_eq hX (fun i hi => hEq i (by omega)),
    memHasFe2625_of_eq hY (hSub 10 (by decide)),
    memHasFe2625_of_eq hZfe (hSub 20 (by decide)),
    memHasFe2625_of_eq hT (hSub 30 (by decide))⟩

theorem memHasExtPoint160_extract40 {d : Mem 32} {src : BitVec 32} {A : ExtPoint}
    (hExt : MemHasExtPoint160 d src A) :
    ∃ w : Nat → BitVec 32,
      (∀ i < 40, memLoadU32 d (src + BitVec.ofNat 32 (4 * i)) (w i)) ∧
      ∀ (d2 : Mem 32) (dst : BitVec 32),
        (∀ i < 40, memLoadU32 d2 (dst + BitVec.ofNat 32 (4 * i)) (w i)) →
        MemHasExtPoint160 d2 dst A := by
  rcases hExt with ⟨P, hOn, hZ, hEquiv, ⟨lx, hLx, hBx, hVx⟩, ⟨ly, hLy, hBy, hVy⟩,
    ⟨lz, hLz, hBz, hVz⟩, ⟨lt, hLt, hBt, hVt⟩⟩
  let w : Nat → BitVec 32 := fun i =>
    if h1 : i < 10 then lx ⟨i, h1⟩
    else if h2 : i < 20 then ly ⟨i - 10, by omega⟩
    else if h3 : i < 30 then lz ⟨i - 20, by omega⟩
    else if h4 : i < 40 then lt ⟨i - 30, by omega⟩
    else 0#32
  have hLoad1 : ∀ i < 40, memLoadU32 d (src + BitVec.ofNat 32 (4 * i)) (w i) := by
    intro i hi; dsimp only [w]
    by_cases h1 : i < 10
    · rw [dite_eq_left h1]; exact hLx ⟨i, h1⟩
    · rw [dite_eq_right h1]; by_cases h2 : i < 20
      · rw [dite_eq_left h2]
        have hA : src + BitVec.ofNat 32 (4 * i) = src + 40#32 + BitVec.ofNat 32 (4 * (i - 10)) := by
          rw [BitVec.add_assoc,
            ← BitVec.ofNat_add]; congr 1; exact congrArg (BitVec.ofNat 32) (by omega)
        rw [hA]; exact hLy ⟨i - 10, by omega⟩
      · rw [dite_eq_right h2]; by_cases h3 : i < 30
        · rw [dite_eq_left h3]
          have hA : src + BitVec.ofNat 32 (4 * i) = src + 80#32 + BitVec.ofNat 32 (4 * (i - 20)) :=
            by
            rw [BitVec.add_assoc,
              ← BitVec.ofNat_add]; congr 1; exact congrArg (BitVec.ofNat 32) (by omega)
          rw [hA]; exact hLz ⟨i - 20, by omega⟩
        · rw [dite_eq_right h3, dite_eq_left hi]
          have hA : src + BitVec.ofNat 32 (4 * i) = src + 120#32 + BitVec.ofNat 32 (4 * (i - 30)) :=
            by
            rw [BitVec.add_assoc,
              ← BitVec.ofNat_add]; congr 1; exact congrArg (BitVec.ofNat 32) (by omega)
          rw [hA]; exact hLt ⟨i - 30, by omega⟩
  refine ⟨w, hLoad1, fun d2 dst h2 => ?_⟩
  exact memHasExtPoint160_of_eq ⟨P, hOn, hZ, hEquiv, ⟨lx, hLx, hBx, hVx⟩, ⟨ly, hLy, hBy, hVy⟩,
    ⟨lz, hLz, hBz, hVz⟩, ⟨lt, hLt, hBt, hVt⟩⟩ (fun i hi => (h2 i hi).trans (hLoad1 i hi).symm)

theorem memHasVerifyingKey_of_bytes_eq {d1 d2 : Mem 32} {vkPtr : BitVec 32} {pk : BitVec 256}
    (hNW : vkPtr.toNat + 192 ≤ 2 ^ 32)
    (hVk : MemHasVerifyingKey d1 vkPtr pk)
    (hEq : ∀ a : BitVec 32, vkPtr.toNat ≤ a.toNat → a.toNat < vkPtr.toNat + 192 →
      d2.get? a = d1.get? a) :
    MemHasVerifyingKey d2 vkPtr pk := by
  have hLoadEq : ∀ (off : Nat), off + 4 ≤ 192 →
      Mem.loadInt d2 (vkPtr + BitVec.ofNat 32 off) 4 =
      Mem.loadInt d1 (vkPtr + BitVec.ofNat 32 off) 4 := by
    intro off hOff
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
    rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
    apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hEq _ (by rw [bv32_add_ofNat_toNat (by omega)]; omega)
      (by rw [bv32_add_ofNat_toNat (by omega)]; omega)
  rcases hVk with ⟨hPk, A, hDec, hExt⟩
  refine ⟨fun i hi => by
    have h1 := hPk i hi
    unfold memLoadU8 at h1 ⊢
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h1 ⊢
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero] at h1 ⊢
    rw [hEq (vkPtr + BitVec.ofNat 32 i)
      (by rw [bv32_add_ofNat_toNat (by omega)]; omega)
      (by rw [bv32_add_ofNat_toNat (by omega)]; omega)]
    exact h1,
    A, hDec, memHasExtPoint160_of_eq hExt (fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hLoadEq (32 + 4 * i) (by omega))⟩

end -- public section

/-! ## 2. Write-Protected & COMBOHASH-Logging Fast Reflective Executor (`fRunProt`) -/

@[expose] public section

/-- Check that `fop` does not write any SRAM byte in `[pLo, pHi)` and, if `trackCh = true` and
`fop` is a 32-bit MMIO store to COMBOHASH (`[0x4002_0000, 0x4002_c000)`), return `(addr, val)`. -/
def fOpProtCheck (pLo pHi : Nat) (trackCh : Bool) (r : FR32) (fop : FOp) :
    Option (Option (BitVec 32 × BitVec 32)) :=
  match fop with
  | .sw rs2 rs1 imm _ =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      if addr % 4 != 0 then none
      else if 0x611f_c000 ≤ addr && addr < 0x6120_0000 then
        if addr + 4 ≤ pLo || pHi ≤ addr then some none else none
      else if 0x6100_0000 ≤ addr && addr < 0x6101_0000 then
        if addr + 4 ≤ pLo || pHi ≤ addr then some none else none
      else if realUnmappedAddrB (BitVec.ofNat 32 addr) && !isBioM0AddrB (BitVec.ofNat 32 addr) then
        if trackCh && (0x4002_0000 ≤ addr && addr < 0x4002_c000) then
          let v := r.get rs2
          if v < FUnk then some (some (BitVec.ofNat 32 addr, BitVec.ofNat 32 v)) else none
        else some none
      else none
    else none
  | .storeSub mw _ rs1 imm _ =>
    let b := r.get rs1
    if b < FUnk then
      let addr := (b + imm) % FUnk
      if !isAligned mw (BitVec.ofNat 32 addr) then none
      else if realUnmappedAddrB (BitVec.ofNat 32 addr) then
        if !isBioM0AddrB (BitVec.ofNat 32 addr) then some none else none
      else if addr + mw.bytes ≤ pLo || pHi ≤ addr then some none else none
    else none
  | .amoOr _ rs1 _ _ =>
    let addr := r.get rs1
    if addr < FUnk && addr % 4 == 0 && (addr + 4 ≤ pLo || pHi ≤ addr) then some none else none
  | _ => some none

/-- Single write-protected, COMBOHASH-logging `FastRx` step (prepends logged writes to `accRev`). -/
def fStepProt (cache : FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (pLo pHi : Nat) (trackCh : Bool)
    (s : FState) (accRev : List (BitVec 32 × BitVec 32)) :
    Option (FState × List (BitVec 32 × BitVec 32)) :=
  match s with
  | ⟨pc, dt, r, lo, hi⟩ =>
    if !(0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0) then none
    else match cache.get 8 ((pc - 0x6000_0000) / 2) with
      | none => none
      | some fop =>
        match fOpProtCheck pLo pHi trackCh r fop with
        | none => none
        | some evOpt =>
          let dt' := dt + 1
          if dt' == 999999999 then none
          else match fExecOp seed fMmio fop dt dt' r lo hi with
            | none => none
            | some s' =>
              match evOpt with
              | none => some (s', accRev)
              | some ev => some (s', ev :: accRev)

/-- Inline small loop (`n ≤ 16`) for `fRunProt`. -/
def fRunProtSmall (cache : FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (pLo pHi : Nat) (trackCh : Bool) :
    Nat → FState → List (BitVec 32 × BitVec 32) → Option (FState × List (BitVec 32 × BitVec 32))
  | 0, s, acc => some (s, acc)
  | n + 1, s, acc =>
    match fStepProt cache seed fMmio pLo pHi trackCh s acc with
    | none => none
    | some (s1, acc1) => fRunProtSmall cache seed fMmio pLo pHi trackCh n s1 acc1

/-- Balanced `O(log₂ n)` write-protected, COMBOHASH-logging fast reflective executor. -/
def fRunProt (cache : FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (pLo pHi : Nat) (trackCh : Bool) :
    Nat → Nat → FState → List (BitVec 32 × BitVec 32) →
    Option (FState × List (BitVec 32 × BitVec 32))
  | 0, n, s, acc => if n == 0 then some (s, acc) else none
  | f + 1, n, s, acc =>
    if n ≤ 16 then fRunProtSmall cache seed fMmio pLo pHi trackCh n s acc
    else
      let half := n / 2
      match fRunProt cache seed fMmio pLo pHi trackCh f half s acc with
      | none => none
      | some (s1, acc1) => fRunProt cache seed fMmio pLo pHi trackCh f (n - half) s1 acc1

end -- @[expose] public section

/-! ## 3. Soundness of `fStepProt` & `fRunProt` (`<= std3`) -/

private def EffPresDmem (pLo pHi : Nat) (dmem0 : Mem 32) : Effects 32 → Prop
  | .done s => ∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi → s.data.dmem.get? a = dmem0.get? a
  | .require_read_access _ ok => EffPresDmem pLo pHi dmem0 (ok ())
  | .require_write_access _ ok => EffPresDmem pLo pHi dmem0 (ok ())
  | .require_exec_access _ ok => EffPresDmem pLo pHi dmem0 (ok ())
  | @Kraken.Effects.nonmem_load _ _ dmem _ w cont =>
    ∀ v : BitVec w, EffPresDmem pLo pHi dmem0 (cont v dmem)
  | @Kraken.Effects.nonmem_store _ _ dmem _ _ _ cont => EffPresDmem pLo pHi dmem0 (cont dmem)
  | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _
  | @Kraken.Effects.undefined _ _ _ _ _ => True

private theorem evalEffectsMmio_presDmem {pLo pHi : Nat} {dmem0 : Mem 32} {env : MmioEnv 32}
    {s0 : MachineState 32} {t uCause : Nat} {log0 : List (MmioEvent 32)}
    {eff : Effects 32} {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hS0D : s0.data.dmem = dmem0)
    (hSafe : EffPresDmem pLo pHi dmem0 eff)
    (hEval : evalEffectsMmio PrivMode.M env s0 t log0 eff uCause = some (mach', log')) :
    ∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi → mach'.data.dmem.get? a = dmem0.get? a := by
  induction eff generalizing log0 with
  | done s =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩; exact hSafe
  | require_read_access _ ok ih => exact ih () hSafe hEval
  | require_write_access _ ok ih => exact ih () hSafe hEval
  | require_exec_access _ ok ih => exact ih () hSafe hEval
  | nonmem_load _ _ _ _ ih => exact ih _ _ (hSafe _) hEval
  | nonmem_store _ _ _ _ ih => exact ih _ hSafe hEval
  | unimplemented _ =>
    simp only [evalEffectsMmio] at hEval; split at hEval
    · cases hEval
    · split at hEval <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩; intro a _ _; simp [mModeTrap, hS0D]
  | gp_unaligned _ _ =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩; intro a _ _; simp [mModeTrap, hS0D]
  | divide_error | unaligned_sp _ | undefined _ => simp [evalEffectsMmio] at hEval

private theorem ite_effPresDmem {c : Prop} [Decidable c] {pLo pHi : Nat} {dmem0 : Mem 32}
    {a b : Effects 32} (ha : EffPresDmem pLo pHi dmem0 a) (hb : EffPresDmem pLo pHi dmem0 b) :
    EffPresDmem pLo pHi dmem0 (if c then a else b) := by
  by_cases hc : c <;> simp [hc, ha, hb]

private theorem fp_eval_of_mmioStep_gen (img : ByteArray) {env : MmioEnv 32} {st st1 : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {ins : Instr}
    (hPc : st.mach.pc = pc64 pc)
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ins .done)
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env st st1) :
    ∃ uCause, evalEffectsMmio PrivMode.M env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause = some (st1.mach, st1.mmioLog) := by
  rcases hStep with ⟨_, hEv⟩
  dsimp only at hEv
  rw [hPc] at hEv
  rw [hStepB] at hEv
  generalize hu : unalignedCauseOfStep bao1xCfg img BOOT0_START (pc64 pc) = uCause at hEv
  cases hE : evalEffectsMmio PrivMode.M env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause with
  | none => rw [hE] at hEv; cases hEv
  | some p =>
    rw [hE] at hEv; rcases p with ⟨m', l'⟩
    dsimp only at hEv; subst hEv; exact ⟨uCause, hE⟩

private theorem fp_eval_of_mmioStep {env : MmioEnv 32} {st st1 : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {ins : Instr}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ins))
    (hStep : Boot0Step env st st1) :
    ∃ uCause, evalEffectsMmio PrivMode.M env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause = some (st1.mach, st1.mmioLog) :=
  fp_eval_of_mmioStep_gen bao1xBoot0Bytes hPc (stepB_of_boot0FetchDecode hd) hStep

private theorem fp_eval_require_access {env : MmioEnv 32} {s0 : MachineState 32}
    {t uCause : Nat} {log : List (MmioEvent 32)}
    {req : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    {a1 b1 : BitVec 32} {k : Unit → Effects 32}
    (hReq : req = Kraken.Effects.require_read_access ∨ req = Kraken.Effects.require_write_access) :
    evalEffectsMmio PrivMode.M env s0 t log (Kraken.require_access req a1 b1 k) uCause =
    evalEffectsMmio PrivMode.M env s0 t log (k ()) uCause := by
  unfold Kraken.require_access; dsimp only
  split <;> (rcases hReq with rfl | rfl <;> rfl)

private theorem fp_require_access_presDmem {pLo pHi : Nat} {dmem : Mem 32}
    {req : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    {a b : BitVec 32} {k : Unit → Effects 32}
    (hReq : req = Kraken.Effects.require_read_access ∨ req = Kraken.Effects.require_write_access)
    (hk : EffPresDmem pLo pHi dmem (k ())) :
    EffPresDmem pLo pHi dmem (Kraken.require_access req a b k) := by
  unfold Kraken.require_access; dsimp only
  split <;> (rcases hReq with rfl | rfl <;> exact hk)

private theorem fp_loadInt_none_of_get?_none {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hPos : 0 < n) (hG : dmem.get? addr = none) : Mem.loadInt dmem addr n = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases n with
  | zero => omega
  | succ k =>
    rw [List.range_succ_eq_map, List.map_cons, show BitVec.ofNat 32 0 = 0#32 from rfl,
        BitVec.add_zero, hG]; rfl

private theorem fp_load_presDmem {pLo pHi : Nat} {d : MachineData 32} {addr : BitVec 32}
    {mw : MemWidth} {k : MemWidth.type mw → MachineData 32 → Effects 32}
    (hk : ∀ v, EffPresDmem pLo pHi d.dmem (k v d)) :
    EffPresDmem pLo pHi d.dmem (MachineData.load d addr (mw := mw) k) := by
  unfold MachineData.load
  by_cases hAl : (!isAligned mw addr) = true
  · rw [ite_eq_left hAl]; trivial
  · rw [ite_eq_right hAl]
    apply fp_require_access_presDmem (Or.inl rfl)
    cases Mem.loadInt d.dmem addr mw.bytes
    · intro _; exact hk _
    · exact hk _

private theorem fp_store_presDmem_mmio {pLo pHi : Nat} {d : MachineData 32} {addr : BitVec 32}
    {mw : MemWidth} {v : MemWidth.type mw} {nextPc : Int64}
    (hUnm : realUnmappedAddrB addr = true)
    (hInv : ∀ a : BitVec 32, RealUnmappedAddr a → d.dmem.get? a = none) :
    EffPresDmem pLo pHi d.dmem
      (MachineData.store d addr (mw := mw) v (fun d' => Kraken.Effects.done ⟨d', nextPc⟩)) := by
  unfold MachineData.store
  by_cases hAl : (!isAligned mw addr) = true
  · rw [ite_eq_left hAl]; trivial
  · rw [ite_eq_right hAl]
    apply fp_require_access_presDmem (Or.inr rfl)
    have hPos : 0 < mw.bytes := by cases mw <;> decide
    rw [fp_loadInt_none_of_get?_none hPos (hInv addr (realUnmappedAddr_of_bool hUnm))]
    exact fun _ _ _ => rfl

private theorem fp_store_presDmem_sram_cont {pLo pHi : Nat} {d : MachineData 32} {addr : BitVec 32}
    {mw : MemWidth} {v : MemWidth.type mw} {k : MachineData 32 → Effects 32}
    (hNoWrap : addr.toNat + mw.bytes ≤ 2 ^ 32)
    (hDisj : addr.toNat + mw.bytes ≤ pLo ∨ pHi ≤ addr.toNat)
    (hk : ∀ d' : MachineData 32,
      (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi → d'.dmem.get? a = d.dmem.get? a) →
      EffPresDmem pLo pHi d.dmem (k d')) :
    EffPresDmem pLo pHi d.dmem (MachineData.store d addr (mw := mw) v k) := by
  unfold MachineData.store
  by_cases hAl : (!isAligned mw addr) = true
  · rw [ite_eq_left hAl]; trivial
  · rw [ite_eq_right hAl]
    apply fp_require_access_presDmem (Or.inr rfl)
    cases Mem.loadInt d.dmem addr mw.bytes
    · exact hk d (fun _ _ _ => rfl)
    · apply hk _
      intro a ha1 ha2
      rw [LeanQbe.T.mem_storeInt_def]
      exact storeBytes_get?_outside (by rw [Int.toBytes_length]; omega) (fun j hj heq => by
        rw [Int.toBytes_length] at hj
        have hN := congrArg BitVec.toNat heq
        rw [bv32_add_ofNat_toNat (by omega)] at hN; omega)

private theorem fp_store_presDmem_sram {pLo pHi : Nat} {d : MachineData 32} {addr : BitVec 32}
    {mw : MemWidth} {v : MemWidth.type mw} {nextPc : Int64}
    (hNoWrap : addr.toNat + mw.bytes ≤ 2 ^ 32)
    (hDisj : addr.toNat + mw.bytes ≤ pLo ∨ pHi ≤ addr.toNat) :
    EffPresDmem pLo pHi d.dmem
      (MachineData.store d addr (mw := mw) v (fun d' => Kraken.Effects.done ⟨d', nextPc⟩)) :=
  fp_store_presDmem_sram_cont hNoWrap hDisj (fun _ h => h)

private theorem fp_bv32_add_nat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 ((a + b) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_mod _ _).symm

private theorem fp_bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem fp_step_sw_mmio_log {env : MmioEnv 32} {x : BitVec 32}
    {st st' : MmioState 32} {pc : BitVec 32} {sz : Nat} {rs2 b : Reg} {imm : Int64}
      {addr v : BitVec 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hStep : Boot0Step env st st')
    (hPc64 : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨b, .int64 imm⟩⟩))
    (hAddr : st.mach.data.regs.get b + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hUnm : realUnmappedAddrB addr = true)
    (hVal : st.mach.data.regs.get rs2 = v) :
    st'.mmioLog = MmioEvent.write addr v 32 :: st.mmioLog := by
  have hNone : Mem.loadInt st.mach.data.dmem addr 4 = none :=
    fp_loadInt_none_of_get?_none (by decide) (hInv.2.2.2.2 addr (realUnmappedAddr_of_bool hUnm))
  have hSt2 : Boot0Step env st
      { mach := ⟨{ st.mach.data with
                  csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                  pc64 (pc + BitVec.ofNat 32 sz)⟩
        mmioLog := MmioEvent.write addr v 32 :: st.mmioLog
        tick := st.tick + 1 } := by
    refine boot0Step_of_eval hPc64 hd (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
    dsimp only [evalEffectsMmio, Config.bits, Config.priv, bao1xCfg]
    rw [hAddr, pc64_add_nat]
    unfold MachineData.store
    simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [fp_eval_require_access (Or.inr rfl), hNone, hVal]; rfl
  have hEq := MmioByteSteps.deterministic (.step hStep (.refl (cfg := bao1xCfg) _))
    (.step hSt2 (.refl (cfg := bao1xCfg) _))
  exact congrArg MmioState.mmioLog hEq

private theorem fStepProt_dmem_and_log (env : MmioEnv 32) {t0 pLo pHi : Nat} {trackCh : Bool}
    {x : BitVec 32} {cache : FCache} {fMmio : Nat → Nat → Nat → Nat}
    {avoidB : BitVec 32 → Bool} {s s' : FState} {acc acc' : List (BitVec 32 × BitVec 32)}
    {st st' : MmioState 32}
    (hCache : FCacheValid avoidB cache)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 s st)
    (hStepP : fStepProt cache x fMmio pLo pHi trackCh s acc = some (s', acc'))
    (hB : Boot0Step env st st') :
    (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
      st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
    (acc' = acc ∨ ∃ ev, acc' = ev :: acc ∧
      st'.mmioLog = MmioEvent.write ev.1 ev.2 32 :: st.mmioLog) := by
  rcases s with ⟨pc, dt, r, lo, hi⟩
  unfold fStepProt at hStepP; dsimp only at hStepP
  split at hStepP
  · cases hStepP
  · rename_i hCond
    have hC : (0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0) = true := by
      cases hc : (0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0)
      · rw [hc] at hCond; simp at hCond
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
    cases hGet : cache.get 8 ((pc - 0x6000_0000) / 2) with
    | none => rw [hGet] at hStepP; cases hStepP
    | some fop =>
      rw [hGet] at hStepP; dsimp only at hStepP
      cases hChk : fOpProtCheck pLo pHi trackCh r fop with
      | none => rw [hChk] at hStepP; cases hStepP
      | some evOpt =>
        rw [hChk] at hStepP; dsimp only at hStepP
        split at hStepP
        · cases hStepP
        · cases hEx : fExecOp x fMmio fop dt (dt + 1) r lo hi with
          | none => rw [hEx] at hStepP; cases hStepP
          | some s1 =>
            rw [hEx] at hStepP
            obtain ⟨_, sz, op, hd, hComp⟩ := hCache pc fop hC.1.1 hC.1.2 hC.2 hGet
            have hNoEv : evOpt = none →
                (acc' = acc ∨ ∃ ev, acc' = ev :: acc ∧
                  st'.mmioLog = MmioEvent.write ev.1 ev.2 32 :: st.mmioLog) := by
              intro hNone; subst hNone; dsimp only at hStepP; injection hStepP with hP
              exact Or.inl (congrArg Prod.snd hP).symm
            -- Extract `evalEffectsMmio` from `Boot0Step`
            let dIn : MachineData 32 :=
              { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
            have hEvalStep : ∀ (hSafe : EffPresDmem pLo pHi st.mach.data.dmem
                (execDecoded bao1xCfg ⟨dIn, pc64 (BitVec.ofNat 32 pc)⟩ sz ⟨op⟩ .done)),
                ∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
                  st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a := by
              intro hSafe
              have hPcS : st.mach.pc = pc64 (BitVec.ofNat 32 pc) := hM.2.1
              obtain ⟨uCause, hEv⟩ := fp_eval_of_mmioStep hPcS hd hB
              dsimp only [dIn] at hSafe; dsimp only at hSafe hEv
              exact evalEffectsMmio_presDmem
                (s0 :=
                  ⟨
                    { st.mach.data with
                      csrs :=
                      { st.mach.data.csrs with mip := env.extMip st.tick } },
                        pc64 (BitVec.ofNat 32 pc)⟩) rfl hSafe hEv
            -- Dispatch by `op`
            cases op with
            | ADDI rd rs1 off | SLTI rd rs1 off | SLTIU rd rs1 off | XORI rd rs1 off
            | ORI rd rs1 off | ANDI rd rs1 off | LUI rd off | AUIPC rd off
            | JAL rd off | JALR rd rs1 off | BEQ rd rs1 off | BNE rd rs1 off
            | BLT rd rs1 off | BGE rd rs1 off | BLTU rd rs1 off | BGEU rd rs1 off =>
              cases off with
              | int64 imm =>
                have hEvN : evOpt = none := by
                  unfold fCompileOp at hComp; dsimp only at hComp
                  repeat (first
                    | (injection hComp with hC'; subst hC'; simp only [fOpProtCheck,
                        Option.some.injEq] at hChk; exact hChk.symm)
                    | (cases hComp; done)
                    | split at hComp)
                refine ⟨hEvalStep ?_, hNoEv hEvN⟩
                unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
                  ConstExpr.evalBranchTarget MachineData.setReg
                dsimp only [EffPresDmem, Config.bits, Config.xlen, Config.ialign, Xlen.bits,
                  bao1xCfg, dIn]
                repeat (first | exact fun _ _ _ => rfl | trivial | apply ite_effPresDmem)
              | _ => cases hComp
            | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
              have hEvN : evOpt = none := by
                unfold fCompileOp at hComp; dsimp only at hComp
                by_cases hSh : sh < 32
                · rw [ite_eq_left hSh] at hComp; injection hComp with hC'; subst hC'
                  unfold fOpProtCheck at hChk; exact (Option.some.inj hChk).symm
                · rw [ite_eq_right hSh] at hComp; cases hComp
              refine ⟨hEvalStep ?_, hNoEv hEvN⟩
              unfold execDecoded Instr.interp Operation.interp MachineData.setReg
              dsimp only [EffPresDmem, Config.bits, Config.xlen, Xlen.bits, bao1xCfg, dIn]
              cases decide (sh < 32) <;> first | trivial | exact fun _ _ _ => rfl
            | ADD rd r1 r2 | SUB rd r1 r2 | MUL rd r1 r2 | MULHU rd r1 r2 | SLL rd r1 r2
            | SLT rd r1 r2 | SLTU rd r1 r2 | XOR rd r1 r2 | SRL rd r1 r2 | SRA rd r1 r2
            | OR rd r1 r2 | AND rd r1 r2 | FENCE _ _ | FENCE_I | CFLUSH_D_L1 =>
              have hEvN : evOpt = none := by
                unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
                unfold fOpProtCheck at hChk; exact (Option.some.inj hChk).symm
              refine ⟨hEvalStep ?_, hNoEv hEvN⟩
              unfold execDecoded Instr.interp Operation.interp MachineData.setReg
              dsimp only [EffPresDmem, Config.bits, Config.xlen, Xlen.bits, Config.hasM,
                Config.hasCflush, Config.rv32imacM, bao1xCfg, dIn]
              exact fun _ _ _ => rfl
            | LB rd me | LH rd me | LW rd me | LBU rd me | LHU rd me =>
              rcases me with ⟨b, off⟩; cases off with
              | int64 imm =>
                have hEvN : evOpt = none := by
                  unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
                  unfold fOpProtCheck at hChk; exact (Option.some.inj hChk).symm
                refine ⟨hEvalStep ?_, hNoEv hEvN⟩
                unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
                dsimp only [EffPresDmem, Config.bits, bao1xCfg]
                exact fp_load_presDmem (d := dIn)
                  (fun _ => by unfold MachineData.setReg; exact fun _ _ _ => rfl)
              | _ => cases hComp
            | SW rs2 me =>
              rcases me with ⟨b, off⟩; cases off with
              | int64 imm =>
                unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
                unfold fOpProtCheck at hChk; dsimp only at hChk
                by_cases hb : r.get b.toFin.val < FUnk
                · rw [ite_eq_left hb] at hChk
                  let addr := (r.get b.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
                  have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
                  have hAddrEq : st.mach.data.regs.get b + imm.toBitVec.setWidth 32 =
                    BitVec.ofNat 32 addr := by
                    rw [hM.2.2.2.1 b hb]
                    exact (congrArg (BitVec.ofNat 32 (r.get b.toFin.val) +
                      ·) (fp_bv32_ofNat_toNat _)).symm.trans
                      (fp_bv32_add_nat hb (BitVec.isLt _))
                  split at hChk
                  · cases hChk
                  · rename_i hAlF
                    have hAl : addr % 4 = 0 := by
                      by_cases h : addr % 4 = 0
                      · exact h
                      · exfalso; exact hAlF (by change (addr % 4 != 0) = true; simp [bne_iff_ne, h])
                    have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true := by
                      unfold isAligned; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
                      simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hAddrLt, hAl]
                    have hSwEff : ∀ (hSt : ∀ nextPc : Int64, EffPresDmem pLo pHi dIn.dmem
                        (MachineData.store dIn
                          (BitVec.ofNat 32 addr) (mw := .W32) (st.mach.data.regs.get rs2)
                          (fun d' => Kraken.Effects.done ⟨d', nextPc⟩))),
                        ∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
                          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a := by
                      intro hSt; apply hEvalStep
                      unfold execDecoded Instr.interp Operation.interp MemExpr.eval
                      dsimp only [EffPresDmem, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
                      change EffPresDmem pLo pHi dIn.dmem (MachineData.store dIn
                        (st.mach.data.regs.get b +
                          imm.toBitVec.setWidth 32) (mw := .W32) (st.mach.data.regs.get rs2) _)
                      rw [hAddrEq]; exact hSt _
                    split at hChk
                    · rename_i hHi
                      split at hChk
                      · rename_i hDisj
                        have hEvN : evOpt = none := (Option.some.inj hChk).symm
                        simp only [Bool.or_eq_true, decide_eq_true_eq] at hDisj
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi
                        refine ⟨hSwEff (fun _ => fp_store_presDmem_sram (d := dIn) (mw := .W32)
                          (by
                            rw [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hAddrLt]; change addr + 4 ≤ 2 ^ 32; omega)
                          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]; exact hDisj)),
                            hNoEv hEvN⟩
                      · cases hChk
                    · split at hChk
                      · rename_i hLo
                        split at hChk
                        · rename_i hDisj
                          have hEvN : evOpt = none := (Option.some.inj hChk).symm
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at hDisj
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo
                          refine ⟨hSwEff (fun _ => fp_store_presDmem_sram (d := dIn) (mw := .W32)
                            (by
                              rw [BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt hAddrLt]; change addr + 4 ≤ 2 ^ 32; omega)
                            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]; exact hDisj)),
                              hNoEv hEvN⟩
                        · cases hChk
                      · split at hChk
                        · rename_i hMm
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hMm
                          have hPres :=
                            hSwEff
                            (fun _ => fp_store_presDmem_mmio (d := dIn) (mw := .W32) hMm.1
                            hInv.2.2.2.2)
                          split at hChk
                          · split at hChk
                            · rename_i hv
                              have hEvS : evOpt = some (BitVec.ofNat 32 addr,
                                BitVec.ofNat 32 (r.get rs2.toFin.val)) :=
                                (Option.some.inj hChk).symm
                              subst hEvS; dsimp only at hStepP; injection hStepP with hP
                              have hAccEq : acc' = (BitVec.ofNat 32 addr,
                                BitVec.ofNat 32 (r.get rs2.toFin.val)) :: acc :=
                                (congrArg Prod.snd hP).symm
                              have hLog1 :=
                                fp_step_sw_mmio_log hInv hB hM.2.1 hd hAddrEq hAlBv hMm.1
                                (hM.2.2.2.1 rs2 hv)
                              exact ⟨hPres, Or.inr ⟨_, hAccEq, hLog1⟩⟩
                            · cases hChk
                          · exact ⟨hPres, hNoEv (Option.some.inj hChk).symm⟩
                        · cases hChk
                · rw [ite_eq_right hb] at hChk; cases hChk
              | _ => cases hComp
            | SB rs2 me | SH rs2 me =>
              rcases me with ⟨b, off⟩; cases off with
              | int64 imm =>
                unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
                unfold fOpProtCheck at hChk; dsimp only at hChk
                by_cases hb : r.get b.toFin.val < FUnk
                · rw [ite_eq_left hb] at hChk
                  let addr := (r.get b.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
                  have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
                  have hAddrEq : st.mach.data.regs.get b + imm.toBitVec.setWidth 32 =
                    BitVec.ofNat 32 addr := by
                    rw [hM.2.2.2.1 b hb]
                    exact (congrArg (BitVec.ofNat 32 (r.get b.toFin.val) +
                      ·) (fp_bv32_ofNat_toNat _)).symm.trans
                      (fp_bv32_add_nat hb (BitVec.isLt _))
                  split at hChk
                  · cases hChk
                  · rename_i hAlNot
                    split at hChk
                    · rename_i hUnm
                      split at hChk
                      · have hEvN : evOpt = none := (Option.some.inj hChk).symm
                        refine ⟨hEvalStep ?_, hNoEv hEvN⟩
                        unfold execDecoded Instr.interp Operation.interp MemExpr.eval
                        dsimp only [EffPresDmem, ConstExpr.interp!, Config.bits, Xlen.bits,
                          bao1xCfg]
                        change EffPresDmem pLo pHi dIn.dmem (MachineData.store dIn
                          (st.mach.data.regs.get b + imm.toBitVec.setWidth 32) _ _)
                        rw [hAddrEq]; exact fp_store_presDmem_mmio (d := dIn) hUnm hInv.2.2.2.2
                      · cases hChk
                    · split at hChk
                      · rename_i hDisj
                        have hEvN : evOpt = none := (Option.some.inj hChk).symm
                        simp only [Bool.or_eq_true, decide_eq_true_eq] at hDisj
                        refine ⟨hEvalStep ?_, hNoEv hEvN⟩
                        unfold execDecoded Instr.interp Operation.interp MemExpr.eval
                        dsimp only [EffPresDmem, ConstExpr.interp!, Config.bits, Xlen.bits,
                          bao1xCfg]
                        change EffPresDmem pLo pHi dIn.dmem (MachineData.store dIn
                          (st.mach.data.regs.get b + imm.toBitVec.setWidth 32) _ _)
                        rw [hAddrEq]
                        refine fp_store_presDmem_sram (d := dIn) ?_
                          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]; exact hDisj)
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]
                        have hF : FUnk = 2 ^ 32 := rfl
                        first
                        | (change addr + 1 ≤ 2 ^ 32; omega)
                        | (have hAl : isAligned .W16 (BitVec.ofNat 32 addr) = true := by
                             cases hc : isAligned .W16 (BitVec.ofNat 32 addr)
                             · exact absurd (by
                                 change (!isAligned .W16 (BitVec.ofNat 32 addr)) =
                                 true; rw [hc]; rfl) hAlNot
                             · rfl
                           have hMod : addr % 2 = 0 := by
                             unfold isAligned at hAl
                             rw [Bool.not_eq_true', BitVec.getLsbD, BitVec.toNat_ofNat,
                                 Nat.mod_eq_of_lt hAddrLt, Nat.testBit_zero] at hAl
                             simp only [decide_eq_false_iff_not] at hAl; omega
                           change addr + 2 ≤ 2 ^ 32; omega)
                      · cases hChk
                · rw [ite_eq_right hb] at hChk; cases hChk
              | _ => cases hComp
            | AMO_W aop rd r1 r2 =>
              cases aop with
              | or =>
                unfold fCompileOp at hComp; injection hComp with hC'; subst hC'
                unfold fOpProtCheck at hChk; dsimp only at hChk
                by_cases hCond : (r.get r1.toFin.val < FUnk && r.get r1.toFin.val % 4 == 0 &&
                    (r.get r1.toFin.val + 4 ≤ pLo || pHi ≤ r.get r1.toFin.val)) = true
                · rw [ite_eq_left hCond] at hChk
                  have hEvN : evOpt = none := (Option.some.inj hChk).symm
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                    Bool.or_eq_true] at hCond
                  rcases hCond with ⟨⟨hAddrLt, hAl⟩, hDisj⟩
                  have hAddrEq : st.mach.data.regs.get r1 = BitVec.ofNat 32 (r.get r1.toFin.val) :=
                    hM.2.2.2.1 r1 hAddrLt
                  refine ⟨hEvalStep ?_, hNoEv hEvN⟩
                  unfold execDecoded Instr.interp Operation.interp
                  dsimp only [EffPresDmem, Config.bits, Config.hasA, Config.rv32imacM, bao1xCfg]
                  change EffPresDmem pLo pHi dIn.dmem
                    (MachineData.load dIn (st.mach.data.regs.get r1) (mw := .W32) _)
                  rw [hAddrEq]
                  apply fp_load_presDmem (d := dIn); intro v
                  apply fp_store_presDmem_sram_cont (d := dIn) (mw := .W32)
                    (by
                      have hF : FUnk = 2 ^ 32 := rfl; rw [BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hAddrLt]; change _ + 4 ≤ 2 ^ 32; omega)
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]; exact hDisj)
                  intro d' hd'; unfold MachineData.setReg; exact hd'
                · rw [ite_eq_right hCond] at hChk; cases hChk
              | _ => cases hComp
            | _ => cases hComp

private theorem fStepProt_to_fStep {cache : FCache} {seed : BitVec 32}
    {fMmio : Nat → Nat → Nat → Nat} {pLo pHi : Nat} {trackCh : Bool}
    {s s' : FState} {acc acc' : List (BitVec 32 × BitVec 32)}
    (h : fStepProt cache seed fMmio pLo pHi trackCh s acc = some (s', acc')) :
    fStep cache seed fMmio s = some s' := by
  rcases s with ⟨pc, dt, r, lo, hi⟩
  unfold fStepProt at h; unfold fStep; dsimp only at h ⊢
  split at h
  · cases h
  · rename_i hCond; rw [ite_eq_right hCond]
    cases hGet : cache.get 8 ((pc - 0x6000_0000) / 2) with
    | none => rw [hGet] at h; cases h
    | some fop =>
      rw [hGet] at h; dsimp only at h ⊢
      cases hChk : fOpProtCheck pLo pHi trackCh r fop with
      | none => rw [hChk] at h; cases h
      | some evOpt =>
        rw [hChk] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hDt; rw [ite_eq_right hDt]
          cases hEx : fExecOp seed fMmio fop dt (dt + 1) r lo hi with
          | none => rw [hEx] at h; cases h
          | some s1 =>
            rw [hEx] at h
            cases evOpt <;>
              (dsimp only at h; injection h with hP; exact congrArg some (congrArg Prod.fst hP))

private theorem fp_boot0Step_of_one_gen (cfg : Config) (img : ByteArray) (base : BitVec cfg.bits)
    {env : MmioEnv cfg.bits} {s0 s1 : MmioState cfg.bits}
    (h : MmioByteSteps cfg img base env 1 s0 s1) : MmioByteStep cfg img base env s0 s1 := by
  cases h with
  | step hs hr => cases hr; exact hs

private theorem fp_boot0Step_of_one {env : MmioEnv 32} {s0 s1 : MmioState 32}
    (h : Boot0Steps env 1 s0 s1) : Boot0Step env s0 s1 :=
  fp_boot0Step_of_one_gen bao1xCfg bao1xBoot0Bytes BOOT0_START h

private theorem fp_ofBytes4 (b0 b1 b2 b3 : UInt8) :
    Int.ofBytes [b0, b1, b2, b3] =
      ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) := by
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.natCast_add, Int.natCast_mul]; omega

public section

theorem fRunProtSmall_sound (env : MmioEnv 32) {t0 pLo pHi : Nat} {trackCh : Bool}
    {x : BitVec 32} {cache : FCache} {fMmio : Nat → Nat → Nat → Nat} {avoidB : BitVec 32 → Bool} :
    ∀ (n : Nat) {s s' : FState} {acc acc' : List (BitVec 32 × BitVec 32)} {st : MmioState 32},
      FCacheValid avoidB cache →
      RxEnvAgrees t0 env (fMmioToRx fMmio) →
      FiveCoreRealMemInv x st.mach.data.dmem →
      FStateMatches t0 s st →
      fRunProtSmall cache x fMmio pLo pHi trackCh n s acc = some (s', acc') →
      ∃ (st' : MmioState 32) (pfx : List (MmioEvent 32)) (evs : List (BitVec 32 × BitVec 32)),
        Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        FStateMatches t0 s' st' ∧
        (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        acc' = evs.reverse ++ acc ∧
        HasOrderedMmio pfx (evs.map fun p => MmioEvent.write p.1 p.2 32)
  | 0, s, s', acc, acc', st, _, _, hInv, hM, hRun => by
    unfold fRunProtSmall at hRun; injection hRun with hP
    have h1 := congrArg Prod.fst hP; have h2 := congrArg Prod.snd hP; subst h1; subst h2
    exact ⟨st, [], [], ⟨.refl (cfg := bao1xCfg) _, fun _ hj => by omega⟩, hInv, nonSramEq_refl _,
      boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM, fun _ _ _ => rfl, rfl, rfl, trivial⟩
  | n + 1, s, s', acc, acc', st, hCache, hEnv, hInv, hM, hRun => by
    unfold fRunProtSmall at hRun
    cases h1 : fStepProt cache x fMmio pLo pHi trackCh s acc with
    | none => rw [h1] at hRun; cases hRun
    | some p1 =>
      rcases p1 with ⟨s1, acc1⟩; rw [h1] at hRun
      have hF1 : fRun cache x fMmio 1 1 s = some s1 := by
        unfold fRun; simp only [show (1 : Nat) ≤ 16 by decide, ↓reduceIte]
        unfold fRunSmall; rw [fStepProt_to_fStep h1]; rfl
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
        fRun_sound env 1 1 hCache hEnv hInv hM hF1
      have hStep1 : Boot0Step env st st1 := fp_boot0Step_of_one hB1.1
      obtain ⟨hPres1, hLog1⟩ := fStepProt_dmem_and_log env hCache hInv hM h1 hStep1
      obtain ⟨st2, pfx2, evs2, hRest, hInv2, hNs2, hNb2, hIrq2, hM2, hPres2, hPfx2, hAcc2, hOrd2⟩ :=
        fRunProtSmall_sound env n hCache hEnv hInv1 hM1 hRun
      have hAll := boot0StepsAvoids_trans hB1 hRest; rw [Nat.add_comm 1 n] at hAll
      have hPres : ∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
          st2.mach.data.dmem.get? a = st.mach.data.dmem.get? a :=
        fun a h1' h2' => (hPres2 a h1' h2').trans (hPres1 a h1' h2')
      rcases hLog1 with rfl | ⟨ev, rfl, hL1⟩
      · obtain ⟨pfx1, hPfx1⟩ := boot0Steps_mmioLogExtends hB1.1
        refine ⟨st2, pfx2 ++ pfx1, evs2, hAll, hInv2, nonSramEq_trans hNs1 hNs2,
          boot0NoBioMmio_trans_steps hB1.1 hRest.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2,
          hPres, by rw [hPfx2, hPfx1, List.append_assoc], hAcc2, ?_⟩
        exact hasOrderedMmio_concat (evs1 := []) trivial hOrd2
      · refine ⟨st2, pfx2 ++ [MmioEvent.write ev.1 ev.2 32], ev :: evs2, hAll, hInv2,
          nonSramEq_trans hNs1 hNs2, boot0NoBioMmio_trans_steps hB1.1 hRest.1 hNb1 hNb2,
          hIrq1.trans hIrq2, hM2, hPres, by rw [hPfx2, hL1, List.append_assoc]; rfl,
          by rw [hAcc2, List.reverse_cons, List.append_assoc]; rfl, ?_⟩
        exact hasOrderedMmio_concat (evs1 := [MmioEvent.write ev.1 ev.2 32])
          (List.mem_cons_self ..) hOrd2

/-- **Master Soundness Theorem for Balanced Write-Protected & COMBOHASH-Logging `fRunProt` (`<=
std3`):** -/
theorem fRunProt_sound (env : MmioEnv 32) {t0 pLo pHi : Nat} {trackCh : Bool}
    {x : BitVec 32} {cache : FCache} {fMmio : Nat → Nat → Nat → Nat} {avoidB : BitVec 32 → Bool} :
    ∀ (fuel n : Nat) {s s' : FState} {acc acc' : List (BitVec 32 × BitVec 32)} {st : MmioState 32},
      FCacheValid avoidB cache →
      RxEnvAgrees t0 env (fMmioToRx fMmio) →
      FiveCoreRealMemInv x st.mach.data.dmem →
      FStateMatches t0 s st →
      fRunProt cache x fMmio pLo pHi trackCh fuel n s acc = some (s', acc') →
      ∃ (st' : MmioState 32) (pfx : List (MmioEvent 32)) (evs : List (BitVec 32 × BitVec 32)),
        Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        FStateMatches t0 s' st' ∧
        (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        acc' = evs.reverse ++ acc ∧
        HasOrderedMmio pfx (evs.map fun p => MmioEvent.write p.1 p.2 32)
  | 0, n, s, s', acc, acc', st, _, _, hInv, hM, hRun => by
    unfold fRunProt at hRun
    by_cases h0 : n = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨rfl, rfl⟩
      exact ⟨st, [], [], ⟨.refl (cfg := bao1xCfg) _, fun _ hj => by omega⟩, hInv, nonSramEq_refl _,
        boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM, fun _ _ _ => rfl, rfl, rfl, trivial⟩
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
  | f + 1, n, s, s', acc, acc', st, hCache, hEnv, hInv, hM, hRun => by
    unfold fRunProt at hRun
    by_cases hLe : n ≤ 16
    · rw [ite_eq_left hLe] at hRun
      exact fRunProtSmall_sound env n hCache hEnv hInv hM hRun
    · rw [ite_eq_right hLe] at hRun; dsimp only at hRun
      cases h1 : fRunProt cache x fMmio pLo pHi trackCh f (n / 2) s acc with
      | none => rw [h1] at hRun; cases hRun
      | some p1 =>
        rcases p1 with ⟨s1, acc1⟩; rw [h1] at hRun
        obtain ⟨st1, pfx1, evs1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1, hPres1, hPfx1, hAcc1, hOrd1⟩ :=
          fRunProt_sound env f (n / 2) hCache hEnv hInv hM h1
        obtain ⟨st2, pfx2, evs2, hB2, hInv2, hNs2, hNb2, hIrq2, hM2, hPres2, hPfx2, hAcc2, hOrd2⟩ :=
          fRunProt_sound env f (n - n / 2) hCache hEnv hInv1 hM1 hRun
        have hSum : n / 2 + (n - n / 2) = n := by omega
        have hAll := boot0StepsAvoids_trans hB1 hB2; rw [hSum] at hAll
        refine ⟨st2, pfx2 ++ pfx1, evs1 ++ evs2, hAll, hInv2, nonSramEq_trans hNs1 hNs2,
          boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2,
          fun a h1' h2' => (hPres2 a h1' h2').trans (hPres1 a h1' h2'),
          by rw [hPfx2, hPfx1, List.append_assoc],
          by rw [hAcc2, hAcc1, List.reverse_append, List.append_assoc],
          by rw [List.map_append]; exact hasOrderedMmio_concat hOrd1 hOrd2⟩

private def fpValToOpt (v : Nat) : Option (BitVec 32) :=
  if v < FUnk then some (BitVec.ofNat 32 v) else none

private def fpTreeMap {α β : Type} (f : α → β) : Tree4 α → Tree4 β
  | .leaf v => .leaf (f v)
  | .node c0 c1 c2 c3 =>
    .node (fpTreeMap f c0) (fpTreeMap f c1) (fpTreeMap f c2) (fpTreeMap f c3)

private theorem fpTreeMap_get {α β : Type} (f : α → β) :
    ∀ (d : Nat) (t : Tree4 α) (i : Nat), (fpTreeMap f t).get d i = f (t.get d i)
  | _, .leaf _, _ => by simp [fpTreeMap, Tree4.get]
  | 0, .node c0 _ _ _, _ => fpTreeMap_get f 0 c0 0
  | d + 1, .node c0 c1 c2 c3, i => by
    dsimp only [fpTreeMap, Tree4.get]
    split; exact fpTreeMap_get f d c0 _
    split; exact fpTreeMap_get f d c1 _
    split; exact fpTreeMap_get f d c2 _
    exact fpTreeMap_get f d c3 _

/-! ## 4. `O(1)` `FStateMatches` Loop Lemmas (`memcpy_rom_to_mmio` with `dmem` eq & `erase_check`)
-/

/-- `O(1)` `5 * n`-step ROM-to-MMIO copy loop (`0x6001_3eb4 → 0x6001_3ec2`) on `FStateMatches`,
preserving `st'.mach.data.dmem = st.mach.data.dmem` identically! -/
theorem f_memcpy_rom_to_mmio_pres (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (src dst n : Nat) {fs : FState} {st : MmioState 32}
    (hnPos : 0 < n) (hSrcAl : src % 4 = 0)
    (hSrcRom : 0x6000_0000 ≤ src ∧ src + 4 * n ≤ 0x6000_0000 + 93296)
    (hDstAl : dst % 4 = 0) (hDstNW : dst + 4 * n < FUnk)
    (hDstUnm : ∀ i < n, realUnmappedAddrB (BitVec.ofNat 32 (dst + 4 * i)) = true ∧
      isBioM0AddrB (BitVec.ofNat 32 (dst + 4 * i)) = false)
    (hAv0 : avoidP 0x6001_3eb4#32) (hAv1 : avoidP 0x6001_3eb6#32)
    (hAv2 : avoidP 0x6001_3eba#32) (hAv3 : avoidP 0x6001_3ebc#32)
    (hAv4 : avoidP 0x6001_3ebe#32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = 0x6001_3eb4)
    (hA2 : fs.regs.get 12 = src) (hT6 : fs.regs.get 31 = dst)
    (hA3 : fs.regs.get 13 = dst + 4 * n) :
    ∃ st', Boot0StepsAvoids env avoidP (5 * n) st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0
        { fs with
          pc := 0x6001_3ec2
          dt := fs.dt + 5 * n
          regs := ((fs.regs.set 12 (src + 4 * n)).set 31 (dst + 4 * n)).set 15 FUnk } st' := by
  have hDec0 : boot0FetchDecode 0x6001_3eb4#32 = some (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec1 : boot0FetchDecode 0x6001_3eb6#32 = some (4, ⟨.SW .a5 ⟨.t6, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec2 : boot0FetchDecode 0x6001_3eba#32 = some (2, ⟨.ADDI .t6 .t6 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec3 : boot0FetchDecode 0x6001_3ebc#32 = some (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec4 : boot0FetchDecode 0x6001_3ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hIter : ∀ (k src0 dst0 : Nat) (fs0 : FState) (st0 : MmioState 32),
      0 < k → src0 % 4 = 0 →
      (0x6000_0000 ≤ src0 ∧ src0 + 4 * k ≤ 0x6000_0000 + 93296) →
      dst0 % 4 = 0 → dst0 + 4 * k < FUnk →
      (∀ i < k, realUnmappedAddrB (BitVec.ofNat 32 (dst0 + 4 * i)) = true ∧
        isBioM0AddrB (BitVec.ofNat 32 (dst0 + 4 * i)) = false) →
      FiveCoreRealMemInv x st0.mach.data.dmem →
      FStateMatches t0 fs0 st0 →
      fs0.pc = 0x6001_3eb4 → fs0.regs.get 12 = src0 → fs0.regs.get 31 = dst0 →
      fs0.regs.get 13 = dst0 + 4 * k →
      ∃ st', Boot0StepsAvoids env avoidP (5 * k) st0 st' ∧
        st'.mach.data.dmem = st0.mach.data.dmem ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st0.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st0 st' ∧
        IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
        FStateMatches t0
          { fs0 with
            pc := 0x6001_3ec2, dt := fs0.dt + 5 * k,
            regs := ((fs0.regs.set 12 (src0 + 4 * k)).set 31 (dst0 + 4 * k)).set 15 FUnk } st' := by
    intro k; induction k with
    | zero => intro _ _ _ _ hk; omega
    | succ m ih =>
      intro src0 dst0 fs0 st0 _ hSA hSR hDA hDNW hDU hInv0 hM0 hPc0 hA20 hT60 hA30
      have hFUnk : FUnk = 2 ^ 32 := rfl
      have hStep1_5 : ∀ (stA : MmioState 32),
          FiveCoreRealMemInv x stA.mach.data.dmem →
          stA.mach.pc = pc64 0x6001_3eb4#32 →
          stA.mach.data.regs.get .a2 = BitVec.ofNat 32 src0 →
          stA.mach.data.regs.get .t6 = BitVec.ofNat 32 dst0 →
          stA.mach.data.regs.get .a3 = BitVec.ofNat 32 (dst0 + 4 * (m + 1)) →
          ∃ stB, Boot0StepsAvoids env avoidP 5 stA stB ∧
            stB.mach.data.dmem = stA.mach.data.dmem ∧
            stB.tick = stA.tick + 5 ∧
            Boot0NoBioMmio stA stB ∧
            IrqCsrsEq stA.mach.data.csrs stB.mach.data.csrs ∧
            stB.mach.pc = pc64 (if m = 0 then 0x6001_3ec2#32 else 0x6001_3eb4#32) ∧
            (∀ r : Reg,
              r ≠ .a5 → r ≠ .t6 → r ≠ .a2 → stB.mach.data.regs.get r = stA.mach.data.regs.get r) ∧
            stB.mach.data.regs.get .a2 = BitVec.ofNat 32 (src0 + 4) ∧
            stB.mach.data.regs.get .t6 = BitVec.ofNat 32 (dst0 + 4) := by
        intro stA hInvA hPcA hA2A hT6A hA3A
        have hRoW : ∃ wv : BitVec 32,
          Mem.loadInt stA.mach.data.dmem (BitVec.ofNat 32 src0) 4 = some (wv.toNat : Int) := by
          have hB : ∀ j < 4, ∃ u : UInt8,
            stA.mach.data.dmem.get? (BitVec.ofNat 32 src0 + BitVec.ofNat 32 j) = some u := by
            intro j hj
            have hSz0 : bao1xBoot0Size = 93296 := rfl
            have hL := hInvA.1.2.1 (src0 - 0x6000_0000 + j) (by omega)
            have hAE : BOOT0_START + BitVec.ofNat 32 (src0 - 0x6000_0000 + j) =
                BitVec.ofNat 32 src0 + BitVec.ofNat 32 j := by
              apply BitVec.eq_of_toNat_eq
              have hB0 : BOOT0_START.toNat = 0x6000_0000 := rfl
              rw [bv32_add_ofNat_toNat (by omega),
                bv32_add_ofNat_toNat (by
                rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]; omega),
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hAE] at hL
            rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hL
            simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
              List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind] at hL
            cases hg : stA.mach.data.dmem.get? (BitVec.ofNat 32 src0 + BitVec.ofNat 32 j) with
            | none => rw [hg] at hL; simp at hL
            | some u => exact ⟨u, rfl⟩
          obtain ⟨b0, hb0⟩ := hB 0 (by decide)
          obtain ⟨b1, hb1⟩ := hB 1 (by decide)
          obtain ⟨b2, hb2⟩ := hB 2 (by decide)
          obtain ⟨b3, hb3⟩ := hB 3 (by decide)
          let wv : BitVec 32 :=
            BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
          refine ⟨wv, ?_⟩
          rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
          change (([0, 1, 2, 3].map fun j => stA.mach.data.dmem.get? _).mapM id).map Int.ofBytes = _
          simp only [List.map_cons, List.map_nil, hb0, hb1, hb2, hb3, List.mapM_cons, List.mapM_nil,
            id_eq,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Option.some.injEq]
          have hLt : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 := by
            have h0 : b0.toNat < 256 := b0.toBitVec.isLt
            have h1 : b1.toNat < 256 := b1.toBitVec.isLt
            have h2 : b2.toNat < 256 := b2.toBitVec.isLt
            have h3 : b3.toNat < 256 := b3.toBitVec.isLt; omega
          dsimp only [wv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
          exact fp_ofBytes4 b0 b1 b2 b3
        obtain ⟨wv, hLoadW⟩ := hRoW
        have hSrcAlBv : isAligned .W32 (BitVec.ofNat 32 src0) = true := by
          unfold isAligned; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
          simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt (by omega : src0 < 2 ^ 32), hSA]
        have hDstAlBv : isAligned .W32 (BitVec.ofNat 32 dst0) = true := by
          unfold isAligned; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
          simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt (by omega : dst0 < 2 ^ 32), hDA]
        have hDstUnm0 := hDU 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at hDstUnm0
        have hDstNone : Mem.loadInt stA.mach.data.dmem (BitVec.ofNat 32 dst0) 4 = none :=
          fp_loadInt_none_of_get?_none (by decide)
            (hInvA.2.2.2.2 _ (realUnmappedAddr_of_bool hDstUnm0.1))
        -- Construct the 5 deterministic steps directly!
        let st1 : MmioState 32 :=
          { mach := ⟨{ stA.mach.data with
              regs := stA.mach.data.regs.set .a5 wv
              csrs := { stA.mach.data.csrs with mip := env.extMip stA.tick } }, pc64 0x6001_3eb6#32⟩
            mmioLog := stA.mmioLog, tick := stA.tick + 1 }
        have hS0 : Boot0Step env stA st1 := by
          refine boot0Step_of_eval hPcA hDec0 (fun uCause => ?_)
          unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
          dsimp only [evalEffectsMmio, Config.bits, Config.priv, bao1xCfg]
          rw [hA2A, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
              pc64_add_nat]
          unfold MachineData.load
          simp only [hSrcAlBv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [fp_eval_require_access (Or.inl rfl), hLoadW]; unfold MachineData.setReg
          dsimp only [evalEffectsMmio, MemWidth.bits, st1]
          have hOfInt : BitVec.ofInt 32 (wv.toNat : Int) = wv := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, ← Int.natCast_emod,
              Int.toNat_natCast]
            exact Nat.mod_eq_of_lt (BitVec.isLt _)
          rw [hOfInt, BitVec.signExtend_eq]; rfl
        let st2 : MmioState 32 :=
          { mach := ⟨{ st1.mach.data with
              csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } }, pc64 0x6001_3eba#32⟩
            mmioLog := MmioEvent.write (BitVec.ofNat 32 dst0) wv 32 :: st1.mmioLog, tick :=
              st1.tick + 1 }
        have hS1 : Boot0Step env st1 st2 := by
          refine boot0Step_of_eval rfl hDec1 (fun uCause => ?_)
          unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
          dsimp only [evalEffectsMmio, Config.bits, Config.priv, bao1xCfg, st1]
          rw [regFile_get_set_of_ne stA.mach.data.regs (by decide) wv, hT6A,
              show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
              pc64_add_nat]
          unfold MachineData.store
          simp only [hDstAlBv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [fp_eval_require_access (Or.inr rfl), hDstNone,
            regFile_get_set_same stA.mach.data.regs (by decide) wv]; rfl
        let st3 : MmioState 32 :=
          { mach := ⟨{ st2.mach.data with
              regs := st2.mach.data.regs.set .t6 (BitVec.ofNat 32 (dst0 + 4))
              csrs := { st2.mach.data.csrs with mip := env.extMip st2.tick } }, pc64 0x6001_3ebc#32⟩
            mmioLog := st2.mmioLog, tick := st2.tick + 1 }
        have hS2 : Boot0Step env st2 st3 := by
          refine boot0Step_of_eval rfl hDec2 (fun uCause => ?_)
          unfold execDecoded Instr.interp Operation.interp ConstExpr.interp! MachineData.setReg
          dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st2, st1]
          rw [regFile_get_set_of_ne stA.mach.data.regs (by decide) wv, hT6A,
              show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl,
              fp_bv32_add_nat (by omega) (by decide), Nat.mod_eq_of_lt (by omega),
                pc64_add_nat]; rfl
        let st4 : MmioState 32 :=
          { mach := ⟨{ st3.mach.data with
              regs := st3.mach.data.regs.set .a2 (BitVec.ofNat 32 (src0 + 4))
              csrs := { st3.mach.data.csrs with mip := env.extMip st3.tick } }, pc64 0x6001_3ebe#32⟩
            mmioLog := st3.mmioLog, tick := st3.tick + 1 }
        have hS3 : Boot0Step env st3 st4 := by
          refine boot0Step_of_eval rfl hDec3 (fun uCause => ?_)
          unfold execDecoded Instr.interp Operation.interp ConstExpr.interp! MachineData.setReg
          dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st3, st2, st1]
          rw [regFile_get_set_of_ne _ (by decide) _, regFile_get_set_of_ne _ (by decide) _, hA2A,
              show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl,
              fp_bv32_add_nat (by omega) (by decide), Nat.mod_eq_of_lt (by omega),
                pc64_add_nat]; rfl
        let st5 : MmioState 32 :=
          { mach := ⟨{ st4.mach.data with
              csrs := { st4.mach.data.csrs with mip := env.extMip st4.tick } },
              pc64 (if m = 0 then 0x6001_3ec2#32 else 0x6001_3eb4#32)⟩
            mmioLog := st4.mmioLog, tick := st4.tick + 1 }
        have hS4 : Boot0Step env st4 st5 := by
          refine boot0Step_of_eval rfl hDec4 (fun uCause => ?_)
          unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg, st4, st3,
            st2, st1]
          rw [regFile_get_set_of_ne _ (by decide) _, regFile_get_set_same _ (by decide) _,
              regFile_get_set_of_ne _ (by decide) _, regFile_get_set_of_ne _ (by decide) _,
              regFile_get_set_of_ne _ (by decide) _, hA3A]
          have hUlt : (BitVec.ofNat 32 (dst0 + 4)).ult (BitVec.ofNat 32 (dst0 + 4 * (m + 1))) =
              decide (m ≠ 0) := by
            unfold BitVec.ult
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dst0 + 4 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : dst0 + 4 * (m + 1) < 2 ^ 32)]
            by_cases hm : m = 0 <;> simp [hm] <;> omega
          rw [hUlt]; by_cases hm : m = 0
          · simp only [hm, ↓reduceIte, pc64_add_nat]; rfl
          · rw [pc64_add_int64_setWidth32, decide_eq_true hm]
            have hAlT : (0x6001_3ebe#32 + (-10 : Int64).toBitVec.setWidth 32).toNat % 2 = 0 := by
              decide
            simp only [hm, ↓reduceIte, hAlT, pc64]; rfl
        have hSteps5 : Boot0Steps env 5 stA st5 :=
          .step hS0 (.step hS1 (.step hS2 (.step hS3 (.step hS4 (.refl (cfg := bao1xCfg) _)))))
        have hAv5 : Boot0StepsAvoids env avoidP 5 stA st5 := by
          refine ⟨hSteps5, fun j hj sj hSj => ?_⟩
          have hEqPc : ∀ k (hk : k < 5) (s' : MmioState 32),
            Boot0Steps env k stA s' → avoidP (pc32 s') := by
            intro k hk s' hSk
            match k, hk with
            | 0, _ =>
              rw [MmioByteSteps.deterministic hSk (.refl (cfg := bao1xCfg) _)]; unfold pc32
              rw [hPcA, pc32_pc64]; exact hAv0
            | 1, _ =>
              rw [MmioByteSteps.deterministic hSk (.step hS0 (.refl (cfg := bao1xCfg) _))]
              unfold pc32; rw [show st1.mach.pc = pc64 0x6001_3eb6#32 from rfl,
                pc32_pc64]; exact hAv1
            | 2, _ =>
              rw [MmioByteSteps.deterministic hSk
                (.step hS0 (.step hS1 (.refl (cfg := bao1xCfg) _)))]; unfold pc32
              rw [show st2.mach.pc = pc64 0x6001_3eba#32 from rfl, pc32_pc64]; exact hAv2
            | 3, _ =>
              rw [MmioByteSteps.deterministic hSk
                (.step hS0 (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) _))))]; unfold pc32
              rw [show st3.mach.pc = pc64 0x6001_3ebc#32 from rfl, pc32_pc64]; exact hAv3
            | 4, _ =>
              rw [MmioByteSteps.deterministic hSk
                (.step hS0 (.step hS1 (.step hS2 (.step hS3 (.refl (cfg := bao1xCfg) _)))))]
              unfold pc32; rw [show st4.mach.pc = pc64 0x6001_3ebe#32 from rfl,
                pc32_pc64]; exact hAv4
          exact hEqPc j hj sj hSj
        have hNb5 : Boot0NoBioMmio stA st5 := by
          intro pfx hPfx ev hev
          have hPfxEq : pfx = [MmioEvent.write (BitVec.ofNat 32 dst0) wv 32] :=
            List.append_cancel_right (show pfx ++
              stA.mmioLog = [MmioEvent.write (BitVec.ofNat 32 dst0) wv 32] ++
              stA.mmioLog from hPfx.symm)
          subst hPfxEq; simp only [List.mem_singleton] at hev; subst hev
          unfold isBioM0AddrB at hDstUnm0
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hDstUnm0
          intro ⟨h1, h2⟩; rcases hDstUnm0.2 with h | h <;> exact h (by assumption)
        refine ⟨st5, hAv5, rfl, rfl, hNb5,
          IrqCsrsEq.refl _, rfl, ?_, ?_, ?_⟩
        · intro r hr1 hr2 hr3
          dsimp only [st5, st4, st3, st2, st1]
          rw [regFile_get_set_of_ne _ hr3.symm, regFile_get_set_of_ne _ hr2.symm,
            regFile_get_set_of_ne _ hr1.symm]
        · dsimp only [st5, st4, st3, st2, st1]; exact regFile_get_set_same _ (by decide) _
        · dsimp only [st5, st4, st3, st2, st1]
          rw [regFile_get_set_of_ne _ (by decide)]; exact regFile_get_set_same _ (by decide) _
      obtain ⟨stB, hB5, hDm5, hTk5, hNb5, hIrq5, hPcB, hRegPres, hA2B, hT6B⟩ :=
        hStep1_5 st0 hInv0 (hPc0 ▸ hM0.2.1)
          (fStateMatches_reg hM0 .a2 (by omega) hA20)
          (fStateMatches_reg hM0 .t6 (by omega) hT60)
          (fStateMatches_reg hM0 .a3 (by omega) hA30)
      have hMB_regs : FRegsAgrees
          (((fs0.regs.set 12 (src0 + 4)).set 31 (dst0 + 4)).set 15 FUnk) stB.mach.data.regs := by
        intro r hlt
        rw [fr32_get_set _ 15 r.toFin.val FUnk (by decide) r.toFin.isLt] at hlt ⊢
        by_cases hr0 : r.toFin.val = 0
        · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext hr0)
          subst hrx; simp only [hr0, ↓reduceIte]; exact regFile_get_x0 _
        · simp only [hr0, ↓reduceIte] at hlt ⊢
          by_cases h15 : r.toFin.val = 15
          · simp only [h15, ↓reduceIte] at hlt; omega
          · simp only [h15, ↓reduceIte] at hlt ⊢
            rw [fr32_get_set _ 31 r.toFin.val (dst0 + 4) (by decide) r.toFin.isLt] at hlt ⊢
            simp only [hr0, ↓reduceIte] at hlt ⊢
            by_cases h31 : r.toFin.val = 31
            · have hrx : r = .t6 := Reg.toFin_inj.mp (Fin.ext h31)
              subst hrx; simp only [h31, ↓reduceIte]; exact hT6B
            · simp only [h31, ↓reduceIte] at hlt ⊢
              rw [fr32_get_set _ 12 r.toFin.val (src0 + 4) (by decide) r.toFin.isLt] at hlt ⊢
              simp only [hr0, ↓reduceIte] at hlt ⊢
              by_cases h12 : r.toFin.val = 12
              · have hrx : r = .a2 := Reg.toFin_inj.mp (Fin.ext h12)
                subst hrx; simp only [h12, ↓reduceIte]; exact hA2B
              · simp only [h12, ↓reduceIte] at hlt ⊢
                rw [hRegPres r (fun h => h15 (by subst h; rfl)) (fun h => h31 (by subst h; rfl))
                    (fun h => h12 (by subst h; rfl))]
                exact hM0.2.2.2.1 r hlt
      by_cases hm : m = 0
      · subst hm; simp only [↓reduceIte] at hPcB ⊢
        refine ⟨stB, hB5, hDm5, hDm5.symm ▸ hInv0, hDm5.symm ▸ nonSramEq_refl _, hNb5, hIrq5,
          by dsimp only; decide, hPcB, by dsimp only; rw [hTk5, hM0.2.2.1]; omega, hMB_regs,
          hDm5.symm ▸ hM0.2.2.2.2.1, hDm5.symm ▸ hM0.2.2.2.2.2⟩
      · simp only [hm, ↓reduceIte] at hPcB
        let fs1 : FState := { fs0 with
          pc := 0x6001_3eb4, dt := fs0.dt + 5,
          regs := ((fs0.regs.set 12 (src0 + 4)).set 31 (dst0 + 4)).set 15 FUnk }
        have hM1 : FStateMatches t0 fs1 stB :=
          ⟨by dsimp only [fs1]; decide, hPcB, by dsimp only [fs1]; rw [hTk5, hM0.2.2.1]; omega,
           hMB_regs, hDm5.symm ▸ hM0.2.2.2.2.1, hDm5.symm ▸ hM0.2.2.2.2.2⟩
        have hA3_1 : fs1.regs.get 13 = dst0 + 4 + 4 * m := by
          dsimp only [fs1]
          rw [fr32_get_set _ 15 13 _ (by decide) (by decide),
              fr32_get_set _ 31 13 _ (by decide) (by decide),
              fr32_get_set _ 12 13 _ (by decide) (by decide)]
          simp only [show (13 : Nat) ≠ 0 by decide, show (13 : Nat) ≠ 15 by decide,
            show (13 : Nat) ≠ 31 by decide, show (13 : Nat) ≠ 12 by decide, ↓reduceIte]
          rw [hA30]; omega
        have hDU1 : ∀ i < m, realUnmappedAddrB (BitVec.ofNat 32 (dst0 + 4 + 4 * i)) = true ∧
            isBioM0AddrB (BitVec.ofNat 32 (dst0 + 4 + 4 * i)) = false := fun i hi => by
          rw [show dst0 + 4 + 4 * i = dst0 + 4 * (i + 1) by omega]; exact hDU (i + 1) (by omega)
        obtain ⟨stC, hBC, hDmC, hInvC, hNsC, hNbC, hIrqC, hMC⟩ :=
          ih (src0 + 4) (dst0 + 4) fs1 stB (by omega) (by omega) (by omega) (by omega) (by omega)
            hDU1 (hDm5.symm ▸ hInv0) hM1 rfl
            (by
              dsimp only [fs1]
              rw [fr32_get_set _ 15 12 _ (by decide) (by decide),
                fr32_get_set _ 31 12 _ (by decide) (by decide),
                fr32_get_set _ 12 12 _ (by decide) (by decide)]
              simp)
            (by
              dsimp only [fs1]
              rw [fr32_get_set _ 15 31 _ (by decide) (by decide),
                fr32_get_set _ 31 31 _ (by decide) (by decide)]
              simp) hA3_1
        have hAll := boot0StepsAvoids_trans hB5 hBC
        rw [show 5 + 5 * m = 5 * (m + 1) by omega] at hAll
        have hTkC : stC.tick = t0 + (fs0.dt + 5 * (m + 1)) := by
          have ht := hMC.2.2.1; dsimp only [fs1] at ht; omega
        refine ⟨stC, hAll, hDmC.trans hDm5, hInvC,
          nonSramEq_trans (hDm5.symm ▸ nonSramEq_refl _) hNsC,
          boot0NoBioMmio_trans_steps hB5.1 hBC.1 hNb5 hNbC, hIrq5.trans hIrqC,
          hMC.1, hMC.2.1, hTkC, ?_,
          hMC.2.2.2.2.1, hMC.2.2.2.2.2⟩
        intro r hlt
        have hEqR : (((fs1.regs.set 12 (src0 + 4 + 4 * m)).set 31 (dst0 + 4 +
          4 * m)).set 15 FUnk).get r.toFin.val =
            (((fs0.regs.set 12 (src0 + 4 * (m + 1))).set 31 (dst0 +
              4 * (m + 1))).set 15 FUnk).get r.toFin.val := by
          dsimp only [fs1]
          rw [fr32_get_set _ 15 r.toFin.val _ (by decide) r.toFin.isLt,
              fr32_get_set _ 15 r.toFin.val _ (by decide) r.toFin.isLt]
          by_cases h0 : r.toFin.val = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            by_cases h15 : r.toFin.val = 15
            · simp [h15]
            · simp only [h15, ↓reduceIte]
              rw [fr32_get_set _ 31 r.toFin.val _ (by decide) r.toFin.isLt,
                  fr32_get_set _ 31 r.toFin.val _ (by decide) r.toFin.isLt]
              simp only [h0, ↓reduceIte]
              by_cases h31 : r.toFin.val = 31
              · simp only [h31, ↓reduceIte]; omega
              · simp only [h31, ↓reduceIte]
                rw [fr32_get_set _ 12 r.toFin.val _ (by decide) r.toFin.isLt,
                    fr32_get_set _ 12 r.toFin.val _ (by decide) r.toFin.isLt]
                simp only [h0, ↓reduceIte]
                by_cases h12 : r.toFin.val = 12
                · simp only [h12, ↓reduceIte]; omega
                · simp only [h12, ↓reduceIte]
                  rw [fr32_get_set _ 15 r.toFin.val _ (by decide) r.toFin.isLt,
                      fr32_get_set _ 31 r.toFin.val _ (by decide) r.toFin.isLt,
                      fr32_get_set _ 12 r.toFin.val _ (by decide) r.toFin.isLt]
                  simp [h0, h15, h31, h12]
        have h1 := hMC.2.2.2.1 r (by rw [hEqR]; exact hlt)
        rwa [hEqR] at h1
  exact hIter n src dst fs st hnPos hSrcAl hSrcRom hDstAl hDstNW hDstUnm hInv hM hPc hA2 hT6 hA3

/-- `O(1)` `5 * n + 1`-step erase-check loop adapter (`0x6000_9b16` & `0x6000_9be4`) on
`FStateMatches`,
preserving `st'.mach.data.dmem = st.mach.data.dmem`! -/
theorem f_erase_check_loop (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop}
    (pc0 : BitVec 32) (exitOff : Int64) (base expected : Nat) (n : Nat)
    {fs : FState} {st : MmioState 32}
    (hExpLt : expected < 256) (hNoWrap : base + n < FUnk)
    (hPc0Ev : pc0.toNat % 2 = 0)
    (hExitEv : (pc0 + exitOff.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec0 : boot0FetchDecode pc0 = some (2, ⟨.BEQ .a1 .x0 (.int64 exitOff)⟩))
    (hDec1 : boot0FetchDecode (pc0 + 2#32) = some (4, ⟨.LBU .a2 ⟨.a0, .int64 0⟩⟩))
    (hDec2 : boot0FetchDecode (pc0 + 6#32) = some (2, ⟨.ADDI .a0 .a0 (.int64 1)⟩))
    (hDec3 : boot0FetchDecode (pc0 + 8#32) = some (2, ⟨.ADDI .a1 .a1 (.int64 (-1))⟩))
    (hDec4 : boot0FetchDecode (pc0 + 10#32) = some (4, ⟨.BEQ .a2 .s2 (.int64 (-10))⟩))
    (hAv0 : avoidP pc0) (hAv1 : avoidP (pc0 + 2#32)) (hAv2 : avoidP (pc0 + 6#32))
    (hAv3 : avoidP (pc0 + 8#32)) (hAv4 : avoidP (pc0 + 10#32))
    (hUnm : ∀ i < n, realUnmappedAddrB (BitVec.ofNat 32 (base + i)) = true ∧
      isBioM0AddrB (BitVec.ofNat 32 (base + i)) = false)
    (hRead : ∀ i < n, ∀ t,
      env.mmioRead t (BitVec.ofNat 32 (base + i)) 8 = (BitVec.ofNat 32 expected).setWidth 8)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0.toNat)
    (hA0 : fs.regs.get 10 = base) (hA1 : fs.regs.get 11 = n)
    (hS2 : fs.regs.get 18 = expected) :
    ∃ st', Boot0StepsAvoids env avoidP (5 * n + 1) st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0
        { fs with
          pc := (pc0 + exitOff.toBitVec.setWidth 32).toNat
          dt := fs.dt + (5 * n + 1)
          regs := if n = 0 then fs.regs
            else ((fs.regs.set 10 (base + n)).set 11 0).set 18 expected |>.set 12 expected } st' :=
              by
  have hFUnk : FUnk = 2 ^ 32 := rfl
  let vOpt := fpValToOpt
  let tMap := fpTreeMap fpValToOpt
  have hTMap : ∀ d t i, (tMap t).get d i = vOpt (t.get d i) := fpTreeMap_get fpValToOpt
  let sRx : RxState :=
    { pc := BitVec.ofNat 32 fs.pc, dt := fs.dt,
      regs := Tree4.ofFn 3 (fun i => vOpt (fs.regs.get i)),
      sramLo := tMap fs.sramLo, sramHi := tMap fs.sramHi }
  have hRxReg : ∀ r : Reg, sRx.regs.get r = vOpt (fs.regs.get r.toFin.val) := by
    intro r; unfold RxRegs.get; dsimp only [sRx]
    by_cases h0 : r.toFin.val = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact Tree4.get_ofFn 3 _ r.toFin.val (by have := r.toFin.isLt; omega)
  have hMRx : RxStateMatches t0 sRx st := by
    refine ⟨hM.2.1, hM.2.2.1, ?_, ?_, ?_⟩
    · intro r v hv; rw [hRxReg] at hv; dsimp only [vOpt, fpValToOpt] at hv
      split at hv
      · rename_i hlt; injection hv with he; subst he; exact hM.2.2.2.1 r hlt
      · cases hv
    · intro i v hi hv; dsimp only [sRx] at hv; rw [hTMap] at hv; dsimp only [vOpt, fpValToOpt] at hv
      split at hv
      · rename_i hlt; injection hv with he; subst he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hM.2.2.2.2.1 i hi hlt
      · cases hv
    · intro i v hi hv; dsimp only [sRx] at hv; rw [hTMap] at hv; dsimp only [vOpt, fpValToOpt] at hv
      split at hv
      · rename_i hlt; injection hv with he; subst he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hM.2.2.2.2.2 i hi hlt
      · cases hv
  have hAddB : ∀ i < n, BitVec.ofNat 32 base + BitVec.ofNat 32 i = BitVec.ofNat 32 (base + i) :=
    fun i hi =>
      (fp_bv32_add_nat (by omega) (by omega)).trans
      (congrArg (BitVec.ofNat 32) (Nat.mod_eq_of_lt (by omega)))
  obtain ⟨st', hB, hInv', hNs', hNb', hIrq', hMRx'⟩ :=
    rx_erase_check_loop_sound env pc0 exitOff (BitVec.ofNat 32 base) (BitVec.ofNat 32 expected) n
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hExpLt)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hNoWrap)
      hPc0Ev hExitEv hDec0 hDec1 hDec2 hDec3 hDec4 hAv0 hAv1 hAv2 hAv3 hAv4
      (fun i hi => by rw [hAddB i hi]; exact hUnm i hi)
      (fun i hi t => by rw [hAddB i hi]; exact hRead i hi t)
      hInv hMRx (by dsimp only [sRx]; rw [hPc, fp_bv32_ofNat_toNat])
      (by
        rw [hRxReg]; change vOpt (fs.regs.get 10) = _; rw [hA0]; dsimp only [vOpt,
        fpValToOpt]; rw [ite_eq_left (by omega)])
      (by
        rw [hRxReg]; change vOpt (fs.regs.get 11) = _; rw [hA1]; dsimp only [vOpt,
        fpValToOpt]; rw [ite_eq_left (by omega)])
      (by
        rw [hRxReg]; change vOpt (fs.regs.get 18) = _; rw [hS2]; dsimp only [vOpt,
        fpValToOpt]; rw [ite_eq_left (by omega)])
  refine ⟨st', hB, hInv', hNs', hNb', hIrq', BitVec.isLt _,
    by rw [fp_bv32_ofNat_toNat]; exact hMRx'.1, hMRx'.2.1, ?_, ?_, ?_⟩
  · intro r hlt
    by_cases hn0 : n = 0
    · subst hn0; simp only [↓reduceIte] at hlt ⊢
      have hG : sRx.regs.get r = some (BitVec.ofNat 32 (fs.regs.get r.toFin.val)) := by
        rw [hRxReg]; dsimp only [vOpt, fpValToOpt]; rw [ite_eq_left hlt]
      have hR := hMRx'.2.2.1; simp only [↓reduceIte] at hR; exact hR r _ hG
    · simp only [hn0, ↓reduceIte] at hlt ⊢
      let regs' : RxRegs :=
        ((sRx.regs.set .a0 (some (BitVec.ofNat 32 base +
          BitVec.ofNat 32 n))).set .a1 (some 0#32)).set .a2
          (some (BitVec.ofNat 32 expected))
      have hR : RxRegsAgrees regs' st'.mach.data.regs := by
        have h := hMRx'.2.2.1; simp only [hn0, ↓reduceIte] at h; exact h
      rw [fr32_get_set _ 12 r.toFin.val _ (by decide) r.toFin.isLt] at hlt ⊢
      by_cases h0 : r.toFin.val = 0
      · have hrx : r = .x0 :=
          Reg.toFin_inj.mp (Fin.ext h0); subst hrx; simp only [h0,
          ↓reduceIte]; exact regFile_get_x0 _
      · simp only [h0, ↓reduceIte] at hlt ⊢
        by_cases h12 : r.toFin.val = 12
        · have hrx : r = .a2 :=
            Reg.toFin_inj.mp (Fin.ext h12); subst hrx; simp only [h12, ↓reduceIte]
          exact hR .a2 _
            (by
            unfold regs' RxRegs.get RxRegs.set; simp only [show (Reg.a2.toFin.val == 0) =
            false from rfl, Bool.false_eq_true, ↓reduceIte, Tree4.get_set_same])
        · simp only [h12, ↓reduceIte] at hlt ⊢
          rw [fr32_get_set _ 18 r.toFin.val _ (by decide) r.toFin.isLt] at hlt ⊢
          simp only [h0, ↓reduceIte] at hlt ⊢
          by_cases h18 : r.toFin.val = 18
          · have hrx : r = .s2 :=
              Reg.toFin_inj.mp (Fin.ext h18); subst hrx; simp only [h18, ↓reduceIte]
            have hG : regs'.get .s2 = some (BitVec.ofNat 32 expected) := by
              unfold regs' RxRegs.get RxRegs.set
              simp only [show (Reg.s2.toFin.val == 0) = false from rfl,
                show (Reg.a2.toFin.val == 0) = false from rfl,
                show (Reg.a1.toFin.val == 0) = false from rfl,
                show (Reg.a0.toFin.val == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              change Tree4.get 3
                (Tree4.set 3 (Tree4.set 3 (Tree4.set 3 sRx.regs 10 _) 11 _) 12 _) 18 = _
              rw [Tree4.get_set_ne 3 _ 12 18 _ (by decide) (by decide) (by decide),
                  Tree4.get_set_ne 3 _ 11 18 _ (by decide) (by decide) (by decide),
                  Tree4.get_set_ne 3 _ 10 18 _ (by decide) (by decide) (by decide)]
              dsimp only [sRx]; rw [Tree4.get_ofFn 3 _ 18 (by decide), hS2]; dsimp only [vOpt,
                fpValToOpt]; rw [ite_eq_left (by omega)]
            exact hR .s2 _ hG
          · simp only [h18, ↓reduceIte] at hlt ⊢
            rw [fr32_get_set _ 11 r.toFin.val _ (by decide) r.toFin.isLt] at hlt ⊢
            simp only [h0, ↓reduceIte] at hlt ⊢
            by_cases h11 : r.toFin.val = 11
            · have hrx : r = .a1 :=
                Reg.toFin_inj.mp (Fin.ext h11); subst hrx; simp only [h11, ↓reduceIte]
              have hG : regs'.get .a1 = some 0#32 := by
                unfold regs' RxRegs.get RxRegs.set
                simp only [show (Reg.a2.toFin.val == 0) = false from rfl,
                  show (Reg.a1.toFin.val == 0) = false from rfl,
                  show (Reg.a0.toFin.val == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                change Tree4.get 3
                  (Tree4.set 3 (Tree4.set 3 (Tree4.set 3 sRx.regs 10 _) 11 (some 0#32)) 12 _) 11 = _
                rw [Tree4.get_set_ne 3 _ 12 11 _ (by decide) (by decide) (by decide),
                  Tree4.get_set_same]
              exact hR .a1 _ hG
            · simp only [h11, ↓reduceIte] at hlt ⊢
              rw [fr32_get_set _ 10 r.toFin.val _ (by decide) r.toFin.isLt] at hlt ⊢
              simp only [h0, ↓reduceIte] at hlt ⊢
              by_cases h10 : r.toFin.val = 10
              · have hrx : r = .a0 :=
                  Reg.toFin_inj.mp (Fin.ext h10); subst hrx; simp only [h10, ↓reduceIte]
                have hBN : BitVec.ofNat 32 base + BitVec.ofNat 32 n = BitVec.ofNat 32 (base + n) :=
                  (fp_bv32_add_nat (by omega) (by omega)).trans
                    (congrArg (BitVec.ofNat 32) (Nat.mod_eq_of_lt hNoWrap))
                have hG : regs'.get .a0 = some (BitVec.ofNat 32 (base + n)) := by
                  unfold regs' RxRegs.get RxRegs.set
                  simp only [show (Reg.a2.toFin.val == 0) = false from rfl,
                    show (Reg.a1.toFin.val == 0) = false from rfl,
                    show (Reg.a0.toFin.val == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  change Tree4.get 3
                    (Tree4.set 3 (Tree4.set 3 (Tree4.set 3 sRx.regs 10 (some (BitVec.ofNat 32 base +
                    BitVec.ofNat 32 n))) 11 _) 12 _) 10 = _
                  rw [Tree4.get_set_ne 3 _ 12 10 _ (by decide) (by decide) (by decide),
                      Tree4.get_set_ne 3 _ 11 10 _ (by decide) (by decide) (by decide),
                        Tree4.get_set_same, hBN]
                exact hR .a0 _ hG
              · simp only [h10, ↓reduceIte] at hlt ⊢
                have hG : regs'.get r = some (BitVec.ofNat 32 (fs.regs.get r.toFin.val)) := by
                  unfold regs' RxRegs.get RxRegs.set
                  simp only [beq_false_of_ne h0,
                    show (Reg.a2.toFin.val == 0) = false from rfl,
                    show (Reg.a1.toFin.val == 0) = false from rfl,
                    show (Reg.a0.toFin.val == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                  change Tree4.get 3
                    (Tree4.set 3 (Tree4.set 3 (Tree4.set 3 sRx.regs 10 _) 11 _) 12 _) r.toFin.val =
                    _
                  rw [Tree4.get_set_ne 3 _ 12 r.toFin.val _ (by decide)
                    (by have := r.toFin.isLt; omega) (Ne.symm h12),
                      Tree4.get_set_ne 3 _ 11 r.toFin.val _ (by decide)
                        (by have := r.toFin.isLt; omega) (Ne.symm h11),
                      Tree4.get_set_ne 3 _ 10 r.toFin.val _ (by decide)
                        (by have := r.toFin.isLt; omega) (Ne.symm h10)]
                  dsimp only [sRx]
                  rw [Tree4.get_ofFn 3 _ r.toFin.val (by have := r.toFin.isLt; omega)]
                  dsimp only [vOpt, fpValToOpt]; rw [ite_eq_left hlt]
                exact hR r _ hG
  · intro i hi hlt
    have h1 :=
      hMRx'.2.2.2.1 i (BitVec.ofNat 32 (fs.sramLo.get 7 i)) hi
      (by dsimp only [sRx]; rw [hTMap]; dsimp only [vOpt, fpValToOpt]; rw [ite_eq_left hlt])
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  · intro i hi hlt
    have h1 :=
      hMRx'.2.2.2.2 i (BitVec.ofNat 32 (fs.sramHi.get 6 i)) hi
      (by dsimp only [sRx]; rw [hTMap]; dsimp only [vOpt, fpValToOpt]; rw [ite_eq_left hlt])
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fRunProt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fRunProt_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.f_memcpy_rom_to_mmio_pres'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_memcpy_rom_to_mmio_pres

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.f_erase_check_loop'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_erase_check_loop

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
