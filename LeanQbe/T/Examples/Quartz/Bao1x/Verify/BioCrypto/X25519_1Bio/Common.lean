/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.ImageDataX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Curve25519Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Shared Machine-Code Foundation for 1-BIO X25519 (`X25519_1Bio.Common`)

Zero-Kraken-TCB public foundation for the linked 3,856-byte Baochip-1x RV32IMC+Zmmul+BIO
firmware image `x25519_tput_1core_sg`: loaded-IMEM predicate, O(log N) chunked instruction
fetch, constant-time `BioExecPCs` predicate and lifts, limb/memory helpers, and 32-bit
carry/borrow lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

@[expose] public section

/-! ## 1. Linked Image Definition & Loaded-IMEM Predicate -/

/-- Exact linked `.text` halfword stream of `x25519_tput_1core_sg` (1,928 halfwords = 3,856 B). -/
def x25519Halfwords : List (BitVec 16) := x25519_tput_1core_sg.textHalfwords

/-- Exact linked 32-bit word stream of `x25519_tput_1core_sg` (964 words = 3,856 B). -/
def x25519Words : List (BitVec 32) := bioHalfwordsToWords x25519Halfwords

private theorem bioHalfwordsToWords_length :
    ∀ hws : List (BitVec 16), (bioHalfwordsToWords hws).length = (hws.length + 1) / 2
  | [] => rfl
  | [_] => by simp [bioHalfwordsToWords]
  | _ :: _ :: rest => by
    have := bioHalfwordsToWords_length rest
    simp only [bioHalfwordsToWords, List.length_cons] at this ⊢
    omega

theorem x25519Halfwords_length : x25519Halfwords.length = 1928 := by
  have h := (checkBioCryptoImage_sound _ x25519_tput_1core_sg_cert).2.2.1
  have hb : x25519_tput_1core_sg.textBytes = 3856 := rfl
  rw [hb] at h
  rw [x25519Halfwords]
  omega

theorem x25519Words_length : x25519Words.length = 964 := by
  rw [x25519Words, bioHalfwordsToWords_length, x25519Halfwords_length]

/-- Core 0's 4 KiB local RAM holds the exact 964 words (`0x0000..0x0F0F`) of
`x25519_tput_1core_sg`. -/
def x25519ImemLoaded (im : Imem) : Prop :=
  ∀ (i : Nat) (hi : i < 964),
    im.readWord (BitVec.ofNat 10 i) = x25519Words[i]'(by rw [x25519Words_length]; exact hi)

/-- `BioSharedState` has `x25519_tput_1core_sg` loaded in Core 0's local RAM (`imems[0]`). -/
def x25519Loaded (sh : BioSharedState) : Prop :=
  x25519ImemLoaded (sh.imems.get 0)

/-- Load `x25519_tput_1core_sg` at word `0` of Core 0's local RAM. -/
def x25519LoadImem (im : Imem) : Imem :=
  im.loadWords 0#10 x25519Words

private theorem loadWords_go_pres {n : Nat} {base : BitVec n} {idx : Nat} :
    ∀ (xs : List (BitVec 32)) (j : Nat) (m : WordMem n),
      idx < j → j + xs.length ≤ 2 ^ n →
      (WordMem.loadWords.go base j m xs).readWord (base + BitVec.ofNat n idx) =
        m.readWord (base + BitVec.ofNat n idx)
  | [], _, _, _, _ => rfl
  | x :: xs, j, m, hlt, hbd => by
    simp only [WordMem.loadWords.go, List.length_cons] at hbd ⊢
    rw [loadWords_go_pres xs (j + 1) _ (by omega) (by omega)]
    refine WordMem.readWord_writeWord_ne m (fun heq => ?_) x
    have h1 : BitVec.ofNat n j = BitVec.ofNat n idx := by
      simpa [BitVec.add_comm base] using congrArg (· - base) heq
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega

theorem wordMem_readWord_loadWords_go {n : Nat} :
    ∀ (ws : List (BitVec 32)) (idx : Nat) (m : WordMem n) (base : BitVec n) (k : Nat)
      (hk : k < ws.length), idx + ws.length ≤ 2 ^ n →
      (WordMem.loadWords.go base idx m ws).readWord (base + BitVec.ofNat n (idx + k)) = ws[k]'hk
  | [], _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: ws, idx, m, base, 0, _, hle => by
    simp only [WordMem.loadWords.go, Nat.add_zero, List.getElem_cons_zero,
      List.length_cons] at hle ⊢
    rw [loadWords_go_pres ws (idx + 1) _ (by omega) (by omega), WordMem.readWord_writeWord_same]
  | _ :: ws, idx, m, base, k + 1, hk, hle => by
    simp only [WordMem.loadWords.go, List.getElem_cons_succ, List.length_cons] at hk hle ⊢
    rw [show idx + (k + 1) = (idx + 1) + k by omega]
    exact wordMem_readWord_loadWords_go ws (idx + 1) _ base k (by omega) (by omega)

theorem x25519ImemLoaded_load (im : Imem) : x25519ImemLoaded (x25519LoadImem im) := fun i hi => by
  simpa [x25519LoadImem, WordMem.loadWords, BitVec.zero_add] using
    wordMem_readWord_loadWords_go x25519Words 0 im 0#10 i
      (by rw [x25519Words_length]; exact hi) (by rw [x25519Words_length]; decide)

/-- Writing to any stack word (`idx ≥ 964`, byte address `0x0F10..0x0FFF`) preserves
`x25519ImemLoaded`. -/
theorem x25519ImemLoaded_writeWord_stack {im : Imem} (him : x25519ImemLoaded im)
    {idx : BitVec 10} (hge : 964 ≤ idx.toNat) (v : BitVec 32) :
    x25519ImemLoaded (im.writeWord idx v) := fun i hi => by
  have hne : idx ≠ BitVec.ofNat 10 i := fun h => by
    have := congrArg BitVec.toNat h
    simp at this
    omega
  rw [WordMem.readWord_writeWord_ne im hne v]
  exact him i hi

/-- Core 0's local-RAM word-level frame predicate: preserves all non-Core-0-IMEM shared state
(GPIO, events, FIFO-events, BDMA filter, IRQ config, external memory, and Cores 1–3 IMEMs). -/
def BioNonFifoFrame (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.gpio = sh₀.gpio ∧
  sh₁.eventBits = sh₀.eventBits ∧
  sh₁.fifoEvents = sh₀.fifoEvents ∧
  sh₁.filter = sh₀.filter ∧
  sh₁.irqCfg = sh₀.irqCfg ∧
  sh₁.extMem = sh₀.extMem ∧
  ∀ c' : CoreId, c' ≠ 0 → sh₁.imems.get c' = sh₀.imems.get c'

/-- Full shared-state frame (including all 4 FIFOs) for pure compute subroutines. -/
def BioFullFrame (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.fifos = sh₀.fifos ∧ BioNonFifoFrame sh₀ sh₁

theorem BioNonFifoFrame.refl (sh : BioSharedState) : BioNonFifoFrame sh sh :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem BioNonFifoFrame.trans {sh₀ sh₁ sh₂ : BioSharedState}
    (h01 : BioNonFifoFrame sh₀ sh₁) (h12 : BioNonFifoFrame sh₁ sh₂) :
    BioNonFifoFrame sh₀ sh₂ := by
  rcases h01 with ⟨a1, b1, c1, d1, e1, f1, g1⟩
  rcases h12 with ⟨a2, b2, c2, d2, e2, f2, g2⟩
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1,
    fun c' h => (g2 c' h).trans (g1 c' h)⟩

theorem BioFullFrame.refl (sh : BioSharedState) : BioFullFrame sh sh :=
  ⟨rfl, .refl sh⟩

theorem BioFullFrame.trans {sh₀ sh₁ sh₂ : BioSharedState}
    (h01 : BioFullFrame sh₀ sh₁) (h12 : BioFullFrame sh₁ sh₂) :
    BioFullFrame sh₀ sh₂ :=
  ⟨h12.1.trans h01.1, h01.2.trans h12.2⟩

theorem BioFullFrame.ofNf {sh₀ sh₁ : BioSharedState}
    (h : BioNonFifoFrame sh₀ sh₁) (hf : sh₁.fifos = sh₀.fifos := by rfl) :
    BioFullFrame sh₀ sh₁ := ⟨hf, h⟩

/-! ## 2. Constant-Time Execution Predicate (`BioExecPCs`) & Lifts -/

/-- Record the exact sequence of PCs visited by core `cid` while executing `envs`. -/
def bioCorePcTrace (cid : CoreId) :
    BioCoreState → BioSharedState → List BioCoreEnv → List (BitVec 32)
  | _, _, [] => []
  | c, sh, e :: rest =>
    let (c', sh', _) := stepCore cid c sh e
    c.pc :: bioCorePcTrace cid c' sh' rest

/-- True iff every step in `envs` retires cleanly (`.stepped`, zero stalls and zero traps). -/
def bioCoreAllStepped (cid : CoreId) :
    BioCoreState → BioSharedState → List BioCoreEnv → Bool
  | _, _, [] => true
  | c, sh, e :: rest =>
    match stepCore cid c sh e with
    | (c', sh', .stepped) => bioCoreAllStepped cid c' sh' rest
    | _ => false

/-- **Constant-Time Core-0 Execution Predicate (`BioExecPCs`):**
Core 0 executes the exact fixed PC trace `pcs` from `(c₀, sh₀)` to `(c₁, sh₁)` for **ANY**
per-step environment list `envs` of length `pcs.length`, retiring every instruction cleanly
(`.stepped`). Purely stated over `BioIsa.stepCore` (zero `Kraken` types). -/
def BioExecPCs (pcs : List (BitVec 32)) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (c₁ : BioCoreState) (sh₁ : BioSharedState) : Prop :=
  ∀ envs : List BioCoreEnv, envs.length = pcs.length →
    bioCoreRunEnvs 0 c₀ sh₀ envs = (c₁, sh₁) ∧
    bioCorePcTrace 0 c₀ sh₀ envs = pcs ∧
    bioCoreAllStepped 0 c₀ sh₀ envs = true ∧
    (x25519Loaded sh₀ → ∀ k ≤ envs.length,
      x25519Loaded (bioCoreRunEnvs 0 c₀ sh₀ (envs.take k)).2)

theorem BioExecPCs.nil (c : BioCoreState) (sh : BioSharedState) :
    BioExecPCs [] c sh c sh
  | [], _ => ⟨rfl, rfl, rfl, fun hld k hk => by
      cases k with
      | zero => exact hld
      | succ _ => simp at hk⟩

theorem BioExecPCs.single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    (hstep : ∀ e : BioCoreEnv, stepCore 0 c₀ sh₀ e = (c₁, sh₁, .stepped))
    (hld : x25519Loaded sh₀ → x25519Loaded sh₁ := by exact id) :
    BioExecPCs [c₀.pc] c₀ sh₀ c₁ sh₁
  | [e], _ =>
    ⟨by simp [bioCoreRunEnvs, hstep e],
     by simp [bioCorePcTrace],
     by simp [bioCoreAllStepped, hstep e],
     fun h0 k hk => by
       cases k with
       | zero => exact h0
       | succ m =>
         have hm : m = 0 := by simp at hk; omega
         subst hm
         simpa [bioCoreRunEnvs, hstep e] using hld h0⟩

private theorem bioCore_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es₁ es₂ : List BioCoreEnv) :
    let r := bioCoreRunEnvs cid c sh es₁
    bioCoreRunEnvs cid c sh (es₁ ++ es₂) = bioCoreRunEnvs cid r.1 r.2 es₂ ∧
    bioCorePcTrace cid c sh (es₁ ++ es₂) =
      bioCorePcTrace cid c sh es₁ ++ bioCorePcTrace cid r.1 r.2 es₂ ∧
    bioCoreAllStepped cid c sh (es₁ ++ es₂) =
      (bioCoreAllStepped cid c sh es₁ && bioCoreAllStepped cid r.1 r.2 es₂) := by
  induction es₁ generalizing c sh with
  | nil => simp [bioCoreRunEnvs, bioCorePcTrace, bioCoreAllStepped]
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreRunEnvs, bioCorePcTrace, bioCoreAllStepped]
    rcases stepCore cid c sh e with ⟨c', sh', st⟩
    obtain ⟨h1, h2, h3⟩ := ih c' sh'
    refine ⟨h1, congrArg (c.pc :: ·) h2, ?_⟩
    cases st <;> simp [h3]

theorem BioExecPCs.trans {pcs₁ pcs₂ : List (BitVec 32)}
    {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    (h1 : BioExecPCs pcs₁ c₀ sh₀ c₁ sh₁) (h2 : BioExecPCs pcs₂ c₁ sh₁ c₂ sh₂) :
    BioExecPCs (pcs₁ ++ pcs₂) c₀ sh₀ c₂ sh₂ := by
  intro envs hlen
  simp only [List.length_append] at hlen
  obtain ⟨hr1, hp1, hs1, hl1⟩ := h1 (envs.take pcs₁.length) (by simp; omega)
  obtain ⟨hr2, hp2, hs2, hl2⟩ := h2 (envs.drop pcs₁.length) (by simp; omega)
  have hap := bioCore_append 0 c₀ sh₀ (envs.take pcs₁.length) (envs.drop pcs₁.length)
  rw [List.take_append_drop, hr1] at hap
  refine ⟨by simp [hap, hr2], by simp [hap, hp1, hp2], by simp [hap, hs1, hs2], fun hld0 k hk => ?_⟩
  by_cases hle : k ≤ pcs₁.length
  · have htk : envs.take k = (envs.take pcs₁.length).take k := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [htk]
    exact hl1 hld0 k (by simp; omega)
  · have hld1 : x25519Loaded sh₁ := by
      have h := hl1 hld0 (envs.take pcs₁.length).length (Nat.le_refl _)
      rwa [List.take_length, hr1] at h
    have hsp : envs.take k =
        envs.take pcs₁.length ++ (envs.drop pcs₁.length).take (k - pcs₁.length) := by
      have h0 : envs.take k = (envs.take pcs₁.length ++ envs.drop pcs₁.length).take k :=
        congrArg (List.take k) (List.take_append_drop pcs₁.length envs).symm
      rw [List.take_append, List.take_take, Nat.min_eq_right (by omega),
        List.length_take, Nat.min_eq_left (by omega)] at h0
      exact h0
    rw [hsp, (bioCore_append 0 c₀ sh₀ _ _).1, hr1]
    exact hl2 hld1 (k - pcs₁.length) (by simp; omega)

/-- Lift `BioExecPCs` to inductive `BioCoreSteps 0 pcs.length`. -/
theorem BioExecPCs.toBioCoreSteps {pcs : List (BitVec 32)}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    (h : BioExecPCs pcs c₀ sh₀ c₁ sh₁) :
    BioCoreSteps 0 pcs.length c₀ sh₀ c₁ sh₁ := by
  obtain ⟨hrun, _, hall, _⟩ := h (List.replicate pcs.length {}) List.length_replicate
  suffices ∀ (n : Nat) (c : BioCoreState) (sh : BioSharedState),
      bioCoreRunEnvs 0 c sh (List.replicate n {}) = (c₁, sh₁) →
      bioCoreAllStepped 0 c sh (List.replicate n {}) = true →
      BioCoreSteps 0 n c sh c₁ sh₁ from this pcs.length c₀ sh₀ hrun hall
  intro n
  induction n with
  | zero =>
    intro c sh hr _
    simp only [List.replicate_zero, bioCoreRunEnvs, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact .zero _ _
  | succ k ih =>
    intro c sh hr ha
    simp only [List.replicate_succ, bioCoreRunEnvs, bioCoreAllStepped] at hr ha
    rcases hst : stepCore 0 c sh {} with ⟨c', sh', st⟩
    rw [hst] at hr ha
    cases st <;> try cases ha
    exact .step {} hst (ih c' sh' hr ha)

/-- Lift `BioExecPCs` to `BioSystemSteps` on any `BioSystem` with Core 0 enabled and arbitrary
per-step clock samples `clks` (preserving Cores 1..3, `coreEnabled`, and `quantumEpoch`). -/
theorem BioExecPCs.toBioSystemSteps {pcs : List (BitVec 32)}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    (h : BioExecPCs pcs c₀ sh₀ c₁ sh₁)
    (sys : BioSystem) (hen : sys.coreEnabled.get 0 = true)
    (hc0 : sys.cores.get 0 = c₀) (hsh0 : sys.shared = sh₀)
    (clks : List (BitVec 30)) (hlen : clks.length = pcs.length) :
    BioSystemSteps (clks.map fun clk => BioEvent.coreStep 0 clk) sys
      { sys with cores := sys.cores.set 0 c₁, shared := sh₁ } := by
  obtain ⟨hrun, _, _, _⟩ := h (clks.map fun clk => { quantum := false, clkCount := clk })
    (by simp [hlen])
  suffices ∀ (ks : List (BitVec 30)) (s : BioSystem),
      s.coreEnabled.get 0 = true →
      bioCoreRunEnvs 0 (s.cores.get 0) s.shared
        (ks.map fun clk => { quantum := false, clkCount := clk }) = (c₁, sh₁) →
      BioSystemSteps (ks.map fun clk => BioEvent.coreStep 0 clk) s
        { s with cores := s.cores.set 0 c₁, shared := sh₁ } from
    this clks sys hen (by rw [hc0, hsh0]; exact hrun)
  intro ks
  induction ks with
  | nil =>
    intro ⟨⟨r0, r1, r2, r3⟩, ce, qe, sh⟩ _ hr
    simp only [List.map_nil, bioCoreRunEnvs, Prod.mk.injEq, Vec4.get] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact .nil _
  | cons clk rest ih =>
    intro s hen' hr
    simp only [List.map_cons, bioCoreRunEnvs] at hr
    rcases hst : stepCore 0 (s.cores.get 0) s.shared { quantum := false, clkCount := clk } with
      ⟨c', sh', _⟩
    rw [hst] at hr
    let s1 : BioSystem := { s with cores := s.cores.set 0 c', shared := sh' }
    have hs1 : { s1 with cores := s1.cores.set 0 c₁, shared := sh₁ } =
        { s with cores := s.cores.set 0 c₁, shared := sh₁ } := by
      rcases s with ⟨⟨_, _, _, _⟩, _, _, _⟩
      rfl
    rw [← hs1]
    exact .cons (by simp [stepSystem, hen', hst, s1])
      (ih s1 hen' (by simpa [s1, Vec4.get_set_same] using hr))

/-! ## 3. Local-RAM Word Array Helpers & Limb Representations -/

/-- Read `n` consecutive little-endian 32-bit words from `im` starting at byte address `base`. -/
def readWords (im : Imem) (base : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => im.readWord (base.extractLsb' 2 10) :: readWords im (base + 4#32) n

theorem readWords_length (im : Imem) (base : BitVec 32) (n : Nat) :
    (readWords im base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ _ ih => simp [readWords, ih]

/-- 9-word signed two's-complement integer value: `∑_{i<8} w[i]*2^(32i) + w[8].toInt * 2^256`. -/
def limbs9Signed : List (BitVec 32) → Int
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8] =>
    (limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] : Int) + (2 ^ 256 : Int) * w8.toInt
  | _ => 0

/-- 32-bit word-aligned local RAM stack address predicate
(`0x0F10 ≤ addr < 0x1000`, `addr % 4 = 0`). -/
def isStackAddr (a : BitVec 32) : Prop :=
  0x0F10 ≤ a.toNat ∧ a.toNat < 0x1000 ∧ a.toNat % 4 = 0

/-- 32-bit word-aligned local RAM address (`addr < 0x1000`, `addr % 4 = 0`). -/
def isLocalWordAddr (a : BitVec 32) : Prop :=
  a.toNat < 0x1000 ∧ a.toNat % 4 = 0

theorem isStackAddr_to_local {a : BitVec 32} (h : isStackAddr a) : isLocalWordAddr a :=
  ⟨h.2.1, h.2.2⟩

theorem isStackAddr_wordIdx_ge {a : BitVec 32} (h : isStackAddr a) :
    964 ≤ (a.extractLsb' 2 10).toNat := by
  have ⟨_, _, _⟩ := h
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem bioReadWord32_of_local {sh : BioSharedState} {a : BitVec 32} (h : a.toNat < 0x1000) :
    bioReadWord32 0 sh a = (sh.imems.get 0).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]

theorem mergeWordMask_all (old v : BitVec 32) :
    mergeWordMask old v 0b1111#4 = v := by
  unfold mergeWordMask
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    show (0b1111#4 : BitVec 4).getLsbD 0 = true from rfl,
    show (0b1111#4 : BitVec 4).getLsbD 1 = true from rfl,
    show (0b1111#4 : BitVec 4).getLsbD 2 = true from rfl,
    show (0b1111#4 : BitVec 4).getLsbD 3 = true from rfl, ↓reduceIte]
  repeat (first | split | grind)

theorem bioWriteWord32_of_local (sh : BioSharedState) {a : BitVec 32}
    (h : a.toNat < 0x1000) (v : BitVec 32) :
    bioWriteWord32 0 sh a v =
      { sh with imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (a.extractLsb' 2 10) v) } := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]
  simp only [WordMem.writeMasked, show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, mergeWordMask_all]

private theorem base_add4_add4k (base : BitVec 32) (k : Nat) :
    base + 4#32 + BitVec.ofNat 32 (4 * k) = base + BitVec.ofNat 32 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

private theorem base_add4_toNat {base : BitVec 32} (h : base.toNat + 4 < 2 ^ 32) :
    (base + 4#32).toNat = base.toNat + 4 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem readWords_writeWord_disj (im : Imem) (base : BitVec 32) (n : Nat)
    (widx : BitVec 10) (v : BitVec 32)
    (hdisj : ∀ k < n, widx ≠ (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) :
    readWords (im.writeWord widx v) base n = readWords im base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    rw [WordMem.readWord_writeWord_ne im (by simpa using hdisj 0 (Nat.zero_lt_succ k)) v]
    congr 1
    exact ih (base + 4#32) fun j hj => by
      rw [base_add4_add4k]
      exact hdisj (j + 1) (Nat.succ_lt_succ hj)

/-- Core 0 local RAM agrees between `im₀` and `im₁` on every word index outside `[lo, hi)`. -/
def imemAgreeOutside (im₀ im₁ : Imem) (lo hi : Nat) : Prop :=
  ∀ idx : BitVec 10, idx.toNat < lo ∨ hi ≤ idx.toNat → im₁.readWord idx = im₀.readWord idx

theorem imemAgreeOutside.refl (im : Imem) (lo hi : Nat) : imemAgreeOutside im im lo hi :=
  fun _ _ => rfl

theorem imemAgreeOutside.trans {im₀ im₁ im₂ : Imem} {lo hi : Nat}
    (h01 : imemAgreeOutside im₀ im₁ lo hi) (h12 : imemAgreeOutside im₁ im₂ lo hi) :
    imemAgreeOutside im₀ im₂ lo hi :=
  fun idx h => (h12 idx h).trans (h01 idx h)

theorem imemAgreeOutside.mono {im₀ im₁ : Imem} {lo₁ hi₁ lo₂ hi₂ : Nat}
    (h : imemAgreeOutside im₀ im₁ lo₁ hi₁) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    imemAgreeOutside im₀ im₁ lo₂ hi₂ :=
  fun idx hx => h idx (by omega)

theorem imemAgreeOutside_writeWord {im : Imem} {lo hi : Nat} {idx : BitVec 10}
    (h1 : lo ≤ idx.toNat) (h2 : idx.toNat < hi) (v : BitVec 32) :
    imemAgreeOutside im (im.writeWord idx v) lo hi := fun _ hj =>
  WordMem.readWord_writeWord_ne im (fun heq => by subst heq; omega) v

theorem readWords_eq_of_agreeOutside {im₀ im₁ : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im₀ im₁ lo hi) {base : BitVec 32} {n : Nat}
    (hloc : base.toNat + 4 * n ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (hdisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWords im₁ base n = readWords im₀ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ _ ih =>
    simp only [readWords]
    have : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [hag _ (by omega)]
    congr 1
    have := base_add4_toNat (base := base) (by omega)
    exact ih (by omega) (by omega) (by omega)

theorem readWords_append (im : Imem) (base : BitVec 32) (m n : Nat)
    (h : base.toNat + 4 * (m + n) ≤ 0x1000) :
    readWords im base (m + n) = readWords im base m ++
      readWords im (base + BitVec.ofNat 32 (4 * m)) n := by
  induction m generalizing base with
  | zero => simp [readWords]
  | succ k ih =>
    rw [Nat.succ_add, readWords, readWords, List.cons_append]
    congr 1
    have := base_add4_toNat (base := base) (by omega)
    rw [← base_add4_add4k]
    exact ih (base + 4#32) (by omega)

theorem readWords_getElem (im : Imem) (base : BitVec 32) (n k : Nat)
    (hk : k < n) (h : base.toNat + 4 * n ≤ 0x1000) :
    (readWords im base n)[k]'(by rw [readWords_length]; exact hk) =
      im.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
  induction n generalizing base k with
  | zero => omega
  | succ _ ih =>
    cases k with
    | zero => simp [readWords]
    | succ j =>
      simp only [readWords, List.getElem_cons_succ]
      have := base_add4_toNat (base := base) (by omega)
      rw [← base_add4_add4k]
      exact ih (base + 4#32) j (by omega) (by omega)

theorem limbs32Val_append (xs ys : List (BitVec 32)) :
    limbs32Val (xs ++ ys) = limbs32Val xs + 2 ^ (32 * xs.length) * limbs32Val ys := by
  induction xs with
  | nil => simp [limbs32Val]
  | cons _ ws ih =>
    simp only [List.cons_append, limbs32Val, List.length_cons, ih]
    rw [show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega, Nat.pow_add]
    grind

theorem limbs32Val_lt_pow (xs : List (BitVec 32)) :
    limbs32Val xs < 2 ^ (32 * xs.length) := by
  induction xs with
  | nil => decide
  | cons w ws ih =>
    simp only [limbs32Val, List.length_cons]
    have := w.isLt
    rw [show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ 32) ih
    omega

/-- Canonical 8-word little-endian encoding of `p25519 = 2^255 - 19`. -/
def p25519Words : List (BitVec 32) :=
  [0xffffffed#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32,
   0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x7fffffff#32]

theorem limbs32Val_p25519Words : limbs32Val p25519Words = p25519 := by decide

/-! ## 4. Fast Chunk-Tree Halfword & Instruction Lookup for `x25519_tput_1core_sg` -/

/-- Split a `BioTextRegion` into small halfword chunks (`≤ 64` halfwords each). -/
def regionToHwChunks : BioTextRegion → List (List (BitVec 16))
  | .exec chunks => chunks
  | .haltTrap n => [List.replicate n 0x0000#16]
  | .inlinePool ws => [(ws.map word32ToHalfwords).flatten]

private theorem regionToHwChunks_flatten (r : BioTextRegion) :
    (regionToHwChunks r).flatten = r.toHalfwords := by
  cases r <;> simp [regionToHwChunks, BioTextRegion.toHalfwords]

/-- All small halfword chunks of `x25519_tput_1core_sg` (~35 chunks of `≤ 64` halfwords). -/
def x25519HwChunks : List (List (BitVec 16)) :=
  (x25519_tput_1core_sg.textRegions.map regionToHwChunks).flatten

private theorem x25519HwChunks_flatten : x25519HwChunks.flatten = x25519Halfwords := by
  unfold x25519HwChunks x25519Halfwords BioCryptoImage.textHalfwords regionsToHalfwords
  induction x25519_tput_1core_sg.textRegions with
  | nil => rfl
  | cons _ _ ih => simp [regionToHwChunks_flatten, ih]

/-- Fast chunked lookup of halfword `idx` in `cs` (recursion depth `≤ 100`, never flattens). -/
def chunksGetHw : List (List (BitVec 16)) → Nat → BitVec 16
  | [], _ => 0#16
  | c :: rest, idx =>
    if idx < c.length then c.getD idx 0#16 else chunksGetHw rest (idx - c.length)

private theorem chunksGetHw_eq_flatten :
    ∀ (cs : List (List (BitVec 16))) (idx : Nat) (h : idx < cs.flatten.length),
      chunksGetHw cs idx = cs.flatten[idx]'h
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: rest, idx, h => by
    simp only [chunksGetHw, List.flatten_cons]
    split
    · rename_i hlt
      simp [List.getElem_append_left hlt, List.getD_eq_getElem?_getD, hlt]
    · rename_i hge
      have hlt' : idx - c.length < rest.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at h
        omega
      rw [chunksGetHw_eq_flatten rest _ hlt',
        List.getElem_append_right (Nat.le_of_not_lt hge)]

/-- Fast O(chunks + chunk_len) lookup of halfword `idx` in `x25519_tput_1core_sg`. -/
def x25519HwAt (idx : Nat) : BitVec 16 :=
  chunksGetHw x25519HwChunks idx

/-- Fast `bioDecode` at even byte PC `pc` in `x25519_tput_1core_sg`. -/
def x25519DecodeAt (pc : Nat) : Option DecodedBioInstr :=
  let idx := pc / 2
  let lo := x25519HwAt idx
  let hi := x25519HwAt (idx + 1)
  bioDecode lo (hi ++ lo)

theorem x25519HwAt_eq (idx : Nat) (hi : idx < 1928) :
    x25519HwAt idx = x25519Halfwords[idx]'(by rw [x25519Halfwords_length]; exact hi) := by
  have hf := x25519HwChunks_flatten
  have hlen : x25519HwChunks.flatten.length = 1928 := by rw [hf, x25519Halfwords_length]
  rw [x25519HwAt, chunksGetHw_eq_flatten x25519HwChunks idx (by omega)]
  grind

private theorem bioHalfwordsToWords_getElem :
    ∀ (hws : List (BitVec 16)) (i : Nat) (h1 : 2 * i + 1 < hws.length),
      (bioHalfwordsToWords hws)[i]'(by rw [bioHalfwordsToWords_length]; omega) =
        hws[2 * i + 1]'h1 ++ hws[2 * i]'(by omega)
  | [], _, h1 => absurd h1 (Nat.not_lt_zero _)
  | [_], _, h1 => by simp at h1
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: rest, i + 1, h1 => by
    simp only [bioHalfwordsToWords, List.getElem_cons_succ]
    simpa [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega,
           show 2 * (i + 1) = 2 * i + 2 by omega] using
      bioHalfwordsToWords_getElem rest i (by simp at h1; omega)

theorem x25519Loaded_readWord {sh : BioSharedState} (hload : x25519Loaded sh)
    {i : Nat} (hi : i < 964) :
    (sh.imems.get 0).readWord (BitVec.ofNat 10 i) =
      x25519HwAt (2 * i + 1) ++ x25519HwAt (2 * i) := by
  rw [hload i hi, x25519HwAt_eq (2 * i + 1) (by omega), x25519HwAt_eq (2 * i) (by omega)]
  exact bioHalfwordsToWords_getElem x25519Halfwords i (by rw [x25519Halfwords_length]; omega)

theorem bv32_even_and_not1 {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < 2 ^ 32) :
    BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    simp [BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt hlt, heven]
  | succ k =>
    have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := k); omega)
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, this]

theorem bioFetchHalf_x25519 {sh : BioSharedState} (hload : x25519Loaded sh)
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < 3856) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32) = x25519HwAt (pc / 2) := by
  rw [bv32_even_and_not1 heven (by omega)]
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_of_local (by simp; omega)]
  have hidx : (BitVec.ofNat 32 pc).extractLsb' 2 10 = BitVec.ofNat 10 (pc / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [hidx, x25519Loaded_readWord hload (by omega)]
  have hb1 : (BitVec.ofNat 32 pc).getLsbD 1 = decide ((pc / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    by_cases hm : (pc / 2) % 2 = 1 <;> simp [hm]
  rw [hb1]
  by_cases hm : (pc / 2) % 2 = 1
  · simp only [hm, decide_true, ↓reduceIte, show 2 * (pc / 4) + 1 = pc / 2 by omega]
    grind
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte,
      show 2 * (pc / 4) = pc / 2 by omega]
    grind

theorem bioFetchWord32_x25519 {sh : BioSharedState} (hload : x25519Loaded sh)
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc + 2 < 3856) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32) =
      x25519HwAt (pc / 2 + 1) ++ x25519HwAt (pc / 2) := by
  have h1 := bioFetchHalf_x25519 hload heven (by omega)
  have h2 := bioFetchHalf_x25519 hload (pc := pc + 2) (by omega) hlt
  rw [bv32_even_and_not1 heven (by omega)] at h1 ⊢
  rw [bv32_even_and_not1 (pc := pc + 2) (by omega) (by omega),
    show (pc + 2) / 2 = pc / 2 + 1 by omega] at h2
  have hadd2 : BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  unfold bioFetchWord32
  rw [hadd2]
  exact (congrArg (· ++ _) h2).trans (congrArg (_ ++ ·) h1)

theorem bioDecode_x25519 {sh : BioSharedState} (hload : x25519Loaded sh)
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < 3856)
    (h16 : pc + 2 < 3856 ∨ (x25519HwAt (pc / 2)).extractLsb' 0 2 ≠ 3#2) :
    bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32))
              (bioFetchWord32 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32)) =
      x25519DecodeAt pc := by
  rw [bioFetchHalf_x25519 hload heven hlt]
  rcases h16 with hlt2 | hcomp
  · rw [bioFetchWord32_x25519 hload heven hlt2]
    rfl
  · unfold x25519DecodeAt bioDecode
    simp [beq_false_of_ne hcomp]

/-! ## 5. Basic 32-Bit Carry & Borrow Lemmas (`<= std3`) -/

theorem bv32_add_carry_eq (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1 else 0) = a.toNat + b.toNat := by
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  have := a.isLt
  have := b.isLt
  split <;> omega

theorem bv32_add_carry_left_eq (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult a then 1 else 0) = a.toNat + b.toNat := by
  rw [BitVec.add_comm a b, Nat.add_comm a.toNat b.toNat]
  exact bv32_add_carry_eq b a

theorem bv32_sub_borrow_eq (a b : BitVec 32) :
    ((a - b).toNat : Int) - 2 ^ 32 * (if a.ult b then 1 else 0) =
      (a.toNat : Int) - (b.toNat : Int) := by
  simp only [BitVec.ult, BitVec.toNat_sub, decide_eq_true_eq]
  have := a.isLt
  have := b.isLt
  split <;> omega

/-! ## 6. Shared Address, BitVec, Vec4 & Framing Helpers -/

theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem addr_sub_toNat {a : BitVec 32} {k : Nat} (hk0 : 0 < k) (hk : k ≤ a.toNat)
    (hk32 : k < 2 ^ 32) : (a + BitVec.ofNat 32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  have := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 32),
    show a.toNat + (2 ^ 32 - k) = (a.toNat - k) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem imemAgree_write_at {im : Imem} {a v : BitVec 32} {lo hi : Nat}
    (ha : a.toNat < 0x1000) (hlo : lo ≤ a.toNat / 4) (hhi : a.toNat / 4 < hi) :
    imemAgreeOutside im (im.writeWord (a.extractLsb' 2 10) v) lo hi :=
  imemAgreeOutside_writeWord (by rw [addr_wordIdx_toNat ha]; omega)
    (by rw [addr_wordIdx_toNat ha]; omega) v

theorem bv32_dec (m : Nat) :
    BitVec.ofNat 32 (m + 1) + (Int64.toBitVec (-1)).setWidth 32 = BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show ((Int64.toBitVec (-1)).setWidth 32).toNat = 2 ^ 32 - 1 from rfl]
  omega

theorem bv32_ne_zero {m : Nat} (h0 : 0 < m) (h1 : m < 2 ^ 32) :
    BitVec.ofNat 32 m ≠ 0#32 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  change (BitVec.ofNat 32 m).toNat = 0 at h
  rw [BitVec.toNat_ofNat] at h
  omega

theorem readWords_agree {im₀ im₁ : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im₀ im₁ lo hi) {base : BitVec 32} {n : Nat}
    (hloc : base.toNat + 4 * n ≤ 0x1000 := by decide)
    (hal : base.toNat % 4 = 0 := by decide)
    (hdisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4 := by decide) :
    readWords im₁ base n = readWords im₀ base n :=
  readWords_eq_of_agreeOutside hag hloc hal hdisj

theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind
theorem bv32_add_comm_const (a b c : BitVec 32) : a + b + c = a + c + b := by grind
theorem bv32_m48_p48 (a : BitVec 32) : a + 0xffffffd0#32 + 48#32 = a := by grind

theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d := rfl
theorem v4_get2 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 2 = c := rfl
theorem v4_set2 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 2 v = Vec4.mk a b v d := rfl

theorem vec4_get_set2_ne {α : Type} (a b c c' d : α) {fid : FifoId} (h : fid ≠ 2) :
    (Vec4.mk a b c' d).get fid = (Vec4.mk a b c d).get fid := by
  rcases fid with ⟨_ | _ | _ | _ | _, hf⟩
  · rfl
  · rfl
  · exact absurd rfl h
  · rfl
  · omega

theorem bv32_srli31_toNat (x : BitVec 32) : (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
  change (x >>> 31).toNat = x.toNat / 2 ^ 31
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv32_strip_top_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  change ((x <<< 1) >>> 1).toNat = x.toNat % 2 ^ 31
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem bv32_sub_one {n : Nat} (_h : n + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (n + 1) + 0xffffffff#32 = BitVec.ofNat 32 n := by
  have := bv32_dec n
  simpa using this

theorem bv32_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  exact bv32_ne_zero h1 h2

theorem bv32_bit30_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 31).toNat = (x.toNat % 2 ^ 31) / 2 ^ 30 := by
  have := x.isLt
  have : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [bv32_srli31_toNat]
  omega

theorem bv32_or_hi31_toNat (x : BitVec 32) :
    (0x80000000#32 ||| x).toNat = 2 ^ 31 + x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl]
  have h1 : 2 ^ 31 ||| x.toNat = 2 ^ 31 ||| (x.toNat % 2 ^ 31) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : i < 31
    · simp [h, show 31 ≠ i by omega]
    · by_cases h31 : i = 31
      · subst h31
        simp
      · have h2 : x.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow h2, h, show 31 ≠ i by omega]
  rw [h1]
  simpa [Nat.mul_one] using
    (Nat.two_pow_add_eq_or_of_lt (i := 31) (b := x.toNat % 2 ^ 31)
      (Nat.mod_lt x.toNat (by decide)) 1).symm

theorem ite_bv1_toNat (c : Bool) : (if c then 1#32 else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

theorem imemAgree_wr {im : Imem} {idx : BitVec 10} {lo hi : Nat} (w : BitVec 32)
    (h1 : lo ≤ idx.toNat := by omega) (h2 : idx.toNat < hi := by omega) :
    imemAgreeOutside im (im.writeWord idx w) lo hi :=
  imemAgreeOutside_writeWord h1 h2 w

theorem imemAgreeOutside.widen {im1 im2 : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h : imemAgreeOutside im1 im2 lo1 hi1)
    (hlo : lo2 ≤ lo1 := by omega) (hhi : hi1 ≤ hi2 := by omega) :
    imemAgreeOutside im1 im2 lo2 hi2 :=
  h.mono hlo hhi

theorem readWords_eq_agree {im1 im2 : Imem} {base : BitVec 32} {n lo hi : Nat}
    (h : imemAgreeOutside im1 im2 lo hi)
    (hhi : base.toNat + 4 * n ≤ 0x1000 := by omega) (hal : base.toNat % 4 = 0 := by omega)
    (hdisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4 := by omega) :
    readWords im2 base n = readWords im1 base n :=
  readWords_eq_of_agreeOutside h hhi hal hdisj

theorem bv32_sub1 {n : Nat} (h : n + 1 < 2 ^ 32 := by omega) :
    BitVec.ofNat 32 (n + 1) + 0xffffffff#32 = BitVec.ofNat 32 n :=
  bv32_sub_one h

theorem bv32_bne_z {n : Nat} (h1 : 0 < n := by omega) (h2 : n < 2 ^ 32 := by omega) :
    (BitVec.ofNat 32 n != 0#32) = true :=
  bv32_bne_zero h1 h2

theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
theorem i64_1_w32 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
theorem i64_8_w32 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
theorem i64_12_w32 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
theorem i64_16_w32 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
theorem i64_19_w32 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
theorem i64_20_w32 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
theorem i64_24_w32 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
theorem i64_28_w32 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
theorem i64_32_w32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
theorem i64_36_w32 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := rfl
theorem i64_60_w32 : (60 : Int64).toBitVec.setWidth 32 = 60#32 := rfl
theorem i64_m1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
theorem i64_m4_w32 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := rfl
theorem i64_m32_w32 : (-32 : Int64).toBitVec.setWidth 32 = 0xffffffe0#32 := rfl
theorem i64_m48_w32 : (-48 : Int64).toBitVec.setWidth 32 = 0xffffffd0#32 := rfl
theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl
theorem i64_lui80000 : ((524288 : Int64).toBitVec.setWidth 32) <<< 12 = 0x80000000#32 := rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
