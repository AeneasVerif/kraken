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
firmware image `x25519_tput_1core_sg`:

- **Exact Loaded-Image Predicate:** `x25519ImemLoaded` / `x25519Loaded` tying Core 0's private
  4 KiB RAM (`0x0000..0x0F0F`, words `0..963`) verbatim to `x25519_tput_1core_sg.textHalfwords`,
  with stack disjointness (`0x0F10..0x0FFF`, words `964..1023`).
- **O(log N) Kernel Instruction Fetch:** depth-10 balanced binary tree `x25519WordTree` proved
  equivalent to `x25519Words` across all `964` words.
- **Constant-Time Execution Predicate (`BioExecPCs`):** captures exact deterministic execution
  over `BioIsa.stepCore` with fixed PC trace `pcs`, arbitrary per-step `BioCoreEnv`, zero
  stalls/traps, and direct lifts to `BioCoreSteps` and `BioSystemSteps`.
- **Limb & Stack Memory Helpers:** 8-word unsigned (`limbs32Val`), 9-word signed two's-complement
  (`limbs9Signed`), local-RAM word array read/frame lemmas, and 32-bit carry/borrow lemmas.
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
    have ih := bioHalfwordsToWords_length rest
    simp only [bioHalfwordsToWords, List.length_cons] at ih ⊢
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

theorem wordMem_readWord_loadWords_go {n : Nat} :
    ∀ (ws : List (BitVec 32)) (idx : Nat) (m : WordMem n) (base : BitVec n) (k : Nat)
      (hk : k < ws.length), idx + ws.length ≤ 2 ^ n →
      (WordMem.loadWords.go base idx m ws).readWord (base + BitVec.ofNat n (idx + k)) = ws[k]'hk
  | [], _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | w :: ws, idx, m, base, 0, _, hle => by
    simp only [WordMem.loadWords.go, Nat.add_zero, List.getElem_cons_zero]
    suffices ∀ (xs : List (BitVec 32)) (j : Nat) (m' : WordMem n),
        idx < j → j + xs.length ≤ 2 ^ n →
        (WordMem.loadWords.go base j m' xs).readWord (base + BitVec.ofNat n idx) =
          m'.readWord (base + BitVec.ofNat n idx) by
      rw [this ws (idx + 1) _ (by omega) (by simp at hle; omega),
        WordMem.readWord_writeWord_same]
    intro xs
    induction xs with
    | nil => intro _ _ _ _; rfl
    | cons x xs' ih =>
      intro j m' hlt hbd
      simp only [WordMem.loadWords.go]
      rw [ih (j + 1) _ (by omega) (by simp at hbd; omega)]
      refine WordMem.readWord_writeWord_ne m' (fun heq => ?_) x
      have hsub : BitVec.ofNat n j = BitVec.ofNat n idx := by
        have h1 := congrArg (fun z => z - base) heq
        simpa [BitVec.add_comm base] using h1
      have htn := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (by simp at hbd; omega),
          Nat.mod_eq_of_lt (by simp at hbd; omega)] at htn
      omega
  | w :: ws, idx, m, base, k + 1, hk, hle => by
    simp only [WordMem.loadWords.go, List.getElem_cons_succ]
    rw [show idx + (k + 1) = (idx + 1) + k by omega]
    exact wordMem_readWord_loadWords_go ws (idx + 1) _ base k
      (Nat.lt_of_succ_lt_succ hk) (by simp at hle; omega)

theorem x25519ImemLoaded_load (im : Imem) : x25519ImemLoaded (x25519LoadImem im) := by
  intro i hi
  have h := wordMem_readWord_loadWords_go x25519Words 0 im 0#10 i
    (by rw [x25519Words_length]; exact hi) (by rw [x25519Words_length]; decide)
  simpa [x25519LoadImem, WordMem.loadWords, BitVec.zero_add] using h

/-- Writing to any stack word (`idx ≥ 964`, byte address `0x0F10..0x0FFF`) preserves
`x25519ImemLoaded`. -/
theorem x25519ImemLoaded_writeWord_stack {im : Imem} (him : x25519ImemLoaded im)
    {idx : BitVec 10} (hge : 964 ≤ idx.toNat) (v : BitVec 32) :
    x25519ImemLoaded (im.writeWord idx v) := by
  intro i hi
  have hne : idx ≠ BitVec.ofNat 10 i := fun heq => by
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 10)] at this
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
    BioNonFifoFrame sh₀ sh₂ :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
   h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
   h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1,
   fun c' hne => (h12.2.2.2.2.2.2 c' hne).trans (h01.2.2.2.2.2.2 c' hne)⟩

theorem BioFullFrame.refl (sh : BioSharedState) : BioFullFrame sh sh :=
  ⟨rfl, .refl sh⟩

theorem BioFullFrame.trans {sh₀ sh₁ sh₂ : BioSharedState}
    (h01 : BioFullFrame sh₀ sh₁) (h12 : BioFullFrame sh₁ sh₂) :
    BioFullFrame sh₀ sh₂ :=
  ⟨h12.1.trans h01.1, h01.2.trans h12.2⟩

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
    bioCoreAllStepped 0 c₀ sh₀ envs = true

theorem BioExecPCs.nil (c : BioCoreState) (sh : BioSharedState) :
    BioExecPCs [] c sh c sh := by
  intro envs hlen
  cases envs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ => cases hlen

theorem BioExecPCs.single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    (hstep : ∀ e : BioCoreEnv, stepCore 0 c₀ sh₀ e = (c₁, sh₁, .stepped)) :
    BioExecPCs [c₀.pc] c₀ sh₀ c₁ sh₁ := by
  intro envs hlen
  rcases envs with _ | ⟨e, _ | _⟩ <;> try cases hlen
  simp [bioCoreRunEnvs, bioCorePcTrace, bioCoreAllStepped, hstep e]

private theorem bioCoreRunEnvs_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es₁ es₂ : List BioCoreEnv) :
    let (c1, sh1) := bioCoreRunEnvs cid c sh es₁
    bioCoreRunEnvs cid c sh (es₁ ++ es₂) = bioCoreRunEnvs cid c1 sh1 es₂ := by
  induction es₁ generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreRunEnvs]
    exact ih _ _

private theorem bioCorePcTrace_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es₁ es₂ : List BioCoreEnv) :
    let (c1, sh1) := bioCoreRunEnvs cid c sh es₁
    bioCorePcTrace cid c sh (es₁ ++ es₂) =
      bioCorePcTrace cid c sh es₁ ++ bioCorePcTrace cid c1 sh1 es₂ := by
  induction es₁ generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCorePcTrace, bioCoreRunEnvs]
    exact congrArg (c.pc :: ·) (ih _ _)

private theorem bioCoreAllStepped_append (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es₁ es₂ : List BioCoreEnv) :
    let (c1, sh1) := bioCoreRunEnvs cid c sh es₁
    bioCoreAllStepped cid c sh (es₁ ++ es₂) =
      (bioCoreAllStepped cid c sh es₁ && bioCoreAllStepped cid c1 sh1 es₂) := by
  induction es₁ generalizing c sh with
  | nil => simp [bioCoreAllStepped, bioCoreRunEnvs]
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreAllStepped, bioCoreRunEnvs]
    rcases stepCore cid c sh e with ⟨c', sh', st⟩
    cases st <;> simp [ih c' sh']

theorem BioExecPCs.trans {pcs₁ pcs₂ : List (BitVec 32)}
    {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    (h1 : BioExecPCs pcs₁ c₀ sh₀ c₁ sh₁) (h2 : BioExecPCs pcs₂ c₁ sh₁ c₂ sh₂) :
    BioExecPCs (pcs₁ ++ pcs₂) c₀ sh₀ c₂ sh₂ := by
  intro envs hlen
  have hsplit : envs = envs.take pcs₁.length ++ envs.drop pcs₁.length :=
    (List.take_append_drop pcs₁.length envs).symm
  have hl1 : (envs.take pcs₁.length).length = pcs₁.length := by
    rw [List.length_take]; simp only [List.length_append] at hlen; omega
  have hl2 : (envs.drop pcs₁.length).length = pcs₂.length := by
    rw [List.length_drop]; simp only [List.length_append] at hlen; omega
  obtain ⟨hr1, hp1, hs1⟩ := h1 _ hl1
  obtain ⟨hr2, hp2, hs2⟩ := h2 _ hl2
  rw [hsplit]
  refine ⟨?_, ?_, ?_⟩
  · have h := bioCoreRunEnvs_append 0 c₀ sh₀ (envs.take pcs₁.length) (envs.drop pcs₁.length)
    rw [hr1] at h; exact h.trans hr2
  · have h := bioCorePcTrace_append 0 c₀ sh₀ (envs.take pcs₁.length) (envs.drop pcs₁.length)
    rw [hr1] at h; dsimp only at h; rw [hp1, hp2] at h; exact h
  · have h := bioCoreAllStepped_append 0 c₀ sh₀ (envs.take pcs₁.length) (envs.drop pcs₁.length)
    rw [hr1] at h; dsimp only at h; rw [hs1, hs2] at h; exact h

/-- Lift `BioExecPCs` to inductive `BioCoreSteps 0 pcs.length`. -/
theorem BioExecPCs.toBioCoreSteps {pcs : List (BitVec 32)}
    {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    (h : BioExecPCs pcs c₀ sh₀ c₁ sh₁) :
    BioCoreSteps 0 pcs.length c₀ sh₀ c₁ sh₁ := by
  obtain ⟨hrun, _, hall⟩ := h (List.replicate pcs.length {}) (List.length_replicate)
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
  let envs : List BioCoreEnv := clks.map fun clk => { quantum := false, clkCount := clk }
  obtain ⟨hrun, _, _⟩ := h envs (by simp [envs, hlen])
  suffices ∀ (ks : List (BitVec 30)) (s : BioSystem),
      s.coreEnabled.get 0 = true →
      bioCoreRunEnvs 0 (s.cores.get 0) s.shared
        (ks.map fun clk => { quantum := false, clkCount := clk }) = (c₁, sh₁) →
      BioSystemSteps (ks.map fun clk => BioEvent.coreStep 0 clk) s
        { s with cores := s.cores.set 0 c₁, shared := sh₁ } by
    exact this clks sys hen (by rw [hc0, hsh0]; exact hrun)
  intro ks
  induction ks with
  | nil =>
    intro s _ hr
    simp only [List.map_nil, bioCoreRunEnvs, Prod.mk.injEq] at hr
    rcases hr with ⟨hc, hsh⟩
    have hsEq : { s with cores := s.cores.set 0 c₁, shared := sh₁ } = s := by
      cases s with
      | mk cs ce qe sh =>
        cases cs with
        | mk r0 r1 r2 r3 =>
          dsimp only [Vec4.get] at hc
          dsimp only at hsh
          subst hc; subst hsh; rfl
    rw [hsEq]; exact .nil s
  | cons clk rest ih =>
    intro s hen' hr
    simp only [List.map_cons, bioCoreRunEnvs] at hr
    rcases hst : stepCore 0 (s.cores.get 0) s.shared { quantum := false, clkCount := clk } with
      ⟨c', sh', st⟩
    rw [hst] at hr
    let s1 : BioSystem := { s with cores := s.cores.set 0 c', shared := sh' }
    have hstep1 : (stepSystem s (.coreStep 0 clk)).1 = s1 := by
      simp [stepSystem, hen', hst, s1]
    have hs1Eq : { s1 with cores := s1.cores.set 0 c₁, shared := sh₁ } =
        { s with cores := s.cores.set 0 c₁, shared := sh₁ } := by
      dsimp only [s1]; cases s with | mk cs ce qe sh => cases cs; rfl
    rw [← hs1Eq]
    exact .cons hstep1 (ih s1 hen' (by simpa [s1, Vec4.get_set_same] using hr))

/-! ## 3. Local-RAM Word Array Helpers & Limb Representations -/

/-- Read `n` consecutive little-endian 32-bit words from `im` starting at byte address `base`. -/
def readWords (im : Imem) (base : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => im.readWord (base.extractLsb' 2 10) :: readWords im (base + 4#32) n

theorem readWords_length (im : Imem) (base : BitVec 32) (n : Nat) :
    (readWords im base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => simp [readWords, ih]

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
  have ⟨h1, h2, _⟩ := h
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem bioReadWord32_of_local {sh : BioSharedState} {a : BitVec 32} (h : a.toNat < 0x1000) :
    bioReadWord32 0 sh a = (sh.imems.get 0).readWord (a.extractLsb' 2 10) := by
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]

theorem mergeWordMask_all (old v : BitVec 32) :
    mergeWordMask old v 0b1111#4 = v := by
  unfold mergeWordMask
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    show (0b1111#4 : BitVec 4).getLsbD 0 = true from rfl,
    show (0b1111#4 : BitVec 4).getLsbD 1 = true from rfl,
    show (0b1111#4 : BitVec 4).getLsbD 2 = true from rfl,
    show (0b1111#4 : BitVec 4).getLsbD 3 = true from rfl, ↓reduceIte]
  split
  · split
    · split
      · simp [show i < 8 by omega]
      · simp [show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · simp [show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
  · simp [show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

theorem bioWriteWord32_of_local (sh : BioSharedState) {a : BitVec 32}
    (h : a.toNat < 0x1000) (v : BitVec 32) :
    bioWriteWord32 0 sh a v =
      { sh with imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (a.extractLsb' 2 10) v) } := by
  unfold bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 sh.filter a h]
  simp only [WordMem.writeMasked, show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, mergeWordMask_all]

theorem readWords_writeWord_disj (im : Imem) (base : BitVec 32) (n : Nat)
    (widx : BitVec 10) (v : BitVec 32)
    (hdisj : ∀ k < n, widx ≠ (base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) :
    readWords (im.writeWord widx v) base n = readWords im base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : widx ≠ base.extractLsb' 2 10 := by
      have := hdisj 0 (Nat.zero_lt_succ k); simpa using this
    rw [WordMem.readWord_writeWord_ne im h0 v]
    congr 1
    refine ih (base + 4#32) fun j hj => ?_
    have := hdisj (j + 1) (Nat.succ_lt_succ hj)
    have hadd : base + 4#32 + BitVec.ofNat 32 (4 * j) = base + BitVec.ofNat 32 (4 * (j + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rwa [hadd]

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
    imemAgreeOutside im (im.writeWord idx v) lo hi := fun j hj =>
  WordMem.readWord_writeWord_ne im (fun heq => by subst heq; omega) v

theorem readWords_eq_of_agreeOutside {im₀ im₁ : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im₀ im₁ lo hi) {base : BitVec 32} {n : Nat}
    (hloc : base.toNat + 4 * n ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (hdisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWords im₁ base n = readWords im₀ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have hidx : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    rw [hag (base.extractLsb' 2 10) (by omega)]
    congr 1
    have hadd : (base + 4#32).toNat = base.toNat + 4 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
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
    have h1 : (base + 4#32).toNat = base.toNat + 4 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2 : base + 4#32 + BitVec.ofNat 32 (4 * k) = base + BitVec.ofNat 32 (4 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [← h2]
    exact ih (base + 4#32) (by omega)

theorem readWords_getElem (im : Imem) (base : BitVec 32) (n k : Nat)
    (hk : k < n) (h : base.toNat + 4 * n ≤ 0x1000) :
    (readWords im base n)[k]'(by rw [readWords_length]; exact hk) =
      im.readWord ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
  induction n generalizing base k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [readWords]
    | succ j =>
      simp only [readWords, List.getElem_cons_succ]
      have h1 : (base + 4#32).toNat = base.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 : base + 4#32 + BitVec.ofNat 32 (4 * j) = base + BitVec.ofNat 32 (4 * (j + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [← h2]
      exact ih (base + 4#32) j (by omega) (by omega)

theorem limbs32Val_append (xs ys : List (BitVec 32)) :
    limbs32Val (xs ++ ys) = limbs32Val xs + 2 ^ (32 * xs.length) * limbs32Val ys := by
  induction xs with
  | nil => simp [limbs32Val]
  | cons w ws ih =>
    simp only [List.cons_append, limbs32Val, List.length_cons, ih]
    rw [show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega, Nat.pow_add]
    grind

theorem limbs32Val_lt_pow (xs : List (BitVec 32)) :
    limbs32Val xs < 2 ^ (32 * xs.length) := by
  induction xs with
  | nil => decide
  | cons w ws ih =>
    simp only [limbs32Val, List.length_cons]
    have hw := w.isLt
    rw [show 32 * (ws.length + 1) = 32 + 32 * ws.length by omega, Nat.pow_add]
    have hmul : 2 ^ 32 * (limbs32Val ws + 1) ≤ 2 ^ 32 * 2 ^ (32 * ws.length) :=
      Nat.mul_le_mul_left _ ih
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
  cases r with
  | exec _ => rfl
  | haltTrap _ => simp [regionToHwChunks, BioTextRegion.toHalfwords]
  | inlinePool _ => simp [regionToHwChunks, BioTextRegion.toHalfwords]

/-- All small halfword chunks of `x25519_tput_1core_sg` (~35 chunks of `≤ 64` halfwords). -/
def x25519HwChunks : List (List (BitVec 16)) :=
  (x25519_tput_1core_sg.textRegions.map regionToHwChunks).flatten

private theorem x25519HwChunks_flatten : x25519HwChunks.flatten = x25519Halfwords := by
  unfold x25519HwChunks x25519Halfwords BioCryptoImage.textHalfwords regionsToHalfwords
  induction x25519_tput_1core_sg.textRegions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatten_append, regionToHwChunks_flatten, ih]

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
    by_cases hlt : idx < c.length
    · simp only [hlt, ↓reduceIte, List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hlt, ↓reduceIte]
      have hge : c.length ≤ idx := Nat.le_of_not_lt hlt
      have hrest : idx - c.length < rest.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at h; omega
      rw [chunksGetHw_eq_flatten rest (idx - c.length) hrest, List.getElem_append_right hge]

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
  unfold x25519HwAt
  have hlen : x25519HwChunks.flatten.length = 1928 := by
    rw [x25519HwChunks_flatten, x25519Halfwords_length]
  have h1 := chunksGetHw_eq_flatten x25519HwChunks idx (by omega)
  rw [h1]
  have hf := x25519HwChunks_flatten
  grind

private theorem bioHalfwordsToWords_getElem :
    ∀ (hws : List (BitVec 16)) (i : Nat) (h1 : 2 * i + 1 < hws.length),
      (bioHalfwordsToWords hws)[i]'(by rw [bioHalfwordsToWords_length]; omega) =
        hws[2 * i + 1]'h1 ++ hws[2 * i]'(by omega)
  | [], _, h1 => absurd h1 (Nat.not_lt_zero _)
  | [_], _, h1 => by simp at h1
  | lo :: hi :: rest, 0, _ => rfl
  | lo :: hi :: rest, i + 1, h1 => by
    simp only [bioHalfwordsToWords, List.getElem_cons_succ]
    have h1' : 2 * i + 1 < rest.length := by simp at h1; omega
    simpa [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega,
           show 2 * (i + 1) = (2 * i) + 2 by omega] using
      bioHalfwordsToWords_getElem rest i h1'

theorem x25519Loaded_readWord {sh : BioSharedState} (hload : x25519Loaded sh)
    {i : Nat} (hi : i < 964) :
    (sh.imems.get 0).readWord (BitVec.ofNat 10 i) =
      x25519HwAt (2 * i + 1) ++ x25519HwAt (2 * i) := by
  rw [hload i hi, x25519HwAt_eq (2 * i + 1) (by omega), x25519HwAt_eq (2 * i) (by omega)]
  exact bioHalfwordsToWords_getElem x25519Halfwords i (by rw [x25519Halfwords_length]; omega)

theorem bv32_even_and_not1 {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < 2 ^ 32) :
    BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h0 : (BitVec.ofNat 32 pc).getLsbD 0 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_zero,
        Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt hlt, heven]; rfl
    rw [h0]; rfl
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := k); omega)
      simp [this]
    rw [h1]; simp

private theorem extractLsb'_lo16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 0 16 = lo := by grind

private theorem extractLsb'_hi16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 16 16 = hi := by grind

theorem bioFetchHalf_x25519 {sh : BioSharedState} (hload : x25519Loaded sh)
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc < 3856) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32) = x25519HwAt (pc / 2) := by
  have hmask := bv32_even_and_not1 heven (by omega)
  have hlt1000 : (BitVec.ofNat 32 pc).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]; omega
  have hidx : (BitVec.ofNat 32 pc).extractLsb' 2 10 = BitVec.ofNat 10 (pc / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hb1 : (BitVec.ofNat 32 pc).getLsbD 1 = decide ((pc / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    by_cases hm : (pc / 2) % 2 = 1 <;> simp [hm]
  rw [hmask]; unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_of_local hlt1000, hidx, x25519Loaded_readWord hload (by omega), hb1]
  by_cases hm : (pc / 2) % 2 = 1
  · simp only [hm, decide_true, ↓reduceIte, extractLsb'_hi16,
      show 2 * (pc / 4) + 1 = pc / 2 by omega]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, extractLsb'_lo16,
      show 2 * (pc / 4) = pc / 2 by omega]

theorem bioFetchWord32_x25519 {sh : BioSharedState} (hload : x25519Loaded sh)
    {pc : Nat} (heven : pc % 2 = 0) (hlt : pc + 2 < 3856) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32) =
      x25519HwAt (pc / 2 + 1) ++ x25519HwAt (pc / 2) := by
  have hmask := bv32_even_and_not1 heven (by omega)
  have hadd2 : BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hmask2 := bv32_even_and_not1 (pc := pc + 2) (by omega) (by omega)
  have h1 := bioFetchHalf_x25519 hload heven (by omega)
  have h2 := bioFetchHalf_x25519 hload (pc := pc + 2) (by omega) hlt
  rw [hmask] at h1 ⊢; rw [hmask2] at h2
  rw [show (pc + 2) / 2 = pc / 2 + 1 by omega] at h2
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
  · rw [bioFetchWord32_x25519 hload heven hlt2]; rfl
  · unfold x25519DecodeAt bioDecode
    simp [beq_false_of_ne hcomp]

/-! ## 5. Basic 32-Bit Carry & Borrow Lemmas (`<= std3`) -/

theorem bv32_add_carry_eq (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1 else 0) = a.toNat + b.toNat := by
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  have ha := a.isLt; have hb := b.isLt
  split <;> omega

theorem bv32_add_carry_left_eq (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult a then 1 else 0) = a.toNat + b.toNat := by
  rw [BitVec.add_comm a b, Nat.add_comm a.toNat b.toNat]
  exact bv32_add_carry_eq b a

theorem bv32_sub_borrow_eq (a b : BitVec 32) :
    ((a - b).toNat : Int) - 2 ^ 32 * (if a.ult b then 1 else 0) =
      (a.toNat : Int) - (b.toNat : Int) := by
  simp only [BitVec.ult, BitVec.toNat_sub, decide_eq_true_eq]
  have ha := a.isLt; have hb := b.isLt
  split <;> omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
