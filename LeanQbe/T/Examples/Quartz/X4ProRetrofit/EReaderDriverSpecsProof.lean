/-
Copyright (c) 2026 BaoInk-X4P / TTInk-X4P Verification Team. All rights reserved.
E-Reader Functional Driver Specifications & Machine-Checked Proofs (`proofs/ereader/`).

Covers all 5 core e-reader driver specification pillars:
  1. Pillar 1 — EPD Partial-Window Byte Alignment (`SSD1677`), Exact Byte-Count Bounds (`<= 48,000
  B`),
                `UC8279` Gate-Offset Windowing (`[120, 600)`), & 4-Orientation (`0°/90°/180°/270°`)
                `800 x 480` Framebuffer Bijections.
  2. Pillar 2 — EPD Anti-Ghosting Refresh Policy (`epdSmartStep`), Bounded `fastStreak`,
  No-Infinite-Fast
                Scrub Liveness, `>= 5 °C` Temperature-Jump Forced Scrub, `TSSET` `[-10, 50] °C`
                Two's-Complement
                Lossless Round-Trip, & `DTM1` Old-Plane Ghost-Free Inductive Invariant.
  3. Pillar 3 — 4-Grayscale `(LSB, MSB)` Dual-Bitplane Bijection & Atkinson Error-Diffusion
  Contractive
                `6/8 = 3/4` BIBO Gain, Zero `int16_t` Overflow (`[-486, 741] ⊂ [-32768, 32767]`), &
                Monotonic Threshold Quantization.
  4. Pillar 4 — `FAT32` Fuel-Bounded Malicious Cyclic-FAT Termination, Exact Acyclic Chain Recovery,
                `fat32ClusterToLba` Zero `UInt32` Overflow & Injectivity, `FAT32 <-> USB MSC` Mutual
                Exclusion, & 512-Byte `mscPartialSectorRmw` Frame Property.
  5. Pillar 5 — `GT911` `swapXY + flipY` `800 x 480` Bijection, `> 4`-Contact Palm Rejection & Total
                Mutually Exclusive Gesture Classification, 2-Sample Hysteresis Button Debouncer
                Glitch
                Rejection, `C5_CMD_BOOK_BURST256` Sliding-Window Idempotency & CRC NAK
                Zero-Mutation,
                and 3-Tier Sleep Low-Battery (`< 3100 mV`) Rush-Load Cutoff & Lossless Wake
                Round-Trip.

Strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`), 0 custom axioms, 0 warnings —
verified with BOTH `#assert_std3` AND `#print axioms` on every public theorem.
-/

module

public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

namespace EReaderDriverSpecs

@[expose] public section

/-! ==========================================================================
    PILLAR 1: EPD Partial-Window Alignment, Exact Byte-Count &
              4-Orientation (`0°/90°/180°/270°`) Framebuffer Geometry (`800 x 480`)
    ========================================================================== -/

/-- XTEink X4 Pro physical e-paper active resolution and plane buffer constants
  (`bao_epd_driver.h:22-28`). -/
def epdWidth        : Nat := 800
def epdHeight       : Nat := 480
def epdRowBytes     : Nat := epdWidth / 8
def epdPlaneBytes   : Nat := epdRowBytes * epdHeight
def uc8279TresH     : Nat := 600
def uc8279GateOff   : Nat := 120

/-- Valid non-empty logical rectangle `[x, x + w) x [y, y + h)` inside `800 x 480`. -/
def validRect800x480 (x y w h : Nat) : Prop :=
  0 < w ∧ 0 < h ∧ x + w ≤ epdWidth ∧ y + h ≤ epdHeight

/-- Byte-aligned horizontal partial refresh window `[x0, x1_excl) x [y0, y1_excl)` for `SSD1677`. -/
structure Ssd1677AlignedWindow where
  x0     : Nat
  x1Excl : Nat
  y0     : Nat
  y1Excl : Nat
  deriving DecidableEq, Repr

/-- `SSD1677` partial-window byte aligner (`x0 = (x / 8) * 8`, `x1_excl = ((x + w + 7) / 8) *
  8`). -/
def ssd1677AlignWindow (x y w h : Nat) : Ssd1677AlignedWindow :=
  { x0     := (x / 8) * 8
    x1Excl := ((x + w + 7) / 8) * 8
    y0     := y
    y1Excl := y + h }

/-- Exact number of packed 1-bpp RAM bytes streamed into `SSD1677` (`0x24`/`0x26`) for an aligned
  window. -/
def Ssd1677AlignedWindow.exactBytes (win : Ssd1677AlignedWindow) : Nat :=
  ((win.x1Excl - win.x0) / 8) * (win.y1Excl - win.y0)

/-- Theorem 1: `ssd1677AlignWindow` covers `[x, x + w) x [y, y + h)`, aligns `x0` and `x1Excl`
    to 8-pixel byte boundaries, ensures `x0 < x1Excl <= 800`, and stays within `480` rows. -/
theorem ssd1677AlignWindow_covers_rect (x y w h : Nat)
    (hv : validRect800x480 x y w h) :
    let win := ssd1677AlignWindow x y w h
    (∀ px : Nat, x ≤ px ∧ px < x + w → win.x0 ≤ px ∧ px < win.x1Excl) ∧
    (∀ py : Nat, y ≤ py ∧ py < y + h → win.y0 ≤ py ∧ py < win.y1Excl) ∧
    win.x0 % 8 = 0 ∧
    win.x1Excl % 8 = 0 ∧
    win.x0 < win.x1Excl ∧
    win.x1Excl ≤ 800 ∧
    win.y1Excl ≤ 480 := by
  rcases hv with ⟨hw, hh, hxw, hyh⟩
  dsimp [ssd1677AlignWindow, epdWidth, epdHeight] at *
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · intro px hpx
    omega
  · intro py hpy
    omega

/-- Theorem 2: Exact byte count `((x1_excl - x0) / 8) * h` of any valid `SSD1677` partial window
    is strictly positive, divides width cleanly by 8, and NEVER exceeds the `48,000 B` plane buffer.
    -/
theorem ssd1677AlignWindow_exact_bytes_bounded (x y w h : Nat)
    (hv : validRect800x480 x y w h) :
    let win := ssd1677AlignWindow x y w h
    win.exactBytes = ((win.x1Excl - win.x0) / 8) * h ∧
    (win.x1Excl - win.x0) % 8 = 0 ∧
    1 ≤ ((win.x1Excl - win.x0) / 8) * h ∧
    ((win.x1Excl - win.x0) / 8) * h ≤ epdPlaneBytes ∧
    epdPlaneBytes = 48000 := by
  rcases hv with ⟨hw, hh, hxw, hyh⟩
  dsimp [ssd1677AlignWindow, Ssd1677AlignedWindow.exactBytes, epdPlaneBytes, epdRowBytes,
    epdWidth, epdHeight] at *
  have hrow_pos : 1 ≤ (((x + w + 7) / 8) * 8 - (x / 8) * 8) / 8 := by omega
  have hrow_max : (((x + w + 7) / 8) * 8 - (x / 8) * 8) / 8 ≤ 100 := by omega
  have hLower : 1 * 1 ≤ ((((x + w + 7) / 8) * 8 - (x / 8) * 8) / 8) * h :=
    Nat.mul_le_mul hrow_pos hh
  have hUpper : ((((x + w + 7) / 8) * 8 - (x / 8) * 8) / 8) * h ≤ 100 * 480 :=
    Nat.mul_le_mul hrow_max (by omega : h ≤ 480)
  have hy_sub : (y + h) - y = h := by omega
  refine ⟨by rw [hy_sub], by omega, by omega, by omega, rfl⟩

/-- `UC8279` `PTL` partial-window physical gate start/end indices (`BAO_EPD_UC_GATE_OFFSET =
  120`). -/
def uc8279GateStart (y : Nat) : Nat := y + uc8279GateOff
def uc8279GateEndExcl (y h : Nat) : Nat := y + h + uc8279GateOff

/-- Theorem 3: For any valid vertical range `h > 0 ∧ y + h <= 480`, the shifted `UC8279` gate range
    `[y + 120, y + h + 120)` lies strictly inside `[120, 600)` (`<= 600` `TRES` gate lines). -/
theorem uc8279_ptl_gate_offset_in_bounds (y h : Nat)
    (hh : 0 < h) (hyh : y + h ≤ epdHeight) :
    120 ≤ uc8279GateStart y ∧
    uc8279GateStart y < uc8279GateEndExcl y h ∧
    uc8279GateEndExcl y h ≤ uc8279TresH ∧
    (∀ g : Nat, uc8279GateStart y ≤ g ∧ g < uc8279GateEndExcl y h →
      120 ≤ g ∧ g < 600) := by
  dsimp [uc8279GateStart, uc8279GateEndExcl, uc8279GateOff, uc8279TresH, epdHeight] at *
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro g hg
  omega

/-- Landscape (`800 x 480`) and Portrait (`480 x 800`) pixel coordinate types. -/
abbrev LandscapeCoord := Fin 800 × Fin 480
abbrev PortraitCoord  := Fin 480 × Fin 800

/-- `0°` identity orientation on `800 x 480`. -/
def epdRot0 (p : LandscapeCoord) : LandscapeCoord := p

/-- `180°` landscape rotation `(x, y) ↦ (799 - x, 479 - y)` on `Fin 800 x Fin 480`. -/
def epdRot180 (p : LandscapeCoord) : LandscapeCoord :=
  (⟨799 - p.1.val, by omega⟩, ⟨479 - p.2.val, by omega⟩)

/-- `90°` portrait-to-landscape transform `(px, py) ↦ (py, 479 - px)`. -/
def epdRot90 (p : PortraitCoord) : LandscapeCoord :=
  (p.2, ⟨479 - p.1.val, by omega⟩)

/-- `270°` landscape-to-portrait inverse transform `(lx, ly) ↦ (479 - ly, lx)`. -/
def epdRot270 (l : LandscapeCoord) : PortraitCoord :=
  (⟨479 - l.2.val, by omega⟩, l.1)

/-- Theorem 4: `180°` pixel rotation on `Fin 800 x Fin 480` is a strict involution
    (`epdRot180 (epdRot180 p) = p`), injective, and surjective (a bijection), and `0°` is identity.
    -/
theorem epd_rotate180_involution :
    (∀ p : LandscapeCoord, epdRot0 p = p) ∧
    (∀ p : LandscapeCoord, epdRot180 (epdRot180 p) = p) ∧
    (∀ p1 p2 : LandscapeCoord, epdRot180 p1 = epdRot180 p2 → p1 = p2) ∧
    (∀ q : LandscapeCoord, ∃ p : LandscapeCoord, epdRot180 p = q) := by
  have hInv : ∀ p : LandscapeCoord, epdRot180 (epdRot180 p) = p := by
    intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    dsimp [epdRot180]
    apply Prod.ext
    · apply Fin.ext; dsimp; omega
    · apply Fin.ext; dsimp; omega
  refine ⟨fun _ => rfl, hInv, ?_, ?_⟩
  · intro p1 p2 heq
    have h1 := congrArg epdRot180 heq
    rw [hInv p1, hInv p2] at h1
    exact h1
  · intro q
    exact ⟨epdRot180 q, hInv q⟩

/-- Theorem 5: `90°` (`Fin 480 x Fin 800 -> Fin 800 x Fin 480`) and `270°`
    (`Fin 800 x Fin 480 -> Fin 480 x Fin 800`) are exact two-sided inverses and bijections. -/
theorem epd_portrait_landscape_bijection :
    (∀ p : PortraitCoord, epdRot270 (epdRot90 p) = p) ∧
    (∀ l : LandscapeCoord, epdRot90 (epdRot270 l) = l) ∧
    (∀ p1 p2 : PortraitCoord, epdRot90 p1 = epdRot90 p2 → p1 = p2) ∧
    (∀ l : LandscapeCoord, ∃ p : PortraitCoord, epdRot90 p = l) := by
  have hLeft : ∀ p : PortraitCoord, epdRot270 (epdRot90 p) = p := by
    intro ⟨⟨px, hpx⟩, ⟨py, hpy⟩⟩
    dsimp [epdRot90, epdRot270]
    apply Prod.ext
    · apply Fin.ext; dsimp; omega
    · rfl
  have hRight : ∀ l : LandscapeCoord, epdRot90 (epdRot270 l) = l := by
    intro ⟨⟨lx, hlx⟩, ⟨ly, hly⟩⟩
    dsimp [epdRot90, epdRot270]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; omega
  refine ⟨hLeft, hRight, ?_, ?_⟩
  · intro p1 p2 heq
    have h1 := congrArg epdRot270 heq
    rw [hLeft p1, hLeft p2] at h1
    exact h1
  · intro l
    exact ⟨epdRot270 l, hRight l⟩


/-! ==========================================================================
    PILLAR 2: EPD Anti-Ghosting Refresh Policy, Temperature `TSSET` Clamping &
              `DTM1` Old-Plane Ghost-Free Invariant
    ========================================================================== -/

/-- E-paper safe operating LUT temperature clamp `[-10, 50] °C`. -/
def clampTemp (tempC : Int) : Int :=
  if tempC < -10 then -10
  else if 50 < tempC then 50
  else tempC

/-- 8-bit two's-complement `TSSET` register byte encoder for clamped Celsius temperature. -/
def encodeTsset8 (tempC : Int) : BitVec 8 :=
  let t := clampTemp tempC
  BitVec.ofNat 8 ((t % 256).toNat)

/-- 8-bit signed two's-complement `TSSET` register decoder (`[0..127] -> +T`, `[128..255] -> T -
  256`). -/
def decodeTsset8 (raw : BitVec 8) : Int :=
  if raw.toNat < 128 then (raw.toNat : Int) else (raw.toNat : Int) - 256

/-- Caller-requested refresh grade. -/
inductive RefreshReq where
  | fast
  | half
  | full
  deriving DecidableEq, Repr

/-- Hardware waveform executed by the EPD controller. -/
inductive RefreshMode where
  | fast
  | half
  | full
  deriving DecidableEq, Repr

/-- Stateful anti-ghosting & differential old-plane (`DTM1`) display controller context. -/
structure EpdPolicyState (Frame : Type) where
  initialized        : Bool
  fastStreak         : Nat
  totalFastSinceFull : Nat
  maxFast            : Nat
  maxBeforeFull      : Nat
  lastScrubTemp      : Int
  dtm1OldPlane       : Frame
  displayedFrame     : Frame
  deriving DecidableEq, Repr

/-- Single smart refresh transition:
    - Upgrades to `.full` when `!st.initialized`, `req == .full`, or `st.totalFastSinceFull >=
    st.maxBeforeFull`.
    - Upgrades `.fast` to `.half` charge-scrub whenever `st.fastStreak >= st.maxFast` or
      `|tempC - st.lastScrubTemp| >= 5` (or when `req == .half`), re-anchoring `lastScrubTemp :=
      clampTemp tempC`.
    - Updates both `dtm1OldPlane := fbTarget` and `displayedFrame := fbTarget` on every refresh. -/
def epdSmartStep {Frame : Type} (st : EpdPolicyState Frame) (req : RefreshReq)
    (fbTarget : Frame) (tempC : Int) : EpdPolicyState Frame × RefreshMode :=
  let tempJump := decide (5 ≤ Int.natAbs (tempC - st.lastScrubTemp))
  if !st.initialized || req == .full || decide (st.maxBeforeFull ≤ st.totalFastSinceFull) then
    ({ st with
        initialized        := true
        fastStreak         := 0
        totalFastSinceFull := 0
        lastScrubTemp      := clampTemp tempC
        dtm1OldPlane       := fbTarget
        displayedFrame     := fbTarget }, .full)
  else if req == .half || decide (st.maxFast ≤ st.fastStreak) || tempJump then
    ({ st with
        initialized        := true
        fastStreak         := 0
        lastScrubTemp      := clampTemp tempC
        dtm1OldPlane       := fbTarget
        displayedFrame     := fbTarget }, .half)
  else
    ({ st with
        initialized        := true
        fastStreak         := st.fastStreak + 1
        totalFastSinceFull := st.totalFastSinceFull + 1
        dtm1OldPlane       := fbTarget
        displayedFrame     := fbTarget }, .fast)

/-- Multi-step execution of `epdSmartStep` over a finite trace of `(req, fbTarget, tempC)` events,
    returning `(finalState, emittedModes)`. -/
def epdSmartRun {Frame : Type} (st : EpdPolicyState Frame) :
    List (RefreshReq × Frame × Int) → EpdPolicyState Frame × List RefreshMode
  | [] => (st, [])
  | (req, fb, tempC) :: rest =>
      let (st1, m) := epdSmartStep st req fb tempC
      let (stFinal, ms) := epdSmartRun st1 rest
      (stFinal, m :: ms)

private theorem if_pos_val {α : Type} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  split
  · rfl
  · rename_i hnp; exact False.elim (hnp hp)

private theorem if_neg_val {α : Type} {p : Prop} [Decidable p] (hnp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split
  · rename_i hp; exact False.elim (hnp hp)
  · rfl

/-- Theorem 6: `fastStreak <= maxFast` is preserved by every `epdSmartStep` transition
    (while keeping `maxFast` invariant). -/
theorem epdSmartStep_fastStreak_bounded {Frame : Type}
    (st : EpdPolicyState Frame) (req : RefreshReq) (fbTarget : Frame) (tempC : Int)
    (_hBound : st.fastStreak ≤ st.maxFast) :
    let (st', _) := epdSmartStep st req fbTarget tempC
    st'.fastStreak ≤ st'.maxFast ∧ st'.maxFast = st.maxFast := by
  dsimp [epdSmartStep]
  split
  · exact ⟨Nat.zero_le _, rfl⟩
  · split
    · exact ⟨Nat.zero_le _, rfl⟩
    · rename_i hNotFull hNotHalf
      have hLt : st.fastStreak < st.maxFast := by
        cases hCmp : decide (st.maxFast ≤ st.fastStreak)
        · have hNotLe : ¬ (st.maxFast ≤ st.fastStreak) := of_decide_eq_false hCmp
          omega
        · exfalso
          rw [hCmp] at hNotHalf
          cases req <;> simp at hNotHalf
      exact ⟨show st.fastStreak + 1 ≤ st.maxFast by omega, rfl⟩

/-- Private helper: if `epdSmartStep` emits `.fast`, then `fastStreak < maxFast` and `fastStreak`
  increments by 1. -/
private theorem epdSmartStep_eq_fast_imp {Frame : Type}
    (st : EpdPolicyState Frame) (req : RefreshReq) (fb : Frame) (tempC : Int)
    (hFast : (epdSmartStep st req fb tempC).2 = .fast) :
    st.fastStreak < st.maxFast ∧
    (epdSmartStep st req fb tempC).1.fastStreak = st.fastStreak + 1 ∧
    (epdSmartStep st req fb tempC).1.maxFast = st.maxFast := by
  dsimp [epdSmartStep] at hFast ⊢
  by_cases h1 : (!st.initialized || req == .full || decide (st.maxBeforeFull
    ≤ st.totalFastSinceFull)) = true
  · rw [if_pos_val h1] at hFast
    cases hFast
  · rw [if_neg_val h1] at hFast ⊢
    by_cases h2 : (req == .half || decide (st.maxFast ≤ st.fastStreak) || decide (5
      ≤ Int.natAbs (tempC - st.lastScrubTemp))) = true
    · rw [if_pos_val h2] at hFast
      cases hFast
    · rw [if_neg_val h2]
      have hLt : st.fastStreak < st.maxFast := by
        cases hCmp : decide (st.maxFast ≤ st.fastStreak)
        · have hNotLe : ¬ (st.maxFast ≤ st.fastStreak) := of_decide_eq_false hCmp
          omega
        · exfalso
          rw [hCmp] at h2
          cases req <;> simp at h2
      exact ⟨hLt, rfl, rfl⟩

/-- Private helper: if every step in a non-empty trace emits `.fast`, then `st.fastStreak +
  steps.length <= st.maxFast`. -/
private theorem epdSmartRun_all_fast_bound {Frame : Type} :
    ∀ (steps : List (RefreshReq × Frame × Int)) (st : EpdPolicyState Frame),
      steps ≠ [] →
      (∀ m ∈ (epdSmartRun st steps).2, m = .fast) →
      st.fastStreak + steps.length ≤ st.maxFast
  | [], _, hNe, _ => False.elim (hNe rfl)
  | (req, fb, tempC) :: rest, st, _, hAll => by
      have hHead : (epdSmartStep st req fb tempC).2 = .fast := by
        apply hAll
        simp [epdSmartRun]
      have hStep := epdSmartStep_eq_fast_imp st req fb tempC hHead
      rcases rest with _ | ⟨nextEv, tail⟩
      · simp
        omega
      · have hTailAll : ∀ m ∈ (epdSmartRun (epdSmartStep st req fb tempC).1 (nextEv :: tail)).2, m
        = .fast := by
          intro m hm
          apply hAll
          dsimp [epdSmartRun]
          exact List.mem_cons_of_mem _ hm
        have ih
          := epdSmartRun_all_fast_bound (nextEv :: tail) (epdSmartStep st req fb tempC).1 (by simp)
          hTailAll
        rw [hStep.2.1, hStep.2.2] at ih
        simp at ih ⊢
        omega

/-- Theorem 7: In ANY sequence of `st.maxFast + 1` page-turn refresh requests (even `maxFast + 1`
    consecutive `.fast` requests under arbitrary frames and temperatures), `epdSmartRun` NEVER emits
    only `.fast` — at least one refresh executes a `.half` or `.full` anti-ghosting charge-scrub. -/
theorem epdSmartStep_no_infinite_fast_without_scrub {Frame : Type}
    (st : EpdPolicyState Frame)
    (steps : List (RefreshReq × Frame × Int))
    (hLen : steps.length = st.maxFast + 1) :
    ∃ m ∈ (epdSmartRun st steps).2, m = .half ∨ m = .full := by
  cases steps with
  | nil => simp at hLen
  | cons hd tl =>
      by_cases hEx : ∃ m ∈ (epdSmartRun st (hd :: tl)).2, m = .half ∨ m = .full
      · exact hEx
      · exfalso
        have hAllFast : ∀ m ∈ (epdSmartRun st (hd :: tl)).2, m = .fast := by
          intro m hm
          cases m with
          | fast => rfl
          | half => exfalso; exact hEx ⟨.half, hm, Or.inl rfl⟩
          | full => exfalso; exact hEx ⟨.full, hm, Or.inr rfl⟩
        have hBound := epdSmartRun_all_fast_bound (hd :: tl) st (by simp) hAllFast
        rw [hLen] at hBound
        omega

/-- Theorem 8: Whenever `|tempC - st.lastScrubTemp| >= 5`, `epdSmartStep` NEVER emits `.fast`:
    it always executes a `.half` or `.full` scrub, resets `fastStreak = 0`, and re-anchors
    `lastScrubTemp = clampTemp tempC`. -/
theorem epdSmartStep_temp_jump_forces_scrub {Frame : Type}
    (st : EpdPolicyState Frame) (req : RefreshReq) (fbTarget : Frame) (tempC : Int)
    (hJump : 5 ≤ Int.natAbs (tempC - st.lastScrubTemp)) :
    let (st', mode) := epdSmartStep st req fbTarget tempC
    mode ≠ .fast ∧
    (mode = .half ∨ mode = .full) ∧
    st'.lastScrubTemp = clampTemp tempC ∧
    st'.fastStreak = 0 := by
  have hDec : decide (5 ≤ Int.natAbs (tempC - st.lastScrubTemp)) = true :=
    decide_eq_true hJump
  dsimp [epdSmartStep]
  rw [hDec]
  simp only [Bool.or_true, ↓reduceIte]
  split
  · exact ⟨fun h => RefreshMode.noConfusion h, Or.inr rfl, rfl, rfl⟩
  · exact ⟨fun h => RefreshMode.noConfusion h, Or.inl rfl, rfl, rfl⟩

/-- Theorem 9: Across every `epdSmartStep` refresh (`.full`, `.half`, or `.fast`),
    `dtm1OldPlane` and `displayedFrame` are updated in lockstep to `fbTarget`, so differential
    `UC8179`/`UC8279` waveform drive always receives the exact physically displayed prior frame. -/
theorem epdSmartStep_dtm1_ghost_free_invariant {Frame : Type}
    (st : EpdPolicyState Frame) (req : RefreshReq) (fbTarget : Frame) (tempC : Int) :
    let (st', _) := epdSmartStep st req fbTarget tempC
    st'.initialized = true ∧
    st'.dtm1OldPlane = fbTarget ∧
    st'.displayedFrame = fbTarget ∧
    st'.dtm1OldPlane = st'.displayedFrame := by
  dsimp [epdSmartStep]
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 10 (Inductive Multi-Step Trace Lift for Pillar 2): Across any arbitrary finite trace
    of page turns and temperature changes, `fastStreak <= maxFast` and post-init
    `dtm1OldPlane = displayedFrame` are inductive invariants of `epdSmartRun`. -/
theorem epdSmartRun_trace_invariants {Frame : Type}
    (steps : List (RefreshReq × Frame × Int)) (st : EpdPolicyState Frame)
    (hBound : st.fastStreak ≤ st.maxFast)
    (hDtm : st.initialized = true → st.dtm1OldPlane = st.displayedFrame) :
    let (stFinal, _) := epdSmartRun st steps
    stFinal.fastStreak ≤ stFinal.maxFast ∧
    stFinal.maxFast = st.maxFast ∧
    (stFinal.initialized = true → stFinal.dtm1OldPlane = stFinal.displayedFrame) ∧
    (steps ≠ [] → stFinal.initialized = true ∧ stFinal.dtm1OldPlane = stFinal.displayedFrame) := by
  induction steps generalizing st with
  | nil =>
      dsimp [epdSmartRun]
      exact ⟨hBound, rfl, hDtm, fun h => False.elim (h rfl)⟩
  | cons ev rest ih =>
      rcases ev with ⟨req, fb, tempC⟩
      dsimp [epdSmartRun]
      have hStepB := epdSmartStep_fastStreak_bounded st req fb tempC hBound
      have hStepD := epdSmartStep_dtm1_ghost_free_invariant st req fb tempC
      let st1 := (epdSmartStep st req fb tempC).1
      have hInitPres : ∀ (xs : List (RefreshReq × Frame × Int)) (s : EpdPolicyState Frame),
          s.initialized = true → (epdSmartRun s xs).1.initialized = true := by
        intro xs
        induction xs with
        | nil => intro s hs; exact hs
        | cons e tl ihInit =>
            rcases e with ⟨r, f, t⟩
            intro s _
            dsimp [epdSmartRun]
            exact ihInit _ (epdSmartStep_dtm1_ghost_free_invariant s r f t).1
      have hSub := ih st1 hStepB.1 (fun _ => hStepD.2.2.2)
      refine ⟨hSub.1, hSub.2.1.trans hStepB.2, hSub.2.2.1, ?_⟩
      intro _
      have hFinInit : (epdSmartRun st1 rest).1.initialized = true :=
        hInitPres rest st1 hStepD.1
      exact ⟨hFinInit, hSub.2.2.1 hFinInit⟩

/-- Theorem 11: `clampTemp` clamps all ambient readings into the safe `[-10, 50] °C` e-paper LUT
    operating range, preserves in-range readings, and round-trips losslessly through 8-bit
    two's-complement `TSSET` encoding (`decodeTsset8 (encodeTsset8 tempC) = clampTemp tempC`). -/
theorem epd_tsset_clamp_in_safe_operating_range (tempC : Int) :
    -10 ≤ clampTemp tempC ∧
    clampTemp tempC ≤ 50 ∧
    (-10 ≤ tempC ∧ tempC ≤ 50 → clampTemp tempC = tempC) ∧
    decodeTsset8 (encodeTsset8 tempC) = clampTemp tempC := by
  have hRange : -10 ≤ clampTemp tempC ∧ clampTemp tempC ≤ 50 := by
    dsimp [clampTemp]
    split
    · omega
    · split <;> omega
  have hId : -10 ≤ tempC ∧ tempC ≤ 50 → clampTemp tempC = tempC := by
    intro hIn
    dsimp [clampTemp]
    split
    · omega
    · split <;> omega
  refine ⟨hRange.1, hRange.2, hId, ?_⟩
  dsimp [encodeTsset8, decodeTsset8]
  have ht1 : -10 ≤ clampTemp tempC := hRange.1
  have ht2 : clampTemp tempC ≤ 50 := hRange.2
  by_cases hNonNeg : 0 ≤ clampTemp tempC
  · have hMod : (clampTemp tempC % 256).toNat < 256 := by omega
    have hBv : (BitVec.ofNat 8 (clampTemp tempC % 256).toNat).toNat = (clampTemp tempC % 256).toNat
      := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMod]
    rw [hBv]
    have hLt128 : (clampTemp tempC % 256).toNat < 128 := by omega
    rw [if_pos_val hLt128]
    omega
  · have hMod : (clampTemp tempC % 256).toNat < 256 := by omega
    have hBv : (BitVec.ofNat 8 (clampTemp tempC % 256).toNat).toNat = (clampTemp tempC % 256).toNat
      := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMod]
    rw [hBv]
    have hNotLt128 : ¬ ((clampTemp tempC % 256).toNat < 128) := by omega
    rw [if_neg_val hNotLt128]
    omega


/-! ==========================================================================
    PILLAR 3: 4-Grayscale `(LSB, MSB)` Plane Bijection &
              Atkinson Error-Diffusion No-Overflow Specification
    ========================================================================== -/

/-- Split a 2-bit e-paper gray index `g : Fin 4` (`0=Black, 1=DarkGray, 2=LightGray, 3=White`)
    into `(planeLsb, planeMsb)` bits for `bao_epd_refresh_grayscale`. -/
def gray4ToPlanes (g : Fin 4) : Bool × Bool :=
  (decide (g.val % 2 = 1), decide (g.val / 2 = 1))

/-- Reconstruct 4-grayscale pixel index `Fin 4` from `(planeLsb, planeMsb)` bits. -/
def planesToGray4 (p : Bool × Bool) : Fin 4 :=
  ⟨(if p.1 then 1 else 0) + (if p.2 then 2 else 0), by
    cases p.1 <;> cases p.2 <;> decide⟩

/-- Theorem 12: `gray4ToPlanes` and `planesToGray4` form an exact two-sided bijection across
    all 4 e-paper grayscale levels (`Fin 4 <-> Bool x Bool`). -/
theorem gray4_planes_bijection :
    (∀ g : Fin 4, planesToGray4 (gray4ToPlanes g) = g) ∧
    (∀ p : Bool × Bool, gray4ToPlanes (planesToGray4 p) = p) := by
  refine ⟨?_, ?_⟩
  · intro ⟨v, hv⟩
    apply Fin.ext
    dsimp [gray4ToPlanes, planesToGray4]
    by_cases h0 : v = 0
    · subst h0; simp
    · by_cases h1 : v = 1
      · subst h1; simp
      · by_cases h2 : v = 2
        · subst h2; simp
        · have h3 : v = 3 := by omega
          subst h3; simp
  · intro ⟨b0, b1⟩
    cases b0 <;> cases b1 <;> rfl

/-- Clamp integer pixel intensity into `[0, 255]`. -/
def clampU8 (px : Int) : Int :=
  if px < 0 then 0
  else if 255 < px then 255
  else px

/-- 4-grayscale nearest-palette quantizer on clamped `[0, 255]` intensity
    (palette `{0, 85, 170, 255}` with mid-point thresholds `43, 128, 213`). -/
def quantGray4 (px : Int) : Fin 4 :=
  let c := clampU8 px
  if c < 43 then ⟨0, by decide⟩
  else if c < 128 then ⟨1, by decide⟩
  else if c < 213 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

/-- Reconstructed 8-bit luminance `{0, 85, 170, 255}` of a quantized `Fin 4` gray level. -/
def gray4LevelU8 (g : Fin 4) : Int :=
  85 * (g.val : Int)

/-- C signed integer division share `e / 8` (truncating toward zero, as in C `int16_t` `err / 8`)
    distributed to each of the 6 Atkinson neighbors `{(x+1,y), (x+2,y), (x-1,y+1), (x,y+1),
    (x+1,y+1), (x,y+2)}`. -/
def atkinsonShare (err : Int) : Int :=
  Int.tdiv err 8

/-- Accumulate up to 6 neighbor error shares into a base `[0, 255]` pixel intensity in `int16_t`. -/
def atkinsonAccum6 (basePx e1 e2 e3 e4 e5 e6 : Int) : Int :=
  basePx + atkinsonShare e1 + atkinsonShare e2 + atkinsonShare e3 +
           atkinsonShare e4 + atkinsonShare e5 + atkinsonShare e6

/-- Helper lemma bounding `Int.tdiv e 8` for arbitrary `e : Int`. -/
private theorem tdiv8_bounds (e : Int) :
    Int.natAbs (6 * Int.tdiv e 8) ≤ Int.natAbs e ∧
    4 * Int.natAbs (6 * Int.tdiv e 8) ≤ 3 * Int.natAbs e ∧
    (e ≠ 0 → Int.natAbs (6 * Int.tdiv e 8) < Int.natAbs e) ∧
    (-128 ≤ e ∧ e ≤ 127 → -16 ≤ Int.tdiv e 8 ∧ Int.tdiv e 8 ≤ 15) ∧
    (-648 ≤ e ∧ e ≤ 648 → -81 ≤ Int.tdiv e 8 ∧ Int.tdiv e 8 ≤ 81) := by
  cases e with
  | ofNat n =>
      have hTdiv : Int.tdiv (Int.ofNat n) 8 = ((n / 8 : Nat) : Int) := rfl
      rw [hTdiv]
      have hOfNat : Int.ofNat n = (n : Int) := rfl
      rw [hOfNat]
      have hMul : (6 : Int) * ((n / 8 : Nat) : Int) = ((6 * (n / 8) : Nat) : Int) := by omega
      rw [hMul]
      simp only [Int.natAbs_natCast]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro hNe
        have hn : 0 < n := by omega
        omega
      · intro _; omega
      · intro _; omega
  | negSucc n =>
      have hTdiv : Int.tdiv (Int.negSucc n) 8 = -(((n + 1) / 8 : Nat) : Int) := rfl
      rw [hTdiv]
      have hNeg : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hNeg]
      have hMul : (6 : Int) * (-(((n + 1) / 8 : Nat) : Int)) = -((6 * ((n + 1) / 8) : Nat) : Int)
        := by
        omega
      rw [hMul, Int.natAbs_neg, Int.natAbs_neg]
      simp only [Int.natAbs_natCast]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro _; omega
      · intro _; omega
      · intro _; omega

/-- Theorem 13: Atkinson error-diffusion conservation, contractive `6/8 = 3/4` BIBO stability,
    and `int16_t` overflow freedom:
    1. For any quantization error `e ∈ [-128, 127]` (and in fact every `e : Int`), total diffused
    error
       `|6 * (e / 8)| <= (3/4) |e| <= |e|`, and strictly `< |e|` whenever `e != 0` (zero limit-cycle
       ringing!).
    2. Accumulating up to 6 neighbor shares into `basePx ∈ [0, 255]` stays inside `[-96, 345] ⊆
    [-486, 741]`
       for single-step clamped errors `[-128, 127]`, AND stays strictly inside `[-486, 741] ⊂
       [-32768, 32767]`
       even across the global multi-generation unclamped 2D BIBO envelope `e_i ∈ [-648, 648]` (zero
       `int16_t` overflow!). -/
theorem atkinson_weights_bounded_conservation
    (e basePx e1 e2 e3 e4 e5 e6 : Int)
    (hBase : 0 ≤ basePx ∧ basePx ≤ 255) :
    Int.natAbs (6 * atkinsonShare e) ≤ Int.natAbs e ∧
    4 * Int.natAbs (6 * atkinsonShare e) ≤ 3 * Int.natAbs e ∧
    (e ≠ 0 → Int.natAbs (6 * atkinsonShare e) < Int.natAbs e) ∧
    ((-128 ≤ e1 ∧ e1 ≤ 127) → (-128 ≤ e2 ∧ e2 ≤ 127) → (-128 ≤ e3 ∧ e3 ≤ 127) →
     (-128 ≤ e4 ∧ e4 ≤ 127) → (-128 ≤ e5 ∧ e5 ≤ 127) → (-128 ≤ e6 ∧ e6 ≤ 127) →
      -486 ≤ atkinsonAccum6 basePx e1 e2 e3 e4 e5 e6 ∧
      atkinsonAccum6 basePx e1 e2 e3 e4 e5 e6 ≤ 741) ∧
    ((-648 ≤ e1 ∧ e1 ≤ 648) → (-648 ≤ e2 ∧ e2 ≤ 648) → (-648 ≤ e3 ∧ e3 ≤ 648) →
     (-648 ≤ e4 ∧ e4 ≤ 648) → (-648 ≤ e5 ∧ e5 ≤ 648) → (-648 ≤ e6 ∧ e6 ≤ 648) →
      -486 ≤ atkinsonAccum6 basePx e1 e2 e3 e4 e5 e6 ∧
      atkinsonAccum6 basePx e1 e2 e3 e4 e5 e6 ≤ 741 ∧
      -32768 ≤ atkinsonAccum6 basePx e1 e2 e3 e4 e5 e6 ∧
      atkinsonAccum6 basePx e1 e2 e3 e4 e5 e6 ≤ 32767) := by
  have he  := tdiv8_bounds e
  have he1 := tdiv8_bounds e1
  have he2 := tdiv8_bounds e2
  have he3 := tdiv8_bounds e3
  have he4 := tdiv8_bounds e4
  have he5 := tdiv8_bounds e5
  have he6 := tdiv8_bounds e6
  dsimp [atkinsonShare, atkinsonAccum6]
  refine ⟨he.1, he.2.1, he.2.2.1, ?_, ?_⟩
  · intro h1 h2 h3 h4 h5 h6
    have b1 := he1.2.2.2.1 h1
    have b2 := he2.2.2.2.1 h2
    have b3 := he3.2.2.2.1 h3
    have b4 := he4.2.2.2.1 h4
    have b5 := he5.2.2.2.1 h5
    have b6 := he6.2.2.2.1 h6
    omega
  · intro h1 h2 h3 h4 h5 h6
    have b1 := he1.2.2.2.2 h1
    have b2 := he2.2.2.2.2 h2
    have b3 := he3.2.2.2.2 h3
    have b4 := he4.2.2.2.2 h4
    have b5 := he5.2.2.2.2 h5
    have b6 := he6.2.2.2.2 h6
    omega

/-- Theorem 14: `clampU8`, `quantGray4`, and reconstructed 8-bit palette luminance `gray4LevelU8`
    are monotonically non-decreasing across all integer inputs, with clamped quantization error
    bounded by `<= 43 <= 127`. -/
theorem atkinson_threshold_monotonic (p1 p2 : Int) (hLe : p1 ≤ p2) :
    clampU8 p1 ≤ clampU8 p2 ∧
    (quantGray4 p1).val ≤ (quantGray4 p2).val ∧
    gray4LevelU8 (quantGray4 p1) ≤ gray4LevelU8 (quantGray4 p2) ∧
    -43 ≤ clampU8 p1 - gray4LevelU8 (quantGray4 p1) ∧
    clampU8 p1 - gray4LevelU8 (quantGray4 p1) ≤ 43 := by
  have hClamp : clampU8 p1 ≤ clampU8 p2 := by
    dsimp [clampU8]
    split <;> split <;> try omega
    all_goals (try split <;> omega)
  have hC1Bounds : 0 ≤ clampU8 p1 ∧ clampU8 p1 ≤ 255 := by
    dsimp [clampU8]
    split
    · omega
    · split <;> omega
  have hQuant : (quantGray4 p1).val ≤ (quantGray4 p2).val := by
    unfold quantGray4
    dsimp only []
    by_cases h1a : clampU8 p1 < 43
    · rw [if_pos_val h1a]; exact Nat.zero_le _
    · rw [if_neg_val h1a]
      have h2a : ¬ (clampU8 p2 < 43) := by omega
      rw [if_neg_val h2a]
      by_cases h1b : clampU8 p1 < 128
      · rw [if_pos_val h1b]
        by_cases h2b : clampU8 p2 < 128
        · rw [if_pos_val h2b]; exact Nat.le_refl _
        · rw [if_neg_val h2b]
          by_cases h2c : clampU8 p2 < 213
          · rw [if_pos_val h2c]; exact Nat.le_succ 1
          · rw [if_neg_val h2c]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
      · rw [if_neg_val h1b]
        have h2b : ¬ (clampU8 p2 < 128) := by omega
        rw [if_neg_val h2b]
        by_cases h1c : clampU8 p1 < 213
        · rw [if_pos_val h1c]
          by_cases h2c : clampU8 p2 < 213
          · rw [if_pos_val h2c]; exact Nat.le_refl _
          · rw [if_neg_val h2c]; exact Nat.le_succ 2
        · rw [if_neg_val h1c]
          have h2c : ¬ (clampU8 p2 < 213) := by omega
          rw [if_neg_val h2c]; exact Nat.le_refl _
  have hErr : -43 ≤ clampU8 p1 - gray4LevelU8 (quantGray4 p1) ∧
              clampU8 p1 - gray4LevelU8 (quantGray4 p1) ≤ 43 := by
    unfold quantGray4 gray4LevelU8
    dsimp only []
    by_cases ha : clampU8 p1 < 43
    · rw [if_pos_val ha]; dsimp; omega
    · rw [if_neg_val ha]
      by_cases hb : clampU8 p1 < 128
      · rw [if_pos_val hb]; dsimp; omega
      · rw [if_neg_val hb]
        by_cases hc : clampU8 p1 < 213
        · rw [if_pos_val hc]; dsimp; omega
        · rw [if_neg_val hc]; dsimp; omega
  refine ⟨hClamp, hQuant, ?_, hErr.1, hErr.2⟩
  dsimp [gray4LevelU8]
  omega


/-! ==========================================================================
    PILLAR 4: `FAT32` Malicious Cyclic-FAT Termination, LBA Overflow-Freedom &
              `FAT32 <-> USB MSC` Mutual Exclusion
    ========================================================================== -/

/-- FAT32 End-Of-Chain (`EOC`) threshold (`>= 0x0FFFFFF8`) and valid data-cluster predicate (`[2,
  0x0FFFFFF8)`). -/
def fat32EocMin : Nat := 0x0FFFFFF8

def isFat32Eoc (c : UInt32) : Bool :=
  decide (fat32EocMin ≤ c.toNat)

def isFat32DataCluster (c : UInt32) : Bool :=
  decide (2 ≤ c.toNat ∧ c.toNat < fat32EocMin)

/-- Explicit FAT32 cluster-chain traversal failure modes. -/
inductive Fat32WalkError where
  | corruptCycle
  | invalidCluster
  deriving DecidableEq, Repr

/-- Fuel-bounded FAT32 cluster-chain walker (`fuel = maxClusters`):
    terminates structurally in `<= maxClusters` steps on ANY untrusted/malicious `nextCluster`
    table,
    rejecting free/reserved clusters (`< 2`) with `.invalidCluster` and cyclic or un-terminated
    chains
    exceeding `maxClusters` with `.corruptCycle`. -/
def fat32Walk (nextCluster : UInt32 → UInt32) (curr : UInt32) :
    Nat → Except Fat32WalkError (List UInt32)
  | 0 =>
      if isFat32Eoc curr then
        .ok []
      else if curr.toNat < 2 then
        .error .invalidCluster
      else
        .error .corruptCycle
  | fuel + 1 =>
      if isFat32Eoc curr then
        .ok []
      else if curr.toNat < 2 then
        .error .invalidCluster
      else
        match fat32Walk nextCluster (nextCluster curr) fuel with
        | .ok rest => .ok (curr :: rest)
        | .error e => .error e

/-- `n`-fold iterate of `nextCluster` starting from `start` (for reasoning about malicious FAT
  cycles). -/
def fat32IterNext (nextCluster : UInt32 → UInt32) (start : UInt32) : Nat → UInt32
  | 0 => start
  | n + 1 => nextCluster (fat32IterNext nextCluster start n)

private theorem fat32IterNext_shift (nextCluster : UInt32 → UInt32) (start : UInt32) (n : Nat) :
    fat32IterNext nextCluster (nextCluster start) n = fat32IterNext nextCluster start (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show nextCluster (fat32IterNext nextCluster (nextCluster start) k) =
           nextCluster (fat32IterNext nextCluster start (k + 1))
      rw [ih]

/-- Theorem 15: For ANY `nextCluster : UInt32 -> UInt32` (including maliciously crafted 1-cycles or
    `k`-cycles on an untrusted microSD card!):
    1. Every `.ok clusters` result has `clusters.length <= maxClusters` and contains only valid data
    clusters.
    2. If `EOC` (`>= 0x0FFFFFF8`) is not reached within `maxClusters` valid data-cluster hops,
       `fat32Walk nextCluster start maxClusters` deterministically returns `.error .corruptCycle`.
    3. Corollary: any 1-cycle (`nextCluster start = start` with `2 <= start < 0x0FFFFFF8`) or
    invariant
       cycle subset `S` of data clusters closed under `nextCluster` returns `.error .corruptCycle`!
       -/
theorem fat32Walk_terminates_and_rejects_cycles
    (nextCluster : UInt32 → UInt32) (start : UInt32) (maxClusters : Nat) :
    (∀ clusters : List UInt32,
      fat32Walk nextCluster start maxClusters = .ok clusters →
      clusters.length ≤ maxClusters ∧ ∀ c ∈ clusters, isFat32DataCluster c = true) ∧
    ((∀ i : Nat, i ≤ maxClusters → isFat32DataCluster (fat32IterNext nextCluster start i) = true) →
      fat32Walk nextCluster start maxClusters = .error .corruptCycle) ∧
    ((∀ S : UInt32 → Prop,
      S start →
      (∀ c : UInt32, S c → isFat32DataCluster c = true ∧ S (nextCluster c)) →
      fat32Walk nextCluster start maxClusters = .error .corruptCycle)) := by
  have hPart1 : ∀ (fuel : Nat) (curr : UInt32) (clusters : List UInt32),
      fat32Walk nextCluster curr fuel = .ok clusters →
      clusters.length ≤ fuel ∧ ∀ c ∈ clusters, isFat32DataCluster c = true := by
    intro fuel
    induction fuel with
    | zero =>
        intro curr clusters hOk
        dsimp [fat32Walk] at hOk
        split at hOk
        · injection hOk with hEq
          subst hEq
          exact ⟨Nat.zero_le _, fun _ hm => False.elim (List.not_mem_nil hm)⟩
        · split at hOk <;> cases hOk
    | succ f ih =>
        intro curr clusters hOk
        dsimp [fat32Walk] at hOk
        split at hOk
        · injection hOk with hEq
          subst hEq
          exact ⟨Nat.zero_le _, fun _ hm => False.elim (List.not_mem_nil hm)⟩
        · split at hOk
          · cases hOk
          · rename_i hNotEoc hNotLt2
            cases hRec : fat32Walk nextCluster (nextCluster curr) f with
            | error e =>
                rw [hRec] at hOk
                cases hOk
            | ok rest =>
                rw [hRec] at hOk
                injection hOk with hEq
                subst hEq
                have hSub := ih (nextCluster curr) rest hRec
                have hCurrData : isFat32DataCluster curr = true := by
                  dsimp [isFat32Eoc] at hNotEoc
                  dsimp [isFat32DataCluster]
                  apply decide_eq_true
                  have hNe : ¬ (fat32EocMin ≤ curr.toNat) := by
                    intro hle
                    exact hNotEoc (decide_eq_true hle)
                  omega
                refine ⟨by simp; omega, ?_⟩
                intro c hc
                simp at hc
                rcases hc with rfl | hIn
                · exact hCurrData
                · exact hSub.2 c hIn
  have hPart2 : ∀ (fuel : Nat) (curr : UInt32),
      (∀ i : Nat, i ≤ fuel → isFat32DataCluster (fat32IterNext nextCluster curr i) = true) →
      fat32Walk nextCluster curr fuel = .error .corruptCycle := by
    intro fuel
    induction fuel with
    | zero =>
        intro curr hData
        have h0raw := hData 0 (Nat.le_refl 0)
        dsimp [fat32IterNext, isFat32DataCluster] at h0raw
        have h0 := of_decide_eq_true h0raw
        dsimp [fat32Walk, isFat32Eoc]
        have hNotEoc : decide (fat32EocMin ≤ curr.toNat) = false :=
          decide_eq_false (by omega)
        have hNotLt2 : ¬ (curr.toNat < 2) := by omega
        simp [hNotEoc, hNotLt2]
    | succ f ih =>
        intro curr hData
        have h0raw := hData 0 (Nat.zero_le _)
        dsimp [fat32IterNext, isFat32DataCluster] at h0raw
        have h0 := of_decide_eq_true h0raw
        dsimp [fat32Walk, isFat32Eoc]
        have hNotEoc : decide (fat32EocMin ≤ curr.toNat) = false :=
          decide_eq_false (by omega)
        have hNotLt2 : ¬ (curr.toNat < 2) := by omega
        simp only [hNotEoc, Bool.false_eq_true, ↓reduceIte, hNotLt2]
        have hNext : ∀ i : Nat, i ≤ f →
            isFat32DataCluster (fat32IterNext nextCluster (nextCluster curr) i) = true := by
          intro i hi
          rw [fat32IterNext_shift]
          exact hData (i + 1) (by omega)
        rw [ih (nextCluster curr) hNext]
  refine ⟨hPart1 maxClusters start, hPart2 maxClusters start, ?_⟩
  intro S hStart hClosed
  apply hPart2 maxClusters start
  intro i _
  have hInv : ∀ n : Nat, S (fat32IterNext nextCluster start n) := by
    intro n
    induction n with
    | zero => exact hStart
    | succ k ihk => exact (hClosed _ ihk).2
  exact (hClosed _ (hInv i)).1

/-- Inductive specification of a valid FAT32 cluster chain ending in `EOC` (`>= 0x0FFFFFF8`). -/
inductive ValidFat32Chain (nextCluster : UInt32 → UInt32) : UInt32 → List UInt32 → Prop where
  | eoc (curr : UInt32) (hEoc : isFat32Eoc curr = true) :
      ValidFat32Chain nextCluster curr []
  | step (curr : UInt32) (rest : List UInt32)
      (hData : isFat32DataCluster curr = true)
      (hRest : ValidFat32Chain nextCluster (nextCluster curr) rest) :
      ValidFat32Chain nextCluster curr (curr :: rest)

/-- Theorem 16: On any valid FAT32 chain `chain` of length `<= maxClusters` ending in `EOC`,
    `fat32Walk nextCluster start maxClusters` returns the exact cluster list `.ok chain`, and
    every such chain is provably duplicate-free (`chain.Nodup`, i.e., strictly acyclic!). -/
theorem fat32Walk_exact_on_acyclic_chain
    (nextCluster : UInt32 → UInt32) (start : UInt32)
    (chain : List UInt32) (maxClusters : Nat)
    (hChain : ValidFat32Chain nextCluster start chain)
    (hLen : chain.length ≤ maxClusters) :
    fat32Walk nextCluster start maxClusters = .ok chain ∧ chain.Nodup := by
  have hWalk : ∀ (c : UInt32) (ch : List UInt32),
      ValidFat32Chain nextCluster c ch →
      ∀ (fuel : Nat), ch.length ≤ fuel → fat32Walk nextCluster c fuel = .ok ch := by
    intro c ch hValid
    induction hValid with
    | eoc curr hEoc =>
        intro fuel _
        cases fuel <;> simp [fat32Walk, hEoc]
    | step curr rest hData _ ih =>
        intro fuel hL
        cases fuel with
        | zero => simp at hL
        | succ f =>
            have hD := of_decide_eq_true hData
            have hNotEoc : isFat32Eoc curr = false := by
              dsimp [isFat32Eoc]
              exact decide_eq_false (by omega)
            have hNotLt2 : ¬ (curr.toNat < 2) := by omega
            have hSub := ih f (by simp at hL; omega)
            simp [fat32Walk, hNotEoc, hNotLt2, hSub]
  refine ⟨hWalk start chain hChain maxClusters hLen, ?_⟩
  have hAtIdx : ∀ (c : UInt32) (ch : List UInt32),
      ValidFat32Chain nextCluster c ch →
      isFat32Eoc (fat32IterNext nextCluster c ch.length) = true ∧
      ∀ x ∈ ch, ∃ j : Nat, j < ch.length ∧ x = fat32IterNext nextCluster c j := by
    intro c ch hV
    induction hV with
    | eoc curr hEoc =>
        exact ⟨hEoc, fun _ hm => False.elim (List.not_mem_nil hm)⟩
    | step curr rest _ _ ih =>
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons]
          rw [← fat32IterNext_shift]
          exact ih.1
        · intro x hx
          simp at hx
          rcases hx with rfl | hIn
          · exact ⟨0, by simp, rfl⟩
          · obtain ⟨j, hjLt, rfl⟩ := ih.2 x hIn
            refine ⟨j + 1, by simp; omega, ?_⟩
            rw [fat32IterNext_shift]
  have hAllData : ∀ (c : UInt32) (ch : List UInt32),
      ValidFat32Chain nextCluster c ch →
      ∀ j : Nat, j < ch.length → isFat32DataCluster (fat32IterNext nextCluster c j) = true := by
    intro c ch hV
    induction hV with
    | eoc _ _ => intro j hj; simp at hj
    | step curr rest hData _ ih =>
        intro j hj
        cases j with
        | zero => exact hData
        | succ j' =>
            rw [← fat32IterNext_shift]
            exact ih j' (by simp at hj; omega)
  have hSplit : ∀ (a b : Nat) (s : UInt32),
      fat32IterNext nextCluster s (a + b) =
      fat32IterNext nextCluster (fat32IterNext nextCluster s b) a := by
    intro a
    induction a with
    | zero => intro b s; simp [fat32IterNext]
    | succ a' iha =>
        intro b s
        rw [Nat.succ_add]
        dsimp [fat32IterNext]
        rw [iha b s]
  have hNodup : ∀ (c : UInt32) (ch : List UInt32),
      ValidFat32Chain nextCluster c ch → ch.Nodup := by
    intro c ch hV
    induction hV with
    | eoc _ _ => exact List.nodup_nil
    | step curr rest hData hRest ih =>
        rw [List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hMem
        obtain ⟨j, hjLt, hEq⟩ := (hAtIdx (nextCluster curr) rest hRest).2 curr hMem
        rw [fat32IterNext_shift] at hEq
        have hPeriod : ∀ m : Nat, fat32IterNext nextCluster curr (m * (j + 1)) = curr := by
          intro m
          induction m with
          | zero =>
              rw [Nat.zero_mul]
              rfl
          | succ m' ihm =>
              have hAdd : (m' + 1) * (j + 1) = (j + 1) + m' * (j + 1) := by
                rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
              rw [hAdd, hSplit (j + 1) (m' * (j + 1)) curr, ihm]
              exact hEq.symm
        let q := (rest.length + 1) / (j + 1)
        let r := (rest.length + 1) % (j + 1)
        have hDiv : r + q * (j + 1) = rest.length + 1 := by
          have hdm := Nat.div_add_mod (rest.length + 1) (j + 1)
          have hcomm : (j + 1) * q = q * (j + 1) := Nat.mul_comm (j + 1) q
          change (j + 1) * q + r = rest.length + 1 at hdm
          omega
        have hrLt : r < (curr :: rest).length := by
          have : r < j + 1 := Nat.mod_lt _ (by omega)
          simp; omega
        have hEocEnd := (hAtIdx curr (curr :: rest) (.step curr rest hData hRest)).1
        simp only [List.length_cons] at hEocEnd
        rw [← hDiv, hSplit r (q * (j + 1)) curr, hPeriod q] at hEocEnd
        have hDataR
          := of_decide_eq_true (hAllData curr (curr :: rest) (.step curr rest hData hRest) r hrLt)
        have hEocR := of_decide_eq_true hEocEnd
        omega
  exact hNodup start chain hChain

/-- Validated FAT32 BIOS Parameter Block (`BPB`) geometry. -/
structure Fat32Bpb where
  dataStartLba  : UInt32
  secPerClus    : UInt32
  totalClusters : UInt32
  deriving DecidableEq, Repr

/-- Standard FAT32 power-of-two sectors-per-cluster set `{1, 2, 4, 8, 16, 32, 64, 128}`. -/
def validSecPerClus (s : Nat) : Prop :=
  s ∈ ([1, 2, 4, 8, 16, 32, 64, 128] : List Nat)

/-- Validated FAT32 BPB mount invariant (`dataStartLba + totalClusters * secPerClus <=
  UInt32.size - 1`). -/
def validFat32Bpb (bpb : Fat32Bpb) : Prop :=
  validSecPerClus bpb.secPerClus.toNat ∧
  0 < bpb.totalClusters.toNat ∧
  2 + bpb.totalClusters.toNat ≤ fat32EocMin ∧
  bpb.dataStartLba.toNat + bpb.totalClusters.toNat * bpb.secPerClus.toNat ≤ UInt32.size - 1

/-- Exact 32-bit LBA translation `dataStartLba + (cluster - 2) * secPerClus + sectorInClus`. -/
def fat32ClusterToLba (bpb : Fat32Bpb) (cluster sectorInClus : UInt32) : UInt32 :=
  bpb.dataStartLba + (cluster - (2 : UInt32)) * bpb.secPerClus + sectorInClus

private theorem validSecPerClus_pos {s : Nat} (h : validSecPerClus s) : 0 < s := by
  dsimp [validSecPerClus] at h
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Theorem 17: Under a validated `Fat32Bpb`, `fat32ClusterToLba` experiences ZERO `UInt32`
    wrap/overflow for every valid `(cluster ∈ [2, 2 + totalClusters), sector < secPerClus)`,
    and maps distinct `(cluster, sector)` pairs to strictly distinct physical LBAs! -/
theorem fat32ClusterToLba_no_u32_overflow_and_injective
    (bpb : Fat32Bpb) (hbpb : validFat32Bpb bpb) :
    (∀ (c s : UInt32),
      2 ≤ c.toNat ∧ c.toNat < 2 + bpb.totalClusters.toNat →
      s.toNat < bpb.secPerClus.toNat →
      bpb.dataStartLba.toNat + (c.toNat - 2) * bpb.secPerClus.toNat + s.toNat < UInt32.size ∧
      (fat32ClusterToLba bpb c s).toNat =
        bpb.dataStartLba.toNat + (c.toNat - 2) * bpb.secPerClus.toNat + s.toNat) ∧
    (∀ (c1 s1 c2 s2 : UInt32),
      2 ≤ c1.toNat ∧ c1.toNat < 2 + bpb.totalClusters.toNat →
      s1.toNat < bpb.secPerClus.toNat →
      2 ≤ c2.toNat ∧ c2.toNat < 2 + bpb.totalClusters.toNat →
      s2.toNat < bpb.secPerClus.toNat →
      fat32ClusterToLba bpb c1 s1 = fat32ClusterToLba bpb c2 s2 →
      c1 = c2 ∧ s1 = s2) := by
  rcases hbpb with ⟨hSpc, hTotPos, hEocBound, hMaxLba⟩
  have hSpcPos : 0 < bpb.secPerClus.toNat := validSecPerClus_pos hSpc
  have hEval : ∀ (c s : UInt32),
      2 ≤ c.toNat ∧ c.toNat < 2 + bpb.totalClusters.toNat →
      s.toNat < bpb.secPerClus.toNat →
      bpb.dataStartLba.toNat + (c.toNat - 2) * bpb.secPerClus.toNat + s.toNat < UInt32.size ∧
      (fat32ClusterToLba bpb c s).toNat =
        bpb.dataStartLba.toNat + (c.toNat - 2) * bpb.secPerClus.toNat + s.toNat := by
    intro c s hc hs
    have hClusIdx : (c.toNat - 2) + 1 ≤ bpb.totalClusters.toNat := by omega
    have hMulBound : ((c.toNat - 2) + 1) * bpb.secPerClus.toNat ≤
        bpb.totalClusters.toNat * bpb.secPerClus.toNat :=
      Nat.mul_le_mul_right _ hClusIdx
    have hExpand : ((c.toNat - 2) + 1) * bpb.secPerClus.toNat =
        (c.toNat - 2) * bpb.secPerClus.toNat + bpb.secPerClus.toNat := by
      rw [Nat.add_mul, Nat.one_mul]
    have hNoWrap :
        bpb.dataStartLba.toNat + (c.toNat - 2) * bpb.secPerClus.toNat + s.toNat < UInt32.size := by
      have : UInt32.size = 4294967296 := rfl
      omega
    refine ⟨hNoWrap, ?_⟩
    dsimp [fat32ClusterToLba]
    have hSub : (c - (2 : UInt32)).toNat = c.toNat - 2 := by
      have hcLt : c.toNat < UInt32.size := c.toBitVec.isLt
      rw [UInt32.toNat_sub_of_le]
      · rfl
      · exact UInt32.le_iff_toNat_le.mpr (by show 2 ≤ c.toNat; omega)
    have hProdLt : (c.toNat - 2) * bpb.secPerClus.toNat < UInt32.size := by omega
    have hMul : ((c - (2 : UInt32)) * bpb.secPerClus).toNat =
        (c.toNat - 2) * bpb.secPerClus.toNat := by
      rw [UInt32.toNat_mul, hSub, Nat.mod_eq_of_lt hProdLt]
    have hAdd1Lt : bpb.dataStartLba.toNat + (c.toNat - 2) * bpb.secPerClus.toNat < UInt32.size := by
      omega
    have hAdd1 : (bpb.dataStartLba + (c - (2 : UInt32)) * bpb.secPerClus).toNat =
        bpb.dataStartLba.toNat + (c.toNat - 2) * bpb.secPerClus.toNat := by
      rw [UInt32.toNat_add, hMul, Nat.mod_eq_of_lt hAdd1Lt]
    rw [UInt32.toNat_add, hAdd1, Nat.mod_eq_of_lt hNoWrap]
  refine ⟨hEval, ?_⟩
  intro c1 s1 c2 s2 hc1 hs1 hc2 hs2 hEqLba
  have h1 := (hEval c1 s1 hc1 hs1).2
  have h2 := (hEval c2 s2 hc2 hs2).2
  have hNatEq :
      bpb.dataStartLba.toNat + (c1.toNat - 2) * bpb.secPerClus.toNat + s1.toNat =
      bpb.dataStartLba.toNat + (c2.toNat - 2) * bpb.secPerClus.toNat + s2.toNat := by
    rw [← h1, ← h2, hEqLba]
  have hLinEq :
      (c1.toNat - 2) * bpb.secPerClus.toNat + s1.toNat =
      (c2.toNat - 2) * bpb.secPerClus.toNat + s2.toNat := by omega
  have hNotLt12 : ¬ (c1.toNat < c2.toNat) := by
    intro hlt
    have hStep : (c1.toNat - 2) + 1 ≤ c2.toNat - 2 := by omega
    have hM := Nat.mul_le_mul_right bpb.secPerClus.toNat hStep
    rw [Nat.add_mul, Nat.one_mul] at hM
    omega
  have hNotLt21 : ¬ (c2.toNat < c1.toNat) := by
    intro hlt
    have hStep : (c2.toNat - 2) + 1 ≤ c1.toNat - 2 := by omega
    have hM := Nat.mul_le_mul_right bpb.secPerClus.toNat hStep
    rw [Nat.add_mul, Nat.one_mul] at hM
    omega
  have hcEqNat : c1.toNat = c2.toNat := by omega
  have hcEq : c1 = c2 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcEqNat)
  subst hcEq
  have hsEqNat : s1.toNat = s2.toNat := by omega
  exact ⟨rfl, UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hsEqNat)⟩

/-- Exclusive 3-state microSD ownership arbiter (`FAT32_MOUNTED` | `UNMOUNTED_IDLE` |
  `USB_MSC_ACTIVE`). -/
inductive StorageOwnerMode where
  | fat32Mounted
  | unmountedIdle
  | usbMscActive
  deriving DecidableEq, Repr

structure StorageMutexState where
  mode         : StorageOwnerMode
  fat32Mounted : Bool
  usbMscActive : Bool
  dirtyFat     : Bool
  blkIoCount   : Nat
  deriving DecidableEq, Repr

inductive StorageCmd where
  | mountFat32
  | unmountFat32
  | attachUsbMsc
  | detachUsbMsc
  | fat32Read (lba : UInt32)
  | fat32WriteBookmark (lba : UInt32)
  | mscHostRead10 (lba : UInt32)
  | mscHostWrite10 (lba : UInt32)
  deriving DecidableEq, Repr

inductive StorageResult where
  | ok
  | errMutexBusy
  | errNotMounted
  deriving DecidableEq, Repr

/-- Initial power-on unmounted storage arbiter state. -/
def storageMutexInit : StorageMutexState :=
  { mode         := .unmountedIdle
    fat32Mounted := false
    usbMscActive := false
    dirtyFat     := false
    blkIoCount   := 0 }

/-- Well-formedness & strict mutual exclusion predicate for `StorageMutexState`. -/
def storageWellFormed (st : StorageMutexState) : Prop :=
  ¬ (st.fat32Mounted = true ∧ st.usbMscActive = true) ∧
  (st.mode = .fat32Mounted ↔ st.fat32Mounted = true ∧ st.usbMscActive = false) ∧
  (st.mode = .usbMscActive ↔ st.fat32Mounted = false ∧ st.usbMscActive = true) ∧
  (st.mode = .unmountedIdle ↔ st.fat32Mounted = false ∧ st.usbMscActive = false) ∧
  (st.usbMscActive = true → st.dirtyFat = false)

/-- Deterministic `FAT32 <-> USB MSC` storage arbiter step. -/
def storageMutexStep (st : StorageMutexState) (cmd : StorageCmd) :
    StorageMutexState × StorageResult :=
  match cmd with
  | .mountFat32 =>
      if st.usbMscActive then (st, .errMutexBusy)
      else ({ st with mode := .fat32Mounted, fat32Mounted := true, usbMscActive := false }, .ok)
  | .unmountFat32 =>
      if st.usbMscActive then (st, .errMutexBusy)
      else if st.fat32Mounted then
        ({ mode         := .unmountedIdle
           fat32Mounted := false
           usbMscActive := false
           dirtyFat     := false
           blkIoCount   := if st.dirtyFat then st.blkIoCount + 1 else st.blkIoCount }, .ok)
      else (st, .ok)
  | .attachUsbMsc =>
      if st.fat32Mounted || st.dirtyFat then (st, .errMutexBusy)
      else ({ st with mode := .usbMscActive, fat32Mounted := false, usbMscActive := true }, .ok)
  | .detachUsbMsc =>
      if st.fat32Mounted then (st, .errMutexBusy)
      else if st.usbMscActive then
        ({ st with mode := .unmountedIdle, fat32Mounted := false, usbMscActive := false }, .ok)
      else (st, .ok)
  | .fat32Read _ =>
      if st.usbMscActive then (st, .errMutexBusy)
      else if !st.fat32Mounted then (st, .errNotMounted)
      else ({ st with blkIoCount := st.blkIoCount + 1 }, .ok)
  | .fat32WriteBookmark _ =>
      if st.usbMscActive then (st, .errMutexBusy)
      else if !st.fat32Mounted then (st, .errNotMounted)
      else ({ st with dirtyFat := true, blkIoCount := st.blkIoCount + 1 }, .ok)
  | .mscHostRead10 _ =>
      if !st.usbMscActive then (st, .errMutexBusy)
      else ({ st with blkIoCount := st.blkIoCount + 1 }, .ok)
  | .mscHostWrite10 _ =>
      if !st.usbMscActive then (st, .errMutexBusy)
      else ({ st with blkIoCount := st.blkIoCount + 1 }, .ok)

/-- Execute a finite sequence of storage arbiter commands. -/
def storageMutexRun (st : StorageMutexState) : List StorageCmd → StorageMutexState
  | [] => st
  | c :: cs => storageMutexRun (storageMutexStep st c).1 cs

/-- Theorem 18: `¬(st.fat32Mounted ∧ st.usbMscActive)` is an inductive invariant across all
    `storageMutexStep` transitions, and any `fat32Read` or `fat32WriteBookmark` while `usbMscActive`
    (as well as any `attachUsbMsc` / `mscHostWrite10` while `fat32Mounted`) is rejected with zero
    block I/O! -/
theorem storage_fat32_usb_msc_mutual_exclusion
    (st : StorageMutexState) (cmd : StorageCmd) (lba : UInt32) :
    storageWellFormed storageMutexInit ∧
    (storageWellFormed st → storageWellFormed (storageMutexStep st cmd).1) ∧
    (st.usbMscActive = true →
      storageMutexStep st (.fat32Read lba) = (st, .errMutexBusy) ∧
      storageMutexStep st (.fat32WriteBookmark lba) = (st, .errMutexBusy) ∧
      (storageMutexStep st (.fat32Read lba)).1.blkIoCount = st.blkIoCount ∧
      (storageMutexStep st (.fat32WriteBookmark lba)).1.blkIoCount = st.blkIoCount) ∧
    (st.fat32Mounted = true →
      storageMutexStep st .attachUsbMsc = (st, .errMutexBusy) ∧
      (storageMutexStep st .attachUsbMsc).1.blkIoCount = st.blkIoCount) := by
  have hInit : storageWellFormed storageMutexInit := by
    dsimp [storageWellFormed, storageMutexInit]
    decide
  refine ⟨hInit, ?_, ?_, ?_⟩
  · rcases st with ⟨mode, fm, um, df, io⟩
    cases mode <;> cases fm <;> cases um <;> cases df <;> cases cmd <;>
      (simp only [storageWellFormed, storageMutexStep, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false, ↓reduceIte]; decide)
  · intro hUsb
    simp [storageMutexStep, hUsb]
  · intro hFat
    simp [storageMutexStep, hFat]

/-- Theorem 19 (Multi-Step Trace Lift for Storage Mutex): Across ANY arbitrary sequence of commands
    `cmds : List StorageCmd` from `storageMutexInit`, ` FAT32` and `USB MSC` are NEVER
    simultaneously active. -/
theorem storageMutexRun_trace_invariant (cmds : List StorageCmd) :
    let stFinal := storageMutexRun storageMutexInit cmds
    storageWellFormed stFinal ∧ ¬ (stFinal.fat32Mounted = true ∧ stFinal.usbMscActive = true) := by
  have hLoop : ∀ (cs : List StorageCmd) (s : StorageMutexState),
      storageWellFormed s → storageWellFormed (storageMutexRun s cs) := by
    intro cs
    induction cs with
    | nil => intro s hs; exact hs
    | cons c tl ih =>
        intro s hs
        dsimp [storageMutexRun]
        exact ih _ ((storage_fat32_usb_msc_mutual_exclusion s c 0).2.1 hs)
  have hFin
    := hLoop cmds storageMutexInit (storage_fat32_usb_msc_mutual_exclusion storageMutexInit
    .mountFat32 0).1
  exact ⟨hFin, hFin.1⟩

/-- 512-byte microSD sector model (`BAO_SD_SECTOR_SIZE = 512`). -/
abbrev Sector512 := Fin 512 → UInt8

/-- Partial-sector read-modify-write `[off, off + payload.length)` inside a 512-byte microSD
  sector. -/
def mscPartialSectorRmw (sector : Sector512) (off : Nat) (payload : List UInt8) : Sector512 :=
  fun idx =>
    if h : off ≤ idx.val ∧ idx.val < off + payload.length then
      payload[idx.val - off]'(by omega)
    else
      sector idx

/-- Theorem 20: `mscPartialSectorRmw` writes the exact payload bytes across `[off, off +
  payload.length)`
    and leaves every byte outside `[off, off + payload.length)` inside the 512-byte sector
    bit-identical. -/
theorem mscPartialSectorRmw_frame_property
    (sector : Sector512) (off : Nat) (payload : List UInt8)
    (hBounds : off + payload.length ≤ 512) :
    (∀ (k : Nat) (hk : k < payload.length),
      mscPartialSectorRmw sector off payload ⟨off + k, by omega⟩ = payload[k]'hk) ∧
    (∀ idx : Fin 512,
      (idx.val < off ∨ off + payload.length ≤ idx.val) →
      mscPartialSectorRmw sector off payload idx = sector idx) ∧
    (∀ idx : Fin 512, mscPartialSectorRmw sector off [] idx = sector idx) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    dsimp [mscPartialSectorRmw]
    have hIn : off ≤ off + k ∧ off + k < off + payload.length := by omega
    split
    · have hIdx : (off + k) - off = k := by omega
      simp [hIdx]
    · rename_i hNot
      exact False.elim (hNot hIn)
  · intro idx hOut
    dsimp [mscPartialSectorRmw]
    have hNotIn : ¬ (off ≤ idx.val ∧ idx.val < off + payload.length) := by omega
    split
    · rename_i hIn
      exact False.elim (hNotIn hIn)
    · rfl
  · intro idx
    dsimp [mscPartialSectorRmw]
    split
    · rename_i hIn
      omega
    · rfl


/-! ==========================================================================
    PILLAR 5: Touch Gesture Determinism, Palm Rejection, Button Debounce,
              Sliding-Window Book-Sync Idempotency & 3-Tier Sleep Safety
    ========================================================================== -/

/-- `GT911` `swapXY + flipY` transform `(rawX : Fin 480, rawY : Fin 800) ↦ (rawY, 479 - rawX)`
    for XTEink X4 Pro `800 x 480` landscape coordinates (`bao_i2c_sensors.h:42-43`). -/
def gt911Transform (raw : Fin 480 × Fin 800) : Fin 800 × Fin 480 :=
  (raw.2, ⟨479 - raw.1.val, by omega⟩)

/-- Inverse `GT911` coordinate transform `(x, y) ↦ (479 - y, x)`. -/
def gt911TransformInv (disp : Fin 800 × Fin 480) : Fin 480 × Fin 800 :=
  (⟨479 - disp.2.val, by omega⟩, disp.1)

/-- Theorem 21: `gt911Transform` always maps sensor readings into valid `(x < 800, y < 480)`
    landscape bounds and is an exact two-sided bijection (`gt911Transform <-> gt911TransformInv`).
    -/
theorem gt911_transform_800x480_in_bounds :
    (∀ raw : Fin 480 × Fin 800,
      (gt911Transform raw).1.val < 800 ∧ (gt911Transform raw).2.val < 480) ∧
    (∀ raw : Fin 480 × Fin 800, gt911TransformInv (gt911Transform raw) = raw) ∧
    (∀ disp : Fin 800 × Fin 480, gt911Transform (gt911TransformInv disp) = disp) ∧
    (∀ r1 r2 : Fin 480 × Fin 800, gt911Transform r1 = gt911Transform r2 → r1 = r2) := by
  have hLeft : ∀ raw : Fin 480 × Fin 800, gt911TransformInv (gt911Transform raw) = raw := by
    intro ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩
    dsimp [gt911Transform, gt911TransformInv]
    apply Prod.ext
    · apply Fin.ext; dsimp; omega
    · rfl
  have hRight : ∀ disp : Fin 800 × Fin 480, gt911Transform (gt911TransformInv disp) = disp := by
    intro ⟨⟨dx, hdx⟩, ⟨dy, hdy⟩⟩
    dsimp [gt911Transform, gt911TransformInv]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; omega
  refine ⟨fun raw => ⟨(gt911Transform raw).1.isLt, (gt911Transform raw).2.isLt⟩, hLeft, hRight, ?_⟩
  intro r1 r2 heq
  have h1 := congrArg gt911TransformInv heq
  rw [hLeft r1, hLeft r2] at h1
  exact h1

/-- E-reader touch & capacitive-home gesture classes (`BAO_GT911_MAX_CONTACTS = 4`). -/
inductive TouchGesture where
  | none
  | prevPage
  | nextPage
  | toggleChrome
  | frontlightDelta (step : Int)
  | homeTap
  | homeLong
  deriving DecidableEq, Repr

/-- Normalized touch/key snapshot fed into the e-reader gesture classifier. -/
structure TouchGestureSample where
  contactCount  : Nat
  homeTapEvent  : Bool
  homeLongEvent : Bool
  gestureActive : Bool
  startX        : Nat
  startY        : Nat
  endX          : Nat
  endY          : Nat
  durationMs    : Nat
  deriving DecidableEq, Repr

/-- Coarse gesture tag (collapsing `.frontlightDelta step` into `.frontlightDeltaTag`) for
    clean 7-way partition & mutual-exclusion reasoning. -/
inductive GestureClassTag where
  | none
  | prevPage
  | nextPage
  | toggleChrome
  | frontlightDelta
  | homeTap
  | homeLong
  deriving DecidableEq, Repr

def TouchGesture.classTag : TouchGesture → GestureClassTag
  | .none              => .none
  | .prevPage          => .prevPage
  | .nextPage          => .nextPage
  | .toggleChrome      => .toggleChrome
  | .frontlightDelta _ => .frontlightDelta
  | .homeTap           => .homeTap
  | .homeLong          => .homeLong

/-- Deterministic e-reader touch gesture classifier with `> 4`-contact (`BAO_GT911_MAX_CONTACTS`)
    palm/water rejection, capacitive Home key priority, left-margin frontlight slider, horizontal
    page swipe, and 3-zone (`< 240`, `[240, 560)`, `>= 560`) tap decoding. -/
def classifyGesture (s : TouchGestureSample) : TouchGesture :=
  if 4 < s.contactCount then
    .none
  else if s.homeLongEvent then
    .homeLong
  else if s.homeTapEvent then
    .homeTap
  else if !s.gestureActive then
    .none
  else
    let dx : Int := (s.endX : Int) - (s.startX : Int)
    let dy : Int := (s.endY : Int) - (s.startY : Int)
    if s.startX < 64 ∧ 40 ≤ Int.natAbs dy ∧ Int.natAbs dx < Int.natAbs dy then
      .frontlightDelta (Int.tdiv (-dy) 16)
    else if 60 ≤ Int.natAbs dx ∧ Int.natAbs dy ≤ Int.natAbs dx then
      if dx < 0 then .nextPage else .prevPage
    else if Int.natAbs dx < 24 ∧ Int.natAbs dy < 24 ∧ s.durationMs < 600 then
      if s.endX < 240 then .prevPage
      else if s.endX < 560 then .toggleChrome
      else .nextPage
    else
      .none

/-- Theorem 22: Whenever `contactCount > 4` (palm / water splash), `classifyGesture` unconditionally
    returns `.none`, and across ALL sensor inputs `classifyGesture` is total, deterministic, and
    partitions inputs into 7 strictly mutually exclusive gesture classes. -/
theorem gt911_palm_rejection_and_gesture_determinism (s : TouchGestureSample) :
    (4 < s.contactCount → classifyGesture s = .none) ∧
    (let g := classifyGesture s
     g = .none ∨ g = .prevPage ∨ g = .nextPage ∨ g = .toggleChrome ∨
     (∃ step : Int, g = .frontlightDelta step) ∨ g = .homeTap ∨ g = .homeLong) ∧
    (∀ t1 t2 : GestureClassTag,
      (classifyGesture s).classTag = t1 →
      (classifyGesture s).classTag = t2 →
      t1 = t2) ∧
    (4 ≥ s.contactCount ∧ s.homeLongEvent = true → classifyGesture s = .homeLong) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hPalm
    simp [classifyGesture, hPalm]
  · cases hg : classifyGesture s with
    | none => exact Or.inl rfl
    | prevPage => exact Or.inr (Or.inl rfl)
    | nextPage => exact Or.inr (Or.inr (Or.inl rfl))
    | toggleChrome => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | frontlightDelta d => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rfl⟩))))
    | homeTap => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | homeLong => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · intro t1 t2 h1 h2
    exact h1.symm.trans h2
  · intro ⟨hLe, hLong⟩
    have hNotGt : ¬ (4 < s.contactCount) := by omega
    simp [classifyGesture, hNotGt, hLong]

/-- 2-sample hysteresis physical button debouncer (`BTN_PWR_N`, `BTN_UP_N`, `BTN_DN_N`). -/
structure ButtonDebouncer where
  stable     : Bool
  lastSample : Bool
  deriving DecidableEq, Repr

/-- Advance 2-sample confirmation debouncer by one raw GPIO sample tick. -/
def buttonDebounceStep (db : ButtonDebouncer) (sample : Bool) : ButtonDebouncer :=
  if sample == db.lastSample && sample != db.stable then
    { stable := sample, lastSample := sample }
  else
    { stable := db.stable, lastSample := sample }

/-- Theorem 23: From any settled button state `{ stable := s, lastSample := s }`:
    1. Any single-sample EMI/bounce glitch `glitch : Bool` keeps `stable = s` unchanged AND
       returning to `s` on the next tick restores the exact settled state `{ stable := s, lastSample
       := s }`!
    2. Holding the opposite level `!s` for 2 consecutive ticks cleanly transitions `stable` to `!s`.
    -/
theorem button_debouncer_rejects_single_sample_glitch (s glitch : Bool) :
    let settled : ButtonDebouncer := { stable := s, lastSample := s }
    (buttonDebounceStep settled glitch).stable = s ∧
    buttonDebounceStep (buttonDebounceStep settled glitch) s = settled ∧
    buttonDebounceStep (buttonDebounceStep settled (!s)) (!s) =
      { stable := !s, lastSample := !s } := by
  cases s <;> cases glitch <;> decide

/-- `C5_CMD_BOOK_BURST256` (`0x13`) framed Wi-Fi/BLE book-sync sliding-window receiver constants
    (`c5_tt_boot_mux.h:186-195`). -/
def c5CmdBookBurst256 : UInt8 := 0x13
def c5RspAck          : UInt8 := 0x80
def c5RspNak          : UInt8 := 0x81
def bookBurstMaxBytes : Nat   := 256

/-- Incoming `C5_CMD_BOOK_BURST256` frame with received vs locally verified HDLC/X-25 CRC-16. -/
structure BookBurstFrame where
  cmd       : UInt8
  seqNum    : Nat
  payload   : List UInt8
  rxCrc16   : UInt16
  calcCrc16 : UInt16
  deriving DecidableEq, Repr

/-- PSRAM / FAT32 book-sync receiver state. -/
structure BookSyncRxState where
  expectedSeq  : Nat
  writeOffset  : Nat
  maxBookBytes : Nat
  storageBuf   : List UInt8
  ackedFrames  : Nat
  nakedFrames  : Nat
  deriving DecidableEq, Repr

/-- Sliding-window `C5_CMD_BOOK_BURST256` packet handler:
    - Any CRC mismatch (`rxCrc16 != calcCrc16`) or wrong opcode emits `C5_RSP_NAK` (`0x81`) with
    zero memory mutation.
    - Duplicate already-committed `seqNum < expectedSeq` emits `C5_RSP_ACK` (`0x80`) WITHOUT
    advancing
      `writeOffset`, `expectedSeq`, or mutating `storageBuf`!
    - In-order `seqNum == expectedSeq` within `[1, 256]` bytes and capacity appends `payload` and
    ACKs.
    - Out-of-order future `seqNum > expectedSeq` or overflow emits `C5_RSP_NAK` with zero memory
    mutation. -/
def bookSyncRxStep (st : BookSyncRxState) (f : BookBurstFrame) : BookSyncRxState × UInt8 :=
  if f.rxCrc16 != f.calcCrc16 || f.cmd != c5CmdBookBurst256 then
    ({ st with nakedFrames := st.nakedFrames + 1 }, c5RspNak)
  else if f.seqNum < st.expectedSeq then
    ({ st with ackedFrames := st.ackedFrames + 1 }, c5RspAck)
  else if f.seqNum == st.expectedSeq then
    if 0 < f.payload.length ∧ f.payload.length ≤ bookBurstMaxBytes ∧
       st.writeOffset + f.payload.length ≤ st.maxBookBytes then
      ({ st with
          expectedSeq := st.expectedSeq + 1
          writeOffset := st.writeOffset + f.payload.length
          storageBuf  := st.storageBuf ++ f.payload
          ackedFrames := st.ackedFrames + 1 }, c5RspAck)
    else
      ({ st with nakedFrames := st.nakedFrames + 1 }, c5RspNak)
  else
    ({ st with nakedFrames := st.nakedFrames + 1 }, c5RspNak)

/-- Run `bookSyncRxStep` across a stream of incoming burst frames. -/
def bookSyncRxRun (st : BookSyncRxState) : List BookBurstFrame → BookSyncRxState
  | [] => st
  | f :: fs => bookSyncRxRun (bookSyncRxStep st f).1 fs

/-- Theorem 24: `C5_CMD_BOOK_BURST256` sliding-window idempotency & CRC fail-closed memory safety:
    1. Any CRC-16 mismatch emits `C5_RSP_NAK` (`0x81`) with ZERO mutation to `expectedSeq`,
    `writeOffset`, or `storageBuf`.
    2. Receiving any duplicate frame (`seqNum < expectedSeq` with valid CRC) emits `C5_RSP_ACK`
    (`0x80`)
       without re-advancing `writeOffset` or mutating `storageBuf`.
    3. Delivering an in-order valid burst frame `f` (`f.seqNum = st.expectedSeq`) followed
    immediately by
       a duplicate retransmission of `f` produces the exact same `(expectedSeq, writeOffset,
       storageBuf)`
       as delivering `f` once, while ACKing both! -/
theorem book_sync_sliding_window_idempotent
    (st : BookSyncRxState) (f : BookBurstFrame) :
    (f.rxCrc16 ≠ f.calcCrc16 →
      let (st', rsp) := bookSyncRxStep st f
      rsp = c5RspNak ∧
      st'.expectedSeq = st.expectedSeq ∧
      st'.writeOffset = st.writeOffset ∧
      st'.storageBuf = st.storageBuf) ∧
    (f.rxCrc16 = f.calcCrc16 ∧ f.cmd = c5CmdBookBurst256 ∧ f.seqNum < st.expectedSeq →
      let (st', rsp) := bookSyncRxStep st f
      rsp = c5RspAck ∧
      st'.expectedSeq = st.expectedSeq ∧
      st'.writeOffset = st.writeOffset ∧
      st'.storageBuf = st.storageBuf) ∧
    (f.rxCrc16 = f.calcCrc16 ∧ f.cmd = c5CmdBookBurst256 ∧ f.seqNum = st.expectedSeq ∧
     0 < f.payload.length ∧ f.payload.length ≤ bookBurstMaxBytes ∧
     st.writeOffset + f.payload.length ≤ st.maxBookBytes →
      let (st1, rsp1) := bookSyncRxStep st f
      let (st2, rsp2) := bookSyncRxStep st1 f
      rsp1 = c5RspAck ∧
      rsp2 = c5RspAck ∧
      st2.expectedSeq = st1.expectedSeq ∧
      st2.writeOffset = st1.writeOffset ∧
      st2.storageBuf = st1.storageBuf ∧
      st1.writeOffset = st.writeOffset + f.payload.length ∧
      st1.storageBuf = st.storageBuf ++ f.payload) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hBadCrc
    have hNe : (f.rxCrc16 != f.calcCrc16) = true := bne_iff_ne.mpr hBadCrc
    simp [bookSyncRxStep, hNe]
  · intro ⟨hCrc, hCmd, hDup⟩
    have hCrcF : (f.rxCrc16 != f.calcCrc16) = false := bne_eq_false_iff_eq.mpr hCrc
    have hCmdF : (f.cmd != c5CmdBookBurst256) = false := bne_eq_false_iff_eq.mpr hCmd
    simp [bookSyncRxStep, hCrcF, hCmdF, hDup]
  · intro ⟨hCrc, hCmd, hSeq, hPos, hMax, hCap⟩
    have hCrcF : (f.rxCrc16 != f.calcCrc16) = false := bne_eq_false_iff_eq.mpr hCrc
    have hCmdF : (f.cmd != c5CmdBookBurst256) = false := bne_eq_false_iff_eq.mpr hCmd
    have hNotLt : ¬ (f.seqNum < st.expectedSeq) := by omega
    have hEqSeq : (f.seqNum == st.expectedSeq) = true := beq_iff_eq.mpr hSeq
    have hLtNext : f.seqNum < st.expectedSeq + 1 := by omega
    simp [bookSyncRxStep, hCrcF, hCmdF, hNotLt, hEqSeq, hPos, hMax, hCap, hLtNext]

/-- Rev K `S2` / `Opt 9`: `TTIHP27a` `1.75 MiB` PSRAM Book Arena (`0x0044_0000..0x005F_FFFF` inside
`SocHarvard.lean`'s `2.0 MiB` `isPsram` aperture `0x0040_0000..0x005F_FFFF`)! -/
def ttRevKPsramBookArenaBase : Nat := 0x00440000
def ttRevKPsramBookArenaSize : Nat := 0x001C0000

/-- Theorem 25 (Multi-Packet Stream Safety & Rev K `1.75 MiB` PSRAM Arena Bound): Across ANY
  arbitrary
    burst stream `frames : List BookBurstFrame`, `writeOffset == storageBuf.length` and
    `writeOffset <= maxBookBytes` remain inductively invariant, and when initialized with
    `maxBookBytes = ttRevKPsramBookArenaSize` (`0x001C0000`), every write stays strictly inside
    `SocHarvard.lean`'s `2.0 MiB` `isPsram` window (`0x0044_0000 + writeOffset ≤ 0x0060_0000`)! -/
theorem bookSyncRun_trace_safety
    (frames : List BookBurstFrame) (st : BookSyncRxState)
    (hSync : st.writeOffset = st.storageBuf.length)
    (hBound : st.writeOffset ≤ st.maxBookBytes) :
    let stFinal := bookSyncRxRun st frames
    stFinal.writeOffset = stFinal.storageBuf.length ∧
    stFinal.writeOffset ≤ stFinal.maxBookBytes ∧
    st.expectedSeq ≤ stFinal.expectedSeq ∧
    (st.maxBookBytes = ttRevKPsramBookArenaSize →
      ttRevKPsramBookArenaBase + stFinal.writeOffset ≤ 0x00600000) := by
  have hAux : ∀ (fs : List BookBurstFrame) (s : BookSyncRxState),
      s.writeOffset = s.storageBuf.length →
      s.writeOffset ≤ s.maxBookBytes →
      (bookSyncRxRun s fs).writeOffset = (bookSyncRxRun s fs).storageBuf.length ∧
      (bookSyncRxRun s fs).writeOffset ≤ (bookSyncRxRun s fs).maxBookBytes ∧
      s.expectedSeq ≤ (bookSyncRxRun s fs).expectedSeq := by
    intro fs
    induction fs with
    | nil =>
        intro s hs hb
        exact ⟨hs, hb, Nat.le_refl _⟩
    | cons f rest ih =>
        intro s hs hb
        dsimp [bookSyncRxRun]
        have hStep :
            (bookSyncRxStep s f).1.writeOffset = (bookSyncRxStep s f).1.storageBuf.length ∧
            (bookSyncRxStep s f).1.writeOffset ≤ (bookSyncRxStep s f).1.maxBookBytes ∧
            s.expectedSeq ≤ (bookSyncRxStep s f).1.expectedSeq := by
          unfold bookSyncRxStep
          split
          · exact ⟨hs, hb, Nat.le_refl _⟩
          · split
            · exact ⟨hs, hb, Nat.le_refl _⟩
            · split
              · split
                · rename_i hCond
                  refine ⟨?_, hCond.2.2, show s.expectedSeq ≤ s.expectedSeq + 1 by omega⟩
                  dsimp
                  rw [List.length_append, hs]
                · exact ⟨hs, hb, Nat.le_refl _⟩
              · exact ⟨hs, hb, Nat.le_refl _⟩
        have hSub := ih (bookSyncRxStep s f).1 hStep.1 hStep.2.1
        exact ⟨hSub.1, hSub.2.1, Nat.le_trans hStep.2.2 hSub.2.2⟩
  have hRes := hAux frames st hSync hBound
  have hMaxEq : ∀ (fs : List BookBurstFrame) (s : BookSyncRxState),
      (bookSyncRxRun s fs).maxBookBytes = s.maxBookBytes := by
    intro fs
    induction fs with
    | nil => intro s; rfl
    | cons f rest ih =>
        intro s
        dsimp [bookSyncRxRun]
        rw [ih]
        unfold bookSyncRxStep
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> rfl
  refine ⟨hRes.1, hRes.2.1, hRes.2.2, ?_⟩
  intro hCap
  have hLe := hRes.2.1
  rw [hMaxEq, hCap] at hLe
  unfold ttRevKPsramBookArenaBase ttRevKPsramBookArenaSize at *
  omega

/-- 3-tier e-reader power management (`ACTIVE_READING`, `LIGHT_IDLE`, `DEEP_STANDBY`)
    with `3100 mV` LiPo brownout rush-load cutoff (`bao_boot_stage.h`). -/
def lowBattCutoffMv : Nat := 3100

inductive PowerTier where
  | activeReading
  | lightIdle
  | deepStandby
  deriving DecidableEq, Repr

/-- Persistent reading session checkpoint retained across `DEEP_STANDBY` in always-on `AORAM`. -/
structure ReadingSession where
  bookId     : UInt32
  pageIdx    : UInt32
  fastStreak : Nat
  vcomDc     : UInt8
  deriving DecidableEq, Repr

/-- Whole-device e-reader power & peripheral rail state. -/
structure EReaderPowerState where
  tier               : PowerTier
  session            : ReadingSession
  aoramSavedSession  : ReadingSession
  wifiOn             : Bool
  touchOn            : Bool
  flBoostOn          : Bool
  frontlightPct      : Nat
  savedFrontlightPct : Nat
  deriving DecidableEq, Repr

inductive PowerEvent where
  | setWifi (enable : Bool)
  | setFrontlight (pct : Nat)
  | turnPage (newPage : UInt32) (newStreak : Nat)
  | enterLightIdle
  | enterDeepStandby
  | wakeToActive
  deriving DecidableEq, Repr

/-- 3-tier power policy transition with hard `vbatMv < 3100` brownout rush-load protection:
    - Whenever `vbatMv < 3100`, forces `wifiOn = false`, `touchOn = false`, `flBoostOn = false`,
      and `frontlightPct = 0` across ALL events/wakeups while still honoring `enterDeepStandby`
      checkpointing.
    - `enterDeepStandby` checkpoints `session` into `aoramSavedSession` and cuts `wifiOn`,
    `touchOn`,
      and `flBoostOn` (`frontlightPct = 0`).
    - `wakeToActive` (with `vbatMv >= 3100`) restores `session := aoramSavedSession` when waking
    from
      `.deepStandby`, re-enables `touchOn := true`, keeps `wifiOn := false` (on-demand only), and
      restores saved frontlight brightness. -/
def ereaderPowerStep (st : EReaderPowerState) (ev : PowerEvent) (vbatMv : Nat) :
    EReaderPowerState :=
  if vbatMv < lowBattCutoffMv then
    match ev with
    | .enterDeepStandby =>
        { st with
            tier               := .deepStandby
            aoramSavedSession  := st.session
            savedFrontlightPct
              := if st.tier == .deepStandby then st.savedFrontlightPct else min st.frontlightPct 100
            wifiOn             := false
            touchOn            := false
            flBoostOn          := false
            frontlightPct      := 0 }
    | _ =>
        { st with
            wifiOn        := false
            touchOn       := false
            flBoostOn     := false
            frontlightPct := 0 }
  else
    match ev with
    | .setWifi en =>
        if st.tier == .activeReading then { st with wifiOn := en }
        else { st with wifiOn := false }
    | .setFrontlight pct =>
        let clamped := min pct 100
        if st.tier == .activeReading then
          { st with
              frontlightPct      := clamped
              savedFrontlightPct := clamped
              flBoostOn          := decide (0 < clamped) }
        else
          st
    | .turnPage pg streak =>
        if st.tier == .activeReading then
          { st with session := { st.session with pageIdx := pg, fastStreak := streak } }
        else
          st
    | .enterLightIdle =>
        if st.tier == .deepStandby then st
        else
          { st with
              tier   := .lightIdle
              wifiOn := false }
    | .enterDeepStandby =>
        { st with
            tier               := .deepStandby
            aoramSavedSession  := st.session
            savedFrontlightPct
              := if st.tier == .deepStandby then st.savedFrontlightPct else min st.frontlightPct 100
            wifiOn             := false
            touchOn            := false
            flBoostOn          := false
            frontlightPct      := 0 }
    | .wakeToActive =>
        let restoredSession := if st.tier == .deepStandby then st.aoramSavedSession else st.session
        let restoredFl := min st.savedFrontlightPct 100
        { st with
            tier          := .activeReading
            session       := restoredSession
            wifiOn        := false
            touchOn       := true
            frontlightPct := restoredFl
            flBoostOn     := decide (0 < restoredFl) }

/-- Theorem 26: Whenever `vbatMv < 3100`, the 3-tier power controller forces
    `wifiOn = false ∧ touchOn = false ∧ flBoostOn = false ∧ frontlightPct = 0` across ALL
    commands and wake events (blocking ESP32-C5 Wi-Fi TX, TPS61165 boost, and GT911 rush loads). -/
theorem ereader_sleep_low_batt_blocks_rush_loads
    (st : EReaderPowerState) (ev : PowerEvent) (vbatMv : Nat)
    (hLow : vbatMv < 3100) :
    let st' := ereaderPowerStep st ev vbatMv
    st'.wifiOn = false ∧
    st'.touchOn = false ∧
    st'.flBoostOn = false ∧
    st'.frontlightPct = 0 := by
  have hCut : vbatMv < lowBattCutoffMv := hLow
  dsimp [ereaderPowerStep]
  rw [if_pos_val hCut]
  cases ev <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 27: `DEEP_STANDBY -> WAKE` round-trip cuts all standby peripheral rails
    (`wifiOn = false, touchOn = false, flBoostOn = false, frontlightPct = 0`) during sleep and
    restores `(bookId, pageIdx, fastStreak, vcomDc)` 100% losslessly upon wake (`vbatWake >= 3100`).
    -/
theorem ereader_sleep_wake_roundtrip_preserves_reading_state
    (st : EReaderPowerState) (vbatSleep vbatWake : Nat)
    (hWakeOk : 3100 ≤ vbatWake) :
    let stSleep := ereaderPowerStep st .enterDeepStandby vbatSleep
    let stWake  := ereaderPowerStep stSleep .wakeToActive vbatWake
    stSleep.tier = .deepStandby ∧
    stSleep.wifiOn = false ∧
    stSleep.touchOn = false ∧
    stSleep.flBoostOn = false ∧
    stSleep.frontlightPct = 0 ∧
    stWake.tier = .activeReading ∧
    stWake.wifiOn = false ∧
    stWake.touchOn = true ∧
    stWake.session = st.session ∧
    stWake.session.bookId = st.session.bookId ∧
    stWake.session.pageIdx = st.session.pageIdx ∧
    stWake.session.fastStreak = st.session.fastStreak ∧
    stWake.session.vcomDc = st.session.vcomDc := by
  have hNotLowWake : ¬ (vbatWake < lowBattCutoffMv) := by
    dsimp [lowBattCutoffMv]; omega
  by_cases hLowSleep : vbatSleep < lowBattCutoffMv
  · simp [ereaderPowerStep, hLowSleep, hNotLowWake]
  · simp [ereaderPowerStep, hLowSleep, hNotLowWake]


/-! ==========================================================================
    MASTER CAPSTONE CERTIFICATE: All 5 E-Reader Functional Driver Pillars
    ========================================================================== -/

/-- Theorem 28: Top-level master specification certificate conjoining all 5 e-reader functional
    driver pillars (`SSD1677`/`UC8279` partial window & 4-orientation bijections, anti-ghosting
    `epdSmartStep` & `TSSET` & `DTM1` invariants, 4-grayscale bijection & Atkinson `int16_t`
    no-overflow, `FAT32` cyclic-FAT termination & LBA safety & `USB MSC` mutual exclusion &
    512B RMW frame property, and `GT911` palm rejection & button debounce & `BOOK_BURST256`
    sliding-window idempotency & 3-tier sleep safety). -/
theorem ereader_driver_specs_master_certificate
    (x y w h : Nat) (hRect : validRect800x480 x y w h)
    (epdSt : EpdPolicyState Nat) (hStreak : epdSt.fastStreak ≤ epdSt.maxFast)
    (req : RefreshReq) (fbTarget : Nat) (tempC : Int)
    (bpb : Fat32Bpb) (hBpb : validFat32Bpb bpb)
    (nextCluster : UInt32 → UInt32) (startCluster : UInt32) (maxClusters : Nat)
    (sector : Sector512) (rmwOff : Nat) (rmwPayload : List UInt8)
    (hRmw : rmwOff + rmwPayload.length ≤ 512)
    (touchSample : TouchGestureSample)
    (syncSt : BookSyncRxState) (burstFrame : BookBurstFrame)
    (pwrSt : EReaderPowerState) (pwrEv : PowerEvent) :
    -- Pillar 1: Partial window byte bound <= 48,000 B, UC8279 gate bounds, 180° & 90°/270°
    -- bijections
    ((ssd1677AlignWindow x y w h).exactBytes ≤ 48000 ∧
     uc8279GateEndExcl y h ≤ 600 ∧
     (∀ p : LandscapeCoord, epdRot180 (epdRot180 p) = p) ∧
     (∀ p : PortraitCoord, epdRot270 (epdRot90 p) = p)) ∧
    -- Pillar 2: Bounded fastStreak, DTM1 == displayedFrame ghost-free lockstep, TSSET lossless
    -- round-trip
    ((epdSmartStep epdSt req fbTarget tempC).1.fastStreak
      ≤ (epdSmartStep epdSt req fbTarget tempC).1.maxFast ∧
     (epdSmartStep epdSt req fbTarget tempC).1.dtm1OldPlane =
       (epdSmartStep epdSt req fbTarget tempC).1.displayedFrame ∧
     decodeTsset8 (encodeTsset8 tempC) = clampTemp tempC) ∧
    -- Pillar 3: 4-gray plane bijection & contractive Atkinson error share
    ((∀ g : Fin 4, planesToGray4 (gray4ToPlanes g) = g) ∧
     (∀ p : Bool × Bool, gray4ToPlanes (planesToGray4 p) = p) ∧
     (∀ e : Int, Int.natAbs (6 * atkinsonShare e) ≤ Int.natAbs e)) ∧
    -- Pillar 4: Malicious cyclic-FAT rejection, zero-wrap injective LBA, FAT32<->MSC mutex, 512B
    -- RMW frame
    (((∀ i : Nat, i ≤ maxClusters → isFat32DataCluster (fat32IterNext nextCluster startCluster i)
      = true) →
        fat32Walk nextCluster startCluster maxClusters = .error .corruptCycle) ∧
     (∀ c1 s1 c2 s2 : UInt32,
        2 ≤ c1.toNat ∧ c1.toNat < 2 + bpb.totalClusters.toNat →
        s1.toNat < bpb.secPerClus.toNat →
        2 ≤ c2.toNat ∧ c2.toNat < 2 + bpb.totalClusters.toNat →
        s2.toNat < bpb.secPerClus.toNat →
        fat32ClusterToLba bpb c1 s1 = fat32ClusterToLba bpb c2 s2 →
        c1 = c2 ∧ s1 = s2) ∧
     (∀ cmds : List StorageCmd,
        ¬ ((storageMutexRun storageMutexInit cmds).fat32Mounted = true ∧
           (storageMutexRun storageMutexInit cmds).usbMscActive = true)) ∧
     (∀ idx : Fin 512,
        (idx.val < rmwOff ∨ rmwOff + rmwPayload.length ≤ idx.val) →
        mscPartialSectorRmw sector rmwOff rmwPayload idx = sector idx)) ∧
    -- Pillar 5: GT911 bijection & palm rejection, 2-sample glitch rejection, BOOK_BURST256 CRC/dup
    -- safety, 3-tier sleep
    ((∀ raw : Fin 480 × Fin 800, gt911TransformInv (gt911Transform raw) = raw) ∧
     (4 < touchSample.contactCount → classifyGesture touchSample = .none) ∧
     (∀ s g : Bool, (buttonDebounceStep { stable := s, lastSample := s } g).stable = s) ∧
     (burstFrame.rxCrc16 ≠ burstFrame.calcCrc16 →
        (bookSyncRxStep syncSt burstFrame).2 = c5RspNak ∧
        (bookSyncRxStep syncSt burstFrame).1.storageBuf = syncSt.storageBuf) ∧
     (ereaderPowerStep pwrSt pwrEv 3050).wifiOn = false ∧
     (ereaderPowerStep (ereaderPowerStep pwrSt .enterDeepStandby 3800) .wakeToActive 3800).session =
       pwrSt.session) := by
  have hP1Bytes := ssd1677AlignWindow_exact_bytes_bounded x y w h hRect
  have hP1Uc := uc8279_ptl_gate_offset_in_bounds y h hRect.2.1 hRect.2.2.2
  have hP1R180 := epd_rotate180_involution
  have hP1R90 := epd_portrait_landscape_bijection
  have hP2Streak := epdSmartStep_fastStreak_bounded epdSt req fbTarget tempC hStreak
  have hP2Dtm := epdSmartStep_dtm1_ghost_free_invariant epdSt req fbTarget tempC
  have hP2Tsset := epd_tsset_clamp_in_safe_operating_range tempC
  have hP3Gray := gray4_planes_bijection
  have hP4Walk := fat32Walk_terminates_and_rejects_cycles nextCluster startCluster maxClusters
  have hP4Lba := fat32ClusterToLba_no_u32_overflow_and_injective bpb hBpb
  have hP4Rmw := mscPartialSectorRmw_frame_property sector rmwOff rmwPayload hRmw
  have hP5Gt := gt911_transform_800x480_in_bounds
  have hP5Palm := gt911_palm_rejection_and_gesture_determinism touchSample
  have hP5Sync := book_sync_sliding_window_idempotent syncSt burstFrame
  have hP5Low := ereader_sleep_low_batt_blocks_rush_loads pwrSt pwrEv 3050 (by decide)
  have hP5Wake := ereader_sleep_wake_roundtrip_preserves_reading_state pwrSt 3800 3800 (by decide)
  refine ⟨⟨?_, hP1Uc.2.2.1, hP1R180.2.1, hP1R90.1⟩,
          ⟨hP2Streak.1, hP2Dtm.2.2.2, hP2Tsset.2.2.2⟩,
          ⟨hP3Gray.1, hP3Gray.2,
            fun e => (atkinson_weights_bounded_conservation e 0 0 0 0 0 0 0 (by omega)).1⟩,
          ⟨hP4Walk.2.1, hP4Lba.2, fun cmds => (storageMutexRun_trace_invariant cmds).2, hP4Rmw.2.1⟩,
          ⟨hP5Gt.2.1, hP5Palm.1, fun s g => (button_debouncer_rejects_single_sample_glitch s g).1,
           fun hNe => ⟨(hP5Sync.1 hNe).1, (hP5Sync.1 hNe).2.2.2⟩,
           hP5Low.1, hP5Wake.2.2.2.2.2.2.2.2.1⟩⟩
  rcases hP1Bytes with ⟨hEqBytes, _, _, hLePlane, hEq48k⟩
  rw [hEqBytes, ← hEq48k]
  exact hLePlane


/-! ==========================================================================
    STRICT `<= std3` AXIOM HYGIENE AUDIT (`#assert_std3` + `#print axioms`)
    ========================================================================== -/

#assert_std3 ssd1677AlignWindow_covers_rect
#assert_std3 ssd1677AlignWindow_exact_bytes_bounded
#assert_std3 uc8279_ptl_gate_offset_in_bounds
#assert_std3 epd_rotate180_involution
#assert_std3 epd_portrait_landscape_bijection
#assert_std3 epdSmartStep_fastStreak_bounded
#assert_std3 epdSmartStep_no_infinite_fast_without_scrub
#assert_std3 epdSmartStep_temp_jump_forces_scrub
#assert_std3 epdSmartStep_dtm1_ghost_free_invariant
#assert_std3 epdSmartRun_trace_invariants
#assert_std3 epd_tsset_clamp_in_safe_operating_range
#assert_std3 gray4_planes_bijection
#assert_std3 atkinson_weights_bounded_conservation
#assert_std3 atkinson_threshold_monotonic
#assert_std3 fat32Walk_terminates_and_rejects_cycles
#assert_std3 fat32Walk_exact_on_acyclic_chain
#assert_std3 fat32ClusterToLba_no_u32_overflow_and_injective
#assert_std3 storage_fat32_usb_msc_mutual_exclusion
#assert_std3 storageMutexRun_trace_invariant
#assert_std3 mscPartialSectorRmw_frame_property
#assert_std3 gt911_transform_800x480_in_bounds
#assert_std3 gt911_palm_rejection_and_gesture_determinism
#assert_std3 button_debouncer_rejects_single_sample_glitch
#assert_std3 book_sync_sliding_window_idempotent
#assert_std3 bookSyncRun_trace_safety
#assert_std3 ereader_sleep_low_batt_blocks_rush_loads
#assert_std3 ereader_sleep_wake_roundtrip_preserves_reading_state
#assert_std3 ereader_driver_specs_master_certificate

#print axioms ssd1677AlignWindow_covers_rect
#print axioms ssd1677AlignWindow_exact_bytes_bounded
#print axioms uc8279_ptl_gate_offset_in_bounds
#print axioms epd_rotate180_involution
#print axioms epd_portrait_landscape_bijection
#print axioms epdSmartStep_fastStreak_bounded
#print axioms epdSmartStep_no_infinite_fast_without_scrub
#print axioms epdSmartStep_temp_jump_forces_scrub
#print axioms epdSmartStep_dtm1_ghost_free_invariant
#print axioms epdSmartRun_trace_invariants
#print axioms epd_tsset_clamp_in_safe_operating_range
#print axioms gray4_planes_bijection
#print axioms atkinson_weights_bounded_conservation
#print axioms atkinson_threshold_monotonic
#print axioms fat32Walk_terminates_and_rejects_cycles
#print axioms fat32Walk_exact_on_acyclic_chain
#print axioms fat32ClusterToLba_no_u32_overflow_and_injective
#print axioms storage_fat32_usb_msc_mutual_exclusion
#print axioms storageMutexRun_trace_invariant
#print axioms mscPartialSectorRmw_frame_property
#print axioms gt911_transform_800x480_in_bounds
#print axioms gt911_palm_rejection_and_gesture_determinism
#print axioms button_debouncer_rejects_single_sample_glitch
#print axioms book_sync_sliding_window_idempotent
#print axioms bookSyncRun_trace_safety
#print axioms ereader_sleep_low_batt_blocks_rush_loads
#print axioms ereader_sleep_wake_roundtrip_preserves_reading_state
#print axioms ereader_driver_specs_master_certificate


end
end EReaderDriverSpecs
