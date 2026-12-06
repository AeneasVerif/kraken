module

public import LeanQbe.T.WPGen
public import LeanQbe.T.Wf
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas

/-!
# Track S1: IR-Level MMIO, DMA Buffer Handoffs, & Trace Temporal Combinators (`MmioLib`)

Models memory-mapped I/O (`mmio_read8/32/64`, `mmio_write8/32/64`) and separation-logic DMA
ownership transfers (`dma_submit` / `mGive`, `dma_complete` / `mRecv`) over untouched
10-constructor `Expr` via world-parameterized `WPGen` (`W := IoTrace`):

* `IoWidth`, `IoEvent`, `IoTrace`, and `ObsSem.io : ObsSem IoTrace`.
* `ObsSem.io_mono` and `ObsSem.io_frameInv`: pure RAM functions proved against standard `Func.wp`
  automatically preserve any trace invariant `R : IoTrace → Prop` (`Func.wp_lift_io`).
* `IoDeviceSpec`: abstract device specification governing admissible MMIO reads/writes and DMA
  buffer completions.
* `MmioLib`: extern call specifications (`mmioReadSpec`, `mmioWriteSpec`, `dmaSubmitSpec`,
  `dmaCompleteSpec`, `WpEnvG.mmioEnv`) using Kraken separation logic (`⋆`, `bytes`, `region`).
* Temporal trace predicates (`TraceAlways`, `TraceSuccessively`) for reactive I/O protocols.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.SemExt

/-- Byte-width tag for MMIO register accesses. -/
inductive IoWidth where
  | w8 | w16 | w32 | w64
  deriving DecidableEq, Repr

/-- Number of bytes transferred by an `IoWidth` access. -/
def IoWidth.bytes : IoWidth → Nat
  | .w8 => 1
  | .w16 => 2
  | .w32 => 4
  | .w64 => 8

/-- Bit-width of an `IoWidth` access. -/
def IoWidth.bits (w : IoWidth) : Nat := 8 * w.bytes

/-- Observable I/O & DMA trace event. -/
inductive IoEvent where
  | mmioRead (addr : BitVec 64) (w : IoWidth) (val : BitVec 64)
  | mmioWrite (addr : BitVec 64) (w : IoWidth) (val : BitVec 64)
  | dmaGive (base : BitVec 64) (payload : List UInt8)
  | dmaRecv (base : BitVec 64) (payload : List UInt8)
  deriving DecidableEq, Repr

/-- Finite chronological log of observable MMIO and DMA events. -/
abbrev IoTrace := List IoEvent

/-- `ObsSem` for S1 I/O verification: pure IR operations and RAM accesses leave `IoTrace`
unchanged; observable events are emitted exclusively by verified `MmioLib` extern calls. -/
def ObsSem.io : ObsSem IoTrace where
  onLet _ _ tr k := k tr
  onLoad _ _ tr k := k tr
  onStore _ _ tr k := k tr
  onJnz _ tr k := k tr
  onJump tr k := k tr

theorem ObsSem.io_mono : ObsSem.io.Mono where
  let_mono _ _ _ _ _ h hk := h _ hk
  load_mono _ _ _ _ _ h hk := h _ hk
  store_mono _ _ _ _ _ h hk := h _ hk
  jnz_mono _ _ _ _ h hk := h _ hk
  jump_mono _ _ _ h hk := h _ hk
  call_mono _ _ _ _ h hk := h _ hk
  exit_mono _ _ _ _ h hk := h _ hk

theorem ObsSem.io_frameInv (R : IoTrace → Prop) : ObsSem.io.FrameInv R where
  mono := ObsSem.io_mono
  let_frame _ _ _ h := h
  load_frame _ _ _ h := h
  store_frame _ _ _ h := h
  jnz_frame _ _ h := h
  jump_frame _ h := h
  call_frame _ _ h := h
  exit_frame _ _ h := h

/-- Any pure `Func.wp` derivation lifts automatically into `ObsSem.io` preserving the exact
current I/O trace `tr₀`. -/
theorem Func.wp_lift_io {Γ : Env} {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} (tr₀ : IoTrace) {Q : Post rs} {X : XPost}
    (hwp : f.wp Γ args m Q X) :
    f.wpGen ObsSem.io (WpEnvG.liftFrame (· = tr₀) Γ) args m tr₀
      (fun vs m' tr => Q vs m' ∧ tr = tr₀)
      (fun g cs xs m' tr => X g cs xs m' ∧ tr = tr₀) :=
  Func.wp_lift_frame (ObsSem.io_frameInv (· = tr₀)) hwf rfl hwp

/-! ## Temporal Trace Combinators (`GarageDoor` / `Erbsen Thesis`) -/

/-- Every event in `tr` satisfies `P`. -/
def TraceAlways (P : IoEvent → Prop) (tr : IoTrace) : Prop :=
  ∀ e ∈ tr, P e

/-- Every adjacent pair of events `(e₁, e₂)` in `tr` satisfies `R e₁ e₂`. -/
def TraceSuccessively (R : IoEvent → IoEvent → Prop) : IoTrace → Prop
  | [] | [_] => True
  | e₁ :: e₂ :: rest => R e₁ e₂ ∧ TraceSuccessively R (e₂ :: rest)

theorem TraceAlways.nil {P : IoEvent → Prop} : TraceAlways P [] :=
  fun _ h => nomatch h

theorem TraceAlways.append {P : IoEvent → Prop} {t₁ t₂ : IoTrace}
    (h₁ : TraceAlways P t₁) (h₂ : TraceAlways P t₂) : TraceAlways P (t₁ ++ t₂) := by
  intro e he
  cases List.mem_append.mp he with
  | inl h => exact h₁ e h
  | inr h => exact h₂ e h

theorem TraceAlways.singleton {P : IoEvent → Prop} {e : IoEvent} (h : P e) :
    TraceAlways P [e] := by
  intro x hx
  rcases List.mem_singleton.mp hx with rfl
  exact h

theorem TraceSuccessively.pair {R : IoEvent → IoEvent → Prop} {e₁ e₂ : IoEvent}
    (h : R e₁ e₂) : TraceSuccessively R [e₁, e₂] :=
  ⟨h, trivial⟩

/-! ## `MmioLib` Device Model & Separation-Logic DMA Handoffs -/

/-- Protocol specification for an external MMIO + DMA peripheral as a function of the history
`IoTrace`. -/
structure IoDeviceSpec where
  /-- Admissible MMIO read addresses and width, plus demonic return-value constraint. -/
  validRead : IoTrace → BitVec 64 → IoWidth → Prop
  readValOk : IoTrace → BitVec 64 → IoWidth → BitVec 64 → Prop
  /-- Admissible MMIO write `(addr, w, val)`. -/
  validWrite : IoTrace → BitVec 64 → IoWidth → BitVec 64 → Prop
  /-- Admissible DMA buffer submission (`mGive`) of `payload` at `base`. -/
  validDmaGive : IoTrace → BitVec 64 → List UInt8 → Prop
  /-- Possible device-written payload returned upon `dma_complete` (`mRecv`). -/
  dmaRecvRel : IoTrace → BitVec 64 → Nat → List UInt8 → Prop

/-- `MmioLib` symbol names matching C0 / assembly ABI extern stubs. -/
def symMmioRead8 : Sym := "mmio_read8"
def symMmioRead32 : Sym := "mmio_read32"
def symMmioRead64 : Sym := "mmio_read64"
def symMmioWrite8 : Sym := "mmio_write8"
def symMmioWrite32 : Sym := "mmio_write32"
def symMmioWrite64 : Sym := "mmio_write64"
def symDmaSubmit : Sym := "dma_submit"
def symDmaComplete : Sym := "dma_complete"

/-- Contract for `mmio_read{8,32,64}(addr : i64) -> i64`: RAM `m` is unchanged, `val` is masked to
`w.bits`, and `.mmioRead addr w val` is appended to `tr`. -/
def mmioReadSpec (dev : IoDeviceSpec) (w : IoWidth) : SpecG IoTrace [i64] [i64] :=
  fun (addr, ()) m tr Q _ =>
    dev.validRead tr addr w ∧
      ∀ val : BitVec 64, val.toNat < 2 ^ w.bits → dev.readValOk tr addr w val →
        Q (val, ()) m (tr ++ [.mmioRead addr w val])

/-- Contract for `mmio_write{8,32,64}(addr : i64, val : i64) -> []`: RAM `m` is unchanged and
`.mmioWrite addr w val` is appended to `tr`. -/
def mmioWriteSpec (dev : IoDeviceSpec) (w : IoWidth) : SpecG IoTrace [i64, i64] [] :=
  fun (addr, val, ()) m tr Q _ =>
    dev.validWrite tr addr w val ∧
      Q () m (tr ++ [.mmioWrite addr w val])

/-- Separation-logic `mGive` DMA submission contract `dma_submit(base : i64, len : i64) -> []`:
carves `bytes base payload` (`payload.length = len.toNat`) out of CPU RAM
`m =⋆ bytes base payload ⋆ m_rem`, handing ownership of those bytes to the DMA engine and
continuing with CPU RAM `m_rem`. -/
def dmaSubmitSpec (dev : IoDeviceSpec) : SpecG IoTrace [i64, i64] [] :=
  fun (base, len, ()) m tr Q _ =>
    ∃ (payload : List UInt8) (m_rem : Mem 64),
      payload.length = len.toNat ∧
      (m =⋆ bytes base payload ⋆ Eq m_rem) ∧
      dev.validDmaGive tr base payload ∧
      Q () m_rem (tr ++ [.dmaGive base payload])

/-- Separation-logic `mRecv` DMA completion contract `dma_complete(base : i64, len : i64) -> []`:
reclaims a `len.toNat`-byte DMA buffer disjoint from current CPU RAM `m`, restoring
`m' =⋆ bytes base payload' ⋆ Eq m` and logging `.dmaRecv base payload'`. -/
def dmaCompleteSpec (dev : IoDeviceSpec) : SpecG IoTrace [i64, i64] [] :=
  fun (base, len, ()) m tr Q _ =>
    (∀ payload' : List UInt8, payload'.length = len.toNat →
      dev.dmaRecvRel tr base len.toNat payload' →
      ∀ m' : Mem 64, (m' =⋆ bytes base payload' ⋆ Eq m) →
        Q () m' (tr ++ [.dmaRecv base payload']))

/-- Extend a base `WpEnvG IoTrace` with the `MmioLib` read/write/DMA extern contracts. -/
def WpEnvG.withMmio (dev : IoDeviceSpec) (Γ : WpEnvG IoTrace) : WpEnvG IoTrace where
  call f as bs :=
    if f == symMmioRead8 then
      if h : as = [i64] ∧ bs = [i64] then h.1 ▸ h.2 ▸ mmioReadSpec dev .w8 else Γ.call f as bs
    else if f == symMmioRead32 then
      if h : as = [i64] ∧ bs = [i64] then h.1 ▸ h.2 ▸ mmioReadSpec dev .w32 else Γ.call f as bs
    else if f == symMmioRead64 then
      if h : as = [i64] ∧ bs = [i64] then h.1 ▸ h.2 ▸ mmioReadSpec dev .w64 else Γ.call f as bs
    else if f == symMmioWrite8 then
      if h : as = [i64, i64] ∧ bs = [] then h.1 ▸ h.2 ▸ mmioWriteSpec dev .w8 else Γ.call f as bs
    else if f == symMmioWrite32 then
      if h : as = [i64, i64] ∧ bs = [] then h.1 ▸ h.2 ▸ mmioWriteSpec dev .w32 else Γ.call f as bs
    else if f == symMmioWrite64 then
      if h : as = [i64, i64] ∧ bs = [] then h.1 ▸ h.2 ▸ mmioWriteSpec dev .w64 else Γ.call f as bs
    else if f == symDmaSubmit then
      if h : as = [i64, i64] ∧ bs = [] then h.1 ▸ h.2 ▸ dmaSubmitSpec dev else Γ.call f as bs
    else if f == symDmaComplete then
      if h : as = [i64, i64] ∧ bs = [] then h.1 ▸ h.2 ▸ dmaCompleteSpec dev else Γ.call f as bs
    else Γ.call f as bs

theorem mmioReadSpec_mono (dev : IoDeviceSpec) (w : IoWidth)
    {args : Tup Val [i64]} {m : Mem 64} {tr : IoTrace}
    {Q₁ Q₂ : PostG IoTrace [i64]} {X₁ X₂ : XPostG IoTrace}
    (hQ : ∀ r m' tr', Q₁ r m' tr' → Q₂ r m' tr') :
    mmioReadSpec dev w args m tr Q₁ X₁ → mmioReadSpec dev w args m tr Q₂ X₂ := by
  rcases args with ⟨addr, ⟨⟩⟩
  exact fun ⟨hv, hk⟩ => ⟨hv, fun val hlt hok => hQ _ _ _ (hk val hlt hok)⟩

theorem mmioWriteSpec_mono (dev : IoDeviceSpec) (w : IoWidth)
    {args : Tup Val [i64, i64]} {m : Mem 64} {tr : IoTrace}
    {Q₁ Q₂ : PostG IoTrace []} {X₁ X₂ : XPostG IoTrace}
    (hQ : ∀ r m' tr', Q₁ r m' tr' → Q₂ r m' tr') :
    mmioWriteSpec dev w args m tr Q₁ X₁ → mmioWriteSpec dev w args m tr Q₂ X₂ := by
  rcases args with ⟨addr, val, ⟨⟩⟩
  exact fun ⟨hv, hk⟩ => ⟨hv, hQ _ _ _ hk⟩

end LeanQbe.T.SemExt
