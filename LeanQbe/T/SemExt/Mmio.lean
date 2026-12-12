module

public import LeanQbe.T.WPGen
public import LeanQbe.T.Wf
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.MemLemmas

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

/-- Zero-extend the low `w.bits` of `val` to 64 bits (matching narrow MMIO hardware stores). -/
def IoWidth.maskVal (w : IoWidth) (val : BitVec 64) : BitVec 64 :=
  (val.setWidth w.bits).setWidth 64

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
  callTable_mono _ _ _ _ _ _ h hk := h _ hk
  fnAddr_mono _ _ _ _ _ h hk := h _ hk
  callInd_mono _ _ _ _ h hk := h _ hk
  stackalloc_mono _ _ _ _ _ _ h hk := h _ hk
  ret_mono _ _ _ h hk := h _ hk
  exit_mono _ _ _ _ h hk := h _ hk

theorem ObsSem.io_frameInv (R : IoTrace → Prop) : ObsSem.io.FrameInv R where
  mono := ObsSem.io_mono
  let_frame _ _ _ h := h
  load_frame _ _ _ h := h
  store_frame _ _ _ h := h
  jnz_frame _ _ h := h
  jump_frame _ h := h
  call_frame _ _ h := h
  callTable_frame _ _ _ _ h := h
  fnAddr_frame _ _ _ h := h
  callInd_frame _ _ h := h
  stackalloc_frame _ _ _ _ h := h
  ret_frame _ h := h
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
  /-- Totality of `readValOk` whenever `validRead` holds (prevents vacuous `Q := False`). -/
  readValOk_nonempty :
    ∀ tr addr w, validRead tr addr w →
      ∃ val : BitVec 64, val.toNat < 2 ^ w.bits ∧ readValOk tr addr w val
  /-- Admissible MMIO write `(addr, w, val)`. -/
  validWrite : IoTrace → BitVec 64 → IoWidth → BitVec 64 → Prop
  /-- Admissible DMA buffer submission (`mGive`) of `payload` at `base`. -/
  validDmaGive : IoTrace → BitVec 64 → List UInt8 → Prop
  /-- Admissible DMA completion (`mRecv`) of `n` bytes at `base` after trace `tr`. -/
  validDmaRecv : IoTrace → BitVec 64 → Nat → Prop
  /-- Possible device-written payload returned upon `dma_complete` (`mRecv`). -/
  dmaRecvRel : IoTrace → BitVec 64 → Nat → List UInt8 → Prop
  /-- Totality of `dmaRecvRel` whenever `validDmaRecv` holds (prevents vacuous `Q := False`). -/
  dmaRecvRel_nonempty :
    ∀ tr base n, validDmaRecv tr base n →
      ∃ payload : List UInt8, payload.length = n ∧ dmaRecvRel tr base n payload

/-- `MmioLib` symbol names matching C0 / assembly ABI extern stubs. -/
def symMmioRead8 : Sym := "mmio_read8"
def symMmioRead16 : Sym := "mmio_read16"
def symMmioRead32 : Sym := "mmio_read32"
def symMmioRead64 : Sym := "mmio_read64"
def symMmioWrite8 : Sym := "mmio_write8"
def symMmioWrite16 : Sym := "mmio_write16"
def symMmioWrite32 : Sym := "mmio_write32"
def symMmioWrite64 : Sym := "mmio_write64"
def symDmaSubmit : Sym := "dma_submit"
def symDmaComplete : Sym := "dma_complete"

/-- Contract for `mmio_read{8,16,32,64}(addr : i64) -> i64`: RAM `m` is unchanged, `val` is masked
to `w.bits`, and `.mmioRead addr w val` is appended to `tr`. -/
def mmioReadSpec (dev : IoDeviceSpec) (w : IoWidth) : SpecG IoTrace [i64] [i64] :=
  fun (addr, ()) m tr Q _ =>
    dev.validRead tr addr w ∧
      ∀ val : BitVec 64, val.toNat < 2 ^ w.bits → dev.readValOk tr addr w val →
        Q (val, ()) m (tr ++ [.mmioRead addr w val])

/-- Contract for `mmio_write{8,16,32,64}(addr : i64, val : i64) -> []`: RAM `m` is unchanged,
`val` is truncated/zero-extended to `w.bits` (`w.maskVal val`), and
`.mmioWrite addr w (w.maskVal val)` is appended to `tr`. -/
def mmioWriteSpec (dev : IoDeviceSpec) (w : IoWidth) : SpecG IoTrace [i64, i64] [] :=
  fun (addr, val, ()) m tr Q _ =>
    let v := w.maskVal val
    dev.validWrite tr addr w v ∧
      Q () m (tr ++ [.mmioWrite addr w v])

/-- Separation-logic `mGive` DMA submission contract `dma_submit(base : i64, len : i64) -> []`:
requires `[base, base + len)` not to wrap around `2^64`, carves `bytes base payload`
(`payload.length = len.toNat`) out of CPU RAM `m =⋆ bytes base payload ⋆ Eq m_rem`, handing
ownership of those bytes to the DMA engine, and continues with CPU RAM `m_rem`. -/
def dmaSubmitSpec (dev : IoDeviceSpec) : SpecG IoTrace [i64, i64] [] :=
  fun (base, len, ()) m tr Q _ =>
    base.toNat + len.toNat ≤ 2 ^ 64 ∧
    ∃ (payload : List UInt8) (m_rem : Mem 64),
      payload.length = len.toNat ∧
      (m =⋆ bytes base payload ⋆ Eq m_rem) ∧
      dev.validDmaGive tr base payload ∧
      Q () m_rem (tr ++ [.dmaGive base payload])

/-- Separation-logic `mRecv` DMA completion contract `dma_complete(base : i64, len : i64) -> []`:
requires an admissible pending DMA completion (`dev.validDmaRecv tr base len.toNat`), no 64-bit
address wraparound (`base.toNat + len.toNat ≤ 2 ^ 64`), and disjointness of `[base, base + len)`
from current CPU RAM `m`, restoring `m' =⋆ bytes base payload' ⋆ Eq m` and logging
`.dmaRecv base payload'`. -/
def dmaCompleteSpec (dev : IoDeviceSpec) : SpecG IoTrace [i64, i64] [] :=
  fun (base, len, ()) m tr Q _ =>
    dev.validDmaRecv tr base len.toNat ∧
    base.toNat + len.toNat ≤ 2 ^ 64 ∧
    (∀ i < len.toNat, m[base + BitVec.ofNat 64 i]? = none) ∧
    (∀ payload' : List UInt8, payload'.length = len.toNat →
      dev.dmaRecvRel tr base len.toNat payload' →
      ∀ m' : Mem 64, (m' =⋆ bytes base payload' ⋆ Eq m) →
        Q () m' (tr ++ [.dmaRecv base payload']))

/-- Extend a base `WpEnvG IoTrace` with the `MmioLib` read/write/DMA extern contracts. -/
def WpEnvG.withMmio (dev : IoDeviceSpec) (Γ : WpEnvG IoTrace) : WpEnvG IoTrace where
  call f as bs :=
    if f == symMmioRead8 then
      if h : as = [i64] ∧ bs = [i64] then h.1 ▸ h.2 ▸ mmioReadSpec dev .w8 else Γ.call f as bs
    else if f == symMmioRead16 then
      if h : as = [i64] ∧ bs = [i64] then h.1 ▸ h.2 ▸ mmioReadSpec dev .w16 else Γ.call f as bs
    else if f == symMmioRead32 then
      if h : as = [i64] ∧ bs = [i64] then h.1 ▸ h.2 ▸ mmioReadSpec dev .w32 else Γ.call f as bs
    else if f == symMmioRead64 then
      if h : as = [i64] ∧ bs = [i64] then h.1 ▸ h.2 ▸ mmioReadSpec dev .w64 else Γ.call f as bs
    else if f == symMmioWrite8 then
      if h : as = [i64, i64] ∧ bs = [] then h.1 ▸ h.2 ▸ mmioWriteSpec dev .w8 else Γ.call f as bs
    else if f == symMmioWrite16 then
      if h : as = [i64, i64] ∧ bs = [] then h.1 ▸ h.2 ▸ mmioWriteSpec dev .w16 else Γ.call f as bs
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

theorem dmaSubmitSpec_mono (dev : IoDeviceSpec)
    {args : Tup Val [i64, i64]} {m : Mem 64} {tr : IoTrace}
    {Q₁ Q₂ : PostG IoTrace []} {X₁ X₂ : XPostG IoTrace}
    (hQ : ∀ r m' tr', Q₁ r m' tr' → Q₂ r m' tr') :
    dmaSubmitSpec dev args m tr Q₁ X₁ → dmaSubmitSpec dev args m tr Q₂ X₂ := by
  rcases args with ⟨base, len, ⟨⟩⟩
  rintro ⟨hfit, payload, m_rem, hlen, hsep, hval, hk⟩
  exact ⟨hfit, payload, m_rem, hlen, hsep, hval, hQ _ _ _ hk⟩

theorem dmaCompleteSpec_mono (dev : IoDeviceSpec)
    {args : Tup Val [i64, i64]} {m : Mem 64} {tr : IoTrace}
    {Q₁ Q₂ : PostG IoTrace []} {X₁ X₂ : XPostG IoTrace}
    (hQ : ∀ r m' tr', Q₁ r m' tr' → Q₂ r m' tr') :
    dmaCompleteSpec dev args m tr Q₁ X₁ → dmaCompleteSpec dev args m tr Q₂ X₂ := by
  rcases args with ⟨base, len, ⟨⟩⟩
  rintro ⟨hval, hfit, hunm, hk⟩
  exact ⟨hval, hfit, hunm, fun p hp hr m' hm' => hQ _ _ _ (hk p hp hr m' hm')⟩

/-! ## DMA Separation-Logic Disjointness & Non-Vacuity Witnesses (`S1-05`) -/

/-- Carving `bytes base payload` out of `m` leaves every byte `[base, base + payload.length)`
unmapped in the residual CPU RAM `m_rem`. -/
theorem unmapped_of_bytes_sep {base : BitVec 64} {payload : List UInt8}
    {m m_rem : Mem 64} (hsep : (m =⋆ bytes base payload ⋆ Eq m_rem)) :
    ∀ i < payload.length, m_rem[base + BitVec.ofNat 64 i]? = none := by
  rcases sep_iff.mp hsep with ⟨a, b, _, hinter, ha, hb⟩
  dsimp only [bytes] at ha
  subst ha hb
  intro i hi
  apply Std.ExtHashMap.getElem?_eq_none
  intro hmem
  have hin : base + BitVec.ofNat 64 i ∈ (payload.At base).inter m_rem := by
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
    exact ⟨(mem_At_iff payload base _).mpr ⟨i, hi, rfl⟩, hmem⟩
  rw [hinter] at hin
  exact Std.ExtHashMap.not_mem_empty hin

/-- Any `payload` placed at `base` over addresses unmapped in `m` forms a valid disjoint
separation-logic union `((payload.At base).union m =⋆ bytes base payload ⋆ Eq m)`. -/
theorem bytes_sep_of_unmapped {base : BitVec 64} {payload : List UInt8} {m : Mem 64}
    (hunmapped : ∀ i < payload.length, m[base + BitVec.ofNat 64 i]? = none) :
    ((payload.At base).union m =⋆ bytes base payload ⋆ Eq m) := by
  refine sep_iff.mpr ⟨payload.At base, m, rfl, ?_, rfl, rfl⟩
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  rcases (mem_At_iff payload base k).mp hk.1 with ⟨i, hi, rfl⟩
  have hnone := hunmapped i hi
  have hmem := hk.2
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hnone] at hmem
  cases hmem

/-- Constructive post-state witness for `dmaCompleteSpec`: whenever `dmaCompleteSpec` holds,
there exist an admissible `payload'` and a disjointly reclaimed `Mem 64` state `m'` satisfying
`Q () m' (tr ++ [.dmaRecv base payload'])`. -/
theorem dmaCompleteSpec_witness (dev : IoDeviceSpec) {base len : BitVec 64}
    {m : Mem 64} {tr : IoTrace} {Q : PostG IoTrace []} {X : XPostG IoTrace}
    (h : dmaCompleteSpec dev (base, len, ()) m tr Q X) :
    ∃ (payload' : List UInt8) (m' : Mem 64),
      payload'.length = len.toNat ∧
      dev.dmaRecvRel tr base len.toNat payload' ∧
      (m' =⋆ bytes base payload' ⋆ Eq m) ∧
      Q () m' (tr ++ [.dmaRecv base payload']) := by
  rcases h with ⟨hval, _, hunmapped, hk⟩
  obtain ⟨payload', hlen, hrel⟩ := dev.dmaRecvRel_nonempty tr base len.toNat hval
  have hsep := bytes_sep_of_unmapped (base := base) (payload := payload') (m := m)
    (fun i hi => hunmapped i (hlen ▸ hi))
  exact ⟨payload', (payload'.At base).union m, hlen, hrel, hsep, hk payload' hlen hrel _ hsep⟩

/-- Non-vacuity of `dmaCompleteSpec`: it can never certify `Q := False`. -/
theorem dmaCompleteSpec_not_false (dev : IoDeviceSpec) (args : Tup Val [i64, i64])
    (m : Mem 64) (tr : IoTrace) (X : XPostG IoTrace) :
    ¬ dmaCompleteSpec dev args m tr (fun _ _ _ => False) X := by
  rcases args with ⟨base, len, ⟨⟩⟩
  intro h
  obtain ⟨_, _, _, _, _, hfalse⟩ := dmaCompleteSpec_witness dev h
  exact hfalse

/-- Non-vacuity of `mmioReadSpec`: it can never certify `Q := False`. -/
theorem mmioReadSpec_not_false (dev : IoDeviceSpec) (w : IoWidth) (args : Tup Val [i64])
    (m : Mem 64) (tr : IoTrace) (X : XPostG IoTrace) :
    ¬ mmioReadSpec dev w args m tr (fun _ _ _ => False) X := by
  rcases args with ⟨addr, ⟨⟩⟩
  rintro ⟨hv, hk⟩
  obtain ⟨val, hlt, hok⟩ := dev.readValOk_nonempty tr addr w hv
  exact hk val hlt hok

/-- Concrete deterministic loopback DMA peripheral (`zeroFillDmaDev`): accepts any DMA submission
at `devBase`, and allows `dma_complete` at `(devBase, n)` iff the last trace state is a single
in-flight `.dmaGive devBase tx` of exact length `n`, returning a zero-filled `n`-byte buffer. -/
def zeroFillDmaDev (devBase : BitVec 64) : IoDeviceSpec where
  validRead _ _ _ := False
  readValOk _ _ _ _ := False
  readValOk_nonempty _ _ _ h := False.elim h
  validWrite _ _ _ _ := False
  validDmaGive _ b _ := b = devBase
  validDmaRecv tr b n := b = devBase ∧ ∃ tx : List UInt8, tx.length = n ∧ tr = [.dmaGive devBase tx]
  dmaRecvRel tr b n rx :=
    b = devBase ∧ rx = List.replicate n 0 ∧
      ∃ tx : List UInt8, tx.length = n ∧ tr = [.dmaGive devBase tx]
  dmaRecvRel_nonempty _ _ n := fun ⟨hb, tx, htx, htr⟩ =>
    ⟨List.replicate n 0, List.length_replicate, hb, rfl, tx, htx, htr⟩

/-- Closed IR function performing a full `dma_submit` → `dma_complete` ownership handoff. -/
def dmaHandoffFn : Func [i64, i64] [] :=
  fun _ _ (base, len, ()) =>
    .call symDmaSubmit (as := [i64, i64]) (bs := []) (.var base, .var len, ()) fun () =>
    .call symDmaComplete (as := [i64, i64]) (bs := []) (.var base, .var len, ()) fun () =>
    .ret ()

/-- Empty fallback `WpEnvG IoTrace` rejecting unknown callees. -/
def closedIoEnv : WpEnvG IoTrace where
  call _ _ _ _ _ _ _ _ := False

/-- Explicit end-to-end non-vacuity witness (`<= std3`): executing `dmaHandoffFn` on concrete
4-byte buffer `[1, 2, 3, 4]` at `0x1000#64` (`m₀ := ([1, 2, 3, 4] : List UInt8).At 0x1000#64`)
succeeds under `zeroFillDmaDev 0x1000#64` AND produces a concrete inhabited post-state `m'`
satisfying `(m' =⋆ bytes 0x1000#64 [0, 0, 0, 0] ⋆ Eq ∅)` (ruling out `Q := False`). -/
theorem dmaHandoffFn_nonvacuous_witness :
    let base : BitVec 64 := 0x1000#64
    let len : BitVec 64 := 4#64
    let tx : List UInt8 := [1, 2, 3, 4]
    let rx : List UInt8 := [0, 0, 0, 0]
    let m₀ : Mem 64 := tx.At base
    let Γ := WpEnvG.withMmio (zeroFillDmaDev base) closedIoEnv
    dmaHandoffFn.wpGen ObsSem.io Γ (base, len, ()) m₀ []
      (fun () m' tr =>
        (m' =⋆ bytes base rx ⋆ Eq (∅ : Mem 64)) ∧
        tr = [.dmaGive base tx, .dmaRecv base rx])
      (fun _ _ _ _ _ => False) ∧
    ¬ dmaHandoffFn.wpGen ObsSem.io Γ (base, len, ()) m₀ []
      (fun _ _ _ => False) (fun _ _ _ _ _ => False) := by
  dsimp only
  have hsep₀ : (([1, 2, 3, 4] : List UInt8).At 0x1000#64 =⋆
      bytes 0x1000#64 [1, 2, 3, 4] ⋆ Eq (∅ : Mem 64)) := by
    rw [eq_empty_eq_emp, Std.ExtHashMap.sep_emp]; rfl
  have hwp : dmaHandoffFn.wpGen ObsSem.io
      (WpEnvG.withMmio (zeroFillDmaDev 0x1000#64) closedIoEnv)
      (0x1000#64, 4#64, ()) (([1, 2, 3, 4] : List UInt8).At 0x1000#64) []
      (fun () m' tr =>
        (m' =⋆ bytes 0x1000#64 [0, 0, 0, 0] ⋆ Eq (∅ : Mem 64)) ∧
        tr = [.dmaGive 0x1000#64 [1, 2, 3, 4], .dmaRecv 0x1000#64 [0, 0, 0, 0]])
      (fun _ _ _ _ _ => False) := by
    dsimp only [Func.wpGen, dmaHandoffFn, wpGen, ObsSem.io]
    refine ⟨fun () m₁ tr₁ => m₁ = ∅ ∧ tr₁ = [.dmaGive 0x1000#64 [1, 2, 3, 4]],
      fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
    · dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
        symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
        dmaSubmitSpec, zeroFillDmaDev]
      exact ⟨by decide, [1, 2, 3, 4], ∅, rfl, hsep₀, rfl, rfl, rfl⟩
    · rintro ⟨⟩ m₁ tr₁ ⟨rfl, rfl⟩
      refine ⟨fun () m₂ tr₂ =>
          (m₂ =⋆ bytes 0x1000#64 [0, 0, 0, 0] ⋆ Eq (∅ : Mem 64)) ∧
          tr₂ = [.dmaGive 0x1000#64 [1, 2, 3, 4], .dmaRecv 0x1000#64 [0, 0, 0, 0]],
        fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
      · dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
          symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
          symDmaComplete, dmaCompleteSpec, zeroFillDmaDev]
        refine ⟨⟨rfl, [1, 2, 3, 4], rfl, rfl⟩, by decide,
          fun i hi => unmapped_of_bytes_sep hsep₀ i hi, ?_⟩
        intro payload' _ hrel m' hm'
        rcases hrel with ⟨_, rfl, _⟩
        exact ⟨hm', rfl⟩
      · rintro ⟨⟩ _ _ h; exact h
  refine ⟨hwp, ?_⟩
  rintro ⟨P₁, _, hsub, hcont, _⟩
  dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
    symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
    dmaSubmitSpec] at hsub
  rcases hsub with ⟨_, payload, m_rem, _, _, _, hP₁⟩
  have hstep2 := hcont () m_rem [.dmaGive 0x1000#64 payload] hP₁
  rcases hstep2 with ⟨P₂, E₂, hcomp, hret, _⟩
  dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
    symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
    symDmaComplete] at hcomp
  obtain ⟨payload', m', _, _, _, hP₂⟩ := dmaCompleteSpec_witness (X := E₂) _ hcomp
  exact hret () m' _ hP₂

end LeanQbe.T.SemExt
