module

public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Amd64.Asm.JitImage
public import LeanQbe.T.Amd64.Asm.LayoutBridge

/-!
# SysV x86-64 Verified JIT Proof Bridge (`Amd64.Asm.JitBridge`)

Pure (zero FFI externs, `<= std3`) composition bridge connecting `LeanQbe.T.Amd64.Asm.JitImage`
(`J0`), `LeanQbe.T.Asm.Elf64Read`, and `LeanQbe.T.Amd64.Asm.LayoutBridge` (`CodeImageRefinesHost`,
`Host.ofLayout`, `LinkedCert`, `LinkedCertScc`) into end-to-end machine-level execution theorems
for the exact bytes in `img.text` and digest `img.digest` at ANY 64-bit mapping address `baseAddr`.

## JIT Trust Boundary & FFI Obligations (O1–O6)

Steps 1–4 of the JIT pipeline are proved in Lean (`<= std3`); the runtime loader (`bv_decide_qbe`
Phase `J1`) discharges the remaining host-side FFI obligations O1–O6:

- **O1 (Image provenance & integrity):** `img` is the verified `JitImage` produced from `ofAmd64`
  (or round-tripped through a relocation-free `.o` via `JitImage.ofObj` matching `img.digest` /
  `img.text` / `img.entries`).
- **O2 (RX mapping & readback):** The host maps `img.text` at `baseAddr` with `PROT_READ |
  PROT_EXEC` (W^X: `mmap(RW)` -> `memcpy` -> `mprotect(RX)`) and confirms exact byte identity via
  `memcmp` readback.
- **O3 (No address wraparound):** `baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64` (checked by
  the runtime before calling `baseAddr + entry.offset`).
- **O4 (SysV x86-64 ABI call frame):** Arguments reside in `rdi, rsi, rdx, rcx, r8, r9`, return
  value in `rax`, callee-saved `rbx, rbp, r12..r15` expected preserved, `(rsp + 8) % 16 = 0`, and
  return address `ra` stored at `[rsp]`.
- **O5 (Heap / stack / frame disjointness):** Input buffers, exclusive work arena (`ByteArray`),
  stack reservation `b`, and caller frame `R` satisfy the separation-logic precondition.
- **O6 (Hardware semantics):** The host CPU executes the decoded x86-64 instructions as modeled by
  `Kraken.X64.step1` (parametric over `DecodeRel`, ready for Intel XED narrowing via `.mono`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken Kraken.X64
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.Amd64
open LeanQbe.T.Asm

/-! ## 1. `JitImage` Equality, `JitCodeLoaded`, and `JitExecSpec` -/

/-- Two `JitImage`s with verified digests and identical `(arch, text, entries)` are equal
(including `digest`). -/
public theorem jitImage_eq_of_parts {img₁ img₂ : JitImage}
    (hdig₁ : img₁.verifyDigest = true) (hdig₂ : img₂.verifyDigest = true)
    (harch : img₁.arch = img₂.arch) (htext : img₁.text = img₂.text)
    (hent : img₁.entries = img₂.entries) : img₁ = img₂ := by
  cases img₁
  cases img₂
  simp only [JitImage.verifyDigest_eq_true_iff] at hdig₁ hdig₂
  dsimp only at harch htext hent
  subst harch; subst htext; subst hent
  congr
  exact hdig₁.trans hdig₂.symm

/-- Minimal host-loading predicate stating that an x86-64 `JitImage` `img` is mapped read-execute
at `baseAddr` (`baseAddr + img.text.size < 2^64`) with verified FNV-1a digest, unique labels,
byte-level `CodeImageRefinesHost DecodeRel` against `h : Kraken.X64.Host`, and exact entry
address agreement `Labels.label e.name = baseAddr + Int64.ofNat e.offset`. -/
public structure JitCodeLoaded
    (DecodeRel : DecodeRelType) (img : JitImage) (baseAddr : Int64) (h : _root_.Host) : Prop where
  arch_eq : img.arch = .x86_64
  digest_ok : img.verifyDigest = true
  fits_addr : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  layout_start : @Kraken.Layout.start _ _ h.layout = baseAddr
  labels_unique : @_root_.Host.LabelsUnique h
  refines_host : CodeImageRefinesHost DecodeRel h.prog h.layout img.text
  entry_addr : ∀ e ∈ img.entries,
    ∃ k : Nat, h.prog[k]? = some (.label e.name) ∧
      Kraken.Executable.sizeBefore h.exe k = e.offset ∧
      (letI := h; Labels.label e.name = baseAddr + Int64.ofNat e.offset)

/-- Monotonicity of `JitCodeLoaded` along any decoder refinement `DecodeRel₁ → DecodeRel₂`. -/
public theorem JitCodeLoaded.mono
    {DecodeRel₁ DecodeRel₂ : DecodeRelType}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {img : JitImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel₁ img baseAddr h) :
    JitCodeLoaded DecodeRel₂ img baseAddr h where
  arch_eq := hload.arch_eq
  digest_ok := hload.digest_ok
  fits_addr := hload.fits_addr
  layout_start := hload.layout_start
  labels_unique := hload.labels_unique
  refines_host := CodeImageRefinesHost.mono himpl hload.refines_host
  entry_addr := hload.entry_addr

/-- Every exported entry lookup `img.entry? entry = some off` resolves to exact address
`baseAddr + Int64.ofNat off` and is `x64Target.Defined` in `h`. -/
public theorem JitCodeLoaded.entry_label_eq
    {DecodeRel : DecodeRelType} {img : JitImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel img baseAddr h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label entry = baseAddr + Int64.ofNat off) ∧
    x64Target.Defined h entry := by
  have hmem := JitImage.entry?_mem img entry off hent
  obtain ⟨k, hk, _, hlbl⟩ := hload.entry_addr ⟨entry, off⟩ hmem
  exact ⟨hlbl, k, hk⟩

/-- `JitCodeLoaded` implies the canonical FNV-1a digest equality for `img`. -/
public theorem JitCodeLoaded.digest_eq
    {DecodeRel : DecodeRelType} {img : JitImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel img baseAddr h) :
    img.digest = JitImage.computeDigest .x86_64 img.text img.entries := by
  rw [← hload.arch_eq]
  exact (JitImage.verifyDigest_eq_true_iff img).mp hload.digest_ok

/-- Minimal SysV x86-64 JIT execution specification for calling exported symbol `entry` in `img`
mapped RX at `baseAddr`: witnesses a concrete `Kraken.X64.Host` `h` satisfying `JitCodeLoaded`,
entry offset `img.entry? entry = some off` (`off ≤ img.text.size`), exact entry PC
`Labels.label entry = baseAddr + Int64.ofNat off`, and `x64Target.FnSpec h entry spec bound nX`. -/
@[expose] public def JitExecSpec
    (DecodeRel : DecodeRelType) (img : JitImage) (baseAddr : Int64)
    (entry : String) {as rs : List Ty} (spec : Spec as rs) (bound nX : Nat) : Prop :=
  ∃ (h : _root_.Host) (off : Nat),
    JitCodeLoaded DecodeRel img baseAddr h ∧
    img.entry? entry = some off ∧
    off ≤ img.text.size ∧
    (letI := h; Labels.label entry = baseAddr + Int64.ofNat off) ∧
    x64Target.Defined h entry ∧
    x64Target.FnSpec h entry spec bound nX

/-- Monotonicity of `JitExecSpec` along any decoder refinement `DecodeRel₁ → DecodeRel₂`. -/
public theorem JitExecSpec.mono
    {DecodeRel₁ DecodeRel₂ : DecodeRelType}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {img : JitImage} {baseAddr : Int64} {entry : String} {as rs : List Ty}
    {spec : Spec as rs} {bound nX : Nat}
    (hexec : JitExecSpec DecodeRel₁ img baseAddr entry spec bound nX) :
    JitExecSpec DecodeRel₂ img baseAddr entry spec bound nX := by
  rcases hexec with ⟨h, off, hload, hent, hoff, hlbl, hdef, hfn⟩
  exact ⟨h, off, hload.mono himpl, hent, hoff, hlbl, hdef, hfn⟩

/-- Project any non-exiting `JitExecSpec` to a concrete Kraken x86-64 `Eventually (step1 h.exe)`
execution starting at the exact JIT function pointer `baseAddr + Int64.ofNat off`. -/
public theorem JitExecSpec.eventually_returns
    {DecodeRel : DecodeRelType} {img : JitImage} {baseAddr : Int64} {entry : String}
    {as rs : List Ty} {spec : Spec as rs} {bound nX : Nat}
    (hexec : JitExecSpec DecodeRel img baseAddr entry spec bound nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs}
    (hspec : spec args m Q (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : x64Target.ArgsIn args s)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 bound) bound ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    ∃ (h : _root_.Host) (off : Nat),
      JitCodeLoaded DecodeRel img baseAddr h ∧
      img.entry? entry = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st => st.pc = ra ∧
          (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
            st.data.regs.get64 r = s.regs.get64 r) ∧
          st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
          ∃ rets m', Q rets m' ∧ x64Target.RetsIn rets st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.get64 .rsp - BitVec.ofNat 64 bound) (bound + 8) ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  rcases hexec with ⟨h, off, hload, hent, hoff, hlbl, _, hfn⟩
  refine ⟨h, off, hload, hent, hoff, ?_⟩
  letI : _root_.Host := h
  rw [← hlbl]
  exact x64_of_returns (hh := h) hfn hspec s ra R hargs hsp hmem

/-! ## 2. Exact Label Correspondence for `lowerDirectives ... false` -/

private def asmItemMatchesDir : Directive → LowerAsmItem → Prop
  | .label l, .label l' => l = l'
  | .label _, _ => False
  | _, .label _ => False
  | _, _ => True

private inductive DirItemsMatch : List Directive → List LowerAsmItem → Prop
  | nil : DirItemsMatch [] []
  | cons {d it ds its} : asmItemMatchesDir d it → DirItemsMatch ds its →
      DirItemsMatch (d :: ds) (it :: its)

private theorem directiveToItem_matches (globalSet definedLabels : Std.HashSet String)
    (d : Directive) (it : LowerAsmItem)
    (h : directiveToItem globalSet definedLabels d = .ok it) :
    asmItemMatchesDir d it := by
  cases d with
  | label l =>
    simp only [directiveToItem, Except.ok.injEq] at h
    subst h
    rfl
  | byteArray bs =>
    simp only [directiveToItem, Except.ok.injEq] at h
    subst h
    trivial
  | word n e =>
    dsimp only [directiveToItem] at h
    simp only [bind, Except.bind] at h
    cases hew : encodeWordBytes n e with
    | error _ => rw [hew] at h; cases h
    | ok bs =>
      rw [hew] at h
      simp only [Except.ok.injEq] at h
      subst h
      trivial
  | instr ins =>
    dsimp only [directiveToItem] at h
    split at h
    · split at h
      · cases h
      · simp only [Except.ok.injEq] at h; subst h; trivial
    · cases hex : extractRelLabel? _ with
      | some sym =>
        rw [hex] at h; dsimp only at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h; subst h; trivial
      | none =>
        rw [hex] at h; simp only [bind, Except.bind] at h
        cases hev : evalConstInt _ with
        | error _ => rw [hev] at h; cases h
        | ok delta =>
          rw [hev] at h; simp only [Except.ok.injEq] at h; subst h; trivial
    · cases hex : extractRelLabel? _ with
      | some sym =>
        rw [hex] at h; dsimp only at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h; subst h; trivial
      | none =>
        rw [hex] at h; simp only [bind, Except.bind] at h
        cases hev : evalConstInt _ with
        | error _ => rw [hev] at h; cases h
        | ok delta =>
          rw [hev] at h; simp only [Except.ok.injEq] at h; subst h; trivial
    · cases hrip : ripAddrOfInstr? ins with
      | some a =>
        rw [hrip] at h; dsimp only at h
        cases hex : extractRelLabel? a.disp with
        | some sym =>
          rw [hex] at h; dsimp only at h
          split at h
          · cases h
          · simp only [Except.ok.injEq] at h; subst h; trivial
        | none =>
          rw [hex] at h; simp only [Except.ok.injEq] at h; subst h; trivial
      | none =>
        rw [hrip] at h; simp only [bind, Except.bind] at h
        cases hres : resolveNonBranchInstr _ ins with
        | error _ => rw [hres] at h; cases h
        | ok ri =>
          rw [hres] at h; simp only [Except.ok.injEq] at h; subst h; trivial

private theorem buildItemsAux_matches (globalSet definedLabels : Std.HashSet String) :
    ∀ (dirs : List Directive) (acc out : List LowerAsmItem),
      buildItemsAux globalSet definedLabels acc dirs = .ok out →
      ∃ tail, out = acc.reverse ++ tail ∧ DirItemsMatch dirs tail
  | [], acc, out, h => by
    simp only [buildItemsAux, Except.ok.injEq] at h
    exact ⟨[], by simpa using h.symm, .nil⟩
  | d :: rest, acc, out, h => by
    unfold buildItemsAux at h
    simp only [bind, Except.bind] at h
    cases hit : directiveToItem globalSet definedLabels d with
    | error _ => rw [hit] at h; cases h
    | ok it =>
      rw [hit] at h
      obtain ⟨tail, hout, hrel⟩ :=
        buildItemsAux_matches globalSet definedLabels rest (it :: acc) out h
      refine ⟨it :: tail, ?_, .cons (directiveToItem_matches globalSet definedLabels d it hit) hrel⟩
      rw [hout, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem progLabelOffsets_nonLabel_cons (d : Directive) (rest : List Directive)
    (li : LoweredItem) (itemsRest : List LoweredItem) (curPc : Nat)
    (hnl : ∀ l, d ≠ .label l) :
    progLabelOffsets (d :: rest) (li :: itemsRest) curPc =
      progLabelOffsets rest itemsRest (curPc + li.byteLen) := by
  cases d with
  | label l => exact (hnl l rfl).elim
  | byteArray _ => rfl
  | word _ _ => rfl
  | instr _ => rfl

private theorem lowerItemsAux_false_labels (isGlobal : String → Bool)
    (labelsMap : Std.HashMap String Nat) (codeEnd : Nat) :
    ∀ (dirs : List Directive) (pairs : List (LowerAsmItem × Bool))
      (curPc : Nat) (acc outItems : List LoweredItem)
      (lblAcc outLabels : List LoweredLabel),
      DirItemsMatch dirs (pairs.map Prod.fst) →
      lowerItemsAux (fun _ => false) isGlobal labelsMap codeEnd curPc acc lblAcc pairs =
        .ok (outItems, outLabels) →
      ∃ tailItems tailLabels,
        outItems = acc.reverse ++ tailItems ∧
        outLabels = lblAcc.reverse ++ tailLabels ∧
        tailLabels.map (fun l => (l.name, l.offset)) =
          progLabelOffsets dirs tailItems curPc
  | [], [], curPc, acc, outItems, lblAcc, outLabels, _, h => by
    unfold lowerItemsAux at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨[], [], by simpa using h.1.symm, by simpa using h.2.symm, rfl⟩
    · cases h
  | _ :: _, [], _, _, _, _, _, hm, _ => by cases hm
  | [], _ :: _, _, _, _, _, _, hm, _ => by cases hm
  | d :: rest, (it, near) :: pairsRest, curPc, acc, outItems, lblAcc, outLabels, hm, h => by
    cases hm with
    | cons hhd htl =>
      unfold lowerItemsAux at h
      cases it with
      | label l =>
        cases d with
        | label l' =>
          have hleq : l' = l := hhd
          subst hleq
          dsimp only [NopLen.ofNat?] at h
          let lbl : LoweredLabel := {
            name := l', offset := curPc, isGlobal := isGlobal l',
            isLocalBlock := !isGlobal l' && LeanQbe.T.PrintAlignCommon.isLocalLabel l'
          }
          obtain ⟨tailItems, tailLabels, houtI, houtL, hmap⟩ :=
            lowerItemsAux_false_labels isGlobal labelsMap codeEnd rest pairsRest curPc
              acc outItems (lbl :: lblAcc) outLabels htl h
          refine ⟨tailItems, lbl :: tailLabels, houtI, ?_, ?_⟩
          · rw [houtL, List.reverse_cons, List.append_assoc, List.singleton_append]
          · simp only [List.map_cons, progLabelOffsets, lbl, hmap]
        | byteArray _ | word _ _ | instr _ => cases hhd
      | fixed _ | rawData _ | relBranch _ _ _ _ | relImmBranch _ _ _
      | callSym _ _ | callImm _ | ripInstr _ _ _ =>
        have hnl : ∀ l, d ≠ .label l := by
          intro l hd; subst hd; cases hhd
        simp only [bind, Except.bind] at h
        cases hli : lowerNonLabelItem labelsMap curPc _ near with
        | error _ => rw [hli] at h; cases h
        | ok li =>
          rw [hli] at h
          obtain ⟨tailItems, tailLabels, houtI, houtL, hmap⟩ :=
            lowerItemsAux_false_labels isGlobal labelsMap codeEnd rest pairsRest
              (curPc + li.byteLen) (li :: acc) outItems lblAcc outLabels htl h
          refine ⟨li :: tailItems, tailLabels, ?_, houtL, ?_⟩
          · rw [houtI, List.reverse_cons, List.append_assoc, List.singleton_append]
          · rw [progLabelOffsets_nonLabel_cons d rest li tailItems curPc hnl, hmap]

private theorem map_fst_zip_eq_left {α β : Type _} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
    simp only [List.zip_cons_cons, List.map_cons]
    congr 1
    exact map_fst_zip_eq_left xs ys (Nat.succ.inj hlen)
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- Exact label-offset correspondence for `lowerDirectives globals dirs false = .ok lm`:
the `(name, offset)` pairs in `lm.labels` equal `progLabelOffsets dirs lm.items 0` verbatim. -/
public theorem lowerDirectives_false_labels_eq_progLabelOffsets
    (globals : List String) (dirs : List Directive) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs false = .ok lm) :
    lm.labels.map (fun l => (l.name, l.offset)) = progLabelOffsets dirs lm.items 0 := by
  unfold lowerDirectives at hlow
  simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at hlow
  cases hdef : scanDefinedLabels dirs with
  | error _ => rw [hdef] at hlow; cases hlow
  | ok definedLabels =>
    rw [hdef] at hlow; dsimp only at hlow
    cases hg : buildGlobalSet globals definedLabels with
    | error _ => rw [hg] at hlow; cases hlow
    | ok globalSet =>
      rw [hg] at hlow; dsimp only at hlow
      cases hbi : buildItemsAux globalSet definedLabels [] dirs with
      | error _ => rw [hbi] at hlow; cases hlow
      | ok itemsList =>
        rw [hbi] at hlow; dsimp only at hlow
        cases hrel : relaxLoop _ _ _ _ _ with
        | error _ => rw [hrel] at hlow; cases hlow
        | ok relRes =>
          rw [hrel] at hlow; dsimp only at hlow
          rcases relRes with ⟨isNear, labelsMap, codeEnd⟩
          split at hlow
          · cases hlow
          · next hszEq =>
            have hlenEq : itemsList.length = isNear.toList.length := by
              have hne : (isNear.size != itemsList.length) = false :=
                Bool.eq_false_iff.mpr hszEq
              have heq : isNear.size = itemsList.length := by
                simpa [bne_iff_ne] using hne
              simpa [Array.length_toList] using heq.symm
            cases hli : lowerItemsAux _ _ _ _ 0 [] [] (itemsList.zip isNear.toList) with
            | error _ => rw [hli] at hlow; cases hlow
            | ok res =>
              rw [hli] at hlow
              simp only [pure, Except.pure, Except.ok.injEq] at hlow
              subst hlow
              rcases buildItemsAux_matches globalSet definedLabels dirs [] itemsList hbi with
                ⟨tail, htail, hmatch⟩
              simp only [List.reverse_nil, List.nil_append] at htail
              subst htail
              have hzip : (itemsList.zip isNear.toList).map Prod.fst = itemsList :=
                map_fst_zip_eq_left itemsList isNear.toList hlenEq
              have hli' : lowerItemsAux (fun _ => false) (fun l => globalSet.contains l)
                  labelsMap codeEnd 0 [] [] (itemsList.zip isNear.toList) =
                  .ok (res.1, res.2) := by
                simpa only [Bool.false_and] using hli
              obtain ⟨ti, tl, hti, htl, hmap⟩ :=
                lowerItemsAux_false_labels (fun l => globalSet.contains l) labelsMap codeEnd
                  dirs (itemsList.zip isNear.toList) 0 [] res.1 [] res.2 (hzip.symm ▸ hmatch) hli'
              simp only [List.reverse_nil, List.nil_append] at hti htl
              rw [hti, htl]
              exact hmap

/-- Decidable check that `lm.labels` offsets match `progLabelOffsets prog lm.items 0` (used for
kernel-reducible `checkLoweredLit` JIT proofs without running `lowerDirectives` in the kernel). -/
@[expose] public def checkLabelsMatchProg (prog : _root_.Program) (lm : LoweredModule) : Bool :=
  lm.labels.map (fun l => (l.name, l.offset)) == progLabelOffsets prog lm.items 0

/-- Validated x86-64 JIT image builder (`loopAlign = false`) checking both relocation-free
`ofLoweredAmd64` and `checkProgLowered prog lm`. -/
@[expose] public def ofAmd64Validated (globals : List String) (prog : _root_.Program) :
    Except String (LoweredModule × JitImage) := do
  let lm ← lowerDirectives globals prog false
  let img ← ofLoweredAmd64 lm
  if !checkProgLowered prog lm then
    throw "ofAmd64Validated: layout/semantic validation failed"
  pure (lm, img)

/-! ## 3. Core `JitImage` -> `CodeImageRefinesHost` / `JitCodeLoaded` Bridge -/

private theorem jitCodeLoaded_of_core
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {prog : _root_.Program} {lm : LoweredModule} {img : JitImage}
    (hwf : LoweredModuleWf lm)
    (himg : ofLoweredAmd64 lm = .ok img)
    (hnd : labelsNodupBy x64LabelOf? prog = true)
    (ha : progItemsAligned prog lm.items 0 = true)
    {lookup : String → Option Nat}
    (hlookup_mem : ∀ s off, lookup s = some off → (s, off) ∈ progLabelOffsets prog lm.items 0)
    (hsem : checkProgInsnSemantics lookup prog lm.items 0 = true)
    (hlblMap : ∀ e ∈ img.entries, (e.name, e.offset) ∈ progLabelOffsets prog lm.items 0)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ h : _root_.Host,
      h.prog = prog ∧
      h.layout = lm.toLayout hwf prog baseAddr ∧
      JitCodeLoaded DecodeRel img baseAddr h := by
  rcases ofLoweredAmd64_spec lm img himg with
    ⟨_, harch, htext, _, _, _, hdig, _, _⟩
  have hcodeEnd_eq : lm.codeEnd = img.text.size := by
    rw [htext, emitText_size lm hwf]
  have hsmall : lm.codeEnd < 2 ^ 64 := by omega
  have hcore := loweredModule_layout_sound_core prog lm baseAddr hwf hnd ha hsmall hlookup_mem hsem
  rcases hcore with ⟨hsb, _, haddr, ⟨hsz, hu⟩, href⟩
  let layout := lm.toLayout hwf prog baseAddr
  let h : _root_.Host := mkX64Host prog layout hsz
  refine ⟨h, rfl, rfl, ?_⟩
  refine {
    arch_eq := harch
    digest_ok := hdig
    fits_addr := hfit
    layout_start := rfl
    labels_unique := hu
    refines_host := htext.symm ▸ CodeImageRefinesHost.mono hbridge href
    entry_addr := fun e he => ?_
  }
  obtain ⟨k, hk, hget, hoff⟩ :=
    progLabelOffsets_spec prog lm.items 0 e.name e.offset ha (hlblMap e he)
  have hsb_k : Kraken.Executable.sizeBefore h.exe k = e.offset := by
    change Kraken.Executable.sizeBefore (@Kraken.Layout.apply _ _ layout prog) k = e.offset
    rw [hsb k (Nat.le_of_lt hk)]
    dsimp only [progByteOffset]
    omega
  have hlab := x64Host_label_eq_addrOf_of_unique prog layout hsz hu hget
  refine ⟨k, hget, hsb_k, ?_⟩
  change (_root_.Executable.labels (@Kraken.Layout.apply _ _ layout prog)).label e.name =
    baseAddr + Int64.ofNat e.offset
  rw [hlab, haddr k]
  change baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore h.exe k) =
    baseAddr + Int64.ofNat e.offset
  rw [hsb_k]

/-- Parametric `JitImage` -> `JitCodeLoaded` / `CodeImageRefinesHost` refinement for `ofAmd64`. -/
public theorem jitImage_ofAmd64_refines_host_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {globals : List String} {prog : _root_.Program} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals prog false = .ok lm)
    (hchk : checkProgLowered prog lm = true)
    (himg : ofAmd64 globals prog false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ h : _root_.Host,
      h.prog = prog ∧
      h.layout = lm.toLayout (lowerDirectives_wf globals prog false lm hlow) prog baseAddr ∧
      JitCodeLoaded DecodeRel img baseAddr h := by
  have himgLm : ofLoweredAmd64 lm = .ok img := by
    unfold ofAmd64 at himg
    rw [hlow] at himg
    exact himg
  have hwf := lowerDirectives_wf globals prog false lm hlow
  simp only [checkProgLowered, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hnd, ha⟩, hsem⟩
  have hlbls := lowerDirectives_false_labels_eq_progLabelOffsets globals prog lm hlow
  have hspec := ofLoweredAmd64_spec lm img himgLm
  have hlblMap : ∀ e ∈ img.entries, (e.name, e.offset) ∈ progLabelOffsets prog lm.items 0 := by
    intro e he
    obtain ⟨_, _, _, lbl, hlblMem, _, hnm, hoff⟩ := hspec.2.2.2.2.2.2.2.1 e he
    rw [← hlbls, ← hnm, ← hoff]
    exact List.mem_map_of_mem hlblMem
  exact jitCodeLoaded_of_core DecodeRel hbridge hwf himgLm hnd ha
    (fun s off hs => hashMap_foldl_mem (progLabelOffsets prog lm.items 0) s off hs)
    hsem hlblMap baseAddr hfit

/-- `M0DecodeRel` specialization of `jitImage_ofAmd64_refines_host_rel`. -/
public theorem jitImage_ofAmd64_refines_host
    {globals : List String} {prog : _root_.Program} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals prog false = .ok lm)
    (hchk : checkProgLowered prog lm = true)
    (himg : ofAmd64 globals prog false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ h : _root_.Host,
      h.prog = prog ∧
      h.layout = lm.toLayout (lowerDirectives_wf globals prog false lm hlow) prog baseAddr ∧
      JitCodeLoaded M0DecodeRel img baseAddr h :=
  jitImage_ofAmd64_refines_host_rel M0DecodeRel (fun _ _ _ _ _ h => h) hlow hchk himg baseAddr hfit

/-- Single-hypothesis refinement theorem for `ofAmd64Validated globals prog = .ok (lm, img)`. -/
public theorem jitImage_ofAmd64Validated_refines_host
    {globals : List String} {prog : _root_.Program} {lm : LoweredModule} {img : JitImage}
    (hok : ofAmd64Validated globals prog = .ok (lm, img))
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ h : _root_.Host,
      h.prog = prog ∧
      JitCodeLoaded M0DecodeRel img baseAddr h := by
  unfold ofAmd64Validated at hok
  simp only [bind, Except.bind] at hok
  cases hlow : lowerDirectives globals prog false with
  | error _ => rw [hlow] at hok; cases hok
  | ok lm0 =>
    rw [hlow] at hok; dsimp only at hok
    cases himg0 : ofLoweredAmd64 lm0 with
    | error _ => rw [himg0] at hok; cases hok
    | ok img0 =>
      rw [himg0] at hok; dsimp only at hok
      cases hchk : checkProgLowered prog lm0 with
      | false => rw [hchk] at hok; simp at hok
      | true =>
        rw [hchk] at hok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        have himg : ofAmd64 globals prog false = .ok img0 := by
          unfold ofAmd64; rw [hlow]; exact himg0
        obtain ⟨h, hprog, _, hload⟩ :=
          jitImage_ofAmd64_refines_host hlow hchk himg baseAddr hfit
        exact ⟨h, hprog, hload⟩

/-- Kernel-fast literal refinement theorem (`checkLoweredLit` + `checkLabelsMatchProg` +
`ofLoweredAmd64`) avoiding `lowerDirectives` reduction in the Lean kernel. -/
public theorem jitImage_ofLit_refines_host_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {prog : _root_.Program} {lm : LoweredModule} {img : JitImage}
    (hlit : checkLoweredLit prog lm = true)
    (hlbl : checkLabelsMatchProg prog lm = true)
    (himg : ofLoweredAmd64 lm = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ h : _root_.Host,
      h.prog = prog ∧
      h.layout = lm.toLayout (checkLoweredLit_wf prog lm hlit) prog baseAddr ∧
      JitCodeLoaded DecodeRel img baseAddr h := by
  have hwf := checkLoweredLit_wf prog lm hlit
  have hlit' := hlit
  simp only [checkLoweredLit, Bool.and_eq_true] at hlit'
  rcases hlit' with ⟨⟨⟨⟨⟨⟨hnd, _⟩, _⟩, _⟩, ha⟩, hsem⟩, _⟩
  have hlblEq : lm.labels.map (fun l => (l.name, l.offset)) = progLabelOffsets prog lm.items 0 := by
    simpa [checkLabelsMatchProg, beq_iff_eq] using hlbl
  have hspec := ofLoweredAmd64_spec lm img himg
  have hlblMap : ∀ e ∈ img.entries, (e.name, e.offset) ∈ progLabelOffsets prog lm.items 0 := by
    intro e he
    obtain ⟨_, _, _, lbl, hlblMem, _, hnm, hoff⟩ := hspec.2.2.2.2.2.2.2.1 e he
    rw [← hlblEq, ← hnm, ← hoff]
    exact List.mem_map_of_mem hlblMem
  exact jitCodeLoaded_of_core DecodeRel hbridge hwf himg hnd ha
    (fun s off hs => by
      dsimp only [lookupLabelList] at hs
      cases hf : (progLabelOffsets prog lm.items 0).find? (fun p => p.1 == s) with
      | none => rw [hf] at hs; cases hs
      | some p =>
        rw [hf] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        have hmem := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [beq_iff_eq] at hp
        have : (s, off) = p := Prod.ext hp.symm hs.symm
        rwa [this])
    hsem hlblMap baseAddr hfit

/-- `M0DecodeRel` specialization of `jitImage_ofLit_refines_host_rel`. -/
public theorem jitImage_ofLit_refines_host
    {prog : _root_.Program} {lm : LoweredModule} {img : JitImage}
    (hlit : checkLoweredLit prog lm = true)
    (hlbl : checkLabelsMatchProg prog lm = true)
    (himg : ofLoweredAmd64 lm = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ h : _root_.Host,
      h.prog = prog ∧
      h.layout = lm.toLayout (checkLoweredLit_wf prog lm hlit) prog baseAddr ∧
      JitCodeLoaded M0DecodeRel img baseAddr h :=
  jitImage_ofLit_refines_host_rel M0DecodeRel (fun _ _ _ _ _ h => h) hlit hlbl himg baseAddr hfit

/-- ELF64 `.o` roundtrip refinement: any image `img` parsed by `JitImage.ofObj objBytes` whose
`(arch, text, entries)` match the verified `ofAmd64` image `img₀` is identical to `img₀`
(including `img.digest`), has `0` `.rela.text` relocations / `0` undefined symbols / empty
`.rodata`, and satisfies `JitCodeLoaded DecodeRel img baseAddr h`. -/
public theorem jitImage_ofObj_refines_host_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {globals : List String} {prog : _root_.Program} {lm : LoweredModule}
    {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives globals prog false = .ok lm)
    (hchk : checkProgLowered prog lm = true)
    (himg₀ : ofAmd64 globals prog false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .x86_64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ h : _root_.Host,
      h.prog = prog ∧
      h.layout = lm.toLayout (lowerDirectives_wf globals prog false lm hlow) prog baseAddr ∧
      JitCodeLoaded DecodeRel img baseAddr h) := by
  rcases JitImage.ofObj_spec objBytes img hobj with
    ⟨obj, hread, hrc0, hu0, hro0, harchObj, htextObj, _, _, hdigObj, _⟩
  rcases ofAmd64_spec globals prog false img₀ himg₀ with
    ⟨_, _, _, _, harch₀, _, _, _, _, hdig₀, _, _⟩
  have heq : img = img₀ := jitImage_eq_of_parts hdigObj hdig₀ hmatch.1 hmatch.2.1 hmatch.2.2
  have hmach : obj.mach = .x86_64 := by
    have h1 : JitArch.ofElfMach obj.mach = .x86_64 := by
      rw [← harchObj, hmatch.1, harch₀]
    rw [← JitArch.toElfMach_ofElfMach obj.mach, h1]
    rfl
  obtain ⟨h, hprog, hlay, hload⟩ :=
    jitImage_ofAmd64_refines_host_rel DecodeRel hbridge hlow hchk himg₀ baseAddr
      (by rwa [← heq])
  exact ⟨heq, ⟨obj, hread, hmach, hrc0, hu0, hro0, htextObj.symm⟩,
    ⟨h, hprog, hlay, heq.symm ▸ hload⟩⟩

/-- `M0DecodeRel` specialization of `jitImage_ofObj_refines_host_rel`. -/
public theorem jitImage_ofObj_refines_host
    {globals : List String} {prog : _root_.Program} {lm : LoweredModule}
    {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives globals prog false = .ok lm)
    (hchk : checkProgLowered prog lm = true)
    (himg₀ : ofAmd64 globals prog false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .x86_64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ h : _root_.Host,
      h.prog = prog ∧
      h.layout = lm.toLayout (lowerDirectives_wf globals prog false lm hlow) prog baseAddr ∧
      JitCodeLoaded M0DecodeRel img baseAddr h) :=
  jitImage_ofObj_refines_host_rel M0DecodeRel (fun _ _ _ _ _ h => h) hlow hchk himg₀ hobj
    hmatch baseAddr hfit

/-! ## 4. Zero-Reproof `LinkedCert` & `LinkedCertScc` JIT Composition -/

private theorem x64Target_labelsUnique_of_loaded {DecodeRel : DecodeRelType}
    {img : JitImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel img baseAddr h) : x64Target.LabelsUnique h :=
  fun i j l hi hj => hload.labels_unique i j l hi hj

/-- Zero-reproof composition upgrading ANY closed x86-64 `LinkedCert` whose lowered module has `0`
relocations and matches `img` (`ofAmd64 globals cert.code false = .ok img`) to `JitCodeLoaded` +
`x64Target.FnSpec` + `JitExecSpec` for every exported `f.name ∈ globals` at ANY `baseAddr`. -/
public theorem jitImage_linkedCert_sound_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {globals : List String} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg : ofAmd64 globals cert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨h, hprog, _, hload⟩ :=
    jitImage_ofAmd64_refines_host_rel DecodeRel hbridge hlow hchk himg baseAddr hfit
  have hcov := (ofAmd64_spec globals cert.code false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  have hfnAll : ∀ f ∈ mod.fns,
      x64Target.Defined h f.name ∧
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (cert.bound f.name) nX := by
    intro f hf
    have hc : cert.code.IsInfixAt (x64Target.mach.prog h) 0 := by
      change cert.code.IsInfixAt h.prog 0
      rw [hprog]
      exact List.prefix_refl cert.code
    exact cert.fnSpec h Γ 0 hc (x64Target_labelsUnique_of_loaded hload) hacyc hwf hwp
      (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      (fun _ hx => nomatch hx) hf
  refine ⟨h, hprog, hload, hfnAll, fun f hf hfg => ?_⟩
  obtain ⟨hdef, hfn⟩ := hfnAll f hf
  obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  exact ⟨h, off, hload, hent, hoff, hlbl, hdef, hfn⟩

/-- `M0DecodeRel` specialization of `jitImage_linkedCert_sound_rel`. -/
public theorem jitImage_linkedCert_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {globals : List String} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg : ofAmd64 globals cert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec M0DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  jitImage_linkedCert_sound_rel M0DecodeRel (fun _ _ _ _ _ h => h) cert hlow hchk himg baseAddr
    hfit Γ hacyc hwf hwp

/-- Source-level non-exiting `LinkedCert` JIT composition (`Γ f.name f.as f.rs` directly, without
`legalEnv` wrapper). -/
public theorem jitImage_linkedCert_sound_src
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {globals : List String} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg : ofAmd64 globals cert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll x64LegalTarget mod.fns)
    (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec M0DecodeRel img baseAddr f.name (Γ f.name f.as f.rs)
          (cert.bound f.name) nX) := by
  obtain ⟨h, hprog, hload, hfnAll, _⟩ :=
    jitImage_linkedCert_sound cert hlow hchk himg baseAddr hfit Γ hacyc hwf hwp
  have hcov := (ofAmd64_spec globals cert.code false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  have hsrcAll : ∀ f ∈ mod.fns,
      x64Target.Defined h f.name ∧
      x64Target.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX := by
    intro f hf
    obtain ⟨hdef, hfn⟩ := hfnAll f hf
    have ⟨has, hrs⟩ := hleg f hf
    exact ⟨hdef,
      fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
        (List.mem_append_left _ (List.mem_map_of_mem hf)) (hnoex f hf) hfn⟩
  refine ⟨h, hprog, hload, hsrcAll, fun f hf hfg => ?_⟩
  obtain ⟨hdef, hfn⟩ := hsrcAll f hf
  obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  exact ⟨h, off, hload, hent, hoff, hlbl, hdef, hfn⟩

/-- Kernel-fast literal `LinkedCert` JIT composition (`checkLoweredLit` + `checkLabelsMatchProg`
+ `ofLoweredAmd64`). -/
public theorem jitImage_linkedCertLit_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} {img : JitImage}
    (hlit : checkLoweredLit cert.code lm = true)
    (hlbl : checkLabelsMatchProg cert.code lm = true)
    (himg : ofLoweredAmd64 lm = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ lm.globals →
        JitExecSpec M0DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨h, hprog, _, hload⟩ := jitImage_ofLit_refines_host hlit hlbl himg baseAddr hfit
  have hcov := (ofLoweredAmd64_spec lm img himg).2.2.2.2.2.2.2.2
  have hfnAll : ∀ f ∈ mod.fns,
      x64Target.Defined h f.name ∧
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (cert.bound f.name) nX := by
    intro f hf
    have hc : cert.code.IsInfixAt (x64Target.mach.prog h) 0 := by
      change cert.code.IsInfixAt h.prog 0
      rw [hprog]
      exact List.prefix_refl cert.code
    exact cert.fnSpec h Γ 0 hc (x64Target_labelsUnique_of_loaded hload) hacyc hwf hwp
      (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      (fun _ hx => nomatch hx) hf
  refine ⟨h, hprog, hload, hfnAll, fun f hf hfg => ?_⟩
  obtain ⟨hdef, hfn⟩ := hfnAll f hf
  obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  exact ⟨h, off, hload, hent, hoff, hlbl, hdef, hfn⟩

private theorem mem_chunk_of_mem_scc_jit {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {f : Fn} :
    ∀ {chunks : List (Chunk T lt exits nX)},
      f ∈ sccChunksFns chunks → ∃ c ∈ chunks, f ∈ c.fns
  | [], h => by simp [sccChunksFns] at h
  | c₀ :: cs, h => by
    dsimp only [sccChunksFns] at h
    rcases List.mem_append.mp h with h0 | hcs
    · exact ⟨c₀, List.mem_cons_self, h0⟩
    · obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_scc_jit hcs
      exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

/-- Zero-reproof composition upgrading ANY closed x86-64 `LinkedCertScc` whose lowered module has
`0` relocations and matches `img` to `JitCodeLoaded` + `x64Target.FnSpec` + `JitExecSpec`. -/
public theorem jitImage_linkedCertScc_sound_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {globals : List String} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg : ofAmd64 globals cert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨h, hprog, _, hload⟩ :=
    jitImage_ofAmd64_refines_host_rel DecodeRel hbridge hlow hchk himg baseAddr hfit
  have hcov := (ofAmd64_spec globals cert.code false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  have hfnAll : ∀ f ∈ mod.fns,
      x64Target.Defined h f.name ∧
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget
          (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
          f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (cert.bound f.name) nX := by
    intro f hf
    have hp := checkLinkSccList_parts cert.linkCheck
    have hnd_fns := (List.nodup_append.mp hp.2.2.2.2.1).1
    have hnd :
        ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
      simpa using hnd_fns
    have hc : (sccChunksCode cert.chunks).IsInfixAt (x64Target.mach.prog h) 0 := by
      change cert.code.IsInfixAt h.prog 0
      rw [hprog]
      exact List.prefix_refl cert.code
    obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_scc_jit (cert.fns_eq ▸ hf)
    have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False)
      cert.chunks 0 hc (x64Target_labelsUnique_of_loaded hload) hp.1 cert.callsCheck hnd
      (fun g hg => hwf g (cert.fns_eq ▸ hg))
      (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
      (fun _ hx => nomatch hx) c hcin f hfcin
    rw [cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)]
    exact hres
  refine ⟨h, hprog, hload, hfnAll, fun f hf hfg => ?_⟩
  obtain ⟨hdef, hfn⟩ := hfnAll f hf
  obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  exact ⟨h, off, hload, hent, hoff, hlbl, hdef, hfn⟩

/-- `M0DecodeRel` specialization of `jitImage_linkedCertScc_sound_rel`. -/
public theorem jitImage_linkedCertScc_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {globals : List String} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg : ofAmd64 globals cert.code false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec M0DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  jitImage_linkedCertScc_sound_rel M0DecodeRel (fun _ _ _ _ _ h => h) cert hlow hchk himg
    baseAddr hfit hwf

/-- Kernel-fast literal `LinkedCertScc` JIT composition. -/
public theorem jitImage_linkedCertSccLit_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {lm : LoweredModule} {img : JitImage}
    (hlit : checkLoweredLit cert.code lm = true)
    (hlbl : checkLabelsMatchProg cert.code lm = true)
    (himg : ofLoweredAmd64 lm = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ lm.globals →
        JitExecSpec M0DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨h, hprog, _, hload⟩ := jitImage_ofLit_refines_host hlit hlbl himg baseAddr hfit
  have hcov := (ofLoweredAmd64_spec lm img himg).2.2.2.2.2.2.2.2
  have hfnAll : ∀ f ∈ mod.fns,
      x64Target.Defined h f.name ∧
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget
          (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
          f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (cert.bound f.name) nX := by
    intro f hf
    have hp := checkLinkSccList_parts cert.linkCheck
    have hnd_fns := (List.nodup_append.mp hp.2.2.2.2.1).1
    have hnd :
        ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
      simpa using hnd_fns
    have hc : (sccChunksCode cert.chunks).IsInfixAt (x64Target.mach.prog h) 0 := by
      change cert.code.IsInfixAt h.prog 0
      rw [hprog]
      exact List.prefix_refl cert.code
    obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_scc_jit (cert.fns_eq ▸ hf)
    have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False)
      cert.chunks 0 hc (x64Target_labelsUnique_of_loaded hload) hp.1 cert.callsCheck hnd
      (fun g hg => hwf g (cert.fns_eq ▸ hg))
      (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
      (fun _ hx => nomatch hx) c hcin f hfcin
    rw [cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)]
    exact hres
  refine ⟨h, hprog, hload, hfnAll, fun f hf hfg => ?_⟩
  obtain ⟨hdef, hfn⟩ := hfnAll f hf
  obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  exact ⟨h, off, hload, hent, hoff, hlbl, hdef, hfn⟩

/-! ## 5. ELF64 `.o` Roundtrip (`JitImage.ofObj`) Certificate Composition -/

/-- Round-trip composition through `Elf64Read` / `JitImage.ofObj`: loading an emitted `.o`
object `objBytes` whose parsed `JitImage` matches the verified `ofAmd64` image `img₀` yields the
exact same `JitCodeLoaded` + `x64Target.FnSpec` + `JitExecSpec` soundness theorem (and `img = img₀`,
`0` relocations, `0` undefined symbols, empty `.rodata`). -/
public theorem jitImage_ofObj_linkedCert_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {globals : List String} {lm : LoweredModule} {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg₀ : ofAmd64 globals cert.code false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .x86_64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec M0DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX)) := by
  obtain ⟨heq, hobjInfo, _⟩ :=
    jitImage_ofObj_refines_host hlow hchk himg₀ hobj hmatch baseAddr hfit
  have hcert :=
    jitImage_linkedCert_sound cert hlow hchk himg₀ baseAddr (by rwa [← heq]) Γ hacyc hwf hwp
  exact ⟨heq, hobjInfo, heq.symm ▸ hcert⟩

/-- Source-level non-exiting ELF64 `.o` roundtrip composition (`JitImage.ofObj`). -/
public theorem jitImage_ofObj_linkedCert_sound_src
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {globals : List String} {lm : LoweredModule} {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg₀ : ofAmd64 globals cert.code false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll x64LegalTarget mod.fns)
    (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .x86_64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec M0DecodeRel img baseAddr f.name (Γ f.name f.as f.rs)
          (cert.bound f.name) nX)) := by
  obtain ⟨heq, hobjInfo, _⟩ :=
    jitImage_ofObj_refines_host hlow hchk himg₀ hobj hmatch baseAddr hfit
  have hcert :=
    jitImage_linkedCert_sound_src cert hlow hchk himg₀ baseAddr (by rwa [← heq])
      Γ hacyc hwf hwp hleg hnoex
  exact ⟨heq, hobjInfo, heq.symm ▸ hcert⟩

/-- ELF64 `.o` roundtrip composition for `LinkedCertScc`. -/
public theorem jitImage_ofObj_linkedCertScc_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {globals : List String} {lm : LoweredModule} {img₀ img : JitImage} {objBytes : ByteArray}
    (hlow : lowerDirectives globals cert.code false = .ok lm)
    (hchk : checkProgLowered cert.code lm = true)
    (himg₀ : ofAmd64 globals cert.code false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .x86_64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ h : _root_.Host,
      h.prog = cert.code ∧
      JitCodeLoaded M0DecodeRel img baseAddr h ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec M0DecodeRel img baseAddr f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX)) := by
  obtain ⟨heq, hobjInfo, _⟩ :=
    jitImage_ofObj_refines_host hlow hchk himg₀ hobj hmatch baseAddr hfit
  have hcert :=
    jitImage_linkedCertScc_sound cert hlow hchk himg₀ baseAddr (by rwa [← heq]) hwf
  exact ⟨heq, hobjInfo, heq.symm ▸ hcert⟩

end LeanQbe.T.Amd64.Asm
