/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Amd64.BitblastAriscaNativeCert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.RealizeCommonElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.RealizeCommonElab
meta import LeanQbe.T.Amd64.BitblastAriscaNativeCert

/-!
# Closed x86-64 Realization of `shippedAriscaWasmUnit` (`NativeAriscaWasm`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `shippedAriscaImg`: kernel-validated `Nat`-literal image of `shippedAriscaX64Code`
  (`425` functions: `310` C++20 Wasm guest + `115` host, single-file chunk-local sharded checks).
- `shippedAriscaRealX64 : Realization byteSem shippedAriscaWasmUnit`: closed host-free
  realization for `["bv_solve_bytes_arisca_native"]`, checked for `abiClean` and
  `noBareRelLabelProg`.
- Closed `shippedAriscaX64_pinned_spec`, `shippedAriscaX64_spec`,
  `shippedAriscaX64_consistent`, and `shippedAriscaX64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.BitblastAriscaNativeCert
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

section LocalImgCheck

open LeanQbe.T.Amd64.AsmV2.ImageCheck

/-! ## Chunk-Local `DirChunkOk` Validator (keeps >1 MiB `Nat`-literal RSS `< 2 GiB`) -/

private def checkDirsLocal (rc : RelaxChoices) (t : LabelTree)
    (nLabels chunk pcBase : Nat) :
    List Kraken.X64.Directive → List Nat → Nat → Nat → Nat → List (String × Nat) →
    Option (Nat × Nat × Nat × List (String × Nat))
  | [], _, pc, brIdx, li, acc => some (pc, brIdx, li, acc)
  | .label l :: rest, hints, pc, brIdx, li, acc =>
    match t.get? li with
    | some e =>
      if e.off = pc ∧ e.rank ≤ nLabels ∧ (t.get? e.rank).map (·.sorted) = some li then
        checkDirsLocal rc t nLabels chunk pcBase rest hints pc brIdx (li + 1) ((l, li) :: acc)
      else none
    | none => none
  | .byteArray a :: rest, hints, pc, brIdx, li, acc =>
    if sliceOk chunk (pc - pcBase) a.data.toList then
      checkDirsLocal rc t nLabels chunk pcBase rest hints (pc + a.data.toList.length) brIdx li acc
    else none
  | .word w e :: rest, hints, pc, brIdx, li, acc =>
    match evalWordBytesX64 w e with
    | some bs =>
      if sliceOk chunk (pc - pcBase) bs then
        checkDirsLocal rc t nLabels chunk pcBase rest hints (pc + bs.length) brIdx li acc
      else none
    | none => none
  | .instr _ :: _, [], _, _, _, _ => none
  | .instr ins :: rest, h :: hints, pc, brIdx, li, acc =>
    match instrTarget ins with
    | some sym =>
      match (if h ≤ nLabels then t.get? h else none) with
      | some e =>
        match encodeDirectiveAt rc (fun _ => some e.off) pc brIdx (.instr ins) with
        | .ok (bs, brIdx') =>
          if sliceOk chunk (pc - pcBase) bs then
            checkDirsLocal rc t nLabels chunk pcBase rest hints
              (pc + bs.length) brIdx' li ((sym, h) :: acc)
          else none
        | .error _ => none
      | none => none
    | none =>
      match encodeDirectiveAt rc (hintLookup t nLabels h) pc brIdx (.instr ins) with
      | .ok (bs, brIdx') =>
        if sliceOk chunk (pc - pcBase) bs then
          checkDirsLocal rc t nLabels chunk pcBase rest hints (pc + bs.length) brIdx' li acc
        else none
      | .error _ => none

private theorem mod_mul_div_eq (q b m : Nat) (hb : 0 < b) :
    (q % (b * m)) / b = (q / b) % m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hbm : 0 < b * m := Nat.mul_pos hb (Nat.pos_of_ne_zero hm)
    have hlt : (q % (b * m)) / b < m :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm m b]; exact Nat.mod_lt q hbm)
    have hq : q = b * (m * (q / (b * m))) + q % (b * m) := by
      have h := (Nat.div_add_mod q (b * m)).symm
      rw [Nat.mul_assoc] at h
      exact h
    have hdiv : q / b = m * (q / (b * m)) + (q % (b * m)) / b := by
      have h1 := congrArg (· / b) hq
      rw [Nat.mul_add_div hb] at h1
      exact h1
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem natSlice_natSlice (n pcBase pcEnd pc len : Nat)
    (h1 : pcBase ≤ pc) (h2 : pc + len ≤ pcEnd) :
    natSlice (natSlice n pcBase (pcEnd - pcBase)) (pc - pcBase) len = natSlice n pc len := by
  simp only [natSlice, Nat.shiftRight_eq_div_pow]
  have hab : 8 * pcBase + 8 * (pc - pcBase) = 8 * pc := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h1]
  have hsub : (pc - pcBase) + len ≤ pcEnd - pcBase := by
    rw [← Nat.sub_add_comm h1]
    exact Nat.sub_le_sub_right h2 pcBase
  have hmul : 8 * (pc - pcBase) + 8 * len ≤ 8 * (pcEnd - pcBase) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left 8 hsub
  have hd : 8 * (pcEnd - pcBase) =
      8 * (pc - pcBase) + (8 * len + (8 * (pcEnd - pcBase) - (8 * (pc - pcBase) + 8 * len))) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hmul]
  have hpowd : 2 ^ (8 * (pcEnd - pcBase)) =
      2 ^ (8 * (pc - pcBase)) *
        (2 ^ (8 * len) * 2 ^ (8 * (pcEnd - pcBase) - (8 * (pc - pcBase) + 8 * len))) := by
    rw [congrArg (2 ^ ·) hd, Nat.pow_add, Nat.pow_add]
  have hbpos : 0 < 2 ^ (8 * (pc - pcBase)) := Nat.pow_pos (by decide)
  rw [hpowd, mod_mul_div_eq _ _ _ hbpos, Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, hab]

private theorem sliceOk_local_eq {n chunk pcBase pcEnd pc : Nat} {bs : List UInt8}
    (h1 : pcBase ≤ pc) (h2 : pc + bs.length ≤ pcEnd)
    (hchunk : natSlice n pcBase (pcEnd - pcBase) = chunk) :
    sliceOk chunk (pc - pcBase) bs = sliceOk n pc bs := by
  simp only [sliceOk, ← hchunk, natSlice_natSlice n pcBase pcEnd pc bs.length h1 h2]

private theorem checkDirsLocal_pc_le {rc t nLabels chunk pcBase}
    {ds : List Kraken.X64.Directive} {hints : List Nat}
    {pc brIdx li : Nat} {acc : List (String × Nat)}
    {pcEnd brEnd liEnd : Nat} {accEnd : List (String × Nat)}
    (h : checkDirsLocal rc t nLabels chunk pcBase ds hints pc brIdx li acc =
      some (pcEnd, brEnd, liEnd, accEnd)) : pc ≤ pcEnd := by
  induction ds generalizing hints pc brIdx li acc with
  | nil =>
    simp only [checkDirsLocal, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ Nat.le_refl _
  | cons d rest ih =>
    cases d with
    | label l =>
      simp only [checkDirsLocal] at h
      cases ht : t.get? li with
      | none => rw [ht] at h; cases h
      | some e =>
        rw [ht] at h; dsimp only at h
        split at h
        · exact ih h
        · cases h
    | byteArray a =>
      simp only [checkDirsLocal] at h
      split at h
      · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)
      · cases h
    | word w e =>
      simp only [checkDirsLocal] at h
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at h; cases h
      | some bs =>
        rw [hw] at h; dsimp only at h
        split at h
        · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)
        · cases h
    | instr ins =>
      cases hints with
      | nil => simp only [checkDirsLocal] at h; cases h
      | cons hd tl =>
        simp only [checkDirsLocal] at h
        cases hit : instrTarget ins with
        | some sym =>
          rw [hit] at h; dsimp only at h
          cases hg : (if hd ≤ nLabels then t.get? hd else none) with
          | none => rw [hg] at h; cases h
          | some e =>
            rw [hg] at h; dsimp only at h
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc brIdx (.instr ins) with
            | error _ => rw [henc] at h; cases h
            | ok p =>
              rw [henc] at h; dsimp only at h
              split at h
              · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)
              · cases h
        | none =>
          rw [hit] at h; dsimp only at h
          cases henc : encodeDirectiveAt rc (hintLookup t nLabels hd) pc brIdx (.instr ins) with
          | error _ => rw [henc] at h; cases h
          | ok p =>
            rw [henc] at h; dsimp only at h
            split at h
            · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)
            · cases h

private theorem checkDirs_eq_of_local {rc t nLabels n chunk pcBase}
    {ds : List Kraken.X64.Directive} {hints : List Nat}
    {pc brIdx li : Nat} {acc : List (String × Nat)}
    {pcEnd brEnd liEnd : Nat} {accEnd : List (String × Nat)}
    (hge : pcBase ≤ pc)
    (hchunk : natSlice n pcBase (pcEnd - pcBase) = chunk)
    (hloc : checkDirsLocal rc t nLabels chunk pcBase ds hints pc brIdx li acc =
      some (pcEnd, brEnd, liEnd, accEnd)) :
    checkDirs rc t nLabels n ds hints pc brIdx li acc =
      some (pcEnd, brEnd, liEnd, accEnd) := by
  induction ds generalizing hints pc brIdx li acc with
  | nil => simpa [checkDirs, checkDirsLocal] using hloc
  | cons d rest ih =>
    cases d with
    | label l =>
      simp only [checkDirsLocal] at hloc
      simp only [checkDirs]
      cases ht : t.get? li with
      | none => rw [ht] at hloc; cases hloc
      | some e =>
        rw [ht] at hloc; dsimp only at hloc ⊢
        split at hloc
        · rename_i hc; simp only [hc]; exact ih hge hloc
        · cases hloc
    | byteArray a =>
      simp only [checkDirsLocal] at hloc
      simp only [checkDirs]
      split at hloc
      · rename_i hsl
        have hle := checkDirsLocal_pc_le hloc
        have hsl' : sliceOk n pc a.data.toList = true := by
          rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
        rw [hsl']; exact ih (Nat.le_trans hge (Nat.le_add_right _ _)) hloc
      · cases hloc
    | word w e =>
      simp only [checkDirsLocal] at hloc
      simp only [checkDirs]
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at hloc; cases hloc
      | some bs =>
        rw [hw] at hloc; dsimp only at hloc ⊢
        split at hloc
        · rename_i hsl
          have hle := checkDirsLocal_pc_le hloc
          have hsl' : sliceOk n pc bs = true := by
            rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
          rw [hsl']; exact ih (Nat.le_trans hge (Nat.le_add_right _ _)) hloc
        · cases hloc
    | instr ins =>
      cases hints with
      | nil => simp only [checkDirsLocal] at hloc; cases hloc
      | cons hd tl =>
        simp only [checkDirsLocal] at hloc
        simp only [checkDirs]
        cases hit : instrTarget ins with
        | some sym =>
          rw [hit] at hloc; dsimp only at hloc ⊢
          cases hg : (if hd ≤ nLabels then t.get? hd else none) with
          | none => rw [hg] at hloc; cases hloc
          | some e =>
            rw [hg] at hloc; dsimp only at hloc ⊢
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc brIdx (.instr ins) with
            | error _ => rw [henc] at hloc; cases hloc
            | ok p =>
              rw [henc] at hloc; dsimp only at hloc ⊢
              split at hloc
              · rename_i hsl
                have hle := checkDirsLocal_pc_le hloc
                have hsl' : sliceOk n pc p.1 = true := by
                  rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
                rw [hsl']; exact ih (Nat.le_trans hge (Nat.le_add_right _ _)) hloc
              · cases hloc
        | none =>
          rw [hit] at hloc; dsimp only at hloc ⊢
          cases henc : encodeDirectiveAt rc (hintLookup t nLabels hd) pc brIdx (.instr ins) with
          | error _ => rw [henc] at hloc; cases hloc
          | ok p =>
            rw [henc] at hloc; dsimp only at hloc ⊢
            split at hloc
            · rename_i hsl
              have hle := checkDirsLocal_pc_le hloc
              have hsl' : sliceOk n pc p.1 = true := by
                rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
              rw [hsl']; exact ih (Nat.le_trans hge (Nat.le_add_right _ _)) hloc
            · cases hloc

private theorem dirChunkOk_of_local {rc t nLabels n chunk ds hints pc0 pc1 br0 br1 li0 li1 syms}
    (hchunk : natSlice n pc0 (pc1 - pc0) = chunk)
    (hlen : hints.length = instrCount ds)
    (hloc : checkDirsLocal rc t nLabels chunk pc0 ds hints pc0 br0 li0 [] =
      some (pc1, br1, li1, ImageWitness.expectedOf t syms)) :
    DirChunkOk rc t nLabels n ds hints pc0 pc1 br0 br1 li0 li1 syms :=
  ⟨hlen, checkDirs_eq_of_local (Nat.le_refl pc0) hchunk hloc⟩

/-! ## Structural Flattening Helpers for Guest + Host Composition -/

private theorem guestCodes_eq_of_certs_eq {cs₁ cs₂ : List GuestFnCert} {p : Kraken.X64.Program}
    (hcs : cs₁ = cs₂) (hp : (cs₂.map GuestFnCert.code).flatten = p) :
    (cs₁.map GuestFnCert.code).flatten = p :=
  hcs ▸ hp

private theorem guestCodes_nil_eq_flatten :
    (([] : List GuestFnCert).map GuestFnCert.code).flatten =
      ([] : List Kraken.X64.Program).flatten :=
  rfl

private theorem guestCodes_append_cons_flatten {g rest : List GuestFnCert}
    {ds : Kraken.X64.Program} {tail : List Kraken.X64.Program}
    (hg : (g.map GuestFnCert.code).flatten = ds)
    (hrest : (rest.map GuestFnCert.code).flatten = tail.flatten) :
    ((g ++ rest).map GuestFnCert.code).flatten = (ds :: tail).flatten := by
  rw [List.map_append, List.flatten_append, hg, hrest, List.flatten_cons]

private theorem flatten_combine2 {p1 p2 : Kraken.X64.Program}
    {l1 l2 flatL : List Kraken.X64.Program}
    (h1 : p1 = l1.flatten) (h2 : p2 = l2.flatten)
    (hl : l1 ++ l2 = flatL) :
    p1 ++ p2 = flatL.flatten := by
  rw [h1, h2, ← List.flatten_append, hl]

private noncomputable def hds0 : Kraken.X64.Program :=
  chunksCode (CertH0.segA.chunks ++ CertH0.segB.chunks)

private noncomputable def hds1 : Kraken.X64.Program :=
  chunksCode CertH0.segCPre.chunks ++ CertH0Mp.f_mp.code ++ chunksCode CertH0.segCPost.chunks

private noncomputable def hds2 : Kraken.X64.Program :=
  chunksCode CertH0.segD.chunks

private noncomputable def hds3 : Kraken.X64.Program :=
  chunksCode (CertH0.segE.chunks ++ CertH1.segA.chunks ++ CertH1.segB.chunks)

private noncomputable def hds4 : Kraken.X64.Program :=
  chunksCode (CertH2.segA.chunks ++ CertH2.segB.chunks ++ CertH2.segC.chunks)

private noncomputable def hds5 : Kraken.X64.Program :=
  chunksCode (CertH2.segD.chunks ++ CertH2.segE.chunks)

private noncomputable def hds6 : Kraken.X64.Program :=
  chunksCode (CertH2.segF.chunks ++ CertH3.sArt.chunks ++ CertH3.sNat.chunks)

private theorem hostCode_eq_flatten :
    baHostPreCert.code ++ (CertH0Mp.f_mp.code ++ baHostPostCert.code) =
      [hds0, hds1, hds2, hds3, hds4, hds5, hds6].flatten := by
  change chunksCode (SegChunks.allChunks [CertH0.segPre]) ++
      (CertH0Mp.f_mp.code ++
        chunksCode (SegChunks.allChunks [CertH0.segPost, CertH1.seg, CertH2.seg, CertH3.seg])) = _
  dsimp only [SegChunks.allChunks, CertH0.segPre, CertH0.segPost, CertH1.seg, CertH2.seg,
    CertH3.seg, SegChunks.ofList, hds0, hds1, hds2, hds3, hds4, hds5, hds6,
    List.flatten_cons, List.flatten_nil]
  simp only [SegChunks.chunksCode_append, List.append_nil, List.append_assoc]

/-! ## Single-File Sharded Image Realization (`shippedAriscaImg`) -/

public section

meta section

open Lean Elab Command Meta
open LeanQbe.T.Native.RealizeCommonElab LeanQbe.T.AsmV2.ImageCheckElabCore

private def guestBinSizes : Array Nat := #[
  4, 4, 6, 5, 1, 3, 2, 2, 2, 1, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 1, 1, 2, 2, 2, 3, 4, 1, 2, 1, 1, 5,
  1, 1, 2, 3, 4, 1, 3, 1, 3, 4, 2, 5, 3, 2, 2, 3, 2, 3, 1, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 2, 3, 1,
  3, 2, 1, 2, 1, 1, 2, 3, 2, 2, 1, 2, 3, 2, 1, 3, 4, 3, 3, 2, 3, 1, 2, 4, 1, 2, 3, 2, 4, 2, 2, 2,
  1, 1, 1, 1, 3, 4, 2, 1, 2, 4, 2, 1, 1, 1, 2, 2, 2, 4, 2, 1, 3, 2, 2, 1, 1, 2, 1, 2, 2, 1, 3, 3,
  2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 7, 2, 1, 1, 6, 2
]

private def emitGuestShards (shardNs : Name) (dirTy progTy : Lean.Expr) :
    MetaM EmittedShards := do
  let gCertTy := mkConst ``GuestFnCert
  let allCertsC := mkConst ``GuestAll.allCerts
  let some certEs ← withCurrHeartbeats <| tryPeelList allCertsC
    | throwError "NativeAriscaWasm: failed to peel GuestAll.allCerts"
  let mut groups : Array (Array Lean.Expr) := Array.mkEmpty guestBinSizes.size
  let mut pos : Nat := 0
  for sz in guestBinSizes do
    groups := groups.push (certEs.extract pos (pos + sz))
    pos := pos + sz
  unless pos == certEs.size do
    throwError "NativeAriscaWasm: guest bin count mismatch {pos} != {certEs.size}"
  let mut dsNames : Array Name := Array.mkEmpty groups.size
  let mut dsConsts : Array Lean.Expr := Array.mkEmpty groups.size
  let mut groupLists : Array Lean.Expr := Array.mkEmpty groups.size
  for j in [:groups.size] do
    let gListE := mkListExpr gCertTy groups[j]!.toList
    groupLists := groupLists.push gListE
    let mapped := mkApp4 (mkConst ``List.map [.zero, .zero]) gCertTy progTy
      (mkConst ``GuestFnCert.code) gListE
    let dsVal := mkApp2 (mkConst ``List.flatten [.zero]) dirTy mapped
    let dsNm := shardNs ++ Name.mkSimple s!"gds{j}"
    withCurrHeartbeats <| addDef dsNm progTy dsVal false (expose := false)
    dsNames := dsNames.push dsNm
    dsConsts := dsConsts.push (mkConst dsNm)
  let chunksListE := mkListExpr progTy dsConsts.toList
  let mut restCertsE := mkApp (mkConst ``List.nil [.zero]) gCertTy
  let mut tailDsE := mkApp (mkConst ``List.nil [.zero]) progTy
  let mut flatPf := mkConst ``guestCodes_nil_eq_flatten
  for revIdx in [:groups.size] do
    let j := groups.size - 1 - revIdx
    let gListE := groupLists[j]!
    let dsC := dsConsts[j]!
    let hg := mkEqRefl progTy dsC
    flatPf := mkApp6 (mkConst ``guestCodes_append_cons_flatten)
      gListE restCertsE dsC tailDsE hg flatPf
    restCertsE := groups[j]!.foldr
      (fun c acc => mkApp3 (mkConst ``List.cons [.zero]) gCertTy c acc) restCertsE
    tailDsE := mkApp3 (mkConst ``List.cons [.zero]) progTy dsC tailDsE
  let listCertTy := mkListTy gCertTy
  let certsEqNm := shardNs ++ `guest_certs_eq
  withCurrHeartbeats <| addDecl (.thmDecl {
    name := certsEqNm, levelParams := [],
    type := mkApp3 (mkConst ``Eq [.succ .zero]) listCertTy allCertsC restCertsE,
    value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) listCertTy allCertsC })
  let flatE := mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE
  let fullPf := mkApp5 (mkConst ``guestCodes_eq_of_certs_eq)
    allCertsC restCertsE flatE (mkConst certsEqNm) flatPf
  let codeEqFlatNm := shardNs ++ `guest_code_eq_flatten
  let guestCodeC := mkConst ``GuestAll.guestX64Code
  let flatEqTy := mkApp3 (mkConst ``Eq [.succ .zero]) progTy guestCodeC flatE
  withCurrHeartbeats <| addThm codeEqFlatNm fullPf (some flatEqTy)
  return { dsNames, dsConsts, chunksListE, codeEqFlatNm }

private def emitCheckShardLocalDirect (chkNm : Name) (rcE progE : Lean.Expr)
    (encNm imgNm metaNm : Name) (rawVal : Nat)
    (range : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : MetaM Unit := do
  let ((pc0, br0, li0), (pc1, br1, li1)) := range
  let (labelsC, nLabelsC, textC) :=
    (mkConst (metaNm ++ `labels), mkConst (metaNm ++ `nLabels), mkConst (imgNm ++ `textNat))
  let (chunkC, hintsC, symsC) :=
    (lit rawVal, mkConst (encNm ++ `hints), mkConst (encNm ++ `syms))
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let chunkLhs := mkApp3 (mkConst ``natSlice) textC (lit pc0) (lit (pc1 - pc0))
  let chunkPf := mkEqRefl natTy chunkLhs
  let lenPf := mkEqRefl natTy (mkApp (mkConst ``List.length [.zero]) natTy |>.app hintsC)
  let dirsLhs := mkAppN (mkConst ``checkDirsLocal)
    #[rcE, labelsC, nLabelsC, chunkC, lit pc0, progE, hintsC, lit pc0, lit br0, lit li0,
      mkListNil pairTy]
  let dirsTy := mkOptionTy (mkPairTy natTy (mkPairTy natTy (mkPairTy natTy (mkListTy pairTy))))
  let dirsPf := mkEqRefl dirsTy dirsLhs
  let ty := mkAppN (mkConst ``DirChunkOk)
    #[rcE, labelsC, nLabelsC, textC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC]
  let val := mkAppN (mkConst ``dirChunkOk_of_local)
    #[rcE, labelsC, nLabelsC, textC, chunkC, progE, hintsC, lit pc0, lit pc1, lit br0, lit br1,
      lit li0, lit li1, symsC, chunkPf, lenPf, dirsPf]
  addThm chkNm val (some ty)

private def emitX64ImgLitNoncompFromAcc (imgNm metaNm : Name) (acc totalLen : Nat)
    (exportsE : Lean.Expr) : MetaM Unit := do
  let natTy := mkConst ``Nat
  let pairTy := mkPairTy (mkConst ``String) natTy
  let entriesTy := mkListTy pairTy
  let textNm := imgNm ++ `textNat
  let lenNm := imgNm ++ `len
  let entriesNm := imgNm ++ `entries
  let validNm := imgNm ++ `valid
  addDef textNm natTy (lit acc) false
  addDef lenNm natTy (lit totalLen) true
  addDef entriesNm entriesTy (mkConst (metaNm ++ `entries)) true
  addDef imgNm (mkConst ``CodeImage)
    (mkApp3 (mkConst ``CodeImage.ofNat) (mkConst ``NativeArch.x86_64)
      (mkConst textNm) (mkConst entriesNm)) false
  addEqTrue validNm
    (mkApp4 (mkConst ``CodeImage.checkValidNat) (mkConst textNm) (mkConst lenNm)
      (mkConst entriesNm) exportsE)
  let shiftLhs ← mkAppM ``HShiftRight.hShiftRight
    #[mkConst textNm, ← mkAppM ``HMul.hMul #[lit 8, mkConst lenNm]]
  addEqThm (imgNm ++ `shift_ok) natTy shiftLhs (lit 1)
  let specPf := mkAppN (mkConst ``CodeImage.checkValidNat_spec)
    #[mkConst ``NativeArch.x86_64, mkConst textNm, mkConst lenNm, mkConst entriesNm,
      exportsE, mkConst validNm]
  let hmaxPf ← mkAppM ``And.left #[← mkAppM ``And.right #[← mkAppM ``And.right #[specPf]]]
  let h40lt64 ← mkAppOptM ``Nat.lt_add_of_pos_right
    #[some (lit 24), some (lit 40), some (mkApp (mkConst ``Nat.zero_lt_succ) (lit 23))]
  let hpow ← mkAppM ``Nat.pow_lt_pow_right #[mkApp (mkConst ``Nat.lt_succ_self) (lit 1), h40lt64]
  addThm (imgNm ++ `len_lt) (← mkAppM ``Nat.lt_trans #[hmaxPf, hpow])

run_cmd do
  let ns ← getCurrNamespace
  let imgNm := ns ++ `shippedAriscaImg
  let shardNs := imgNm ++ `shards
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let dirTy := mkConst ``Kraken.X64.Directive
  let progTy := mkConst ``Kraken.X64.Program
  let (progE, exportsE, hostCodeE) ← liftTermElabM do
    let progE ← elabChecked (← `(shippedAriscaX64Code)) progTy
    let exportsE ← elabChecked (← `(["bv_solve_bytes_arisca_native"])) (mkListTy (mkConst ``String))
    let hostCodeE ← elabChecked
      (← `(baHostPreCert.code ++ (CertH0Mp.f_mp.code ++ baHostPostCert.code))) progTy
    return (progE, exportsE, hostCodeE)
  let gShards ← liftTermElabM <| emitGuestShards shardNs dirTy progTy
  let hNames : Array Name := #[``hds0, ``hds1, ``hds2, ``hds3, ``hds4, ``hds5, ``hds6]
  let hConsts : Array Lean.Expr := hNames.map mkConst
  let hListE := mkListExpr progTy hConsts.toList
  let dsConsts := gShards.dsConsts ++ hConsts
  let dsNames := gShards.dsNames ++ hNames
  let chunksListE := mkListExpr progTy dsConsts.toList
  let codeEqFlatNm := shardNs ++ `code_eq_flatten
  liftTermElabM <| withCurrHeartbeats do
    let listProgTy := mkListTy progTy
    let hlPf := mkEqRefl listProgTy chunksListE
    let pf := mkAppN (mkConst ``flatten_combine2)
      #[mkConst ``GuestAll.guestX64Code, hostCodeE,
        gShards.chunksListE, hListE, chunksListE,
        mkConst gShards.codeEqFlatNm, mkConst ``hostCode_eq_flatten, hlPf]
    let flatE := mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE
    let flatEqTy := mkApp3 (mkConst ``Eq [.succ .zero]) progTy progE flatE
    addThm codeEqFlatNm pf (some flatEqTy)
  let allShards : EmittedShards := { dsNames, dsConsts, chunksListE, codeEqFlatNm }
  let numShards := dsConsts.size
  let mut shardItems : Array (Array X64SketchItem) := Array.mkEmpty numShards
  let mut sketches : Array (Nat × Nat × Array (String × Nat)) := Array.mkEmpty numShards
  for j in [:numShards] do
    let (items, byteLen, brEnd) ← liftTermElabM <|
      withCurrHeartbeats <| sketchProgram rcE dsConsts[j]!
    let lbls := items.filterMap fun it => if it.kind == 0 then some (it.name, it.pc) else none
    shardItems := shardItems.push items
    sketches := sketches.push (byteLen, brEnd, lbls)
  let metaNm := shardNs ++ `meta
  let (labels, idxOf, starts) ← liftTermElabM <| withCurrHeartbeats <|
    emitX64ImgMetaFromSketches metaNm sketches exportsE (sortSlices := 1) (emitSorted := false)
      (exposeMeta := false) (emitStarts := false)
  let sortedNm := shardNs ++ `sorted
  let nSort := 12
  let mut sortConsts : Array Lean.Expr := Array.mkEmpty nSort
  for j in [:nSort] do
    let sNm := shardNs ++ Name.mkSimple s!"sort{j}"
    liftTermElabM <| withCurrHeartbeats <| emitX64SortedShard sNm metaNm j nSort
    sortConsts := sortConsts.push (mkConst sNm)
  liftTermElabM <| withCurrHeartbeats <| emitX64ChainSorted sortedNm metaNm sortConsts
  let totalLen := starts[numShards]!.1
  let mut acc := 1 <<< (8 * totalLen)
  let mut encNms : Array Name := Array.mkEmpty numShards
  let mut rawVals : Array Nat := Array.mkEmpty numShards
  for j in [:numShards] do
    let encNm := shardNs ++ Name.mkSimple s!"enc{j}"
    let range := (starts[j]!, starts[j + 1]!)
    let rawVal ← liftTermElabM <| withCurrHeartbeats <|
      emitX64EncodeShardFromItems encNm rcE shardItems[j]! labels idxOf range j
    acc := acc + (rawVal <<< (8 * range.1.1))
    encNms := encNms.push encNm
    rawVals := rawVals.push rawVal
  liftTermElabM <| withCurrHeartbeats <|
    emitX64ImgLitNoncompFromAcc imgNm metaNm acc totalLen exportsE
  let mut chkConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let chkNm := shardNs ++ Name.mkSimple s!"chk{j}"
    liftTermElabM <| withCurrHeartbeats <|
      emitCheckShardLocalDirect chkNm rcE dsConsts[j]! encNms[j]! imgNm metaNm rawVals[j]!
        (starts[j]!, starts[j + 1]!)
    chkConsts := chkConsts.push (mkConst chkNm)
  liftTermElabM <| withCurrHeartbeats <|
    emitX64ChainImageWithStarts imgNm metaNm rcE progE chunksListE chkConsts
      (mkConst codeEqFlatNm) starts (sortedPf? := some (mkConst sortedNm))
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.abiClean ``LeanQbe.T.Amd64.Native.abiClean_flatten allShards
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "noBareRel" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg_flatten allShards

end

end

end LocalImgCheck

public theorem shippedArisca_abiClean : abiClean shippedAriscaX64Code = true :=
  shippedAriscaImg.shards.abiClean_prog

public theorem shippedArisca_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + shippedAriscaImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (shippedAriscaImg.hostOf base).prog = true := by
  intro base _
  exact shippedAriscaImg.shards.noBareRel_prog

public theorem shippedAriscaImg_ok : ImageOk shippedAriscaImg ["bv_solve_bytes_arisca_native"] :=
  ImageOk.of_checkValidNat shippedAriscaImg.valid

/-- Host-pinned x86-64 realization of `shippedAriscaWasmUnit` (`0` build hypotheses). -/
@[expose] public noncomputable def shippedAriscaRealX64_pinned :
    Realization (pinnedSem shippedAriscaImg.hostOf) shippedAriscaWasmUnit where
  image := shippedAriscaImg
  exports := ["bv_solve_bytes_arisca_native"]
  lift := fun {fn} {abi} {dom} {post} hfn hcall => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
    subst hfn
    exact spec_of_nativeFnSpec shippedAriscaImg_ok
      (Nat.le_trans baNativeHost_bound_le (by decide))
      List.mem_cons_self hcall fun base hfit => by
        obtain ⟨hinf, hload⟩ := shippedAriscaImg.loaded base hfit
        exact ⟨hload, shippedAriscaX64_unit_fnSpec (shippedAriscaImg.hostOf base)
          hinf (fun i j l hi hj => hload.labels_unique i j l hi hj) abi.args.toList⟩

/-- Closed host-free x86-64 realization of `shippedAriscaWasmUnit` (`0` build hypotheses,
`abiClean`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def shippedAriscaRealX64 :
    Realization byteSem shippedAriscaWasmUnit :=
  let _ := shippedArisca_abiClean
  realize_byteSem shippedAriscaRealX64_pinned shippedAriscaImg_ok.size_lt
    shippedArisca_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `bv_solve_bytes_arisca_native`. -/
public theorem shippedAriscaX64_pinned_spec
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    shippedAriscaImg.Spec (pinnedSem shippedAriscaImg.hostOf)
      (ariscaWasmDom wmemCap workCap) "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi wmemCap workCap) ariscaWasmPost :=
  shippedAriscaRealX64_pinned.lift List.mem_cons_self
    (shippedAriscaWasm_callSpec wmemCap workCap)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for
`bv_solve_bytes_arisca_native`. -/
public theorem shippedAriscaX64_spec
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    shippedAriscaImg.Spec byteSem (ariscaWasmDom wmemCap workCap)
      "bv_solve_bytes_arisca_native" (ariscaWasmAbi wmemCap workCap) ariscaWasmPost :=
  shippedAriscaRealX64.lift List.mem_cons_self
    (shippedAriscaWasm_callSpec wmemCap workCap)

/-- Consistency: no contract of `bv_solve_bytes_arisca_native` is vacuous on admitted
inputs. -/
public theorem shippedAriscaX64_consistent
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000)
    {ins : NativeInputs} (hdom : ariscaWasmDom wmemCap workCap ins = true) :
    ¬ QbeCallSpec shippedAriscaWasmUnit "bv_solve_bytes_arisca_native"
        (ariscaWasmAbi wmemCap workCap) (ariscaWasmDom wmemCap workCap)
        (fun _ _ => False) :=
  shippedAriscaRealX64.consistent (P := shippedAriscaWasmProc wmemCap workCap)
    List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying
`ariscaWasmPost`. -/
public theorem shippedAriscaX64_exists_returns
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000)
    {ins : NativeInputs} (hdom : ariscaWasmDom wmemCap workCap ins = true) :
    ∃ obs, shippedAriscaImg.Returns byteSem "bv_solve_bytes_arisca_native"
        (ariscaWasmAbi wmemCap workCap) ins obs ∧
      (shippedAriscaWasmProc wmemCap workCap).Returns ins obs ∧
      ariscaWasmPost ins obs :=
  shippedAriscaRealX64.exists_returns (P := shippedAriscaWasmProc wmemCap workCap)
    List.mem_cons_self hdom

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
