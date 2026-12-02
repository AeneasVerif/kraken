module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LratBytes
public import LeanQbe.T.Examples.LratBytes.Proofs.LegacyEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Verified Full-RAT Binary LRAT Procedure (`LeanQbe.T.Examples.Native.LratBytes`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`) QBE-IR full Binary LRAT
(`RUP + RAT + deletion`) UNSAT checker packaged once as a `QbeUnit` and `NativeProc`:
- `lratUnit`: verified 8-function `QbeUnit` (`lratBytesModule`, `lratBytesEnv`,
  `lratBytesEnv_moduleOk`).
- `lratAbi`, `lratDom`, `lratPost`: single arch-free byte-buffer ABI, length-only domain, and
  UNSAT soundness postcondition (`rc = 1 → ∃ cnf, parseDimacs ins[0] = some cnf ∧ cnf.Unsat`).
- `lrat_callSpec`, `lratProc`: proved once at the QBE-IR level for every scratch length `workLen`,
  shared by both x86-64 and AArch64 realizations without any per-arch obligation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.LratBytes

open Std.ExtHashMap Std.Sat
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.LratBytes

/-- Verified QBE unit for full Binary LRAT (`RUP + RAT + deletion`). -/
@[expose] public def lratUnit : QbeUnit :=
  ⟨lratBytesModule, lratBytesEnv, lratBytesEnv_moduleOk⟩

/-- Byte-buffer C ABI for `lrat_check_bytes(cnf_ptr, cnf_len, prf_ptr, prf_len, work_ptr,
work_len)` with zero-initialized mutable scratch `#[workLen]`. -/
@[expose] public def lratAbi (workLen : Nat := 512) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable input domain for `lrat_check_bytes` (`cnf`, `prf`, total arena `≤ 2^40` B). -/
@[expose] public def lratDom (workLen : Nat := 512) : NativeDom :=
  nativeArenaDom (lratAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: returns `0`/`1`, and `1` certifies `ins[0]` parses to an UNSAT CNF. -/
@[expose] public def lratPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 → (h : 0 < ins.size) → ∃ cnf, parseDimacs ins[0] = some cnf ∧ cnf.Unsat)

/-- Arch-free `QbeCallSpec` proof for `lrat_check_bytes` at any scratch length `workLen`. -/
public theorem lrat_callSpec (workLen : Nat := 512) :
    QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi workLen) (lratDom workLen) lratPost := by
  refine ⟨lratCheckBytes, ?_, rfl, fun _ h => h, ?_⟩
  · simp [lratBytesModule, lratBytesFns, lratUnit, nativeSig, lratAbi, NativeAbi.ofArgs]
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (lratAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (lratAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (lratAbi workLen).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [lratAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
        have hm' : ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hreg : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
              region p2 b2.length) m := sep_mono_r (fun _ hf => ⟨b2, rfl, hf.symm⟩) hm
          have hassoc : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
              region p2 b2.length) =
              ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆ arenaMem inRest) := by
            rw [sep_assoc (Eq (b0.At p0)), sep_assoc (Eq (b1.At p1)),
                sep_comm (arenaMem inRest) (region p2 b2.length)]
            simp only [sep_assoc]
          exact sep_cast hreg hassoc
        have hspec := lratBytesEnv_sound
          ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
          (by simp [lratBytesFns])
          (nativeArgs ((p0, b0) :: (p1, b1) :: inRest) [(p2, b2)] (lratAbi workLen).args.toList)
          m (fun rets m' => ∃ outs : NativeOutputs,
            ArenaReadsOuts m' [(p2, b2)] (lratAbi workLen).outs outs ∧
            lratPost ins ⟨rets.1, outs⟩) (fun _ _ _ _ => False)
          ⟨p0, p1, p2, b0, b1, b2.length, arenaMem inRest, rfl, hnw0, hnw1, hnw2, hm',
            fun r m' hr01 hunsat _ => ⟨#[], ArenaReadsOuts.empty, hr01, fun h1' hpos => by
              have hb0 : b0 = ins[0] := hinEq 0 hpos
              rw [← hb0]; exact hunsat h1'⟩⟩
        exact hspec
      · simp at hscrLen1

/-- Arch-free `NativeProc` for `lrat_check_bytes` with scratch length `workLen`. -/
@[expose] public def lratProc (workLen : Nat := 512) : NativeProc where
  unit := lratUnit
  fn := "lrat_check_bytes"
  abi := lratAbi workLen
  dom := lratDom workLen
  post := lratPost
  spec := lrat_callSpec workLen

private theorem lratDom_of_len_le {w : Nat} {a b : List UInt8}
    (ha : a.length ≤ 3000) (hb : b.length ≤ 3000) (hw : w ≤ 1000000) :
    lratDom w #[a, b] = true := by
  simp only [lratDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, lratAbi, NativeAbi.ofArgs], ?_⟩
  simp only [lratAbi, NativeAbi.ofArgs, maxNativeArenaBytes, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- Domain validity of the concrete RUP+deletion accepting LRAT input pair. -/
public theorem lratDom_nvAccept : lratDom 512 #[nvDimacsBytes, nvLratAcceptBytes] = true :=
  lratDom_of_len_le (by simp) (by simp) (by decide)

/-- Domain validity of the concrete rejecting LRAT input pair. -/
public theorem lratDom_nvReject : lratDom 512 #[nvDimacsBytes, nvLratRejectBytes] = true :=
  lratDom_of_len_le (by simp) (by simp) (by decide)

/-- Domain validity of the concrete non-RUP RAT accepting LRAT input pair. -/
public theorem lratDom_nvRatAccept :
    lratDom 1024 #[nvRatDimacsBytes, nvRatAcceptBytes] = true :=
  lratDom_of_len_le (by rw [nvRatDimacsBytes_eq]; simp) (by rw [nvRatAcceptBytes_eq]; simp)
    (by decide)

end LeanQbe.T.Examples.Native.LratBytes
