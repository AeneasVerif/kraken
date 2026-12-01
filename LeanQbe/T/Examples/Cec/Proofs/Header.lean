module

public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Spec.Header
import LeanQbe.T.Examples.Cec.Proofs.Header.cec_rd32
import LeanQbe.T.Examples.Cec.Proofs.Header.cec_rd32_at
import LeanQbe.T.Examples.Cec.Proofs.Header.cec_next_u32
import LeanQbe.T.Examples.Cec.Proofs.Header.cec_hint_u32
import LeanQbe.T.Examples.Cec.Proofs.Header.cec_subst_lit
import LeanQbe.T.Examples.Cec.Proofs.Header.cec_read_cone

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Spec.Header

public theorem specs_sigs :
    Spec.Header.specs.map SpecEntry.sig = cec_hdr_fns.map Fn.sig := rfl

public theorem cert :
    SegCert ([] : List SpecEntry) cec_hdr_fns Spec.Header.specs := by
  intro Γ _ hSat
  have hRd : Γ.Has "cec_rd32" cecRd32Spec :=
    Env.Sat.has hSat (e := ⟨"cec_rd32", [i64], [i32], cecRd32Spec, true⟩)
      (by simp [Spec.Header.specs]) (fun _ _ _ _ _ h => h)
  have hRdAt : Γ.Has "cec_rd32_at" cecRd32AtSpec :=
    Env.Sat.has hSat (e := ⟨"cec_rd32_at", [i64, i64], [Ty.bool, i32], cecRd32AtSpec, true⟩)
      (by simp [Spec.Header.specs]) (fun _ _ _ _ _ h => h)
  have hHint : Γ.Has "cec_hint_u32" cecHintU32Spec :=
    Env.Sat.has hSat (e := ⟨"cec_hint_u32", [i64], [Ty.bool, i32], cecHintU32Spec, true⟩)
      (by simp [Spec.Header.specs]) (fun _ _ _ _ _ h => h)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_rd32_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, cec_rd32_at_wp Γ hRd⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_next_u32_wp Γ hRdAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_hint_u32_wp Γ hRdAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_subst_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_read_cone_wp Γ hHint⟩, trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.Header
