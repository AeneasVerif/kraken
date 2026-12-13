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
  have hRdAt := hSat.has (List.mem_of_getElem? (i := 1) rfl) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_rd32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_rd32_at_wp Γ (hSat.has (List.mem_of_getElem? (i := 0) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_next_u32_wp Γ hRdAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_hint_u32_wp Γ hRdAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_subst_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_read_cone_wp Γ (hSat.has (List.mem_of_getElem? (i := 3) rfl) (by xfree))⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.Header
