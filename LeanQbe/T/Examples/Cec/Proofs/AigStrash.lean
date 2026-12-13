module

public import LeanQbe.T.Examples.Cec.Src.AigStrash
public import LeanQbe.T.Examples.Cec.Spec.AigStrash
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Proofs.AigStrash.HtLemmas
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_mk_and
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_aig_xor
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_aig_or
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.cec_strash_step

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.Header

@[expose] public def deps : List SpecEntry :=
  [ ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"bv_hash_pair", [i32, i32], [i32], cecBvHashPairSpec, true⟩ ]

public theorem specs_sigs :
    Spec.AigStrash.specs.map SpecEntry.sig = cec_strash_fns.map Fn.sig := rfl

public theorem cert :
    SegCert deps cec_strash_fns Spec.AigStrash.specs := by
  intro Γ hDeps hSat
  have hMkAnd := hSat.has (List.mem_of_getElem? (i := 0) rfl) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩,
      cec_mk_and_wp Γ (hDeps.has (List.mem_of_getElem? (i := 1) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_aig_xor_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_aig_or_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_strash_step_wp Γ (hDeps.has (List.mem_of_getElem? (i := 0) rfl) (by xfree)) hMkAnd⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.AigStrash
