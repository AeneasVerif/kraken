/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_create
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_destroy
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_init
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_bwrite
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_bread
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_bwrite_ex
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_bputs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_bgets
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_ctrl
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_mem_callback_ctrl
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.bssl_bio_s_mem
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical Upward-Only Hub for `Crypto.Bio.BioMem` (`11` Functions)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem

public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_bio_mem_fns.map Fn.sig := rfl

public theorem specs_nodup (ro : RoState) :
    ((specs ro).map SpecEntry.name).Nodup := by
  dsimp only [specs, List.map, SpecEntry.name]; decide

public theorem specs_noExit (ro : RoState) :
    (specs ro).all SpecEntry.noExit = true := rfl

#assert_std3 specs_sigs
#assert_std3 specs_nodup
#assert_std3 specs_noExit

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
