/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_classify` (`Spec.Internal.kissat_classify`)

Small-footprint contract for `kissat_classify(h)` (`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64

/-- Small-footprint contract for `kissat_classify(h)`: reads `h.num_binary` and `h.num_irred`
and updates bit `1` (`bigbig`) of `watermark4` in `M6HdrExt`. -/
@[expose] def kissatClassifySpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (hd : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      let clauses := hd.num_binary + hd.num_irred
      let bigbig : Bool :=
        (100000#64).ult clauses && (clauses * 990#64).ule (hd.num_binary * 1000#64)
      let wm4 := wm4Read ext
      let wm4' := if bigbig then wm4 ||| 2#64 else wm4 &&& ~~~2#64
      ∀ ext' m',
        ext' = wm4Write ext wm4' →
        (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Internal
