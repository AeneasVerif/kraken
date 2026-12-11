module

public import LeanQbe.T.OptFlatLoop
public import LeanQbe.T.OptFlatLoopLemmas0
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.LoopRotateLemmas1
import LeanQbe.T.LoopRotateLemmas

/-!
# Loop-Rotation Rewriter Equivalence Proofs (`loopRotateFlat_eq`)

Proves exact `=` correspondence (`std3` axioms only) between native `TFlat`
`OptFlatLoop.loopRotateFlat` and `Func.loopRotate`. Re-exports `OptFlatLoopLemmas0` (`licmFlat`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace OptFlatLoop

/-- `loopRotateFlat as tf cfg = reifyFunc (Func.loopRotate (denoteFunc tf) cfg)`
under `wfCheck = true`. -/
theorem loopRotateFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    loopRotateFlat as tf cfg = reifyFunc (Func.loopRotate (denoteFunc (as := as) tf) cfg) := by
  dsimp only [loopRotateFlat, Func.loopRotate]
  rw [reifyFunc_denoteFunc_eq tf hwf,
    reifyFunc_denoteFunc_eq _ (RotImpl.loopRotateFlat_wfCheck tf cfg hwf)]

flat_pass_corollaries_tail cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig,
  loopRotateFlat, Func.loopRotate, Func.loopRotate_wf,
  loopRotateFlat_eq, denoteFunc_loopRotateFlat, loopRotateFlat_wfCheck,
  loopRotateFlatFn, loopRotateFlatFn_toFn, loopRotateFlatFn_wfCheck

end OptFlatLoop
end LeanQbe.T
