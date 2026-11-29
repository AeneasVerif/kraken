module

import LeanQbe.T.Logic.SepTree
import LeanQbe.T.Logic.SlabChain

/-!
# Tests for `SepTree` and `SlabChain`

Verifies standard axioms (`[propext, Classical.choice, Quot.sound]`) for `SepTree` and
`SlabChain` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SlabLayoutTest

open LeanQbe.T

section

#print axioms SepTree.eval_eq_focus
#print axioms SepTree.focus
#print axioms SepTree.unfocus_eq
#print axioms SlabChain.to_region
#print axioms SlabChain.balancedTree_to_region

end

end LeanQbeTest.T.SlabLayoutTest
