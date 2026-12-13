module

public import LeanQbe.T.LeanLCNF.Splice
public meta import LeanQbe.T.LeanLCNF.Splice

/-!
# Backwards-Compatible `Bootstrap0` Re-Export Shim for `LeanLCNF.Splice` (`Splice0`)

General `LeanLCNF` topological splicing (`splice_lcnf_tflat!`, `lcnf_lower_thm!`,
`eval_dir_stats!`) lives in `LeanQbe.T.LeanLCNF.Splice`. This thin shim preserves
`LeanQbe.T.Bootstrap0.*` aliases for existing Stage A–C self-hosting callers while keeping
`LeanQbe.T.Bootstrap0.*` strictly quarantined as an optional milestone target (`LeanQbeBootstrap0`)
with distinct wire formats and trust/execution boundaries:
* **`"LQB0\x01"` (`Bootstrap0.Codec0` / `TFlatModule0`)**: self-hosting typed multi-width
  (`b8..b64`) x86-64 AOT compiler IR (`80` C0 runtime externs, signed division, lexical `.group`
  blocks, AT&T assembly emission).
* **`"LQBA"` (`Examples.LeanKernel.Accel.Lqb0`)**: 30-opcode pure-`Nat` SFI single-literal bytecode
  wire format executed by `runSafeLqb0`, `CoreVM`, `JitX64`, and `JitA64`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

export LeanQbe.T.LeanLCNF (reorderBy reorderBy_perm)

meta section

export LeanQbe.T.LeanLCNF
  (spliceTFlatFn topoSortTFlat tflatFnListTy tflatFnListLit addLowerThm addPermThm
   evalModuleDirCounts)

end

end LeanQbe.T.Bootstrap0
