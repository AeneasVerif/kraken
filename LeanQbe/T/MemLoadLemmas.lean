module

public import LeanQbe.T.MemLoadLemmas1
public import LeanQbe.T.MemLoadLemmas2
public import LeanQbe.T.MemLoadLemmas3
public import LeanQbe.T.MemLoadLemmas4
public import LeanQbe.T.MemLoadLemmas5

/-!
# Correctness of `MemLoad` and `AssumeElim`

Thin re-export facade over `MemLoadLemmas1`–`MemLoadLemmas5`.

* `memLoad_wp`, `memLoad_wf`, `Func.memLoad_wf`, `Func.memLoad_spec`.
* `assumeElim_wp`, `assumeElim_wf`, `Func.assumeElim_wf`, `Func.assumeElim_spec`.
-/

set_option autoImplicit false
