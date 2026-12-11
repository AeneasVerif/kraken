/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S00
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S01
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S02
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S03
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S04
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S05
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S06
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S07
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.S08

/-!
# Sharded Callee Table for `GuestWm.guestWm` (`LeanQbe.T.Examples.Native.AriscaWasmCallees`)

Assembles the `9` per-shard kernel-verified callee tables (`S00..S08`, `310` functions total) into
`guestWmCallees` and proves `checkFuncsCallees guestWm.funcs guestWmCallees = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees

open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm

/-- Precomputed deduplicated callee lists for all `310` functions of `guestWm`. -/
@[expose] public def guestWmCallees : List (List Nat) :=
  S00.calleesS00 ++ S01.calleesS01 ++ S02.calleesS02 ++ S03.calleesS03 ++ S04.calleesS04 ++
    S05.calleesS05 ++ S06.calleesS06 ++ S07.calleesS07 ++ S08.calleesS08

/-- Sharded kernel-checked callee table validity for `guestWm`. -/
public theorem guestWm_callees :
    checkFuncsCallees guestWm.funcs guestWmCallees = true := by
  change checkFuncsCallees
    (GuestWmWasmS00.funcsS00 ++ GuestWmWasmS01.funcsS01 ++ GuestWmWasmS02.funcsS02 ++
      GuestWmWasmS03.funcsS03 ++ GuestWmWasmS04.funcsS04 ++ GuestWmWasmS05.funcsS05 ++
      GuestWmWasmS06.funcsS06 ++ GuestWmWasmS07.funcsS07 ++ GuestWmWasmS08.funcsS08)
    (S00.calleesS00 ++ S01.calleesS01 ++ S02.calleesS02 ++ S03.calleesS03 ++ S04.calleesS04 ++
      S05.calleesS05 ++ S06.calleesS06 ++ S07.calleesS07 ++ S08.calleesS08) = true
  exact checkFuncsCallees_append
    (checkFuncsCallees_append
      (checkFuncsCallees_append
        (checkFuncsCallees_append
          (checkFuncsCallees_append
            (checkFuncsCallees_append
              (checkFuncsCallees_append
                (checkFuncsCallees_append S00.shardCalleesS00 S01.shardCalleesS01)
                S02.shardCalleesS02)
              S03.shardCalleesS03)
            S04.shardCalleesS04)
          S05.shardCalleesS05)
        S06.shardCalleesS06)
      S07.shardCalleesS07)
    S08.shardCalleesS08

end LeanQbe.T.Examples.Native.AriscaWasmCallees
