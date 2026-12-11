/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.FastInterp.Realization

/-!
# Precompiled Verified Interpreter & `Pack64VM` Anchor (`BvDecideQbe.InterpFast`)

Minimal arch-free precompiled library (`precompileModules := true`) ensuring Lake links
`LeanQbeFastInterpDeps:shared`, `LeanQbePack64VM:shared`, `LeanQbeFastInterpRuntime:shared`, and
`LeanQbeFastInterpAttest:shared` into `lake lean` and tactic elaboration sessions.
-/

set_option autoImplicit false
