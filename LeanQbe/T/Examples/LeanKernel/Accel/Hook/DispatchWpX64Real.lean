/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.MainSplice
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegCert
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.NativeBridge
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegCert

/-!
# Closed Host-Free SysV x86-64 `qbe_realize` Artifact (`Hook.DispatchWpX64Real`)

Assembles the sharded SysV x86-64 `CodeImage` (`lkWpHookX64Img`) and closed
`Realization Amd64.Native.byteSem lkWpHookUnit` (`lkWpHookX64Real`) for all `71` functions
of `lkWpHookUnit` (`0` Arm64 imports, `<= std3` guarded directly via `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert

public section

qbe_realize lkWpHookUnit exports
  ["lk_ro_is_ptr", "lk_ro_obj_tag", "lk_ro_ctor_get", "lk_ro_mpz_valid",
   "lk_ro_name_eq", "lk_ro_expr_is_ground", "lk_ro_expr_eq", "lk_ro_trie_find_child",
   "lk_ro_env_find", "lk_ro_check_pin_entry", "lk_ro_verify_env_pinned",
   "lk_ro_recognize_trigger", "lk_ro_sized_bytes_len", "lk_ro_sized_bytes_copy",
   "lk_hook_eval_ro", "lk_ro_cinfo_is_safe_decl", "lk_ro_vis_contains",
   "lk_ro_vis_enqueue", "lk_ro_enqueue_cinfo_names", "lk_ro_push_cinfo_exprs",
   "lk_hook_prepare_wp_ro"]
  (name := lkWpHookX64) (cert := lkWpHookX64SegCert) (imageShards := 16)

end

#assert_std3 lkWpHookX64Real

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64
