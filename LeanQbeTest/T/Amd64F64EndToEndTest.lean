module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.MainHints

/-!
# End-to-End C0 `f64` → Verified x86-64 `CodeImage` Smoke Test (`Amd64F64EndToEndTest`)

Elaborates a pure C0 scalar `f64` kernel (using `fadd`, `fsub`, `fmul`, `fdiv`, `c0_f64_fma`,
`c0_f64_sqrt`, `c0_f64_abs`, `fcmp`, `c0_f64_to_bits`, `c0_bits_to_f64`, `(f64)` int casts,
and `f64` memory loads/stores in loops) and compiles it all the way through `linked_seg_cert!`,
`x64_native_image`, `abiClean`, and `noBareRelLabel` (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64F64EndToEndTest

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

c0_decl! f64Smoke "
f64 f64_dot_fma(const f64 *a, const f64 *b, u64 n) {
  f64 acc = 0.0;
  u64 i = 0ULL;
  while (i < n) {
    acc = c0_f64_fma(a[i], b[i], acc);
    i = i + 1ULL;
  }
  return acc;
}

f64 f64_soft_thresh(f64 z, f64 lam, f64 denom) {
  f64 az = c0_f64_abs(z);
  if (az <= lam) {
    return 0.0;
  }
  f64 mag = (az - lam) / denom;
  if (z < 0.0) {
    return -mag;
  }
  return mag;
}

u64 f64_smoke_entry(const f64 *a, const f64 *b, u64 n, f64 *out) {
  f64 d = f64_dot_fma(a, b, n);
  f64 s = f64_soft_thresh(d, 0.5, 1.0 + (f64)n);
  f64 r = c0_f64_sqrt(c0_f64_abs(s));
  out[0ULL] = r;
  u64 bits = c0_f64_to_bits(r);
  if (c0_bits_to_f64(bits) >= 0.0) {
    return 1ULL;
  }
  return 0ULL;
}
"

open scoped LeanQbe.T in
linked_seg_cert! f64SmokeCert
  x64Target x64Layout x64LegalTarget x64LabelClean f64Smoke_module (hints := live) (chunkSize := 1)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image f64SmokeImg := f64SmokeCert.code exports ["f64_smoke_entry"]

theorem f64Smoke_abiClean : abiClean f64SmokeCert.code = true := by
  t_kernel_rfl

theorem f64Smoke_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + f64SmokeImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (f64SmokeImg.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck f64SmokeImg.check base).prog = true
  rw [(checkImage_loaded f64SmokeImg.check base hfit).1]
  t_kernel_rfl

#assert_std3 f64SmokeCert
#assert_std3 f64SmokeImg
#assert_std3 f64Smoke_abiClean
#assert_std3 f64Smoke_noBareRelLabel

end LeanQbeTest.T.Amd64F64EndToEndTest
