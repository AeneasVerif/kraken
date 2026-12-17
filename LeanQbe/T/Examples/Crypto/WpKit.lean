/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes

/-!
# Shared Plain-WP Branch & Bytes/Region Helpers (`LeanQbe.T.Examples.Crypto.WpKit`)

Tiny shared helpers (`wp_jnz_var`, `sep_bytes_to_region`) factored out of `Crypto/{Sha384, Sha512,
HmacHkdf}` plain-WP proofs (`<= std3`, `0` FrameCalc/CT imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.WpKit

open Std.ExtHashMap LeanQbe.T

public theorem wp_jnz_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {e1 e2 : Expr Val Cont rs} (ht : c = true → wp Γ Q X e1 m)
    (hf : c = false → wp Γ Q X e2 m) : wp Γ Q X (.jnz (Arg.var c) e1 e2) m :=
  ⟨ht, hf⟩

public theorem sep_bytes_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : bs.length = n)
    (hm : (bytes a bs ⋆ R) m) : (region a n ⋆ R) m :=
  let ⟨m1, m2, hu, hd, hb, hR⟩ := sep_iff.mp hm
  sep_iff.mpr ⟨m1, m2, hu, hd, ⟨bs, hn, hb.symm⟩, hR⟩

end LeanQbe.T.Examples.Crypto.WpKit
