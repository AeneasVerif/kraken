/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Lib.Contracts

/-!
# Small-Footprint Contract Proof Combinators (`Kissat.Proofs.Lib.ContractLemmas`)

`XFree`, `intro`, and `elim` lemmas for `Kissat.Spec.Lib.Contracts` (`PureContract`,
`ReadContract`, `StateContract`, `FnContract`) with ZERO `Src.*`, ZERO `FullMem`, and ZERO
`HdrRecord` dependencies.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Lib

open Std.ExtHashMap
open LeanQbe.T

theorem PureContract.toSpec_xfree {as rs : List Ty} (K : PureContract as rs) :
    K.toSpec.XFree :=
  fun _ _ _ _ _ h => h

theorem PureContract.det_xfree {as rs : List Ty} (f : Tup Val as → Tup Val rs) :
    (PureContract.det f).XFree :=
  fun _ _ _ _ _ h => h

theorem PureContract.det_intro {as rs : List Ty} {f : Tup Val as → Tup Val rs}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hQ : Q (f args) m) :
    PureContract.det f args m Q X :=
  ⟨trivial, fun _ h => h ▸ hQ⟩

theorem PureContract.det_elim {as rs : List Ty} {f : Tup Val as → Tup Val rs}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : PureContract.det f args m Q X) :
    Q (f args) m :=
  h.2 (f args) rfl

theorem PureContract.intro {as rs : List Ty} {K : PureContract as rs}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hpre : K.pre args) (hQ : ∀ res, K.post args res → Q res m) :
    K.toSpec args m Q X :=
  ⟨hpre, hQ⟩

theorem PureContract.elim {as rs : List Ty} {K : PureContract as rs}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : K.toSpec args m Q X) :
    K.pre args ∧ ∀ res, K.post args res → Q res m :=
  h

theorem ReadContract.toSpec_xfree {as rs : List Ty} {W : Type} (K : ReadContract as rs W) :
    K.toSpec.XFree :=
  fun _ _ _ _ _ h => h

theorem ReadContract.intro {as rs : List Ty} {W : Type} {K : ReadContract as rs W}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (w : W) (R : Mem 64 → Prop) (hpre : K.pre args w) (hmem : (K.mem args w ⋆ R) m)
    (hQ : ∀ res, K.post args w res → Q res m) :
    K.toSpec args m Q X :=
  ⟨w, R, hpre, hmem, hQ⟩

theorem ReadContract.elim {as rs : List Ty} {W : Type} {K : ReadContract as rs W}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : K.toSpec args m Q X) :
    ∃ (w : W) (R : Mem 64 → Prop),
      K.pre args w ∧ (K.mem args w ⋆ R) m ∧ ∀ res, K.post args w res → Q res m :=
  h

theorem StateContract.toSpec_xfree {as rs : List Ty} {S : Type} (K : StateContract as rs S) :
    K.toSpec.XFree :=
  fun _ _ _ _ _ h => h

theorem StateContract.intro {as rs : List Ty} {S : Type} {K : StateContract as rs S}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (s : S) (R : Mem 64 → Prop) (hpre : K.pre args s) (hmem : (K.mem args s ⋆ R) m)
    (hQ : ∀ res s' m', K.frame s s' → K.post args s res s' →
      (K.mem args s' ⋆ R) m' → Q res m') :
    K.toSpec args m Q X :=
  ⟨s, R, hpre, hmem, hQ⟩

theorem StateContract.elim {as rs : List Ty} {S : Type} {K : StateContract as rs S}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : K.toSpec args m Q X) :
    ∃ (s : S) (R : Mem 64 → Prop),
      K.pre args s ∧ (K.mem args s ⋆ R) m ∧
      ∀ res s' m', K.frame s s' → K.post args s res s' →
        (K.mem args s' ⋆ R) m' → Q res m' :=
  h

theorem FnContract.toSpec_xfree {as rs : List Ty} {W W' : Type} (K : FnContract as rs W W') :
    K.toSpec.XFree :=
  fun _ _ _ _ _ h => h

theorem FnContract.intro {as rs : List Ty} {W W' : Type} {K : FnContract as rs W W'}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (w : W) (R : Mem 64 → Prop) (hpre : K.pre args w) (hmem : (K.mem args w ⋆ R) m)
    (hQ : ∀ res w' m', K.post args w res w' → (K.postMem args w res w' ⋆ R) m' → Q res m') :
    K.toSpec args m Q X :=
  ⟨w, R, hpre, hmem, hQ⟩

theorem FnContract.elim {as rs : List Ty} {W W' : Type} {K : FnContract as rs W W'}
    {args : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : K.toSpec args m Q X) :
    ∃ (w : W) (R : Mem 64 → Prop),
      K.pre args w ∧ (K.mem args w ⋆ R) m ∧
      ∀ res w' m', K.post args w res w' → (K.postMem args w res w' ⋆ R) m' → Q res m' :=
  h

end LeanQbe.T.Examples.Kissat.Spec.Lib
