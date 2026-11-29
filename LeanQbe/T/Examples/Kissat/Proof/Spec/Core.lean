/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Modifies
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Header
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts2
public import Kraken.Mem
public import Kraken.Separation

/-!
# Canonical XFree-by-Construction Contract Combinators & Framing Algebra (`Proof.Spec.Core`)

Pure specification-level combinators (zero theorems, zero tactics, zero `meta import`, zero
`C0Step` import):
1. `ExtFrame`, `CorePres`, `ScratchField` (`87` `FullScratch` fields), and `ScratchModifies`.
2. Five XFree-by-construction contract combinators: `PureContract`, `FnContract`, `FullContract`,
   `M6HdrContract`, `FullCfgContract`, and `M6HdrCfgContract` (with `extraArgs` after `h`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Spec

open LeanQbe.T
open Kraken.Bedrock2.Test

/-! ## 1. `M6HdrExt` & `FullScratch` Framing Algebras -/

/-- Preservation policy for the `288`-word `M6HdrExt` prefix (`c.hdr - 2304`). -/
inductive ExtFrame where
  | preserveAll
  | w2aOnly
  | w2bOnly
  | initPres
  | any
  deriving DecidableEq, Repr

@[expose] def ExtFrame.rel : ExtFrame → List (BitVec 64) → List (BitVec 64) → Prop
  | .preserveAll, ext, ext' => ext' = ext
  | .w2aOnly,     ext, ext' => M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ M6ExtW2bPres ext ext'
  | .w2bOnly,     ext, ext' => M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ M6ExtW2aPres ext ext'
  | .initPres,    ext, ext' => M6HdrExtInitOk ext → M6HdrExtInitOk ext'
  | .any,         _,   _    => True

/-! ## 2. The Five XFree-by-Construction Contract Combinators -/

/-- 1. Pure zero-memory contract (`Float64`, pure bitops, `Config` masks, sizing math). -/
structure PureContract (as rs : List Ty) where
  pre  : Tup Val as → Prop := fun _ => True
  post : Tup Val as → Tup Val rs → Prop

@[expose] def PureContract.toSpec {as rs} (K : PureContract as rs) : Spec as rs :=
  fun args m Q _ => K.pre args ∧ ∀ res, K.post args res → Q res m

@[expose] def PureContract.det {as rs} (f : Tup Val as → Tup Val rs) : Spec as rs :=
  PureContract.toSpec { post := fun a r => r = f a }

/-- 2. General frame-polymorphic raw-memory / custom-footprint contract (`bytes`, `region`,
`array64`, `K6Mem`, `K6BufMem`, `init_ptrs`, `init_arenas`, `solve_bytes`).
Splits pure `post` from spatial `postMem` so `∃` never appears inside `⋆`. -/
structure FnContract (as rs : List Ty) (W W' : Type) where
  pre     : Tup Val as → W → Prop
  mem     : Tup Val as → W → (Mem 64 → Prop)
  post    : Tup Val as → W → Tup Val rs → W' → Prop
  postMem : Tup Val as → W → Tup Val rs → W' → (Mem 64 → Prop)

@[expose] def FnContract.toSpec {as rs W W'} (K : FnContract as rs W W') : Spec as rs :=
  fun args m Q _ =>
    ∃ (w : W) (R : Mem 64 → Prop),
      K.pre args w ∧ (K.mem args w ⋆ R) m ∧
      ∀ res w' m', K.post args w res w' → (K.postMem args w res w' ⋆ R) m' → Q res m'

/-- 3. Fixed-`FullCfg`, `FullMem`-threaded solver contract.
Enforces `h = c.hdr` and `s.LengthsOk c` / `s'.LengthsOk c` automatically; lifts to
`FullM6HdrMem` for free by framing `m6ExtMem` into `R`. -/
structure FullContract (extraArgs rs : List Ty) (W : Type) where
  pre  : FullCfg → FullState → Tup Val extraArgs → W → Prop
  post : FullCfg → FullState → Tup Val extraArgs → W → Tup Val rs → FullState → Prop

@[expose] def FullContract.toSpec {extraArgs rs W} (K : FullContract extraArgs rs W) :
    Spec (i64 :: extraArgs) rs :=
  fun (h, args) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (w : W) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ K.pre c s args w ∧ (FullMem c s ⋆ R) m ∧
      ∀ res s' m', s'.LengthsOk c → K.post c s args w res s' →
        (FullMem c s' ⋆ R) m' → Q res m'

/-- 4. Fixed-`FullCfg`, `FullM6HdrMem`-threaded contract (for fns touching `M6HdrExt`). -/
structure M6HdrContract (extraArgs rs : List Ty) (W : Type) where
  extFrame : ExtFrame := .any
  pre      : FullCfg → List (BitVec 64) → FullState → Tup Val extraArgs → W → Prop
  post     : FullCfg → List (BitVec 64) → FullState → Tup Val extraArgs → W →
             Tup Val rs → List (BitVec 64) → FullState → Prop

@[expose] def M6HdrContract.toSpec {extraArgs rs W} (K : M6HdrContract extraArgs rs W) :
    Spec (i64 :: extraArgs) rs :=
  fun (h, args) m Q _ =>
    ∃ (c : FullCfg) (ext : List (BitVec 64)) (s : FullState) (w : W) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrCfgOk c ∧ M6HdrExtOk ext ∧ s.LengthsOk c ∧
      K.pre c ext s args w ∧ (FullM6HdrMem c ext s ⋆ R) m ∧
      ∀ res ext' s' m',
        M6HdrExtOk ext' → K.extFrame.rel ext ext' → s'.LengthsOk c →
        K.post c ext s args w res ext' s' →
        (FullM6HdrMem c ext' s' ⋆ R) m' → Q res m'

/-- 5a. Cfg-updating `FullMem` contract (`FullCfgCompat c c'`). -/
structure FullCfgContract (extraArgs rs : List Ty) (W : Type) where
  pre  : FullCfg → FullState → Tup Val extraArgs → W → Prop
  post : FullCfg → FullState → Tup Val extraArgs → W → Tup Val rs → FullCfg → FullState → Prop

@[expose] def FullCfgContract.toSpec {extraArgs rs W} (K : FullCfgContract extraArgs rs W) :
    Spec (i64 :: extraArgs) rs :=
  fun (h, args) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (w : W) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ K.pre c s args w ∧ (FullMem c s ⋆ R) m ∧
      ∀ res c' s' m',
        FullCfgCompat c c' → s'.LengthsOk c' → K.post c s args w res c' s' →
        (FullMem c' s' ⋆ R) m' → Q res m'

/-- 5b. Cfg-updating `FullM6HdrMem` contract. -/
structure M6HdrCfgContract (extraArgs rs : List Ty) (W : Type) where
  extFrame : ExtFrame := .any
  pre      : FullCfg → List (BitVec 64) → FullState → Tup Val extraArgs → W → Prop
  post     : FullCfg → List (BitVec 64) → FullState → Tup Val extraArgs → W →
             Tup Val rs → FullCfg → List (BitVec 64) → FullState → Prop

@[expose] def M6HdrCfgContract.toSpec {extraArgs rs W} (K : M6HdrCfgContract extraArgs rs W) :
    Spec (i64 :: extraArgs) rs :=
  fun (h, args) m Q _ =>
    ∃ (c : FullCfg) (ext : List (BitVec 64)) (s : FullState) (w : W) (R : Mem 64 → Prop),
      h = c.hdr ∧ FullM6HdrCfgOk c ∧ M6HdrExtOk ext ∧ s.LengthsOk c ∧
      K.pre c ext s args w ∧ (FullM6HdrMem c ext s ⋆ R) m ∧
      ∀ res c' ext' s' m',
        FullCfgCompat c c' → FullM6HdrCfgOk c' → M6HdrExtOk ext' →
        K.extFrame.rel ext ext' → s'.LengthsOk c' →
        K.post c ext s args w res c' ext' s' →
        (FullM6HdrMem c' ext' s' ⋆ R) m' → Q res m'

end LeanQbe.T.Examples.Kissat.Proof.Spec
