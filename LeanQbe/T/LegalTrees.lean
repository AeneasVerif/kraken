module

public import LeanQbe.T.LegalBase

/-!
# Legalization tree lifters and `legalOp` (Part 2)
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

namespace LeanQbe.T

/-! ## Generic tree lifters for unary, binary, ternary, comparison, select, and blend ops -/

/-- Legalize any leaf-wise unary op over `t`. -/
@[expose]
def legalUnaryTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (mkCode : (u : Ty) → OpCode [u] [u])
    (vecSupported : (u : Ty) → Bool)
    (onBool : Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (t : Ty) (xs : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) →
      (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
    (fun xs k => onBool xs.1 fun r => k (r, ()))
    (fun n xs k => onBits n xs.1 fun r => k (r, ()))
    (fun f xs k => onFloat f xs.1 fun r => k (r, ()))
    (fun t1 t2 xs k =>
      if h : target.keepsPacked (.pair t1 t2) then
        let xs' := packedToTup h xs
        if vecSupported (.pair t1 t2) then
          .let_ (op1 (mkCode (.pair t1 t2)) xs'.1) fun r => k (tupToPacked h (.var r.1, ()))
        else
          splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
          let rec goS (u : Ty) (fu : Tup (Arg V) (target.leafTys u))
              (cont : Tup (Arg V) (target.leafTys u) → Expr V L rs) : Expr V L rs :=
            Ty.casesOn (motive := fun u => Tup (Arg V) (target.leafTys u) →
                (Tup (Arg V) (target.leafTys u) → Expr V L rs) → Expr V L rs) u
              (fun fu cont => onBool fu.1 fun r => cont (r, ()))
              (fun n fu cont => onBits n fu.1 fun r => cont (r, ()))
              (fun f fu cont => onFloat f fu.1 fun r => cont (r, ()))
              (fun u1 u2 fxu cont =>
                let sp := tupSplit fxu
                goS u1 sp.1 fun r1 => goS u2 sp.2 fun r2 => cont (tupAppend r1 r2))
              fu cont
            termination_by structural u
          goS (.pair t1 t2) fx fun fres => packLeavesToLegal target (.pair t1 t2) fres k
      else
        let hf := Bool.eq_false_iff.mpr h
        let sp := tupSplit (splitToTup hf xs)
        legalUnaryTree target mkCode vecSupported onBool onBits onFloat t1 sp.1 fun r1 =>
        legalUnaryTree target mkCode vecSupported onBool onBits onFloat t2 sp.2 fun r2 =>
        k (tupToSplit hf (tupAppend r1 r2)))
    xs k
  termination_by structural t

/-- Legalize `bswap t` across scalar/pair types (splitting packed vectors since `bswap` is
scalar-only on target). -/
@[expose]
def legalBswapTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (xs : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  legalUnaryTree target .bswap (fun _ => false)
    (fun x cont => cont x)
    (fun n x cont =>
      let w := target.widenWidth n
      let nb := 8 * (n / 8)
      if nb == 0 then cont (.imm 0#w)
      else if nb == 8 then
        if n == 8 then cont x else emitMaskToN 8 w x cont
      else if n == w then
        .let_ (op1 (.bswap (.bits w)) x) fun r => cont (.var r.1)
      else if w % 8 == 0 then
        .let_ (op1 (.bswap (.bits w)) x) fun bw =>
        .let_ (op2 (.lshr (.bits w)) (.var bw.1) (.imm (BitVec.ofNat w (w - nb)))) fun r =>
        cont (.var r.1)
      else .hlt)
    (fun f x cont =>
      let fw := f.width
      if fw == 8 then cont x
      else
        .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) x) fun bx =>
        .let_ (op1 (.bswap (.bits fw)) (.var bx.1)) fun br =>
        .let_ (op1 (.bitcast (.bits fw) (.float f) rfl) (.var br.1)) fun r => cont (.var r.1))
    t xs k

/-- Legalize any leaf-wise ternary op (`ternlog`, `ffma`) over `t`. -/
@[expose]
def legalTernaryTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (mkCode : (u : Ty) → OpCode [u, u, u] [u])
    (vecSupported : (u : Ty) → Bool)
    (onBool : Arg V .bool → Arg V .bool → Arg V .bool →
      (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → Arg V (.float f) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (t : Ty) (xs ys zs : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) → Tup (Arg V) (target.legalTys t) →
      Tup (Arg V) (target.legalTys t) → (Tup (Arg V) (target.legalTys t) → Expr V L rs) →
      Expr V L rs) t
    (fun a b c k => onBool a.1 b.1 c.1 fun r => k (r, ()))
    (fun n a b c k => onBits n a.1 b.1 c.1 fun r => k (r, ()))
    (fun f a b c k => onFloat f a.1 b.1 c.1 fun r => k (r, ()))
    (fun t1 t2 xs ys zs k =>
      if h : target.keepsPacked (.pair t1 t2) then
        let xs' := packedToTup h xs
        let ys' := packedToTup h ys
        let zs' := packedToTup h zs
        if vecSupported (.pair t1 t2) then
          .let_ (op3 (mkCode (.pair t1 t2)) xs'.1 ys'.1 zs'.1) fun r =>
            k (tupToPacked h (.var r.1, ()))
        else
          splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
          splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
          splitLegalToLeaves target (.pair t1 t2) zs fun fz =>
          let rec goS (u : Ty) (fxu fyu fzu : Tup (Arg V) (target.leafTys u))
              (cont : Tup (Arg V) (target.leafTys u) → Expr V L rs) : Expr V L rs :=
            Ty.casesOn (motive := fun u => Tup (Arg V) (target.leafTys u) →
                Tup (Arg V) (target.leafTys u) → Tup (Arg V) (target.leafTys u) →
                (Tup (Arg V) (target.leafTys u) → Expr V L rs) → Expr V L rs) u
              (fun a b c cont => onBool a.1 b.1 c.1 fun r => cont (r, ()))
              (fun n a b c cont => onBits n a.1 b.1 c.1 fun r => cont (r, ()))
              (fun f a b c cont => onFloat f a.1 b.1 c.1 fun r => cont (r, ()))
              (fun u1 u2 fxu fyu fzu cont =>
                let sx := tupSplit fxu; let sy := tupSplit fyu; let sz := tupSplit fzu
                goS u1 sx.1 sy.1 sz.1 fun r1 => goS u2 sx.2 sy.2 sz.2 fun r2 =>
                  cont (tupAppend r1 r2))
              fxu fyu fzu cont
            termination_by structural u
          goS (.pair t1 t2) fx fy fz fun fres => packLeavesToLegal target (.pair t1 t2) fres k
      else
        let hf := Bool.eq_false_iff.mpr h
        let sx := tupSplit (splitToTup hf xs)
        let sy := tupSplit (splitToTup hf ys)
        let sz := tupSplit (splitToTup hf zs)
        legalTernaryTree target mkCode vecSupported onBool onBits onFloat t1 sx.1 sy.1 sz.1
          fun r1 =>
        legalTernaryTree target mkCode vecSupported onBool onBits onFloat t2 sx.2 sy.2 sz.2
          fun r2 =>
        k (tupToSplit hf (tupAppend r1 r2)))
    xs ys zs k
  termination_by structural t

/-- Non-dependent tag distinguishing `rotl` (`some true`) and `shl` (`some false`) from all other
opcodes without dependent GADT pattern matching on fixed index lists. -/
@[expose, reducible] def opShiftKind {as bs : List Ty} (code : OpCode as bs) : Option Bool :=
  let n1 {α : Sort _} (_ : α) : Option Bool := none
  let n2 {α β : Sort _} (_ : α) (_ : β) : Option Bool := none
  let n3 {α β γ : Sort _} (_ : α) (_ : β) (_ : γ) : Option Bool := none
  OpCode.casesOn (motive := fun _ _ _ => Option Bool) code
    n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 (fun _ => some false) n1 n1 (fun _ => some true) n1
    n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => none) n1 (fun _ _ _ => none) n2 n2 n2 n1
    n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => none) n2 n1 n2 n2 none none none
    n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => none) n2 n2 n2 n2 n2 n2 n1 n1

/-- Non-dependent tag identifying shift/rotate opcodes (`shl`/`lshr`/`ashr`/`rotl`/`rotr`). -/
@[expose, reducible] def opIsShift {as bs : List Ty} (code : OpCode as bs) : Bool :=
  let t1 : Ty → Bool := fun _ => true
  let f1 {α : Sort _} (_ : α) : Bool := false
  let f2 {α β : Sort _} (_ : α) (_ : β) : Bool := false
  let f3 {α β γ : Sort _} (_ : α) (_ : β) (_ : γ) : Bool := false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 t1 t1 t1 t1 t1
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false) f1 (fun _ _ _ => false) f2 f2 f2 f1
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f2 (fun _ _ _ => false) f2 f1 f2 f2 false false false
    f2 f1 f2 f3 f3 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false) f2 f2 f2 f2 f2 f2 f1 f1

/-- Check whether `rhs` at type `u` is a uniform `.imm` when `code` is a shift/rotate opcode. -/
@[expose, reducible] def checkUniformImmShift {V : Ty → Type} {as bs : List Ty} (u : Ty)
    (code : OpCode as bs) (rhs : Arg V u) : Bool :=
  if opIsShift code then
    Arg.casesOn rhs (fun _ => false) (fun c => (uniformShiftLeaf? u c).isSome)
  else false

/-- Legalize a leaf-wise binary operation over `t`. -/
@[expose]
def legalBinTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (mkCode : (u : Ty) → OpCode [u, u] [u])
    (vecSupported : (u : Ty) → Bool → Bool)
    (onBool : Arg V .bool → Arg V .bool → (Arg V .bool → Expr V L rs) → Expr V L rs)
    (onBits : (n : Nat) → Arg V (.bits (target.widenWidth n)) →
      Arg V (.bits (target.widenWidth n)) →
      (Arg V (.bits (target.widenWidth n)) → Expr V L rs) → Expr V L rs)
    (onFloat : (f : Fmt) → Arg V (.float f) → Arg V (.float f) →
      (Arg V (.float f) → Expr V L rs) → Expr V L rs)
    (uniformImmRhs : (u : Ty) → Arg (LVar target V) u → Bool)
    (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (rawRhs : Option (Arg (LVar target V) t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) → Tup (Arg V) (target.legalTys t) →
      Option (Arg (LVar target V) t) → (Tup (Arg V) (target.legalTys t) → Expr V L rs) →
      Expr V L rs) t
    (fun a b _ k => onBool a.1 b.1 fun r => k (r, ()))
    (fun n a b _ k => onBits n a.1 b.1 fun r => k (r, ()))
    (fun f a b _ k => onFloat f a.1 b.1 fun r => k (r, ()))
    (fun t1 t2 xs ys rawRhs k =>
      if h : target.keepsPacked (.pair t1 t2) then
        let xs' := packedToTup h xs
        let ys' := packedToTup h ys
        let unif := checkUniformImmShift (.pair t1 t2) (mkCode (.pair t1 t2)) ys'.1
        if vecSupported (.pair t1 t2) unif then
          .let_ (op2 (mkCode (.pair t1 t2)) xs'.1 ys'.1) fun r => k (tupToPacked h (.var r.1, ()))
        else
          let handledDerived : Option (Expr V L rs) :=
            Option.casesOn (opShiftKind (mkCode (.pair t1 t2))) none fun isRotl =>
              Option.casesOn rawRhs none fun rhsArg =>
                Arg.casesOn rhsArg (fun _ => none) fun c =>
                  Bool.casesOn isRotl
                    (Option.casesOn (uniformShiftLeaf? (.pair t1 t2) c) none fun ws =>
                      let w := ws.1; let s := ws.2
                      if s == 0 then some (k (tupToPacked h xs'))
                      else if target.vecIntOpSupported (.rotr (.pair t1 t2)) (.pair t1 t2) true &&
                              target.vecIntOpSupported (.and (.pair t1 t2)) (.pair t1 t2) false then
                        let rc := splatBits w (BitVec.ofNat w (w - s)) (.pair t1 t2)
                        let mc := splatBits w (BitVec.allOnes w <<< s) (.pair t1 t2)
                        some (.let_ (op2 (.rotr (.pair t1 t2)) xs'.1 (.imm rc)) fun rt =>
                          .let_ (op2 (.and (.pair t1 t2)) (.var rt.1) (.imm mc)) fun r =>
                            k (tupToPacked h (.var r.1, ())))
                      else none)
                    (Option.casesOn (uniformShiftLeaf? (.pair t1 t2) c) none fun ws =>
                      let w := ws.1; let s := ws.2
                      if s == 0 then some (k (tupToPacked h xs'))
                      else if target.vecIntOpSupported (.rotr (.pair t1 t2)) (.pair t1 t2) true then
                        let rc := splatBits w (BitVec.ofNat w (w - s)) (.pair t1 t2)
                        some (.let_ (op2 (.rotr (.pair t1 t2)) xs'.1 (.imm rc)) fun r =>
                          k (tupToPacked h (.var r.1, ())))
                      else none)
          Option.casesOn handledDerived
            (splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
             splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
             let rec goS (u : Ty) (fxu fyu : Tup (Arg V) (target.leafTys u))
                 (cont : Tup (Arg V) (target.leafTys u) → Expr V L rs) : Expr V L rs :=
               Ty.casesOn (motive := fun u => Tup (Arg V) (target.leafTys u) →
                   Tup (Arg V) (target.leafTys u) →
                   (Tup (Arg V) (target.leafTys u) → Expr V L rs) → Expr V L rs) u
                 (fun a b cont => onBool a.1 b.1 fun r => cont (r, ()))
                 (fun n a b cont => onBits n a.1 b.1 fun r => cont (r, ()))
                 (fun f a b cont => onFloat f a.1 b.1 fun r => cont (r, ()))
                 (fun u1 u2 fxu fyu cont =>
                   let sx := tupSplit fxu; let sy := tupSplit fyu
                   goS u1 sx.1 sy.1 fun r1 => goS u2 sx.2 sy.2 fun r2 => cont (tupAppend r1 r2))
                 fxu fyu cont
               termination_by structural u
             goS (.pair t1 t2) fx fy fun fres => packLeavesToLegal target (.pair t1 t2) fres k)
            (fun e => e)
      else
        let hf := Bool.eq_false_iff.mpr h
        let sx := tupSplit (splitToTup hf xs); let sy := tupSplit (splitToTup hf ys)
        legalBinTree target mkCode vecSupported onBool onBits onFloat uniformImmRhs t1 sx.1 sy.1
          none fun r1 =>
        legalBinTree target mkCode vecSupported onBool onBits onFloat uniformImmRhs t2 sx.2 sy.2
          none fun r2 =>
        k (tupToSplit hf (tupAppend r1 r2)))
    xs ys rawRhs k
  termination_by structural t

/-- Legalize arithmetic/bitwise/shift at a scalar `.bits n` leaf. -/
@[expose]
def legalBitsArith (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (n : Nat) (code : OpCode [.bits n, .bits n] [.bits n])
    (a b : Arg V (.bits (target.widenWidth n)))
    (k : Arg V (.bits (target.widenWidth n)) → Expr V L rs) : Expr V L rs :=
  let w := target.widenWidth n
  if n == 0 then k (.imm 0#w)
  else
    let h := Expr.hlt (V := V) (L := L) (rs := rs)
    let h1 {α : Sort _} (_ : α) := h
    let h2 {α β : Sort _} (_ : α) (_ : β) := h
    let h3 {α β γ : Sort _} (_ : α) (_ : β) (_ : γ) := h
    let mkM (c : OpCode [.bits w, .bits w] [.bits w]) :=
      .let_ (op2 c a b) fun r => emitMaskToN n w (.var r.1) k
    let mkK (c : OpCode [.bits w, .bits w] [.bits w]) :=
      .let_ (op2 c a b) fun r => k (.var r.1)
    let onShl (_ : Ty) :=
      if n == w then mkK (.shl (.bits w))
      else emitCountMod n w b fun c => .let_ (op2 (.shl (.bits w)) a c) fun r =>
        emitMaskToN n w (.var r.1) k
    let onLshr (_ : Ty) :=
      if n == w then mkK (.lshr (.bits w))
      else emitCountMod n w b fun c => .let_ (op2 (.lshr (.bits w)) a c) fun r => k (.var r.1)
    let onAshr (_ : Ty) :=
      if n == w then mkK (.ashr (.bits w))
      else emitCountMod n w b fun c => emitSextToW n w a fun sa =>
        .let_ (op2 (.ashr (.bits w)) sa c) fun r => emitMaskToN n w (.var r.1) k
    let onRotl (_ : Ty) :=
      if n == w then mkK (.rotl (.bits w))
      else emitCountMod n w b fun c =>
        .let_ (op2 (.sub (.bits w)) (.imm (BitVec.ofNat w n)) c) fun nc =>
        .let_ (op2 (.shl (.bits w)) a c) fun lo =>
        .let_ (op2 (.lshr (.bits w)) a (.var nc.1)) fun hi =>
        .let_ (op2 (.or (.bits w)) (.var lo.1) (.var hi.1)) fun comb =>
        emitMaskToN n w (.var comb.1) k
    let onRotr (_ : Ty) :=
      if n == w then mkK (.rotr (.bits w))
      else emitCountMod n w b fun c =>
        .let_ (op2 (.sub (.bits w)) (.imm (BitVec.ofNat w n)) c) fun nc =>
        .let_ (op2 (.lshr (.bits w)) a c) fun lo =>
        .let_ (op2 (.shl (.bits w)) a (.var nc.1)) fun hi =>
        .let_ (op2 (.or (.bits w)) (.var lo.1) (.var hi.1)) fun comb =>
        emitMaskToN n w (.var comb.1) k
    OpCode.casesOn (motive := fun _ _ _ => Expr V L rs) code
      h1 (fun _ => mkM (.add (.bits w))) (fun _ => mkM (.sub (.bits w)))
      (fun _ => mkM (.mul (.bits w))) h1 (fun _ => mkK (.and (.bits w)))
      (fun _ => mkK (.or (.bits w))) (fun _ => mkK (.xor (.bits w))) h1 h2
      onShl onLshr onAshr onRotl onRotr h1 h1 h1 h1 h1 h1 h1 h1 (fun _ _ _ _ => h) h1
      (fun _ _ _ => h) h2 h2 h2 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h1 h2 h2 (fun _ _ _ => h)
      h2 h1 h2 h2 h h h h2 h1 h2 h3 h3 h2 h2 h1 h1 h1 h1 h1 h1 h1 h1 (fun _ _ _ _ => h)
      h2 h2 h2 h2 h2 h2 h1 h1

set_option backward.match.sparseCases true in
/-- Legalize `cmp o t` into scalar comparisons / boolean logic. -/
@[expose]
def legalCmpTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (o : CmpOp) (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t.mask) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) → Tup (Arg V) (target.legalTys t) →
      (Tup (Arg V) (target.legalTys t.mask) → Expr V L rs) → Expr V L rs) t
    (fun a b k =>
      if target.boolCmp then .let_ (op2 (.cmp o .bool) a.1 b.1) fun r => k (.var r.1, ())
      else emitBoolCmp o a.1 b.1 fun r => k (r, ()))
    (fun n a b k =>
      let w := target.widenWidth n
      if n == 0 then k (.imm (o.evalBits 0#0 0#0), ())
      else if n == w then .let_ (op2 (.cmp o (.bits w)) a.1 b.1) fun r => k (.var r.1, ())
      else if (match o with | .slt | .sle | .sgt | .sge => true | _ => false) then
        emitSextToW n w a.1 fun sa => emitSextToW n w b.1 fun sb =>
          .let_ (op2 (.cmp o (.bits w)) sa sb) fun r => k (.var r.1, ())
      else .let_ (op2 (.cmp o (.bits w)) a.1 b.1) fun r => k (.var r.1, ()))
    (fun f a b k =>
      let fw := f.width
      .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) a.1) fun ba =>
      .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) b.1) fun bb =>
      .let_ (op2 (.cmp o (.bits fw)) (.var ba.1) (.var bb.1)) fun r => k (.var r.1, ()))
    (fun t1 t2 xs ys k =>
      splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
      splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
      let rec goMask (u : Ty) (fxu fyu : Tup (Arg V) (target.leafTys u))
          (cont : Tup (Arg V) (target.leafTys u.mask) → Expr V L rs) : Expr V L rs :=
        Ty.casesOn (motive := fun u => Tup (Arg V) (target.leafTys u) →
            Tup (Arg V) (target.leafTys u) →
            (Tup (Arg V) (target.leafTys u.mask) → Expr V L rs) → Expr V L rs) u
          (fun a b cont =>
            if target.boolCmp then .let_ (op2 (.cmp o .bool) a.1 b.1) fun r => cont (.var r.1, ())
            else emitBoolCmp o a.1 b.1 fun r => cont (r, ()))
          (fun n a b cont =>
            let w := target.widenWidth n
            if n == 0 then cont (.imm (o.evalBits 0#0 0#0), ())
            else if n == w then .let_ (op2 (.cmp o (.bits w)) a.1 b.1) fun r => cont (.var r.1, ())
            else if (match o with | .slt | .sle | .sgt | .sge => true | _ => false) then
              emitSextToW n w a.1 fun sa => emitSextToW n w b.1 fun sb =>
                .let_ (op2 (.cmp o (.bits w)) sa sb) fun r => cont (.var r.1, ())
            else .let_ (op2 (.cmp o (.bits w)) a.1 b.1) fun r => cont (.var r.1, ()))
          (fun f a b cont =>
            let fw := f.width
            .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) a.1) fun ba =>
            .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) b.1) fun bb =>
            .let_ (op2 (.cmp o (.bits fw)) (.var ba.1) (.var bb.1)) fun r => cont (.var r.1, ()))
          (fun u1 u2 fxu fyu cont =>
            let sx := tupSplit fxu; let sy := tupSplit fyu
            goMask u1 sx.1 sy.1 fun m1 => goMask u2 sx.2 sy.2 fun m2 => cont (tupAppend m1 m2))
          fxu fyu cont
        termination_by structural u
      goMask (.pair t1 t2) fx fy fun mres =>
        packLeavesToLegal target (Ty.mask (.pair t1 t2)) mres k)
    xs ys k

/-- Legalize `select` over `t`. -/
@[expose]
def legalSelectTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : Arg V .bool) (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) → Tup (Arg V) (target.legalTys t) →
      (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
    (fun a b k =>
      if target.boolSelect then .let_ (op3 (.select .bool) c a.1 b.1) fun r => k (.var r.1, ())
      else emitBoolSelect c a.1 b.1 fun r => k (r, ()))
    (fun n a b k =>
      .let_ (op3 (.select (.bits (target.widenWidth n))) c a.1 b.1) fun r => k (.var r.1, ()))
    (fun f a b k => .let_ (op3 (.select (.float f)) c a.1 b.1) fun r => k (.var r.1, ()))
    (fun t1 t2 xs ys k =>
      splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
      splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
      let rec goSel (u : Ty) (fxu fyu : Tup (Arg V) (target.leafTys u))
          (cont : Tup (Arg V) (target.leafTys u) → Expr V L rs) : Expr V L rs :=
        Ty.casesOn (motive := fun u => Tup (Arg V) (target.leafTys u) →
            Tup (Arg V) (target.leafTys u) →
            (Tup (Arg V) (target.leafTys u) → Expr V L rs) → Expr V L rs) u
          (fun a b cont =>
            if target.boolSelect then
              .let_ (op3 (.select .bool) c a.1 b.1) fun r => cont (.var r.1, ())
            else emitBoolSelect c a.1 b.1 fun r => cont (r, ()))
          (fun n a b cont =>
            .let_ (op3 (.select (.bits (target.widenWidth n))) c a.1 b.1) fun r =>
              cont (.var r.1, ()))
          (fun f a b cont =>
            .let_ (op3 (.select (.float f)) c a.1 b.1) fun r => cont (.var r.1, ()))
          (fun u1 u2 fxu fyu cont =>
            let sx := tupSplit fxu; let sy := tupSplit fyu
            goSel u1 sx.1 sy.1 fun r1 => goSel u2 sx.2 sy.2 fun r2 => cont (tupAppend r1 r2))
          fxu fyu cont
        termination_by structural u
      goSel (.pair t1 t2) fx fy fun fres => packLeavesToLegal target (.pair t1 t2) fres k)
    xs ys k

/-- Legalize `blend t` into scalar `select`s on `bool` leaves. -/
@[expose]
def legalBlendTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (ms : Tup (Arg V) (target.legalTys t.mask))
    (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t.mask) →
      Tup (Arg V) (target.legalTys t) → Tup (Arg V) (target.legalTys t) →
      (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
    (fun c a b k =>
      if target.boolSelect then .let_ (op3 (.select .bool) c.1 a.1 b.1) fun r => k (.var r.1, ())
      else emitBoolSelect c.1 a.1 b.1 fun r => k (r, ()))
    (fun n c a b k =>
      .let_ (op3 (.select (.bits (target.widenWidth n))) c.1 a.1 b.1) fun r => k (.var r.1, ()))
    (fun f c a b k => .let_ (op3 (.select (.float f)) c.1 a.1 b.1) fun r => k (.var r.1, ()))
    (fun t1 t2 ms xs ys k =>
      splitLegalToLeaves target (Ty.mask (.pair t1 t2)) ms fun fm =>
      splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
      splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
      let rec goBlend (u : Ty) (fmu : Tup (Arg V) (target.leafTys u.mask))
          (fxu fyu : Tup (Arg V) (target.leafTys u))
          (cont : Tup (Arg V) (target.leafTys u) → Expr V L rs) : Expr V L rs :=
        Ty.casesOn (motive := fun u => Tup (Arg V) (target.leafTys u.mask) →
            Tup (Arg V) (target.leafTys u) → Tup (Arg V) (target.leafTys u) →
            (Tup (Arg V) (target.leafTys u) → Expr V L rs) → Expr V L rs) u
          (fun c a b cont =>
            if target.boolSelect then
              .let_ (op3 (.select .bool) c.1 a.1 b.1) fun r => cont (.var r.1, ())
            else emitBoolSelect c.1 a.1 b.1 fun r => cont (r, ()))
          (fun n c a b cont =>
            .let_ (op3 (.select (.bits (target.widenWidth n))) c.1 a.1 b.1) fun r =>
              cont (.var r.1, ()))
          (fun f c a b cont =>
            .let_ (op3 (.select (.float f)) c.1 a.1 b.1) fun r => cont (.var r.1, ()))
          (fun u1 u2 fmu fxu fyu cont =>
            let sm := tupSplit fmu; let sx := tupSplit fxu; let sy := tupSplit fyu
            goBlend u1 sm.1 sx.1 sy.1 fun r1 => goBlend u2 sm.2 sx.2 sy.2 fun r2 =>
              cont (tupAppend r1 r2))
          fmu fxu fyu cont
        termination_by structural u
      goBlend (.pair t1 t2) fm fx fy fun fres => packLeavesToLegal target (.pair t1 t2) fres k)
    ms xs ys k

/-- Legalize `fcmp o t`. -/
@[expose]
def legalFCmpTree (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (o : FCmpOp) (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t.mask) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) → Tup (Arg V) (target.legalTys t) →
      (Tup (Arg V) (target.legalTys t.mask) → Expr V L rs) → Expr V L rs) t
    (fun _ _ k => k (.imm false, ()))
    (fun _ _ _ k => k (.imm false, ()))
    (fun f a b k => .let_ (op2 (.fcmp o (.float f)) a.1 b.1) fun r => k (.var r.1, ()))
    (fun t1 t2 xs ys k =>
      splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
      splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
      let rec goFCmp (u : Ty) (fxu fyu : Tup (Arg V) (target.leafTys u))
          (cont : Tup (Arg V) (target.leafTys u.mask) → Expr V L rs) : Expr V L rs :=
        Ty.casesOn (motive := fun u => Tup (Arg V) (target.leafTys u) →
            Tup (Arg V) (target.leafTys u) →
            (Tup (Arg V) (target.leafTys u.mask) → Expr V L rs) → Expr V L rs) u
          (fun _ _ cont => cont (.imm false, ()))
          (fun _ _ _ cont => cont (.imm false, ()))
          (fun f a b cont => .let_ (op2 (.fcmp o (.float f)) a.1 b.1) fun r => cont (.var r.1, ()))
          (fun u1 u2 fxu fyu cont =>
            let sx := tupSplit fxu; let sy := tupSplit fyu
            goFCmp u1 sx.1 sy.1 fun m1 => goFCmp u2 sx.2 sy.2 fun m2 => cont (tupAppend m1 m2))
          fxu fyu cont
        termination_by structural u
      goFCmp (.pair t1 t2) fx fy fun mres =>
        packLeavesToLegal target (Ty.mask (.pair t1 t2)) mres k)
    xs ys k

/-- Scalarized 128-bit-lane fallback over word streams for shuffles across arbitrary `t`
with `t.size ≠ 0 ∧ t.size % 128 = 0`. -/
@[expose]
def legalSimdScalar128 (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (on128 : Arg V i32 → Arg V i32 → Arg V i32 → Arg V i32 →
             Arg V i32 → Arg V i32 → Arg V i32 → Arg V i32 →
      (Arg V i32 → Arg V i32 → Arg V i32 → Arg V i32 → Expr V L rs) → Expr V L rs)
    (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  splitLegalToLeaves target t xs fun fx =>
  splitLegalToLeaves target t ys fun fy =>
  packLeavesToWords64 target t fx fun wx =>
  packLeavesToWords64 target t fy fun wy =>
  let rec goWords : List (Arg V i64) → List (Arg V i64) → List (Arg V i64) → Expr V L rs
    | x0 :: x1 :: rxs, y0 :: y1 :: rys, acc =>
      words2ToDwords4 x0 x1 fun a0 a1 a2 a3 =>
      words2ToDwords4 y0 y1 fun b0 b1 b2 b3 =>
      on128 a0 a1 a2 a3 b0 b1 b2 b3 fun r0 r1 r2 r3 =>
      dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
      goWords rxs rys (acc ++ [w0, w1])
    | _, _, acc =>
      unpackWords64ToLeaves target acc 0 t fun fres =>
        packLeavesToLegal target t fres k
  goWords wx wy []

/-- Legalize `shufd t imm`. -/
@[expose] def legalShufd (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (imm : BitVec 8) (t : Ty) (xs : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  if !simd128Ok t then k xs
  else
    let on128 := fun a0 a1 a2 a3 _ _ _ _ cont =>
      let r := scalarShufd128 imm a0 a1 a2 a3
      cont r.1 r.2.1 r.2.2.1 r.2.2.2
    let sc (u : Ty) (x : Tup (Arg V) (target.legalTys u))
        (c : Tup (Arg V) (target.legalTys u) → Expr V L rs) :=
      legalSimdScalar128 target on128 u x x c
    Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) →
        (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
      (sc .bool) (fun n => sc (.bits n)) (fun f => sc (.float f))
      (fun a b xs k =>
        if h : target.keepsPacked (.pair a b) then
          let xs' := packedToTup h xs
          if target.vecIntOpSupported (.shufd (.pair a b) imm) (.pair a b) false then
            .let_ (op1 (.shufd (.pair a b) imm) xs'.1) fun r => k (tupToPacked h (.var r.1, ()))
          else sc (.pair a b) xs k
        else if a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0 then
          let hf := Bool.eq_false_iff.mpr h
          let sx := tupSplit (splitToTup hf xs)
          legalShufd target imm a sx.1 fun ra =>
          legalShufd target imm b sx.2 fun rb =>
          k (tupToSplit hf (tupAppend ra rb))
        else sc (.pair a b) xs k)
      xs k
  termination_by structural t

/-- Legalize `blendw t imm`. -/
@[expose] def legalBlendw (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (imm : BitVec 8) (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  if !simd128Ok t then k xs
  else
    let sc (u : Ty) (x y : Tup (Arg V) (target.legalTys u))
        (c : Tup (Arg V) (target.legalTys u) → Expr V L rs) :=
      legalSimdScalar128 target (scalarBlendw128 imm) u x y c
    Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) →
        Tup (Arg V) (target.legalTys t) →
        (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
      (sc .bool) (fun n => sc (.bits n)) (fun f => sc (.float f))
      (fun a b xs ys k =>
        if h : target.keepsPacked (.pair a b) then
          let xs' := packedToTup h xs; let ys' := packedToTup h ys
          if target.vecIntOpSupported (.blendw (.pair a b) imm) (.pair a b) false then
            .let_ (op2 (.blendw (.pair a b) imm) xs'.1 ys'.1) fun r =>
              k (tupToPacked h (.var r.1, ()))
          else sc (.pair a b) xs ys k
        else if a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0 then
          let hf := Bool.eq_false_iff.mpr h
          let sx := tupSplit (splitToTup hf xs); let sy := tupSplit (splitToTup hf ys)
          legalBlendw target imm a sx.1 sy.1 fun ra =>
          legalBlendw target imm b sx.2 sy.2 fun rb =>
          k (tupToSplit hf (tupAppend ra rb))
        else sc (.pair a b) xs ys k)
      xs ys k
  termination_by structural t

/-- Legalize `alignr t imm`. -/
@[expose] def legalAlignr (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (imm : BitVec 8) (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  if !simd128Ok t then k xs
  else
    let sc (u : Ty) (x y : Tup (Arg V) (target.legalTys u))
        (c : Tup (Arg V) (target.legalTys u) → Expr V L rs) :=
      legalSimdScalar128 target (scalarAlignr128 imm) u x y c
    Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) →
        Tup (Arg V) (target.legalTys t) →
        (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
      (sc .bool) (fun n => sc (.bits n)) (fun f => sc (.float f))
      (fun a b xs ys k =>
        if h : target.keepsPacked (.pair a b) then
          let xs' := packedToTup h xs; let ys' := packedToTup h ys
          if target.vecIntOpSupported (.alignr (.pair a b) imm) (.pair a b) false then
            .let_ (op2 (.alignr (.pair a b) imm) xs'.1 ys'.1) fun r =>
              k (tupToPacked h (.var r.1, ()))
          else sc (.pair a b) xs ys k
        else if a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0 then
          let hf := Bool.eq_false_iff.mpr h
          let sx := tupSplit (splitToTup hf xs); let sy := tupSplit (splitToTup hf ys)
          legalAlignr target imm a sx.1 sy.1 fun ra =>
          legalAlignr target imm b sx.2 sy.2 fun rb =>
          k (tupToSplit hf (tupAppend ra rb))
        else sc (.pair a b) xs ys k)
      xs ys k
  termination_by structural t

/-- Legalize `shufb t`. -/
@[expose]
def legalShufb (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  if !simd128Ok t then k xs
  else
    let sc (u : Ty) (x y : Tup (Arg V) (target.legalTys u))
        (c : Tup (Arg V) (target.legalTys u) → Expr V L rs) :=
      legalSimdScalar128 target scalarShufb128 u x y c
    Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) →
        Tup (Arg V) (target.legalTys t) →
        (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
      (sc .bool) (fun n => sc (.bits n)) (fun f => sc (.float f))
      (fun a b xs ys k =>
        if h : target.keepsPacked (.pair a b) then
          let xs' := packedToTup h xs; let ys' := packedToTup h ys
          if target.vecIntOpSupported (.shufb (.pair a b)) (.pair a b) false then
            .let_ (op2 (.shufb (.pair a b)) xs'.1 ys'.1) fun r =>
              k (tupToPacked h (.var r.1, ()))
          else sc (.pair a b) xs ys k
        else if a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0 then
          let hf := Bool.eq_false_iff.mpr h
          let sx := tupSplit (splitToTup hf xs); let sy := tupSplit (splitToTup hf ys)
          legalShufb target a sx.1 sy.1 fun ra =>
          legalShufb target b sx.2 sy.2 fun rb =>
          k (tupToSplit hf (tupAppend ra rb))
        else sc (.pair a b) xs ys k)
      xs ys k
  termination_by structural t

/-- Helper: legalize scalar float bitwise op (`and`/`or`/`xor`/`not`/`ternlog`). -/
@[expose] def legalFloatBit2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (target : LegalTarget) (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (mkFOp : (f : Fmt) → OpCode [.float f, .float f] [.float f])
    (f : Fmt) (x y : Arg V (.float f)) (cont : Arg V (.float f) → Expr V L rs) : Expr V L rs :=
  if target.scalarFloatBitwise then
    .let_ (op2 (mkFOp f) x y) fun (r, ()) => cont (.var r)
  else
    let fw := f.width
    .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) x) fun (bx, ()) =>
    .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) y) fun (by_, ()) =>
    .let_ (op2 (mkOp fw) (.var bx) (.var by_)) fun (br, ()) =>
    .let_ (op1 (.bitcast (.bits fw) (.float f) rfl) (.var br)) fun (r, ()) => cont (.var r)

/-- Helper: legalize binary raw-bit integer op on a scalar float leaf via bitcast. -/
@[expose] def legalFloatBits2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (f : Fmt) (x y : Arg V (.float f)) (cont : Arg V (.float f) → Expr V L rs) : Expr V L rs :=
  let fw := f.width
  .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) x) fun (bx, ()) =>
  .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) y) fun (by_, ()) =>
  .let_ (op2 (mkOp fw) (.var bx) (.var by_)) fun (br, ()) =>
  .let_ (op1 (.bitcast (.bits fw) (.float f) rfl) (.var br)) fun (r, ()) => cont (.var r)

/-- Helper: legalize unary raw-bit integer op on a scalar float leaf via bitcast. -/
@[expose] def legalFloatBits1 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (mkOp : (w : Nat) → OpCode [.bits w] [.bits w])
    (f : Fmt) (x : Arg V (.float f)) (cont : Arg V (.float f) → Expr V L rs) : Expr V L rs :=
  let fw := f.width
  .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) x) fun (bx, ()) =>
  .let_ (op1 (mkOp fw) (.var bx)) fun (br, ()) =>
  .let_ (op1 (.bitcast (.bits fw) (.float f) rfl) (.var br)) fun (r, ()) => cont (.var r)

theorem LegalTarget.nativeTy_legalTys {target : LegalTarget} {u : Ty}
    (hu : target.isNativeTy u = true) : target.legalTys u = [u] := by
  cases u with
  | bool | float _ => rfl
  | bits n =>
    have hw : target.widenWidth n = n := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hu).2
    simp [LegalTarget.legalTys, hw]
  | pair a b =>
    have hkp : target.keepsPacked (.pair a b) = true := ((Bool.and_eq_true _ _).mp hu).1
    simp [LegalTarget.legalTys, hkp]

/-- Combine legalized halves `(la, lb)` into `Tup (Arg V) (target.legalTys (.pair a b))`. -/
@[expose] def combineLegalPair (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (a b : Ty)
    (la : Tup (Arg V) (target.legalTys a)) (lb : Tup (Arg V) (target.legalTys b))
    (k : Tup (Arg V) (target.legalTys (.pair a b)) → Expr V L rs) : Expr V L rs :=
  if h : target.keepsPacked (.pair a b) then
    splitLegalToLeaves target a la fun fa =>
    splitLegalToLeaves target b lb fun fb =>
    packLeavesToLegal target (.pair a b) (tupAppend fa fb) k
  else
    let hf := Bool.eq_false_iff.mpr h
    k (tupToSplit hf (tupAppend la lb))

/-- Split legalized `.pair a b` value `lp` into `(la, lb)`. -/
@[expose] def splitLegalPair (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (a b : Ty) (lp : Tup (Arg V) (target.legalTys (.pair a b)))
    (k : Tup (Arg V) (target.legalTys a) → Tup (Arg V) (target.legalTys b) → Expr V L rs) :
    Expr V L rs :=
  if h : target.keepsPacked (.pair a b) then
    splitLegalToLeaves target (.pair a b) lp fun fab =>
    let (fa, fb) := tupSplit fab
    packLeavesToLegal target a fa fun la =>
    packLeavesToLegal target b fb fun lb => k la lb
  else
    let hf := Bool.eq_false_iff.mpr h
    let (la, lb) := tupSplit (splitToTup hf lp)
    k la lb

/-- Legalize scalar `.bits n` leaf of `pcmpMask o`. -/
@[expose] def legalPcmpMaskBits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (o : CmpOp) (n : Nat)
    (a b : Arg V (.bits (target.widenWidth n)))
    (cont : Arg V (.bits (target.widenWidth n)) → Expr V L rs) : Expr V L rs :=
  let w := target.widenWidth n
  if n == 0 then cont (.imm 0#w)
  else
    let finish (x y : Arg V (.bits w)) : Expr V L rs :=
      let ones : BitVec w := (BitVec.allOnes n).setWidth w
      .let_ (op2 (.cmp o (.bits w)) x y) fun (c, ()) =>
      .let_ (op3 (.select (.bits w)) (.var c) (.imm ones) (.imm 0#w)) fun (r, ()) => cont (.var r)
    if n == w then finish a b
    else
      let isSigned : Bool := CmpOp.casesOn (motive := fun _ => Bool) o
        false false false false false false true true true true
      if isSigned then
        emitSextToW n w a fun sa => emitSextToW n w b fun sb => finish sa sb
      else finish a b

/-- Legalize `pcmpMask o t` via `legalBinTree`. -/
@[expose, reducible] def legalOpPcmpMask (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (o : CmpOp) (t : Ty)
    (args : Tup (Arg (LVar target V)) [t, t])
    (k : Tup (LVar target V) [t] → Expr V L outRs) : Expr V L outRs :=
  let (a, b, ()) := args
  legalBinTree target (.pcmpMask o)
    (fun u _ => target.vecIntOpSupported (.pcmpMask o u) u false)
    (fun x _ cont => cont x)
    (legalPcmpMaskBits target o)
    (fun _ x _ cont => cont x)
    (fun _ _ => false)
    t (legalArg target a) (legalArg target b) none fun r => k (r, ())

/-- Recursive MSB bitmask collector for `vmovemask` into `.bits (target.widenWidth 64)`. -/
@[expose] def legalCollectMsbs (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (h64 : target.widenWidth 64 = 64)
    (u : Ty) (xs : Tup (Arg V) (target.legalTys u))
    (cont : Arg V (.bits (target.widenWidth 64)) → Expr V L rs) : Expr V L rs :=
  let w64 := target.widenWidth 64
  Ty.casesOn (motive := fun u => Tup (Arg V) (target.legalTys u) →
      (Arg V (.bits w64) → Expr V L rs) → Expr V L rs) u
    (fun _ cont => cont (.imm 0#w64))
    (fun n x cont =>
      let w := target.widenWidth n
      if n == 0 then cont (.imm 0#w64)
      else
        .let_ (op2 (.lshr (.bits w)) x.1 (.imm (BitVec.ofNat w (n - 1)))) fun sh =>
        .let_ (op2 (.and (.bits w)) (.var sh.1) (.imm (BitVec.ofNat w 1))) fun b1 =>
        if hw : w = 64 then cont (castArgBits (hw.trans h64.symm) (.var b1.1))
        else if w < 64 then
          .let_ (op1 (.zext w 64) (.var b1.1)) fun z => cont (castArgBits h64.symm (.var z.1))
        else cont (.imm 0#w64))
    (fun _ _ cont => cont (.imm 0#w64))
    (fun u1 u2 xs cont =>
      let comb (x1 : Tup (Arg V) (target.legalTys u1)) (x2 : Tup (Arg V) (target.legalTys u2)) :=
        legalCollectMsbs target h64 u1 x1 fun m1 =>
        legalCollectMsbs target h64 u2 x2 fun m2 =>
        .let_ (op2 (.shl (.bits w64)) m2 (.imm (BitVec.ofNat w64 (leafCount u1)))) fun m2s =>
        .let_ (op2 (.or (.bits w64)) m1 (.var m2s.1)) fun res => cont (.var res.1)
      if hkp : target.keepsPacked (.pair u1 u2) then
        if decide (64 ∈ target.bitWidths) && isPosBitsTree (.pair u1 u2) &&
            decide (leafCount (.pair u1 u2) ≤ 64) &&
            target.vecIntOpSupported (.vmovemask (.pair u1 u2)) (.pair u1 u2) false then
          .let_ (op1 (.vmovemask (.pair u1 u2)) (packedToTup hkp xs).1) fun r =>
            cont (castArgBits h64.symm (.var r.1))
        else splitLegalPair target u1 u2 xs comb
      else
        let hf := Bool.eq_false_iff.mpr hkp
        let sp := tupSplit (splitToTup hf xs)
        comb sp.1 sp.2)
    xs cont
  termination_by structural u

/-- Legalize `vmovemask t`. -/
@[expose, reducible] def legalOpVmovemask (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (t : Ty)
    (args : Tup (Arg (LVar target V)) [t])
    (k : Tup (LVar target V) [i64] → Expr V L outRs) : Expr V L outRs :=
  let (a, ()) := args
  let w64 := target.widenWidth 64
  if h64 : w64 = 64 then
    if isPosBitsTree t && decide (leafCount t ≤ 64) then
      legalCollectMsbs target h64 t (legalArg target a) fun r => k ((r, ()), ())
    else k ((.imm 0#w64, ()), ())
  else k ((.imm 0#w64, ()), ())

/-- Legalize `splat s v` across native packed vectors, split pairs, and scalar fallbacks. -/
@[expose] def legalSplat (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (s : Ty) (xs : Tup (Arg V) (target.legalTys s))
    (v : Ty) (k : Tup (Arg V) (target.legalTys v) → Expr V L rs) : Expr V L rs :=
  let onLeaf (u : Ty) (k : Tup (Arg V) (target.legalTys u) → Expr V L rs) :=
    if h : s.beq u then k (Ty.beq_iff_eq.mp h ▸ xs) else k (encodeImm target u default)
  Ty.casesOn (motive := fun v => (Tup (Arg V) (target.legalTys v) → Expr V L rs) → Expr V L rs) v
    (onLeaf .bool) (fun n => onLeaf (.bits n)) (fun f => onLeaf (.float f))
    (fun a b k =>
      if h : s.beq (.pair a b) then k (Ty.beq_iff_eq.mp h ▸ xs)
      else if (factorLanes s (.pair a b)).isNone then k (encodeImm target (.pair a b) default)
      else
        let fb (_ : Unit) :=
          legalSplat target s xs a fun ra =>
          legalSplat target s xs b fun rb =>
          combineLegalPair target a b ra rb k
        if hkp : target.keepsPacked (.pair a b) then
          if hs : target.isNativeTy s then
            if target.vecIntOpSupported (.splat s (.pair a b)) (.pair a b) false then
              let x' : Arg V s :=
                (cast (by rw [target.nativeTy_legalTys hs]) xs : Tup (Arg V) [s]).1
              .let_ (op1 (.splat s (.pair a b)) x') fun r => k (tupToPacked hkp (.var r.1, ()))
            else fb ()
          else fb ()
        else fb ())
    k
  termination_by structural v

@[expose, reducible] def legalOpSplat (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (s v : Ty)
    (args : Tup (Arg (LVar target V)) [s])
    (k : Tup (LVar target V) [v] → Expr V L outRs) : Expr V L outRs :=
  legalSplat target s (legalArg target args.1) v fun r => k (r, ())

/-- Legalize `extractLane v e i` across native packed vectors, split pairs, and projections. -/
@[expose] def legalExtractLane (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (e : Ty)
    (v : Ty) (i : Nat) (xs : Tup (Arg V) (target.legalTys v))
    (k : Tup (Arg V) (target.legalTys e) → Expr V L rs) : Expr V L rs :=
  let onLeaf (u : Ty) (i : Nat) (xs : Tup (Arg V) (target.legalTys u))
      (k : Tup (Arg V) (target.legalTys e) → Expr V L rs) :=
    if h : e.beq u then
      if i == 0 then k ((Ty.beq_iff_eq.mp h).symm ▸ xs) else k (encodeImm target e default)
    else k (encodeImm target e default)
  Ty.casesOn (motive := fun v => Nat → Tup (Arg V) (target.legalTys v) →
      (Tup (Arg V) (target.legalTys e) → Expr V L rs) → Expr V L rs) v
    (onLeaf .bool) (fun n => onLeaf (.bits n)) (fun f => onLeaf (.float f))
    (fun a b i xs k =>
      if h : e.beq (.pair a b) then
        if i == 0 then k ((Ty.beq_iff_eq.mp h).symm ▸ xs) else k (encodeImm target e default)
      else Option.casesOn (factorLanes e a) (k (encodeImm target e default)) fun na =>
        Option.casesOn (factorLanes e b) (k (encodeImm target e default)) fun nb =>
          if i < na + nb then
            let fb (_ : Unit) := splitLegalPair target a b xs fun xa xb =>
              if i < na then legalExtractLane target e a i xa k
              else legalExtractLane target e b (i - na) xb k
            if hkp : target.keepsPacked (.pair a b) then
              if he : target.isNativeTy e then
                if target.vecIntOpSupported (.extractLane (.pair a b) e i) (.pair a b) false then
                  let hle := target.nativeTy_legalTys he
                  .let_ (op1 (.extractLane (.pair a b) e i) (packedToTup hkp xs).1) fun r =>
                    k (cast (by rw [hle.symm]) (show Tup (Arg V) [e] from (.var r.1, ())))
                else fb ()
              else fb ()
            else fb ()
          else k (encodeImm target e default))
    i xs k
  termination_by structural v

@[expose, reducible] def legalOpExtractLane (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (v e : Ty) (i : Nat)
    (args : Tup (Arg (LVar target V)) [v])
    (k : Tup (LVar target V) [e] → Expr V L outRs) : Expr V L outRs :=
  legalExtractLane target e v i (legalArg target args.1) fun r => k (r, ())

/-- Legalize `insertLane v e i` across native packed vectors, split pairs, and scalar updates. -/
@[expose] def legalInsertLane (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (e : Ty) (ys : Tup (Arg V) (target.legalTys e))
    (v : Ty) (i : Nat) (xs : Tup (Arg V) (target.legalTys v))
    (k : Tup (Arg V) (target.legalTys v) → Expr V L rs) : Expr V L rs :=
  let onLeaf (u : Ty) (i : Nat) (xs : Tup (Arg V) (target.legalTys u))
      (k : Tup (Arg V) (target.legalTys u) → Expr V L rs) :=
    if h : e.beq u then
      if i == 0 then k (Ty.beq_iff_eq.mp h ▸ ys) else k xs
    else k xs
  Ty.casesOn (motive := fun v => Nat → Tup (Arg V) (target.legalTys v) →
      (Tup (Arg V) (target.legalTys v) → Expr V L rs) → Expr V L rs) v
    (onLeaf .bool) (fun n => onLeaf (.bits n)) (fun f => onLeaf (.float f))
    (fun a b i xs k =>
      if h : e.beq (.pair a b) then
        if i == 0 then k (Ty.beq_iff_eq.mp h ▸ ys) else k xs
      else Option.casesOn (factorLanes e a) (k xs) fun na =>
        Option.casesOn (factorLanes e b) (k xs) fun nb =>
          if i < na + nb then
            let fb (_ : Unit) := splitLegalPair target a b xs fun xa xb =>
              if i < na then
                legalInsertLane target e ys a i xa fun xa' => combineLegalPair target a b xa' xb k
              else
                legalInsertLane target e ys b (i - na) xb fun xb' =>
                  combineLegalPair target a b xa xb' k
            if hkp : target.keepsPacked (.pair a b) then
              if he : target.isNativeTy e then
                if target.vecIntOpSupported (.insertLane (.pair a b) e i) (.pair a b) false then
                  let y' : Arg V e :=
                    (cast (by rw [target.nativeTy_legalTys he]) ys : Tup (Arg V) [e]).1
                  .let_ (op2 (.insertLane (.pair a b) e i) (packedToTup hkp xs).1 y') fun r =>
                    k (tupToPacked hkp (.var r.1, ()))
                else fb ()
              else fb ()
            else fb ()
          else k xs)
    i xs k
  termination_by structural v

@[expose, reducible] def legalOpInsertLane (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (v e : Ty) (i : Nat)
    (args : Tup (Arg (LVar target V)) [v, e])
    (k : Tup (LVar target V) [v] → Expr V L outRs) : Expr V L outRs :=
  legalInsertLane target e (legalArg target args.2.1) v i (legalArg target args.1) fun r =>
    k (r, ())

/-- Select one legalized 128-bit half tuple from `(x0, x1)` and `(y0, y1)` with zero-mask bit. -/
@[expose] def perm128HalfTup {α : Type} (x0 x1 y0 y1 z : α) (ctl : Nat) (zeroBit : Bool) : α :=
  if zeroBit then z
  else match ctl % 4 with
    | 0 => x0 | 1 => x1 | 2 => y0 | _ => y1

/-- Legalize `perm128 t imm` (`vperm2i128` or zero-arithmetic half routing). -/
@[expose] def legalPerm128 (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (imm : BitVec 8)
    (t : Ty) (xs ys : Tup (Arg V) (target.legalTys t))
    (k : Tup (Arg V) (target.legalTys t) → Expr V L rs) : Expr V L rs :=
  Ty.casesOn (motive := fun t => Tup (Arg V) (target.legalTys t) → Tup (Arg V) (target.legalTys t) →
      (Tup (Arg V) (target.legalTys t) → Expr V L rs) → Expr V L rs) t
    (fun xs _ k => k xs) (fun _ xs _ k => k xs) (fun _ xs _ k => k xs)
    (fun a b xs ys k =>
      if h : a.beq b then
        if ha : a.size == 128 then
          let fb (_ : Unit) :=
            let heq := Ty.beq_iff_eq.mp h
            splitLegalPair target a b xs fun x0 x1 =>
            splitLegalPair target a b ys fun y0 y1 =>
            let z := encodeImm target a (ofBits a (0#128 |>.cast (of_decide_eq_true ha).symm))
            let x1' : Tup (Arg V) (target.legalTys a) := heq ▸ x1
            let y1' : Tup (Arg V) (target.legalTys a) := heq ▸ y1
            let lo := perm128HalfTup x0 x1' y0 y1' z (imm.toNat % 4) (imm.getLsbD 3)
            let hi : Tup (Arg V) (target.legalTys b) :=
              heq ▸ perm128HalfTup x0 x1' y0 y1' z ((imm.toNat / 16) % 4) (imm.getLsbD 7)
            combineLegalPair target a b lo hi k
          if hkp : target.keepsPacked (.pair a b) then
            if target.vecIntOpSupported (.perm128 (.pair a b) imm) (.pair a b) false then
              .let_ (op2 (.perm128 (.pair a b) imm) (packedToTup hkp xs).1 (packedToTup hkp ys).1)
                fun r => k (tupToPacked hkp (.var r.1, ()))
            else fb ()
          else fb ()
        else k xs
      else k xs)
    xs ys k

@[expose, reducible] def legalOpPerm128 (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (t : Ty) (imm : BitVec 8)
    (args : Tup (Arg (LVar target V)) [t, t])
    (k : Tup (LVar target V) [t] → Expr V L outRs) : Expr V L outRs :=
  legalPerm128 target imm t (legalArg target args.1) (legalArg target args.2.1) fun r => k (r, ())

/-- Branchless 3-bit binary mux selecting `s_{idx % 8}` for `permd` scalar fallback. -/
@[expose] def scalarPermdOne {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (w : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 idx : Arg V (.bits w))
    (cont : Arg V (.bits w) → Expr V L rs) : Expr V L rs :=
  .let_ (op2 (.and (.bits w)) idx (.imm (BitVec.ofNat w 1))) fun m0 =>
  .let_ (op2 (.cmp .ne (.bits w)) (.var m0.1) (.imm 0#w)) fun b0 =>
  .let_ (op3 (.select (.bits w)) (.var b0.1) s1 s0) fun p0 =>
  .let_ (op3 (.select (.bits w)) (.var b0.1) s3 s2) fun p1 =>
  .let_ (op3 (.select (.bits w)) (.var b0.1) s5 s4) fun p2 =>
  .let_ (op3 (.select (.bits w)) (.var b0.1) s7 s6) fun p3 =>
  .let_ (op2 (.and (.bits w)) idx (.imm (BitVec.ofNat w 2))) fun m1 =>
  .let_ (op2 (.cmp .ne (.bits w)) (.var m1.1) (.imm 0#w)) fun b1 =>
  .let_ (op3 (.select (.bits w)) (.var b1.1) (.var p1.1) (.var p0.1)) fun q0 =>
  .let_ (op3 (.select (.bits w)) (.var b1.1) (.var p3.1) (.var p2.1)) fun q1 =>
  .let_ (op2 (.and (.bits w)) idx (.imm (BitVec.ofNat w 4))) fun m2 =>
  .let_ (op2 (.cmp .ne (.bits w)) (.var m2.1) (.imm 0#w)) fun b2 =>
  .let_ (op3 (.select (.bits w)) (.var b2.1) (.var q1.1) (.var q0.1)) fun res =>
    cont (.var res.1)

/-- Legalize `permd idxTy t` (`vpermd` or branchless 8-way leaf mux). -/
@[expose, reducible] def legalOpPermd (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (idxTy t : Ty)
    (args : Tup (Arg (LVar target V)) [idxTy, t])
    (k : Tup (LVar target V) [t] → Expr V L outRs) : Expr V L outRs :=
  let idxL := legalArg target args.1
  let srcL := legalArg target args.2.1
  if hi : idxTy.beq v8i32 then
    if ht : t.beq v8i32 then
      let hIdx := Ty.beq_iff_eq.mp hi
      let hT := Ty.beq_iff_eq.mp ht
      let idx8 : Tup (Arg V) (target.legalTys v8i32) := hIdx ▸ idxL
      let src8 : Tup (Arg V) (target.legalTys v8i32) := hT ▸ srcL
      let fb (_ : Unit) :=
        let w := target.widenWidth 32
        splitLegalToLeaves target v8i32 idx8 fun fi =>
        splitLegalToLeaves target v8i32 src8 fun fs =>
        let s0 := fs.1; let s1 := fs.2.1; let s2 := fs.2.2.1; let s3 := fs.2.2.2.1
        let s4 := fs.2.2.2.2.1; let s5 := fs.2.2.2.2.2.1; let s6 := fs.2.2.2.2.2.2.1
        let s7 := fs.2.2.2.2.2.2.2.1
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.1 fun r0 =>
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.2.1 fun r1 =>
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.2.2.1 fun r2 =>
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.2.2.2.1 fun r3 =>
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.2.2.2.2.1 fun r4 =>
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.2.2.2.2.2.1 fun r5 =>
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.2.2.2.2.2.2.1 fun r6 =>
        scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 fi.2.2.2.2.2.2.2.1 fun r7 =>
        packLeavesToLegal target v8i32 (r0, r1, r2, r3, r4, r5, r6, r7, ()) fun res =>
          k (hT.symm ▸ res, ())
      if hkp : target.keepsPacked v8i32 then
        if target.vecIntOpSupported (.permd v8i32 v8i32) v8i32 false then
          .let_ (op2 (.permd v8i32 v8i32) (packedToTup hkp idx8).1 (packedToTup hkp src8).1)
            fun r => k (hT.symm ▸ tupToPacked hkp (.var r.1, ()), ())
        else fb ()
      else fb ()
    else k (srcL, ())
  else k (srcL, ())

/-- Helper: legalize widening zero-extension `bits m → bits n` (`m ≤ n`). -/
@[expose] def legalZextBits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {outRs : List Ty} (m n : Nat) (a' : Arg V (.bits (target.widenWidth m)))
    (k : Tup (LVar target V) [.bits n] → Expr V L outRs) : Expr V L outRs :=
  let wm := target.widenWidth m
  let wn := target.widenWidth n
  if m == 0 then k ((.imm 0#wn, ()), ())
  else if h : wm = wn then k ((castArgBits h a', ()), ())
  else if wm < wn then .let_ (op1 (.zext wm wn) a') fun (r, ()) => k ((.var r, ()), ())
  else .hlt

/-- Helper: legalize narrowing truncation `bits m → bits n` (`n ≤ m`). -/
@[expose] def legalTruncBits (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {outRs : List Ty} (m n : Nat) (a' : Arg V (.bits (target.widenWidth m)))
    (k : Tup (LVar target V) [.bits n] → Expr V L outRs) : Expr V L outRs :=
  let wm := target.widenWidth m
  let wn := target.widenWidth n
  if n == 0 then k ((.imm 0#wn, ()), ())
  else
    let step1 (cont : Arg V (.bits wn) → Expr V L outRs) : Expr V L outRs :=
      if h : wn = wm then cont (castArgBits h.symm a')
      else if wn < wm then .let_ (op1 (.trunc wm wn) a') fun (r, ()) => cont (.var r)
      else .hlt
    step1 fun r => emitMaskToN n wn r fun rm => k ((rm, ()), ())

/-- True iff `target` supports native packed 128-bit SHA-256 instruction `code`. -/
@[expose, reducible] def LegalTarget.sha256Legal (target : LegalTarget) {as rs : List Ty}
    (code : OpCode as rs) : Bool :=
  target.keepsPacked v4i32 && target.vecIntOpSupported code v4i32 false

/-- Legalize `vfcvt s d`: keep native packed `vfcvt` when both `s` and `d` are kept packed pairs
and `target.vecFloatOpSupported (.vfcvt s d) d = true`; otherwise recurse across matching pair
trees down to scalar `fcvt`, or emit encoded `default` on mismatched/non-float leaves. -/
@[expose] def legalVfcvt (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (s d : Ty) (a : Tup (Arg V) (target.legalTys s))
    (cont : Tup (Arg V) (target.legalTys d) → Expr V L rs) : Expr V L rs :=
  let defRes (d : Ty) (cont : Tup (Arg V) (target.legalTys d) → Expr V L rs) :=
    cont (encodeImm target d (Val.inhabited d).default)
  Ty.casesOn (motive := fun s => (d : Ty) → Tup (Arg V) (target.legalTys s) →
      (Tup (Arg V) (target.legalTys d) → Expr V L rs) → Expr V L rs) s
    (fun d _ cont => defRes d cont) (fun _ d _ cont => defRes d cont)
    (fun f d a cont => Ty.casesOn (motive := fun d =>
        (Tup (Arg V) (target.legalTys d) → Expr V L rs) → Expr V L rs) d
      (defRes .bool) (fun n => defRes (.bits n))
      (fun g cont => .let_ (op1 (.fcvt f g) a.1) fun r => cont (.var r.1, ()))
      (fun d1 d2 => defRes (.pair d1 d2)) cont)
    (fun s1 s2 d a cont => Ty.casesOn (motive := fun d =>
        (Tup (Arg V) (target.legalTys d) → Expr V L rs) → Expr V L rs) d
      (defRes .bool) (fun n => defRes (.bits n)) (fun g => defRes (.float g))
      (fun d1 d2 cont =>
        let fallback (_ : Unit) :=
          splitLegalPair target s1 s2 a fun a1 a2 =>
          legalVfcvt target s1 d1 a1 fun r1 =>
          legalVfcvt target s2 d2 a2 fun r2 =>
          combineLegalPair target d1 d2 r1 r2 cont
        if hks : target.keepsPacked (.pair s1 s2) then
          if hkd : target.keepsPacked (.pair d1 d2) then
            if target.vecFloatOpSupported (.vfcvt (.pair s1 s2) (.pair d1 d2)) (.pair d1 d2) then
              .let_ (op1 (.vfcvt (.pair s1 s2) (.pair d1 d2)) (packedToTup hks a).1) fun r =>
                cont (tupToPacked hkd (.var r.1, ()))
            else fallback ()
          else fallback ()
        else fallback ()) cont)
    d a cont
  termination_by structural s

/-- Legalize `fcvt f g` for `legalOp`. -/
@[expose, reducible] def legalOpFcvt (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (f g : Fmt)
    (args : Tup (Arg (LVar target V)) [.float f])
    (k : Tup (LVar target V) [.float g] → Expr V L outRs) : Expr V L outRs :=
  .let_ (op1 (.fcvt f g) (legalArg target args.1).1) fun (r, ()) => k ((.var r, ()), ())

/-- Legalize `vfcvt s d` for `legalOp`. -/
@[expose, reducible] def legalOpVfcvt (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (s d : Ty)
    (args : Tup (Arg (LVar target V)) [s])
    (k : Tup (LVar target V) [d] → Expr V L outRs) : Expr V L outRs :=
  legalVfcvt target s d (legalArg target args.1) fun r => k (r, ())

/-- Legalize a non-faulting `prefetch` op: emit directly when 64-bit is native, else drop. -/
@[expose, reducible] def legalOpPrefetch (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (h : PrefetchHint)
    (args : Tup (Arg (LVar target V)) [i64])
    (k : Tup (LVar target V) [] → Expr V L outRs) : Expr V L outRs :=
  let (a, ()) := args
  if h64 : target.widenWidth 64 = 64 then
    .let_ (Op.mk (.prefetch h) (castArgBits h64 (legalArg target a).1, ())) fun () => k ()
  else k ()

/-- Legalize an explicit `declassify` op across split pairs and widened scalar leaves. -/
@[expose, reducible] def legalOpDeclassify (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (t : Ty)
    (args : Tup (Arg (LVar target V)) [t])
    (k : Tup (LVar target V) [t] → Expr V L outRs) : Expr V L outRs :=
  let (a, ()) := args
  legalUnaryTree target .declassify (fun _ => true)
    (fun x cont => .let_ (op1 (.declassify .bool) x) fun (r, ()) => cont (.var r))
    (fun n x cont =>
      let w := target.widenWidth n
      .let_ (op1 (.declassify (.bits w)) x) fun (r, ()) => cont (.var r))
    (fun f x cont => .let_ (op1 (.declassify (.float f)) x) fun (r, ()) => cont (.var r))
    t (legalArg target a) fun r => k (r, ())

/-- Legalize total unsigned division/remainder (`udiv0` / `urem0`). -/
@[expose, reducible] def legalOpUDiv0Rem0 (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (isRem : Bool) (n : Nat)
    (args : Tup (Arg (LVar target V)) [.bits n, .bits n])
    (k : Tup (LVar target V) [.bits n] → Expr V L outRs) : Expr V L outRs :=
  let (a, b, ()) := args
  let (a', ()) := legalArg target a
  let (b', ()) := legalArg target b
  let w := target.widenWidth n
  let code : OpCode [.bits w, .bits w] [.bits w] := if isRem then .urem0 w else .udiv0 w
  if n == 0 then k ((.imm 0#w, ()), ())
  else .let_ (op2 code a' b') fun (r, ()) => k ((.var r, ()), ())

/-- Legalize total signed division/remainder (`sdiv0` / `srem0`). -/
@[expose, reducible] def legalOpSDiv0Rem0 (target : LegalTarget) {V : Ty → Type}
    {L : List Ty → Type} {outRs : List Ty} (isRem : Bool) (n : Nat)
    (args : Tup (Arg (LVar target V)) [.bits n, .bits n])
    (k : Tup (LVar target V) [.bits n] → Expr V L outRs) : Expr V L outRs :=
  let (a, b, ()) := args
  let (a', ()) := legalArg target a
  let (b', ()) := legalArg target b
  let w := target.widenWidth n
  let code : OpCode [.bits w, .bits w] [.bits w] := if isRem then .srem0 w else .sdiv0 w
  if n == 0 then k ((.imm 0#w, ()), ())
  else if n == w then .let_ (op2 code a' b') fun (r, ()) => k ((.var r, ()), ())
  else
    emitSextToW n w a' fun sa =>
    emitSextToW n w b' fun sb =>
    .let_ (op2 code sa sb) fun (r, ()) =>
    emitMaskToN n w (.var r) fun rm => k ((rm, ()), ())

set_option backward.match.sparseCases true in
/-- Legalize a single `Op (LVar target V) rs'` into a continuation receiving `Tup (LVar target V)
  rs'`. -/
@[expose] def legalOp (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {outRs : List Ty}
    {rs' : List Ty} (op : Op (LVar target V) rs')
    (k : Tup (LVar target V) rs' → Expr V L outRs) : Expr V L outRs :=
  let M (sig rs' : List Ty) (_ : OpCode sig rs') :=
    Tup (Arg (LVar target V)) sig → (Tup (LVar target V) rs' → Expr V L outRs) → Expr V L outRs
  let noUnif : (u : Ty) → Arg (LVar target V) u → Bool := fun _ _ => false
  let unifRhs (u : Ty) (rhs : Arg (LVar target V) u) : Bool :=
    Arg.casesOn rhs (fun _ => false) fun c => (uniformShiftLeaf? u c).isSome
  let onShift (mkC : (u : Ty) → OpCode [u, u] [u]) (t : Ty)
      (args : Tup (Arg (LVar target V)) [t, t]) (k : Tup (LVar target V) [t] → Expr V L outRs) :=
    legalBinTree target mkC (fun u unif => target.vecIntOpSupported (mkC u) u unif)
      (fun x _ cont => cont x)
      (fun n x y cont => legalBitsArith target n (mkC (.bits n)) x y cont)
      (legalFloatBits2 fun w => mkC (.bits w)) unifRhs
      t (legalArg target args.1) (legalArg target args.2.1) (some args.2.1) fun r => k (r, ())
  let onBitBin (mkC : (u : Ty) → OpCode [u, u] [u]) (t : Ty)
      (args : Tup (Arg (LVar target V)) [t, t]) (k : Tup (LVar target V) [t] → Expr V L outRs) :=
    legalBinTree target mkC (fun u unif => target.vecIntOpSupported (mkC u) u unif)
      (fun x y cont => .let_ (op2 (mkC .bool) x y) fun r => cont (.var r.1))
      (fun n x y cont => legalBitsArith target n (mkC (.bits n)) x y cont)
      (legalFloatBit2 target (fun w => mkC (.bits w)) (fun f => mkC (.float f))) noUnif
      t (legalArg target args.1) (legalArg target args.2.1) none fun r => k (r, ())
  let onFBin (mkC : (u : Ty) → OpCode [u, u] [u]) (t : Ty)
      (args : Tup (Arg (LVar target V)) [t, t]) (k : Tup (LVar target V) [t] → Expr V L outRs) :=
    legalBinTree target mkC (fun u _ => target.vecFloatOpSupported (mkC u) u)
      (fun x _ cont => cont x) (fun _ x _ cont => cont x)
      (fun f x y cont => .let_ (op2 (mkC (.float f)) x y) fun r => cont (.var r.1)) noUnif
      t (legalArg target args.1) (legalArg target args.2.1) none fun r => k (r, ())
  let onFUn (mkC : (u : Ty) → OpCode [u] [u]) (t : Ty)
      (args : Tup (Arg (LVar target V)) [t]) (k : Tup (LVar target V) [t] → Expr V L outRs) :=
    legalUnaryTree target mkC (fun u => target.vecFloatOpSupported (mkC u) u)
      (fun x cont => cont x) (fun _ x cont => cont x)
      (fun f x cont => .let_ (op1 (mkC (.float f)) x) fun r => cont (.var r.1))
      t (legalArg target args.1) fun r => k (r, ())
  let onArith (mkC : (u : Ty) → OpCode [u, u] [u]) (bOp : OpCode [.bool, .bool] [.bool]) (t : Ty)
      (args : Tup (Arg (LVar target V)) [t, t]) (k : Tup (LVar target V) [t] → Expr V L outRs) :=
    legalBinTree target mkC (fun u unif => target.vecIntOpSupported (mkC u) u unif)
      (fun x y cont => .let_ (op2 bOp x y) fun r => cont (.var r.1))
      (fun n x y cont => legalBitsArith target n (mkC (.bits n)) x y cont)
      (legalFloatBits2 fun w => mkC (.bits w)) noUnif
      t (legalArg target args.1) (legalArg target args.2.1) none fun r => k (r, ())
  let onSDivRem (mkC : (w : Nat) → OpCode [.bits w, .bits w] [.bits w]) (n : Nat)
      (args : Tup (Arg (LVar target V)) [.bits n, .bits n])
      (k : Tup (LVar target V) [.bits n] → Expr V L outRs) :=
    let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
    let w := target.widenWidth n
    if n == 0 then .hlt
    else if n == w then .let_ (op2 (mkC w) a' b') fun r => k ((.var r.1, ()), ())
    else emitSextToW n w a' fun sa => emitSextToW n w b' fun sb =>
      .let_ (op2 (mkC w) sa sb) fun r => emitMaskToN n w (.var r.1) fun rm => k ((rm, ()), ())
  let onUDivRem (mkC : (w : Nat) → OpCode [.bits w, .bits w] [.bits w]) (n : Nat)
      (args : Tup (Arg (LVar target V)) [.bits n, .bits n])
      (k : Tup (LVar target V) [.bits n] → Expr V L outRs) :=
    let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
    let w := target.widenWidth n
    if n == 0 then .hlt else .let_ (op2 (mkC w) a' b') fun r => k ((.var r.1, ()), ())
  let onFpToI (mkC : (f : Fmt) → (w : Nat) → OpCode [.float f] [.bits w]) (f : Fmt) (n : Nat)
      (args : Tup (Arg (LVar target V)) [.float f])
      (k : Tup (LVar target V) [.bits n] → Expr V L outRs) :=
    let a' := (legalArg target args.1).1; let w := target.widenWidth n
    if n == 0 then k ((.imm 0#w, ()), ())
    else if n == w then .let_ (op1 (mkC f w) a') fun r => k ((.var r.1, ()), ())
    else .let_ (op1 (mkC f w) a') fun r => emitMaskToN n w (.var r.1) fun rm => k ((rm, ()), ())
  OpCode.casesOn (motive := M) op.code
    (fun _ args k => k (legalArg target args.1, ()))
    (onArith .add (.xor .bool)) (onArith .sub (.xor .bool)) (onArith .mul (.and .bool))
    (fun t args k =>
      legalUnaryTree target .neg (fun u => target.vecIntOpSupported (.neg u) u false)
        (fun x cont => cont x)
        (fun n x cont =>
          let w := target.widenWidth n
          if n == 0 then cont (.imm 0#w)
          else .let_ (op1 (.neg (.bits w)) x) fun r => emitMaskToN n w (.var r.1) cont)
        (legalFloatBits1 fun w => .neg (.bits w)) t (legalArg target args.1) fun r => k (r, ()))
    (onBitBin .and) (onBitBin .or) (onBitBin .xor)
    (fun t args k =>
      legalUnaryTree target .not (fun u => target.vecIntOpSupported (.not u) u false)
        (fun x cont => .let_ (op1 (.not .bool) x) fun r => cont (.var r.1))
        (fun n x cont =>
          let w := target.widenWidth n
          if n == 0 then cont (.imm 0#w)
          else if n == w then .let_ (op1 (.not (.bits w)) x) fun r => cont (.var r.1)
          else .let_ (op1 (.not (.bits w)) x) fun r => emitMaskToN n w (.var r.1) cont)
        (fun f x cont =>
          if target.scalarFloatBitwise then .let_ (op1 (.not (.float f)) x) fun r => cont (.var r.1)
          else
            let fw := f.width
            .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) x) fun bx =>
            .let_ (op1 (.not (.bits fw)) (.var bx.1)) fun br =>
            .let_ (op1 (.bitcast (.bits fw) (.float f) rfl) (.var br.1)) fun r => cont (.var r.1))
        t (legalArg target args.1) fun r => k (r, ()))
    (fun t imm args k =>
      legalTernaryTree target (fun u => .ternlog u imm)
        (fun u => target.vecIntOpSupported (.ternlog u imm) u false)
        (fun x y z cont => emitTernlogBool x y z imm cont)
        (fun n x y z cont =>
          let w := target.widenWidth n
          if n == 0 then cont (.imm 0#w)
          else if target.scalarTernlog then
            .let_ (op3 (.ternlog (.bits w) imm) x y z) fun r => emitMaskToN n w (.var r.1) cont
          else emitTernlogBits w x y z imm fun r => emitMaskToN n w r cont)
        (fun f x y z cont =>
          if target.scalarFloatBitwise && target.scalarTernlog then
            .let_ (op3 (.ternlog (.float f) imm) x y z) fun r => cont (.var r.1)
          else
            let fw := f.width
            .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) x) fun bx =>
            .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) y) fun by_ =>
            .let_ (op1 (.bitcast (.float f) (.bits fw) rfl) z) fun bz =>
            (if target.scalarTernlog then
               fun cc => .let_ (op3 (.ternlog (.bits fw) imm) (.var bx.1) (.var by_.1) (.var bz.1))
                 fun br => cc (.var br.1)
             else emitTernlogBits fw (.var bx.1) (.var by_.1) (.var bz.1) imm) fun br =>
            .let_ (op1 (.bitcast (.bits fw) (.float f) rfl) br) fun r => cont (.var r.1))
        t (legalArg target args.1) (legalArg target args.2.1) (legalArg target args.2.2.1)
        fun r => k (r, ()))
    (onShift .shl) (onShift .lshr) (onShift .ashr) (onShift .rotl) (onShift .rotr)
    (fun n args k =>
      let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
      let c' := (legalArg target args.2.2.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), ())
      else if n == w then .let_ (op3 (.fshl w) a' b' c') fun r => k ((.var r.1, ()), ())
      else emitCountMod n w c' fun cm =>
        .let_ (op2 (.sub (.bits w)) (.imm (BitVec.ofNat w n)) cm) fun nc =>
        .let_ (op2 (.shl (.bits w)) a' cm) fun lo =>
        .let_ (op2 (.lshr (.bits w)) b' (.var nc.1)) fun hi =>
        .let_ (op2 (.or (.bits w)) (.var lo.1) (.var hi.1)) fun comb =>
        emitMaskToN n w (.var comb.1) fun r => k ((r, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
      let c' := (legalArg target args.2.2.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), ())
      else if n == w then .let_ (op3 (.fshr w) a' b' c') fun r => k ((.var r.1, ()), ())
      else emitCountMod n w c' fun cm =>
        .let_ (op2 (.sub (.bits w)) (.imm (BitVec.ofNat w n)) cm) fun nc =>
        .let_ (op2 (.lshr (.bits w)) b' cm) fun lo =>
        .let_ (op2 (.shl (.bits w)) a' (.var nc.1)) fun hi =>
        .let_ (op2 (.or (.bits w)) (.var lo.1) (.var hi.1)) fun comb =>
        emitMaskToN n w (.var comb.1) fun r => k ((r, ()), ()))
    (fun t args k => legalBswapTree target t (legalArg target args.1) fun r => k (r, ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), ())
      else if n == w then .let_ (op1 (.clz w) a') fun r => k ((.var r.1, ()), ())
      else .let_ (op1 (.clz w) a') fun cw =>
        .let_ (op2 (.sub (.bits w)) (.var cw.1) (.imm (BitVec.ofNat w (w - n)))) fun r =>
        k ((.var r.1, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), ())
      else if n == w then .let_ (op1 (.cls w) a') fun r => k ((.var r.1, ()), ())
      else emitSextToW n w a' fun sa => .let_ (op1 (.cls w) sa) fun cw =>
        .let_ (op2 (.sub (.bits w)) (.var cw.1) (.imm (BitVec.ofNat w (w - n)))) fun r =>
        k ((.var r.1, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), ())
      else if n == w then .let_ (op1 (.rbit w) a') fun r => k ((.var r.1, ()), ())
      else .let_ (op1 (.rbit w) a') fun rw =>
        .let_ (op2 (.lshr (.bits w)) (.var rw.1) (.imm (BitVec.ofNat w (w - n)))) fun r =>
        k ((.var r.1, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), ())
      else if n == w then .let_ (op1 (.ctz w) a') fun r => k ((.var r.1, ()), ())
      else .let_ (op2 (.or (.bits w)) a' (.imm (BitVec.ofNat w (2 ^ n)))) fun ao =>
        .let_ (op1 (.ctz w) (.var ao.1)) fun r => k ((.var r.1, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), ())
      else .let_ (op1 (.popcnt w) a') fun r => k ((.var r.1, ()), ()))
    (fun o t _ h args k =>
      legalCmpTree target o t (legalArg target args.1) (legalArg target args.2.1) fun r =>
        k (h.symm ▸ (r, ())))
    (fun t args k =>
      legalSelectTree target (legalArg target args.1).1 t
        (legalArg target args.2.1) (legalArg target args.2.2.1) fun r => k (r, ()))
    (fun t _ h args k =>
      let c' : Tup (Arg V) (target.legalTys t.mask) := h ▸ legalArg target args.1
      legalBlendTree target t c' (legalArg target args.2.1) (legalArg target args.2.2.1)
        fun r => k (r, ()))
    (fun m n args k =>
      let a' := (legalArg target args.1).1
      if m > n then legalTruncBits target m n a' k else legalZextBits target m n a' k)
    (fun m n args k =>
      let a' := (legalArg target args.1).1
      if m > n then legalTruncBits target m n a' k
      else
        let wm := target.widenWidth m; let wn := target.widenWidth n
        if m == 0 then k ((.imm 0#wn, ()), ())
        else emitSextToW m wm a' fun sx =>
          let step2 (cont : Arg V (.bits wn) → Expr V L outRs) : Expr V L outRs :=
            if h : wm = wn then cont (castArgBits h sx)
            else if wm < wn then .let_ (op1 (.sext wm wn) sx) fun r => cont (.var r.1)
            else .hlt
          step2 fun r => emitMaskToN n wn r fun rm => k ((rm, ()), ()))
    (fun m n args k =>
      let a' := (legalArg target args.1).1
      if n > m then legalZextBits target m n a' k else legalTruncBits target m n a' k)
    (fun n args k =>
      let c' := (legalArg target args.1).1; let wn := target.widenWidth n
      if n == 0 then k ((.imm 0#wn, ()), ())
      else .let_ (op1 (.ofBool wn) c') fun r => k ((.var r.1, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
      let c' := (legalArg target args.2.2.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), (c', ()), ())
      else if n == w then
        .let_ (op3 (.addc w) a' b' c') fun r => k ((.var r.1, ()), (.var r.2.1, ()), ())
      else
        .let_ (op1 (.ofBool w) c') fun cw =>
        .let_ (op2 (.add (.bits w)) a' b') fun ab =>
        .let_ (op2 (.add (.bits w)) (.var ab.1) (.var cw.1)) fun sw =>
        emitMaskToN n w (.var sw.1) fun s =>
        .let_ (op2 (.ule (.bits w)) (.imm ((1#w) <<< n)) (.var sw.1)) fun co =>
        k ((s, ()), (.var co.1, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
      let c' := (legalArg target args.2.2.1).1; let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), (c', ()), ())
      else if n == w then
        .let_ (op3 (.subb w) a' b' c') fun r => k ((.var r.1, ()), (.var r.2.1, ()), ())
      else .let_ (op3 (.subb w) a' b' c') fun r =>
        emitMaskToN n w (.var r.1) fun d => k ((d, ()), (.var r.2.1, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
      let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), (.imm 0#w, ()), ())
      else if n == w then
        .let_ (op2 (.umulw w) a' b') fun r => k ((.var r.1, ()), (.var r.2.1, ()), ())
      else .let_ (op2 (.umulw w) a' b') fun r =>
        emitMaskToN n w (.var r.1) fun lo =>
        .let_ (op2 (.lshr (.bits w)) (.var r.1) (.imm (BitVec.ofNat w n))) fun p1 =>
        .let_ (op2 (.shl (.bits w)) (.var r.2.1) (.imm (BitVec.ofNat w (w - n)))) fun p2 =>
        .let_ (op2 (.or (.bits w)) (.var p1.1) (.var p2.1)) fun hiComb =>
        emitMaskToN n w (.var hiComb.1) fun hi => k ((lo, ()), (hi, ()), ()))
    (fun n args k =>
      let a' := (legalArg target args.1).1; let b' := (legalArg target args.2.1).1
      let w := target.widenWidth n
      if n == 0 then k ((.imm 0#w, ()), (.imm 0#w, ()), ())
      else if n == w then
        .let_ (op2 (.smulw w) a' b') fun r => k ((.var r.1, ()), (.var r.2.1, ()), ())
      else emitSextToW n w a' fun sa => emitSextToW n w b' fun sb =>
        .let_ (op2 (.smulw w) sa sb) fun r =>
        emitMaskToN n w (.var r.1) fun lo =>
        .let_ (op2 (.lshr (.bits w)) (.var r.1) (.imm (BitVec.ofNat w n))) fun p1 =>
        .let_ (op2 (.shl (.bits w)) (.var r.2.1) (.imm (BitVec.ofNat w (w - n)))) fun p2 =>
        .let_ (op2 (.or (.bits w)) (.var p1.1) (.var p2.1)) fun hiComb =>
        emitMaskToN n w (.var hiComb.1) fun hi => k ((lo, ()), (hi, ()), ()))
    (onUDivRem .udiv) (onSDivRem .sdiv) (onUDivRem .urem) (onSDivRem .srem)
    (legalOpUDiv0Rem0 target false) (legalOpSDiv0Rem0 target false)
    (legalOpUDiv0Rem0 target true) (legalOpSDiv0Rem0 target true)
    (fun a b args k =>
      let la := legalArg target args.1; let lb := legalArg target args.2.1
      if h : target.keepsPacked (.pair a b) then
        packFromLegal target a la fun pa => packFromLegal target b lb fun pb =>
        .let_ (op2 (.mkpair a b) pa pb) fun p => k (tupToPacked h (.var p.1, ()), ())
      else k (tupToSplit (Bool.eq_false_iff.mpr h) (tupAppend la lb), ()))
    (fun a b args k =>
      let lp := legalArg target args.1
      if h : target.keepsPacked (.pair a b) then
        match (packedToTup h lp).1 with
        | .imm c => k (encodeImm target a c.1, encodeImm target b c.2, ())
        | .var v =>
          .let_ (op1 (.unpair a b) (.var v)) fun r =>
          unpackToLegal target a (.var r.1) fun la =>
          unpackToLegal target b (.var r.2.1) fun lb => k (la, lb, ())
      else
        let sp := tupSplit (splitToTup (Bool.eq_false_iff.mpr h) lp)
        k (sp.1, sp.2, ()))
    (fun t u h args k =>
      let la := legalArg target args.1
      if heq : t = u then k (heq ▸ la, ())
      else
        let fb (_ : Unit) :=
          splitLegalToLeaves target t la fun fx =>
          packLeavesToWords64 target t fx fun words =>
          unpackWords64ToLeaves target words 0 u fun fu =>
          packLeavesToLegal target u fu fun res => k (res, ())
        let isNativeTy (x : Ty) : Bool :=
          target.isLegalTy x && match x with | .bits n => target.widenWidth n == n | _ => true
        if ht : isNativeTy t then
          if hu : isNativeTy u then
            have hlt : target.legalTys t = [t] := target.nativeTy_legalTys
              (by cases t <;> simpa only [isNativeTy, LegalTarget.isNativeTy] using ht)
            have hlu : target.legalTys u = [u] := target.nativeTy_legalTys
              (by cases u <;> simpa only [isNativeTy, LegalTarget.isNativeTy] using hu)
            let x' : Arg V t := (cast (by rw [hlt]) la : Tup (Arg V) [t]).1
            .let_ (op1 (.bitcast t u h) x') fun r =>
              k (cast (by simp [LVar, hlu]) (show Tup (Arg V) [u] from (.var r.1, ())), ())
          else fb ()
        else fb ())
    (fun t imm args k => legalShufd target imm t (legalArg target args.1) fun r => k (r, ()))
    (fun t args k =>
      legalShufb target t (legalArg target args.1) (legalArg target args.2.1) fun r => k (r, ()))
    (fun t imm args k =>
      legalAlignr target imm t (legalArg target args.1) (legalArg target args.2.1) fun r =>
        k (r, ()))
    (fun t imm args k =>
      legalBlendw target imm t (legalArg target args.1) (legalArg target args.2.1) fun r =>
        k (r, ()))
    (fun args k =>
      if hk : target.sha256Legal .sha256rnds2 then
        have hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _).mp hk |>.1
        have hl : target.legalTys v4i32 = [v4i32] := by simp [LegalTarget.legalTys, hkp]
        let c' : Arg V v4i32 := (cast (by rw [hl]) (legalArg target args.1) : Tup (Arg V) [v4i32]).1
        let a' : Arg V v4i32 :=
          (cast (by rw [hl]) (legalArg target args.2.1) : Tup (Arg V) [v4i32]).1
        let w' : Arg V v4i32 :=
          (cast (by rw [hl]) (legalArg target args.2.2.1) : Tup (Arg V) [v4i32]).1
        .let_ (op3 .sha256rnds2 c' a' w') fun r =>
          k (cast (by simp [LVar, hl]) (show Tup (Arg V) [v4i32] from (.var r.1, ())), ())
      else
        splitLegalToLeaves target v4i32 (legalArg target args.1) fun fc =>
        splitLegalToLeaves target v4i32 (legalArg target args.2.1) fun fa =>
        splitLegalToLeaves target v4i32 (legalArg target args.2.2.1) fun fw =>
        packLeavesToWords64 target v4i32 fc fun wc =>
        packLeavesToWords64 target v4i32 fa fun wa =>
        packLeavesToWords64 target v4i32 fw fun ww =>
        words2ToDwords4 (wc.getD 0 (.imm 0#64)) (wc.getD 1 (.imm 0#64)) fun cd0 cd1 cd2 cd3 =>
        words2ToDwords4 (wa.getD 0 (.imm 0#64)) (wa.getD 1 (.imm 0#64)) fun ab0 ab1 ab2 ab3 =>
        words2ToDwords4 (ww.getD 0 (.imm 0#64)) (ww.getD 1 (.imm 0#64)) fun wk0 wk1 wk2 wk3 =>
        scalarSha256rnds2 cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2 wk3 fun r0 r1 r2 r3 =>
        dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
        unpackWords64ToLeaves target [w0, w1] 0 v4i32 fun fres =>
        packLeavesToLegal target v4i32 fres fun res => k (res, ()))
    (fun args k =>
      if hk : target.sha256Legal .sha256msg1 then
        have hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _).mp hk |>.1
        have hl : target.legalTys v4i32 = [v4i32] := by simp [LegalTarget.legalTys, hkp]
        let a' : Arg V v4i32 := (cast (by rw [hl]) (legalArg target args.1) : Tup (Arg V) [v4i32]).1
        let b' : Arg V v4i32 :=
          (cast (by rw [hl]) (legalArg target args.2.1) : Tup (Arg V) [v4i32]).1
        .let_ (op2 .sha256msg1 a' b') fun r =>
          k (cast (by simp [LVar, hl]) (show Tup (Arg V) [v4i32] from (.var r.1, ())), ())
      else
        splitLegalToLeaves target v4i32 (legalArg target args.1) fun fa =>
        splitLegalToLeaves target v4i32 (legalArg target args.2.1) fun fb =>
        packLeavesToWords64 target v4i32 fa fun wa =>
        packLeavesToWords64 target v4i32 fb fun wb =>
        words2ToDwords4 (wa.getD 0 (.imm 0#64)) (wa.getD 1 (.imm 0#64)) fun a0 a1 a2 a3 =>
        words2ToDwords4 (wb.getD 0 (.imm 0#64)) (wb.getD 1 (.imm 0#64)) fun b0 b1 b2 b3 =>
        scalarSha256msg1 a0 a1 a2 a3 b0 b1 b2 b3 fun r0 r1 r2 r3 =>
        dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
        unpackWords64ToLeaves target [w0, w1] 0 v4i32 fun fres =>
        packLeavesToLegal target v4i32 fres fun res => k (res, ()))
    (fun args k =>
      if hk : target.sha256Legal .sha256msg2 then
        have hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _).mp hk |>.1
        have hl : target.legalTys v4i32 = [v4i32] := by simp [LegalTarget.legalTys, hkp]
        let a' : Arg V v4i32 := (cast (by rw [hl]) (legalArg target args.1) : Tup (Arg V) [v4i32]).1
        let b' : Arg V v4i32 :=
          (cast (by rw [hl]) (legalArg target args.2.1) : Tup (Arg V) [v4i32]).1
        .let_ (op2 .sha256msg2 a' b') fun r =>
          k (cast (by simp [LVar, hl]) (show Tup (Arg V) [v4i32] from (.var r.1, ())), ())
      else
        splitLegalToLeaves target v4i32 (legalArg target args.1) fun fa =>
        splitLegalToLeaves target v4i32 (legalArg target args.2.1) fun fb =>
        packLeavesToWords64 target v4i32 fa fun wa =>
        packLeavesToWords64 target v4i32 fb fun wb =>
        words2ToDwords4 (wa.getD 0 (.imm 0#64)) (wa.getD 1 (.imm 0#64)) fun s0 s1 s2 s3 =>
        words2ToDwords4 (wb.getD 0 (.imm 0#64)) (wb.getD 1 (.imm 0#64)) fun w0 w1 w2 w3 =>
        scalarSha256msg2 s0 s1 s2 s3 w0 w1 w2 w3 fun r0 r1 r2 r3 =>
        dwords4ToWords2 r0 r1 r2 r3 fun wr0 wr1 =>
        unpackWords64ToLeaves target [wr0, wr1] 0 v4i32 fun fres =>
        packLeavesToLegal target v4i32 fres fun res => k (res, ()))
    (legalOpPcmpMask target) (legalOpVmovemask target) (legalOpSplat target)
    (legalOpInsertLane target) (legalOpExtractLane target)
    (legalOpPerm128 target) (legalOpPermd target)
    (onFBin .fadd) (onFBin .fsub) (onFBin .fmul) (onFBin .fdiv)
    (fun t args k =>
      legalTernaryTree target .ffma (fun u => target.vecFloatOpSupported (.ffma u) u)
        (fun x _ _ cont => cont x) (fun _ x _ _ cont => cont x)
        (fun f x y z cont => .let_ (op3 (.ffma (.float f)) x y z) fun r => cont (.var r.1))
        t (legalArg target args.1) (legalArg target args.2.1) (legalArg target args.2.2.1)
        fun r => k (r, ()))
    (onFUn .fsqrt) (onFUn .fneg) (onFUn .fabs)
    (fun o t _ h args k =>
      legalFCmpTree target o t (legalArg target args.1) (legalArg target args.2.1) fun r =>
        k (h.symm ▸ (r, ())))
    (onFpToI .fptoui) (onFpToI .fptosi)
    (fun n f args k =>
      let a' := (legalArg target args.1).1; let w := target.widenWidth n
      if n == 0 then .let_ (op1 (.uitofp w f) (.imm 0#w)) fun r => k ((.var r.1, ()), ())
      else .let_ (op1 (.uitofp w f) a') fun r => k ((.var r.1, ()), ()))
    (fun n f args k =>
      let a' := (legalArg target args.1).1; let w := target.widenWidth n
      if n == 0 then .let_ (op1 (.sitofp w f) (.imm 0#w)) fun r => k ((.var r.1, ()), ())
      else emitSextToW n w a' fun sa =>
        .let_ (op1 (.sitofp w f) sa) fun r => k ((.var r.1, ()), ()))
    (legalOpFcvt target) (legalOpVfcvt target) (legalOpPrefetch target) (legalOpDeclassify target)
    op.args k

end LeanQbe.T
