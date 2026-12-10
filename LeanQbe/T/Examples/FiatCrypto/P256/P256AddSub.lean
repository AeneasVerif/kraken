module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BignumProg
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADX

/-!
# NIST P-256 Saturated `4×64` Add / Sub / Opp / Selectznz IR (`FiatCrypto.P256.P256AddSub`)

Straight-line branch-free PHOAS IR kernels for constant-time NIST P-256 field addition,
subtraction, negation, and conditional word-array selection over Track B `Sat.SatK`, matching
`P256.P256AddSubMath` and `fiat_p256_{add,sub,opp,selectznz}` limb-for-limb:
- `p256_add(out, pa, pb)`: `add4` + 5-limb `condSubK 4` (handles `a + b ≥ 2^256`, `0` branches)
- `p256_sub(out, pa, pb)`: `subBorrowK` + conditional `+ p256` via `selectNK` (`0` branches)
- `p256_opp(out, pa)`: `0 - a` + conditional `+ p256` via `selectNK` (`0` branches)
- `p256_selectznz(out, cond, pa, pb)`: branchless 4-limb `if cond = 0 then a else b` (`0` branches)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256

open LeanQbe.T
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-- Register-level `p256_add` core (`add4` -> 5-limb `condSubK`, `0` branches). -/
def p256AddCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  addK [a0, a1, a2, a3] [b0, b1, b2, b3] fun s4 c =>
    .let_ (Op.mk (.ofBool 64) (c, ())) fun (c64, ()) =>
      condSubK 4 (s4 ++ [.var c64])
        [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2,
         .imm P256ADX.p256_3, .imm 0#64] fun out4 =>
        match out4 with
        | [z0, z1, z2, z3] => k z0 z1 z2 z3
        | _ => .hlt

/-- Register-level `p256_sub` core (`sub4` + conditional `+ p256`, `0` branches). -/
def p256SubCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  subBorrowK [a0, a1, a2, a3] [b0, b1, b2, b3] (.imm false) fun d4 bw =>
    addK d4
      [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2, .imm P256ADX.p256_3]
      fun s4 _ =>
        selectNK bw s4 d4 fun out4 =>
          match out4 with
          | [z0, z1, z2, z3] => k z0 z1 z2 z3
          | _ => .hlt

/-- Register-level `p256_opp` core (`0 - a` + conditional `+ p256`, `0` branches). -/
def p256OppCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a0 a1 a2 a3 : Arg V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  p256SubCoreK (.imm 0#64) (.imm 0#64) (.imm 0#64) (.imm 0#64) a0 a1 a2 a3 k

/-- Register-level `p256_selectznz` core (`if cond = 0 then a else b`, `0` branches). -/
def p256SelectznzCoreK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (cond a0 a1 a2 a3 b0 b1 b2 b3 : Arg V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  .let_ (Op.mk (OpCode.ne i64) (cond, .imm 0#64, ())) fun (nz, ()) =>
    selectNK (.var nz) [b0, b1, b2, b3] [a0, a1, a2, a3] fun out4 =>
      match out4 with
      | [z0, z1, z2, z3] => k z0 z1 z2 z3
      | _ => .hlt

/-- `p256_add(out, pa, pb)`: straight-line canonical P-256 addition (`0` branches). -/
def p256Add : Func [i64, i64, i64] [] := fun _ _ (out, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      p256AddCoreK (.var a0) (.var a1) (.var a2) (.var a3)
                   (.var b0) (.var b1) (.var b2) (.var b3) fun z0 z1 z2 z3 =>
        store4K out z0 z1 z2 z3 (.ret ())

/-- `p256_sub(out, pa, pb)`: straight-line canonical P-256 subtraction (`0` branches). -/
def p256Sub : Func [i64, i64, i64] [] := fun _ _ (out, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      p256SubCoreK (.var a0) (.var a1) (.var a2) (.var a3)
                   (.var b0) (.var b1) (.var b2) (.var b3) fun z0 z1 z2 z3 =>
        store4K out z0 z1 z2 z3 (.ret ())

/-- `p256_opp(out, pa)`: straight-line canonical P-256 negation (`0` branches). -/
def p256Opp : Func [i64, i64] [] := fun _ _ (out, pa, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    p256OppCoreK (.var a0) (.var a1) (.var a2) (.var a3) fun z0 z1 z2 z3 =>
      store4K out z0 z1 z2 z3 (.ret ())

/-- `p256_selectznz(out, cond, pa, pb)`: straight-line CT 4-limb select (`0` branches). -/
def p256Selectznz : Func [i64, i64, i64, i64] [] := fun _ _ (out, cond, pa, pb, ()) =>
  load4K pa fun a0 a1 a2 a3 =>
    load4K pb fun b0 b1 b2 b3 =>
      p256SelectznzCoreK (.var cond) (.var a0) (.var a1) (.var a2) (.var a3)
                         (.var b0) (.var b1) (.var b2) (.var b3) fun z0 z1 z2 z3 =>
        store4K out z0 z1 z2 z3 (.ret ())

def p256AddFn       : Fn := ⟨"p256_add",       [i64, i64, i64],      [], p256Add⟩
def p256SubFn       : Fn := ⟨"p256_sub",       [i64, i64, i64],      [], p256Sub⟩
def p256OppFn       : Fn := ⟨"p256_opp",       [i64, i64],           [], p256Opp⟩
def p256SelectznzFn : Fn := ⟨"p256_selectznz", [i64, i64, i64, i64], [], p256Selectznz⟩

/-- Standalone 4-function NIST P-256 `add`/`sub`/`opp`/`selectznz` module. -/
def p256AddSubModule : Module :=
  ⟨[p256AddFn, p256SubFn, p256OppFn, p256SelectznzFn], [], [], []⟩

end

end LeanQbe.T.Examples.FiatCrypto.P256
