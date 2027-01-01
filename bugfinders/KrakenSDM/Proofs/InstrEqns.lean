module

public import KrakenSDM.Encodable

open Kraken.X64

/-!
# The simp set `instr_eqns`

`rows`, `Instr.inScope` and `Instr.isEncodable` on each constructor of `Operation` and
`AvxOperation` (at 64-bit address size and at 32), by `rfl` (`ctor_eqns`, `FormSimp.lean`), in the simp set
`instr_eqns`. Proofs write `simp [instr_eqns]` and never unfold the matches themselves: simp finds
the one lemma for the instruction at hand by indexing, instead of building and trying the whole
match's equations, whose cost grows with every constructor added.
-/

ctor_eqns instr_eqns KrakenSDM.Spec.rows Operation op64 (fun w op => Instr.regular .W64 w op)
ctor_eqns instr_eqns KrakenSDM.Spec.rows AvxOperation avx64 (fun w op => Instr.avx .W64 w op)
ctor_eqns instr_eqns KrakenSDM.Spec.rows Operation op32 (fun w op => Instr.regular .W32 w op)
ctor_eqns instr_eqns KrakenSDM.Spec.rows AvxOperation avx32 (fun w op => Instr.avx .W32 w op)
ctor_eqns instr_eqns Instr.inScope Operation op64 (fun w op => Instr.regular .W64 w op)
ctor_eqns instr_eqns Instr.inScope AvxOperation avx64 (fun w op => Instr.avx .W64 w op)
ctor_eqns instr_eqns Instr.inScope Operation op32 (fun w op => Instr.regular .W32 w op)
ctor_eqns instr_eqns Instr.inScope AvxOperation avx32 (fun w op => Instr.avx .W32 w op)
ctor_eqns instr_eqns Instr.isEncodable Operation op64 (fun w op => Instr.regular .W64 w op)
ctor_eqns instr_eqns Instr.isEncodable AvxOperation avx64 (fun w op => Instr.avx .W64 w op)
ctor_eqns instr_eqns Instr.isEncodable Operation op32 (fun w op => Instr.regular .W32 w op)
ctor_eqns instr_eqns Instr.isEncodable AvxOperation avx32 (fun w op => Instr.avx .W32 w op)

/-! The rows of Kraken's generalized vector operations at the lane widths the encoder knows
(`paddRows`, ...), so that `simp [instr_eqns]` reaches the rows of the instruction they replaced. -/

public section

namespace KrakenSDM.Spec

@[instr_eqns] theorem paddRows_W32 (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    paddRows .W32 aw dst src = padddRows aw dst src := rfl

@[instr_eqns] theorem vpaddRows_W32 (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) :
    vpaddRows .W32 aw dst a b = vpadddRows aw dst a b := rfl

@[instr_eqns] theorem vprorRows_W32 (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw)
    (c : ConstExpr) : vprorRows val .W32 aw dst src c = vprordRows val aw dst src c := rfl

@[instr_eqns] theorem vpsrlRows_W32 (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw)
    (c : ConstExpr) : vpsrlRows val .W32 aw dst src (.imm8 c) = vpsrldRows val aw dst src c := rfl

@[instr_eqns] theorem vpermi2Rows_W32 (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) :
    vpermi2Rows .W32 aw dst a b = avx3Rows .vpermi2d [] aw dst a b := rfl

@[instr_eqns] theorem vpermi2Rows_W64 (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) :
    vpermi2Rows .W64 aw dst a b = avx3Rows .vpermi2q [] aw dst a b := rfl

@[instr_eqns] theorem vpermi2Rows_W16 (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) :
    vpermi2Rows .W16 aw dst a b = avx3Rows .vpermi2w [] aw dst a b := rfl

@[instr_eqns] theorem vpermi2Rows_W8 (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) :
    vpermi2Rows .W8 aw dst a b = avx3Rows .vpermi2b [] aw dst a b := rfl

end KrakenSDM.Spec

end
