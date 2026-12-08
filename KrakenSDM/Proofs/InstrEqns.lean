module

public import KrakenSDM.Encodable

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
