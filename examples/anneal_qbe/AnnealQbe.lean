module

public import AnnealQbe.ValRel
public import AnnealQbe.OpProofs
public import AnnealQbe.TermExtract
public import AnnealQbe.FrameStackV1
public import AnnealQbe.CompileV1
public import AnnealQbe.CompileV1Wf
public import AnnealQbe.CompileV1EvalSound
public import AnnealQbe.CompileV1Sound
public import AnnealQbe.SliceV2
public import AnnealQbe.SliceV2Mem
public import AnnealQbe.SliceV2Sound
public import AnnealQbe.Fixtures

/-!
# `AnnealQbe` Sidecar Barrel (`examples/anneal_qbe/`)

Verified Mode 3B MiniRust / Anneal MIR (`Trusted.MirAst` + `Trusted.MirSemantics`) compiler
to `LeanQbe.T.Module` (`<= std3`, zero `sorry`, zero root LeanQbe dependencies):
- Profile v1 scalar/loop/checked-arith/enum/intra-crate-call compiler (`compileProgV1` +
  `compileProgV1_sound` + `annealSpecV1_of_bodyContract`);
- Profile v2 slice-kernel compiler (`compileSliceProgV2` + `compileSliceProgV2_sound` +
  `annealSpecV2_of_wellFormed_not_diverges`);
- Kernel-checked positive and fail-closed negative fixtures (`AnnealQbe.Fixtures`).
-/
