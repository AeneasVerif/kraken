// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Single-TU drop-in implementation of SolveSpace Analytic Sketch Builders.
// Modularized cleanly into:
//   - cag_sketch_internal.h    (exact rational snap, SO(3) frames, raw BrepShell builders)
//   - cag_sketch_extrude.inc   (CagMakeExtrudeFromLoopSetEx)
//   - cag_sketch_lathe.inc     (CagMakeLatheFromLoopSet)
//   - cag_sketch_transforms.inc (CagTransform*, CagStepAndRepeat*, CagCertifySingleShell)

#include "cag_sketch_internal.h"
#include "cag_sketch_extrude.inc"
#include "cag_sketch_lathe.inc"
#include "cag_sketch_transforms.inc"
