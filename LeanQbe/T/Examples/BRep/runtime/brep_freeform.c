/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Pure-C11 Freeform & Feature Solid-Modeling Runtime (`brep_freeform.h`)
 * compilation unit.
 */
#include "brep_freeform.h"

#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef BREP_FF_PI
#define BREP_FF_PI 3.141592653589793238462643383279502884
#endif

#include "brep_freeform_core.inc"
#include "brep_freeform_step.inc"
#include "brep_freeform_local.inc"
#include "brep_freeform_r01.inc"
#include "brep_freeform_pipe.inc"
#include "brep_freeform_loft_bez.inc"
