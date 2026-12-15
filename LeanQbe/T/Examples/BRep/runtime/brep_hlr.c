/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Native Analytical 2D HLR & Silhouette / Occluding-Contour Projector
 * (`brep_hlr.h`) compilation unit.
 */
#include "brep_hlr.h"

#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef BREP_HLR_PI
#define BREP_HLR_PI 3.141592653589793238462643383279502884
#endif
#define BREP_HLR_TWO_PI (2.0 * BREP_HLR_PI)

#include "brep_hlr_geom.inc"
#include "brep_hlr_silh.inc"
#include "brep_hlr_vis.inc"
