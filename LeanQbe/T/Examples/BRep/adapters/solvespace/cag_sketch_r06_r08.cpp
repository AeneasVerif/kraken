// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Single-TU drop-in implementation of R06, R07, and R08 standalone builders.
// Modularized cleanly into:
//   - cag_sketch_r06_lathe.inc           (common exact helpers + R06 cubic lathe Booleans)
//   - cag_sketch_r07_arrange.inc         (R07 exact 2D arrangement + winding regularizer + extrude)
//   - cag_sketch_r08_coinc_hourglass.inc (R08a coincident cubic union, R08b hourglass, AP214 export)

#include "cag_sketch_r06_r08.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <utility>

namespace CagR06R08 {

using namespace CagRat;

#include "cag_sketch_r06_lathe.inc"
#include "cag_sketch_r07_arrange.inc"
#include "cag_sketch_r08_coinc_hourglass.inc"

} // namespace CagR06R08
