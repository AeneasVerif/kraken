# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""`pybrep_query` package exports."""

from .pybrep_query import (
    BREP_OP_DIFFERENCE,
    BREP_OP_INTERSECTION,
    BREP_OP_UNION,
    BooleanError,
    Constraint2D,
    ExactPt2,
    FaceQueryResult,
    FieldInfo,
    LineQueryResult,
    MeshData,
    ParameterInvalidError,
    RootBracket,
    Solid,
    StepReport,
    TopologyStats,
    ValidInterval,
    ValidRangeResult,
    Workplane,
    as_rat,
    backend_info,
    between,
    circle_eq,
    flint_buchberger_elim,
    flint_isolate_factors,
    fmt_rat,
    halfspace_ge,
    halfspace_gt,
    halfspace_le,
    halfspace_lt,
    left_of,
    line_eq,
    orient3d_i64,
    quad_sgn,
    right_of,
    same_side,
    solve_2d,
    solve_poly_system,
    the_point_2d,
    valid_range_1d,
)

__all__ = [
    "BREP_OP_DIFFERENCE",
    "BREP_OP_INTERSECTION",
    "BREP_OP_UNION",
    "BooleanError",
    "Constraint2D",
    "ExactPt2",
    "FaceQueryResult",
    "FieldInfo",
    "LineQueryResult",
    "MeshData",
    "ParameterInvalidError",
    "RootBracket",
    "Solid",
    "StepReport",
    "TopologyStats",
    "ValidInterval",
    "ValidRangeResult",
    "Workplane",
    "as_rat",
    "backend_info",
    "between",
    "circle_eq",
    "flint_buchberger_elim",
    "flint_isolate_factors",
    "fmt_rat",
    "halfspace_ge",
    "halfspace_gt",
    "halfspace_le",
    "halfspace_lt",
    "left_of",
    "line_eq",
    "orient3d_i64",
    "quad_sgn",
    "right_of",
    "same_side",
    "solve_2d",
    "solve_poly_system",
    "the_point_2d",
    "valid_range_1d",
]
