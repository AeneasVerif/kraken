/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.StepImportHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.StepImportHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Verified Pure-GPR Extended C0 ISO 10303-21 STEP Parser & Importer
  (`BRep/Src/StepImport.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero float IR ops, zero `rodata`,
zero `externs`, zero `exits`, zero `malloc`, zero `&local`, zero recursion, `<= 5` GPR args/fn:
1. `brep_stepimp_parse_fixed_s6`: Exact pure-GPR ISO 10303-21 real-literal parser
   (`[+-]?digits(.digits)?([eE][+-]?digits)?`) into signed `i64` `S6` (`10^-6` mm) with exact
   half-away-from-zero rounding and strict overflow & syntax rejection.
2. `brep_stepimp_index_entities`: Single-pass ISO 10303-21 framing validator + sorted entity
   indexer covering all AP214/AP242 geometry, topology, solid, and assembly/style entities.
3. `brep_stepimp_parse_point3` & `brep_stepimp_parse_ax2`: 3D `CARTESIAN_POINT` / `DIRECTION`
   and `AXIS2_PLACEMENT_3D` resolvers.
4. `brep_stepimp_parse_surface`: Canonical resolver for `PLANE`, `CYLINDRICAL_SURFACE`,
   `CONICAL_SURFACE`, `SPHERICAL_SURFACE`, `TOROIDAL_SURFACE`, `B_SPLINE_SURFACE_WITH_KNOTS`
   (simple & complex), and `SURFACE_OF_LINEAR_EXTRUSION`/`REVOLUTION`.
5. `brep_stepimp_parse_edge_curve`: Canonical resolver for `EDGE_CURVE` (`LINE`, `CIRCLE`,
   `ELLIPSE`, `B_SPLINE_CURVE_WITH_KNOTS` simple & complex), transparently unwrapping
   `SURFACE_CURVE` / `SEAM_CURVE` / `BOUNDARY_CURVE`.
6. `brep_stepimp_extract_scene`: Top-level scene extractor over an indexed STEP file populating
   caller-supplied `verts`, `edges`, `faces`, `shells`, `solids`, and `xforms` buffers with
   explicit capacity bounds (`BREP_OK = 1`, `BREP_ERR_CAPACITY = 5`, `STEPIMP_ERR_SYNTAX = 6`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.StepImport

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepStepImport "
#include \"brep_step_import_types.h\"

/* ============================================================================
 * Tier A: Lexical Primitives & Exact Pure-GPR Fixed-Point S6 Parser (1..10)
 * ============================================================================ */

/* 1. Skip ASCII whitespace (' ', '\t', '\r', '\n') and C-style comments. */
u64 brep_stepimp_skip_ws(const u8 *buf, u64 len, u64 pos) {
  u64 done = 0ULL;
  while (pos < len && done == 0ULL) {
    u64 c = (u64)buf[pos];
    if (c == 32ULL || c == 9ULL || c == 13ULL || c == 10ULL) {
      pos = pos + 1ULL;
    } else if (c == 47ULL && pos + 1ULL < len && (u64)buf[pos + 1ULL] == 42ULL) {
      pos = pos + 2ULL;
      u64 closed = 0ULL;
      while (pos + 1ULL < len && closed == 0ULL) {
        if ((u64)buf[pos] == 42ULL && (u64)buf[pos + 1ULL] == 47ULL) {
          pos = pos + 2ULL;
          closed = 1ULL;
        } else {
          pos = pos + 1ULL;
        }
      }
      if (closed == 0ULL) {
        return STEPIMP_ERR;
      }
    } else {
      done = 1ULL;
    }
  }
  return pos;
}

/* 2. Skip Part 21 single-quoted string literal '...' with '' escaping. */
u64 brep_stepimp_skip_str(const u8 *buf, u64 len, u64 pos) {
  if (pos >= len || (u64)buf[pos] != 39ULL) {
    return STEPIMP_ERR;
  }
  pos = pos + 1ULL;
  while (pos < len) {
    if ((u64)buf[pos] == 39ULL) {
      if (pos + 1ULL < len && (u64)buf[pos + 1ULL] == 39ULL) {
        pos = pos + 2ULL;
      } else {
        return pos + 1ULL;
      }
    } else {
      pos = pos + 1ULL;
    }
  }
  return STEPIMP_ERR;
}

/* 3. Skip balanced (...) starting at '(', respecting strings & comments. */
u64 brep_stepimp_skip_parens(const u8 *buf, u64 len, u64 pos) {
  if (pos >= len || (u64)buf[pos] != 40ULL) {
    return STEPIMP_ERR;
  }
  u64 depth = 1ULL;
  pos = pos + 1ULL;
  while (pos < len && depth > 0ULL) {
    u64 c = (u64)buf[pos];
    if (c == 39ULL) {
      pos = brep_stepimp_skip_str(buf, len, pos);
      if (pos == STEPIMP_ERR) {
        return STEPIMP_ERR;
      }
    } else if (c == 47ULL && pos + 1ULL < len && (u64)buf[pos + 1ULL] == 42ULL) {
      pos = brep_stepimp_skip_ws(buf, len, pos);
      if (pos == STEPIMP_ERR) {
        return STEPIMP_ERR;
      }
    } else if (c == 40ULL) {
      depth = depth + 1ULL;
      pos = pos + 1ULL;
    } else if (c == 41ULL) {
      depth = depth - 1ULL;
      pos = pos + 1ULL;
    } else {
      pos = pos + 1ULL;
    }
  }
  if (depth != 0ULL) {
    return STEPIMP_ERR;
  }
  return pos;
}

/* 4. Match `n` (<= 8) little-endian ASCII bytes at buf[pos..pos+n). */
u64 brep_stepimp_match_chunk(const u8 *buf, u64 len, u64 pos, u64 packed, u64 n) {
  if (pos == STEPIMP_ERR || n > 8ULL || n > len || pos > len - n) {
    return STEPIMP_ERR;
  }
  u64 k = 0ULL;
  u64 v = packed;
  while (k < n) {
    if ((u64)buf[pos + k] != (v & 0xFFULL)) {
      return STEPIMP_ERR;
    }
    v = v >> 8ULL;
    k = k + 1ULL;
  }
  return pos + n;
}

/* 5. Find end offset of 1..18 decimal ASCII digits at pos (or STEPIMP_ERR). */
u64 brep_stepimp_u64_end(const u8 *buf, u64 len, u64 pos) {
  u64 st = pos;
  u64 done = 0ULL;
  while (pos < len && done == 0ULL) {
    u64 c = (u64)buf[pos];
    if (c >= 48ULL && c <= 57ULL) {
      pos = pos + 1ULL;
      if (pos - st > 18ULL) {
        return STEPIMP_ERR;
      }
    } else {
      done = 1ULL;
    }
  }
  if (pos == st) {
    return STEPIMP_ERR;
  }
  return pos;
}

/* 6. Evaluate unsigned base-10 integer on buf[st..en). */
u64 brep_stepimp_u64_val(const u8 *buf, u64 st, u64 en) {
  u64 acc = 0ULL;
  u64 i = st;
  while (i < en) {
    acc = acc * 10ULL + ((u64)buf[i] - 48ULL);
    i = i + 1ULL;
  }
  return acc;
}

/* 7a. Parse optional [Ee][+-]?digits into *out_eval; returns (pos<<2)|(huge<<1)|eneg or ERR. */
u64 brep_stepimp_scan_exp(const u8 *buf, u64 len, u64 pos, i64 *out_eval) {
  if (pos >= len || ((u64)buf[pos] != 69ULL && (u64)buf[pos] != 101ULL)) {
    *out_eval = 0LL;
    return pos << 2ULL;
  }
  pos = pos + 1ULL;
  u64 eneg = 0ULL;
  if (pos < len && (u64)buf[pos] == 45ULL) {
    eneg = 1ULL;
    pos = pos + 1ULL;
  } else if (pos < len && (u64)buf[pos] == 43ULL) {
    pos = pos + 1ULL;
  }
  u64 e_digits = 0ULL;
  u64 e_sig_cnt = 0ULL;
  u64 ev = 0ULL;
  u64 exp_huge = 0ULL;
  u64 d3 = 0ULL;
  while (pos < len && d3 == 0ULL) {
    u64 c = (u64)buf[pos];
    if (c >= 48ULL && c <= 57ULL) {
      u64 dg = c - 48ULL;
      e_digits = e_digits + 1ULL;
      if (e_sig_cnt > 0ULL || dg != 0ULL) {
        if (e_sig_cnt < 9ULL) {
          ev = ev * 10ULL + dg;
          e_sig_cnt = e_sig_cnt + 1ULL;
        } else {
          exp_huge = 1ULL;
        }
      }
      pos = pos + 1ULL;
    } else {
      d3 = 1ULL;
    }
  }
  if (e_digits == 0ULL) {
    return STEPIMP_ERR;
  }
  if (eneg != 0ULL) {
    *out_eval = 0LL - (i64)ev;
  } else {
    *out_eval = (i64)ev;
  }
  return (pos << 2ULL) | (exp_huge << 1ULL) | eneg;
}

/* 7b. Exact half-away-from-zero decimal scaling of (sig, sig_len, round_dg) by 10^shift. */
u64 brep_stepimp_scale_s6(u64 sig, u64 sig_len, u64 round_dg, i64 shift) {
  if (shift > 0LL) {
    if (sig_len == 18ULL || shift > 18LL) {
      return STEPIMP_ERR;
    }
    u64 sh = (u64)shift;
    u64 k = 0ULL;
    while (k < sh) {
      if (sig > STEPIMP_MAX_S6_DIV10) {
        return STEPIMP_ERR;
      }
      sig = sig * 10ULL;
      k = k + 1ULL;
    }
    return sig;
  }
  if (shift == 0LL) {
    if (round_dg >= 5ULL) {
      if (sig >= STEPIMP_MAX_S6) {
        return STEPIMP_ERR;
      }
      return sig + 1ULL;
    }
    return sig;
  }
  u64 k = (u64)(0LL - shift);
  if (k >= 19ULL) {
    return 0ULL;
  }
  u64 j = 1ULL;
  while (j < k) {
    sig = sig / 10ULL;
    j = j + 1ULL;
  }
  u64 q = sig / 10ULL;
  u64 rem = sig - q * 10ULL;
  if (rem >= 5ULL) {
    return q + 1ULL;
  }
  return q;
}

/* 7. Core pure-GPR exact ISO 10303-21 real literal -> S6 (10^-6 mm) parser.
 *    Writes exact half-away-from-zero rounded value into *out_val; returns end_pos or ERR. */
u64 brep_stepimp_parse_fixed_s6_into(const u8 *buf, u64 len, u64 pos, i64 *out_val) {
  if (pos >= len) {
    return STEPIMP_ERR;
  }
  u64 neg = 0ULL;
  u64 c0 = (u64)buf[pos];
  if (c0 == 45ULL) {
    neg = 1ULL;
    pos = pos + 1ULL;
  } else if (c0 == 43ULL) {
    pos = pos + 1ULL;
  }
  u64 int_digits = 0ULL;
  u64 sig = 0ULL;
  u64 sig_len = 0ULL;
  u64 round_dg = 0ULL;
  u64 extra = 0ULL;
  i64 lsd_exp = 0LL;
  u64 d1 = 0ULL;
  while (pos < len && d1 == 0ULL) {
    u64 c = (u64)buf[pos];
    if (c >= 48ULL && c <= 57ULL) {
      u64 dg = c - 48ULL;
      int_digits = int_digits + 1ULL;
      if (sig_len == 0ULL) {
        if (dg != 0ULL) {
          sig = dg;
          sig_len = 1ULL;
          lsd_exp = 0LL;
        }
      } else if (sig_len < 18ULL) {
        sig = sig * 10ULL + dg;
        sig_len = sig_len + 1ULL;
      } else {
        if (extra == 0ULL) {
          round_dg = dg;
        }
        extra = extra + 1ULL;
        lsd_exp = lsd_exp + 1LL;
      }
      pos = pos + 1ULL;
    } else {
      d1 = 1ULL;
    }
  }
  if (int_digits == 0ULL) {
    return STEPIMP_ERR;
  }
  if (pos < len && (u64)buf[pos] == 46ULL) {
    pos = pos + 1ULL;
    i64 frac_pos = 0LL;
    u64 d2 = 0ULL;
    while (pos < len && d2 == 0ULL) {
      u64 c = (u64)buf[pos];
      if (c >= 48ULL && c <= 57ULL) {
        u64 dg = c - 48ULL;
        frac_pos = frac_pos + 1LL;
        if (sig_len == 0ULL) {
          if (dg != 0ULL) {
            sig = dg;
            sig_len = 1ULL;
            lsd_exp = 0LL - frac_pos;
          }
        } else if (sig_len < 18ULL) {
          sig = sig * 10ULL + dg;
          sig_len = sig_len + 1ULL;
          lsd_exp = lsd_exp - 1LL;
        } else {
          if (extra == 0ULL) {
            round_dg = dg;
          }
          extra = extra + 1ULL;
        }
        pos = pos + 1ULL;
      } else {
        d2 = 1ULL;
      }
    }
  }
  u64 e_pack = brep_stepimp_scan_exp(buf, len, pos, out_val);
  if (e_pack == STEPIMP_ERR) {
    return STEPIMP_ERR;
  }
  pos = e_pack >> 2ULL;
  u64 exp_huge = (e_pack >> 1ULL) & 1ULL;
  u64 eneg = e_pack & 1ULL;
  i64 e_val = *out_val;
  if (sig_len == 0ULL) {
    *out_val = 0LL;
    return pos;
  }
  if (exp_huge != 0ULL) {
    if (eneg != 0ULL) {
      *out_val = 0LL;
      return pos;
    }
    return STEPIMP_ERR;
  }
  u64 mag = brep_stepimp_scale_s6(sig, sig_len, round_dg, lsd_exp + e_val + 6LL);
  if (mag == STEPIMP_ERR) {
    return STEPIMP_ERR;
  }
  if (neg != 0ULL && mag != 0ULL) {
    *out_val = 0LL - (i64)mag;
  } else {
    *out_val = (i64)mag;
  }
  return pos;
}

/* 8. [EXPORT 1] Parse ISO 10303-21 real literal into signed i64 S6 (10^-6 mm). */
u64 brep_stepimp_parse_fixed_s6(const u8 *buf, u64 len, u64 pos, i64 *out_val, u64 *out_end) {
  if ((u64)buf == 0ULL || (u64)out_val == 0ULL || (u64)out_end == 0ULL ||
      len > STEPIMP_MAX_LEN || pos >= len) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 end_pos = brep_stepimp_parse_fixed_s6_into(buf, len, pos, out_val);
  if (end_pos == STEPIMP_ERR) {
    *out_val = 0LL;
    *out_end = pos;
    return STEPIMP_ERR_SYNTAX;
  }
  *out_end = end_pos;
  return BREP_OK;
}

/* 9. Pack up to 8 bytes of keyword buf[st..st+kl) at word_idx into LE u64. */
u64 brep_stepimp_pack_kw(const u8 *buf, u64 st, u64 kl, u64 widx) {
  u64 base = widx * 8ULL;
  if (base >= kl) {
    return 0ULL;
  }
  u64 rem = kl - base;
  if (rem > 8ULL) {
    rem = 8ULL;
  }
  u64 acc = 0ULL;
  u64 k = 0ULL;
  while (k < rem) {
    acc = acc | (((u64)buf[st + base + k]) << (k * 8ULL));
    k = k + 1ULL;
  }
  return acc;
}

/* 10. Scan standard STEP keyword [A-Z_][A-Z0-9_]* end offset (or STEPIMP_ERR). */
u64 brep_stepimp_kw_end(const u8 *buf, u64 len, u64 pos) {
  if (pos >= len) {
    return STEPIMP_ERR;
  }
  u64 c0 = (u64)buf[pos];
  if (!((c0 >= 65ULL && c0 <= 90ULL) || c0 == 95ULL)) {
    return STEPIMP_ERR;
  }
  pos = pos + 1ULL;
  u64 done = 0ULL;
  while (pos < len && done == 0ULL) {
    u64 c = (u64)buf[pos];
    if ((c >= 65ULL && c <= 90ULL) || (c >= 48ULL && c <= 57ULL) || c == 95ULL) {
      pos = pos + 1ULL;
    } else {
      done = 1ULL;
    }
  }
  return pos;
}

/* ============================================================================
 * Tier B: Keyword Classification, Framing & Sorted Entity Indexing (11..16)
 * ============================================================================ */

/* 11. Classify geometry/curve/surface STEP keywords (0 = check topo/asm). */
u64 brep_stepimp_classify_geom_kw(const u8 *buf, u64 st, u64 kl) {
  u64 w0 = brep_stepimp_pack_kw(buf, st, kl, 0ULL);
  u64 w1 = brep_stepimp_pack_kw(buf, st, kl, 1ULL);
  u64 w2 = brep_stepimp_pack_kw(buf, st, kl, 2ULL);
  u64 w3 = brep_stepimp_pack_kw(buf, st, kl, 3ULL);
  if (kl == 15ULL && w0 == 0x4149534554524143ULL && w1 == 0x00544E494F505F4EULL) {
    return (u64)STEPIMP_K_CARTESIAN_POINT;
  }
  if (kl == 9ULL && w0 == 0x4F49544345524944ULL && w1 == 0x000000000000004EULL) {
    return (u64)STEPIMP_K_DIRECTION;
  }
  if (kl == 6ULL && w0 == 0x0000524F54434556ULL) { return (u64)STEPIMP_K_VECTOR; }
  if (kl == 18ULL && w0 == 0x4C505F3253495841ULL && w1 == 0x5F544E454D454341ULL &&
      w2 == 0x0000000000004433ULL) { return (u64)STEPIMP_K_AXIS2_PLACEMENT_3D; }
  if (kl == 12ULL && w0 == 0x505F584554524556ULL && w1 == 0x00000000544E494FULL) {
    return (u64)STEPIMP_K_VERTEX_POINT;
  }
  if (kl == 4ULL && w0 == 0x00000000454E494CULL) { return (u64)STEPIMP_K_LINE; }
  if (kl == 6ULL && w0 == 0x0000454C43524943ULL) { return (u64)STEPIMP_K_CIRCLE; }
  if (kl == 7ULL && w0 == 0x00455350494C4C45ULL) { return (u64)STEPIMP_K_ELLIPSE; }
  if (kl == 25ULL && w0 == 0x454E494C50535F42ULL && w1 == 0x575F45565255435FULL &&
      w2 == 0x544F4E4B5F485449ULL && w3 == 0x0000000000000053ULL) {
    return (u64)STEPIMP_K_BSPLINE_CURVE;
  }
  if (kl == 13ULL && w0 == 0x5F45434146525553ULL && w1 == 0x0000004556525543ULL) {
    return (u64)STEPIMP_K_SURFACE_CURVE;
  }
  if (kl == 10ULL && w0 == 0x5255435F4D414553ULL && w1 == 0x0000000000004556ULL) {
    return (u64)STEPIMP_K_SURFACE_CURVE;
  }
  if (kl == 14ULL && w0 == 0x595241444E554F42ULL && w1 == 0x000045565255435FULL) {
    return (u64)STEPIMP_K_SURFACE_CURVE;
  }
  if (kl == 5ULL && w0 == 0x000000454E414C50ULL) { return (u64)STEPIMP_K_PLANE; }
  if (kl == 19ULL && w0 == 0x4952444E494C5943ULL && w1 == 0x465255535F4C4143ULL &&
      w2 == 0x0000000000454341ULL) { return (u64)STEPIMP_K_CYLINDRICAL_SURFACE; }
  if (kl == 15ULL && w0 == 0x5F4C4143494E4F43ULL && w1 == 0x0045434146525553ULL) {
    return (u64)STEPIMP_K_CONICAL_SURFACE;
  }
  if (kl == 17ULL && w0 == 0x4143495245485053ULL && w1 == 0x4341465255535F4CULL &&
      w2 == 0x0000000000000045ULL) { return (u64)STEPIMP_K_SPHERICAL_SURFACE; }
  if (kl == 16ULL && w0 == 0x4C4144494F524F54ULL && w1 == 0x454341465255535FULL) {
    return (u64)STEPIMP_K_TOROIDAL_SURFACE;
  }
  if (kl == 27ULL && w0 == 0x454E494C50535F42ULL && w1 == 0x454341465255535FULL &&
      w2 == 0x4E4B5F485449575FULL && w3 == 0x000000000053544FULL) {
    return (u64)STEPIMP_K_BSPLINE_SURFACE;
  }
  if (kl == 27ULL && w0 == 0x5F45434146525553ULL && w1 == 0x41454E494C5F464FULL &&
      w2 == 0x5355525458455F52ULL && w3 == 0x00000000004E4F49ULL) {
    return (u64)STEPIMP_K_SURFACE_OTHER;
  }
  if (kl == 21ULL && w0 == 0x5F45434146525553ULL && w1 == 0x4C4F5645525F464FULL &&
      w2 == 0x0000004E4F495455ULL) { return (u64)STEPIMP_K_SURFACE_OTHER; }
  return 0ULL;
}

/* 12. Classify all AP214/AP242 STEP entity keywords into STEPIMP_K_*. */
u64 brep_stepimp_classify_kw(const u8 *buf, u64 st, u64 kl) {
  u64 gk = brep_stepimp_classify_geom_kw(buf, st, kl);
  if (gk != 0ULL) {
    return gk;
  }
  u64 w0 = brep_stepimp_pack_kw(buf, st, kl, 0ULL);
  u64 w1 = brep_stepimp_pack_kw(buf, st, kl, 1ULL);
  u64 w2 = brep_stepimp_pack_kw(buf, st, kl, 2ULL);
  u64 w3 = brep_stepimp_pack_kw(buf, st, kl, 3ULL);
  u64 w4 = brep_stepimp_pack_kw(buf, st, kl, 4ULL);
  u64 w5 = brep_stepimp_pack_kw(buf, st, kl, 5ULL);
  if (kl == 10ULL && w0 == 0x5255435F45474445ULL && w1 == 0x0000000000004556ULL) {
    return (u64)STEPIMP_K_EDGE_CURVE;
  }
  if (kl == 13ULL && w0 == 0x4445544E4549524FULL && w1 == 0x000000454744455FULL) {
    return (u64)STEPIMP_K_ORIENTED_EDGE;
  }
  if (kl == 9ULL && w0 == 0x4F4F4C5F45474445ULL && w1 == 0x0000000000000050ULL) {
    return (u64)STEPIMP_K_EDGE_LOOP;
  }
  if (kl == 16ULL && w0 == 0x54554F5F45434146ULL && w1 == 0x444E554F425F5245ULL) {
    return (u64)STEPIMP_K_FACE_OUTER_BOUND;
  }
  if (kl == 10ULL && w0 == 0x554F425F45434146ULL && w1 == 0x000000000000444EULL) {
    return (u64)STEPIMP_K_FACE_BOUND;
  }
  if (kl == 13ULL && w0 == 0x4445434E41564441ULL && w1 == 0x000000454341465FULL) {
    return (u64)STEPIMP_K_ADVANCED_FACE;
  }
  if (kl == 12ULL && w0 == 0x535F4445534F4C43ULL && w1 == 0x000000004C4C4548ULL) {
    return (u64)STEPIMP_K_CLOSED_SHELL;
  }
  if (kl == 21ULL && w0 == 0x4445544E4549524FULL && w1 == 0x5F4445534F4C435FULL &&
      w2 == 0x0000004C4C454853ULL) { return (u64)STEPIMP_K_ORIENTED_CLOSED_SHELL; }
  if (kl == 10ULL && w0 == 0x4548535F4E45504FULL && w1 == 0x0000000000004C4CULL) {
    return (u64)STEPIMP_K_OPEN_SHELL;
  }
  if (kl == 19ULL && w0 == 0x444C4F46494E414DULL && w1 == 0x425F44494C4F535FULL &&
      w2 == 0x0000000000504552ULL) { return (u64)STEPIMP_K_MANIFOLD_SOLID_BREP; }
  if (kl == 15ULL && w0 == 0x5449575F50455242ULL && w1 == 0x005344494F565F48ULL) {
    return (u64)STEPIMP_K_BREP_WITH_VOIDS;
  }
  if (kl == 27ULL && w0 == 0x4645445F4D455449ULL && w1 == 0x4152545F44454E49ULL &&
      w2 == 0x54414D524F46534EULL && w3 == 0x00000000004E4F49ULL) {
    return (u64)STEPIMP_K_ITEM_DEFINED_XFORM;
  }
  if (kl == 30ULL && w0 == 0x5353415F5458454EULL && w1 == 0x53555F594C424D45ULL &&
      w2 == 0x5543434F5F454741ULL && w3 == 0x000045434E455252ULL) {
    return (u64)STEPIMP_K_NAUO;
  }
  if (kl == 47ULL && w0 == 0x4E45534552504552ULL && w1 == 0x525F4E4F49544154ULL &&
      w2 == 0x534E4F4954414C45ULL && w3 == 0x485449575F504948ULL &&
      w4 == 0x4F46534E4152545FULL && w5 == 0x004E4F4954414D52ULL) {
    return (u64)STEPIMP_K_REP_REL_XFORM;
  }
  if (kl == 18ULL && w0 == 0x5F544355444F5250ULL && w1 == 0x4954494E49464544ULL &&
      w2 == 0x0000000000004E4FULL) { return (u64)STEPIMP_K_PRODUCT_DEFINITION; }
  if (kl == 11ULL && w0 == 0x495F44454C595453ULL && w1 == 0x00000000004D4554ULL) {
    return (u64)STEPIMP_K_STYLED_ITEM;
  }
  if (kl == 10ULL && w0 == 0x525F52554F4C4F43ULL && w1 == 0x0000000000004247ULL) {
    return (u64)STEPIMP_K_COLOUR_RGB;
  }
  return (u64)STEPIMP_K_OTHER;
}

/* 13. Classify complex entity '( KW1(...) KW2(...) ... )' slice buf[st..en). */
u64 brep_stepimp_classify_complex(const u8 *buf, u64 len, u64 st, u64 en) {
  u64 pos = st + 1ULL;
  u64 kind = (u64)STEPIMP_K_OTHER;
  u64 lim = en - 1ULL;
  u64 done = 0ULL;
  while (pos < lim && done == 0ULL) {
    pos = brep_stepimp_skip_ws(buf, len, pos);
    if (pos == STEPIMP_ERR || pos >= lim) {
      done = 1ULL;
    } else {
      u64 kw_en = brep_stepimp_kw_end(buf, len, pos);
      if (kw_en == STEPIMP_ERR || kw_en > lim) {
        return (u64)STEPIMP_K_NONE;
      }
      u64 kl = kw_en - pos;
      u64 ck = brep_stepimp_classify_kw(buf, pos, kl);
      if (ck == (u64)STEPIMP_K_BSPLINE_CURVE || ck == (u64)STEPIMP_K_BSPLINE_SURFACE ||
          ck == (u64)STEPIMP_K_REP_REL_XFORM) {
        kind = ck;
      } else if (kl == 14ULL &&
                 brep_stepimp_pack_kw(buf, pos, kl, 0ULL) == 0x454E494C50535F42ULL &&
                 brep_stepimp_pack_kw(buf, pos, kl, 1ULL) == 0x000045565255435FULL) {
        if (kind == (u64)STEPIMP_K_OTHER) { kind = (u64)STEPIMP_K_BSPLINE_CURVE; }
      } else if (kl == 16ULL &&
                 brep_stepimp_pack_kw(buf, pos, kl, 0ULL) == 0x454E494C50535F42ULL &&
                 brep_stepimp_pack_kw(buf, pos, kl, 1ULL) == 0x454341465255535FULL) {
        if (kind == (u64)STEPIMP_K_OTHER) { kind = (u64)STEPIMP_K_BSPLINE_SURFACE; }
      }
      u64 ap = brep_stepimp_skip_ws(buf, len, kw_en);
      if (ap == STEPIMP_ERR || ap >= lim || (u64)buf[ap] != 40ULL) {
        return (u64)STEPIMP_K_NONE;
      }
      u64 ap_en = brep_stepimp_skip_parens(buf, len, ap);
      if (ap_en == STEPIMP_ERR || ap_en > lim) {
        return (u64)STEPIMP_K_NONE;
      }
      pos = ap_en;
    }
  }
  return kind;
}

/* 14. Validate ISO-10303-21; HEADER; ... ENDSEC; DATA; framing. Returns DATA start or ERR. */
u64 brep_stepimp_check_framing(const u8 *buf, u64 len) {
  u64 pos = brep_stepimp_skip_ws(buf, len, 0ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 0x303330312D4F5349ULL, 8ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 0x0000003B31322D33ULL, 5ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 0x003B524544414548ULL, 7ULL);
  if (pos == STEPIMP_ERR) {
    return STEPIMP_ERR;
  }
  u64 hdr_done = 0ULL;
  while (hdr_done == 0ULL) {
    pos = brep_stepimp_skip_ws(buf, len, pos);
    if (pos == STEPIMP_ERR || pos >= len) {
      return STEPIMP_ERR;
    }
    u64 end_hdr = brep_stepimp_match_chunk(buf, len, pos, 0x003B434553444E45ULL, 7ULL);
    if (end_hdr != STEPIMP_ERR) {
      pos = end_hdr;
      hdr_done = 1ULL;
    } else {
      u64 kw_en = brep_stepimp_kw_end(buf, len, pos);
      if (kw_en == STEPIMP_ERR) {
        return STEPIMP_ERR;
      }
      pos = brep_stepimp_skip_ws(buf, len, kw_en);
      if (pos == STEPIMP_ERR) {
        return STEPIMP_ERR;
      }
      pos = brep_stepimp_skip_parens(buf, len, pos);
      if (pos == STEPIMP_ERR) {
        return STEPIMP_ERR;
      }
      pos = brep_stepimp_skip_ws(buf, len, pos);
      pos = brep_stepimp_match_chunk(buf, len, pos, 59ULL, 1ULL);
      if (pos == STEPIMP_ERR) {
        return STEPIMP_ERR;
      }
    }
  }
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 0x0000003B41544144ULL, 5ULL);
  return pos;
}

/* 15. Binary search sorted ents[0..n_ents) by entity_id -> index or STEPIMP_ERR. */
u64 brep_stepimp_find_entity(const BrepStepImpEnt *ents, u64 n_ents, u64 entity_id) {
  u64 lo = 0ULL;
  u64 hi = n_ents;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    u64 mid_id = (u64)ents[mid].entity_id;
    if (mid_id == entity_id) {
      return mid;
    }
    if (mid_id < entity_id) {
      lo = mid + 1ULL;
    } else {
      hi = mid;
    }
  }
  return STEPIMP_ERR;
}

/* 16a. Sorted unique insert into ents[0..count] (off_len = (p_len << 32) | p_off). */
u64 brep_stepimp_insert_ent(BrepStepImpEnt *ents, u64 count, u64 eid, u64 kind, u64 off_len) {
  u64 p_off = off_len & 0xFFFFFFFFULL;
  u64 p_len = off_len >> 32ULL;
  if (count == 0ULL || (u64)ents[count - 1ULL].entity_id < eid) {
    ents[count].entity_id = (u32)eid;
    ents[count].kind = (u32)kind;
    ents[count].payload_off = (u32)p_off;
    ents[count].payload_len = (u32)p_len;
    return BREP_OK;
  }
  u64 lo = 0ULL;
  u64 hi = count;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    u64 mid_id = (u64)ents[mid].entity_id;
    if (mid_id == eid) {
      return STEPIMP_ERR_SYNTAX;
    }
    if (mid_id < eid) {
      lo = mid + 1ULL;
    } else {
      hi = mid;
    }
  }
  u64 sh = count;
  while (sh > lo) {
    ents[sh].entity_id = ents[sh - 1ULL].entity_id;
    ents[sh].kind = ents[sh - 1ULL].kind;
    ents[sh].payload_off = ents[sh - 1ULL].payload_off;
    ents[sh].payload_len = ents[sh - 1ULL].payload_len;
    sh = sh - 1ULL;
  }
  ents[lo].entity_id = (u32)eid;
  ents[lo].kind = (u32)kind;
  ents[lo].payload_off = (u32)p_off;
  ents[lo].payload_len = (u32)p_len;
  return BREP_OK;
}

/* 16. [EXPORT 2] Single-pass ISO 10303-21 entity indexer (sorted unique entity_id table). */
u64 brep_stepimp_index_entities(const u8 *buf, u64 len, BrepStepImpEnt *ents,
                                u64 cap_ents, u64 *out_count) {
  if ((u64)out_count == 0ULL) {
    return STEPIMP_ERR_SYNTAX;
  }
  *out_count = 0ULL;
  if ((u64)buf == 0ULL || len > STEPIMP_MAX_LEN || cap_ents > STEPIMP_MAX_ENTS ||
      (cap_ents > 0ULL && (u64)ents == 0ULL)) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 pos = brep_stepimp_check_framing(buf, len);
  if (pos == STEPIMP_ERR) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 count = 0ULL;
  u64 done = 0ULL;
  while (done == 0ULL) {
    pos = brep_stepimp_skip_ws(buf, len, pos);
    if (pos == STEPIMP_ERR || pos >= len) {
      return STEPIMP_ERR_SYNTAX;
    }
    if ((u64)buf[pos] == 35ULL) {
      u64 id_en = brep_stepimp_u64_end(buf, len, pos + 1ULL);
      if (id_en == STEPIMP_ERR) {
        return STEPIMP_ERR_SYNTAX;
      }
      u64 eid = brep_stepimp_u64_val(buf, pos + 1ULL, id_en);
      if (eid == 0ULL || eid > 0xFFFFFFFFULL) {
        return STEPIMP_ERR_SYNTAX;
      }
      pos = brep_stepimp_skip_ws(buf, len, id_en);
      pos = brep_stepimp_match_chunk(buf, len, pos, 61ULL, 1ULL);
      pos = brep_stepimp_skip_ws(buf, len, pos);
      if (pos == STEPIMP_ERR || pos >= len) {
        return STEPIMP_ERR_SYNTAX;
      }
      u64 kind = (u64)STEPIMP_K_OTHER;
      u64 p_off = pos;
      u64 p_en = STEPIMP_ERR;
      if ((u64)buf[pos] == 40ULL) {
        p_en = brep_stepimp_skip_parens(buf, len, pos);
        if (p_en == STEPIMP_ERR) {
          return STEPIMP_ERR_SYNTAX;
        }
        kind = brep_stepimp_classify_complex(buf, len, p_off, p_en);
        if (kind == (u64)STEPIMP_K_NONE) {
          return STEPIMP_ERR_SYNTAX;
        }
      } else {
        u64 kw_en = brep_stepimp_kw_end(buf, len, pos);
        if (kw_en == STEPIMP_ERR) {
          return STEPIMP_ERR_SYNTAX;
        }
        kind = brep_stepimp_classify_kw(buf, pos, kw_en - pos);
        p_off = brep_stepimp_skip_ws(buf, len, kw_en);
        if (p_off == STEPIMP_ERR) {
          return STEPIMP_ERR_SYNTAX;
        }
        p_en = brep_stepimp_skip_parens(buf, len, p_off);
        if (p_en == STEPIMP_ERR) {
          return STEPIMP_ERR_SYNTAX;
        }
      }
      pos = brep_stepimp_skip_ws(buf, len, p_en);
      pos = brep_stepimp_match_chunk(buf, len, pos, 59ULL, 1ULL);
      if (pos == STEPIMP_ERR) {
        return STEPIMP_ERR_SYNTAX;
      }
      if (count >= cap_ents) {
        return STEPIMP_ERR_CAPACITY;
      }
      u64 p_len = p_en - p_off;
      if (brep_stepimp_insert_ent(ents, count, eid, kind,
                                  (p_len << 32ULL) | p_off) != BREP_OK) {
        return STEPIMP_ERR_SYNTAX;
      }
      count = count + 1ULL;
    } else {
      done = 1ULL;
    }
  }
  pos = brep_stepimp_match_chunk(buf, len, pos, 0x003B434553444E45ULL, 7ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 0x2D4F53492D444E45ULL, 8ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 0x31322D3330333031ULL, 8ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 59ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos != len) {
    return STEPIMP_ERR_SYNTAX;
  }
  *out_count = count;
  return BREP_OK;
}

/* ============================================================================
 * Tier C: Geometric Entity Parsers (17..24)
 * ============================================================================ */

/* 17. Skip '(' + ws + string literal '...' + ws + ',' + ws. */
u64 brep_stepimp_skip_open_name(const u8 *buf, u64 len, u64 pos) {
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 40ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_skip_str(buf, len, pos);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  return brep_stepimp_skip_ws(buf, len, pos);
}

/* 18. Skip ws & parse '#id' (1 <= id <= 0xFFFFFFFF) -> (end_pos << 32) | id, or 0. */
u64 brep_stepimp_parse_ref(const u8 *buf, u64 len, u64 pos) {
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR || pos >= len || (u64)buf[pos] != 35ULL) {
    return 0ULL;
  }
  u64 en = brep_stepimp_u64_end(buf, len, pos + 1ULL);
  if (en == STEPIMP_ERR) {
    return 0ULL;
  }
  u64 id = brep_stepimp_u64_val(buf, pos + 1ULL, en);
  if (id == 0ULL || id > 0xFFFFFFFFULL) {
    return 0ULL;
  }
  return (en << 32ULL) | id;
}

/* 19. Skip ws & parse '.T.' or '.F.' -> (end_pos << 2) | (is_true ? 3 : 1), or 0. */
u64 brep_stepimp_parse_bool(const u8 *buf, u64 len, u64 pos) {
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR || pos > len || len - pos < 3ULL) {
    return 0ULL;
  }
  if ((u64)buf[pos] != 46ULL || (u64)buf[pos + 2ULL] != 46ULL) {
    return 0ULL;
  }
  u64 ch = (u64)buf[pos + 1ULL];
  if (ch == 84ULL) {
    return ((pos + 3ULL) << 2ULL) | 3ULL;
  }
  if (ch == 70ULL) {
    return ((pos + 3ULL) << 2ULL) | 1ULL;
  }
  return 0ULL;
}

/* 20. Locate '(' after B_SPLINE_CURVE (is_surf==0) or B_SPLINE_SURFACE (is_surf!=0)
 *     inside complex entity payload buf[st..en). Returns offset after '(' or STEPIMP_ERR. */
u64 brep_stepimp_find_complex_bspline(const u8 *buf, u64 len, u64 st, u64 en, u64 is_surf) {
  u64 pos = st + 1ULL;
  u64 lim = en - 1ULL;
  while (pos < lim) {
    pos = brep_stepimp_skip_ws(buf, len, pos);
    if (pos == STEPIMP_ERR || pos >= lim) {
      return STEPIMP_ERR;
    }
    u64 kw_en = brep_stepimp_kw_end(buf, len, pos);
    if (kw_en == STEPIMP_ERR || kw_en > lim) {
      return STEPIMP_ERR;
    }
    u64 kl = kw_en - pos;
    u64 ap = brep_stepimp_skip_ws(buf, len, kw_en);
    if (ap == STEPIMP_ERR || ap >= lim || (u64)buf[ap] != 40ULL) {
      return STEPIMP_ERR;
    }
    if (is_surf == 0ULL && kl == 14ULL &&
        brep_stepimp_pack_kw(buf, pos, kl, 0ULL) == 0x454E494C50535F42ULL &&
        brep_stepimp_pack_kw(buf, pos, kl, 1ULL) == 0x000045565255435FULL) {
      return ap + 1ULL;
    }
    if (is_surf != 0ULL && kl == 16ULL &&
        brep_stepimp_pack_kw(buf, pos, kl, 0ULL) == 0x454E494C50535F42ULL &&
        brep_stepimp_pack_kw(buf, pos, kl, 1ULL) == 0x454341465255535FULL) {
      return ap + 1ULL;
    }
    u64 ap_en = brep_stepimp_skip_parens(buf, len, ap);
    if (ap_en == STEPIMP_ERR || ap_en > lim) {
      return STEPIMP_ERR;
    }
    pos = ap_en;
  }
  return STEPIMP_ERR;
}

/* 21. [EXPORT 3] Parse CARTESIAN_POINT/DIRECTION payload '('',(x,y,z))' into S6 triple. */
u64 brep_stepimp_parse_point3(const u8 *buf, u64 len, u64 off, BrepStepImpVec3 *out) {
  if ((u64)buf == 0ULL || (u64)out == 0ULL || len > STEPIMP_MAX_LEN || off >= len) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 pos = brep_stepimp_skip_ws(buf, len, off);
  if (pos == STEPIMP_ERR || pos >= len) {
    return STEPIMP_ERR_SYNTAX;
  }
  if ((u64)buf[pos] != 40ULL) {
    pos = brep_stepimp_kw_end(buf, len, pos);
    if (pos == STEPIMP_ERR) {
      return STEPIMP_ERR_SYNTAX;
    }
  }
  pos = brep_stepimp_skip_open_name(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 40ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_parse_fixed_s6_into(buf, len, pos, &out->x_s6);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_parse_fixed_s6_into(buf, len, pos, &out->y_s6);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_parse_fixed_s6_into(buf, len, pos, &out->z_s6);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 41ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  pos = brep_stepimp_match_chunk(buf, len, pos, 41ULL, 1ULL);
  if (pos == STEPIMP_ERR) {
    return STEPIMP_ERR_SYNTAX;
  }
  return BREP_OK;
}

/* 22. [EXPORT 4] Resolve AXIS2_PLACEMENT_3D('',#loc,#axis,#ref) into 3D placement struct. */
u64 brep_stepimp_parse_ax2(const BrepStepImpIdx *idx, u64 entity_id, BrepStepImpAx2 *out) {
  if ((u64)idx == 0ULL || (u64)out == 0ULL || (u64)idx->buf == 0ULL ||
      (u64)idx->ents == 0ULL || idx->len > STEPIMP_MAX_LEN || idx->n_ents > STEPIMP_MAX_ENTS) {
    return STEPIMP_ERR_SYNTAX;
  }
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 ei = brep_stepimp_find_entity(ents, n_ents, entity_id);
  if (ei == STEPIMP_ERR || ents[ei].kind != STEPIMP_K_AXIS2_PLACEMENT_3D) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 pos = brep_stepimp_skip_open_name(buf, len, (u64)ents[ei].payload_off);
  u64 rf_loc = brep_stepimp_parse_ref(buf, len, pos);
  if (rf_loc == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  u64 loc_i = brep_stepimp_find_entity(ents, n_ents, rf_loc & 0xFFFFFFFFULL);
  if (loc_i == STEPIMP_ERR || ents[loc_i].kind != STEPIMP_K_CARTESIAN_POINT) {
    return STEPIMP_ERR_SYNTAX;
  }
  if (brep_stepimp_parse_point3(buf, len, (u64)ents[loc_i].payload_off, &out->orig) != BREP_OK) {
    return STEPIMP_ERR_SYNTAX;
  }
  out->ax.x_s6 = 0LL;
  out->ax.y_s6 = 0LL;
  out->ax.z_s6 = 1000000LL;
  out->ref_dir.x_s6 = 1000000LL;
  out->ref_dir.y_s6 = 0LL;
  out->ref_dir.z_s6 = 0LL;
  pos = brep_stepimp_skip_ws(buf, len, rf_loc >> 32ULL);
  if (pos == STEPIMP_ERR || pos >= len) { return STEPIMP_ERR_SYNTAX; }
  if ((u64)buf[pos] == 41ULL) {
    return BREP_OK;
  }
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR || pos >= len) { return STEPIMP_ERR_SYNTAX; }
  if ((u64)buf[pos] == 36ULL) {
    pos = pos + 1ULL;
  } else {
    u64 rf_ax = brep_stepimp_parse_ref(buf, len, pos);
    if (rf_ax == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 ax_i = brep_stepimp_find_entity(ents, n_ents, rf_ax & 0xFFFFFFFFULL);
    if (ax_i == STEPIMP_ERR || ents[ax_i].kind != STEPIMP_K_DIRECTION) {
      return STEPIMP_ERR_SYNTAX;
    }
    if (brep_stepimp_parse_point3(buf, len, (u64)ents[ax_i].payload_off, &out->ax) != BREP_OK) {
      return STEPIMP_ERR_SYNTAX;
    }
    pos = rf_ax >> 32ULL;
  }
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR || pos >= len) { return STEPIMP_ERR_SYNTAX; }
  if ((u64)buf[pos] == 41ULL) {
    return BREP_OK;
  }
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (pos == STEPIMP_ERR || pos >= len) { return STEPIMP_ERR_SYNTAX; }
  if ((u64)buf[pos] == 36ULL) {
    pos = pos + 1ULL;
  } else {
    u64 rf_r = brep_stepimp_parse_ref(buf, len, pos);
    if (rf_r == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 r_i = brep_stepimp_find_entity(ents, n_ents, rf_r & 0xFFFFFFFFULL);
    if (r_i == STEPIMP_ERR || ents[r_i].kind != STEPIMP_K_DIRECTION) {
      return STEPIMP_ERR_SYNTAX;
    }
    if (brep_stepimp_parse_point3(buf, len, (u64)ents[r_i].payload_off,
                                  &out->ref_dir) != BREP_OK) {
      return STEPIMP_ERR_SYNTAX;
    }
    pos = rf_r >> 32ULL;
  }
  pos = brep_stepimp_skip_ws(buf, len, pos);
  if (brep_stepimp_match_chunk(buf, len, pos, 41ULL, 1ULL) == STEPIMP_ERR) {
    return STEPIMP_ERR_SYNTAX;
  }
  return BREP_OK;
}

/* 23. [EXPORT 5] Resolve any analytic/B-spline/extrusion surface entity into BrepStepImpSurf. */
u64 brep_stepimp_parse_surface(const BrepStepImpIdx *idx, u64 entity_id, BrepStepImpSurf *out) {
  if ((u64)idx == 0ULL || (u64)out == 0ULL || (u64)idx->buf == 0ULL ||
      (u64)idx->ents == 0ULL || idx->len > STEPIMP_MAX_LEN || idx->n_ents > STEPIMP_MAX_ENTS) {
    return STEPIMP_ERR_SYNTAX;
  }
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 ei = brep_stepimp_find_entity(ents, idx->n_ents, entity_id);
  if (ei == STEPIMP_ERR) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 k = (u64)ents[ei].kind;
  u64 p_off = (u64)ents[ei].payload_off;
  u64 p_len = (u64)ents[ei].payload_len;
  out->kind = (u32)k;
  out->aux_u = 0u;
  out->aux_v = 0u;
  out->pad = 0u;
  out->ax2.orig.x_s6 = 0LL; out->ax2.orig.y_s6 = 0LL; out->ax2.orig.z_s6 = 0LL;
  out->ax2.ax.x_s6 = 0LL;   out->ax2.ax.y_s6 = 0LL;   out->ax2.ax.z_s6 = 0LL;
  out->ax2.ref_dir.x_s6 = 0LL; out->ax2.ref_dir.y_s6 = 0LL; out->ax2.ref_dir.z_s6 = 0LL;
  out->r1_s6 = 0LL;
  out->r2_s6 = 0LL;
  if (k == (u64)STEPIMP_K_PLANE || k == (u64)STEPIMP_K_CYLINDRICAL_SURFACE ||
      k == (u64)STEPIMP_K_CONICAL_SURFACE || k == (u64)STEPIMP_K_SPHERICAL_SURFACE ||
      k == (u64)STEPIMP_K_TOROIDAL_SURFACE) {
    u64 pos = brep_stepimp_skip_open_name(buf, len, p_off);
    u64 rf = brep_stepimp_parse_ref(buf, len, pos);
    if (rf == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    if (brep_stepimp_parse_ax2(idx, rf & 0xFFFFFFFFULL, &out->ax2) != BREP_OK) {
      return STEPIMP_ERR_SYNTAX;
    }
    pos = brep_stepimp_skip_ws(buf, len, rf >> 32ULL);
    if (k == (u64)STEPIMP_K_PLANE) {
      if (brep_stepimp_match_chunk(buf, len, pos, 41ULL, 1ULL) == STEPIMP_ERR) {
        return STEPIMP_ERR_SYNTAX;
      }
      return BREP_OK;
    }
    pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
    pos = brep_stepimp_skip_ws(buf, len, pos);
    if (pos == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    pos = brep_stepimp_parse_fixed_s6_into(buf, len, pos, &out->r1_s6);
    pos = brep_stepimp_skip_ws(buf, len, pos);
    if (k == (u64)STEPIMP_K_CONICAL_SURFACE || k == (u64)STEPIMP_K_TOROIDAL_SURFACE) {
      pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
      pos = brep_stepimp_skip_ws(buf, len, pos);
      if (pos == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
      pos = brep_stepimp_parse_fixed_s6_into(buf, len, pos, &out->r2_s6);
      pos = brep_stepimp_skip_ws(buf, len, pos);
    }
    if (brep_stepimp_match_chunk(buf, len, pos, 41ULL, 1ULL) == STEPIMP_ERR) {
      return STEPIMP_ERR_SYNTAX;
    }
    return BREP_OK;
  }
  if (k == (u64)STEPIMP_K_BSPLINE_SURFACE) {
    u64 pos = brep_stepimp_skip_open_name(buf, len, p_off);
    if (pos == STEPIMP_ERR && p_off <= len && p_len <= len - p_off && p_len >= 2ULL) {
      pos = brep_stepimp_find_complex_bspline(buf, len, p_off, p_off + p_len, 1ULL);
    }
    pos = brep_stepimp_skip_ws(buf, len, pos);
    u64 u_en = brep_stepimp_u64_end(buf, len, pos);
    if (u_en == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    u64 ud = brep_stepimp_u64_val(buf, pos, u_en);
    pos = brep_stepimp_skip_ws(buf, len, u_en);
    pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
    pos = brep_stepimp_skip_ws(buf, len, pos);
    u64 v_en = brep_stepimp_u64_end(buf, len, pos);
    if (v_en == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    u64 vd = brep_stepimp_u64_val(buf, pos, v_en);
    out->aux_u = (u32)ud;
    out->aux_v = (u32)vd;
    return BREP_OK;
  }
  if (k == (u64)STEPIMP_K_SURFACE_OTHER) {
    u64 pos = brep_stepimp_skip_open_name(buf, len, p_off);
    u64 rf1 = brep_stepimp_parse_ref(buf, len, pos);
    if (rf1 == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    pos = brep_stepimp_skip_ws(buf, len, rf1 >> 32ULL);
    pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
    u64 rf2 = brep_stepimp_parse_ref(buf, len, pos);
    if (rf2 == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    out->aux_u = (u32)(rf1 & 0xFFFFFFFFULL);
    out->aux_v = (u32)(rf2 & 0xFFFFFFFFULL);
    return BREP_OK;
  }
  return STEPIMP_ERR_SYNTAX;
}

/* 24a. Populate curve geometry fields of BrepStepImpEdge from entity index gi. */
u64 brep_stepimp_parse_edge_geom(const BrepStepImpIdx *idx, u64 gi, BrepStepImpEdge *out) {
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 gk = (u64)ents[gi].kind;
  u64 gp = (u64)ents[gi].payload_off;
  u64 gl = (u64)ents[gi].payload_len;
  out->curve_kind = (u32)gk;
  if (gk == (u64)STEPIMP_K_LINE) {
    u64 lp = brep_stepimp_skip_open_name(buf, len, gp);
    u64 rf_pt = brep_stepimp_parse_ref(buf, len, lp);
    if (rf_pt == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    lp = brep_stepimp_skip_ws(buf, len, rf_pt >> 32ULL);
    lp = brep_stepimp_match_chunk(buf, len, lp, 44ULL, 1ULL);
    u64 rf_vec = brep_stepimp_parse_ref(buf, len, lp);
    if (rf_vec == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 pt_i = brep_stepimp_find_entity(ents, n_ents, rf_pt & 0xFFFFFFFFULL);
    u64 vec_i = brep_stepimp_find_entity(ents, n_ents, rf_vec & 0xFFFFFFFFULL);
    if (pt_i == STEPIMP_ERR || vec_i == STEPIMP_ERR ||
        ents[pt_i].kind != STEPIMP_K_CARTESIAN_POINT ||
        ents[vec_i].kind != STEPIMP_K_VECTOR) {
      return STEPIMP_ERR_SYNTAX;
    }
    if (brep_stepimp_parse_point3(buf, len, (u64)ents[pt_i].payload_off,
                                  &out->ax2.orig) != BREP_OK) {
      return STEPIMP_ERR_SYNTAX;
    }
    u64 vp = brep_stepimp_skip_open_name(buf, len, (u64)ents[vec_i].payload_off);
    u64 rf_dir = brep_stepimp_parse_ref(buf, len, vp);
    if (rf_dir == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 dir_i = brep_stepimp_find_entity(ents, n_ents, rf_dir & 0xFFFFFFFFULL);
    if (dir_i == STEPIMP_ERR || ents[dir_i].kind != STEPIMP_K_DIRECTION) {
      return STEPIMP_ERR_SYNTAX;
    }
    if (brep_stepimp_parse_point3(buf, len, (u64)ents[dir_i].payload_off,
                                  &out->ax2.ax) != BREP_OK) {
      return STEPIMP_ERR_SYNTAX;
    }
    vp = brep_stepimp_skip_ws(buf, len, rf_dir >> 32ULL);
    vp = brep_stepimp_match_chunk(buf, len, vp, 44ULL, 1ULL);
    vp = brep_stepimp_skip_ws(buf, len, vp);
    if (vp == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    vp = brep_stepimp_parse_fixed_s6_into(buf, len, vp, &out->r1_s6);
    if (vp == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    return BREP_OK;
  }
  if (gk == (u64)STEPIMP_K_CIRCLE || gk == (u64)STEPIMP_K_ELLIPSE) {
    u64 cp = brep_stepimp_skip_open_name(buf, len, gp);
    u64 rf_ax = brep_stepimp_parse_ref(buf, len, cp);
    if (rf_ax == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    if (brep_stepimp_parse_ax2(idx, rf_ax & 0xFFFFFFFFULL, &out->ax2) != BREP_OK) {
      return STEPIMP_ERR_SYNTAX;
    }
    cp = brep_stepimp_skip_ws(buf, len, rf_ax >> 32ULL);
    cp = brep_stepimp_match_chunk(buf, len, cp, 44ULL, 1ULL);
    cp = brep_stepimp_skip_ws(buf, len, cp);
    if (cp == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    cp = brep_stepimp_parse_fixed_s6_into(buf, len, cp, &out->r1_s6);
    cp = brep_stepimp_skip_ws(buf, len, cp);
    if (gk == (u64)STEPIMP_K_ELLIPSE) {
      cp = brep_stepimp_match_chunk(buf, len, cp, 44ULL, 1ULL);
      cp = brep_stepimp_skip_ws(buf, len, cp);
      if (cp == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
      cp = brep_stepimp_parse_fixed_s6_into(buf, len, cp, &out->r2_s6);
      cp = brep_stepimp_skip_ws(buf, len, cp);
    }
    if (brep_stepimp_match_chunk(buf, len, cp, 41ULL, 1ULL) == STEPIMP_ERR) {
      return STEPIMP_ERR_SYNTAX;
    }
    return BREP_OK;
  }
  if (gk == (u64)STEPIMP_K_BSPLINE_CURVE) {
    u64 bp = brep_stepimp_skip_open_name(buf, len, gp);
    if (bp == STEPIMP_ERR && gp <= len && gl <= len - gp && gl >= 2ULL) {
      bp = brep_stepimp_find_complex_bspline(buf, len, gp, gp + gl, 0ULL);
    }
    bp = brep_stepimp_skip_ws(buf, len, bp);
    u64 d_en = brep_stepimp_u64_end(buf, len, bp);
    if (d_en == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    out->bs_deg = (u32)brep_stepimp_u64_val(buf, bp, d_en);
    return BREP_OK;
  }
  return STEPIMP_ERR_SYNTAX;
}

/* 24. [EXPORT 6] Resolve EDGE_CURVE('',#v0,#v1,#geom,.T./.F.) unwrapping SURFACE_CURVE. */
u64 brep_stepimp_parse_edge_curve(const BrepStepImpIdx *idx, u64 entity_id,
                                  BrepStepImpEdge *out) {
  if ((u64)idx == 0ULL || (u64)out == 0ULL || (u64)idx->buf == 0ULL ||
      (u64)idx->ents == 0ULL || idx->len > STEPIMP_MAX_LEN || idx->n_ents > STEPIMP_MAX_ENTS) {
    return STEPIMP_ERR_SYNTAX;
  }
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 ei = brep_stepimp_find_entity(ents, n_ents, entity_id);
  if (ei == STEPIMP_ERR || ents[ei].kind != STEPIMP_K_EDGE_CURVE) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 pos = brep_stepimp_skip_open_name(buf, len, (u64)ents[ei].payload_off);
  u64 rf_v0 = brep_stepimp_parse_ref(buf, len, pos);
  if (rf_v0 == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_skip_ws(buf, len, rf_v0 >> 32ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  u64 rf_v1 = brep_stepimp_parse_ref(buf, len, pos);
  if (rf_v1 == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_skip_ws(buf, len, rf_v1 >> 32ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  u64 rf_g = brep_stepimp_parse_ref(buf, len, pos);
  if (rf_g == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_skip_ws(buf, len, rf_g >> 32ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  u64 bi = brep_stepimp_parse_bool(buf, len, pos);
  if (bi == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_skip_ws(buf, len, bi >> 2ULL);
  if (brep_stepimp_match_chunk(buf, len, pos, 41ULL, 1ULL) == STEPIMP_ERR) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 v0_id = rf_v0 & 0xFFFFFFFFULL;
  u64 v1_id = rf_v1 & 0xFFFFFFFFULL;
  u64 v0_i = brep_stepimp_find_entity(ents, n_ents, v0_id);
  u64 v1_i = brep_stepimp_find_entity(ents, n_ents, v1_id);
  if (v0_i == STEPIMP_ERR || v1_i == STEPIMP_ERR ||
      ents[v0_i].kind != STEPIMP_K_VERTEX_POINT || ents[v1_i].kind != STEPIMP_K_VERTEX_POINT) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 cp0_rf = brep_stepimp_parse_ref(buf, len,
      brep_stepimp_skip_open_name(buf, len, (u64)ents[v0_i].payload_off));
  u64 cp1_rf = brep_stepimp_parse_ref(buf, len,
      brep_stepimp_skip_open_name(buf, len, (u64)ents[v1_i].payload_off));
  if (cp0_rf == 0ULL || cp1_rf == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  u64 cp0_i = brep_stepimp_find_entity(ents, n_ents, cp0_rf & 0xFFFFFFFFULL);
  u64 cp1_i = brep_stepimp_find_entity(ents, n_ents, cp1_rf & 0xFFFFFFFFULL);
  if (cp0_i == STEPIMP_ERR || cp1_i == STEPIMP_ERR ||
      ents[cp0_i].kind != STEPIMP_K_CARTESIAN_POINT ||
      ents[cp1_i].kind != STEPIMP_K_CARTESIAN_POINT) {
    return STEPIMP_ERR_SYNTAX;
  }
  if (brep_stepimp_parse_point3(buf, len, (u64)ents[cp0_i].payload_off, &out->v0) != BREP_OK ||
      brep_stepimp_parse_point3(buf, len, (u64)ents[cp1_i].payload_off, &out->v1) != BREP_OK) {
    return STEPIMP_ERR_SYNTAX;
  }
  out->entity_id = (u32)entity_id;
  out->same_sense = (u32)((bi >> 1ULL) & 1ULL);
  out->bs_deg = 0u;
  out->ax2.orig.x_s6 = 0LL; out->ax2.orig.y_s6 = 0LL; out->ax2.orig.z_s6 = 0LL;
  out->ax2.ax.x_s6 = 0LL;   out->ax2.ax.y_s6 = 0LL;   out->ax2.ax.z_s6 = 0LL;
  out->ax2.ref_dir.x_s6 = 0LL; out->ax2.ref_dir.y_s6 = 0LL; out->ax2.ref_dir.z_s6 = 0LL;
  out->r1_s6 = 0LL;
  out->r2_s6 = 0LL;
  out->v0_id = (u32)v0_id;
  out->v1_id = (u32)v1_id;
  u64 gi = brep_stepimp_find_entity(ents, n_ents, rf_g & 0xFFFFFFFFULL);
  if (gi == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  if (ents[gi].kind == STEPIMP_K_SURFACE_CURVE) {
    u64 sc_rf = brep_stepimp_parse_ref(buf, len,
        brep_stepimp_skip_open_name(buf, len, (u64)ents[gi].payload_off));
    if (sc_rf == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    gi = brep_stepimp_find_entity(ents, n_ents, sc_rf & 0xFFFFFFFFULL);
    if (gi == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  }
  return brep_stepimp_parse_edge_geom(idx, gi, out);
}

/* ============================================================================
 * Tier D: Scene Topology & Assembly Extractor (25..27)
 * ============================================================================ */

/* 25a. Extract all ORIENTED_EDGEs inside EDGE_LOOP at index lp_i into out->edges. */
u64 brep_stepimp_extract_loop_edges(const BrepStepImpIdx *idx, u64 lp_i,
                                    BrepStepImpSceneOut *out) {
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 el_p = brep_stepimp_skip_open_name(buf, len, (u64)ents[lp_i].payload_off);
  el_p = brep_stepimp_match_chunk(buf, len, el_p, 40ULL, 1ULL);
  if (el_p == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  u64 e_done = 0ULL;
  while (e_done == 0ULL) {
    u64 rf_oe = brep_stepimp_parse_ref(buf, len, el_p);
    if (rf_oe == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 oe_i = brep_stepimp_find_entity(ents, n_ents, rf_oe & 0xFFFFFFFFULL);
    if (oe_i == STEPIMP_ERR || ents[oe_i].kind != STEPIMP_K_ORIENTED_EDGE) {
      return STEPIMP_ERR_SYNTAX;
    }
    u64 oep = brep_stepimp_skip_open_name(buf, len, (u64)ents[oe_i].payload_off);
    oep = brep_stepimp_match_chunk(buf, len, oep, 42ULL, 1ULL);
    oep = brep_stepimp_skip_ws(buf, len, oep);
    oep = brep_stepimp_match_chunk(buf, len, oep, 44ULL, 1ULL);
    oep = brep_stepimp_skip_ws(buf, len, oep);
    oep = brep_stepimp_match_chunk(buf, len, oep, 42ULL, 1ULL);
    oep = brep_stepimp_skip_ws(buf, len, oep);
    oep = brep_stepimp_match_chunk(buf, len, oep, 44ULL, 1ULL);
    u64 rf_ec = brep_stepimp_parse_ref(buf, len, oep);
    if (rf_ec == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    oep = brep_stepimp_skip_ws(buf, len, rf_ec >> 32ULL);
    oep = brep_stepimp_match_chunk(buf, len, oep, 44ULL, 1ULL);
    u64 oeb = brep_stepimp_parse_bool(buf, len, oep);
    if (oeb == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 ne = out->n_edges;
    if (ne >= out->cap_edges) {
      return STEPIMP_ERR_CAPACITY;
    }
    BrepStepImpEdge *edges = out->edges;
    if (brep_stepimp_parse_edge_curve(idx, rf_ec & 0xFFFFFFFFULL,
                                      &edges[ne]) != BREP_OK) {
      return STEPIMP_ERR_SYNTAX;
    }
    if (((oeb >> 1ULL) & 1ULL) == 0ULL) {
      edges[ne].same_sense = 1u - edges[ne].same_sense;
    }
    out->n_edges = ne + 1ULL;
    el_p = brep_stepimp_skip_ws(buf, len, rf_oe >> 32ULL);
    if (el_p == STEPIMP_ERR || el_p >= len) { return STEPIMP_ERR_SYNTAX; }
    if ((u64)buf[el_p] == 44ULL) {
      el_p = el_p + 1ULL;
    } else if ((u64)buf[el_p] == 41ULL) {
      e_done = 1ULL;
    } else {
      return STEPIMP_ERR_SYNTAX;
    }
  }
  return BREP_OK;
}

/* 25. Extract one ADVANCED_FACE -> surface + bounds -> EDGE_LOOP -> ORIENTED_EDGE -> EC. */
u64 brep_stepimp_extract_face(const BrepStepImpIdx *idx, u64 af_id, u64 shell_idx,
                              BrepStepImpSceneOut *out) {
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 af_i = brep_stepimp_find_entity(ents, n_ents, af_id);
  if (af_i == STEPIMP_ERR || ents[af_i].kind != STEPIMP_K_ADVANCED_FACE) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 nf = out->n_faces;
  if (nf >= out->cap_faces) {
    return STEPIMP_ERR_CAPACITY;
  }
  u64 pos = brep_stepimp_skip_open_name(buf, len, (u64)ents[af_i].payload_off);
  if (pos == STEPIMP_ERR || pos >= len || (u64)buf[pos] != 40ULL) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 bnd_open = pos;
  u64 bnd_end = brep_stepimp_skip_parens(buf, len, bnd_open);
  if (bnd_end == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_skip_ws(buf, len, bnd_end);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  u64 rf_surf = brep_stepimp_parse_ref(buf, len, pos);
  if (rf_surf == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_skip_ws(buf, len, rf_surf >> 32ULL);
  pos = brep_stepimp_match_chunk(buf, len, pos, 44ULL, 1ULL);
  u64 bi = brep_stepimp_parse_bool(buf, len, pos);
  if (bi == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  pos = brep_stepimp_skip_ws(buf, len, bi >> 2ULL);
  if (brep_stepimp_match_chunk(buf, len, pos, 41ULL, 1ULL) == STEPIMP_ERR) {
    return STEPIMP_ERR_SYNTAX;
  }
  BrepStepImpFace *faces = out->faces;
  if (brep_stepimp_parse_surface(idx, rf_surf & 0xFFFFFFFFULL, &faces[nf].surf) != BREP_OK) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 edge_start = out->n_edges;
  u64 n_bounds = 0ULL;
  u64 bp = bnd_open + 1ULL;
  u64 b_done = 0ULL;
  while (b_done == 0ULL) {
    u64 rf_b = brep_stepimp_parse_ref(buf, len, bp);
    if (rf_b == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 bi_ent = brep_stepimp_find_entity(ents, n_ents, rf_b & 0xFFFFFFFFULL);
    if (bi_ent == STEPIMP_ERR ||
        (ents[bi_ent].kind != STEPIMP_K_FACE_OUTER_BOUND &&
         ents[bi_ent].kind != STEPIMP_K_FACE_BOUND)) {
      return STEPIMP_ERR_SYNTAX;
    }
    n_bounds = n_bounds + 1ULL;
    u64 fb_p = brep_stepimp_skip_open_name(buf, len, (u64)ents[bi_ent].payload_off);
    u64 rf_lp = brep_stepimp_parse_ref(buf, len, fb_p);
    if (rf_lp == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 lp_i = brep_stepimp_find_entity(ents, n_ents, rf_lp & 0xFFFFFFFFULL);
    if (lp_i == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    if (ents[lp_i].kind == STEPIMP_K_EDGE_LOOP) {
      u64 rc_lp = brep_stepimp_extract_loop_edges(idx, lp_i, out);
      if (rc_lp != BREP_OK) { return rc_lp; }
    }
    bp = brep_stepimp_skip_ws(buf, len, rf_b >> 32ULL);
    if (bp == STEPIMP_ERR || bp >= len) { return STEPIMP_ERR_SYNTAX; }
    if ((u64)buf[bp] == 44ULL) {
      bp = bp + 1ULL;
    } else if ((u64)buf[bp] == 41ULL) {
      b_done = 1ULL;
    } else {
      return STEPIMP_ERR_SYNTAX;
    }
  }
  faces[nf].entity_id = (u32)af_id;
  faces[nf].shell_idx = (u32)shell_idx;
  faces[nf].same_sense = (u32)((bi >> 1ULL) & 1ULL);
  faces[nf].n_bounds = (u32)n_bounds;
  faces[nf].n_edges = (u32)(out->n_edges - edge_start);
  faces[nf].edge_start = (u32)edge_start;
  out->n_faces = nf + 1ULL;
  return BREP_OK;
}

/* 26. Extract one CLOSED_SHELL or OPEN_SHELL (flags_vo = (is_void << 1) | orient). */
u64 brep_stepimp_extract_shell(const BrepStepImpIdx *idx, u64 cs_id, u64 solid_idx,
                               u64 flags_vo, BrepStepImpSceneOut *out) {
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 cs_i = brep_stepimp_find_entity(ents, idx->n_ents, cs_id);
  if (cs_i == STEPIMP_ERR ||
      (ents[cs_i].kind != STEPIMP_K_CLOSED_SHELL &&
       ents[cs_i].kind != STEPIMP_K_OPEN_SHELL)) {
    return STEPIMP_ERR_SYNTAX;
  }
  u64 nsh = out->n_shells;
  if (nsh >= out->cap_shells) {
    return STEPIMP_ERR_CAPACITY;
  }
  u64 face_start = out->n_faces;
  u64 pos = brep_stepimp_skip_open_name(buf, len, (u64)ents[cs_i].payload_off);
  pos = brep_stepimp_match_chunk(buf, len, pos, 40ULL, 1ULL);
  if (pos == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
  u64 done = 0ULL;
  while (done == 0ULL) {
    u64 rf_af = brep_stepimp_parse_ref(buf, len, pos);
    if (rf_af == 0ULL) { return STEPIMP_ERR_SYNTAX; }
    u64 rc = brep_stepimp_extract_face(idx, rf_af & 0xFFFFFFFFULL, nsh, out);
    if (rc != BREP_OK) {
      return rc;
    }
    pos = brep_stepimp_skip_ws(buf, len, rf_af >> 32ULL);
    if (pos == STEPIMP_ERR || pos >= len) { return STEPIMP_ERR_SYNTAX; }
    if ((u64)buf[pos] == 44ULL) {
      pos = pos + 1ULL;
    } else if ((u64)buf[pos] == 41ULL) {
      done = 1ULL;
    } else {
      return STEPIMP_ERR_SYNTAX;
    }
  }
  BrepStepImpShell *shells = out->shells;
  shells[nsh].entity_id = (u32)cs_id;
  shells[nsh].solid_idx = (u32)solid_idx;
  shells[nsh].is_void = (u32)((flags_vo >> 1ULL) & 1ULL);
  shells[nsh].orient = (u32)(flags_vo & 1ULL);
  shells[nsh].face_start = (u32)face_start;
  shells[nsh].face_cnt = (u32)(out->n_faces - face_start);
  out->n_shells = nsh + 1ULL;
  return BREP_OK;
}

/* 27a. Extract one VERTEX_POINT into out->verts. */
u64 brep_stepimp_extract_vert(const BrepStepImpIdx *idx, u64 eid, u64 poff,
                              BrepStepImpSceneOut *out) {
  u64 nv = out->n_verts;
  if (nv >= out->cap_verts) { return STEPIMP_ERR_CAPACITY; }
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 rf_cp = brep_stepimp_parse_ref(buf, len,
      brep_stepimp_skip_open_name(buf, len, poff));
  if (rf_cp == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  u64 cp_id = rf_cp & 0xFFFFFFFFULL;
  u64 cp_i = brep_stepimp_find_entity(ents, n_ents, cp_id);
  if (cp_i == STEPIMP_ERR || ents[cp_i].kind != STEPIMP_K_CARTESIAN_POINT) {
    return STEPIMP_ERR_SYNTAX;
  }
  BrepStepImpVert *verts = out->verts;
  if (brep_stepimp_parse_point3(buf, len, (u64)ents[cp_i].payload_off,
                                &verts[nv].pt) != BREP_OK) {
    return STEPIMP_ERR_SYNTAX;
  }
  verts[nv].entity_id = (u32)eid;
  verts[nv].cp_id = (u32)cp_id;
  out->n_verts = nv + 1ULL;
  return BREP_OK;
}

/* 27b. Extract one MANIFOLD_SOLID_BREP or BREP_WITH_VOIDS into out->solids + shells. */
u64 brep_stepimp_extract_solid(const BrepStepImpIdx *idx, u64 eid, u64 k, u64 poff,
                               BrepStepImpSceneOut *out) {
  u64 nsol = out->n_solids;
  if (nsol >= out->cap_solids) { return STEPIMP_ERR_CAPACITY; }
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 sh_start = out->n_shells;
  u64 sp = brep_stepimp_skip_open_name(buf, len, poff);
  u64 rf_outer = brep_stepimp_parse_ref(buf, len, sp);
  if (rf_outer == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  u64 rc_o = brep_stepimp_extract_shell(idx, rf_outer & 0xFFFFFFFFULL, nsol, 1ULL, out);
  if (rc_o != BREP_OK) { return rc_o; }
  if (k == (u64)STEPIMP_K_BREP_WITH_VOIDS) {
    sp = brep_stepimp_skip_ws(buf, len, rf_outer >> 32ULL);
    sp = brep_stepimp_match_chunk(buf, len, sp, 44ULL, 1ULL);
    sp = brep_stepimp_skip_ws(buf, len, sp);
    sp = brep_stepimp_match_chunk(buf, len, sp, 40ULL, 1ULL);
    if (sp == STEPIMP_ERR) { return STEPIMP_ERR_SYNTAX; }
    u64 v_done = 0ULL;
    while (v_done == 0ULL) {
      u64 rf_ocs = brep_stepimp_parse_ref(buf, len, sp);
      if (rf_ocs == 0ULL) { return STEPIMP_ERR_SYNTAX; }
      u64 ocs_i = brep_stepimp_find_entity(ents, n_ents, rf_ocs & 0xFFFFFFFFULL);
      if (ocs_i == STEPIMP_ERR || ents[ocs_i].kind != STEPIMP_K_ORIENTED_CLOSED_SHELL) {
        return STEPIMP_ERR_SYNTAX;
      }
      u64 op = brep_stepimp_skip_open_name(buf, len, (u64)ents[ocs_i].payload_off);
      op = brep_stepimp_match_chunk(buf, len, op, 42ULL, 1ULL);
      op = brep_stepimp_skip_ws(buf, len, op);
      op = brep_stepimp_match_chunk(buf, len, op, 44ULL, 1ULL);
      u64 rf_vcs = brep_stepimp_parse_ref(buf, len, op);
      if (rf_vcs == 0ULL) { return STEPIMP_ERR_SYNTAX; }
      op = brep_stepimp_skip_ws(buf, len, rf_vcs >> 32ULL);
      op = brep_stepimp_match_chunk(buf, len, op, 44ULL, 1ULL);
      u64 ob = brep_stepimp_parse_bool(buf, len, op);
      if (ob == 0ULL) { return STEPIMP_ERR_SYNTAX; }
      u64 fvo = 2ULL | ((ob >> 1ULL) & 1ULL);
      u64 rc_v = brep_stepimp_extract_shell(idx, rf_vcs & 0xFFFFFFFFULL, nsol, fvo, out);
      if (rc_v != BREP_OK) { return rc_v; }
      sp = brep_stepimp_skip_ws(buf, len, rf_ocs >> 32ULL);
      if (sp == STEPIMP_ERR || sp >= len) { return STEPIMP_ERR_SYNTAX; }
      if ((u64)buf[sp] == 44ULL) {
        sp = sp + 1ULL;
      } else if ((u64)buf[sp] == 41ULL) {
        v_done = 1ULL;
      } else {
        return STEPIMP_ERR_SYNTAX;
      }
    }
  }
  BrepStepImpSolid *solids = out->solids;
  solids[nsol].entity_id = (u32)eid;
  solids[nsol].is_voids = (u32)(k == (u64)STEPIMP_K_BREP_WITH_VOIDS ? 1ULL : 0ULL);
  solids[nsol].shell_start = (u32)sh_start;
  solids[nsol].shell_cnt = (u32)(out->n_shells - sh_start);
  out->n_solids = nsol + 1ULL;
  return BREP_OK;
}

/* 27c. Extract one ITEM_DEFINED_TRANSFORMATION into out->xforms. */
u64 brep_stepimp_extract_xform(const BrepStepImpIdx *idx, u64 eid, u64 poff,
                               BrepStepImpSceneOut *out) {
  u64 nx = out->n_xforms;
  if (nx >= out->cap_xforms) { return STEPIMP_ERR_CAPACITY; }
  const u8 *buf = idx->buf;
  u64 len = idx->len;
  u64 xp = brep_stepimp_skip_open_name(buf, len, poff);
  xp = brep_stepimp_skip_str(buf, len, xp);
  xp = brep_stepimp_skip_ws(buf, len, xp);
  xp = brep_stepimp_match_chunk(buf, len, xp, 44ULL, 1ULL);
  u64 rf_from = brep_stepimp_parse_ref(buf, len, xp);
  if (rf_from == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  xp = brep_stepimp_skip_ws(buf, len, rf_from >> 32ULL);
  xp = brep_stepimp_match_chunk(buf, len, xp, 44ULL, 1ULL);
  u64 rf_to = brep_stepimp_parse_ref(buf, len, xp);
  if (rf_to == 0ULL) { return STEPIMP_ERR_SYNTAX; }
  u64 from_id = rf_from & 0xFFFFFFFFULL;
  u64 to_id = rf_to & 0xFFFFFFFFULL;
  BrepStepImpXform *xforms = out->xforms;
  if (brep_stepimp_parse_ax2(idx, from_id, &xforms[nx].from_ax2) != BREP_OK ||
      brep_stepimp_parse_ax2(idx, to_id, &xforms[nx].to_ax2) != BREP_OK) {
    return STEPIMP_ERR_SYNTAX;
  }
  xforms[nx].entity_id = (u32)eid;
  xforms[nx].from_id = (u32)from_id;
  xforms[nx].to_id = (u32)to_id;
  xforms[nx].pad = 0u;
  out->n_xforms = nx + 1ULL;
  return BREP_OK;
}

/* 27. [EXPORT 7] Top-level verified STEP scene extractor over an indexed STEP file. */
u64 brep_stepimp_extract_scene(const BrepStepImpIdx *idx, BrepStepImpSceneOut *out) {
  if ((u64)idx == 0ULL || (u64)out == 0ULL || (u64)idx->buf == 0ULL ||
      (u64)idx->ents == 0ULL || idx->len > STEPIMP_MAX_LEN || idx->n_ents > STEPIMP_MAX_ENTS) {
    return STEPIMP_ERR_SYNTAX;
  }
  if (out->cap_verts > STEPIMP_MAX_OUT || out->cap_edges > STEPIMP_MAX_OUT ||
      out->cap_faces > STEPIMP_MAX_OUT || out->cap_shells > STEPIMP_MAX_OUT ||
      out->cap_solids > STEPIMP_MAX_OUT || out->cap_xforms > STEPIMP_MAX_OUT) {
    return STEPIMP_ERR_SYNTAX;
  }
  if ((out->cap_verts > 0ULL && (u64)out->verts == 0ULL) ||
      (out->cap_edges > 0ULL && (u64)out->edges == 0ULL) ||
      (out->cap_faces > 0ULL && (u64)out->faces == 0ULL) ||
      (out->cap_shells > 0ULL && (u64)out->shells == 0ULL) ||
      (out->cap_solids > 0ULL && (u64)out->solids == 0ULL) ||
      (out->cap_xforms > 0ULL && (u64)out->xforms == 0ULL)) {
    return STEPIMP_ERR_SYNTAX;
  }
  out->n_verts = 0ULL;
  out->n_edges = 0ULL;
  out->n_faces = 0ULL;
  out->n_shells = 0ULL;
  out->n_solids = 0ULL;
  out->n_xforms = 0ULL;
  const BrepStepImpEnt *ents = idx->ents;
  u64 n_ents = idx->n_ents;
  u64 i = 0ULL;
  while (i < n_ents) {
    u64 k = (u64)ents[i].kind;
    u64 eid = (u64)ents[i].entity_id;
    u64 poff = (u64)ents[i].payload_off;
    if (k == (u64)STEPIMP_K_VERTEX_POINT) {
      u64 rc_v = brep_stepimp_extract_vert(idx, eid, poff, out);
      if (rc_v != BREP_OK) { return rc_v; }
    } else if (k == (u64)STEPIMP_K_MANIFOLD_SOLID_BREP || k == (u64)STEPIMP_K_BREP_WITH_VOIDS) {
      u64 rc_s = brep_stepimp_extract_solid(idx, eid, k, poff, out);
      if (rc_s != BREP_OK) { return rc_s; }
    } else if (k == (u64)STEPIMP_K_OPEN_SHELL) {
      u64 rc_os = brep_stepimp_extract_shell(idx, eid, (u64)STEPIMP_NONE_IDX, 1ULL, out);
      if (rc_os != BREP_OK) { return rc_os; }
    } else if (k == (u64)STEPIMP_K_ITEM_DEFINED_XFORM) {
      u64 rc_x = brep_stepimp_extract_xform(idx, eid, poff, out);
      if (rc_x != BREP_OK) { return rc_x; }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}
"

def brepStepImportMod : Module :=
  { fns := brepStepImport_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.StepImport
