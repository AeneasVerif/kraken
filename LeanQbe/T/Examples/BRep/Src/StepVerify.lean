/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Verified Pure-GPR Extended C0 `.step`-on-Disk Validator (`BRep/Src/StepVerify.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero float IR ops, zero `rodata`,
zero `externs`, zero `exits`, zero `malloc`, zero `&local`, zero recursion, `<= 5` GPR args/fn
ISO 10303-21 / Part 42 / AIC 511 / AIC 514 (AP214 Ed.3 + AP242) `.step`-on-disk validator:
* Part 21 envelope (`ISO-10303-21;` / `HEADER;` / `DATA;` / `ENDSEC;` / `END-ISO-10303-21;`)
  + mandatory `FILE_DESCRIPTION` / `FILE_NAME` / `FILE_SCHEMA` (AP214 Ed.3 / AP242).
* Entity ID integrity (`#id >= 1`, no duplicate `#id`, no dangling `#ref` anywhere in `DATA`).
* Strict ASCII alphabetical complex-entity keyword ordering + positive NURBS weights (`w > 0`).
* AIC 514 `WR1–WR6` (including `WR5`: void `ORIENTED_CLOSED_SHELL` MUST have `.F.`, never `.T.`).
* AIC 511 `WR1–WR10` (valid surfaces, `<= 1` `FACE_OUTER_BOUND`, `EDGE_LOOP`/`VERTEX_LOOP`,
  3D `VERTEX_POINT`, positive radii, `CONICAL_SURFACE` `0 < semi_angle < pi/2`, `POLYLINE >= 3`).
* Exact `VERTEX_POINT` `:=:` `EDGE_LOOP` head-to-tail closure + closed-shell degree-2
  opposite-sense twin pairing (`0` naked edges in the literal `.step` bytes on disk).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.StepVerify

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_step_verify_types.h" "
#ifndef LEANQBE_BREP_STEP_VERIFY_TYPES_H
#define LEANQBE_BREP_STEP_VERIFY_TYPES_H

#include \"brep_types.h\"

#define BREP_STEPV_ERR       0xFFFFFFFFFFFFFFFFULL
#define BREP_STEPV_MAX_LEN   0x04000000ULL
#define BREP_STEPV_MAX_SLOTS 0x00100000ULL

/* Entity kind tags stored in BrepStepVSlot.kind (0 = unused). */
#define STEPK_NONE            0u
#define STEPK_OTHER           1u
#define STEPK_APD             2u
#define STEPK_SDR             3u
#define STEPK_ABSR            4u
#define STEPK_MSB             5u
#define STEPK_BWV             6u
#define STEPK_CS              7u
#define STEPK_OCS             8u
#define STEPK_AF              9u
#define STEPK_FOB            10u
#define STEPK_FB             11u
#define STEPK_EL             12u
#define STEPK_VL             13u
#define STEPK_OE             14u
#define STEPK_EC             15u
#define STEPK_VP             16u
#define STEPK_CP             17u
#define STEPK_DIR            18u
#define STEPK_VEC            19u
#define STEPK_AX1            20u
#define STEPK_AX2            21u
#define STEPK_SURF_PLANE     22u
#define STEPK_SURF_POS1      23u
#define STEPK_SURF_CONE      24u
#define STEPK_SURF_POS2      25u
#define STEPK_SURF_OTHER     26u
#define STEPK_CRV_LINE       27u
#define STEPK_CRV_POS1       28u
#define STEPK_CRV_POS2       29u
#define STEPK_CRV_POLY       30u
#define STEPK_CRV_OTHER      31u
#define STEPK_PCURVE         32u
#define STEPK_SURF_CRV       33u
#define STEPK_MAPPED         34u
#define STEPK_REPMAP         35u
#define STEPK_APPCTX         36u
#define STEPK_PDS            37u
#define STEPK_CTX3D          38u

/* 32-byte caller-supplied per-entity-ID scratch slot (LP64 ABI locked, stride << 5). */
typedef struct {
  u32 kind;    /* offset 0:  STEPK_* (0 = absent) */
  u32 body_st; /* offset 4:  start offset in buf of entity record body */
  u32 body_en; /* offset 8:  offset in buf of ';' terminator */
  u32 a0;      /* offset 12: primary target #id / dim */
  u32 a1;      /* offset 16: secondary target #id / boolean orient (0/1) */
  u32 a2;      /* offset 20: tertiary #id / '(' offset of ref-list */
  u32 aux0;    /* offset 24: packed shell edge-use counts ((cnt_T << 16) | cnt_F) */
  u32 aux1;    /* offset 28: last owning shell/loop #id tag */
} BrepStepVSlot;

_Static_assert(sizeof(BrepStepVSlot) == 32, \"BrepStepVSlot must be 32 bytes\");
_Static_assert(offsetof(BrepStepVSlot, a0) == 12, \"BrepStepVSlot.a0 offset\");
_Static_assert(offsetof(BrepStepVSlot, aux0) == 24, \"BrepStepVSlot.aux0 offset\");

/* 48-byte top-level verification descriptor (LP64 ABI locked). */
typedef struct {
  const u8      *buf;       /* offset 0:  raw .step bytes on disk */
  u64            len;       /* offset 8:  byte length */
  BrepStepVSlot *slots;     /* offset 16: caller-supplied scratch array [max_slots] */
  u64            max_slots; /* offset 24: slot table capacity (> max #id) */
  u64            flags;     /* offset 32: bit 0 = strict AP214 Ed.3/AP242 + Part21:2002 REAL */
  u64            err_code;  /* offset 40: diagnostic error code (0 on BREP_OK) */
} BrepStepVerifyDesc;

_Static_assert(sizeof(BrepStepVerifyDesc) == 48, \"BrepStepVerifyDesc must be 48 bytes\");
_Static_assert(offsetof(BrepStepVerifyDesc, slots) == 16, \"BrepStepVerifyDesc.slots offset\");
_Static_assert(offsetof(BrepStepVerifyDesc, err_code) == 40, \"BrepStepVerifyDesc.err_code\");

#endif
"

brep_c0! brepStepVerify "
#include \"brep_step_verify_types.h\"

/* ============================================================================
 * Tier A: Pure Read-Only Part 21 Lexical Primitives (1..10)
 * ============================================================================ */

/* 1. Skip ASCII whitespace (' ', '\t', '\r', '\n') and C-style comments. */
u64 brep_stepv_skip_ws(const u8 *buf, u64 len, u64 pos) {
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
        return BREP_STEPV_ERR;
      }
    } else {
      done = 1ULL;
    }
  }
  return pos;
}

/* 2. Match `n` (<= 8) little-endian ASCII bytes at buf[pos..pos+n). */
u64 brep_stepv_match_chunk(const u8 *buf, u64 len, u64 pos, u64 packed, u64 n) {
  if (pos == BREP_STEPV_ERR || n > 8ULL || n > len || pos > len - n) {
    return BREP_STEPV_ERR;
  }
  u64 k = 0ULL;
  u64 v = packed;
  while (k < n) {
    if ((u64)buf[pos + k] != (v & 0xFFULL)) {
      return BREP_STEPV_ERR;
    }
    v = v >> 8ULL;
    k = k + 1ULL;
  }
  return pos + n;
}

/* 3. Find end offset of 1..18 decimal ASCII digits at pos (or BREP_STEPV_ERR). */
u64 brep_stepv_u64_end(const u8 *buf, u64 len, u64 pos) {
  u64 st = pos;
  u64 done = 0ULL;
  while (pos < len && done == 0ULL) {
    u64 c = (u64)buf[pos];
    if (c >= 48ULL && c <= 57ULL) {
      pos = pos + 1ULL;
      if (pos - st > 18ULL) {
        return BREP_STEPV_ERR;
      }
    } else {
      done = 1ULL;
    }
  }
  if (pos == st) {
    return BREP_STEPV_ERR;
  }
  return pos;
}

/* 4. Evaluate unsigned base-10 integer on buf[st..en). */
u64 brep_stepv_u64_val(const u8 *buf, u64 st, u64 en) {
  u64 acc = 0ULL;
  u64 i = st;
  while (i < en) {
    acc = acc * 10ULL + ((u64)buf[i] - 48ULL);
    i = i + 1ULL;
  }
  return acc;
}

/* 5. Skip Part 21 single-quoted string literal '...' with '' escaping. */
u64 brep_stepv_skip_str(const u8 *buf, u64 len, u64 pos) {
  if (pos >= len || (u64)buf[pos] != 39ULL) {
    return BREP_STEPV_ERR;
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
  return BREP_STEPV_ERR;
}

/* 6. Parse Part 21 REAL into (end_pos << 32) | info (0 on error):
 *    bit 0 (1): valid; bit 1 (2): > 0; bit 2 (4): < 0; bit 3 (8): 0 < val < pi/2. */
u64 brep_stepv_real_info(const u8 *buf, u64 len, u64 pos, u64 flags) {
  if (pos >= len) {
    return 0ULL;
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
  u64 started = 0ULL;
  u64 lead9 = 0ULL;
  u64 sig_cnt = 0ULL;
  i64 exp10 = -1LL;
  u64 d1 = 0ULL;
  while (pos < len && d1 == 0ULL) {
    u64 c = (u64)buf[pos];
    if (c >= 48ULL && c <= 57ULL) {
      u64 dg = c - 48ULL;
      int_digits = int_digits + 1ULL;
      if (started == 0ULL) {
        if (dg != 0ULL) {
          started = 1ULL;
          lead9 = dg;
          sig_cnt = 1ULL;
          exp10 = 0LL;
        }
      } else {
        exp10 = exp10 + 1LL;
        if (sig_cnt < 9ULL) {
          lead9 = lead9 * 10ULL + dg;
          sig_cnt = sig_cnt + 1ULL;
        }
      }
      pos = pos + 1ULL;
    } else {
      d1 = 1ULL;
    }
  }
  if (int_digits == 0ULL) {
    return 0ULL;
  }
  u64 has_dot = 0ULL;
  if (pos < len && (u64)buf[pos] == 46ULL) {
    has_dot = 1ULL;
    pos = pos + 1ULL;
  } else if ((flags & 1ULL) != 0ULL) {
    return 0ULL;
  }
  i64 frac_zeros = 0LL;
  u64 d2 = 0ULL;
  while (has_dot != 0ULL && pos < len && d2 == 0ULL) {
    u64 c = (u64)buf[pos];
    if (c >= 48ULL && c <= 57ULL) {
      u64 dg = c - 48ULL;
      if (started == 0ULL) {
        frac_zeros = frac_zeros + 1LL;
        if (dg != 0ULL) {
          started = 1ULL;
          lead9 = dg;
          sig_cnt = 1ULL;
          exp10 = 0LL - frac_zeros;
        }
      } else if (sig_cnt < 9ULL) {
        lead9 = lead9 * 10ULL + dg;
        sig_cnt = sig_cnt + 1ULL;
      }
      pos = pos + 1ULL;
    } else {
      d2 = 1ULL;
    }
  }
  if (pos < len) {
    u64 ce = (u64)buf[pos];
    u64 is_e = 0ULL;
    if (ce == 69ULL) {
      is_e = 1ULL;
    } else if (ce == 101ULL && (flags & 1ULL) == 0ULL) {
      is_e = 1ULL;
    }
    if (is_e != 0ULL) {
      pos = pos + 1ULL;
      u64 eneg = 0ULL;
      if (pos < len && (u64)buf[pos] == 45ULL) {
        eneg = 1ULL;
        pos = pos + 1ULL;
      } else if (pos < len && (u64)buf[pos] == 43ULL) {
        pos = pos + 1ULL;
      }
      u64 ee = brep_stepv_u64_end(buf, len, pos);
      if (ee == BREP_STEPV_ERR) {
        return 0ULL;
      }
      u64 ev = brep_stepv_u64_val(buf, pos, ee);
      if (ev > 100000000ULL) {
        ev = 100000000ULL;
      }
      if (eneg != 0ULL) {
        exp10 = exp10 - (i64)ev;
      } else {
        exp10 = exp10 + (i64)ev;
      }
      pos = ee;
    }
  }
  while (sig_cnt > 0ULL && sig_cnt < 9ULL) {
    lead9 = lead9 * 10ULL;
    sig_cnt = sig_cnt + 1ULL;
  }
  u64 info = 1ULL;
  if (started != 0ULL) {
    if (neg != 0ULL) {
      info = info | 4ULL;
    } else {
      info = info | 2ULL;
      if (exp10 < 0LL || (exp10 == 0LL && lead9 < 157079632ULL)) {
        info = info | 8ULL;
      }
    }
  }
  return (pos << 32ULL) | info;
}

/* 7. Parse STEP boolean literal .T. or .F. -> (end_pos << 2) | (is_true ? 3 : 1), or 0. */
u64 brep_stepv_bool_info(const u8 *buf, u64 len, u64 pos) {
  if (pos > len || len - pos < 3ULL) {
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

/* 8. Exact ASCII lexicographic compare of buf[s1..s1+l1) vs buf[s2..s2+l2): 0=<, 1===, 2=>. */
u64 brep_stepv_cmp_lex(const u8 *buf, u64 s1, u64 l1, u64 s2, u64 l2) {
  u64 m = l1;
  if (l2 < m) {
    m = l2;
  }
  u64 k = 0ULL;
  while (k < m) {
    u64 a = (u64)buf[s1 + k];
    u64 b = (u64)buf[s2 + k];
    if (a < b) {
      return 0ULL;
    }
    if (a > b) {
      return 2ULL;
    }
    k = k + 1ULL;
  }
  if (l1 < l2) {
    return 0ULL;
  }
  if (l1 > l2) {
    return 2ULL;
  }
  return 1ULL;
}

/* 9. Pack up to 8 bytes of keyword buf[st..st+kl) at word_idx into little-endian u64. */
u64 brep_stepv_pack_kw(const u8 *buf, u64 st, u64 kl, u64 widx) {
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

/* 10. Scan standard STEP keyword [A-Z_][A-Z0-9_]* end offset (or BREP_STEPV_ERR). */
u64 brep_stepv_kw_end(const u8 *buf, u64 len, u64 pos) {
  if (pos >= len) {
    return BREP_STEPV_ERR;
  }
  u64 c0 = (u64)buf[pos];
  if (!((c0 >= 65ULL && c0 <= 90ULL) || c0 == 95ULL)) {
    return BREP_STEPV_ERR;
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
 * Tier B: Balanced Lists, Keyword Classification, Complex Records & Header (11..19)
 * ============================================================================ */

/* 11. Skip balanced (...) starting at '(', respecting strings & comments. */
u64 brep_stepv_skip_parens(const u8 *buf, u64 len, u64 pos) {
  if (pos >= len || (u64)buf[pos] != 40ULL) {
    return BREP_STEPV_ERR;
  }
  u64 depth = 1ULL;
  pos = pos + 1ULL;
  while (pos < len && depth > 0ULL) {
    u64 c = (u64)buf[pos];
    if (c == 39ULL) {
      pos = brep_stepv_skip_str(buf, len, pos);
      if (pos == BREP_STEPV_ERR) {
        return BREP_STEPV_ERR;
      }
    } else if (c == 47ULL && pos + 1ULL < len && (u64)buf[pos + 1ULL] == 42ULL) {
      pos = brep_stepv_skip_ws(buf, len, pos);
      if (pos == BREP_STEPV_ERR) {
        return BREP_STEPV_ERR;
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
    return BREP_STEPV_ERR;
  }
  return pos;
}

/* 12. Classify root & topology STEP keywords into STEPK_* (0 = check geom). */
u64 brep_stepv_classify_topo(const u8 *buf, u64 st, u64 kl) {
  u64 w0 = brep_stepv_pack_kw(buf, st, kl, 0ULL);
  u64 w1 = brep_stepv_pack_kw(buf, st, kl, 1ULL);
  u64 w2 = brep_stepv_pack_kw(buf, st, kl, 2ULL);
  u64 w3 = brep_stepv_pack_kw(buf, st, kl, 3ULL);
  u64 w4 = brep_stepv_pack_kw(buf, st, kl, 4ULL);
  if (kl == 31ULL && w0 == 0x544143494C505041ULL && w1 == 0x544F52505F4E4F49ULL &&
      w2 == 0x4645445F4C4F434FULL && w3 == 0x004E4F4954494E49ULL) { return (u64)STEPK_APD; }
  if (kl == 31ULL && w0 == 0x45445F4550414853ULL && w1 == 0x4E4F4954494E4946ULL &&
      w2 == 0x455345525045525FULL && w3 == 0x004E4F495441544EULL) { return (u64)STEPK_SDR; }
  if (kl == 34ULL && w0 == 0x4445434E41564441ULL && w1 == 0x48535F504552425FULL &&
      w2 == 0x525045525F455041ULL && w3 == 0x495441544E455345ULL &&
      w4 == 0x0000000000004E4FULL) { return (u64)STEPK_ABSR; }
  if (kl == 19ULL && w0 == 0x444C4F46494E414DULL && w1 == 0x425F44494C4F535FULL &&
      w2 == 0x0000000000504552ULL) { return (u64)STEPK_MSB; }
  if (kl == 15ULL && w0 == 0x5449575F50455242ULL && w1 == 0x005344494F565F48ULL) {
    return (u64)STEPK_BWV;
  }
  if (kl == 12ULL && w0 == 0x535F4445534F4C43ULL && w1 == 0x000000004C4C4548ULL) {
    return (u64)STEPK_CS;
  }
  if (kl == 21ULL && w0 == 0x4445544E4549524FULL && w1 == 0x5F4445534F4C435FULL &&
      w2 == 0x0000004C4C454853ULL) { return (u64)STEPK_OCS; }
  if (kl == 13ULL && w0 == 0x4445434E41564441ULL && w1 == 0x000000454341465FULL) {
    return (u64)STEPK_AF;
  }
  if (kl == 16ULL && w0 == 0x54554F5F45434146ULL && w1 == 0x444E554F425F5245ULL) {
    return (u64)STEPK_FOB;
  }
  if (kl == 10ULL && w0 == 0x554F425F45434146ULL && w1 == 0x000000000000444EULL) {
    return (u64)STEPK_FB;
  }
  if (kl == 9ULL && w0 == 0x4F4F4C5F45474445ULL && w1 == 0x0000000000000050ULL) {
    return (u64)STEPK_EL;
  }
  if (kl == 11ULL && w0 == 0x4C5F584554524556ULL && w1 == 0x0000000000504F4FULL) {
    return (u64)STEPK_VL;
  }
  if (kl == 13ULL && w0 == 0x4445544E4549524FULL && w1 == 0x000000454744455FULL) {
    return (u64)STEPK_OE;
  }
  if (kl == 10ULL && w0 == 0x5255435F45474445ULL && w1 == 0x0000000000004556ULL) {
    return (u64)STEPK_EC;
  }
  if (kl == 12ULL && w0 == 0x505F584554524556ULL && w1 == 0x00000000544E494FULL) {
    return (u64)STEPK_VP;
  }
  if (kl == 11ULL && w0 == 0x495F44455050414DULL && w1 == 0x00000000004D4554ULL) {
    return (u64)STEPK_MAPPED;
  }
  if (kl == 18ULL && w0 == 0x4E45534552504552ULL && w1 == 0x4D5F4E4F49544154ULL &&
      w2 == 0x0000000000005041ULL) { return (u64)STEPK_REPMAP; }
  if (kl == 19ULL && w0 == 0x544143494C505041ULL && w1 == 0x544E4F435F4E4F49ULL &&
      w2 == 0x0000000000545845ULL) { return (u64)STEPK_APPCTX; }
  if (kl == 24ULL && w0 == 0x5F544355444F5250ULL && w1 == 0x4954494E49464544ULL &&
      w2 == 0x45504148535F4E4FULL) { return (u64)STEPK_PDS; }
  return 0ULL;
}

/* 13. Classify geometry/surface/curve STEP keywords into STEPK_* (fallback STEPK_OTHER). */
u64 brep_stepv_classify_geom(const u8 *buf, u64 st, u64 kl) {
  u64 w0 = brep_stepv_pack_kw(buf, st, kl, 0ULL);
  u64 w1 = brep_stepv_pack_kw(buf, st, kl, 1ULL);
  u64 w2 = brep_stepv_pack_kw(buf, st, kl, 2ULL);
  u64 w3 = brep_stepv_pack_kw(buf, st, kl, 3ULL);
  if (kl == 15ULL && w0 == 0x4149534554524143ULL && w1 == 0x00544E494F505F4EULL) {
    return (u64)STEPK_CP;
  }
  if (kl == 9ULL && w0 == 0x4F49544345524944ULL && w1 == 0x000000000000004EULL) {
    return (u64)STEPK_DIR;
  }
  if (kl == 6ULL && w0 == 0x0000524F54434556ULL) { return (u64)STEPK_VEC; }
  if (kl == 15ULL && w0 == 0x4C505F3153495841ULL && w1 == 0x00544E454D454341ULL) {
    return (u64)STEPK_AX1;
  }
  if (kl == 18ULL && w0 == 0x4C505F3253495841ULL && w1 == 0x5F544E454D454341ULL &&
      w2 == 0x0000000000004433ULL) { return (u64)STEPK_AX2; }
  if (kl == 5ULL && w0 == 0x000000454E414C50ULL) { return (u64)STEPK_SURF_PLANE; }
  if (kl == 19ULL && w0 == 0x4952444E494C5943ULL && w1 == 0x465255535F4C4143ULL &&
      w2 == 0x0000000000454341ULL) { return (u64)STEPK_SURF_POS1; }
  if (kl == 17ULL && w0 == 0x4143495245485053ULL && w1 == 0x4341465255535F4CULL &&
      w2 == 0x0000000000000045ULL) { return (u64)STEPK_SURF_POS1; }
  if (kl == 15ULL && w0 == 0x5F4C4143494E4F43ULL && w1 == 0x0045434146525553ULL) {
    return (u64)STEPK_SURF_CONE;
  }
  if (kl == 16ULL && w0 == 0x4C4144494F524F54ULL && w1 == 0x454341465255535FULL) {
    return (u64)STEPK_SURF_POS2;
  }
  if (kl == 27ULL && w0 == 0x4152454E45474544ULL && w1 == 0x494F524F545F4554ULL &&
      w2 == 0x465255535F4C4144ULL && w3 == 0x0000000000454341ULL) { return (u64)STEPK_SURF_POS2; }
  if (kl == 21ULL && w0 == 0x5F45434146525553ULL && w1 == 0x4C4F5645525F464FULL &&
      w2 == 0x0000004E4F495455ULL) { return (u64)STEPK_SURF_OTHER; }
  if (kl == 27ULL && w0 == 0x5F45434146525553ULL && w1 == 0x41454E494C5F464FULL &&
      w2 == 0x5355525458455F52ULL && w3 == 0x00000000004E4F49ULL) { return (u64)STEPK_SURF_OTHER; }
  if (kl == 27ULL && w0 == 0x454E494C50535F42ULL && w1 == 0x454341465255535FULL &&
      w2 == 0x4E4B5F485449575FULL && w3 == 0x000000000053544FULL) { return (u64)STEPK_SURF_OTHER; }
  if (kl == 4ULL && w0 == 0x00000000454E494CULL) { return (u64)STEPK_CRV_LINE; }
  if (kl == 6ULL && w0 == 0x0000454C43524943ULL) { return (u64)STEPK_CRV_POS1; }
  if (kl == 7ULL && w0 == 0x00455350494C4C45ULL) { return (u64)STEPK_CRV_POS2; }
  if (kl == 8ULL && w0 == 0x454E494C594C4F50ULL) { return (u64)STEPK_CRV_POLY; }
  if (kl == 25ULL && w0 == 0x454E494C50535F42ULL && w1 == 0x575F45565255435FULL &&
      w2 == 0x544F4E4B5F485449ULL && w3 == 0x0000000000000053ULL) { return (u64)STEPK_CRV_OTHER; }
  if (kl == 6ULL && w0 == 0x0000455652554350ULL) { return (u64)STEPK_PCURVE; }
  if (kl == 13ULL && w0 == 0x5F45434146525553ULL && w1 == 0x0000004556525543ULL) {
    return (u64)STEPK_SURF_CRV;
  }
  if (kl == 10ULL && w0 == 0x5255435F4D414553ULL && w1 == 0x0000000000004556ULL) {
    return (u64)STEPK_SURF_CRV;
  }
  if (kl == 14ULL && w0 == 0x595241444E554F42ULL && w1 == 0x000045565255435FULL) {
    return (u64)STEPK_SURF_CRV;
  }
  return (u64)STEPK_OTHER;
}

/* 14. Check all numbers inside nested paren list buf[st..en) are strictly positive REALs. */
u64 brep_stepv_check_pos_reals(const u8 *buf, u64 len, u64 st, u64 en, u64 flags) {
  u64 pos = st;
  u64 cnt = 0ULL;
  while (pos < en) {
    pos = brep_stepv_skip_ws(buf, len, pos);
    if (pos == BREP_STEPV_ERR || pos >= en) {
      if (cnt >= 2ULL) { return 1ULL; }
      return 0ULL;
    }
    u64 c = (u64)buf[pos];
    if (c == 40ULL || c == 41ULL || c == 44ULL) {
      pos = pos + 1ULL;
    } else {
      u64 ri = brep_stepv_real_info(buf, len, pos, flags);
      if (ri == 0ULL || (ri & 2ULL) == 0ULL) {
        return 0ULL;
      }
      cnt = cnt + 1ULL;
      pos = ri >> 32ULL;
    }
  }
  if (cnt < 2ULL) {
    return 0ULL;
  }
  return 1ULL;
}

/* 15. Scan complex entity '( KW_1(...) ... )': strict ASCII alphabetical order + pos weights. */
u64 brep_stepv_scan_complex(const u8 *buf, u64 len, u64 pos, u64 flags) {
  if (pos >= len || (u64)buf[pos] != 40ULL) {
    return 0ULL;
  }
  pos = pos + 1ULL;
  u64 prev_st = 0ULL;
  u64 prev_kl = 0ULL;
  u64 n_comp = 0ULL;
  u64 kind = (u64)STEPK_OTHER;
  u64 done = 0ULL;
  while (done == 0ULL) {
    pos = brep_stepv_skip_ws(buf, len, pos);
    if (pos == BREP_STEPV_ERR || pos >= len) {
      return 0ULL;
    }
    if ((u64)buf[pos] == 41ULL) {
      pos = pos + 1ULL;
      done = 1ULL;
    } else {
      u64 kw_st = pos;
      u64 kw_en = brep_stepv_kw_end(buf, len, pos);
      if (kw_en == BREP_STEPV_ERR) {
        return 0ULL;
      }
      u64 kl = kw_en - kw_st;
      if (n_comp > 0ULL) {
        if (brep_stepv_cmp_lex(buf, prev_st, prev_kl, kw_st, kl) != 0ULL) {
          return 0ULL;
        }
      }
      prev_st = kw_st;
      prev_kl = kl;
      n_comp = n_comp + 1ULL;
      u64 ap = brep_stepv_skip_ws(buf, len, kw_en);
      if (ap == BREP_STEPV_ERR || ap >= len || (u64)buf[ap] != 40ULL) {
        return 0ULL;
      }
      u64 ap_end = brep_stepv_skip_parens(buf, len, ap);
      if (ap_end == BREP_STEPV_ERR) {
        return 0ULL;
      }
      u64 w0 = brep_stepv_pack_kw(buf, kw_st, kl, 0ULL);
      u64 w1 = brep_stepv_pack_kw(buf, kw_st, kl, 1ULL);
      u64 w2 = brep_stepv_pack_kw(buf, kw_st, kl, 2ULL);
      u64 w3 = brep_stepv_pack_kw(buf, kw_st, kl, 3ULL);
      if (kl == 25ULL && w0 == 0x4C414E4F49544152ULL && w1 == 0x4E494C50535F425FULL &&
          w2 == 0x4341465255535F45ULL && w3 == 0x0000000000000045ULL) {
        if (brep_stepv_check_pos_reals(buf, len, ap, ap_end, flags) == 0ULL) {
          return 0ULL;
        }
        kind = (u64)STEPK_SURF_OTHER;
      } else if (kl == 23ULL && w0 == 0x4C414E4F49544152ULL && w1 == 0x4E494C50535F425FULL &&
                 w2 == 0x0045565255435F45ULL) {
        if (brep_stepv_check_pos_reals(buf, len, ap, ap_end, flags) == 0ULL) {
          return 0ULL;
        }
        kind = (u64)STEPK_CRV_OTHER;
      } else if (kl == 16ULL && w0 == 0x454E494C50535F42ULL && w1 == 0x454341465255535FULL) {
        if (kind == (u64)STEPK_OTHER) { kind = (u64)STEPK_SURF_OTHER; }
      } else if (kl == 14ULL && w0 == 0x454E494C50535F42ULL && w1 == 0x000045565255435FULL) {
        if (kind == (u64)STEPK_OTHER) { kind = (u64)STEPK_CRV_OTHER; }
      } else if (kl == 32ULL && w0 == 0x495254454D4F4547ULL && w1 == 0x5345525045525F43ULL &&
                 w2 == 0x4E4F495441544E45ULL && w3 == 0x545845544E4F435FULL) {
        u64 gp = brep_stepv_skip_ws(buf, len, ap + 1ULL);
        if (gp != BREP_STEPV_ERR && gp < ap_end && (u64)buf[gp] == 51ULL) {
          u64 gp2 = brep_stepv_skip_ws(buf, len, gp + 1ULL);
          if (gp2 != BREP_STEPV_ERR && gp2 < ap_end && (u64)buf[gp2] == 41ULL) {
            if (kind == (u64)STEPK_OTHER) { kind = (u64)STEPK_CTX3D; }
          }
        }
      }
      pos = ap_end;
    }
  }
  if (n_comp < 2ULL) {
    return 0ULL;
  }
  return (pos << 8ULL) | kind;
}

/* 16. Check FILE_SCHEMA string literal buf[st..en) matches AP214 (Ed.3 if strict) or AP242. */
u64 brep_stepv_check_schema_str(const u8 *buf, u64 st, u64 en, u64 flags) {
  u64 slen = en - st;
  if (slen >= 47ULL &&
      brep_stepv_match_chunk(buf, en, st, 0x414D5F3234325041ULL, 8ULL) != BREP_STEPV_ERR &&
      brep_stepv_match_chunk(buf, en, st + 8ULL, 0x4F4D5F444547414EULL, 8ULL) != BREP_STEPV_ERR &&
      brep_stepv_match_chunk(buf, en, st + 16ULL, 0x455341425F4C4544ULL, 8ULL) != BREP_STEPV_ERR &&
      brep_stepv_match_chunk(buf, en, st + 24ULL, 0x474E455F44335F44ULL, 8ULL) != BREP_STEPV_ERR &&
      brep_stepv_match_chunk(buf, en, st + 32ULL, 0x474E495245454E49ULL, 8ULL) != BREP_STEPV_ERR &&
      brep_stepv_match_chunk(buf, en, st + 40ULL, 0x00464C5F4D494D5FULL, 7ULL) != BREP_STEPV_ERR) {
    if ((flags & 1ULL) == 0ULL || slen == 47ULL) {
      return 1ULL;
    }
    if (slen == 71ULL &&
        brep_stepv_match_chunk(buf, en, st + 47ULL,
          0x3120302031207B20ULL, 8ULL) != BREP_STEPV_ERR &&
        brep_stepv_match_chunk(buf, en, st + 55ULL,
          0x3234342033303330ULL, 8ULL) != BREP_STEPV_ERR &&
        (brep_stepv_match_chunk(buf, en, st + 63ULL,
           0x7D20342031203120ULL, 8ULL) != BREP_STEPV_ERR ||
         brep_stepv_match_chunk(buf, en, st + 63ULL,
           0x7D20342031203320ULL, 8ULL) != BREP_STEPV_ERR)) {
      return 1ULL;
    }
  }
  if (slen >= 17ULL &&
      brep_stepv_match_chunk(buf, en, st, 0x49544F4D4F545541ULL, 8ULL) != BREP_STEPV_ERR &&
      brep_stepv_match_chunk(buf, en, st + 8ULL, 0x47495345445F4556ULL, 8ULL) != BREP_STEPV_ERR &&
      (u64)buf[st + 16ULL] == 78ULL) {
    if ((flags & 1ULL) == 0ULL) {
      return 1ULL;
    }
    if (slen == 41ULL && (u64)buf[st + 17ULL] == 32ULL &&
        brep_stepv_match_chunk(buf, en, st + 18ULL,
          0x303120302031207BULL, 8ULL) != BREP_STEPV_ERR &&
        brep_stepv_match_chunk(buf, en, st + 26ULL,
          0x2034313220333033ULL, 8ULL) != BREP_STEPV_ERR &&
        brep_stepv_match_chunk(buf, en, st + 34ULL,
          0x007D203120312033ULL, 7ULL) != BREP_STEPV_ERR) {
      return 1ULL;
    }
  }
  return 0ULL;
}

/* 17. Validate ISO-10303-21; HEADER; FILE_DESCRIPTION; FILE_NAME; FILE_SCHEMA; ENDSEC; DATA;. */
u64 brep_stepv_check_header(const u8 *buf, u64 len, u64 flags) {
  u64 pos = brep_stepv_skip_ws(buf, len, 0ULL);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x303330312D4F5349ULL, 8ULL);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x0000003B31322D33ULL, 5ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x003B524544414548ULL, 7ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x5345445F454C4946ULL, 8ULL);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x4E4F495450495243ULL, 8ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  u64 fd_open = pos;
  u64 fd_end = brep_stepv_skip_parens(buf, len, pos);
  if (fd_end == BREP_STEPV_ERR) { return BREP_STEPV_ERR; }
  u64 fdp = brep_stepv_skip_ws(buf, len, fd_open + 1ULL);
  fdp = brep_stepv_skip_parens(buf, len, fdp);
  fdp = brep_stepv_skip_ws(buf, len, fdp);
  fdp = brep_stepv_match_chunk(buf, len, fdp, 44ULL, 1ULL);
  fdp = brep_stepv_skip_ws(buf, len, fdp);
  fdp = brep_stepv_skip_str(buf, len, fdp);
  fdp = brep_stepv_skip_ws(buf, len, fdp);
  fdp = brep_stepv_match_chunk(buf, len, fdp, 41ULL, 1ULL);
  if (fdp != fd_end) { return BREP_STEPV_ERR; }
  pos = brep_stepv_skip_ws(buf, len, fd_end);
  pos = brep_stepv_match_chunk(buf, len, pos, 59ULL, 1ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x4D414E5F454C4946ULL, 8ULL);
  pos = brep_stepv_match_chunk(buf, len, pos, 69ULL, 1ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  u64 fn_open = pos;
  u64 fn_end = brep_stepv_skip_parens(buf, len, pos);
  if (fn_end == BREP_STEPV_ERR) { return BREP_STEPV_ERR; }
  u64 fnp = brep_stepv_skip_ws(buf, len, fn_open + 1ULL);
  fnp = brep_stepv_skip_str(buf, len, fnp);
  fnp = brep_stepv_skip_ws(buf, len, fnp);
  fnp = brep_stepv_match_chunk(buf, len, fnp, 44ULL, 1ULL);
  if (fnp == BREP_STEPV_ERR || fnp >= fn_end) { return BREP_STEPV_ERR; }
  pos = brep_stepv_skip_ws(buf, len, fn_end);
  pos = brep_stepv_match_chunk(buf, len, pos, 59ULL, 1ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x4843535F454C4946ULL, 8ULL);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x0000000000414D45ULL, 3ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  u64 fs_open = pos;
  u64 fs_end = brep_stepv_skip_parens(buf, len, pos);
  if (fs_end == BREP_STEPV_ERR) {
    return BREP_STEPV_ERR;
  }
  u64 sp = brep_stepv_skip_ws(buf, len, fs_open + 1ULL);
  sp = brep_stepv_match_chunk(buf, len, sp, 40ULL, 1ULL);
  sp = brep_stepv_skip_ws(buf, len, sp);
  if (sp == BREP_STEPV_ERR || sp >= fs_end || (u64)buf[sp] != 39ULL) {
    return BREP_STEPV_ERR;
  }
  u64 str_end = brep_stepv_skip_str(buf, len, sp);
  if (str_end == BREP_STEPV_ERR || str_end > fs_end || str_end < sp + 2ULL) {
    return BREP_STEPV_ERR;
  }
  if (brep_stepv_check_schema_str(buf, sp + 1ULL, str_end - 1ULL, flags) == 0ULL) {
    return BREP_STEPV_ERR;
  }
  u64 sp2 = brep_stepv_skip_ws(buf, len, str_end);
  while (sp2 != BREP_STEPV_ERR && sp2 < fs_end && (u64)buf[sp2] == 44ULL) {
    sp2 = brep_stepv_skip_ws(buf, len, sp2 + 1ULL);
    u64 s2e = brep_stepv_skip_str(buf, len, sp2);
    if (s2e == BREP_STEPV_ERR || s2e > fs_end || s2e < sp2 + 2ULL) {
      return BREP_STEPV_ERR;
    }
    sp2 = brep_stepv_skip_ws(buf, len, s2e);
  }
  sp2 = brep_stepv_match_chunk(buf, len, sp2, 41ULL, 1ULL);
  sp2 = brep_stepv_skip_ws(buf, len, sp2);
  sp2 = brep_stepv_match_chunk(buf, len, sp2, 41ULL, 1ULL);
  if (sp2 != fs_end) {
    return BREP_STEPV_ERR;
  }
  pos = brep_stepv_skip_ws(buf, len, fs_end);
  pos = brep_stepv_match_chunk(buf, len, pos, 59ULL, 1ULL);
  u64 found_end = 0ULL;
  while (pos != BREP_STEPV_ERR && pos < len && found_end == 0ULL) {
    pos = brep_stepv_skip_ws(buf, len, pos);
    u64 try_es = brep_stepv_match_chunk(buf, len, pos, 0x003B434553444E45ULL, 7ULL);
    if (try_es != BREP_STEPV_ERR) {
      pos = try_es;
      found_end = 1ULL;
    } else {
      pos = brep_stepv_kw_end(buf, len, pos);
      pos = brep_stepv_skip_ws(buf, len, pos);
      pos = brep_stepv_skip_parens(buf, len, pos);
      pos = brep_stepv_skip_ws(buf, len, pos);
      pos = brep_stepv_match_chunk(buf, len, pos, 59ULL, 1ULL);
    }
  }
  if (found_end == 0ULL) {
    return BREP_STEPV_ERR;
  }
  pos = brep_stepv_skip_ws(buf, len, pos);
  pos = brep_stepv_match_chunk(buf, len, pos, 0x0000000041544144ULL, 4ULL);
  pos = brep_stepv_skip_ws(buf, len, pos);
  if (pos != BREP_STEPV_ERR && pos < len && (u64)buf[pos] == 40ULL) {
    pos = brep_stepv_skip_parens(buf, len, pos);
    pos = brep_stepv_skip_ws(buf, len, pos);
  }
  return brep_stepv_match_chunk(buf, len, pos, 59ULL, 1ULL);
}

/* 18. Skip `'...'` string and following `,` inside entity args. */
u64 brep_stepv_skip_name_comma(const u8 *buf, u64 len, u64 pos) {
  pos = brep_stepv_skip_ws(buf, len, pos);
  pos = brep_stepv_skip_str(buf, len, pos);
  pos = brep_stepv_skip_ws(buf, len, pos);
  pos = brep_stepv_match_chunk(buf, len, pos, 44ULL, 1ULL);
  return brep_stepv_skip_ws(buf, len, pos);
}

/* 19. Parse `#id` -> (end_pos << 32) | id, or 0 on error (id == 0 or id >= ms). */
u64 brep_stepv_parse_ref(const u8 *buf, u64 len, u64 pos, u64 ms) {
  pos = brep_stepv_skip_ws(buf, len, pos);
  if (pos == BREP_STEPV_ERR || pos >= len || (u64)buf[pos] != 35ULL) {
    return 0ULL;
  }
  u64 en = brep_stepv_u64_end(buf, len, pos + 1ULL);
  if (en == BREP_STEPV_ERR) {
    return 0ULL;
  }
  u64 id = brep_stepv_u64_val(buf, pos + 1ULL, en);
  if (id == 0ULL || id >= ms) {
    return 0ULL;
  }
  return (en << 32ULL) | id;
}

/* ============================================================================
 * Tier C: Typed Field Parsers & Pass 1 Entity Indexing (20..23)
 * ============================================================================ */

/* 20. Validate & extract geometry entity fields (CP/DIR/VEC/radii/CONE/POLYLINE). */
u64 brep_stepv_parse_geom_fields(const BrepStepVerifyDesc *desc, u64 id, u64 kind, u64 arg_st) {
  const u8 *buf = desc->buf;
  u64 len = desc->len;
  u64 ms = desc->max_slots;
  u64 flags = desc->flags;
  BrepStepVSlot *slots = desc->slots;
  u64 p = arg_st + 1ULL;
  if (kind == (u64)STEPK_CP || kind == (u64)STEPK_DIR) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 40ULL, 1ULL);
    if (p == BREP_STEPV_ERR) { return 0ULL; }
    u64 cnt = 0ULL;
    u64 nonzero = 0ULL;
    u64 done = 0ULL;
    while (done == 0ULL) {
      p = brep_stepv_skip_ws(buf, len, p);
      u64 ri = brep_stepv_real_info(buf, len, p, flags);
      if (ri == 0ULL) { return 0ULL; }
      if ((ri & 6ULL) != 0ULL) { nonzero = 1ULL; }
      cnt = cnt + 1ULL;
      p = brep_stepv_skip_ws(buf, len, ri >> 32ULL);
      if (p == BREP_STEPV_ERR || p >= len) { return 0ULL; }
      if ((u64)buf[p] == 44ULL) {
        p = p + 1ULL;
      } else if ((u64)buf[p] == 41ULL) {
        done = 1ULL;
      } else {
        return 0ULL;
      }
    }
    if (cnt < 2ULL || cnt > 3ULL) { return 0ULL; }
    if (kind == (u64)STEPK_DIR && nonzero == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, p + 1ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)cnt;
    return 1ULL;
  }
  if (kind == (u64)STEPK_VEC) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 ri = brep_stepv_real_info(buf, len, p, flags);
    if (ri == 0ULL || (ri & 4ULL) != 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, ri >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_AX2) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    if (p != BREP_STEPV_ERR && p < len && (u64)buf[p] == 36ULL) {
      p = p + 1ULL;
    } else {
      u64 r2 = brep_stepv_parse_ref(buf, len, p, ms);
      if (r2 == 0ULL) { return 0ULL; }
      p = r2 >> 32ULL;
    }
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    if (p != BREP_STEPV_ERR && p < len && (u64)buf[p] == 36ULL) {
      p = p + 1ULL;
    } else {
      u64 r3 = brep_stepv_parse_ref(buf, len, p, ms);
      if (r3 == 0ULL) { return 0ULL; }
      p = r3 >> 32ULL;
    }
    p = brep_stepv_skip_ws(buf, len, p);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_SURF_POS1 || kind == (u64)STEPK_CRV_POS1) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 ri = brep_stepv_real_info(buf, len, p, flags);
    if (ri == 0ULL || (ri & 2ULL) == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, ri >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_SURF_POS2 || kind == (u64)STEPK_CRV_POS2) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 r1 = brep_stepv_real_info(buf, len, p, flags);
    if (r1 == 0ULL || (r1 & 2ULL) == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r1 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 r2 = brep_stepv_real_info(buf, len, p, flags);
    if (r2 == 0ULL || (r2 & 2ULL) == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r2 >> 32ULL);
    if (kind == (u64)STEPK_SURF_POS2 && p != BREP_STEPV_ERR && p < len &&
        (u64)buf[p] == 44ULL) {
      p = brep_stepv_skip_ws(buf, len, p + 1ULL);
      u64 bi = brep_stepv_bool_info(buf, len, p);
      if (bi == 0ULL) { return 0ULL; }
      p = brep_stepv_skip_ws(buf, len, bi >> 2ULL);
    }
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_SURF_CONE) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 r0 = brep_stepv_real_info(buf, len, p, flags);
    if (r0 == 0ULL || (r0 & 4ULL) != 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r0 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 ang = brep_stepv_real_info(buf, len, p, flags);
    if (ang == 0ULL || (ang & 8ULL) == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, ang >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_CRV_POLY) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 40ULL, 1ULL);
    if (p == BREP_STEPV_ERR) { return 0ULL; }
    u64 cnt = 0ULL;
    u64 done = 0ULL;
    while (done == 0ULL) {
      u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
      if (rf == 0ULL) { return 0ULL; }
      cnt = cnt + 1ULL;
      p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
      if (p == BREP_STEPV_ERR || p >= len) { return 0ULL; }
      if ((u64)buf[p] == 44ULL) { p = p + 1ULL; }
      else if ((u64)buf[p] == 41ULL) { done = 1ULL; }
      else { return 0ULL; }
    }
    if (cnt < 3ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, p + 1ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    return 1ULL;
  }
  return 1ULL;
}

/* 21. Validate & extract topology entity fields (VP/VL/MSB/PLANE/BWV/CS/EL/OCS/FOB/FB/OE/EC). */
u64 brep_stepv_parse_topo_fields(const BrepStepVerifyDesc *desc, u64 id, u64 kind, u64 arg_st) {
  const u8 *buf = desc->buf;
  u64 len = desc->len;
  u64 ms = desc->max_slots;
  BrepStepVSlot *slots = desc->slots;
  u64 p = arg_st + 1ULL;
  if (kind == (u64)STEPK_VP || kind == (u64)STEPK_VL || kind == (u64)STEPK_MSB ||
      kind == (u64)STEPK_SURF_PLANE) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_BWV) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    if (p == BREP_STEPV_ERR || p >= len || (u64)buf[p] != 40ULL) { return 0ULL; }
    u64 vlist = p;
    p = brep_stepv_skip_parens(buf, len, p);
    p = brep_stepv_skip_ws(buf, len, p);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    slots[id].a2 = (u32)vlist;
    return 1ULL;
  }
  if (kind == (u64)STEPK_CS || kind == (u64)STEPK_EL) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    if (p == BREP_STEPV_ERR || p >= len || (u64)buf[p] != 40ULL) { return 0ULL; }
    u64 llist = p;
    p = brep_stepv_skip_parens(buf, len, p);
    p = brep_stepv_skip_ws(buf, len, p);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a2 = (u32)llist;
    return 1ULL;
  }
  if (kind == (u64)STEPK_OCS) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 42ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 bi = brep_stepv_bool_info(buf, len, p);
    if (bi == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, bi >> 2ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    slots[id].a1 = (u32)((bi >> 1ULL) & 1ULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_FOB || kind == (u64)STEPK_FB) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 bi = brep_stepv_bool_info(buf, len, p);
    if (bi == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, bi >> 2ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    slots[id].a1 = (u32)((bi >> 1ULL) & 1ULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_OE) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 42ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 42ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 bi = brep_stepv_bool_info(buf, len, p);
    if (bi == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, bi >> 2ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    slots[id].a1 = (u32)((bi >> 1ULL) & 1ULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_EC) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 r1 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r1 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r1 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 r2 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r2 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r2 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 r3 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r3 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r3 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 bi = brep_stepv_bool_info(buf, len, p);
    if (bi == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, bi >> 2ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(r1 & 0xFFFFFFFFULL);
    slots[id].a1 = (u32)(r2 & 0xFFFFFFFFULL);
    slots[id].a2 = (u32)(r3 & 0xFFFFFFFFULL);
    return 1ULL;
  }
  return 1ULL;
}

/* 22. Validate & extract AF / ABSR / SDR / REPMAP / MAPPED / LINE / SURFACE_CURVE / APD. */
u64 brep_stepv_parse_root_fields(const BrepStepVerifyDesc *desc, u64 id, u64 kind, u64 arg_st) {
  const u8 *buf = desc->buf;
  u64 len = desc->len;
  u64 ms = desc->max_slots;
  BrepStepVSlot *slots = desc->slots;
  u64 p = arg_st + 1ULL;
  if (kind == (u64)STEPK_AF) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    if (p == BREP_STEPV_ERR || p >= len || (u64)buf[p] != 40ULL) { return 0ULL; }
    u64 blist = p;
    p = brep_stepv_skip_parens(buf, len, p);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    u64 bi = brep_stepv_bool_info(buf, len, p);
    if (bi == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, bi >> 2ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    slots[id].a1 = (u32)((bi >> 1ULL) & 1ULL);
    slots[id].a2 = (u32)blist;
    return 1ULL;
  }
  if (kind == (u64)STEPK_ABSR) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    if (p == BREP_STEPV_ERR || p >= len || (u64)buf[p] != 40ULL) { return 0ULL; }
    u64 ilist = p;
    p = brep_stepv_skip_parens(buf, len, p);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 rf = brep_stepv_parse_ref(buf, len, p, ms);
    if (rf == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, rf >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(rf & 0xFFFFFFFFULL);
    slots[id].a2 = (u32)ilist;
    return 1ULL;
  }
  if (kind == (u64)STEPK_SDR || kind == (u64)STEPK_REPMAP) {
    u64 r1 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r1 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r1 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 r2 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r2 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r2 >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(r1 & 0xFFFFFFFFULL);
    slots[id].a1 = (u32)(r2 & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_MAPPED || kind == (u64)STEPK_CRV_LINE) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 r1 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r1 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r1 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 r2 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r2 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r2 >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(r1 & 0xFFFFFFFFULL);
    slots[id].a1 = (u32)(r2 & 0xFFFFFFFFULL);
    return 1ULL;
  }
  if (kind == (u64)STEPK_SURF_CRV) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    u64 r1 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r1 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r1 >> 32ULL);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    if (p == BREP_STEPV_ERR || p >= len || (u64)buf[p] != 40ULL) { return 0ULL; }
    u64 plist = p;
    p = brep_stepv_skip_parens(buf, len, p);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 46ULL, 1ULL);
    if (p == BREP_STEPV_ERR) { return 0ULL; }
    p = brep_stepv_kw_end(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 46ULL, 1ULL);
    p = brep_stepv_skip_ws(buf, len, p);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(r1 & 0xFFFFFFFFULL);
    slots[id].a2 = (u32)plist;
    return 1ULL;
  }
  if (kind == (u64)STEPK_APD) {
    p = brep_stepv_skip_name_comma(buf, len, p);
    p = brep_stepv_skip_name_comma(buf, len, p);
    if (p == BREP_STEPV_ERR) { return 0ULL; }
    p = brep_stepv_u64_end(buf, len, p);
    p = brep_stepv_skip_ws(buf, len, p);
    p = brep_stepv_match_chunk(buf, len, p, 44ULL, 1ULL);
    u64 r1 = brep_stepv_parse_ref(buf, len, p, ms);
    if (r1 == 0ULL) { return 0ULL; }
    p = brep_stepv_skip_ws(buf, len, r1 >> 32ULL);
    if (brep_stepv_match_chunk(buf, len, p, 41ULL, 1ULL) == BREP_STEPV_ERR) { return 0ULL; }
    slots[id].a0 = (u32)(r1 & 0xFFFFFFFFULL);
    return 1ULL;
  }
  return 1ULL;
}

/* 23. Pass 1: index all #id = ...; records, reject dup IDs, check complex ASCII order & EOF. */
u64 brep_stepv_pass1_index(BrepStepVerifyDesc *desc, u64 pos) {
  const u8 *buf = desc->buf;
  u64 len = desc->len;
  BrepStepVSlot *slots = desc->slots;
  u64 ms = desc->max_slots;
  u64 i = 0ULL;
  while (i < ms) {
    slots[i].kind = 0u;
    slots[i].aux0 = 0u;
    slots[i].aux1 = 0u;
    i = i + 1ULL;
  }
  u64 has_apd = 0ULL;
  u64 has_sdr = 0ULL;
  u64 has_absr = 0ULL;
  u64 done = 0ULL;
  while (done == 0ULL) {
    pos = brep_stepv_skip_ws(buf, len, pos);
    if (pos == BREP_STEPV_ERR || pos >= len) {
      desc->err_code = 101ULL;
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)buf[pos] != 35ULL) {
      u64 es = brep_stepv_match_chunk(buf, len, pos, 0x003B434553444E45ULL, 7ULL);
      if (es == BREP_STEPV_ERR) { desc->err_code = 102ULL; return BREP_ERR_CERT_FAIL; }
      pos = brep_stepv_skip_ws(buf, len, es);
      pos = brep_stepv_match_chunk(buf, len, pos, 0x2D4F53492D444E45ULL, 8ULL);
      pos = brep_stepv_match_chunk(buf, len, pos, 0x31322D3330333031ULL, 8ULL);
      pos = brep_stepv_match_chunk(buf, len, pos, 59ULL, 1ULL);
      pos = brep_stepv_skip_ws(buf, len, pos);
      if (pos != len) { desc->err_code = 103ULL; return BREP_ERR_CERT_FAIL; }
      done = 1ULL;
    } else {
      u64 id_en = brep_stepv_u64_end(buf, len, pos + 1ULL);
      if (id_en == BREP_STEPV_ERR) { desc->err_code = 104ULL; return BREP_ERR_CERT_FAIL; }
      u64 id = brep_stepv_u64_val(buf, pos + 1ULL, id_en);
      if (id == 0ULL) { desc->err_code = 105ULL; return BREP_ERR_CERT_FAIL; }
      if (id >= ms) { desc->err_code = id; return BREP_ERR_CAPACITY; }
      if (slots[id].kind != 0u) { desc->err_code = 106ULL; return BREP_ERR_CERT_FAIL; }
      pos = brep_stepv_skip_ws(buf, len, id_en);
      pos = brep_stepv_match_chunk(buf, len, pos, 61ULL, 1ULL);
      pos = brep_stepv_skip_ws(buf, len, pos);
      if (pos == BREP_STEPV_ERR || pos >= len) {
        desc->err_code = 107ULL; return BREP_ERR_CERT_FAIL;
      }
      u64 body_st = pos;
      u64 kind = (u64)STEPK_OTHER;
      if ((u64)buf[pos] == 40ULL) {
        u64 cx = brep_stepv_scan_complex(buf, len, pos, desc->flags);
        if (cx == 0ULL) { desc->err_code = 108ULL; return BREP_ERR_CERT_FAIL; }
        kind = cx & 0xFFULL;
        pos = cx >> 8ULL;
      } else {
        u64 kw_en = brep_stepv_kw_end(buf, len, pos);
        if (kw_en == BREP_STEPV_ERR) { desc->err_code = 109ULL; return BREP_ERR_CERT_FAIL; }
        kind = brep_stepv_classify_topo(buf, pos, kw_en - pos);
        if (kind == 0ULL) {
          kind = brep_stepv_classify_geom(buf, pos, kw_en - pos);
        }
        u64 arg_st = brep_stepv_skip_ws(buf, len, kw_en);
        u64 arg_en = brep_stepv_skip_parens(buf, len, arg_st);
        if (arg_en == BREP_STEPV_ERR) { desc->err_code = 110ULL; return BREP_ERR_CERT_FAIL; }
        if (brep_stepv_parse_geom_fields(desc, id, kind, arg_st) == 0ULL ||
            brep_stepv_parse_topo_fields(desc, id, kind, arg_st) == 0ULL ||
            brep_stepv_parse_root_fields(desc, id, kind, arg_st) == 0ULL) {
          desc->err_code = 111ULL;
          return BREP_ERR_CERT_FAIL;
        }
        pos = arg_en;
      }
      pos = brep_stepv_skip_ws(buf, len, pos);
      if (pos == BREP_STEPV_ERR || pos >= len || (u64)buf[pos] != 59ULL) {
        desc->err_code = 112ULL;
        return BREP_ERR_CERT_FAIL;
      }
      slots[id].kind = (u32)kind;
      slots[id].body_st = (u32)body_st;
      slots[id].body_en = (u32)pos;
      if (kind == (u64)STEPK_APD) { has_apd = 1ULL; }
      if (kind == (u64)STEPK_SDR) { has_sdr = 1ULL; }
      if (kind == (u64)STEPK_ABSR) { has_absr = 1ULL; }
      pos = pos + 1ULL;
    }
  }
  if (has_apd == 0ULL || has_sdr == 0ULL || has_absr == 0ULL) {
    desc->err_code = 113ULL;
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* ============================================================================
 * Tier D: Pass 2 Dangling Refs, AIC 511/514, Loop Closure & 2-Manifold (24..31)
 * ============================================================================ */

/* 24. Verify zero dangling #ref across every populated entity body. */
u64 brep_stepv_check_all_refs(BrepStepVerifyDesc *desc) {
  const u8 *buf = desc->buf;
  u64 len = desc->len;
  const BrepStepVSlot *slots = desc->slots;
  u64 ms = desc->max_slots;
  u64 id = 1ULL;
  while (id < ms) {
    if (slots[id].kind != 0u) {
      u64 p = (u64)slots[id].body_st;
      u64 en = (u64)slots[id].body_en;
      while (p < en) {
        u64 c = (u64)buf[p];
        if (c == 39ULL) {
          p = brep_stepv_skip_str(buf, len, p);
          if (p == BREP_STEPV_ERR || p > en) { desc->err_code = 201ULL; return 0ULL; }
        } else if (c == 47ULL && p + 1ULL < en && (u64)buf[p + 1ULL] == 42ULL) {
          p = brep_stepv_skip_ws(buf, len, p);
          if (p == BREP_STEPV_ERR || p > en) { desc->err_code = 202ULL; return 0ULL; }
        } else if (c == 35ULL) {
          u64 re = brep_stepv_u64_end(buf, len, p + 1ULL);
          if (re == BREP_STEPV_ERR || re > en) { desc->err_code = 203ULL; return 0ULL; }
          u64 rid = brep_stepv_u64_val(buf, p + 1ULL, re);
          if (rid == 0ULL || rid >= ms || slots[rid].kind == 0u) {
            desc->err_code = 204ULL;
            return 0ULL;
          }
          p = re;
        } else {
          p = p + 1ULL;
        }
      }
    }
    id = id + 1ULL;
  }
  return 1ULL;
}

/* 25. Validate AIC 511 WR3/WR9 edge curve (and PCURVEs inside SURFACE_CURVE) + 3D refs. */
u64 brep_stepv_check_edge_crv(const BrepStepVerifyDesc *desc, u64 crv_id) {
  const BrepStepVSlot *slots = desc->slots;
  u64 k = (u64)slots[crv_id].kind;
  if (k == (u64)STEPK_SURF_CRV) {
    u64 p = (u64)slots[crv_id].a2 + 1ULL;
    u64 cnt = 0ULL;
    u64 done = 0ULL;
    while (done == 0ULL) {
      u64 rf = brep_stepv_parse_ref(desc->buf, desc->len, p, desc->max_slots);
      if (rf == 0ULL) { return 0ULL; }
      u64 pid = rf & 0xFFFFFFFFULL;
      if (slots[pid].kind != STEPK_PCURVE) { return 0ULL; }
      cnt = cnt + 1ULL;
      p = brep_stepv_skip_ws(desc->buf, desc->len, rf >> 32ULL);
      if (p == BREP_STEPV_ERR || p >= desc->len) { return 0ULL; }
      if ((u64)desc->buf[p] == 44ULL) { p = p + 1ULL; }
      else if ((u64)desc->buf[p] == 41ULL) { done = 1ULL; }
      else { return 0ULL; }
    }
    if (cnt < 1ULL || cnt > 2ULL) { return 0ULL; }
    crv_id = (u64)slots[crv_id].a0;
    k = (u64)slots[crv_id].kind;
  }
  if (k == (u64)STEPK_CRV_LINE) {
    u64 cp = (u64)slots[crv_id].a0;
    u64 vc = (u64)slots[crv_id].a1;
    if (slots[cp].kind != STEPK_CP || slots[cp].a0 != 3u ||
        slots[vc].kind != STEPK_VEC) { return 0ULL; }
    u64 dr = (u64)slots[vc].a0;
    if (slots[dr].kind != STEPK_DIR || slots[dr].a0 != 3u) { return 0ULL; }
    return 1ULL;
  }
  if (k == (u64)STEPK_CRV_POS1 || k == (u64)STEPK_CRV_POS2) {
    u64 ax = (u64)slots[crv_id].a0;
    if (slots[ax].kind != STEPK_AX2) { return 0ULL; }
    u64 cp = (u64)slots[ax].a0;
    if (slots[cp].kind != STEPK_CP || slots[cp].a0 != 3u) { return 0ULL; }
    return 1ULL;
  }
  if (k == (u64)STEPK_CRV_POLY || k == (u64)STEPK_CRV_OTHER) {
    return 1ULL;
  }
  return 0ULL;
}

/* 26. Validate EDGE_LOOP: UNIQUE OEs, 3D VERTEX_POINT :=: closure, & shell edge counts. */
u64 brep_stepv_check_edge_loop(BrepStepVerifyDesc *desc, u64 el_id, u64 fb_ori,
                               u64 cs_id, u64 pass_mode) {
  BrepStepVSlot *slots = desc->slots;
  if (slots[el_id].kind != STEPK_EL) { desc->err_code = 301ULL; return 0ULL; }
  u64 p = (u64)slots[el_id].a2 + 1ULL;
  u64 first_vs = 0ULL;
  u64 prev_ve = 0ULL;
  u64 cnt = 0ULL;
  u64 done = 0ULL;
  while (done == 0ULL) {
    u64 rf = brep_stepv_parse_ref(desc->buf, desc->len, p, desc->max_slots);
    if (rf == 0ULL) { desc->err_code = 302ULL; return 0ULL; }
    u64 oe_id = rf & 0xFFFFFFFFULL;
    if (slots[oe_id].kind != STEPK_OE) { desc->err_code = 303ULL; return 0ULL; }
    u64 ec_id = (u64)slots[oe_id].a0;
    u64 oe_ori = (u64)slots[oe_id].a1;
    if (slots[ec_id].kind != STEPK_EC) { desc->err_code = 304ULL; return 0ULL; }
    if (pass_mode == 0ULL) {
      if ((u64)slots[oe_id].aux1 == el_id) { desc->err_code = 305ULL; return 0ULL; }
      slots[oe_id].aux1 = (u32)el_id;
      u64 vs = (u64)slots[ec_id].a0;
      u64 ve = (u64)slots[ec_id].a1;
      u64 crv = (u64)slots[ec_id].a2;
      if (slots[vs].kind != STEPK_VP || slots[ve].kind != STEPK_VP) {
        desc->err_code = 306ULL; return 0ULL;
      }
      u64 cp_s = (u64)slots[vs].a0;
      u64 cp_e = (u64)slots[ve].a0;
      if (slots[cp_s].kind != STEPK_CP || slots[cp_s].a0 != 3u ||
          slots[cp_e].kind != STEPK_CP || slots[cp_e].a0 != 3u) {
        desc->err_code = 307ULL; return 0ULL;
      }
      if (brep_stepv_check_edge_crv(desc, crv) == 0ULL) { desc->err_code = 308ULL; return 0ULL; }
      u64 eff_vs = ve;
      u64 eff_ve = vs;
      if (oe_ori != 0ULL) {
        eff_vs = vs;
        eff_ve = ve;
      }
      if (cnt == 0ULL) {
        first_vs = eff_vs;
      } else if (prev_ve != eff_vs) {
        desc->err_code = 309ULL; return 0ULL;
      }
      prev_ve = eff_ve;
      if ((u64)slots[ec_id].aux1 != cs_id) {
        slots[ec_id].aux1 = (u32)cs_id;
        slots[ec_id].aux0 = 0u;
      }
      u64 cur_c = (u64)slots[ec_id].aux0;
      if (fb_ori == oe_ori) {
        u64 ct = cur_c >> 16ULL;
        if (ct >= 65535ULL) { desc->err_code = 310ULL; return 0ULL; }
        slots[ec_id].aux0 = (u32)(((ct + 1ULL) << 16ULL) | (cur_c & 0xFFFFULL));
      } else {
        u64 cf = cur_c & 0xFFFFULL;
        if (cf >= 65535ULL) { desc->err_code = 311ULL; return 0ULL; }
        slots[ec_id].aux0 = (u32)((cur_c & 0xFFFF0000ULL) | (cf + 1ULL));
      }
    } else {
      if ((u64)slots[ec_id].aux1 != cs_id || slots[ec_id].aux0 != 0x00010001u) {
        desc->err_code = 312ULL;
        return 0ULL;
      }
    }
    cnt = cnt + 1ULL;
    p = brep_stepv_skip_ws(desc->buf, desc->len, rf >> 32ULL);
    if (p == BREP_STEPV_ERR || p >= desc->len) { desc->err_code = 313ULL; return 0ULL; }
    if ((u64)desc->buf[p] == 44ULL) { p = p + 1ULL; }
    else if ((u64)desc->buf[p] == 41ULL) { done = 1ULL; }
    else { desc->err_code = 314ULL; return 0ULL; }
  }
  if (cnt == 0ULL) { desc->err_code = 315ULL; return 0ULL; }
  if (pass_mode == 0ULL && prev_ve != first_vs) {
    desc->err_code = 316ULL; return 0ULL;
  }
  return 1ULL;
}

/* 27. Validate AIC 511 ADVANCED_FACE + run loop / shell-edge pass. */
u64 brep_stepv_check_face(BrepStepVerifyDesc *desc, u64 af_id, u64 cs_id, u64 pass_mode) {
  BrepStepVSlot *slots = desc->slots;
  if (slots[af_id].kind != STEPK_AF) { desc->err_code = 401ULL; return 0ULL; }
  u64 sf_id = (u64)slots[af_id].a0;
  u64 sk = (u64)slots[sf_id].kind;
  if (!(sk == (u64)STEPK_SURF_PLANE || sk == (u64)STEPK_SURF_POS1 ||
        sk == (u64)STEPK_SURF_CONE || sk == (u64)STEPK_SURF_POS2 ||
        sk == (u64)STEPK_SURF_OTHER)) {
    desc->err_code = 402ULL; return 0ULL;
  }
  if (sk == (u64)STEPK_SURF_PLANE || sk == (u64)STEPK_SURF_POS1 ||
      sk == (u64)STEPK_SURF_CONE || sk == (u64)STEPK_SURF_POS2) {
    u64 ax = (u64)slots[sf_id].a0;
    if (slots[ax].kind != STEPK_AX2) { desc->err_code = 402ULL; return 0ULL; }
    u64 cp = (u64)slots[ax].a0;
    if (slots[cp].kind != STEPK_CP || slots[cp].a0 != 3u) {
      desc->err_code = 402ULL; return 0ULL;
    }
  }
  u64 p = (u64)slots[af_id].a2 + 1ULL;
  u64 cnt = 0ULL;
  u64 outer_cnt = 0ULL;
  u64 done = 0ULL;
  while (done == 0ULL) {
    u64 rf = brep_stepv_parse_ref(desc->buf, desc->len, p, desc->max_slots);
    if (rf == 0ULL) { desc->err_code = 403ULL; return 0ULL; }
    u64 fb_id = rf & 0xFFFFFFFFULL;
    u64 fk = (u64)slots[fb_id].kind;
    if (fk != (u64)STEPK_FOB && fk != (u64)STEPK_FB) { desc->err_code = 404ULL; return 0ULL; }
    if (fk == (u64)STEPK_FOB) { outer_cnt = outer_cnt + 1ULL; }
    u64 lp_id = (u64)slots[fb_id].a0;
    u64 fb_ori = (u64)slots[fb_id].a1;
    u64 lk = (u64)slots[lp_id].kind;
    if (lk == (u64)STEPK_EL) {
      if (brep_stepv_check_edge_loop(desc, lp_id, fb_ori, cs_id, pass_mode) == 0ULL) {
        return 0ULL;
      }
    } else if (lk == (u64)STEPK_VL) {
      u64 vp = (u64)slots[lp_id].a0;
      if (slots[vp].kind != STEPK_VP) { desc->err_code = 405ULL; return 0ULL; }
      u64 cp = (u64)slots[vp].a0;
      if (slots[cp].kind != STEPK_CP || slots[cp].a0 != 3u) {
        desc->err_code = 406ULL; return 0ULL;
      }
    } else {
      desc->err_code = 407ULL; return 0ULL;
    }
    cnt = cnt + 1ULL;
    p = brep_stepv_skip_ws(desc->buf, desc->len, rf >> 32ULL);
    if (p == BREP_STEPV_ERR || p >= desc->len) { desc->err_code = 408ULL; return 0ULL; }
    if ((u64)desc->buf[p] == 44ULL) { p = p + 1ULL; }
    else if ((u64)desc->buf[p] == 41ULL) { done = 1ULL; }
    else { desc->err_code = 409ULL; return 0ULL; }
  }
  if (cnt == 0ULL || outer_cnt > 1ULL) { desc->err_code = 410ULL; return 0ULL; }
  return 1ULL;
}

/* 28. Validate CLOSED_SHELL: 2-pass AIC 511 face validation + exact 2-manifold pairing. */
u64 brep_stepv_check_shell(BrepStepVerifyDesc *desc, u64 cs_id) {
  BrepStepVSlot *slots = desc->slots;
  if (slots[cs_id].kind != STEPK_CS) { desc->err_code = 501ULL; return 0ULL; }
  if (slots[cs_id].aux1 == 1u) { return 1ULL; }
  u64 pass = 0ULL;
  while (pass < 2ULL) {
    u64 p = (u64)slots[cs_id].a2 + 1ULL;
    u64 cnt = 0ULL;
    u64 done = 0ULL;
    while (done == 0ULL) {
      u64 rf = brep_stepv_parse_ref(desc->buf, desc->len, p, desc->max_slots);
      if (rf == 0ULL) { desc->err_code = 502ULL; return 0ULL; }
      u64 af_id = rf & 0xFFFFFFFFULL;
      if (brep_stepv_check_face(desc, af_id, cs_id, pass) == 0ULL) { return 0ULL; }
      cnt = cnt + 1ULL;
      p = brep_stepv_skip_ws(desc->buf, desc->len, rf >> 32ULL);
      if (p == BREP_STEPV_ERR || p >= desc->len) { desc->err_code = 503ULL; return 0ULL; }
      if ((u64)desc->buf[p] == 44ULL) { p = p + 1ULL; }
      else if ((u64)desc->buf[p] == 41ULL) { done = 1ULL; }
      else { desc->err_code = 504ULL; return 0ULL; }
    }
    if (cnt == 0ULL) { desc->err_code = 505ULL; return 0ULL; }
    pass = pass + 1ULL;
  }
  slots[cs_id].aux1 = 1u;
  return 1ULL;
}

/* 29. Validate BREP_WITH_VOIDS void list: AIC 514 WR5 (ORIENTED_CLOSED_SHELL .F. + 2-manifold). */
u64 brep_stepv_check_bwv_voids(BrepStepVerifyDesc *desc, u64 bwv_id) {
  const BrepStepVSlot *slots = desc->slots;
  u64 ms = desc->max_slots;
  u64 vp = (u64)slots[bwv_id].a2 + 1ULL;
  u64 vcnt = 0ULL;
  u64 vdone = 0ULL;
  while (vdone == 0ULL) {
    u64 vrf = brep_stepv_parse_ref(desc->buf, desc->len, vp, ms);
    if (vrf == 0ULL) { desc->err_code = 602ULL; return 0ULL; }
    u64 vid = vrf & 0xFFFFFFFFULL;
    if (slots[vid].kind != STEPK_OCS || slots[vid].a1 != 0u) {
      desc->err_code = 603ULL;
      return 0ULL;
    }
    if (brep_stepv_check_shell(desc, (u64)slots[vid].a0) == 0ULL) { return 0ULL; }
    vcnt = vcnt + 1ULL;
    vp = brep_stepv_skip_ws(desc->buf, desc->len, vrf >> 32ULL);
    if (vp == BREP_STEPV_ERR || vp >= desc->len) { desc->err_code = 604ULL; return 0ULL; }
    if ((u64)desc->buf[vp] == 44ULL) { vp = vp + 1ULL; }
    else if ((u64)desc->buf[vp] == 41ULL) { vdone = 1ULL; }
    else { desc->err_code = 605ULL; return 0ULL; }
  }
  if (vcnt == 0ULL) { desc->err_code = 606ULL; return 0ULL; }
  return 1ULL;
}

/* 30. Validate SDR -> ABSR roots and AIC 514 WR1..WR6. */
u64 brep_stepv_check_roots(BrepStepVerifyDesc *desc) {
  const BrepStepVSlot *slots = desc->slots;
  u64 ms = desc->max_slots;
  u64 sdr_links_absr = 0ULL;
  u64 id = 1ULL;
  while (id < ms) {
    u64 k = (u64)slots[id].kind;
    if (k == (u64)STEPK_APD) {
      u64 ac = (u64)slots[id].a0;
      if (slots[ac].kind != STEPK_APPCTX) { desc->err_code = 613ULL; return 0ULL; }
    } else if (k == (u64)STEPK_SDR) {
      u64 pd = (u64)slots[id].a0;
      u64 rep = (u64)slots[id].a1;
      if (slots[pd].kind != STEPK_PDS) { desc->err_code = 614ULL; return 0ULL; }
      if (slots[rep].kind == STEPK_ABSR) { sdr_links_absr = 1ULL; }
    } else if (k == (u64)STEPK_ABSR) {
      u64 ctx = (u64)slots[id].a0;
      if (slots[ctx].kind != STEPK_CTX3D) { desc->err_code = 615ULL; return 0ULL; }
      u64 p = (u64)slots[id].a2 + 1ULL;
      u64 has_solid = 0ULL;
      u64 done = 0ULL;
      while (done == 0ULL) {
        u64 rf = brep_stepv_parse_ref(desc->buf, desc->len, p, ms);
        if (rf == 0ULL) { desc->err_code = 601ULL; return 0ULL; }
        u64 it = rf & 0xFFFFFFFFULL;
        u64 ik = (u64)slots[it].kind;
        if (ik == (u64)STEPK_MSB) {
          has_solid = 1ULL;
          if (brep_stepv_check_shell(desc, (u64)slots[it].a0) == 0ULL) { return 0ULL; }
        } else if (ik == (u64)STEPK_BWV) {
          has_solid = 1ULL;
          if (brep_stepv_check_shell(desc, (u64)slots[it].a0) == 0ULL) { return 0ULL; }
          if (brep_stepv_check_bwv_voids(desc, it) == 0ULL) { return 0ULL; }
        } else if (ik == (u64)STEPK_MAPPED) {
          has_solid = 1ULL;
          u64 rm = (u64)slots[it].a0;
          if (slots[rm].kind != STEPK_REPMAP || slots[slots[rm].a1].kind != STEPK_ABSR) {
            desc->err_code = 607ULL; return 0ULL;
          }
        } else if (ik != (u64)STEPK_AX2) {
          desc->err_code = 608ULL; return 0ULL;
        }
        p = brep_stepv_skip_ws(desc->buf, desc->len, rf >> 32ULL);
        if (p == BREP_STEPV_ERR || p >= desc->len) { desc->err_code = 609ULL; return 0ULL; }
        if ((u64)desc->buf[p] == 44ULL) { p = p + 1ULL; }
        else if ((u64)desc->buf[p] == 41ULL) { done = 1ULL; }
        else { desc->err_code = 610ULL; return 0ULL; }
      }
      if (has_solid == 0ULL) { desc->err_code = 611ULL; return 0ULL; }
    }
    id = id + 1ULL;
  }
  if (sdr_links_absr == 0ULL) { desc->err_code = 612ULL; return 0ULL; }
  return 1ULL;
}

/* 31. Top-level fail-closed .step-on-disk validator entrypoint. */
u64 brep_step_verify_bytes(BrepStepVerifyDesc *desc) {
  desc->err_code = 0ULL;
  u64 len = desc->len;
  u64 ms = desc->max_slots;
  if (len < 40ULL || len > BREP_STEPV_MAX_LEN || ms < 2ULL || ms > BREP_STEPV_MAX_SLOTS) {
    desc->err_code = 1ULL;
    return BREP_ERR_CERT_FAIL;
  }
  u64 data_pos = brep_stepv_check_header(desc->buf, len, desc->flags);
  if (data_pos == BREP_STEPV_ERR) {
    desc->err_code = 2ULL;
    return BREP_ERR_CERT_FAIL;
  }
  u64 rc1 = brep_stepv_pass1_index(desc, data_pos);
  if (rc1 != BREP_OK) {
    return rc1;
  }
  if (brep_stepv_check_all_refs(desc) == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_stepv_check_roots(desc) == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
"

def brepStepVerifyMod : Module :=
  { fns := brepStepVerify_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.StepVerify
