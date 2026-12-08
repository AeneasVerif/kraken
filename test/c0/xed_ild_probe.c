#include "c0.h"

/* x86-64 Instruction-Length Decoder (ILD) C0 reference probe for Intel XED v2026.08.23
 * differential fuzzing (legacy prefixes, REX, 0F/0F38/0F3A, VEX2/VEX3, ModRM/SIB/disp/imm).
 * Returns instruction length in [1..15], or 0u on truncated / >15-byte / invalid encoding. */
u32 xed_ild_decode_len(const u8 *buf, u64 cap) {
  if (cap == 0ULL) return 0u;
  u64 limit = cap < 15ULL ? cap : 15ULL;
  u64 pos = 0ULL;
  u32 osz = 0u;
  u32 asz = 0u;
  u32 has_lr = 0u;
  u32 has_rex = 0u;
  u32 rex_w = 0u;
  while (pos < limit) {
    u8 p = buf[pos];
    if (p == 0x66u) {
      osz = 1u;
      has_lr = 1u;
      has_rex = 0u;
      rex_w = 0u;
      pos++;
    } else if (p == 0x67u) {
      asz = 1u;
      has_rex = 0u;
      rex_w = 0u;
      pos++;
    } else if (p == 0xF0u || p == 0xF2u || p == 0xF3u) {
      has_lr = 1u;
      has_rex = 0u;
      rex_w = 0u;
      pos++;
    } else if (p == 0x26u || p == 0x2Eu || p == 0x36u || p == 0x3Eu ||
               p == 0x64u || p == 0x65u) {
      has_rex = 0u;
      rex_w = 0u;
      pos++;
    } else if ((p & 0xF0u) == 0x40u) {
      has_rex = 1u;
      rex_w = (u32)((p >> 3) & 1u);
      pos++;
    } else {
      break;
    }
  }
  if (pos >= limit) return 0u;

  u32 vex = 0u;
  u32 map = 0u;
  u8 op = 0u;
  u8 b = buf[pos];
  if (b == 0xC5u) {
    if (has_lr != 0u || has_rex != 0u || pos + 3ULL > limit) return 0u;
    u8 v1 = buf[pos + 1ULL];
    op = buf[pos + 2ULL];
    pos += 3ULL;
    vex = 1u;
    map = 1u;
    osz = ((v1 & 3u) == 1u) ? 1u : 0u;
  } else if (b == 0xC4u) {
    if (has_lr != 0u || has_rex != 0u || pos + 4ULL > limit) return 0u;
    u8 v1 = buf[pos + 1ULL];
    u8 v2 = buf[pos + 2ULL];
    op = buf[pos + 3ULL];
    pos += 4ULL;
    vex = 1u;
    map = (u32)(v1 & 0x1Fu);
    if (map < 1u || map > 3u) return 0u;
    rex_w = (u32)((v2 >> 7) & 1u);
    osz = ((v2 & 3u) == 1u) ? 1u : 0u;
  } else {
    if (b == 0x0Fu) {
      pos++;
      if (pos >= limit) return 0u;
      u8 b2 = buf[pos];
      if (b2 == 0x38u) {
        pos++;
        if (pos >= limit) return 0u;
        map = 2u;
        op = buf[pos];
        pos++;
      } else if (b2 == 0x3Au) {
        pos++;
        if (pos >= limit) return 0u;
        map = 3u;
        op = buf[pos];
        pos++;
      } else {
        map = 1u;
        op = b2;
        pos++;
      }
    } else {
      map = 0u;
      op = b;
      pos++;
    }
  }

  u32 has_modrm = 0u;
  u64 imm = 0ULL;
  u32 test_grp = 0u;
  u64 simmz = (rex_w == 0u && osz != 0u) ? 2ULL : 4ULL;

  if (map == 0u) {
    if ((op >= 0x50u && op <= 0x5Fu) || (op >= 0x90u && op <= 0x99u) ||
        op == 0x9Cu || op == 0x9Du || op == 0x9Eu || op == 0x9Fu ||
        op == 0xC3u || op == 0xC9u || op == 0xCBu || op == 0xCCu || op == 0xCFu ||
        op == 0xF4u || op == 0xF5u || (op >= 0xF8u && op <= 0xFDu) ||
        (op >= 0xA4u && op <= 0xA7u) || (op >= 0xAAu && op <= 0xAFu)) {
      has_modrm = 0u;
      imm = 0ULL;
    } else if (op == 0xEBu || (op >= 0x70u && op <= 0x7Fu) ||
               (op >= 0xE0u && op <= 0xE7u) || op == 0x6Au || op == 0xCDu ||
               op == 0xA8u || (op >= 0xB0u && op <= 0xB7u) ||
               ((op & 0xC7u) == 0x04u)) {
      has_modrm = 0u;
      imm = 1ULL;
    } else if (op == 0xC2u || op == 0xCAu) {
      has_modrm = 0u;
      imm = 2ULL;
    } else if (op == 0xC8u) {
      has_modrm = 0u;
      imm = 3ULL;
    } else if (op == 0xE8u || op == 0xE9u) {
      has_modrm = 0u;
      imm = 4ULL;
    } else if (op == 0x68u || op == 0xA9u || ((op & 0xC7u) == 0x05u)) {
      has_modrm = 0u;
      imm = simmz;
    } else if (op >= 0xB8u && op <= 0xBFu) {
      has_modrm = 0u;
      imm = (rex_w != 0u) ? 8ULL : simmz;
    } else if (op >= 0xA0u && op <= 0xA3u) {
      has_modrm = 0u;
      imm = (asz != 0u) ? 4ULL : 8ULL;
    } else if (op == 0x80u || op == 0x83u || op == 0xC0u || op == 0xC1u ||
               op == 0xC6u || op == 0x6Bu) {
      has_modrm = 1u;
      imm = 1ULL;
    } else if (op == 0x81u || op == 0xC7u || op == 0x69u) {
      has_modrm = 1u;
      imm = simmz;
    } else if (op == 0xF6u) {
      has_modrm = 1u;
      test_grp = 1u;
    } else if (op == 0xF7u) {
      has_modrm = 1u;
      test_grp = 2u;
    } else if (((op & 0xC4u) == 0x00u) || op == 0x63u ||
               (op >= 0x84u && op <= 0x8Fu) ||
               (op >= 0xD0u && op <= 0xD3u) || op == 0xFEu || op == 0xFFu) {
      has_modrm = 1u;
      imm = 0ULL;
    } else {
      return 0u;
    }
  } else if (map == 1u) {
    if (vex != 0u && op == 0x77u) {
      has_modrm = 0u;
      imm = 0ULL;
    } else if (vex == 0u &&
               ((op >= 0x05u && op <= 0x09u) || op == 0x0Bu || op == 0x0Eu ||
                (op >= 0x30u && op <= 0x35u) || op == 0x37u || op == 0x77u ||
                (op >= 0xA0u && op <= 0xA2u) || (op >= 0xA8u && op <= 0xAAu) ||
                (op >= 0xC8u && op <= 0xCFu))) {
      has_modrm = 0u;
      imm = 0ULL;
    } else if (vex == 0u && (op == 0x04u || op == 0x0Au || op == 0x0Cu || op == 0x0Fu ||
                             (op >= 0x24u && op <= 0x27u) || op == 0x36u || op == 0x39u ||
                             (op >= 0x3Bu && op <= 0x3Fu) || op == 0x7Au || op == 0x7Bu)) {
      return 0u;
    } else if (vex == 0u && (op >= 0x80u && op <= 0x8Fu)) {
      has_modrm = 0u;
      imm = 4ULL;
    } else if ((op >= 0x70u && op <= 0x73u) || op == 0xA4u || op == 0xACu ||
               op == 0xBAu || op == 0xC2u || (op >= 0xC4u && op <= 0xC6u)) {
      has_modrm = 1u;
      imm = 1ULL;
    } else {
      has_modrm = 1u;
      imm = 0ULL;
    }
  } else if (map == 2u) {
    has_modrm = 1u;
    imm = 0ULL;
  } else {
    has_modrm = 1u;
    imm = 1ULL;
  }

  u64 disp = 0ULL;
  if (has_modrm != 0u) {
    if (pos >= limit) return 0u;
    u8 modrm = buf[pos];
    pos++;
    u32 mod = (u32)((modrm >> 6) & 3u);
    u32 reg = (u32)((modrm >> 3) & 7u);
    u32 rm = (u32)(modrm & 7u);
    if (test_grp == 1u && reg <= 1u) {
      imm = 1ULL;
    } else if (test_grp == 2u && reg <= 1u) {
      imm = simmz;
    }
    if (mod != 3u) {
      if (rm == 4u) {
        if (pos >= limit) return 0u;
        u8 sib = buf[pos];
        pos++;
        if (mod == 0u && (sib & 7u) == 5u) {
          disp = 4ULL;
        }
      } else if (mod == 0u && rm == 5u) {
        disp = 4ULL;
      }
      if (mod == 1u) {
        disp = 1ULL;
      } else if (mod == 2u) {
        disp = 4ULL;
      }
    }
  }

  u64 total = pos + disp + imm;
  if (total > limit || total > 15ULL) return 0u;
  return (u32)total;
}
