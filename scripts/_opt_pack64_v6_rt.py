"""Internal V6 C-engine templates for `scripts/opt_pack64_c.py` (100% pure bytecode)."""

_V6_RAW_DECODE_AND_LIVE_C = r"""
/* ======================== V6 RAW DECODER + PER-FN LIVENESS + LAZY INLINER ======================== */

enum RawTag {
    RT_ADDM = 0, RT_SUBM = 1, RT_MULM = 2, RT_NEGM = 3,
    RT_AND = 4, RT_OR = 5, RT_XOR = 6, RT_NOTM = 7,
    RT_SHLM = 8, RT_LSHR = 9, RT_ASHR = 10, RT_ROTL = 11, RT_ROTR = 12,
    RT_ADDI = 13, RT_SUBI = 14, RT_MULI = 15, RT_ANDI = 16, RT_ORI = 17, RT_XORI = 18,
    RT_SHLI = 19, RT_LSHRI = 20, RT_ASHRI = 21, RT_ROTLI = 22, RT_ROTRI = 23,
    RT_MOV = 24, RT_MOVI = 25, RT_CMP = 26, RT_CMPI = 27, RT_SELECT = 28,
    RT_ZEXT = 29, RT_SEXT = 30, RT_TRUNC = 31,
    RT_ADDC = 32, RT_SUBB = 33, RT_UMULW = 34, RT_SMULW = 35,
    RT_UDIV = 36, RT_SDIV = 37, RT_UREM = 38, RT_SREM = 39, RT_UDIV0 = 40, RT_SDIV0 = 41,
    RT_CLZ = 42, RT_CTZ = 43, RT_POPCNT = 44, RT_BSWAP = 45,
    RT_LD1 = 46, RT_LD2 = 47, RT_LD4 = 48, RT_LD8 = 49, RT_LDBOOL = 50,
    RT_ST1 = 51, RT_ST2 = 52, RT_ST4 = 53, RT_ST8 = 54,
    RT_JMP = 55, RT_JNZ = 56, RT_CALL = 57, RT_RET = 58, RT_TRAP = 59,
    RT_LD4X = 60, RT_ST4X = 61, RT_LD1X = 62, RT_ST1X = 63, RT_LD8D = 64, RT_ST8D = 65,
    RT_JEQ = 66, RT_JNE = 67, RT_JULT = 68, RT_JUGE = 69,
    RT_JEQI = 70, RT_JNEI = 71, RT_JTST = 72, RT_JNTST = 73,
    RT_JVGT = 74, RT_JVGE = 75, RT_JSGT8 = 76, RT_JSLT8 = 77, RT_INCJLT = 78,
    RT_LIMB_KERN = 79, RT_COUNT = 80
};

typedef struct RawOp {
    uint8_t tag, aux1, aux2, orig_op;
    uint16_t s0, s1, s2, s3, s4;
    uint32_t tgt;
    uint64_t imm, mask;
} RawOp;

typedef struct RawFn {
    uint32_t entry, code_len;
    uint16_t arity, ret_count, num_slots;
} RawFn;

typedef struct RawProg {
    RawOp *ops; size_t n_ops;
    RawFn *fns; size_t n_fns;
    uint8_t *is_target;
    int32_t *op_kernel; V6StdKernel *kernels; size_t n_kernels;
} RawProg;

typedef struct Live256 { uint64_t w[4]; } Live256;
static inline void lv_set(Live256 *lv, uint16_t s) { if (s < 256) lv->w[s >> 6] |= (1ULL << (s & 63)); }
static inline int lv_get(const Live256 *lv, uint16_t s) { return (s < 256) ? (int)((lv->w[s >> 6] >> (s & 63)) & 1ULL) : 1; }
static inline int lv_or_into(Live256 *dst, const Live256 *src) {
    uint64_t ch = 0;
    for (int k = 0; k < 4; k++) { uint64_t nw = dst->w[k] | src->w[k]; ch |= (nw ^ dst->w[k]); dst->w[k] = nw; }
    return ch != 0;
}

static inline uint16_t rd16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }
static inline uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline void wr16(uint8_t *p, uint16_t v) { memcpy(p, &v, 2); }
static inline void wr32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static inline void wr64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static inline int16_t  p_i16(const uint8_t *p) { int16_t  v; memcpy(&v, p, 2); return v; }
static inline uint32_t p_u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline int32_t  p_i32(const uint8_t *p) { int32_t  v; memcpy(&v, p, 4); return v; }
static inline uint64_t p_u64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline void put_u32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static inline void put_i32(uint8_t *p, int32_t v)  { memcpy(p, &v, 4); }
static inline void put_i16(uint8_t *p, int16_t v)  { memcpy(p, &v, 2); }
static inline void put_u64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static inline int64_t vm_sext64(uint8_t sh, uint64_t x) { return ((int64_t)(x << (sh & 63))) >> (sh & 63); }
static inline uint64_t vm_eval_cmp(uint8_t o, uint8_t sh, uint64_t a, uint64_t b) {
    switch (o) {
        case 0: return a == b; case 1: return a != b;
        case 2: return a < b;  case 3: return a <= b;
        case 4: return b < a;  case 5: return b <= a;
        case 6: return vm_sext64(sh, a) < vm_sext64(sh, b);
        case 7: return vm_sext64(sh, a) <= vm_sext64(sh, b);
        case 8: return vm_sext64(sh, b) < vm_sext64(sh, a);
        case 9: return vm_sext64(sh, b) <= vm_sext64(sh, a);
        default: return 0;
    }
}

static inline uint8_t unsuper_first_op(uint8_t op) {
    switch (op) {
        case 2: case 5: case 7: case 14: return 29;
        case 8: case 33: return 17;
        case 15: case 53: return 12;
        case 19: case 20: case 52: return 11;
        case 23: return 78;
        case 24: case 43: case 55: return 10;
        case 30: case 38: case 40: case 54: case 60: case 64: case 73: return 9;
        case 36: return 16;
        case 49: case 59: return 42;
        case 56: return 74;
        case 62: case 63: case 76: return 4;
        case 69: return 25;
        case 71: return 21;
        case 79: return 66;
        default: return op;
    }
}
static inline int raw_is_branch(uint8_t tag) { return tag == RT_JMP || tag == RT_JNZ || (tag >= RT_JEQ && tag <= RT_INCJLT) || tag == RT_LIMB_KERN; }
static inline int raw_is_bb_end(uint8_t tag) { return raw_is_branch(tag) || tag == RT_RET || tag == RT_TRAP || tag == RT_CALL; }
static inline int raw_is_uncond_end(uint8_t tag) { return tag == RT_JMP || tag == RT_RET || tag == RT_TRAP || tag == RT_CALL || tag == RT_LIMB_KERN; }

static void decode_cold_instr(lean_object *ins, RawOp *r) {
    unsigned tag = lean_obj_tag(ins);
    r->tag = (uint8_t)tag;
    switch (tag) {
        case RT_ADDM: case RT_SUBM: case RT_MULM:
            r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->s2 = lean_ctor_get_uint16(ins, 12); break;
        case RT_NEGM: case RT_NOTM: case RT_TRUNC: case RT_LD1: case RT_LD2: case RT_LD4: case RT_LD8:
            r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); break;
        case RT_AND: case RT_OR: case RT_XOR: case RT_UDIV: case RT_UREM: case RT_UDIV0:
            r->s0 = lean_ctor_get_uint16(ins, 0); r->s1 = lean_ctor_get_uint16(ins, 2); r->s2 = lean_ctor_get_uint16(ins, 4); break;
        case RT_SHLM: case RT_ASHR: case RT_ROTL: case RT_ROTR: case RT_SDIV: case RT_SREM: case RT_SDIV0:
            r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->s2 = lean_ctor_get_uint16(ins, 12); r->aux1 = lean_ctor_get_uint8(ins, 14); break;
        case RT_LSHR:
            r->s0 = lean_ctor_get_uint16(ins, 0); r->s1 = lean_ctor_get_uint16(ins, 2); r->s2 = lean_ctor_get_uint16(ins, 4); r->aux1 = lean_ctor_get_uint8(ins, 6); break;
        case RT_ADDI: case RT_SUBI: case RT_MULI:
            r->imm = lean_ctor_get_uint64(ins, 0); r->mask = lean_ctor_get_uint64(ins, 8); r->s0 = lean_ctor_get_uint16(ins, 16); r->s1 = lean_ctor_get_uint16(ins, 18); break;
        case RT_ANDI: case RT_ORI: case RT_XORI:
            r->imm = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); break;
        case RT_SHLI: case RT_SEXT:
            r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->aux1 = lean_ctor_get_uint8(ins, 12); break;
        case RT_LSHRI: case RT_CLZ: case RT_CTZ: case RT_BSWAP:
            r->s0 = lean_ctor_get_uint16(ins, 0); r->s1 = lean_ctor_get_uint16(ins, 2); r->aux1 = lean_ctor_get_uint8(ins, 4); break;
        case RT_ASHRI: case RT_ROTLI: case RT_ROTRI:
            r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->aux1 = lean_ctor_get_uint8(ins, 12); r->aux2 = lean_ctor_get_uint8(ins, 13); break;
        case RT_MOV: case RT_ZEXT: case RT_POPCNT: case RT_LDBOOL: case RT_ST1: case RT_ST2: case RT_ST4: case RT_ST8:
            r->s0 = lean_ctor_get_uint16(ins, 0); r->s1 = lean_ctor_get_uint16(ins, 2); break;
        case RT_MOVI: r->imm = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); break;
        case RT_CMP: r->s0 = lean_ctor_get_uint16(ins, 0); r->s1 = lean_ctor_get_uint16(ins, 2); r->s2 = lean_ctor_get_uint16(ins, 4); r->aux1 = lean_ctor_get_uint8(ins, 6); r->aux2 = lean_ctor_get_uint8(ins, 7); break;
        case RT_CMPI: r->imm = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->aux1 = lean_ctor_get_uint8(ins, 12); r->aux2 = lean_ctor_get_uint8(ins, 13); break;
        case RT_SELECT: r->s0 = lean_ctor_get_uint16(ins, 0); r->s1 = lean_ctor_get_uint16(ins, 2); r->s2 = lean_ctor_get_uint16(ins, 4); r->s3 = lean_ctor_get_uint16(ins, 6); break;
        case RT_ADDC: r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->s2 = lean_ctor_get_uint16(ins, 12); r->s3 = lean_ctor_get_uint16(ins, 14); r->s4 = lean_ctor_get_uint16(ins, 16); r->aux1 = lean_ctor_get_uint8(ins, 18); break;
        case RT_SUBB: r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->s2 = lean_ctor_get_uint16(ins, 12); r->s3 = lean_ctor_get_uint16(ins, 14); r->s4 = lean_ctor_get_uint16(ins, 16); break;
        case RT_UMULW: r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->s2 = lean_ctor_get_uint16(ins, 12); r->s3 = lean_ctor_get_uint16(ins, 14); r->aux1 = lean_ctor_get_uint8(ins, 16); break;
        case RT_SMULW: r->mask = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->s2 = lean_ctor_get_uint16(ins, 12); r->s3 = lean_ctor_get_uint16(ins, 14); r->aux1 = lean_ctor_get_uint8(ins, 16); r->aux2 = lean_ctor_get_uint8(ins, 17); break;
        case RT_JMP: r->tgt = lean_ctor_get_uint32(ins, 0); break;
        case RT_JNZ: case RT_JSGT8: case RT_JSLT8: r->tgt = lean_ctor_get_uint32(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 4); break;
        case RT_CALL: r->tgt = lean_ctor_get_uint32(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 4); r->s1 = lean_ctor_get_uint16(ins, 6); break;
        case RT_RET: r->s0 = lean_ctor_get_uint16(ins, 0); break;
        case RT_TRAP: break;
        case RT_LD4X: case RT_LD1X: r->imm = lean_ctor_get_uint64(ins, 0); r->mask = lean_ctor_get_uint64(ins, 8); r->s0 = lean_ctor_get_uint16(ins, 16); r->s1 = lean_ctor_get_uint16(ins, 18); r->s2 = lean_ctor_get_uint16(ins, 20); break;
        case RT_ST4X: case RT_ST1X: r->imm = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); r->s2 = lean_ctor_get_uint16(ins, 12); break;
        case RT_LD8D: r->imm = lean_ctor_get_uint64(ins, 0); r->mask = lean_ctor_get_uint64(ins, 8); r->s0 = lean_ctor_get_uint16(ins, 16); r->s1 = lean_ctor_get_uint16(ins, 18); break;
        case RT_ST8D: r->imm = lean_ctor_get_uint64(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 8); r->s1 = lean_ctor_get_uint16(ins, 10); break;
        case RT_JEQ: case RT_JNE: case RT_JULT: case RT_JUGE: case RT_JVGT: case RT_JVGE: case RT_INCJLT:
            r->tgt = lean_ctor_get_uint32(ins, 0); r->s0 = lean_ctor_get_uint16(ins, 4); r->s1 = lean_ctor_get_uint16(ins, 6); break;
        case RT_JEQI: case RT_JNEI: case RT_JTST: case RT_JNTST:
            r->imm = lean_ctor_get_uint64(ins, 0); r->tgt = lean_ctor_get_uint32(ins, 8); r->s0 = lean_ctor_get_uint16(ins, 12); break;
        default: abort();
    }
}

static void decode_one_raw_op(const V6Src *src, uint32_t fn_ent, uint32_t fn_end, uint32_t abs_pc,
                              uint8_t dirty_ok, RawOp *r, uint8_t *out_natdiv) {
    const uint8_t *p = src->wb + (size_t)abs_pc * 8, *cb = src->cb;
    uint8_t orig = p[0], op = unsuper_first_op(orig);
    uint8_t b1 = p[1], b2 = p[2], b3 = p[3], b4 = p[4], b5 = p[5];
    uint32_t imm32 = rd32(p + 4), br_tgt = P64_IS_PC_BYTE ? (imm32 >> 3) : imm32;
    memset(r, 0, sizeof(*r)); r->orig_op = orig;
    switch (op) {
        case 0:   r->tag = RT_JULT;  r->s0 = b1; r->s1 = b2; r->tgt = br_tgt; break;
        case 1:   r->tag = RT_JEQI;  r->s0 = b1; r->imm = b2; r->tgt = br_tgt; break;
        case 3:   r->tag = RT_JUGE;  r->s0 = b1; r->s1 = b2; r->tgt = br_tgt; break;
        case 4:   r->tag = RT_LD4X;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->imm = imm32; r->mask = 0xffffffffULL; break;
        case 6:   r->tag = RT_ST4;   r->s0 = b1; r->s1 = b2; break;
        case 9:   r->tag = RT_ADDM;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->mask = ~0ULL; break;
        case 10:  r->tag = RT_MOVI;  r->s0 = b1; r->imm = imm32; break;
        case 11:  r->tag = RT_ADDI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; r->mask = ~0ULL; break;
        case 12:  r->tag = RT_LSHRI; r->s0 = b1; r->s1 = b2; r->aux1 = b3; break;
        case 13:  r->tag = RT_JNZ;   r->s0 = b1; r->tgt = br_tgt; break;
        case 16:  r->tag = RT_MOV;   r->s0 = b1; r->s1 = b2; break;
        case 17:  r->tag = RT_ADDI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; r->mask = 0xffffffffULL; break;
        case 18:  r->tag = RT_LD8D;  r->s0 = b1; r->s1 = b2; r->imm = imm32; r->mask = ~0ULL; break;
        case 21:  r->tag = RT_SHLI;  r->s0 = b1; r->s1 = b2; r->aux1 = b3; r->mask = 0xffffffffULL; break;
        case 22:  r->tag = RT_ST4X;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->imm = imm32; break;
        case 25:  r->tag = RT_LD4;   r->s0 = b1; r->s1 = b2; r->mask = 0xffffffffULL; break;
        case 26:  r->tag = RT_ANDI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; break;
        case 27:  r->tag = RT_JNEI;  r->s0 = b1; r->imm = b2; r->tgt = br_tgt; break;
        case 28:  r->tag = RT_LD8;   r->s0 = b1; r->s1 = b2; r->mask = ~0ULL; break;
        case 29:  r->tag = RT_SHLI;  r->s0 = b1; r->s1 = b2; r->aux1 = b3; r->mask = ~0ULL; break;
        case 31:  r->tag = RT_XORI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; break;
        case 32:  r->tag = RT_OR;    r->s0 = b1; r->s1 = b2; r->s2 = b3; break;
        case 34:  r->tag = RT_JNEI;  r->s0 = b1; r->imm = rd64(cb + (size_t)b2 * 8); r->tgt = br_tgt; break;
        case 35:  r->tag = RT_JEQ;   r->s0 = b1; r->s1 = b2; r->tgt = br_tgt; break;
        case 37:  r->tag = RT_TRUNC; r->s0 = b1; r->s1 = b2; r->mask = 0xffffffffULL; break;
        case 39:  r->tag = RT_SUBI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; r->mask = ~0ULL; break;
        case 41:  r->tag = RT_LD1;   r->s0 = b1; r->s1 = b2; r->mask = 0xffULL; break;
        case 42:  r->tag = RT_ST8;   r->s0 = b1; r->s1 = b2; break;
        case 44:  r->tag = RT_XOR;   r->s0 = b1; r->s1 = b2; r->s2 = b3; break;
        case 45:  r->tag = RT_JMP;   r->tgt = br_tgt; break;
        case 46:  r->tag = RT_JNE;   r->s0 = b1; r->s1 = b2; r->tgt = br_tgt; break;
        case 47:  r->tag = RT_MULI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; r->mask = 0xffffffffULL; break;
        case 48:  r->tag = RT_AND;   r->s0 = b1; r->s1 = b2; r->s2 = b3; break;
        case 50:  r->tag = RT_JTST;  r->s0 = b1; r->imm = rd64(cb + (size_t)b2 * 8); r->tgt = br_tgt; break;
        case 51:  r->tag = RT_ADDM;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->mask = 0xffffffffULL; break;
        case 57:  r->tag = RT_MULI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; r->mask = ~0ULL; break;
        case 58:  r->tag = RT_SUBI;  r->s0 = b1; r->s1 = b2; r->imm = imm32; r->mask = 0xffffffffULL; break;
        case 61:  r->tag = RT_JTST;  r->s0 = b1; r->imm = b2; r->tgt = br_tgt; break;
        case 65:  r->tag = RT_SUBM;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->mask = ~0ULL; break;
        case 66:  r->tag = RT_LD1X;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->imm = imm32; r->mask = 0xffULL; break;
        case 67:  r->tag = RT_JEQI;  r->s0 = b1; r->imm = rd64(cb + (size_t)b2 * 8); r->tgt = br_tgt; break;
        case 68:  r->tag = RT_RET;   r->s0 = b1; break;
        case 70:  r->tag = RT_CALL;  r->tgt = imm32; r->s0 = b1; r->s1 = b2; break;
        case 72:  r->tag = RT_JNTST; r->s0 = b1; r->imm = b2; r->tgt = br_tgt; break;
        case 74:  r->tag = RT_CMPI;  r->aux1 = 5; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 75:  r->tag = RT_ORI;   r->s0 = b1; r->s1 = b2; r->imm = imm32; break;
        case 77:  r->tag = RT_ST1;   r->s0 = b1; r->s1 = b2; break;
        case 78:  r->tag = RT_CMPI;  r->aux1 = 2; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 80:  r->tag = RT_MULM;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->mask = ~0ULL; break;
        case 81:  r->tag = RT_LSHR;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux1 = 64; break;
        case 82:  r->tag = RT_ANDI;  r->s0 = b1; r->s1 = b2; r->imm = rd64(cb + (size_t)(uint16_t)imm32 * 8); break;
        case 83:  r->tag = RT_SHLM;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux1 = 64; r->mask = ~0ULL; break;
        case 84:  r->tag = RT_SUBM;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->mask = 0xffffffffULL; break;
        case 85:  r->tag = RT_ADDC;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->s3 = b4; r->s4 = b5; r->aux1 = 64; r->mask = ~0ULL; break;
        case 86:  r->tag = RT_CMPI;  r->aux1 = 5; r->s0 = b1; r->s1 = b2; r->imm = rd64(cb + (size_t)b3 * 8); r->aux2 = b4; break;
        case 87:  r->tag = RT_MOVI;  r->s0 = b1; r->imm = rd64(cb + (size_t)(uint16_t)imm32 * 8); break;
        case 88:  r->tag = RT_CMPI;  r->aux1 = 9; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = 56; break;
        case 89:  r->tag = RT_UMULW; r->s0 = b1; r->s1 = b2; r->s2 = b3; r->s3 = b4; r->aux1 = 64; r->mask = ~0ULL; break;
        case 90:  r->tag = RT_CMPI;  r->aux1 = 0; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 91:  r->tag = RT_JVGE;  r->s0 = b1; r->s1 = b2; r->tgt = br_tgt; break;
        case 92:  r->tag = RT_ORI;   r->s0 = b1; r->s1 = b2; r->imm = rd64(cb + (size_t)(uint16_t)imm32 * 8); break;
        case 93:  r->tag = RT_NOTM;  r->s0 = b1; r->s1 = b2; r->mask = ~0ULL; break;
        case 94:  r->tag = RT_CMPI;  r->aux1 = 1; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 95:  r->tag = RT_ST8D;  r->s0 = b1; r->s1 = b2; r->imm = imm32; break;
        case 96:  r->tag = RT_TRUNC; r->s0 = b1; r->s1 = b2; r->mask = 0xffULL; break;
        case 97:  r->tag = RT_JNTST; r->s0 = b1; r->imm = rd64(cb + (size_t)b2 * 8); r->tgt = br_tgt; break;
        case 98:  r->tag = RT_JSLT8; r->s0 = b1; r->tgt = br_tgt; break;
        case 99:  r->tag = RT_CMPI;  r->aux1 = 2; r->s0 = b1; r->s1 = b2; r->imm = rd64(cb + (size_t)b3 * 8); r->aux2 = b4; break;
        case 100: r->tag = RT_CMP;   r->aux1 = 0; r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux2 = b4; break;
        case 101: r->tag = RT_CMPI;  r->aux1 = 6; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = 0; break;
        case 102: r->tag = RT_ST1X;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->imm = imm32; break;
        case 103: r->tag = RT_INCJLT;r->s0 = b1; r->s1 = b2; r->tgt = br_tgt; break;
        case 104: r->tag = RT_CMP;   r->aux1 = 5; r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux2 = b4; break;
        case 105: r->tag = RT_CMP;   r->aux1 = 4; r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux2 = b4; break;
        case 106: r->tag = RT_CMP;   r->aux1 = 3; r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux2 = b4; break;
        case 107: r->tag = RT_SUBB;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->s3 = b4; r->s4 = b5; r->mask = ~0ULL; break;
        case 108: r->tag = RT_CMPI;  r->aux1 = 3; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 109: r->tag = RT_CMPI;  r->aux1 = 4; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 110: r->tag = RT_CMP;   r->aux1 = 2; r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux2 = b4; break;
        case 111: r->tag = RT_CMP;   r->aux1 = 1; r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux2 = b4; break;
        case 112: r->tag = RT_JVGT;  r->s0 = b1; r->s1 = b2; r->tgt = br_tgt; break;
        case 113: r->tag = RT_JSGT8; r->s0 = b1; r->tgt = br_tgt; break;
        case 114: r->tag = RT_ADDI;  r->s0 = b1; r->s1 = b2; r->imm = rd64(cb + (size_t)(uint16_t)imm32 * 8); r->mask = ~0ULL; break;
        case 115: r->tag = RT_MULI;  r->s0 = b1; r->s1 = b2; r->imm = rd64(cb + (size_t)(uint16_t)imm32 * 8); r->mask = ~0ULL; break;
        case 116: r->tag = RT_SUBI;  r->s0 = b1; r->s1 = b2; r->imm = rd64(cb + (size_t)(uint16_t)imm32 * 8); r->mask = ~0ULL; break;
        case 117: r->tag = RT_SEXT;  r->s0 = b1; r->s1 = b2; r->aux1 = b3; r->mask = ~0ULL; break;
        case 118: r->tag = RT_ASHRI; r->s0 = b1; r->s1 = b2; r->aux1 = b3; r->aux2 = b4; r->mask = ~0ULL; break;
        case 119: r->tag = RT_NEGM;  r->s0 = b1; r->s1 = b2; r->mask = ~0ULL; break;
        case 120: r->tag = RT_SHLM;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux1 = 32; r->mask = 0xffffffffULL; break;
        case 121: r->tag = RT_LSHR;  r->s0 = b1; r->s1 = b2; r->s2 = b3; r->aux1 = 32; break;
        case 122: r->tag = RT_NOTM;  r->s0 = b1; r->s1 = b2; r->mask = 0xffffffffULL; break;
        case 123: r->tag = RT_CMPI;  r->aux1 = 6; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 124: r->tag = RT_CMPI;  r->aux1 = 7; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 125: r->tag = RT_CMPI;  r->aux1 = 8; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 126: r->tag = RT_CMPI;  r->aux1 = 9; r->s0 = b1; r->s1 = b2; r->imm = imm32; r->aux2 = b3; break;
        case 128:
            if (dirty_ok && src->limbs_arr && (size_t)b1 < lean_array_size(src->limbs_arr)) {
                lean_object *desc = lean_array_uget_borrowed(src->limbs_arr, b1);
                lean_object *sA = lean_ctor_get(desc, 0), *sB = lean_ctor_get(desc, 1), *ex_o = lean_ctor_get(desc, 4);
                uint16_t sOut = lean_ctor_get_uint16(desc, sizeof(void*)*5);
                uint16_t sIdx = lean_ctor_get_uint16(desc, sizeof(void*)*5 + 2);
                uint16_t sLim = lean_ctor_get_uint16(desc, sizeof(void*)*5 + 4);
                uint16_t sCar = lean_ctor_get_uint16(desc, sizeof(void*)*5 + 6);
                uint8_t lop = lean_ctor_get_uint8(desc, sizeof(void*)*5 + 8);
                uint8_t lrot = lean_ctor_get_uint8(desc, sizeof(void*)*5 + 9);
                uint8_t kA = (uint8_t)lean_obj_tag(sA), kB = (uint8_t)lean_obj_tag(sB);
                uint16_t pA = kA ? lean_ctor_get_uint16(sA, 0) : 0, lA = (kA == 2) ? lean_ctor_get_uint16(sA, 2) : 0;
                uint16_t pB = kB ? lean_ctor_get_uint16(sB, 0) : 0, lB = (kB == 2) ? lean_ctor_get_uint16(sB, 2) : 0;
                if (lean_is_scalar(ex_o)) {
                    size_t ex_off = lean_unbox(ex_o);
                    if (ex_off <= (size_t)(fn_end - fn_ent) && sOut < 250 && sIdx < 250 && sLim < 250 &&
                        sCar < 250 && pA < 250 && lA < 250 && pB < 250 && lB < 250) {
                        r->tag = RT_LIMB_KERN; r->s0 = sIdx; r->s1 = sLim; r->s2 = sOut; r->s3 = sCar;
                        r->aux1 = (uint8_t)((lop & 1) | ((lrot & 1) << 1) | ((kA & 3) << 2) | ((kB & 3) << 4));
                        r->imm = (uint64_t)pA | ((uint64_t)lA << 16) | ((uint64_t)pB << 32) | ((uint64_t)lB << 48);
                        r->tgt = fn_ent + (uint32_t)ex_off;
                        return;
                    }
                }
            }
            decode_cold_instr(lean_array_uget_borrowed(src->cold_arr, imm32), r); break;
        case 129:
            if (abs_pc == fn_ent && out_natdiv) *out_natdiv = 1;
            decode_cold_instr(lean_array_uget_borrowed(src->cold_arr, imm32), r); break;
        case 130: case 131: case 132: case 133: case 134: case 135: case 255:
            decode_cold_instr(lean_array_uget_borrowed(src->cold_arr, imm32), r); break;
        default: abort();
    }
}

static inline void raw_op_defs_uses(const RawProg *rp, const RawOp *r, Live256 *defs, Live256 *uses) {
    memset(defs, 0, sizeof(*defs)); memset(uses, 0, sizeof(*uses));
    switch (r->tag) {
        case RT_ADDM: case RT_SUBM: case RT_MULM: case RT_AND: case RT_OR: case RT_XOR:
        case RT_SHLM: case RT_LSHR: case RT_ASHR: case RT_ROTL: case RT_ROTR:
        case RT_CMP: case RT_UDIV: case RT_SDIV: case RT_UREM: case RT_SREM: case RT_UDIV0: case RT_SDIV0:
        case RT_LD4X: case RT_LD1X:
            lv_set(defs, r->s0); lv_set(uses, r->s1); lv_set(uses, r->s2); break;
        case RT_NEGM: case RT_NOTM: case RT_ADDI: case RT_SUBI: case RT_MULI: case RT_ANDI: case RT_ORI: case RT_XORI:
        case RT_SHLI: case RT_LSHRI: case RT_ASHRI: case RT_ROTLI: case RT_ROTRI:
        case RT_MOV: case RT_ZEXT: case RT_SEXT: case RT_TRUNC: case RT_CMPI:
        case RT_CLZ: case RT_CTZ: case RT_POPCNT: case RT_BSWAP:
        case RT_LD1: case RT_LD2: case RT_LD4: case RT_LD8: case RT_LDBOOL: case RT_LD8D:
            lv_set(defs, r->s0); lv_set(uses, r->s1); break;
        case RT_MOVI: lv_set(defs, r->s0); break;
        case RT_SELECT: lv_set(defs, r->s0); lv_set(uses, r->s1); lv_set(uses, r->s2); lv_set(uses, r->s3); break;
        case RT_ADDC: case RT_SUBB:
            lv_set(defs, r->s0); lv_set(defs, r->s1); lv_set(uses, r->s2); lv_set(uses, r->s3); lv_set(uses, r->s4); break;
        case RT_UMULW: case RT_SMULW:
            lv_set(defs, r->s0); lv_set(defs, r->s1); lv_set(uses, r->s2); lv_set(uses, r->s3); break;
        case RT_ST1: case RT_ST2: case RT_ST4: case RT_ST8: case RT_ST8D:
            lv_set(uses, r->s0); lv_set(uses, r->s1); break;
        case RT_ST4X: case RT_ST1X: lv_set(uses, r->s0); lv_set(uses, r->s1); lv_set(uses, r->s2); break;
        case RT_JNZ: case RT_JEQI: case RT_JNEI: case RT_JTST: case RT_JNTST: case RT_JSGT8: case RT_JSLT8:
            lv_set(uses, r->s0); break;
        case RT_JEQ: case RT_JNE: case RT_JULT: case RT_JUGE: case RT_JVGT: case RT_JVGE:
            lv_set(uses, r->s0); lv_set(uses, r->s1); break;
        case RT_INCJLT: lv_set(defs, r->s0); lv_set(uses, r->s0); lv_set(uses, r->s1); break;
        case RT_CALL:
            if (r->tgt < rp->n_fns) {
                for (uint16_t k = 0; k < rp->fns[r->tgt].ret_count; k++) lv_set(defs, r->s1 + k);
                for (uint16_t k = 0; k < rp->fns[r->tgt].arity; k++) lv_set(uses, r->s0 + k);
            }
            break;
        case RT_RET: for (uint16_t k = 0; k < 4; k++) lv_set(uses, r->s0 + k); break;
        case RT_LIMB_KERN: {
            uint8_t kA = (r->aux1 >> 2) & 3, kB = (r->aux1 >> 4) & 3;
            lv_set(defs, r->s0); lv_set(defs, r->s3);
            lv_set(uses, r->s0); lv_set(uses, r->s1); lv_set(uses, r->s2); lv_set(uses, r->s3);
            if (kA >= 1) lv_set(uses, (uint16_t)(r->imm & 0xffffU));
            if (kA == 2) lv_set(uses, (uint16_t)((r->imm >> 16) & 0xffffU));
            if (kB >= 1) lv_set(uses, (uint16_t)((r->imm >> 32) & 0xffffU));
            if (kB == 2) lv_set(uses, (uint16_t)((r->imm >> 48) & 0xffffU));
            break;
        }
        default: break;
    }
}

static Live256 *compute_liveness_fn(const RawProg *rp, uint16_t fn_rc) {
    size_t n = rp->n_ops;
    Live256 *live_out = (Live256 *)calloc(n + 1, sizeof(Live256));
    if (n == 0) return live_out;
    uint32_t *bb_s = (uint32_t *)malloc((n + 1) * sizeof(uint32_t));
    uint32_t *bb_e = (uint32_t *)malloc((n + 1) * sizeof(uint32_t));
    uint32_t *pc_to_bb = (uint32_t *)malloc((n + 1) * sizeof(uint32_t));
    size_t nbb = 0;
    for (uint32_t p = 0; p < (uint32_t)n; ) {
        uint32_t st = p; pc_to_bb[p] = (uint32_t)nbb; p++;
        while (p < (uint32_t)n && !rp->is_target[p] && !raw_is_bb_end(rp->ops[p-1].tag)) { pc_to_bb[p] = (uint32_t)nbb; p++; }
        bb_s[nbb] = st; bb_e[nbb] = p; nbb++;
    }
    Live256 *b_use = (Live256 *)calloc(nbb, sizeof(Live256));
    Live256 *b_def = (Live256 *)calloc(nbb, sizeof(Live256));
    Live256 *b_in  = (Live256 *)calloc(nbb, sizeof(Live256));
    Live256 *b_out = (Live256 *)calloc(nbb, sizeof(Live256));
    for (size_t b = 0; b < nbb; b++) {
        Live256 u = {{0}}, d = {{0}};
        for (uint32_t p = bb_s[b]; p < bb_e[b]; p++) {
            Live256 od, ou; raw_op_defs_uses(rp, &rp->ops[p], &od, &ou);
            if (rp->ops[p].tag == RT_RET) { memset(&ou, 0, sizeof(ou)); for (uint16_t k = 0; k < fn_rc; k++) lv_set(&ou, rp->ops[p].s0 + k); }
            for (int k = 0; k < 4; k++) { u.w[k] |= (ou.w[k] & ~d.w[k]); d.w[k] |= od.w[k]; }
        }
        b_use[b] = u; b_def[b] = d; b_in[b] = u;
    }
    for (int ch = 1; ch; ) {
        ch = 0;
        for (size_t bi = nbb; bi > 0; bi--) {
            size_t b = bi - 1;
            const RawOp *lo = &rp->ops[bb_e[b] - 1];
            Live256 out = {{0}};
            if (lo->tag == RT_RET || lo->tag == RT_TRAP) {}
            else if (lo->tag == RT_JMP || lo->tag == RT_LIMB_KERN) { if (lo->tgt < (uint32_t)n) lv_or_into(&out, &b_in[pc_to_bb[lo->tgt]]); }
            else if (raw_is_branch(lo->tag)) {
                if (lo->tgt < (uint32_t)n) lv_or_into(&out, &b_in[pc_to_bb[lo->tgt]]);
                if (bb_e[b] < (uint32_t)n) lv_or_into(&out, &b_in[pc_to_bb[bb_e[b]]]);
            } else if (bb_e[b] < (uint32_t)n) lv_or_into(&out, &b_in[pc_to_bb[bb_e[b]]]);
            b_out[b] = out;
            Live256 nin;
            for (int k = 0; k < 4; k++) nin.w[k] = b_use[b].w[k] | (out.w[k] & ~b_def[b].w[k]);
            if (lv_or_into(&b_in[b], &nin)) ch = 1;
        }
    }
    for (size_t b = 0; b < nbb; b++) {
        Live256 cur = b_out[b];
        for (uint32_t p = bb_e[b]; p > bb_s[b]; p--) {
            uint32_t i = p - 1; live_out[i] = cur;
            Live256 od, ou; raw_op_defs_uses(rp, &rp->ops[i], &od, &ou);
            if (rp->ops[i].tag == RT_RET) { memset(&ou, 0, sizeof(ou)); for (uint16_t k = 0; k < fn_rc; k++) lv_set(&ou, rp->ops[i].s0 + k); }
            for (int k = 0; k < 4; k++) cur.w[k] = ou.w[k] | (cur.w[k] & ~od.w[k]);
        }
    }
    free(bb_s); free(bb_e); free(pc_to_bb); free(b_use); free(b_def); free(b_in); free(b_out);
    return live_out;
}

static inline void shift_raw_op_slots(RawOp *r, uint16_t off) {
    switch (r->tag) {
        case RT_ADDM: case RT_SUBM: case RT_MULM: case RT_AND: case RT_OR: case RT_XOR:
        case RT_SHLM: case RT_LSHR: case RT_ASHR: case RT_ROTL: case RT_ROTR:
        case RT_CMP: case RT_UDIV: case RT_SDIV: case RT_UREM: case RT_SREM: case RT_UDIV0: case RT_SDIV0:
        case RT_LD4X: case RT_LD1X: case RT_ST4X: case RT_ST1X:
            r->s0 += off; r->s1 += off; r->s2 += off; break;
        case RT_NEGM: case RT_NOTM: case RT_ADDI: case RT_SUBI: case RT_MULI: case RT_ANDI: case RT_ORI: case RT_XORI:
        case RT_SHLI: case RT_LSHRI: case RT_ASHRI: case RT_ROTLI: case RT_ROTRI:
        case RT_MOV: case RT_ZEXT: case RT_SEXT: case RT_TRUNC: case RT_CMPI:
        case RT_CLZ: case RT_CTZ: case RT_POPCNT: case RT_BSWAP:
        case RT_LD1: case RT_LD2: case RT_LD4: case RT_LD8: case RT_LDBOOL: case RT_LD8D:
        case RT_ST1: case RT_ST2: case RT_ST4: case RT_ST8: case RT_ST8D:
        case RT_JEQ: case RT_JNE: case RT_JULT: case RT_JUGE: case RT_JVGT: case RT_JVGE: case RT_INCJLT: case RT_CALL:
            r->s0 += off; r->s1 += off; break;
        case RT_MOVI: case RT_JNZ: case RT_JEQI: case RT_JNEI: case RT_JTST: case RT_JNTST: case RT_JSGT8: case RT_JSLT8: case RT_RET:
            r->s0 += off; break;
        case RT_SELECT: case RT_UMULW: case RT_SMULW:
            r->s0 += off; r->s1 += off; r->s2 += off; r->s3 += off; break;
        case RT_ADDC: case RT_SUBB:
            r->s0 += off; r->s1 += off; r->s2 += off; r->s3 += off; r->s4 += off; break;
        case RT_LIMB_KERN: {
            uint8_t kA = (r->aux1 >> 2) & 3, kB = (r->aux1 >> 4) & 3;
            uint16_t pA = (uint16_t)(r->imm & 0xffffU), lA = (uint16_t)((r->imm >> 16) & 0xffffU);
            uint16_t pB = (uint16_t)((r->imm >> 32) & 0xffffU), lB = (uint16_t)((r->imm >> 48) & 0xffffU);
            r->s0 += off; r->s1 += off; r->s2 += off; r->s3 += off;
            if (kA >= 1) pA += off;
            if (kA == 2) lA += off;
            if (kB >= 1) pB += off;
            if (kB == 2) lB += off;
            r->imm = (uint64_t)pA | ((uint64_t)lA << 16) | ((uint64_t)pB << 32) | ((uint64_t)lB << 48);
            break;
        }
        default: break;
    }
}

#ifndef v6_std_is_whole_fn
static inline int v6_std_is_whole_fn(uint8_t subop) { return subop == 5 || subop == 8; }
#endif

static RawOp *decode_fn_slice(const V6Src *src, uint32_t fn_idx, const RawFn *fn, uint8_t dirty_ok,
                              uint32_t *out_len, uint8_t *out_natdiv, uint8_t *out_natgcd,
                              int *out_has_call, int *out_has_ext_br,
                              int32_t **out_op_k, V6StdKernel **out_ks, size_t *out_nk) {
    size_t total_ops = src->wsz / 8;
    uint32_t ent = fn->entry, end = ent + fn->code_len;
    if (end > total_ops) end = (uint32_t)total_ops;
    uint32_t len = (ent < end) ? (end - ent) : 0;
    RawOp *ops = (RawOp *)malloc((len ? len : 1) * sizeof(RawOp));
    int32_t *op_k = NULL; V6StdKernel *ks = NULL; size_t nk = 0, kcap = 0;
    int hc = 0, he = 0; uint8_t nd = 0, ng = 0;
    for (uint32_t q = 0; q < len; q++) {
        decode_one_raw_op(src, ent, end, ent + q, dirty_ok, &ops[q], q == 0 ? &nd : NULL);
        if (ops[q].orig_op == 130 && src->std_arr) {
            const uint8_t *wp = src->wb + (size_t)(ent + q) * 8;
            uint16_t ki = (uint16_t)wp[2] | ((uint16_t)wp[3] << 8);
            if ((size_t)ki < lean_array_size(src->std_arr)) {
                lean_object *ba = lp_LeanQbe_LeanQbe_T_FastInterp_packStdKernelFlat(lean_array_uget_borrowed(src->std_arr, ki));
                V6StdKernel kk;
                if (v6_parse_std_kernel_fn(lean_sarray_cptr(ba), lean_sarray_size(ba), fn_idx, len, &kk)) {
                    if (!v6_std_is_whole_fn(kk.subop) || q == 0) {
                        if (!op_k) {
                            op_k = (int32_t *)malloc((len ? len : 1) * sizeof(int32_t));
                            for (uint32_t z = 0; z < (len ? len : 1); z++) op_k[z] = -1;
                        }
                        if (nk >= kcap) { kcap = kcap ? kcap * 2 : 8; ks = (V6StdKernel *)realloc(ks, kcap * sizeof(V6StdKernel)); }
                        ks[nk] = kk; op_k[q] = (int32_t)nk++;
                        if (v6_std_is_whole_fn(kk.subop)) ng = 1;
                    } else { free(kk.bx); }
                }
                lean_dec_ref(ba);
            }
        }
        if (ops[q].tag == RT_CALL) hc = 1;
        if (raw_is_branch(ops[q].tag)) {
            if (ops[q].tgt >= ent && ops[q].tgt <= end) ops[q].tgt -= ent;
            else he = 1;
        }
    }
    *out_len = len;
    if (out_natdiv) *out_natdiv = nd;
    if (out_natgcd) *out_natgcd = ng;
    if (out_has_call) *out_has_call = hc;
    if (out_has_ext_br) *out_has_ext_br = he;
    if (out_op_k) *out_op_k = op_k; else free(op_k);
    if (out_ks && out_nk) { *out_ks = ks; *out_nk = nk; } else v6_free_kernels(ks, nk);
    return ops;
}
"""



_V6_KERNELS_AND_COLD_C = r"""
/* ======================== ZERO-SPILL CALL/RET + HOT IDIOMS + STDLIB KERNELS ======================== */
static int compile_v6_one_fn(struct CompiledProg *cp, const V6Src *src, uint32_t fi, uint8_t dirty_ok);

__attribute__((noinline, cold, section(".text.vm_cold")))
static lean_object* build_ret_pair_cold(VmCtx *ctx, uint64_t *slots, uint8_t res_base, uint16_t rc) {
    lean_object *lst = lean_box(0);
    for (int i = (int)rc - 1; i >= 0; i--) {
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_box_uint64(slots[res_base + (uint16_t)i]));
        lean_ctor_set(cell, 1, lst);
        lst = cell;
    }
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lst);
    lean_ctor_set(pair, 1, ctx->mem_obj);
    return pair;
}
__attribute__((noinline, cold, section(".text.vm_cold")))
static void zero_callee_slots_cold(uint64_t *callee, uint16_t ar, uint16_t ns) {
    if (ns > ar) memset(callee + ar, 0, (size_t)(ns - ar) * 8);
}
__attribute__((noinline, cold, section(".text.vm_cold")))
static void copy_multi_cold(uint64_t *dst, const uint64_t *src, uint16_t n) {
    memcpy(dst, src, (size_t)n * 8);
}

H_COLD static lean_object* h_lazy_compile_fn(H_ARGS) {
    uint32_t fi = p_u32(pc->b);
    uint16_t old_ns = ctx->fns[fi].num_slots;
    if (__builtin_expect(!compile_v6_one_fn(ctx->prog, &ctx->src, fi, ctx->dirty_ok), 0)) abort();
    const FnMeta *fn = &ctx->fns[fi];
    if (__builtin_expect(slots + fn->stride + 8 > ctx->vslots_end, 0)) abort();
    if (!ctx->dirty_ok && fn->num_slots > old_ns) zero_callee_slots_cold(slots, old_ns, fn->num_slots);
    slots[fn->zero_slot] = 0;
    K8_RELOAD(slots);
    const Ins *nxt = fn->entry_pc;
    TAIL_CALL(nxt, slots);
}

H_COLD static lean_object* h_call_slow(H_ARGS) {
    const FnMeta *fn = &ctx->fns[p_u32(pc->b + 4)];
    uint16_t caller_stride = (uint16_t)pc->b[2] + ((uint16_t)pc->b[3] << 8);
    uint64_t *callee_slots = slots + caller_stride;
    if (__builtin_expect(callee_slots + fn->stride + 8 > ctx->vslots_end || csp >= ctx->cstack_end, 0)) abort();
    csp->ret_pc = pc + 1; csp->caller_slots = slots; csp->ret_base = pc->b[1]; csp->caller_ret_count = ctx->cur_ret_count;
    csp++; ctx->cur_ret_count = fn->ret_count;
    uint16_t ar = fn->arity;
    const uint64_t *src = slots + pc->b[0];
    if (ar > 0) copy_multi_cold(callee_slots, src, ar);
    if (!ctx->dirty_ok) zero_callee_slots_cold(callee_slots, ar, fn->num_slots);
    callee_slots[fn->zero_slot] = 0;
    K8_RELOAD(callee_slots);
    const Ins *nxt = fn->entry_pc;
    TAIL_CALL(nxt, callee_slots);
}

H_COLD static lean_object* h_ret_slow(H_ARGS) {
    uint16_t rc = ctx->cur_ret_count;
    if (csp == ctx->cstack_base) return build_ret_pair_cold(ctx, slots, pc->b[0], rc);
    csp--;
    uint64_t *caller_slots = csp->caller_slots;
    if (rc > 1) copy_multi_cold(caller_slots + csp->ret_base, slots + pc->b[0], rc);
    ctx->cur_ret_count = csp->caller_ret_count;
    K8_RELOAD(caller_slots);
    const Ins *nxt = csp->ret_pc;
    TAIL_CALL(nxt, caller_slots);
}

H_HOT static lean_object* h_call(H_ARGS) {
    const FnMeta *fn = &ctx->fns[p_u32(pc->b + 4)];
    uint16_t ar = fn->arity;
    if (__builtin_expect(ar > 6 || !ctx->dirty_ok, 0)) {
        TAIL_CALL_FN(h_call_slow, pc, slots);
    }
    uint16_t caller_stride = (uint16_t)pc->b[2] + ((uint16_t)pc->b[3] << 8);
    uint64_t *callee_slots = slots + caller_stride;
    csp->ret_pc = pc + 1; csp->caller_slots = slots; csp->ret_base = pc->b[1]; csp->caller_ret_count = ctx->cur_ret_count;
    csp++; ctx->cur_ret_count = fn->ret_count;
    const uint64_t *src = slots + pc->b[0];
    if (ar >= 1) callee_slots[0] = src[0];
    if (ar >= 2) callee_slots[1] = src[1];
    if (ar >= 3) callee_slots[2] = src[2];
    if (ar >= 4) callee_slots[3] = src[3];
    if (ar >= 5) callee_slots[4] = src[4];
    if (ar >= 6) callee_slots[5] = src[5];
    callee_slots[fn->zero_slot] = 0;
    K8_RELOAD(callee_slots);
    const Ins *nxt = fn->entry_pc;
    TAIL_CALL(nxt, callee_slots);
}

H_HOT static lean_object* h_ret(H_ARGS) {
    if (__builtin_expect(csp == ctx->cstack_base, 0)) { TAIL_CALL_FN(h_ret_slow, pc, slots); }
    csp--;
    uint64_t *caller_slots = csp->caller_slots;
    caller_slots[csp->ret_base] = slots[pc->b[0]];
    ctx->cur_ret_count = csp->caller_ret_count;
    K8_RELOAD(caller_slots);
    const Ins *nxt = csp->ret_pc;
    TAIL_CALL(nxt, caller_slots);
}
H_HOT static lean_object* h_ret0(H_ARGS) {
    if (__builtin_expect(csp == ctx->cstack_base, 0)) { TAIL_CALL_FN(h_ret_slow, pc, slots); }
    csp--;
    uint64_t *caller_slots = csp->caller_slots;
    ctx->cur_ret_count = csp->caller_ret_count;
    K8_RELOAD(caller_slots);
    const Ins *nxt = csp->ret_pc;
    TAIL_CALL(nxt, caller_slots);
}
H_HOT static lean_object* h_ret2(H_ARGS) {
    if (__builtin_expect(csp == ctx->cstack_base, 0)) { TAIL_CALL_FN(h_ret_slow, pc, slots); }
    csp--;
    uint64_t *caller_slots = csp->caller_slots;
    uint16_t rb = csp->ret_base; uint8_t sb = pc->b[0];
    caller_slots[rb] = slots[sb]; caller_slots[rb + 1] = slots[sb + 1];
    ctx->cur_ret_count = csp->caller_ret_count;
    K8_RELOAD(caller_slots);
    const Ins *nxt = csp->ret_pc;
    TAIL_CALL(nxt, caller_slots);
}

/* Generic hot idioms */
H_HOT static lean_object* h_c_abs32_ld1_cneg(H_ARGS) {
    int64_t sx = (int64_t)(int32_t)(uint32_t)slots[pc->b[1]];
    uint64_t m = (uint64_t)(sx >> 63);
    uint64_t ab = (((uint64_t)sx) ^ m) - m;
    uint64_t ad = slots[pc->b[2]] + ab;
    int64_t v = (int64_t)(int8_t)mem[ad];
    uint64_t res = (((uint64_t)v) ^ m) - m;
    slots[pc->b[3]] = (uint64_t)sx; slots[pc->b[4]] = m; slots[pc->b[5]] = ad;
    slots[pc->b[0]] = res;
#if V6_ACC_MODE == 2
    r1 = r0;
#endif
    r0 = res;
    NEXT1();
}
H_HOT static lean_object* h_c_abs32(H_ARGS) {
    int64_t sx = (int64_t)(int32_t)(uint32_t)slots[pc->b[1]];
    uint64_t m = (uint64_t)(sx >> 63);
    slots[pc->b[2]] = (uint64_t)sx; slots[pc->b[3]] = m;
    uint64_t res = (((uint64_t)sx) ^ m) - m;
    slots[pc->b[0]] = res;
#if V6_ACC_MODE == 2
    r1 = r0;
#endif
    r0 = res;
    NEXT1();
}
H_HOT static lean_object* h_c_sext8_cneg(H_ARGS) {
    int64_t sx = (int64_t)(int8_t)(uint8_t)slots[pc->b[1]];
    uint64_t m = slots[pc->b[2]];
    uint64_t res = (((uint64_t)sx) ^ m) - m;
    slots[pc->b[0]] = res;
#if V6_ACC_MODE == 2
    r1 = r0;
#endif
    r0 = res;
    NEXT1();
}

/* Cold + promoted hot 64-bit bitops & fallback handlers */
H_COLD static lean_object* h_c_addM_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] + slots[pc->b[2]]) & p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_subM_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] - slots[pc->b[2]]) & p_u64(pc->b + 8); NEXT2(); }
H_HOT  static lean_object* h_c_mulM64(H_ARGS)   { slots[pc->b[0]] = slots[pc->b[1]] * slots[pc->b[2]]; NEXT1(); }
H_COLD static lean_object* h_c_mulM32(H_ARGS)   { slots[pc->b[0]] = (uint32_t)(slots[pc->b[1]] * slots[pc->b[2]]); NEXT1(); }
H_COLD static lean_object* h_c_mulM_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] * slots[pc->b[2]]) & p_u64(pc->b + 8); NEXT2(); }
H_HOT  static lean_object* h_c_negM64(H_ARGS)   { slots[pc->b[0]] = 0 - slots[pc->b[1]]; NEXT1(); }
H_COLD static lean_object* h_c_negM_gen(H_ARGS) { slots[pc->b[0]] = (0 - slots[pc->b[1]]) & p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_notM64(H_ARGS)   { slots[pc->b[0]] = ~slots[pc->b[1]]; NEXT1(); }
H_COLD static lean_object* h_c_notM_gen(H_ARGS) { slots[pc->b[0]] = (~slots[pc->b[1]]) & p_u64(pc->b + 8); NEXT2(); }
H_HOT  static lean_object* h_c_shlM64(H_ARGS)   { slots[pc->b[0]] = slots[pc->b[1]] << (slots[pc->b[2]] & 63); NEXT1(); }
H_COLD static lean_object* h_c_shlM32(H_ARGS)   { slots[pc->b[0]] = (uint32_t)(slots[pc->b[1]] << (slots[pc->b[2]] & 31)); NEXT1(); }
H_COLD static lean_object* h_c_shlM_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] << (slots[pc->b[2]] % pc->b[3])) & p_u64(pc->b + 8); NEXT2(); }
H_HOT  static lean_object* h_c_lshr64(H_ARGS)   { slots[pc->b[0]] = slots[pc->b[1]] >> (slots[pc->b[2]] & 63); NEXT1(); }
H_COLD static lean_object* h_c_lshr32(H_ARGS)   { slots[pc->b[0]] = slots[pc->b[1]] >> (slots[pc->b[2]] & 31); NEXT1(); }
H_COLD static lean_object* h_c_lshr_gen(H_ARGS) { slots[pc->b[0]] = slots[pc->b[1]] >> (slots[pc->b[2]] % pc->b[3]); NEXT1(); }
H_COLD static lean_object* h_c_ashr_gen(H_ARGS) { uint64_t nw=pc->b[3], sh=64-nw, amt=slots[pc->b[2]]%nw; slots[pc->b[0]]=(uint64_t)(((int64_t)(slots[pc->b[1]]<<sh))>>(sh+amt))&p_u64(pc->b+8); NEXT2(); }
H_COLD static lean_object* h_c_rotl_gen(H_ARGS) { uint64_t nw=pc->b[3], amt=slots[pc->b[2]]%nw, x=slots[pc->b[1]]; slots[pc->b[0]]=(amt?((x<<amt)|(x>>(nw-amt))):x)&p_u64(pc->b+8); NEXT2(); }
H_COLD static lean_object* h_c_rotr_gen(H_ARGS) { uint64_t nw=pc->b[3], amt=slots[pc->b[2]]%nw, x=slots[pc->b[1]]; slots[pc->b[0]]=(amt?((x>>amt)|(x<<(nw-amt))):x)&p_u64(pc->b+8); NEXT2(); }
H_HOT  static lean_object* h_c_addI64_w(H_ARGS) { slots[pc->b[0]] = slots[pc->b[1]] + p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_addI_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] + p_u64(pc->b + 8)) & p_u64(pc->b + 16); NEXT2(); }
H_COLD static lean_object* h_c_subI64_w(H_ARGS) { slots[pc->b[0]] = slots[pc->b[1]] - p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_subI_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] - p_u64(pc->b + 8)) & p_u64(pc->b + 16); NEXT2(); }
H_HOT  static lean_object* h_c_mulI64_w(H_ARGS) { slots[pc->b[0]] = slots[pc->b[1]] * p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_mulI_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] * p_u64(pc->b + 8)) & p_u64(pc->b + 16); NEXT2(); }
H_HOT  static lean_object* h_c_andI64(H_ARGS)   { slots[pc->b[0]] = slots[pc->b[1]] & p_u64(pc->b + 8); NEXT2(); }
H_HOT  static lean_object* h_c_orI64(H_ARGS)    { slots[pc->b[0]] = slots[pc->b[1]] | p_u64(pc->b + 8); NEXT2(); }
H_HOT  static lean_object* h_c_xorI64(H_ARGS)   { slots[pc->b[0]] = slots[pc->b[1]] ^ p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_shlI_gen(H_ARGS) { slots[pc->b[0]] = (slots[pc->b[1]] << pc->b[2]) & p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_ashrI64(H_ARGS)  { slots[pc->b[0]] = (uint64_t)(((int64_t)(slots[pc->b[1]] << pc->b[3])) >> (pc->b[3] + pc->b[2])); NEXT1(); }
H_COLD static lean_object* h_c_ashrI_gen(H_ARGS){ slots[pc->b[0]] = (uint64_t)(((int64_t)(slots[pc->b[1]] << pc->b[3])) >> (pc->b[3] + pc->b[2])) & p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_rotlI_gen(H_ARGS){ uint64_t x=slots[pc->b[1]]; uint8_t a=pc->b[2],n=pc->b[3]; slots[pc->b[0]]=(a?((x<<a)|(x>>(n-a))):x)&p_u64(pc->b+8); NEXT2(); }
H_COLD static lean_object* h_c_rotrI_gen(H_ARGS){ uint64_t x=slots[pc->b[1]]; uint8_t a=pc->b[2],n=pc->b[3]; slots[pc->b[0]]=(a?((x>>a)|(x<<(n-a))):x)&p_u64(pc->b+8); NEXT2(); }
H_HOT  static lean_object* h_c_movI64(H_ARGS)   { slots[pc->b[0]] = p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_trunc_gen(H_ARGS){ slots[pc->b[0]] = slots[pc->b[1]] & p_u64(pc->b + 8); NEXT2(); }
H_HOT  static lean_object* h_c_sext64(H_ARGS)   { slots[pc->b[0]] = (uint64_t)vm_sext64(pc->b[2], slots[pc->b[1]]); NEXT1(); }
H_COLD static lean_object* h_c_sext_gen(H_ARGS) { slots[pc->b[0]] = (uint64_t)vm_sext64(pc->b[2], slots[pc->b[1]]) & p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_select(H_ARGS)   { slots[pc->b[0]] = slots[pc->b[1]] ? slots[pc->b[2]] : slots[pc->b[3]]; NEXT1(); }
H_COLD static lean_object* h_c_cmp_gen(H_ARGS)  { slots[pc->b[0]] = vm_eval_cmp(pc->b[3], pc->b[4], slots[pc->b[1]], slots[pc->b[2]]); NEXT1(); }
H_HOT  static lean_object* h_c_cmpI_gen64(H_ARGS){ slots[pc->b[0]] = vm_eval_cmp(pc->b[2], pc->b[3], slots[pc->b[1]], p_u64(pc->b + 8)); NEXT2(); }
H_COLD static lean_object* h_c_addc64(H_ARGS) { uint64_t va=slots[pc->b[2]], vb=slots[pc->b[3]], cin=slots[pc->b[4]]!=0, s1=va+vb, s2=s1+cin; slots[pc->b[0]]=s2; slots[pc->b[1]]=(s1<va)|(s2<s1); NEXT1(); }
H_COLD static lean_object* h_c_addc_gen(H_ARGS) { uint64_t mask=p_u64(pc->b+8), va=slots[pc->b[2]], vb=slots[pc->b[3]], cin=slots[pc->b[4]]!=0; if (pc->b[5]==64) { uint64_t s1=va+vb, s2=s1+cin; slots[pc->b[0]]=s2; slots[pc->b[1]]=(s1<va)|(s2<s1); } else { uint64_t s=va+vb+cin; slots[pc->b[0]]=s&mask; slots[pc->b[1]]=s>mask; } NEXT2(); }
H_COLD static lean_object* h_c_subb64(H_ARGS) { uint64_t va=slots[pc->b[2]], vb=slots[pc->b[3]], cin=slots[pc->b[4]]!=0, bout=(va<vb)|((va==vb)&cin); slots[pc->b[0]]=va-vb-cin; slots[pc->b[1]]=bout; NEXT1(); }
H_COLD static lean_object* h_c_subb_gen(H_ARGS) { uint64_t mask=p_u64(pc->b+8), va=slots[pc->b[2]], vb=slots[pc->b[3]], cin=slots[pc->b[4]]!=0, bout=(va<vb)|((va==vb)&cin); slots[pc->b[0]]=(va-vb-cin)&mask; slots[pc->b[1]]=bout; NEXT2(); }
H_COLD static lean_object* h_c_umulw64(H_ARGS) { unsigned __int128 p=(unsigned __int128)slots[pc->b[2]]*slots[pc->b[3]]; slots[pc->b[0]]=(uint64_t)p; slots[pc->b[1]]=(uint64_t)(p>>64); NEXT1(); }
H_COLD static lean_object* h_c_umulw_gen(H_ARGS) { uint64_t mask=p_u64(pc->b+8), a=slots[pc->b[2]], b=slots[pc->b[3]]; uint8_t n=pc->b[4]; if(n==64){ unsigned __int128 p=(unsigned __int128)a*b; slots[pc->b[0]]=(uint64_t)p; slots[pc->b[1]]=(uint64_t)(p>>64); } else if(n<=32){ uint64_t p=a*b; slots[pc->b[0]]=p&mask; slots[pc->b[1]]=p>>n; } else { unsigned __int128 p=(unsigned __int128)a*b; slots[pc->b[0]]=(uint64_t)p&mask; slots[pc->b[1]]=(uint64_t)(p>>n)&mask; } NEXT2(); }
H_COLD static lean_object* h_c_smulw_gen(H_ARGS) { uint64_t mask=p_u64(pc->b+8); int64_t sa=vm_sext64(pc->b[5],slots[pc->b[2]]), sb=vm_sext64(pc->b[5],slots[pc->b[3]]); __int128 p=(__int128)sa*sb; if(pc->b[4]==64){ slots[pc->b[0]]=(uint64_t)p; slots[pc->b[1]]=(uint64_t)(p>>64); } else { slots[pc->b[0]]=(uint64_t)p&mask; slots[pc->b[1]]=(uint64_t)(p>>pc->b[4])&mask; } NEXT2(); }
H_COLD static lean_object* h_c_udiv(H_ARGS)  { slots[pc->b[0]] = slots[pc->b[1]] / slots[pc->b[2]]; NEXT1(); }
H_COLD static lean_object* h_c_urem(H_ARGS)  { slots[pc->b[0]] = slots[pc->b[1]] % slots[pc->b[2]]; NEXT1(); }
H_COLD static lean_object* h_c_udiv0(H_ARGS) { uint64_t b = slots[pc->b[2]]; slots[pc->b[0]] = b ? (slots[pc->b[1]] / b) : 0; NEXT1(); }
H_COLD static lean_object* h_c_sdiv_gen(H_ARGS)  { slots[pc->b[0]] = (uint64_t)(vm_sext64(pc->b[3], slots[pc->b[1]]) / vm_sext64(pc->b[3], slots[pc->b[2]])) & p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_srem_gen(H_ARGS)  { slots[pc->b[0]] = (uint64_t)(vm_sext64(pc->b[3], slots[pc->b[1]]) % vm_sext64(pc->b[3], slots[pc->b[2]])) & p_u64(pc->b + 8); NEXT2(); }
H_COLD static lean_object* h_c_sdiv0_gen(H_ARGS) { uint64_t b = slots[pc->b[2]]; slots[pc->b[0]] = b ? ((uint64_t)(vm_sext64(pc->b[3], slots[pc->b[1]]) / vm_sext64(pc->b[3], b)) & p_u64(pc->b + 8)) : 0; NEXT2(); }
H_COLD static lean_object* h_c_clz(H_ARGS)    { uint64_t x = slots[pc->b[1]]; slots[pc->b[0]] = (x ? (uint64_t)__builtin_clzll(x) : 64) - pc->b[2]; NEXT1(); }
H_COLD static lean_object* h_c_ctz(H_ARGS)    { uint64_t x = slots[pc->b[1]]; uint64_t c = x ? (uint64_t)__builtin_ctzll(x) : 64; slots[pc->b[0]] = c > pc->b[2] ? pc->b[2] : c; NEXT1(); }
H_COLD static lean_object* h_c_popcnt(H_ARGS) { slots[pc->b[0]] = (uint64_t)__builtin_popcountll(slots[pc->b[1]]); NEXT1(); }
H_COLD static lean_object* h_c_bswap(H_ARGS)  { slots[pc->b[0]] = __builtin_bswap64(slots[pc->b[1]]) >> pc->b[2]; NEXT1(); }
H_COLD static lean_object* h_c_ld2(H_ARGS)    { slots[pc->b[0]] = rd16(mem + slots[pc->b[1]]); NEXT1(); }
H_COLD static lean_object* h_c_ldBool(H_ARGS) { slots[pc->b[0]] = mem[slots[pc->b[1]]] != 0; NEXT1(); }
H_COLD static lean_object* h_c_st2(H_ARGS)    { wr16(mem + slots[pc->b[1]], (uint16_t)slots[pc->b[0]]); NEXT1(); }
H_COLD static lean_object* h_c_ld4x_u(H_ARGS) { slots[pc->b[0]] = rd32(mem + slots[pc->b[1]] + (slots[pc->b[2]] << 2) + p_u64(pc->b + 8)); NEXT2(); }
H_COLD static lean_object* h_c_ld1x_u(H_ARGS) { slots[pc->b[0]] = mem[slots[pc->b[1]] + slots[pc->b[2]] + p_u64(pc->b + 8)]; NEXT2(); }
H_COLD static lean_object* h_c_ld8d_u(H_ARGS) { slots[pc->b[0]] = rd64(mem + slots[pc->b[1]] + p_u64(pc->b + 8)); NEXT2(); }
H_COLD static lean_object* h_c_st4x_u(H_ARGS) { wr32(mem + slots[pc->b[1]] + (slots[pc->b[2]] << 2) + p_u64(pc->b + 8), (uint32_t)slots[pc->b[0]]); NEXT2(); }
H_COLD static lean_object* h_c_st1x_u(H_ARGS) { mem[slots[pc->b[1]] + slots[pc->b[2]] + p_u64(pc->b + 8)] = (uint8_t)slots[pc->b[0]]; NEXT2(); }
H_COLD static lean_object* h_c_st8d_u(H_ARGS) { wr64(mem + slots[pc->b[1]] + p_u64(pc->b + 8), slots[pc->b[0]]); NEXT2(); }
H_COLD static lean_object* h_c_jeqI64(H_ARGS) { if (slots[pc->b[0]] == p_u64(pc->b + 8)) JUMP_REL(p_i32(pc->b + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jneI64(H_ARGS) { if (slots[pc->b[0]] != p_u64(pc->b + 8)) JUMP_REL(p_i32(pc->b + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jtst64(H_ARGS) { if ((slots[pc->b[0]] & p_u64(pc->b + 8)) != 0) JUMP_REL(p_i32(pc->b + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jntst64(H_ARGS){ if ((slots[pc->b[0]] & p_u64(pc->b + 8)) == 0) JUMP_REL(p_i32(pc->b + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jcmpI_gen(H_ARGS){ if (vm_eval_cmp(pc->b[1], pc->b[2], slots[pc->b[0]], p_u64(pc->b + 8))) JUMP_REL(p_i32(pc->b + 4)); else NEXT2(); }
H_COLD static lean_object* h_c_jcmp_gen(H_ARGS) { if (vm_eval_cmp(pc->b[2], pc->b[3], slots[pc->b[0]], slots[pc->b[1]])) JUMP_REL(p_i32(pc->b + 4)); else NEXT1(); }
H_COLD static lean_object* h_c_jvgt(H_ARGS)   { uint64_t v = mem[slots[pc->b[0]] + slots[pc->b[1]]]; if ((v - 1) < 0x7fULL) JUMP_REL(p_i32(pc->b + 4)); else NEXT1(); }
H_COLD static lean_object* h_c_jvge(H_ARGS)   { if ((mem[slots[pc->b[0]] + slots[pc->b[1]]] & 0x80) == 0) JUMP_REL(p_i32(pc->b + 4)); else NEXT1(); }
H_COLD static lean_object* h_c_trap(H_ARGS)   { abort(); }
"""



_V6_COMPILE_AND_ENTRY_C = r"""
/* ======================== V6 LAZY PER-FN EBB COMPILER + PREWARM + ENTRY ======================== */
typedef struct PcHashEnt { uint32_t rpc, fi_p1; } PcHashEnt;

typedef struct CompiledProg {
    const uint8_t *key_w_ptr;
    size_t key_w_size, key_fns_size, key_cold_size, key_std_size;
    uint64_t key_w_first, key_w_mid, key_w_last;
    uint8_t key_dirty_ok, fallback_only;
    size_t n_raw, n_fns;
    FnMeta *fns;
    RawFn *orig_fns;
    Ins **fn_code;
    uint32_t **fn_pc_map;
    V6StdKernel **fn_kernels;
    size_t *fn_n_kernels;
    Ins *lazy_stubs;
    PcHashEnt *fn_hash;
    uint32_t fn_hash_mask;
    uint8_t *fn_can_inl;
    lean_object *fast_pp; size_t fast_pc; uint32_t fast_fi; uint16_t fast_rc, fast_orig_slots;
} CompiledProg;

static __thread CompiledProg g_v6_cache;
static __thread uint64_t *g_v6_vslots = NULL;
static __thread CallFrame *g_v6_cstack = NULL;
static __thread RawOp *g_sc_seq = NULL;
static __thread Live256 *g_sc_lv = NULL;
static __thread uint8_t *g_sc_dead = NULL;
static __thread UOp *g_sc_uops = NULL;
static __thread int *g_sc_dpc = NULL;
static __thread uint8_t *g_sc_dpl = NULL;
static __thread size_t g_sc_cap = 0;

static void ensure_v6_scratch(size_t need) {
    if (need <= g_sc_cap) return;
    size_t nc = g_sc_cap ? g_sc_cap : 512;
    while (nc < need) nc *= 2;
    if (nc > 4096) nc = 4096;
    size_t uc = nc * 2 + 64;
    g_sc_seq  = (RawOp *)realloc(g_sc_seq, nc * sizeof(RawOp));
    g_sc_lv   = (Live256 *)realloc(g_sc_lv, nc * sizeof(Live256));
    g_sc_dead = (uint8_t *)realloc(g_sc_dead, nc);
    g_sc_uops = (UOp *)realloc(g_sc_uops, uc * sizeof(UOp));
    g_sc_dpc  = (int *)realloc(g_sc_dpc, (uc + 8) * sizeof(int));
    g_sc_dpl  = (uint8_t *)realloc(g_sc_dpl, uc + 8);
    g_sc_cap  = nc;
}

static void free_compiled(CompiledProg *c) {
    if (c->fn_code) { for (size_t i = 0; i < c->n_fns; i++) free(c->fn_code[i]); free(c->fn_code); }
    if (c->fn_pc_map) { for (size_t i = 0; i < c->n_fns; i++) free(c->fn_pc_map[i]); free(c->fn_pc_map); }
    if (c->fn_kernels) { for (size_t i = 0; i < c->n_fns; i++) v6_free_kernels(c->fn_kernels[i], c->fn_n_kernels[i]); free(c->fn_kernels); free(c->fn_n_kernels); }
    free(c->fns); free(c->orig_fns); free(c->lazy_stubs); free(c->fn_hash); free(c->fn_can_inl);
    memset(c, 0, sizeof(*c));
}

typedef struct BrPatch { uint32_t ins_pos, tgt_rpc; uint8_t field_off; } BrPatch;

static void init_v6_prog(CompiledProg *cp, const V6Src *src, uint8_t dirty_ok) {
    init_u_tables();
    memset(cp, 0, sizeof(*cp));
    const uint8_t *wb = src->wb; size_t wsz = src->wsz;
    size_t nf = lean_array_size(src->fns_arr);
    cp->key_w_ptr = wb; cp->key_w_size = wsz;
    cp->key_fns_size = nf; cp->key_cold_size = lean_array_size(src->cold_arr);
    cp->key_std_size = src->std_arr ? lean_array_size(src->std_arr) : 0;
    cp->key_w_first = wsz >= 8 ? rd64(wb) : 0;
    cp->key_w_mid   = wsz >= 16 ? rd64(wb + ((wsz / 16) * 8)) : 0;
    cp->key_w_last  = wsz >= 8 ? rd64(wb + wsz - 8) : 0;
    cp->key_dirty_ok = dirty_ok;
    cp->n_raw = wsz / 8; cp->n_fns = nf;
    if (cp->n_raw == 0 || nf == 0) { cp->fallback_only = 1; return; }

    cp->orig_fns = (RawFn *)calloc(nf + 1, sizeof(RawFn));
    cp->fns = (FnMeta *)calloc(nf + 1, sizeof(FnMeta));
    cp->fn_code = (Ins **)calloc(nf + 1, sizeof(Ins *));
    cp->fn_pc_map = (uint32_t **)calloc(nf + 1, sizeof(uint32_t *));
    cp->fn_kernels = (V6StdKernel **)calloc(nf + 1, sizeof(V6StdKernel *));
    cp->fn_n_kernels = (size_t *)calloc(nf + 1, sizeof(size_t));
    cp->lazy_stubs = (Ins *)calloc(nf + 1, sizeof(Ins));
    cp->fn_can_inl = (uint8_t *)calloc(nf + 1, 1);
    uint32_t hsz = 16; while (hsz < (uint32_t)(nf * 2 + 4)) hsz <<= 1;
    cp->fn_hash = (PcHashEnt *)calloc(hsz, sizeof(PcHashEnt));
    cp->fn_hash_mask = hsz - 1;

    for (size_t fi = 0; fi < nf; fi++) {
        lean_object *fn = lean_array_uget_borrowed(src->fns_arr, fi);
        uint32_t ent = lean_ctor_get_uint32(fn, 0), clen = lean_ctor_get_uint32(fn, 4);
        uint16_t ar = lean_ctor_get_uint16(fn, 8), rc = lean_ctor_get_uint16(fn, 10), ns = lean_ctor_get_uint16(fn, 12);
        if (ns >= 246) { cp->fallback_only = 1; return; }
        cp->orig_fns[fi] = (RawFn){ ent, clen, ar, rc, ns };
        cp->lazy_stubs[fi].fn = h_lazy_compile_fn;
        put_u32(cp->lazy_stubs[fi].b, (uint32_t)fi);
        cp->fns[fi].entry_pc = &cp->lazy_stubs[fi];
        cp->fns[fi].entry_rpc = ent; cp->fns[fi].end_rpc = ent + clen;
        cp->fns[fi].arity = ar; cp->fns[fi].ret_count = rc;
        cp->fns[fi].num_slots = ns; cp->fns[fi].stride = 256;
        cp->fns[fi].zero_slot = (uint8_t)ns; cp->fns[fi].sink_slot = (uint8_t)(ns + 1);
        uint32_t h = (ent * 2654435761u) & cp->fn_hash_mask;
        while (cp->fn_hash[h].fi_p1) h = (h + 1) & cp->fn_hash_mask;
        cp->fn_hash[h].rpc = ent; cp->fn_hash[h].fi_p1 = (uint32_t)fi + 1;
    }
}

static RawOp *inline_fn_pass(const V6Src *src, const CompiledProg *cp, uint32_t fi,
                             const RawOp *ops, uint32_t n_ops, uint16_t *io_slots, uint8_t dirty_ok,
                             int allow_depth2, int32_t **io_op_k, V6StdKernel **io_ks, size_t *io_nk,
                             uint32_t *out_n, uint32_t **out_remap, size_t *out_sites) {
    *out_sites = 0;
    if (V6_INLINE_MAX == 0 || n_ops == 0) { *out_n = n_ops; *out_remap = NULL; return NULL; }
    typedef struct InlFix { uint32_t br_idx, old_tgt; int is_ret_after; uint32_t after_old_pc; } InlFix;
    size_t cap = (size_t)n_ops + 256, nlen = 0, fix_cap = cap, n_fix = 0;
    RawOp *nops = NULL; InlFix *fixes = NULL; uint32_t *remap = NULL;
    int32_t *nok = NULL; V6StdKernel *nk_arr = NULL; uint8_t *nkd = NULL; size_t nkc = 0, nkn = 0;
    uint16_t cur_slots = *io_slots; uint32_t fn_inlined = 0;
    for (uint32_t p = 0; p < n_ops; p++) {
        const RawOp *r = &ops[p];
        int do_inl = 0;
        RawOp *c_ops = NULL; uint32_t c_len = 0; uint16_t c_ns = 0;
        int32_t *c_op_k = NULL; V6StdKernel *c_ks = NULL; size_t c_nk = 0;
        if (r->tag == RT_CALL && (!(*io_op_k) || (*io_op_k)[p] < 0) &&
            r->tgt < cp->n_fns && r->tgt != fi && fn_inlined < 32 && cp->fn_can_inl[r->tgt] != 1) {
            const RawFn *cfn = &cp->orig_fns[r->tgt];
            if (cfn->code_len > 0 && cfn->code_len <= V6_INLINE_MAX && cfn->num_slots <= 64 &&
                cfn->arity <= 8 && cfn->ret_count <= 4 && (uint32_t)cur_slots + cfn->num_slots <= 238) {
                int hc = 0, he = 0; uint8_t cnd = 0, cng = 0;
                c_ops = decode_fn_slice(src, r->tgt, cfn, dirty_ok, &c_len, &cnd, &cng, &hc, &he, &c_op_k, &c_ks, &c_nk);
                c_ns = cfn->num_slots;
                if (!cnd && !cng && !he && c_len > 0 && c_len <= V6_INLINE_MAX) {
                    if (!hc) {
                        do_inl = 1;
                    } else if (allow_depth2) {
                        uint32_t c_len2 = 0; uint32_t *cr2 = NULL; size_t cs2 = 0;
                        RawOp *c_ops2 = inline_fn_pass(src, cp, r->tgt, c_ops, c_len, &c_ns, dirty_ok, 0, &c_op_k, &c_ks, &c_nk, &c_len2, &cr2, &cs2);
                        free(cr2);
                        if (c_ops2) { free(c_ops); c_ops = c_ops2; c_len = c_len2; }
                        int self_rec = 0;
                        for (uint32_t q = 0; q < c_len; q++) if (c_ops[q].tag == RT_CALL && (c_ops[q].tgt == fi || c_ops[q].tgt == r->tgt)) { self_rec = 1; break; }
                        if (!self_rec && c_len <= V6_INLINE_MAX && c_ns <= 64) {
                            if ((uint32_t)cur_slots + c_ns <= 238) do_inl = 1;
                        } else cp->fn_can_inl[r->tgt] = 1;
                    }
                } else cp->fn_can_inl[r->tgt] = 1;
                if (!do_inl) { free(c_ops); free(c_op_k); v6_free_kernels(c_ks, c_nk); c_ops = NULL; c_op_k = NULL; c_ks = NULL; c_nk = 0; }
            } else if (!(cfn->code_len > 0 && cfn->code_len <= V6_INLINE_MAX && cfn->num_slots <= 64 && cfn->arity <= 8 && cfn->ret_count <= 4)) {
                cp->fn_can_inl[r->tgt] = 1;
            }
        }
        if (!do_inl) {
            if (nops) {
                remap[p] = (uint32_t)nlen;
                if (nlen + 8 >= cap) {
                    size_t oc = cap; cap *= 2;
                    nops = (RawOp *)realloc(nops, cap * sizeof(RawOp));
                    nok = (int32_t *)realloc(nok, cap * sizeof(int32_t));
                    for (size_t z = oc; z < cap; z++) nok[z] = -1;
                }
                nops[nlen] = *r; nok[nlen] = (*io_op_k) ? (*io_op_k)[p] : -1;
                if (raw_is_branch(r->tag)) {
                    if (n_fix >= fix_cap) { fix_cap *= 2; fixes = (InlFix *)realloc(fixes, fix_cap * sizeof(InlFix)); }
                    fixes[n_fix++] = (InlFix){ (uint32_t)nlen, r->tgt, 0, 0 };
                }
                nlen++;
            }
            continue;
        }
        if (!nops) {
            cap = (size_t)n_ops * 2 + 256; fix_cap = cap;
            nops = (RawOp *)calloc(cap, sizeof(RawOp));
            nok = (int32_t *)malloc(cap * sizeof(int32_t));
            for (size_t z = 0; z < cap; z++) nok[z] = -1;
            nkn = *io_nk; nkc = nkn + 16;
            nk_arr = (V6StdKernel *)calloc(nkc, sizeof(V6StdKernel));
            nkd = (uint8_t *)calloc(nkc, 1);
            if (nkn && *io_ks) memcpy(nk_arr, *io_ks, nkn * sizeof(V6StdKernel));
            fixes = (InlFix *)malloc(fix_cap * sizeof(InlFix));
            remap = (uint32_t *)malloc((n_ops + 1) * sizeof(uint32_t));
            for (uint32_t q = 0; q < p; q++) {
                remap[q] = (uint32_t)nlen;
                nops[nlen] = ops[q]; nok[nlen] = (*io_op_k) ? (*io_op_k)[q] : -1;
                if (raw_is_branch(ops[q].tag)) {
                    if (n_fix >= fix_cap) { fix_cap *= 2; fixes = (InlFix *)realloc(fixes, fix_cap * sizeof(InlFix)); }
                    fixes[n_fix++] = (InlFix){ (uint32_t)nlen, ops[q].tgt, 0, 0 };
                }
                nlen++;
            }
        }
        remap[p] = (uint32_t)nlen;
        const RawFn *cfn = &cp->orig_fns[r->tgt];
        uint16_t car = cfn->arity, crc = cfn->ret_count, base = cur_slots;
        cur_slots += c_ns; fn_inlined++; (*out_sites)++;
        if (nlen + c_len + car + c_ns + crc * 4 + 16 >= cap) {
            size_t oc = cap; cap = cap * 2 + c_len + c_ns + 64;
            nops = (RawOp *)realloc(nops, cap * sizeof(RawOp));
            nok = (int32_t *)realloc(nok, cap * sizeof(int32_t));
            for (size_t z = oc; z < cap; z++) nok[z] = -1;
        }
        for (uint16_t k = 0; k < car; k++) { RawOp mv; memset(&mv, 0, sizeof(mv)); mv.tag = RT_MOV; mv.s0 = base + k; mv.s1 = r->s0 + k; nops[nlen++] = mv; }
        if (!dirty_ok) { for (uint16_t k = car; k < c_ns; k++) { RawOp z; memset(&z, 0, sizeof(z)); z.tag = RT_MOVI; z.s0 = base + k; z.imm = 0; nops[nlen++] = z; } }
        uint32_t c_map[256], c_br_start = (uint32_t)nlen;
        for (uint32_t q = 0; q < c_len; q++) {
            c_map[q] = (uint32_t)nlen;
            if (c_op_k && c_op_k[q] >= 0) {
                if (nkn >= nkc) { size_t okc = nkc; nkc = nkc * 2 + 16; nk_arr = (V6StdKernel *)realloc(nk_arr, nkc * sizeof(V6StdKernel)); nkd = (uint8_t *)realloc(nkd, nkc); memset(nkd + okc, 0, nkc - okc); }
                nk_arr[nkn] = c_ks[c_op_k[q]];
                if (nk_arr[nkn].bx) { V6BitExtra *cb = (V6BitExtra *)malloc(sizeof(V6BitExtra)); if (cb) *cb = *nk_arr[nkn].bx; else nk_arr[nkn].valid = 0; nk_arr[nkn].bx = cb; }
                v6_map_kslots(&nk_arr[nkn], base, NULL); nkd[nkn] = 1; nok[nlen] = (int32_t)nkn++;
            }
            RawOp cr = c_ops[q]; shift_raw_op_slots(&cr, base);
            if (cr.tag == RT_RET) {
                for (uint16_t k = 0; k < crc; k++) { RawOp mv; memset(&mv, 0, sizeof(mv)); mv.tag = RT_MOV; mv.s0 = r->s1 + k; mv.s1 = cr.s0 + k; nops[nlen++] = mv; }
                RawOp j; memset(&j, 0, sizeof(j)); j.tag = RT_JMP;
                if (n_fix >= fix_cap) { fix_cap *= 2; fixes = (InlFix *)realloc(fixes, fix_cap * sizeof(InlFix)); }
                fixes[n_fix++] = (InlFix){ (uint32_t)nlen, 0, 1, p + 1 };
                nops[nlen++] = j;
            } else nops[nlen++] = cr;
        }
        for (uint32_t idx = c_br_start; idx < (uint32_t)nlen; idx++) {
            if (raw_is_branch(nops[idx].tag)) {
                int is_ret_jmp = 0;
                for (size_t fi2 = n_fix; fi2 > 0; fi2--) {
                    if (fixes[fi2 - 1].br_idx == idx) { is_ret_jmp = 1; break; }
                    if (fixes[fi2 - 1].br_idx < c_br_start) break;
                }
                if (!is_ret_jmp && nops[idx].tgt < c_len) nops[idx].tgt = c_map[nops[idx].tgt];
            }
            if (nok[idx] >= 0) {
                V6StdKernel *ck = &nk_arr[nok[idx]];
                if (ck->tgt0 != UINT32_MAX) ck->tgt0 = (ck->tgt0 < c_len) ? c_map[ck->tgt0] : UINT32_MAX;
                if (ck->tgt1 != UINT32_MAX) ck->tgt1 = (ck->tgt1 < c_len) ? c_map[ck->tgt1] : UINT32_MAX;
                if (ck->tgt2 != UINT32_MAX) ck->tgt2 = (ck->tgt2 < c_len) ? c_map[ck->tgt2] : UINT32_MAX;
            }
        }
        free(c_ops); free(c_op_k); v6_free_kernels(c_ks, c_nk);
    }
    if (!nops) { *out_n = n_ops; *out_remap = NULL; return NULL; }
    remap[n_ops] = (uint32_t)nlen;
    for (size_t i = 0; i < n_fix; i++) {
        uint32_t old_t = fixes[i].is_ret_after ? fixes[i].after_old_pc : fixes[i].old_tgt;
        nops[fixes[i].br_idx].tgt = (old_t <= n_ops) ? remap[old_t] : (uint32_t)nlen;
    }
    for (size_t ki = 0; ki < nkn; ki++) if (nk_arr[ki].valid && !nkd[ki]) {
        if (nk_arr[ki].tgt0 != UINT32_MAX) nk_arr[ki].tgt0 = (nk_arr[ki].tgt0 <= n_ops) ? remap[nk_arr[ki].tgt0] : UINT32_MAX;
        if (nk_arr[ki].tgt1 != UINT32_MAX) nk_arr[ki].tgt1 = (nk_arr[ki].tgt1 <= n_ops) ? remap[nk_arr[ki].tgt1] : UINT32_MAX;
        if (nk_arr[ki].tgt2 != UINT32_MAX) nk_arr[ki].tgt2 = (nk_arr[ki].tgt2 <= n_ops) ? remap[nk_arr[ki].tgt2] : UINT32_MAX;
    }
    free(nkd); free(*io_op_k); free(*io_ks);
    if (nkn == 0) { free(nok); free(nk_arr); *io_op_k = NULL; *io_ks = NULL; *io_nk = 0; }
    else { *io_op_k = nok; *io_ks = nk_arr; *io_nk = nkn; }
    free(fixes); *io_slots = cur_slots; *out_n = (uint32_t)nlen; *out_remap = remap;
    return nops;
}

static int compile_v6_one_fn(CompiledProg *cp, const V6Src *src, uint32_t fi, uint8_t dirty_ok) {
    if (fi >= cp->n_fns) return 0;
    if (cp->fn_code[fi]) return 1;
    const RawFn *orig_fn = &cp->orig_fns[fi];
    uint32_t orig_len = 0; uint8_t has_natdiv = 0;
    int32_t *op_k = NULL; V6StdKernel *ks = NULL; size_t n_ks = 0;
    RawOp *ops = decode_fn_slice(src, fi, orig_fn, dirty_ok, &orig_len, &has_natdiv, NULL, NULL, NULL, &op_k, &ks, &n_ks);
    if (orig_len == 0) {
        free(ops); free(op_k); v6_free_kernels(ks, n_ks);
        Ins *code = (Ins *)calloc(4, sizeof(Ins));
        code[0].fn = h_c_trap;
        cp->fn_code[fi] = code; cp->fns[fi].entry_pc = code;
        return 1;
    }
    uint32_t cur_len = orig_len;
    uint16_t cur_slots = orig_fn->num_slots;
    uint32_t *orig_to_cur = (uint32_t *)malloc((orig_len + 1) * sizeof(uint32_t));
    for (uint32_t q = 0; q <= orig_len; q++) orig_to_cur[q] = q;

    if (V6_INLINE_MAX > 0) {
        size_t s1 = 0; uint32_t len1 = 0; uint32_t *r1 = NULL;
        RawOp *ops1 = inline_fn_pass(src, cp, fi, ops, cur_len, &cur_slots, dirty_ok, 1, &op_k, &ks, &n_ks, &len1, &r1, &s1);
        if (ops1) {
            for (uint32_t q = 0; q <= orig_len; q++) orig_to_cur[q] = r1[orig_to_cur[q]];
            free(ops); free(r1); ops = ops1; cur_len = len1;
        }
    }

    RawProg rp;
    rp.ops = ops; rp.n_ops = cur_len; rp.fns = cp->orig_fns; rp.n_fns = cp->n_fns;
    rp.is_target = (uint8_t *)calloc(cur_len + 1, 1);
    rp.op_kernel = op_k; rp.kernels = ks; rp.n_kernels = n_ks;
    rp.is_target[0] = 1; rp.is_target[cur_len] = 1;
    for (uint32_t p = 0; p < cur_len; p++) {
        if (raw_is_branch(ops[p].tag) && ops[p].tgt < cur_len) rp.is_target[ops[p].tgt] = 1;
        if (ops[p].tag == RT_CALL && p + 1 < cur_len) rp.is_target[p + 1] = 1;
        if (op_k && op_k[p] >= 0) {
            rp.is_target[p] = 1;
            const V6StdKernel *ck = &ks[op_k[p]];
            if (ck->tgt0 < cur_len) rp.is_target[ck->tgt0] = 1;
            if (ck->tgt1 < cur_len) rp.is_target[ck->tgt1] = 1;
            if (ck->tgt2 < cur_len) rp.is_target[ck->tgt2] = 1;
        }
    }

    uint8_t zero = 255, sink = 254; uint16_t stride = cur_slots + 2, new_ns = cur_slots;
    renumber_slots_hot_zero_fn(&rp, fi, &new_ns, &zero, &sink, &stride);
    Live256 *live_out = compute_liveness_fn(&rp, orig_fn->ret_count);

    uint8_t ro_m = 0;
    if (V6_ARM64_K8) {
        uint8_t wr = 0;
        for (uint32_t p = 0; p < cur_len; p++) {
            if (ops[p].tag == RT_CALL) continue;
            Live256 od, ou; raw_op_defs_uses(&rp, &ops[p], &od, &ou);
            wr |= (uint8_t)(od.w[0] & 0xffU);
        }
        if (sink < 8) wr |= (uint8_t)(1U << sink);
        ro_m = (uint8_t)(~wr);
    }

    uint32_t *new_pc_map = (uint32_t *)malloc((cur_len + 1) * sizeof(uint32_t));
    size_t cap_ins = (size_t)cur_len * 3 + 64, pos = 0;
    Ins *code = (Ins *)malloc(cap_ins * sizeof(Ins));
    typedef struct InsMeta { uint32_t pos; uint8_t sl; } InsMeta;
    size_t cap_meta = (size_t)cur_len + 64, n_meta = 0;
    InsMeta *meta = (InsMeta *)malloc(cap_meta * sizeof(InsMeta));
    size_t cap_br = (size_t)cur_len * 4 + 64, n_br = 0;
    BrPatch *brs = (BrPatch *)malloc(cap_br * sizeof(BrPatch));

    if (has_natdiv && orig_fn->arity == 6 && orig_fn->ret_count == 0) {
        code[pos].fn = h_nat_divmod;
        meta[n_meta++] = (InsMeta){ (uint32_t)pos, 1 };
        pos += 1;
    }

    uint32_t *bb_end_at = (uint32_t *)calloc(cur_len + 1, sizeof(uint32_t));
    for (uint32_t p = 0; p < cur_len; ) {
        uint32_t st = p++;
        while (p < cur_len && !rp.is_target[p] && !raw_is_bb_end(ops[p-1].tag)) p++;
        bb_end_at[st] = p;
    }
    for (uint32_t p = 0; p < cur_len; p++) {
        if (ops[p].tag == RT_JMP) {
            uint32_t tgt = ops[p].tgt;
            for (int ch = 0; ch < 6 && tgt < cur_len && ops[tgt].tag == RT_JMP && ops[tgt].tgt != tgt; ch++) tgt = ops[tgt].tgt;
            if (tgt < cur_len) {
                uint32_t ten = bb_end_at[tgt];
                if (ten > tgt && ten - tgt <= 6 && ten < cur_len) rp.is_target[ten] = 1;
            }
        }
    }

    size_t seq_cap = (cur_len + 16) < 4096 ? (cur_len + 16) : 4096;
    ensure_v6_scratch(seq_cap);
    RawOp *bb_seq = g_sc_seq; Live256 *bb_lv = g_sc_lv; uint8_t *dead_buf = g_sc_dead;
    size_t u_cap = g_sc_cap * 2 + 64;
    UOp *ebb_uops = g_sc_uops; int *dp_cost = g_sc_dpc; uint8_t *dp_len = g_sc_dpl;

    for (uint32_t i = 0; i < cur_len; ) {
        uint32_t ebb_st = i, first_en = bb_end_at[ebb_st];
        if (first_en <= ebb_st) first_en = ebb_st + 1;
        if (pos + 256 > cap_ins) { cap_ins = cap_ins * 2 + 512; code = (Ins *)realloc(code, cap_ins * sizeof(Ins)); }
        if (n_br + 128 > cap_br) { cap_br = cap_br * 2 + 256; brs = (BrPatch *)realloc(brs, cap_br * sizeof(BrPatch)); }

        if (new_ns >= 250) {
            for (uint32_t p = ebb_st; p < first_en; p++) {
                new_pc_map[p] = (uint32_t)pos;
                UOp u; emit_fallback_uop(&rp, &ops[p], stride, orig_fn->ret_count, &u);
                code[pos].fn = u.fb_fn;
                memcpy(code[pos].b, u.payload, u.fb_slots == 2 ? 24 : 8);
                if (u.fb_broff >= 0) brs[n_br++] = (BrPatch){ (uint32_t)pos, u.br_tgt, (uint8_t)(8 + u.fb_broff) };
                pos += u.fb_slots;
            }
            i = first_en; continue;
        }

        int has_kp = 0;
        if (op_k && op_k[ebb_st] >= 0 && ks) {
            const V6StdKernel *kd = &ks[op_k[ebb_st]];
            if (kd->valid) {
                memset(code[pos].b, 0, 24);
                Handler kh = v6_emit_std_ins(kd, code[pos].b);
                if (kh) {
                    new_pc_map[ebb_st] = (uint32_t)pos; code[pos].fn = kh;
                    if (kd->tgt0 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, kd->tgt0, 16 };
                    if (kd->tgt1 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, kd->tgt1, 20 };
                    if (kd->tgt2 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, kd->tgt2, 24 };
                    if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 128; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }
                    meta[n_meta++] = (InsMeta){ (uint32_t)pos, 2 };
                    pos += 2; has_kp = 1;
                }
            }
        }
        UOp mk_u; int kl = 0; uint8_t st_tag = ops[ebb_st].tag;
        if (!has_kp && (st_tag == RT_SHLI || st_tag == RT_JULT) &&
            ((kl = try_emit_limb_addsub4_v6(&rp, live_out, ebb_st, cur_len, &mk_u)) > 0 ||
             (kl = try_emit_limb_addc_cond_kernel(&rp, live_out, ebb_st, cur_len, &mk_u)) > 0 ||
             (kl = try_emit_addmul1_v6(&rp, live_out, ebb_st, cur_len, &mk_u)) > 0 ||
             (kl = try_emit_limb_mul_v6(&rp, live_out, ebb_st, cur_len, &mk_u)) > 0 ||
             (kl = try_emit_mulsub_v6(&rp, live_out, ebb_st, cur_len, &mk_u)) > 0)) {
            for (uint32_t p = ebb_st; p < ebb_st + (uint32_t)kl; p++) new_pc_map[p] = (uint32_t)pos;
            code[pos].fn = mk_u.fb_fn; memcpy(code[pos].b, mk_u.payload, 8);
            if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 128; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }
            meta[n_meta++] = (InsMeta){ (uint32_t)pos, 1 };
            pos += 1; i = ebb_st + (uint32_t)kl; continue;
        }
        uint32_t scan_br2 = UINT32_MAX, scan_br3 = UINT32_MAX;
        if (!has_kp && (st_tag == RT_SHLI || st_tag == RT_JEQ || st_tag == RT_LD1) &&
            (kl = try_emit_scan_kernel(&rp, live_out, ebb_st, cur_len, sink, &mk_u, &scan_br2, &scan_br3)) > 0) {
            for (uint32_t p = ebb_st; p < ebb_st + (uint32_t)kl; p++) new_pc_map[p] = (uint32_t)pos;
            code[pos].fn = mk_u.fb_fn;
            memset(code[pos].b, 0, (size_t)mk_u.fb_slots * 16 - 8);
            memcpy(code[pos].b, mk_u.payload, mk_u.fb_slots == 2 ? 24 : 8);
            if (mk_u.fb_broff >= 0) brs[n_br++] = (BrPatch){ (uint32_t)pos, mk_u.br_tgt, (uint8_t)(8 + mk_u.fb_broff) };
            if (scan_br2 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, scan_br2, (uint8_t)(8 + (scan_br3 != UINT32_MAX ? 16 : 12)) };
            if (scan_br3 != UINT32_MAX) brs[n_br++] = (BrPatch){ (uint32_t)pos, scan_br3, (uint8_t)(8 + 20) };
            if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 128; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }
            meta[n_meta++] = (InsMeta){ (uint32_t)pos, mk_u.fb_slots };
            pos += mk_u.fb_slots; i = ebb_st + (uint32_t)kl; continue;
        }
        if (!has_kp && (st_tag == RT_SHLI || st_tag == RT_ADDM) &&
            try_emit_std_kernel(&rp, live_out, ebb_st, first_en, sink, &mk_u)) {
            for (uint32_t p = ebb_st; p < first_en; p++) new_pc_map[p] = (uint32_t)pos;
            code[pos].fn = mk_u.fb_fn; memcpy(code[pos].b, mk_u.payload, mk_u.fb_slots == 2 ? 24 : 8);
            if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 128; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }
            meta[n_meta++] = (InsMeta){ (uint32_t)pos, mk_u.fb_slots };
            pos += mk_u.fb_slots; i = first_en; continue;
        }

        size_t nu = 0; uint32_t cur_st = ebb_st, ebb_en = ebb_st, extra_ft_jmp = UINT32_MAX;
        while (cur_st < cur_len && nu + 32 < u_cap) {
            uint32_t cur_en = bb_end_at[cur_st];
            if (cur_en <= cur_st) cur_en = cur_st + 1;
            if (cur_st > ebb_st && (rp.is_target[cur_st] || (cur_en - cur_st >= 4 && ops[cur_en - 1].tgt == cur_st))) break;
            if (cur_st > ebb_st && nu + (cur_en - cur_st) * 2 + 32 >= u_cap) break;
            size_t slen = 0;
            for (uint32_t p = cur_st; p < cur_en && slen < seq_cap; p++) { bb_seq[slen] = ops[p]; bb_lv[slen] = live_out[p]; slen++; }
            int hops = 0;
            while (hops < 2 && slen >= 1 && slen < seq_cap && bb_seq[slen - 1].tag == RT_JMP) {
                uint32_t tgt = bb_seq[slen - 1].tgt;
                for (int ch = 0; ch < 6 && tgt < cur_len && ops[tgt].tag == RT_JMP && ops[tgt].tgt != tgt; ch++) tgt = ops[tgt].tgt;
                bb_seq[slen - 1].tgt = tgt;
                if (tgt >= cur_len || (op_k && op_k[tgt] >= 0)) break;
                uint32_t ten = bb_end_at[tgt];
                if (ten <= tgt || ten - tgt > 6) break;
                const RawOp *tlast = &ops[ten - 1];
                int uncond = (tlast->tag == RT_RET || tlast->tag == RT_JMP || tlast->tag == RT_TRAP || tlast->tag == RT_LIMB_KERN);
                int same_ft = (ten == cur_en && tlast->tag != RT_CALL);
                int cond_br = (raw_is_branch(tlast->tag) && tlast->tag != RT_JMP && tlast->tag != RT_LIMB_KERN);
                if (!uncond && !same_ft && !cond_br) break;
                if (raw_is_branch(tlast->tag) && tlast->tgt == tgt) break;
                if (!uncond && !same_ft && ten < cur_len && !rp.is_target[ten]) break;
                slen--;
                for (uint32_t p = tgt; p < ten && slen < seq_cap; p++) { bb_seq[slen] = ops[p]; bb_lv[slen] = live_out[p]; slen++; }
                if (!uncond && !same_ft) { extra_ft_jmp = ten; break; }
                hops++;
            }
            nu += opt_and_lower_single_bb(&rp, stride, orig_fn->ret_count, bb_seq, bb_lv, dead_buf, slen, sink, zero, ebb_uops + nu);
            ebb_en = cur_en;
            if (extra_ft_jmp != UINT32_MAX || raw_is_uncond_end(ops[cur_en - 1].tag)) break;
            cur_st = cur_en;
        }

        for (uint32_t p = ebb_st; p < ebb_en; p++) if (!has_kp || p > ebb_st) new_pc_map[p] = (uint32_t)pos;
        if (pos + nu * 3 + 64 > cap_ins) { cap_ins = cap_ins * 2 + nu * 4 + 256; code = (Ins *)realloc(code, cap_ins * sizeof(Ins)); }
        if (n_br + nu * 2 + 32 > cap_br) { cap_br = cap_br * 2 + nu * 2 + 256; brs = (BrPatch *)realloc(brs, cap_br * sizeof(BrPatch)); }

        dp_cost[nu] = 0;
        for (int k = (int)nu - 1; k >= 0; k--) {
            int best = 10 + dp_cost[k + 1]; uint8_t bl = 1;
            if (ebb_uops[k].kind < UK_COUNT) {
                if (k + 2 <= (int)nu) { const Rule2 *r2 = match_r2(&ebb_uops[k], &ebb_uops[k+1]); if (r2) { int c = 10 - (r2->cr1 ? 1 : 0) + dp_cost[k + 2]; if (c < best) { best = c; bl = 2; } } }
                if (k + 3 <= (int)nu) {
                    const Rule3 *r3 = match_r3(&ebb_uops[k], &ebb_uops[k+1], &ebb_uops[k+2]);
                    if (r3) { int c = 10 - ((r3->cr1?1:0)+(r3->cr2?1:0)) + dp_cost[k + 3]; if (c < best) { best = c; bl = 3; } }
                    else if (ebb_uops[k].kind == UK_SHRAND && ebb_uops[k+1].kind == UK_BITR && ebb_uops[k+1].payload[3] == 2 &&
                             ebb_uops[k+2].kind == UK_BITR && ebb_uops[k+2].payload[3] == 1 &&
                             check_chain(&ebb_uops[k], &ebb_uops[k+1], CR_B) && check_chain(&ebb_uops[k+1], &ebb_uops[k+2], CR_B)) {
                        int c = 8 + dp_cost[k + 3]; if (c < best) { best = c; bl = 3; }
                    }
                }
                if (k + 4 <= (int)nu) { const Rule4 *r4 = match_r4(&ebb_uops[k], &ebb_uops[k+1], &ebb_uops[k+2], &ebb_uops[k+3]); if (r4) { int c = 10 - ((r4->cr1?1:0)+(r4->cr2?1:0)+(r4->cr3?1:0)) + dp_cost[k + 4]; if (c < best) { best = c; bl = 4; } } }
            }
            dp_cost[k] = best; dp_len[k] = bl;
        }

        int acc0_slot = -1, acc1_slot = -1; (void)acc0_slot; (void)acc1_slot;
        uint8_t vs_valid = ro_m; (void)vs_valid;
        for (size_t k = 0; k < nu; ) {
            uint8_t len = dp_len[k];
            if (ebb_uops[k].kind == UK_FALLBACK) {
                code[pos].fn = ebb_uops[k].fb_fn;
                memset(code[pos].b, 0, (size_t)ebb_uops[k].fb_slots * 16 - 8);
                memcpy(code[pos].b, ebb_uops[k].payload, ebb_uops[k].fb_slots == 2 ? 24 : 8);
                if (ebb_uops[k].fb_broff >= 0) brs[n_br++] = (BrPatch){ (uint32_t)pos, ebb_uops[k].br_tgt, (uint8_t)(8 + ebb_uops[k].fb_broff) };
                if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 128; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }
                meta[n_meta++] = (InsMeta){ (uint32_t)pos, ebb_uops[k].fb_slots };
                pos += ebb_uops[k].fb_slots;
                if (V6_ACC_MODE >= 1 && (ebb_uops[k].fb_fn == h_c_abs32 || ebb_uops[k].fb_fn == h_c_sext8_cneg || ebb_uops[k].fb_fn == h_c_abs32_ld1_cneg) && ebb_uops[k].out_slot != sink) {
                    if (V6_ACC_MODE == 2) acc1_slot = (acc0_slot == (int)ebb_uops[k].out_slot) ? -1 : acc0_slot;
                    acc0_slot = ebb_uops[k].out_slot;
                } else { acc0_slot = -1; acc1_slot = -1; }
                vs_valid = ro_m;
                k += 1; continue;
            }
            Handler fn = NULL; uint8_t sl = 1; uint8_t eff_kind = ebb_uops[k].kind;
            int k8_wt_slot = -1;
            if (len == 1) {
                UOp *u0 = &ebb_uops[k];
                if (eff_kind == UK_BITR) { if (u0->payload[3]==1) eff_kind=UK_AND_RR; else if (u0->payload[3]==2) eff_kind=UK_XOR_RR; else if (u0->payload[3]==3) eff_kind=UK_OR_RR; }
                else if (eff_kind == UK_JLT_RR) eff_kind = u0->payload[2] ? UK_JUGE_RR : UK_JULT_RR;
                else if (eff_kind == UK_JEQ_RI8 && u0->payload[1]) eff_kind = UK_JNE_RI8;
                else if (eff_kind == UK_JEQ_RI32 && u0->payload[1]) eff_kind = UK_JNE_RI32;
                else if (eff_kind == UK_LD4 && u0->payload[2] == zero) eff_kind = UK_LD4D;
                else if (eff_kind == UK_LD8 && u0->payload[2] == zero) eff_kind = UK_LD8D;
                else if (eff_kind == UK_LD1 && u0->payload[2] == zero) eff_kind = UK_LD1D;
                u0->kind = eff_kind;
                fn = g_u1_fn[eff_kind]; sl = g_u1_sl[eff_kind];
#if V6_ARM64_K8
                for (size_t ki = 0; ki < g_n_k8; ki++) {
                    if (g_k8[ki].kind == eff_kind && g_k8[ki].role == 5) {
                        uint8_t s = g_k8[ki].slot;
                        int is_self = (eff_kind == UK_INCJLT) ? (u0->payload[0] == s) : (u0->payload[0] == s && u0->payload[1] == s);
                        if (is_self && ((vs_valid >> s) & 1U)) { fn = g_k8[ki].fn; k8_wt_slot = s; break; }
                    }
                }
#endif
#if V6_ACC_MODE >= 2
                if (fn == g_u1_fn[eff_kind] && acc0_slot >= 0 && acc1_slot >= 0) {
                    for (size_t ai = 0; ai < g_n_acc2; ai++)
                        if (g_acc2[ai].kind == eff_kind && check_acc_role(u0, g_acc2[ai].r0_role, (uint8_t)acc0_slot) && check_acc_role(u0, g_acc2[ai].r1_role, (uint8_t)acc1_slot)) { fn = g_acc2[ai].fn; break; }
                }
#endif
#if V6_ACC_MODE >= 1
                if (fn == g_u1_fn[eff_kind] && acc0_slot >= 0) {
                    for (size_t ai = 0; ai < g_n_acc1; ai++)
                        if (g_acc1[ai].kind == eff_kind && check_acc_role(u0, g_acc1[ai].role, (uint8_t)acc0_slot)) { fn = g_acc1[ai].fn; break; }
                }
#endif
#if V6_ACC_MODE >= 2
                if (fn == g_u1_fn[eff_kind] && acc1_slot >= 0) {
                    for (size_t ai = 0; ai < g_n_acc_r1; ai++)
                        if (g_acc_r1[ai].kind == eff_kind && check_acc_role(u0, g_acc_r1[ai].role, (uint8_t)acc1_slot)) { fn = g_acc_r1[ai].fn; break; }
                }
#endif
#if V6_ARM64_K8
                if (fn == g_u1_fn[eff_kind]) {
                    for (size_t ki = 0; ki < g_n_k8; ki++)
                        if (g_k8[ki].kind == eff_kind && g_k8[ki].role != 5 && ((vs_valid >> g_k8[ki].slot) & 1U) && check_acc_role(u0, g_k8[ki].role, g_k8[ki].slot)) { fn = g_k8[ki].fn; break; }
                }
#endif
            } else if (len == 2) {
                const Rule2 *r = match_r2(&ebb_uops[k], &ebb_uops[k+1]); fn = r->fn; sl = r->sl;
                if (fn == h_u_SHRAND__b_BITR && ebb_uops[k+1].payload[3] == 2) fn = h_u_SHRAND__b_XOR_RR;
#if V6_ACC_MODE >= 1
                if (acc0_slot >= 0 && g_n_acc_r2 > 0) {
                    for (size_t ai = 0; ai < g_n_acc_r2; ai++)
                        if (g_acc_r2[ai].orig_fn == fn && check_acc_role(&ebb_uops[k], g_acc_r2[ai].role, (uint8_t)acc0_slot)) { fn = g_acc_r2[ai].acc_fn; break; }
                }
#endif
                if (g_n_ns2 > 0) {
                    const UOp *u0 = &ebb_uops[k], *u1 = &ebb_uops[k+1];
                    uint8_t s = u0->out_slot;
                    if (s != 255) {
                        for (size_t ni = 0; ni < g_n_ns2; ni++) {
                            if (g_ns2[ni].orig_fn == fn) {
                                uint8_t ocr = g_ns2[ni].other_cr;
                                if ((!ocr || !check_acc_role(u1, ocr, s)) &&
                                    (s == sink || (u1->kind < UK_COUNT && g_uk_out[u1->kind] && u1->out_slot == s) || !lv_get(&u1->lv_after, s))) {
                                    fn = g_ns2[ni].ns_fn;
                                }
                                break;
                            }
                        }
                    }
                }
            } else if (len == 3) {
                const Rule3 *r = match_r3(&ebb_uops[k], &ebb_uops[k+1], &ebb_uops[k+2]);
                if (r) { fn = r->fn; sl = r->sl; }
                else { fn = h_u_SHRAND__b_XOR_RR__b_AND_RR; sl = 2; }
            }
            else { const Rule4 *r = match_r4(&ebb_uops[k], &ebb_uops[k+1], &ebb_uops[k+2], &ebb_uops[k+3]); fn = r->fn; sl = r->sl; }

            if (len >= 2 && g_n_spec_br > 0) {
                for (size_t si = 0; si < g_n_spec_br; si++) {
                    if (g_spec_br[si].orig_fn == fn) {
                        const UOp *ub = &ebb_uops[k + g_spec_br[si].br_idx];
                        uint8_t stg = g_spec_br[si].stag;
                        int ok_sp = (stg == 1 && ub->kind == UK_JS8 && ub->payload[1] == 3) ||
                                    (stg == 2 && ub->kind == UK_JS8 && ub->payload[1] == 0) ||
                                    (stg == 3 && ub->kind == UK_JTST32 && ub->payload[1] == 0 && p_u32(ub->payload + 8) == 0x80000000U) ||
                                    (stg == 4 && ub->kind == UK_JTST32 && ub->payload[1] == 1 && p_u32(ub->payload + 8) == 0x80000000U);
                        if (ok_sp) { fn = g_spec_br[si].spec_fn; break; }
                    }
                }
            }

            code[pos].fn = fn;
            memset(code[pos].b, 0, (size_t)sl * 16 - 8);
            size_t poff = 0;
            for (uint8_t j = 0; j < len; j++) {
                uint8_t uk = ebb_uops[k + j].kind, psz = g_uk_sz[uk];
                memcpy(code[pos].b + poff, ebb_uops[k + j].payload, psz);
                if (g_uk_broff[uk] >= 0) brs[n_br++] = (BrPatch){ (uint32_t)pos, ebb_uops[k + j].br_tgt, (uint8_t)(8 + poff + g_uk_broff[uk]) };
                poff += psz;
            }
            if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 128; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }
            meta[n_meta++] = (InsMeta){ (uint32_t)pos, sl };
            pos += sl;

#if V6_ARM64_K8
            if (k8_wt_slot >= 0) vs_valid |= (uint8_t)(1U << k8_wt_slot);
            else {
                for (uint8_t j = 0; j < len; j++) {
                    const UOp *uj = &ebb_uops[k + j]; uint8_t ujk = uj->kind;
                    if (ujk < UK_COUNT && g_uk_out[ujk] && uj->out_slot < 8) vs_valid &= (uint8_t)~(1U << uj->out_slot);
                    if (ujk == UK_INCJLT && uj->payload[0] < 8) vs_valid &= (uint8_t)~(1U << uj->payload[0]);
                    if (ujk == UK_LD4S || ujk == UK_LD8S || ujk == UK_ST4S) { if (uj->payload[4] < 8) vs_valid &= (uint8_t)~(1U << uj->payload[4]); if (uj->payload[5] < 8) vs_valid &= (uint8_t)~(1U << uj->payload[5]); }
                    else if (ujk == UK_LD1S && uj->payload[4] < 8) vs_valid &= (uint8_t)~(1U << uj->payload[4]);
                    else if (ujk == UK_ST4I && uj->payload[3] < 8) vs_valid &= (uint8_t)~(1U << uj->payload[3]);
                }
            }
#endif
#if V6_ACC_MODE == 1
            {
                const UOp *ulast = &ebb_uops[k + len - 1];
                if (ulast->kind < UK_COUNT && g_uk_out[ulast->kind] && ulast->out_slot != 255 && ulast->out_slot != sink) {
                    acc0_slot = ulast->out_slot;
                } else {
                    for (uint8_t j = 0; j < len; j++) {
                        uint8_t ujk = ebb_uops[k + j].kind;
                        if (ujk == UK_INCJLT && ebb_uops[k + j].payload[0] == (uint8_t)acc0_slot) acc0_slot = -1;
                        if (ujk < UK_COUNT && g_uk_out[ujk] && ebb_uops[k + j].out_slot == (uint8_t)acc0_slot) acc0_slot = -1;
                        if (ujk == UK_LD4S || ujk == UK_LD8S || ujk == UK_ST4S) { if (ebb_uops[k+j].payload[4]==(uint8_t)acc0_slot||ebb_uops[k+j].payload[5]==(uint8_t)acc0_slot) acc0_slot=-1; }
                        else if (ujk == UK_LD1S && ebb_uops[k+j].payload[4]==(uint8_t)acc0_slot) acc0_slot=-1;
                        else if (ujk == UK_ST4I && ebb_uops[k+j].payload[3]==(uint8_t)acc0_slot) acc0_slot=-1;
                    }
                }
            }
#elif V6_ACC_MODE == 2
            for (uint8_t j = 0; j < len; j++) {
                const UOp *uj = &ebb_uops[k + j]; uint8_t ujk = uj->kind;
                if (ujk == UK_INCJLT) { if (uj->payload[0]==(uint8_t)acc0_slot) acc0_slot=-1; if (uj->payload[0]==(uint8_t)acc1_slot) acc1_slot=-1; }
                if (ujk == UK_LD4S || ujk == UK_LD8S || ujk == UK_ST4S) {
                    uint8_t s4=uj->payload[4], s5=uj->payload[5];
                    if (s4==(uint8_t)acc0_slot||s5==(uint8_t)acc0_slot) acc0_slot=-1;
                    if (s4==(uint8_t)acc1_slot||s5==(uint8_t)acc1_slot) acc1_slot=-1;
                } else if (ujk == UK_LD1S) { if (uj->payload[4]==(uint8_t)acc0_slot) acc0_slot=-1; if (uj->payload[4]==(uint8_t)acc1_slot) acc1_slot=-1; }
                else if (ujk == UK_ST4I) { if (uj->payload[3]==(uint8_t)acc0_slot) acc0_slot=-1; if (uj->payload[3]==(uint8_t)acc1_slot) acc1_slot=-1; }
                if (ujk < UK_COUNT && g_uk_out[ujk]) {
                    uint8_t os = uj->out_slot; int prev0 = acc0_slot;
                    if (prev0 == (int)os) prev0 = -1;
                    acc1_slot = prev0; acc0_slot = (os != 255 && os != sink) ? (int)os : -1;
                }
            }
#endif
            k += len;
        }
        if (extra_ft_jmp != UINT32_MAX) {
            code[pos].fn = g_u1_fn[UK_JMP]; memset(code[pos].b, 0, 8);
            brs[n_br++] = (BrPatch){ (uint32_t)pos, extra_ft_jmp, 8 };
            if (n_meta >= cap_meta) { cap_meta = cap_meta * 2 + 128; meta = (InsMeta *)realloc(meta, cap_meta * sizeof(InsMeta)); }
            meta[n_meta++] = (InsMeta){ (uint32_t)pos, 1 };
            pos += 1;
        }
        i = ebb_en;
    }
    new_pc_map[cur_len] = (uint32_t)pos;
    if (pos + 4 > cap_ins) { cap_ins = pos + 8; code = (Ins *)realloc(code, cap_ins * sizeof(Ins)); }
    memset(&code[pos], 0, 4 * sizeof(Ins)); code[pos].fn = h_c_trap;
    for (size_t bi = 0; bi < n_br; bi++) {
        uint32_t tgt_rpc = brs[bi].tgt_rpc;
        for (int hop = 0; hop < 8 && tgt_rpc < cur_len && ops[tgt_rpc].tag == RT_JMP && (!op_k || op_k[tgt_rpc] < 0); hop++) {
            if (ops[tgt_rpc].tgt == tgt_rpc) break;
            tgt_rpc = ops[tgt_rpc].tgt;
        }
        uint32_t tgt_pos = (tgt_rpc <= cur_len) ? new_pc_map[tgt_rpc] : (uint32_t)pos;
        int32_t rel = (int32_t)(((intptr_t)tgt_pos - (intptr_t)brs[bi].ins_pos) * (intptr_t)sizeof(Ins));
        memcpy((char *)&code[brs[bi].ins_pos] + brs[bi].field_off, &rel, 4);
    }
    if (g_n_clones > 0) {
        for (int m = (int)n_meta - 1; m >= 0; m--) {
            uint32_t p = meta[m].pos; uint8_t sl = meta[m].sl; Handler fn = code[p].fn;
            for (size_t ci = 0; ci < g_n_clones; ci++) {
                if (g_clones[ci].fns[0] == fn) {
                    uint32_t K = g_clones[ci].K, k = 0;
                    if (g_clones[ci].mode == 1) k = ((p * 2654435761u) >> 24) & (K - 1);
                    else if (g_clones[ci].mode == 2) { uintptr_t nh = (p + sl < pos) ? (uintptr_t)code[p + sl].fn : 0; k = (uint32_t)((nh >> 5) ^ (nh >> 11) ^ (nh >> 17)) & (K - 1); }
                    code[p].fn = g_clones[ci].fns[k]; break;
                }
            }
        }
    }
    uint32_t *pc_map = (uint32_t *)malloc((orig_len + 1) * sizeof(uint32_t));
    for (uint32_t q = 0; q <= orig_len; q++) pc_map[q] = (orig_to_cur[q] <= cur_len) ? new_pc_map[orig_to_cur[q]] : 0;
    cp->fn_code[fi] = code; cp->fn_pc_map[fi] = pc_map;
    cp->fn_kernels[fi] = ks; cp->fn_n_kernels[fi] = n_ks;
    cp->fns[fi].entry_pc = &code[0];
    cp->fns[fi].num_slots = new_ns; cp->fns[fi].stride = stride;
    cp->fns[fi].zero_slot = zero; cp->fns[fi].sink_slot = sink;

    free(meta); free(orig_to_cur); free(new_pc_map); free(bb_end_at); free(brs); free(live_out); free(rp.is_target); free(op_k); free(ops);
    return 1;
}

static inline void ensure_v6_prog(const V6Src *src, uint8_t dirty_ok) {
    const uint8_t *wb = src->wb; size_t wsz = src->wsz;
    size_t nf = lean_array_size(src->fns_arr), nc = lean_array_size(src->cold_arr);
    size_t nstd = src->std_arr ? lean_array_size(src->std_arr) : 0;
    uint64_t wf = wsz >= 8 ? rd64(wb) : 0;
    uint64_t wm = wsz >= 16 ? rd64(wb + ((wsz / 16) * 8)) : 0;
    uint64_t wl = wsz >= 8 ? rd64(wb + wsz - 8) : 0;
    if (g_v6_cache.key_w_ptr != wb || g_v6_cache.key_w_size != wsz ||
        g_v6_cache.key_fns_size != nf || g_v6_cache.key_cold_size != nc ||
        g_v6_cache.key_std_size != nstd ||
        g_v6_cache.key_w_first != wf || g_v6_cache.key_w_mid != wm ||
        g_v6_cache.key_w_last != wl || g_v6_cache.key_dirty_ok != dirty_ok) {
        free_compiled(&g_v6_cache);
        init_v6_prog(&g_v6_cache, src, dirty_ok);
    }
}

static inline void ensure_v6_runtime_bufs(void) {
    if (__builtin_expect(!g_v6_vslots, 0)) {
        g_v6_vslots = (uint64_t *)calloc(262144U, sizeof(uint64_t));
        if (!g_v6_vslots) abort();
    }
    if (__builtin_expect(!g_v6_cstack, 0)) {
        g_v6_cstack = (CallFrame *)malloc(16384U * sizeof(CallFrame));
        if (!g_v6_cstack) abort();
    }
}

LEAN_EXPORT void p64_v6_prewarm(lean_object *pp) {
    if (!pp || lean_is_scalar(pp)) return;
    lean_object *w = lean_ctor_get(pp, 0);
    unsigned n_objs = lean_ctor_num_objs(pp);
    V6Src src = {
        lean_sarray_cptr(w), lean_sarray_size(w),
        lean_ctor_get(pp, 3), lean_sarray_cptr(lean_ctor_get(pp, 1)),
        lean_ctor_get(pp, 2), lean_ctor_get(pp, 5),
        (n_objs >= 7) ? lean_ctor_get(pp, 6) : NULL
    };
    uint8_t dirty_ok = lean_ctor_get_uint8(pp, sizeof(void*) * (size_t)n_objs);
    ensure_v6_prog(&src, dirty_ok);
    if (g_v6_cache.fallback_only) return;
    ensure_v6_runtime_bufs();
    for (size_t fi = 0; fi < g_v6_cache.n_fns; fi++) {
        if (!g_v6_cache.fn_code[fi]) compile_v6_one_fn(&g_v6_cache, &src, (uint32_t)fi, dirty_ok);
    }
}

static inline lean_object* p64_v6_launch(
    uint32_t entry_fi, size_t pc, size_t hi_bytes, lean_object *hi, lean_object *mem,
    uint16_t rc, uint8_t dirty_ok, const V6Src *src) {
    const FnMeta *efn = &g_v6_cache.fns[entry_fi];
    const Ins *entry = (pc == efn->entry_rpc)
        ? efn->entry_pc
        : &g_v6_cache.fn_code[entry_fi][g_v6_cache.fn_pc_map[entry_fi][pc - efn->entry_rpc]];
    if (!lean_is_exclusive(mem)) mem = lean_sarray_ensure_exclusive(mem);
    uint8_t *mem_ptr = lean_sarray_cptr(mem);
    if (hi_bytes > 0) memcpy(g_v6_vslots, lean_sarray_cptr(hi), hi_bytes);
    size_t need_b = (size_t)efn->num_slots * 8U;
    if (need_b > hi_bytes) memset((uint8_t *)g_v6_vslots + hi_bytes, 0, need_b - hi_bytes);
    g_v6_vslots[efn->zero_slot] = 0;
    VmCtx ctx = { g_v6_cache.fns, g_v6_cstack, g_v6_cstack + 16380U,
                  g_v6_vslots, g_v6_vslots + 262144U, mem, lean_sarray_size(mem),
                  rc, dirty_ok, 0, &g_v6_cache, *src };
    lean_dec_ref(hi);
#if V6_ARM64_K8
    return entry->fn(&ctx, g_v6_cstack, 0, 0, entry, g_v6_vslots, mem_ptr,
        g_v6_vslots[0], g_v6_vslots[1], g_v6_vslots[2], g_v6_vslots[3],
        g_v6_vslots[4], g_v6_vslots[5], g_v6_vslots[6], g_v6_vslots[7]);
#elif V6_PW_PIPE
    return entry->fn(&ctx, g_v6_cstack, 0, entry->w, entry, g_v6_vslots, mem_ptr);
#else
    return entry->fn(&ctx, g_v6_cstack, 0, 0, entry, g_v6_vslots, mem_ptr);
#endif
}

static lean_object* p64_v6_entry(
    lean_object* env, lean_object* w, size_t pc_raw, lean_object* hi, lean_object* mem, lean_object* bank) {
    lean_object *overflow = lean_ctor_get(bank, 2);
    size_t depth = lean_ctor_get_usize(bank, 3);
    if (__builtin_expect(lean_obj_tag(overflow) != 0 || depth != 0, 0)) {
        return p64_v6_fallback_loop(env, w, pc_raw, hi, mem, bank);
    }
    size_t pc = P64_IS_PC_BYTE ? (pc_raw >> 3) : pc_raw;
    uint8_t dirty_ok = lean_ctor_get_uint8(bank, sizeof(void*) * 4 + 2);
    V6Src src = {
        lean_sarray_cptr(w), lean_sarray_size(w),
        lean_ctor_get(env, 0), lean_sarray_cptr(lean_ctor_get(env, 1)),
        lean_ctor_get(env, 2), lean_ctor_get(env, 3),
        (lean_ctor_num_objs(env) >= 5) ? lean_ctor_get(env, 4) : NULL
    };
    ensure_v6_prog(&src, dirty_ok);
    if (__builtin_expect(g_v6_cache.fallback_only || pc >= g_v6_cache.n_raw, 0)) {
        return p64_v6_fallback_loop(env, w, pc_raw, hi, mem, bank);
    }
    ensure_v6_runtime_bufs();
    size_t hi_bytes = lean_sarray_size(hi);
    if (__builtin_expect(hi_bytes + 64U > 262144U * sizeof(uint64_t), 0)) {
        return p64_v6_fallback_loop(env, w, pc_raw, hi, mem, bank);
    }
    uint32_t entry_fi = UINT32_MAX;
    uint32_t h = ((uint32_t)pc * 2654435761u) & g_v6_cache.fn_hash_mask;
    while (g_v6_cache.fn_hash[h].fi_p1) {
        if (g_v6_cache.fn_hash[h].rpc == (uint32_t)pc) { entry_fi = g_v6_cache.fn_hash[h].fi_p1 - 1; break; }
        h = (h + 1) & g_v6_cache.fn_hash_mask;
    }
    if (__builtin_expect(entry_fi == UINT32_MAX, 0)) {
        for (size_t fi = 0; fi < g_v6_cache.n_fns; fi++) {
            if (pc >= g_v6_cache.fns[fi].entry_rpc && pc < g_v6_cache.fns[fi].end_rpc) { entry_fi = (uint32_t)fi; break; }
        }
        if (entry_fi == UINT32_MAX) return p64_v6_fallback_loop(env, w, pc_raw, hi, mem, bank);
    }
    if (__builtin_expect(!g_v6_cache.fn_code[entry_fi], 0)) {
        if (!compile_v6_one_fn(&g_v6_cache, &src, entry_fi, dirty_ok)) {
            return p64_v6_fallback_loop(env, w, pc_raw, hi, mem, bank);
        }
    }
    uint16_t rc = lean_ctor_get_uint16(bank, sizeof(void*) * 4);
    lean_dec(bank);
    return p64_v6_launch(entry_fi, pc, hi_bytes, hi, mem, rc, dirty_ok, &src);
}

static __attribute__((unused)) lean_object* p64_v6_run_safe_fast(
    lean_object *pp, size_t pc, lean_object *hi, lean_object *mem, lean_object *stk, uint16_t ret_count) {
    if (__builtin_expect(!lean_is_scalar(stk), 0)) return NULL;
    size_t hi_bytes = lean_sarray_size(hi);
    if (__builtin_expect(
            pp->m_rc == 0 && g_v6_cache.fast_pp == pp && g_v6_cache.fast_pc == pc &&
            g_v6_cache.fast_rc == ret_count && !g_v6_cache.fallback_only &&
            g_v6_cache.key_dirty_ok && hi_bytes >= (size_t)g_v6_cache.fast_orig_slots * 8U &&
            hi_bytes + 64U <= 262144U * sizeof(uint64_t), 1)) {
        unsigned no = lean_ctor_num_objs(pp);
        V6Src src = { g_v6_cache.key_w_ptr, g_v6_cache.key_w_size, lean_ctor_get(pp, 3),
            lean_sarray_cptr(lean_ctor_get(pp, 1)), lean_ctor_get(pp, 2), lean_ctor_get(pp, 5),
            (no >= 7) ? lean_ctor_get(pp, 6) : NULL };
        return p64_v6_launch(g_v6_cache.fast_fi, pc, hi_bytes, hi, mem, ret_count, 1, &src);
    }
    unsigned n_objs = lean_ctor_num_objs(pp);
    if (!lean_ctor_get_uint8(pp, sizeof(void*) * (size_t)n_objs) || hi_bytes + 64U > 262144U * sizeof(uint64_t)) return NULL;
    lean_object *w = lean_ctor_get(pp, 0);
    V6Src src = { lean_sarray_cptr(w), lean_sarray_size(w), lean_ctor_get(pp, 3),
        lean_sarray_cptr(lean_ctor_get(pp, 1)), lean_ctor_get(pp, 2), lean_ctor_get(pp, 5),
        (n_objs >= 7) ? lean_ctor_get(pp, 6) : NULL };
    ensure_v6_prog(&src, 1);
    if (g_v6_cache.fallback_only || pc >= g_v6_cache.n_raw) return NULL;
    ensure_v6_runtime_bufs();
    uint32_t entry_fi = UINT32_MAX;
    uint32_t h = ((uint32_t)pc * 2654435761u) & g_v6_cache.fn_hash_mask;
    while (g_v6_cache.fn_hash[h].fi_p1) {
        if (g_v6_cache.fn_hash[h].rpc == (uint32_t)pc) { entry_fi = g_v6_cache.fn_hash[h].fi_p1 - 1; break; }
        h = (h + 1) & g_v6_cache.fn_hash_mask;
    }
    if (entry_fi == UINT32_MAX) return NULL;
    const RawFn *ofn = &g_v6_cache.orig_fns[entry_fi];
    if (ofn->ret_count != ret_count || hi_bytes < (size_t)ofn->num_slots * 8U) return NULL;
    if (!g_v6_cache.fn_code[entry_fi] && !compile_v6_one_fn(&g_v6_cache, &src, entry_fi, 1)) return NULL;
    if (pp->m_rc == 0) {
        g_v6_cache.fast_pp = pp; g_v6_cache.fast_pc = pc; g_v6_cache.fast_fi = entry_fi;
        g_v6_cache.fast_rc = ret_count; g_v6_cache.fast_orig_slots = ofn->num_slots;
    }
    return p64_v6_launch(entry_fi, pc, hi_bytes, hi, mem, ret_count, 1, &src);
}
"""
