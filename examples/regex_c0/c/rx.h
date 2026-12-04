/* Shared C0 header of the regex membership checker. Pointer fields are stored as u64 and cast
   on use (as in the bitblaster's BVHdr); every function receives one RxCtx pointer. */

typedef struct {
  u64 n;
  u64 oom;
  u64 cap;
  u64 hmask;
  u64 cmask;
  u64 tcap;
  u64 kcap;
  u64 fuel;
} RxCfg;

typedef struct {
  RxCfg h;
  u64 ar;
  u64 ht;
  u64 tb;
  u64 dc;
  u64 fs;
  u64 vs;
} RxCtx;
