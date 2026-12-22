(** * Upstream Jasmin-lang RISC-V Semantics (Self-Contained Rocq Specification)

    Direct transcription of the upstream Jasmin-lang RISC-V Coq/Rocq definitions:
    - [proofs/compiler/riscv_decl.v] (lines 26-31, 102-108, 144-165)
    - [proofs/compiler/riscv_instr_decl.v] (lines 152-213, 236-625)
    - [proofs/compiler/riscv.v] ([sem_cond_kind])
    - [proofs/lang/word.v] ([wunsigned], [wsigned], [wrepr], [wdiv], [wdivi],
      [wmod], [wmodi], [wmulhs], [wmulhu], [wmulhsu], [wshl], [wshr], [wsar],
      [wnot], [sign_extend], [zero_extend])

    Uses [Stdlib.ZArith.ZArith] directly so this file compiles under Rocq 9.4+alpha
    without requiring mathcomp-word (whose underlying word model is [Z] modulo [2^32]).
*)

From Stdlib Require Import ZArith Bool Lia.
Open Scope Z_scope.

Definition M32 : Z := 2 ^ 32.
Definition H32 : Z := 2 ^ 31.

(** Canonical unsigned 32-bit word representative in [0, 2^32). *)
Definition wunsigned (w : Z) : Z := w mod M32.

(** Signed 32-bit word value in [-2^31, 2^31) ([wsigned] in [word.v]). *)
Definition wsigned (w : Z) : Z :=
  let u := wunsigned w in
  if u <? H32 then u else u - M32.

(** Word representation modulo 2^32 ([wrepr U32] in [word.v]). *)
Definition wrepr (z : Z) : Z := z mod M32.

(** ** Registers ([riscv_decl.v:26-31]) *)
Inductive register : Type :=
| RA  | SP  | X5  | X6  | X7  | X8
| X9  | X10 | X11 | X12 | X13 | X14 | X15 | X16
| X17 | X18 | X19 | X20 | X21 | X22 | X23 | X24
| X25 | X26 | X27 | X28 | X29 | X30 | X31.

(** ** Signedness & Word Size ([wsize.v]) *)
Inductive signedness : Type := Signed | Unsigned.

Inductive wsize : Type := U8 | U16 | U32 | U64 | U128 | U256.

(** ** Branch Conditions ([riscv_decl.v:102-108]) *)
Inductive condition_kind : Type :=
| EQ
| NE
| LT (sg : signedness)
| GE (sg : signedness).

(** ** Immediate Condition Checkers ([riscv_decl.v:144-165]) *)
Inductive riscv_caimm_cond : Type :=
| CAimmC_riscv_12bits_signed
| CAimmC_riscv_5bits_unsigned
| CAimmC_riscv_2bits_unsigned.

Definition riscv_check_CAimm (chk : riscv_caimm_cond) (w : Z) : bool :=
  match chk with
  | CAimmC_riscv_12bits_signed =>
      let i := wsigned w in (-2048 <=? i) && (i <=? 2047)
  | CAimmC_riscv_5bits_unsigned =>
      let i := wunsigned w in (i <=? 31)
  | CAimmC_riscv_2bits_unsigned =>
      let i := wunsigned w in (i <=? 3)
  end.

(** ** Branch Condition Semantics ([riscv.v]) *)
Definition sem_cond_kind (ck : condition_kind) (x y : Z) : bool :=
  match ck with
  | EQ => wunsigned x =? wunsigned y
  | NE => negb (wunsigned x =? wunsigned y)
  | LT Signed => wsigned x <? wsigned y
  | LT Unsigned => wunsigned x <? wunsigned y
  | GE Signed => wsigned y <=? wsigned x
  | GE Unsigned => wunsigned y <=? wunsigned x
  end.

(** ** RISC-V 32IM Operators ([riscv_instr_decl.v:152-213]) *)
Inductive riscv_op : Type :=
| ADD | ADDI | SUB
| SLT | SLTI | SLTU | SLTIU
| AND | ANDI | OR | ORI | XOR | XORI
| SLL | SLLI | SRL | SRLI | SRA | SRAI
| MV | LA | LI | NOT | NEG
| LOAD (sg : signedness) (ws : wsize)
| STORE (ws : wsize)
| MUL | MULH | MULHU | MULHSU
| DIV | DIVU | REM | REMU
| AES32DSI | AES32DSMI | AES32ESI | AES32ESMI.

(** ** Word-Level Operations ([word.v] & [riscv_instr_decl.v:236-625]) *)

Definition riscv_add_semi (wn wm : Z) : Z := wrepr (wunsigned wn + wunsigned wm).
Definition riscv_sub_semi (wn wm : Z) : Z := wrepr (wunsigned wn - wunsigned wm).
Definition riscv_neg_semi (wn : Z) : Z := wrepr (- wunsigned wn).
Definition riscv_not_semi (wn : Z) : Z := wrepr (Z.lxor (wunsigned wn) (M32 - 1)).

Definition riscv_slt_semi (wn wm : Z) : Z :=
  if wsigned wn <? wsigned wm then 1 else 0.

Definition riscv_sltu_semi (wn wm : Z) : Z :=
  if wunsigned wn <? wunsigned wm then 1 else 0.

Definition riscv_and_semi (wn wm : Z) : Z :=
  wrepr (Z.land (wunsigned wn) (wunsigned wm)).

Definition riscv_or_semi (wn wm : Z) : Z :=
  wrepr (Z.lor (wunsigned wn) (wunsigned wm)).

Definition riscv_xor_semi (wn wm : Z) : Z :=
  wrepr (Z.lxor (wunsigned wn) (wunsigned wm)).

Definition riscv_sll_semi (wn wm : Z) : Z :=
  wrepr (Z.shiftl (wunsigned wn) (Z.land (wm mod 256) 31)).

Definition riscv_srl_semi (wn wm : Z) : Z :=
  wrepr (Z.shiftr (wunsigned wn) (Z.land (wm mod 256) 31)).

Definition riscv_sra_semi (wn wm : Z) : Z :=
  wrepr (Z.shiftr (wsigned wn) (Z.land (wm mod 256) 31)).

Definition riscv_mul_semi (wn wm : Z) : Z :=
  wrepr (wunsigned wn * wunsigned wm).

Definition riscv_mulh_semi (wn wm : Z) : Z :=
  wrepr ((wsigned wn * wsigned wm) / M32).

Definition riscv_mulhu_semi (wn wm : Z) : Z :=
  wrepr ((wunsigned wn * wunsigned wm) / M32).

Definition riscv_mulhsu_semi (wn wm : Z) : Z :=
  wrepr ((wsigned wn * wunsigned wm) / M32).

(** [riscv_div_semi] ([riscv_instr_decl.v:590]): [if wm == 0 then -1 else wdivi wn wm].
    Note [Z.quot] is truncated-toward-zero division, matching [word.v]'s [wdivi]. *)
Definition riscv_div_semi (wn wm : Z) : Z :=
  if wunsigned wm =? 0 then wrepr (-1)
  else wrepr (Z.quot (wsigned wn) (wsigned wm)).

(** [riscv_divu_semi] ([riscv_instr_decl.v:599]): [if wm == 0 then -1 else wdiv wn wm]. *)
Definition riscv_divu_semi (wn wm : Z) : Z :=
  if wunsigned wm =? 0 then wrepr (-1)
  else wrepr (wunsigned wn / wunsigned wm).

(** [riscv_rem_semi] ([riscv_instr_decl.v:608]): [wmodi wn wm] ([Z.rem a 0 = a]). *)
Definition riscv_rem_semi (wn wm : Z) : Z :=
  wrepr (Z.rem (wsigned wn) (wsigned wm)).

(** [riscv_remu_semi] ([riscv_instr_decl.v:617]): [wmod wn wm] ([Z.modulo a 0 = a] in Rocq 9.x). *)
Definition riscv_remu_semi (wn wm : Z) : Z :=
  wrepr (wunsigned wn mod wunsigned wm).

Definition riscv_extend_semi (sg : signedness) (ws : wsize) (v : Z) : Z :=
  match ws with
  | U8 =>
      let u := v mod 256 in
      match sg with
      | Unsigned => u
      | Signed => wrepr (if u <? 128 then u else u - 256)
      end
  | U16 =>
      let u := v mod 65536 in
      match sg with
      | Unsigned => u
      | Signed => wrepr (if u <? 32768 then u else u - 65536)
      end
  | _ => wunsigned v
  end.

Definition is_valid_op (hasM hasZknd hasZkne : bool) (op : riscv_op) : bool :=
  match op with
  | LOAD Signed U8 | LOAD Signed U16 | LOAD Signed U32 => true
  | LOAD Unsigned U8 | LOAD Unsigned U16 => true
  | LOAD _ _ => false
  | STORE U8 | STORE U16 | STORE U32 => true
  | STORE _ => false
  | MUL | MULH | MULHU | MULHSU | DIV | DIVU | REM | REMU => hasM
  | AES32DSI | AES32DSMI => hasZknd
  | AES32ESI | AES32ESMI => hasZkne
  | _ => true
  end.

(** Unified evaluator for the 34 RV32IM + pseudo instructions in [riscv_op].
    Returns [None] for the 4 Zkn scalar-AES instructions ([AES32*]), which are
    3-operand crypto instructions outside the RV32IM core proved equivalent to Kraken. *)
Definition eval_riscv_op (op : riscv_op) (a b : Z) : option Z :=
  match op with
  | ADD | ADDI => Some (riscv_add_semi a b)
  | SUB => Some (riscv_sub_semi a b)
  | SLT | SLTI => Some (riscv_slt_semi a b)
  | SLTU | SLTIU => Some (riscv_sltu_semi a b)
  | AND | ANDI => Some (riscv_and_semi a b)
  | OR | ORI => Some (riscv_or_semi a b)
  | XOR | XORI => Some (riscv_xor_semi a b)
  | SLL | SLLI => Some (riscv_sll_semi a b)
  | SRL | SRLI => Some (riscv_srl_semi a b)
  | SRA | SRAI => Some (riscv_sra_semi a b)
  | MV | LA | LI => Some (wunsigned a)
  | NOT => Some (riscv_not_semi a)
  | NEG => Some (riscv_neg_semi a)
  | LOAD sg ws => Some (riscv_extend_semi sg ws a)
  | STORE ws => Some (riscv_extend_semi Unsigned ws a)
  | MUL => Some (riscv_mul_semi a b)
  | MULH => Some (riscv_mulh_semi a b)
  | MULHU => Some (riscv_mulhu_semi a b)
  | MULHSU => Some (riscv_mulhsu_semi a b)
  | DIV => Some (riscv_div_semi a b)
  | DIVU => Some (riscv_divu_semi a b)
  | REM => Some (riscv_rem_semi a b)
  | REMU => Some (riscv_remu_semi a b)
  | AES32DSI | AES32DSMI | AES32ESI | AES32ESMI => None
  end.
