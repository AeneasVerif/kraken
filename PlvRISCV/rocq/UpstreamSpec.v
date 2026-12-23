(** * Upstream MIT PLV [riscv-coq] Semantics (Self-Contained Rocq Specification)

    Direct transcription of the upstream [github.com/mit-plv/riscv-coq] definitions:
    - [src/riscv/Utility/MkMachineWidth.v] ([ZToReg], [regToZ_signed], [regToZ_unsigned],
      [div], [divu], [rem], [remu], [s32], [u32], [sll], [srl], [sra], [highBits], [lnot])
    - [src/riscv/Spec/Decode.v] ([InstructionSet], [InstructionI], [InstructionI64],
      [InstructionM], [InstructionM64])
    - [src/riscv/Spec/Machine.v] ([PrivMode], [AccessType], [SourceType])
    - [src/riscv/Spec/ExecuteI.v] (RV32I/RV64I ALU, shifts, branches, jumps, loads)
    - [src/riscv/Spec/ExecuteI64.v] (RV64I 32-bit word ops & 64-bit loads)
    - [src/riscv/Spec/ExecuteM.v] (RV32M/RV64M multiply/div/rem)
    - [src/riscv/Spec/ExecuteM64.v] (lines 41-72: RV64M [Mulw]/[Divw]/[Divuw]/[Remw]/[Remuw],
      faithfully preserving 64-bit [div]/[divu]/[rem]/[remu] followed by [s32])

    Uses [Stdlib.ZArith.ZArith] directly so this file compiles under Rocq 9.4+alpha
    without requiring [coqutil].
*)

From Stdlib Require Import ZArith Bool Lia.
Open Scope Z_scope.

Definition width_bits (is64 : bool) : Z := if is64 then 64 else 32.
Definition width_mod  (is64 : bool) : Z := if is64 then 2 ^ 64 else 2 ^ 32.
Definition width_half (is64 : bool) : Z := if is64 then 2 ^ 63 else 2 ^ 31.

Definition zToReg (is64 : bool) (z : Z) : Z := z mod width_mod is64.
Definition regToZ_unsigned (is64 : bool) (x : Z) : Z := x mod width_mod is64.

Definition regToZ_signed (is64 : bool) (x : Z) : Z :=
  let u := regToZ_unsigned is64 x in
  if u <? width_half is64 then u else u - width_mod is64.

(** [s32] and [u32] in [MkMachineWidth.v] for RV64 ([w = 64]). *)
Definition plv_s32 (x : Z) : Z :=
  let u := x mod 2 ^ 32 in
  zToReg true (if u <? 2 ^ 31 then u else u - 2 ^ 32).

Definition plv_u32 (x : Z) : Z := x mod 2 ^ 32.

(** Unmasked shifts ([Zmod.slu], [Zmod.sru], [Zmod.srs] in [MkMachineWidth.v]). *)
Definition plv_sll (is64 : bool) (x sh : Z) : Z :=
  zToReg is64 (Z.shiftl (regToZ_unsigned is64 x) sh).

Definition plv_srl (is64 : bool) (x sh : Z) : Z :=
  zToReg is64 (Z.shiftr (regToZ_unsigned is64 x) sh).

Definition plv_sra (is64 : bool) (x sh : Z) : Z :=
  zToReg is64 (Z.shiftr (regToZ_signed is64 x) sh).

Definition plv_highBits (is64 : bool) (z : Z) : Z :=
  zToReg is64 (z / width_mod is64).

Definition plv_lnot (is64 : bool) (x : Z) : Z :=
  zToReg is64 (Z.lxor (regToZ_unsigned is64 x) (width_mod is64 - 1)).

(** Non-trapping RISC-V M-extension division/remainder ([ExecuteM.v] & [ExecuteM64.v]). *)
Definition plv_div (is64 : bool) (x y : Z) : Z :=
  let sx := regToZ_signed is64 x in
  let sy := regToZ_signed is64 y in
  if (regToZ_unsigned is64 x =? width_half is64) && (regToZ_unsigned is64 y =? width_mod is64 - 1)
  then regToZ_unsigned is64 x
  else if regToZ_unsigned is64 y =? 0
  then zToReg is64 (-1)
  else zToReg is64 (Z.quot sx sy).

Definition plv_divu (is64 : bool) (x y : Z) : Z :=
  if regToZ_unsigned is64 y =? 0
  then width_mod is64 - 1
  else zToReg is64 (regToZ_unsigned is64 x / regToZ_unsigned is64 y).

Definition plv_rem (is64 : bool) (x y : Z) : Z :=
  let sx := regToZ_signed is64 x in
  let sy := regToZ_signed is64 y in
  if (regToZ_unsigned is64 x =? width_half is64) && (regToZ_unsigned is64 y =? width_mod is64 - 1)
  then 0
  else if regToZ_unsigned is64 y =? 0
  then regToZ_unsigned is64 x
  else zToReg is64 (Z.rem sx sy).

Definition plv_remu (is64 : bool) (x y : Z) : Z :=
  if regToZ_unsigned is64 y =? 0
  then regToZ_unsigned is64 x
  else zToReg is64 (regToZ_unsigned is64 x mod regToZ_unsigned is64 y).

Definition plv_jalr_target (is64 : bool) (x imm : Z) : Z :=
  zToReg is64 (Z.land (zToReg is64 (regToZ_unsigned is64 x + regToZ_unsigned is64 imm))
                      (plv_lnot is64 1)).

(** ** Machine Enumerations ([Decode.v], [Machine.v]) *)

Inductive InstructionSet : Type :=
| RV32I | RV32IM | RV32IA | RV32IMA | RV32IF | RV32IMF | RV32IAF | RV32IMAF
| RV64I | RV64IM | RV64IA | RV64IMA | RV64IF | RV64IMF | RV64IAF | RV64IMAF.

Inductive PrivMode : Type := User | Supervisor | Machine.
Inductive AccessType : Type := Instr | Load | Store.
Inductive SourceType : Type := VirtualMemory | Fetch | Execute.

(** ** Instruction Tags for [ExecuteI], [ExecuteI64], [ExecuteM], [ExecuteM64] *)

Inductive plv_alu_op : Type :=
| Lui | Auipc
| Addi | Slti | Sltiu | Xori | Ori | Andi | Slli | Srli | Srai
| Add | Sub | Sll | Slt | Sltu | Xor | Srl | Sra | Or | And
| Addiw | Slliw | Srliw | Sraiw | Addw | Subw | Sllw | Srlw | Sraw
| Mul | Mulh | Mulhsu | Mulhu | Div | Divu | Rem | Remu
| Mulw | Divw | Divuw | Remw | Remuw.

Inductive plv_branch_op : Type := Beq | Bne | Blt | Bge | Bltu | Bgeu.
Inductive plv_load_op : Type := Lb | Lh | Lw | Lbu | Lhu | Lwu | Ld.

Definition eval_plv_alu (is64 : bool) (op : plv_alu_op) (a b : Z) : Z :=
  match op with
  | Lui => regToZ_unsigned is64 a
  | Auipc => zToReg is64 (regToZ_unsigned is64 b + regToZ_unsigned is64 a)
  | Addi | Add => zToReg is64 (regToZ_unsigned is64 a + regToZ_unsigned is64 b)
  | Sub => zToReg is64 (regToZ_unsigned is64 a - regToZ_unsigned is64 b)
  | Slti | Slt => if regToZ_signed is64 a <? regToZ_signed is64 b then 1 else 0
  | Sltiu | Sltu => if regToZ_unsigned is64 a <? regToZ_unsigned is64 b then 1 else 0
  | Xori | Xor => zToReg is64 (Z.lxor (regToZ_unsigned is64 a) (regToZ_unsigned is64 b))
  | Ori | Or => zToReg is64 (Z.lor (regToZ_unsigned is64 a) (regToZ_unsigned is64 b))
  | Andi | And => zToReg is64 (Z.land (regToZ_unsigned is64 a) (regToZ_unsigned is64 b))
  | Slli => plv_sll is64 a b
  | Srli => plv_srl is64 a b
  | Srai => plv_sra is64 a b
  | Sll => plv_sll is64 a (b mod width_bits is64)
  | Srl => plv_srl is64 a (b mod width_bits is64)
  | Sra => plv_sra is64 a (b mod width_bits is64)
  | Addiw | Addw => plv_s32 (zToReg true (regToZ_unsigned true a + regToZ_unsigned true b))
  | Subw => plv_s32 (zToReg true (regToZ_unsigned true a - regToZ_unsigned true b))
  | Slliw => plv_s32 (plv_sll true a b)
  | Srliw => plv_s32 (plv_srl true (plv_u32 a) b)
  | Sraiw => plv_s32 (plv_sra true (plv_s32 a) b)
  | Sllw => plv_s32 (plv_sll true a (b mod 32))
  | Srlw => plv_s32 (plv_srl true (plv_u32 a) (b mod 32))
  | Sraw => plv_s32 (plv_sra true (plv_s32 a) (b mod 32))
  | Mul => zToReg is64 (regToZ_unsigned is64 a * regToZ_unsigned is64 b)
  | Mulh => plv_highBits is64 (regToZ_signed is64 a * regToZ_signed is64 b)
  | Mulhsu => plv_highBits is64 (regToZ_signed is64 a * regToZ_unsigned is64 b)
  | Mulhu => plv_highBits is64 (regToZ_unsigned is64 a * regToZ_unsigned is64 b)
  | Div => plv_div is64 a b
  | Divu => plv_divu is64 a b
  | Rem => plv_rem is64 a b
  | Remu => plv_remu is64 a b
  | Mulw => plv_s32 (zToReg true (regToZ_unsigned true a * regToZ_unsigned true b))
  | Divw => plv_s32 (plv_div true a b)
  | Divuw => plv_s32 (plv_divu true a b)
  | Remw => plv_s32 (plv_rem true a b)
  | Remuw => plv_s32 (plv_remu true a b)
  end.

Definition eval_plv_branch (is64 : bool) (op : plv_branch_op) (a b : Z) : bool :=
  match op with
  | Beq => regToZ_unsigned is64 a =? regToZ_unsigned is64 b
  | Bne => negb (regToZ_unsigned is64 a =? regToZ_unsigned is64 b)
  | Blt => regToZ_signed is64 a <? regToZ_signed is64 b
  | Bge => negb (regToZ_signed is64 a <? regToZ_signed is64 b)
  | Bltu => regToZ_unsigned is64 a <? regToZ_unsigned is64 b
  | Bgeu => negb (regToZ_unsigned is64 a <? regToZ_unsigned is64 b)
  end.

Definition eval_plv_load_ext (is64 : bool) (op : plv_load_op) (v : Z) : Z :=
  match op with
  | Lb =>
      let u := v mod 256 in
      zToReg is64 (if u <? 128 then u else u - 256)
  | Lh =>
      let u := v mod 65536 in
      zToReg is64 (if u <? 32768 then u else u - 65536)
  | Lw =>
      let u := v mod 2 ^ 32 in
      if is64 then plv_s32 u else u
  | Lbu => v mod 256
  | Lhu => v mod 65536
  | Lwu => v mod 2 ^ 32
  | Ld => v mod 2 ^ 64
  end.
