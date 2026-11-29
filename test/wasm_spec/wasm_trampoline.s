/*
 * SysV x86-64 ABI trampoline for LeanQbe `T/Wasm` lowered guest functions.
 *
 * Signature:
 *   void wasm_trampoline(void *fn_ptr, const uint64_t *in_args6, WasmCallResult *out);
 *
 * `in_args6`: [vm_ctx, fuel, arg0, arg1, arg2, arg3] -> rdi, rsi, rdx, rcx, r8, r9.
 * `out`:      [status (rax), rem_fuel (rdx), res0 (rcx), res1 (rsi)].
 */
.text
.globl wasm_trampoline
wasm_trampoline:
  pushq %rbx
  pushq %rdx
  movq %rdi, %r11
  movq 0(%rsi), %rdi
  movq 16(%rsi), %rdx
  movq 24(%rsi), %rcx
  movq 32(%rsi), %r8
  movq 40(%rsi), %r9
  movq 8(%rsi), %rsi
  subq $8, %rsp
  call *%r11
  addq $8, %rsp
  popq %r11
  movl %eax, %eax
  movq %rax, 0(%r11)
  movq %rdx, 8(%r11)
  movq %rcx, 16(%r11)
  movq %rsi, 24(%r11)
  popq %rbx
  ret
.section .note.GNU-stack,"",@progbits
