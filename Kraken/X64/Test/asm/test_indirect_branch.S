  leaq target(%rip), %rax
  jmp *%rax
  movq $99, %rdx
target:
  movq $1, %rbx
  leaq callee(%rip), %rax
  call *%rax
  pushq %rax
  call *(%rsp)
  pushq $0
  call *8(%rsp)
  popq %rax
  popq %rax
  leaq done(%rip), %rax
  pushq %rax
  jmp *(%rsp)
callee:
  addq $10, %rcx
  ret
done:
  popq %rax
  movq $0, %rax
