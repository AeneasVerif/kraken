# Undefined flags: cf, pf, af, zf, sf, of
# Test: trap-free signed 64-bit div/rem pattern across edge cases (d=0, INT64_MIN/-1, normal).
std

# Case 1: x = 0x123456789abcdef0, d = 0 -> rax = 0, rdx = x, rcx = 0
movabsq $0x123456789abcdef0, %rax
movq $0, %rcx
leaq 1(%rcx), %rdx
cmpq $1, %rdx
jbe cold1
cqo
idivq %rcx
done1:
movq %rax, %r8
movq %rdx, %r9
jmp next2
cold1:
imulq %rax, %rdx
negq %rax
andq %rcx, %rax
jmp done1

# Case 2: x = INT64_MIN, d = -1 -> rax = INT64_MIN, rdx = 0, rcx = -1
next2:
movabsq $0x8000000000000000, %rax
movq $-1, %rcx
leaq 1(%rcx), %rdx
cmpq $1, %rdx
jbe cold2
cqo
idivq %rcx
done2:
movq %rax, %r10
movq %rdx, %r11
jmp next3
cold2:
imulq %rax, %rdx
negq %rax
andq %rcx, %rax
jmp done2

# Case 3: x = -42, d = -1 -> rax = 42, rdx = 0, rcx = -1
next3:
movq $-42, %rax
movq $-1, %rcx
leaq 1(%rcx), %rdx
cmpq $1, %rdx
jbe cold3
cqo
idivq %rcx
done3:
movq %rax, %r12
movq %rdx, %r13
jmp next4
cold3:
imulq %rax, %rdx
negq %rax
andq %rcx, %rax
jmp done3

# Case 4: x = -1000000007, d = 10 -> rax = -100000000, rdx = -7, rcx = 10
next4:
movq $-1000000007, %rax
movq $10, %rcx
leaq 1(%rcx), %rdx
cmpq $1, %rdx
jbe cold4
cqo
idivq %rcx
done4:
movq %rax, %r14
movq %rdx, %r15
jmp next5
cold4:
imulq %rax, %rdx
negq %rax
andq %rcx, %rax
jmp done4

# Case 5: x = INT64_MIN, d = 1 -> rax = INT64_MIN, rdx = 0, rcx = 1
next5:
movabsq $0x8000000000000000, %rax
movq $1, %rcx
leaq 1(%rcx), %rdx
cmpq $1, %rdx
jbe cold5
cqo
idivq %rcx
done5:
jmp finish
cold5:
imulq %rax, %rdx
negq %rax
andq %rcx, %rax
jmp done5

finish:
