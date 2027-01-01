// dmb, dsb, isb: no effect on registers, flags or memory on one thread.
mov x0, #0x234
str x0, [sp, #-16]!
subs x1, x0, #0x234
dmb sy
dmb st
dmb ld
dmb ish
dmb ishst
dmb ishld
dmb nsh
dmb nshst
dmb nshld
dmb osh
dmb oshst
dmb oshld
dsb sy
dsb ish
dsb nshst
isb
ldr x2, [sp], #16
