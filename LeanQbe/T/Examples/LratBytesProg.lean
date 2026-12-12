module

public import LeanQbe.T.Notation

/-!
# Pure AST Definitions for Binary LRAT Checker (`LratBytesProg`)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.LratBytes

open LeanQbe.T
/-! ## `LeanQbe.T` implementation of `lrat_check_bytes` -/

/-- `ws = true` iff byte `b` (`0..255`) is ASCII whitespace (`32` or `9..13`), else `false`. -/
def isWsByte {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (b : V i64)
    (k : V .bool → Expr V L rs) : Expr V L rs := tqbe {
  %sp:b = ceql %b, 32
  %t:l = sub %b, 9
  %ctl:b = cultl %t, 5
  %ws:b = or %sp, %ctl
  ⟨k ws⟩
}

/-- Advance `cur` past ASCII whitespace and `'c' .. '\n'` comments up to `cend`. -/
def skipWsCommentsQbe {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (cur cend : V i64)
    (done : V i64 → Expr V L rs) : Expr V L rs := tqbe {
  @done_swc(%res:l) {
    ⟨done res⟩
  }
  {
    @swc(%p:l) {
      %eof:b = ceql %p, %cend
      jnz %eof, @done_swc(%p), {
        %b8:i8 = load %p
        %b:l = zext %b8
        %p1:l = add %p, 1
        %ws:b <- isWsByte(%b)
        jnz %ws, @swc(%p1), {
          %isc:b = ceql %b, 99
          jnz %isc, {
            @skl(%q:l) {
              %qeof:b = ceql %q, %cend
              jnz %qeof, @done_swc(%q), {
                %c8:i8 = load %q
                %c:l = zext %c8
                %q1:l = add %q, 1
                %isnl:b = ceql %c, 10
                jnz %isnl, @swc(%q1), @skl(%q1)
              }
            }
            jmp @skl(%p1)
          }, @done_swc(%p)
        }
      }
    }
    jmp @swc(%cur)
  }
}

/-- Require ≥ 1 whitespace byte at `cur`, then skip any remaining whitespace up to `cend`. -/
def skipWs1Qbe {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (fail : L [])
    (cur cend : V i64) (done : V i64 → Expr V L rs) : Expr V L rs := tqbe {
  %eof0:b = ceql %cur, %cend
  jnz %eof0, @fail, {
    %b08:i8 = load %cur
    %b0:l = zext %b08
    %ws0:b <- isWsByte(%b0)
    jnz %ws0, {
      @done_sw(%res:l) {
        ⟨done res⟩
      }
      {
        @sw(%p:l) {
          %eof:b = ceql %p, %cend
          jnz %eof, @done_sw(%p), {
            %b8:i8 = load %p
            %b:l = zext %b8
            %ws:b <- isWsByte(%b)
            jnz %ws, {
              %p1:l = add %p, 1
              jmp @sw(%p1)
            }, @done_sw(%p)
          }
        }
        %cur1:l = add %cur, 1
        jmp @sw(%cur1)
      }
    }, @fail
  }
}

/-- Read an unsigned decimal integer `< 2^28` (`268435456`), terminated by whitespace or `cend`. -/
def readDimacsNat {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (fail : L [])
    (cur cend : V i64) (done : V i64 → V i64 → Expr V L rs) : Expr V L rs := tqbe {
  %eof0:b = ceql %cur, %cend
  jnz %eof0, @fail, {
    %b08:i8 = load %cur
    %b0:l = zext %b08
    %d0:l = sub %b0, 48
    %ok0:b = cultl %d0, 10
    jnz %ok0, {
      @done_nat(%val:l, %res:l) {
        ⟨done val res⟩
      }
      {
        @pdig(%p:l, %acc:l) {
          %eof:b = ceql %p, %cend
          jnz %eof, @done_nat(%acc, %p), {
            %b8:i8 = load %p
            %b:l = zext %b8
            %d:l = sub %b, 48
            %isd:b = cultl %d, 10
            jnz %isd, {
              %a10:l = mul %acc, 10
              %acc2:l = add %a10, %d
              %okb:b = cultl %acc2, 268435456
              jnz %okb, {
                %p1:l = add %p, 1
                jmp @pdig(%p1, %acc2)
              }, @fail
            }, {
              %ws:b <- isWsByte(%b)
              jnz %ws, @done_nat(%acc, %p), @fail
            }
          }
        }
        %cur1:l = add %cur, 1
        jmp @pdig(%cur1, %d0)
      }
    }, @fail
  }
}

/-- Read 1..4 bytes of unsigned LEB128 (`u < 2^28`) from `[cur, pend)`,
jumping to `fail` on EOF or 5+ bytes. -/
def readLeb128 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (fail : L [])
    (cur pend : V i64) (done : V i64 → V i64 → Expr V L rs) : Expr V L rs := tqbe {
  @done_leb(%u:l, %res:l) {
    ⟨done u res⟩
  }
  {
    @leb(%p:l, %acc:l, %sh:l) {
      %eof:b = ceql %p, %pend
      jnz %eof, @fail, {
        %b8:i8 = load %p
        %b:l = zext %b8
        %p1:l = add %p, 1
        %lo:l = and %b, 127
        %sl:l = shl %lo, %sh
        %acc2:l = or %acc, %sl
        %hi:l = and %b, 128
        %more:b = cnel %hi, 0
        jnz %more, {
          %sh2:l = add %sh, 7
          %oksh:b = cultl %sh2, 28
          jnz %oksh, @leb(%p1, %acc2, %sh2), @fail
        }, @done_leb(%acc2, %p1)
      }
    }
    jmp @leb(%cur, 0, 0)
  }
}

/-- `inline_assigned_literal`: `idx = |lit|`, `val = values[idx]` negated if `lit < 0`. -/
def assignedLit {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (vb lit : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs := tqbe {
  %s:l = sar %lit, 63
  %x:l = xor %lit, %s
  %idx:l = sub %x, %s
  %pa:l = add %vb, %idx
  %b8:i8 = load %pa
  %b:l = sext %b8
  %y:l = xor %b, %s
  %val:l = sub %y, %s
  ⟨k idx val⟩
}

/-- `inline_backtrack`: clear `values[|t|]` for every literal `t` on `[tb, te)`. -/
def backtrack {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (vb tb te : V i64) (k : Expr V L rs) : Expr V L rs := tqbe {
  @bt(%t:l) {
    %c:b = ceql %t, %te
    jnz %c, { ⟨k⟩ }, {
      %tlit32:w = load %t
      %tlit:l = sext %tlit32
      %s:l = sar %tlit, 63
      %x:l = xor %tlit, %s
      %idx:l = sub %x, %s
      %pa:l = add %vb, %idx
      store 0:i8, %pa
      %t2:l = add %t, 4
      jmp @bt(%t2)
    }
  }
  jmp @bt(%tb)
}

/-- Bounds-checked trail push + assignment (`values[idx] := sign(lit)`). -/
def assignLitChecked {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (fail : L [])
    (vb tlim te lit idx : V i64) (k : V i64 → Expr V L rs) : Expr V L rs := tqbe {
  %full:b = ceql %te, %tlim
  jnz %full, @fail, {
    %s:l = sar %lit, 63
    %sg:l = or %s, 1
    %sg8:i8 = trunc %sg
    %pa:l = add %vb, %idx
    store %sg8, %pa
    %lit32:w = trunc %lit
    store %lit32, %te
    %te2:l = add %te, 4
    ⟨k te2⟩
  }
}

/-- Parse `p cnf <mv> <nc>`, storing `mv` at `hdr+0`, `nc` at `hdr+8`,
and body cursor at `hdr+72`. -/
def lbParseDimacsHeader : Func [i64, i64, i64] [i64] :=
  tqbe(%cnf_ptr:l, %cnf_end:l, %hdr:l) -> l {
    @fail() {
      ret 0
    }
    {
      %cur1:l <- skipWsCommentsQbe(%cnf_ptr, %cnf_end)
      %eof1:b = ceql %cur1, %cnf_end
      jnz %eof1, @fail, {
        %bp8:i8 = load %cur1
        %bp:l = zext %bp8
        %isp:b = ceql %bp, 112
        jnz %isp, {
          %p_after:l = add %cur1, 1
          %cur2:l <- skipWs1Qbe(@fail, %p_after, %cnf_end)
          %eofc0:b = ceql %cur2, %cnf_end
          jnz %eofc0, @fail, {
            %bc8:i8 = load %cur2
            %bc:l = zext %bc8
            %isc:b = ceql %bc, 99
            jnz %isc, {
              %c1:l = add %cur2, 1
              %eofc1:b = ceql %c1, %cnf_end
              jnz %eofc1, @fail, {
                %bn8:i8 = load %c1
                %bn:l = zext %bn8
                %isn:b = ceql %bn, 110
                jnz %isn, {
                  %c2:l = add %cur2, 2
                  %eofc2:b = ceql %c2, %cnf_end
                  jnz %eofc2, @fail, {
                    %bf8:i8 = load %c2
                    %bf:l = zext %bf8
                    %isf:b = ceql %bf, 102
                    jnz %isf, {
                      %c3:l = add %cur2, 3
                      %cur3:l <- skipWs1Qbe(@fail, %c3, %cnf_end)
                      %mv:l, %cur4:l <- readDimacsNat(@fail, %cur3, %cnf_end)
                      %cur5:l <- skipWs1Qbe(@fail, %cur4, %cnf_end)
                      %nc:l, %cur6:l <- readDimacsNat(@fail, %cur5, %cnf_end)
                      store %mv, %hdr
                      %p8:l = add %hdr, 8
                      store %nc, %p8
                      %p72:l = add %hdr, 72
                      store %cur6, %p72
                      ret 1
                    }, @fail
                  }
                }, @fail
              }
            }, @fail
          }
        }, @fail
      }
    }
  }

/-- Parse `nc` `0`-terminated DIMACS clauses into the pool and populate `clause_ptr[1..nc]`. -/
def lbParseDimacsBody : Func [i64, i64] [i64] :=
  tqbe(%cnf_end:l, %hdr:l) -> l {
    %mv:l = load %hdr
    %p8:l = add %hdr, 8
    %nc:l = load %p8
    %p48:l = add %hdr, 48
    %cb:l = load %p48
    %p56:l = add %hdr, 56
    %plim:l = load %p56
    %p64:l = add %hdr, 64
    %pcur0:l = load %p64
    %p72:l = add %hdr, 72
    %cur0:l = load %p72
    @fail() {
      ret 0
    }
    {
      @cl_loop(%cid:l, %cur:l, %pcur:l) {
        %done_cls:b = cultl %nc, %cid
        jnz %done_cls, {
          %end_cur:l <- skipWsCommentsQbe(%cur, %cnf_end)
          %at_eof:b = ceql %end_cur, %cnf_end
          jnz %at_eof, {
            store %pcur, %p64
            ret 1
          }, @fail
        }, {
          @lit_loop(%lcur:l, %wcur:l) {
            %cur1:l <- skipWsCommentsQbe(%lcur, %cnf_end)
            %eof:b = ceql %cur1, %cnf_end
            jnz %eof, @fail, {
              %full:b = ceql %wcur, %plim
              jnz %full, @fail, {
                %b8:i8 = load %cur1
                %b:l = zext %b8
                %is_neg:b = ceql %b, 45
                jnz %is_neg, {
                  %after_m:l = add %cur1, 1
                  %v:l, %cur2:l <- readDimacsNat(@fail, %after_m, %cnf_end)
                  %vz:b = ceql %v, 0
                  jnz %vz, @fail, {
                    %vbig:b = cultl %mv, %v
                    jnz %vbig, @fail, {
                      %nlit:l = sub 0, %v
                      %nlit32:w = trunc %nlit
                      store %nlit32, %wcur
                      %wcur2:l = add %wcur, 4
                      jmp @lit_loop(%cur2, %wcur2)
                    }
                  }
                }, {
                  %v:l, %cur2:l <- readDimacsNat(@fail, %cur1, %cnf_end)
                  %vz:b = ceql %v, 0
                  jnz %vz, {
                    store 0:w, %wcur
                    %wcur2:l = add %wcur, 4
                    %off:l = shl %cid, 3
                    %slot:l = add %cb, %off
                    store %pcur, %slot
                    %cid2:l = add %cid, 1
                    jmp @cl_loop(%cid2, %cur2, %wcur2)
                  }, {
                    %vbig:b = cultl %mv, %v
                    jnz %vbig, @fail, {
                      %v32:w = trunc %v
                      store %v32, %wcur
                      %wcur2:l = add %wcur, 4
                      jmp @lit_loop(%cur2, %wcur2)
                    }
                  }
                }
              }
            }
          }
          jmp @lit_loop(%cur, %pcur)
        }
      }
      jmp @cl_loop(1, %cur0, %pcur0)
    }
  }

/-- Decode the `0`-terminated zig-zag LEB128 literal list of an `'a'` step into the pool.
Returns `0` on error, `1` on non-empty clause, `2` on empty clause `[]`. -/
def lbReadAddLits : Func [i64, i64] [i64] :=
  tqbe(%hdr:l, %prf_end:l) -> l {
    %mv:l = load %hdr
    %p56:l = add %hdr, 56
    %plim:l = load %p56
    %p64:l = add %hdr, 64
    %pcur0:l = load %p64
    %p72:l = add %hdr, 72
    %cur0:l = load %p72
    @fail() {
      ret 0
    }
    {
      @rd_loop(%cur:l, %wcur:l) {
        %full:b = ceql %wcur, %plim
        jnz %full, @fail, {
          %u:l, %cur2:l <- readLeb128(@fail, %cur, %prf_end)
          %uz:b = ceql %u, 0
          jnz %uz, {
            store 0:w, %wcur
            %wcur2:l = add %wcur, 4
            store %wcur2, %p64
            store %cur2, %p72
            %is_emp:b = ceql %wcur, %pcur0
            jnz %is_emp, { ret 2 }, { ret 1 }
          }, {
            %v:l = shr %u, 1
            %vz:b = ceql %v, 0
            jnz %vz, @fail, {
              %vbig:b = cultl %mv, %v
              jnz %vbig, @fail, {
                %sbit:l = and %u, 1
                %mask:l = sub 0, %sbit
                %x:l = xor %v, %mask
                %lit:l = sub %x, %mask
                %lit32:w = trunc %lit
                store %lit32, %wcur
                %wcur2:l = add %wcur, 4
                jmp @rd_loop(%cur2, %wcur2)
              }
            }
          }
        }
      }
      jmp @rd_loop(%cur0, %pcur0)
    }
  }

/-- Phase 1 of RUP: negate literals at `c_ptr` into `values`/`trail`,
or jump to `taut` on tautology. -/
def rupPhase1 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fail : L []) (taut ph2 : L [i64, i64]) (vb tlim c_ptr tb cur0 : V i64) : Expr V L rs := tqbe {
  @p1(%l:l, %te:l) {
    %lit32:w = load %l
    %lit_nz:b = cnew %lit32, 0
    jnz %lit_nz, {
      %lit:l = sext %lit32
      %idx:l, %val:l <- assignedLit(%vb, %lit)
      %l2:l = add %l, 4
      %vneg:b = csltl %val, 0
      jnz %vneg, @p1(%l2, %te), {
        %vpos:b = csltl 0, %val
        jnz %vpos, @taut(%cur0, %te), {
          %nlit:l = sub 0, %lit
          %te2:l <- assignLitChecked(@fail, %vb, %tlim, %te, %nlit, %idx)
          jmp @p1(%l2, %te2)
        }
      }
    }, @ph2(%cur0, %te)
  }
  jmp @p1(%c_ptr, %tb)
}

/-- Phase 2 inner loop: unit-propagate over `0`-terminated antecedent literals at `als`. -/
def rupInner {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fail : L []) (done : L [i64, i64]) (vb tlim als te0 : V i64) : Expr V L rs := tqbe {
  @lp(%l:l, %unit:l, %te:l) {
    %lit32:w = load %l
    %lit_nz:b = cnew %lit32, 0
    jnz %lit_nz, {
      %lit:l = sext %lit32
      %idx:l, %val:l <- assignedLit(%vb, %lit)
      %l2:l = add %l, 4
      %vneg:b = csltl %val, 0
      jnz %vneg, {
        %nlit:l = sub 0, %lit
        %c:b = ceql %unit, %nlit
        jnz %c, @fail, @lp(%l2, %unit, %te)
      }, {
        @setunit() {
          %vz:b = ceql %val, 0
          jnz %vz, {
            %te2:l <- assignLitChecked(@fail, %vb, %tlim, %te, %lit, %idx)
            jmp @lp(%l2, %lit, %te2)
          }, @lp(%l2, %lit, %te)
        }
        %unit_nz:b = cnel %unit, 0
        jnz %unit_nz, {
          %eq:b = ceql %unit, %lit
          jnz %eq, @setunit, @fail
        }, @setunit
      }
    }, @done(%unit, %te)
  }
  jmp @lp(%als, 0, %te0)
}

/-- Check RAT candidate exhaustiveness: for every active clause `k` with `1 ≤ k < cap`,
if `neg_pivot` appears in `table[k]`, then negative hint `2*k + 1` occurs before `0`
starting at `rat_start`. Returns `1` iff exhaustive, `0` otherwise. -/
def lbRatExhaustive : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%hdr:l, %neg_pivot:l, %rat_start:l, %prf_end:l) -> l {
    %p16:l = add %hdr, 16
    %cap:l = load %p16
    %p48:l = add %hdr, 48
    %cb:l = load %p48
    @fail() {
      ret 0
    }
    {
      @kloop(%k:l) {
        %klt:b = cultl %k, %cap
        jnz %klt, {
          %koff:l = shl %k, 3
          %slot:l = add %cb, %koff
          %cptr:l = load %slot
          %is_act:b = cnel %cptr, 0
          jnz %is_act, {
            @next_k() {
              %k1:l = add %k, 1
              jmp @kloop(%k1)
            }
            {
              @find_hint() {
                %k2:l = shl %k, 1
                %target:l = add %k2, 1
                @hloop(%hp:l) {
                  %u:l, %hp2:l <- readLeb128(@fail, %hp, %prf_end)
                  %uz:b = ceql %u, 0
                  jnz %uz, @fail, {
                    %hit:b = ceql %u, %target
                    jnz %hit, @next_k, @hloop(%hp2)
                  }
                }
                jmp @hloop(%rat_start)
              }
              {
                @litloop(%q:l) {
                  %lit32:w = load %q
                  %lit_nz:b = cnew %lit32, 0
                  jnz %lit_nz, {
                    %lit:l = sext %lit32
                    %eq:b = ceql %lit, %neg_pivot
                    jnz %eq, @find_hint, {
                      %q1:l = add %q, 4
                      jmp @litloop(%q1)
                    }
                  }, @next_k
                }
                jmp @litloop(%cptr)
              }
            }
          }, {
            %k1:l = add %k, 1
            jmp @kloop(%k1)
          }
        }, { ret 1 }
      }
      jmp @kloop(1)
    }
  }

/-- Check RAT hint chain starting at `rat_start` for `pivot`, starting from `(values, trail)`
at `te_base`. Processes each negative `-rid` resolvent via `D \ {-pivot}` extension and
sub-RUP conflict proof, skips any post-conflict positive active hints `< cap`, checks
exhaustiveness via `$lb_rat_exhaustive` at `0`, backtracks `values` to empty, writes new
cursor to `hdr+72`, and returns `1`. -/
def lbRatCheck : Func [i64, i64, i64, i64, i64] [i64] :=
  tqbe(%hdr:l, %pivot:l, %te_base:l, %rat_start:l, %prf_end:l) -> l {
    %p16:l = add %hdr, 16
    %cap:l = load %p16
    %p24:l = add %hdr, 24
    %vb:l = load %p24
    %p32:l = add %hdr, 32
    %tb:l = load %p32
    %p40:l = add %hdr, 40
    %tlim:l = load %p40
    %p48:l = add %hdr, 48
    %cb:l = load %p48
    %p72:l = add %hdr, 72
    %npiv:l = sub 0, %pivot
    @fail() {
      ret 0
    }
    {
      @rat_loop(%p:l) {
        %u:l, %p2:l <- readLeb128(@fail, %p, %prf_end)
        %uz:b = ceql %u, 0
        jnz %uz, {
          %exok:l = call $lb_rat_exhaustive(%hdr, %npiv, %rat_start, %prf_end)
          %exnz:b = cnel %exok, 0
          jnz %exnz, {
            use backtrack(%vb, %tb, %te_base)
            store %p2, %p72
            ret 1
          }, @fail
        }, {
          %odd:l = and %u, 1
          %is_even:b = ceql %odd, 0
          jnz %is_even, {
            %aid:l = shr %u, 1
            %lt_cap:b = cultl %aid, %cap
            jnz %lt_cap, {
              %off:l = shl %aid, 3
              %slot:l = add %cb, %off
              %als:l = load %slot
              %act:b = cnel %als, 0
              jnz %act, @rat_loop(%p2), @fail
            }, @fail
          }, {
            %rid:l = shr %u, 1
            %rlt:b = cultl %rid, %cap
            jnz %rlt, {
              %roff:l = shl %rid, 3
              %rslot:l = add %cb, %roff
              %dls:l = load %rslot
              %ract:b = cnel %dls, 0
              jnz %ract, {
                @sub_rup(%hp:l, %ht:l) {
                  %hu:l, %hp2:l <- readLeb128(@fail, %hp, %prf_end)
                  %huz:b = ceql %hu, 0
                  jnz %huz, @fail, {
                    %hodd:l = and %hu, 1
                    %his_odd:b = cnel %hodd, 0
                    jnz %his_odd, @fail, {
                      %haid:l = shr %hu, 1
                      %hlt:b = cultl %haid, %cap
                      jnz %hlt, {
                        %hoff:l = shl %haid, 3
                        %hslot:l = add %cb, %hoff
                        %hals:l = load %hslot
                        %hact:b = cnel %hals, 0
                        jnz %hact, {
                          @sidone(%unit:l, %ht2:l) {
                            %unz:b = cnel %unit, 0
                            jnz %unz, @sub_rup(%hp2, %ht2), {
                              use backtrack(%vb, %te_base, %ht2)
                              jmp @rat_loop(%hp2)
                            }
                          }
                          ⟨rupInner fail sidone vb tlim hals ht⟩
                        }, @fail
                      }, @fail
                    }
                  }
                }
                {
                  @rext(%q:l, %t:l) {
                    %lit32:w = load %q
                    %lit_nz:b = cnew %lit32, 0
                    jnz %lit_nz, {
                      %lit:l = sext %lit32
                      %q2:l = add %q, 4
                      %is_np:b = ceql %lit, %npiv
                      jnz %is_np, @rext(%q2, %t), {
                        %idx:l, %val:l <- assignedLit(%vb, %lit)
                        %vneg:b = csltl %val, 0
                        jnz %vneg, @rext(%q2, %t), {
                          %vpos:b = csltl 0, %val
                          jnz %vpos, {
                            use backtrack(%vb, %te_base, %t)
                            jmp @rat_loop(%p2)
                          }, {
                            %nlit:l = sub 0, %lit
                            %t2:l <- assignLitChecked(@fail, %vb, %tlim, %t, %nlit, %idx)
                            jmp @rext(%q2, %t2)
                          }
                        }
                      }
                    }, @sub_rup(%p2, %t)
                  }
                  jmp @rext(%dls, %te_base)
                }
              }, @fail
            }, @fail
          }
        }
      }
      jmp @rat_loop(%rat_start)
    }
  }

/-- Run RUP/RAT check for candidate clause at `c_ptr` (with clause ID `id`),
streaming hints from `hdr+72`.
On success, consumes the hint `0`-terminator, backtracks `values` to empty,
updates `hdr+72`, and returns `1`. -/
def lbRupCheck : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%hdr:l, %id:l, %c_ptr:l, %prf_end:l) -> l {
    %p24:l = add %hdr, 24
    %vb:l = load %p24
    %p32:l = add %hdr, 32
    %tb:l = load %p32
    %p40:l = add %hdr, 40
    %tlim:l = load %p40
    %p48:l = add %hdr, 48
    %cb:l = load %p48
    %p72:l = add %hdr, 72
    %cur0:l = load %p72
    @fail() {
      ret 0
    }
    {
      @consume(%ccur:l, %cte:l) {
        @cloop(%p:l) {
          %u:l, %p2:l <- readLeb128(@fail, %p, %prf_end)
          %uz:b = ceql %u, 0
          jnz %uz, {
            use backtrack(%vb, %tb, %cte)
            store %p2, %p72
            ret 1
          }, {
            %odd:l = and %u, 1
            %is_odd:b = cnel %odd, 0
            jnz %is_odd, @fail, {
              %aid:l = shr %u, 1
              %lt_id:b = cultl %aid, %id
              jnz %lt_id, {
                %off:l = shl %aid, 3
                %slot:l = add %cb, %off
                %als:l = load %slot
                %act:b = cnel %als, 0
                jnz %act, @cloop(%p2), @fail
              }, @fail
            }
          }
        }
        jmp @cloop(%ccur)
      }
      {
        @ph2(%hcur:l, %hte:l) {
          @outer(%p:l, %t:l) {
            %u:l, %p2:l <- readLeb128(@fail, %p, %prf_end)
            %uz:b = ceql %u, 0
            jnz %uz, {
              %at_start:b = ceql %p, %hcur
              jnz %at_start, {
                %piv32:w = load %c_ptr
                %piv_nz:b = cnew %piv32, 0
                jnz %piv_nz, {
                  %piv:l = sext %piv32
                  %npiv:l = sub 0, %piv
                  %exok:l = call $lb_rat_exhaustive(%hdr, %npiv, %p, %prf_end)
                  %exnz:b = cnel %exok, 0
                  jnz %exnz, {
                    use backtrack(%vb, %tb, %t)
                    store %p2, %p72
                    ret 1
                  }, @fail
                }, @fail
              }, @fail
            }, {
              %odd:l = and %u, 1
              %is_odd:b = cnel %odd, 0
              jnz %is_odd, {
                %piv32:w = load %c_ptr
                %piv_nz:b = cnew %piv32, 0
                jnz %piv_nz, {
                  %piv:l = sext %piv32
                  %rok:l = call $lb_rat_check(%hdr, %piv, %t, %p, %prf_end)
                  ret %rok
                }, @fail
              }, {
                %aid:l = shr %u, 1
                %lt_id:b = cultl %aid, %id
                jnz %lt_id, {
                  %off:l = shl %aid, 3
                  %slot:l = add %cb, %off
                  %als:l = load %slot
                  %act:b = cnel %als, 0
                  jnz %act, {
                    @idone(%unit:l, %t2:l) {
                      %unit_nz:b = cnel %unit, 0
                      jnz %unit_nz, @outer(%p2, %t2), @consume(%p2, %t2)
                    }
                    ⟨rupInner fail idone vb tlim als t⟩
                  }, @fail
                }, @fail
              }
            }
          }
          jmp @outer(%hcur, %hte)
        }
        ⟨rupPhase1 fail consume ph2 vb tlim c_ptr tb cur0⟩
      }
    }
  }

/-- Process Binary LRAT records (`'a'` and `'d'`) from `hdr+72` up to `prf_end`.
Returns `1` as soon as an `'a'` step derives the empty clause `[]`, or `0` on any error or EOF. -/
def lbCheckPrf : Func [i64, i64] [i64] :=
  tqbe(%hdr:l, %prf_end:l) -> l {
    %p8:l = add %hdr, 8
    %nc:l = load %p8
    %p16:l = add %hdr, 16
    %cap:l = load %p16
    %p48:l = add %hdr, 48
    %cb:l = load %p48
    %p64:l = add %hdr, 64
    %p72:l = add %hdr, 72
    @fail() {
      ret 0
    }
    {
      @rec_loop() {
        %cur:l = load %p72
        %eof:b = ceql %cur, %prf_end
        jnz %eof, @fail, {
          %tag8:i8 = load %cur
          %tag:l = zext %tag8
          %cur1:l = add %cur, 1
          %is_a:b = ceql %tag, 97
          jnz %is_a, {
            %uid:l, %cur2:l <- readLeb128(@fail, %cur1, %prf_end)
            %odd:l = and %uid, 1
            %is_odd:b = cnel %odd, 0
            jnz %is_odd, @fail, {
              %id:l = shr %uid, 1
              %gt_nc:b = cultl %nc, %id
              jnz %gt_nc, {
                %lt_cap:b = cultl %id, %cap
                jnz %lt_cap, {
                  %off:l = shl %id, 3
                  %slot:l = add %cb, %off
                  %old:l = load %slot
                  %used:b = cnel %old, 0
                  jnz %used, @fail, {
                    store %cur2, %p72
                    %c_ptr:l = load %p64
                    %lstat:l = call $lb_read_add_lits(%hdr, %prf_end)
                    %lok:b = cnel %lstat, 0
                    jnz %lok, {
                      %rok:l = call $lb_rup_check(%hdr, %id, %c_ptr, %prf_end)
                      %rok_nz:b = cnel %rok, 0
                      jnz %rok_nz, {
                        %is_emp:b = ceql %lstat, 2
                        jnz %is_emp, { ret 1 }, {
                          store %c_ptr, %slot
                          jmp @rec_loop
                        }
                      }, @fail
                    }, @fail
                  }
                }, @fail
              }, @fail
            }
          }, {
            %is_d:b = ceql %tag, 100
            jnz %is_d, {
              @del_loop(%dcur:l) {
                %u:l, %dcur2:l <- readLeb128(@fail, %dcur, %prf_end)
                %uz:b = ceql %u, 0
                jnz %uz, {
                  store %dcur2, %p72
                  jmp @rec_loop
                }, {
                  %odd:l = and %u, 1
                  %is_odd:b = cnel %odd, 0
                  jnz %is_odd, @fail, {
                    %did:l = shr %u, 1
                    %dz:b = ceql %did, 0
                    jnz %dz, @fail, {
                      %lt_cap:b = cultl %did, %cap
                      jnz %lt_cap, {
                        %off:l = shl %did, 3
                        %slot:l = add %cb, %off
                        %old:l = load %slot
                        %act:b = cnel %old, 0
                        jnz %act, {
                          store 0:l, %slot
                          jmp @del_loop(%dcur2)
                        }, @fail
                      }, @fail
                    }
                  }
                }
              }
              jmp @del_loop(%cur1)
            }, @fail
          }
        }
      }
      jmp @rec_loop
    }
  }

/-- Top-level entry point:
`lrat_check_bytes(cnf_ptr, cnf_len, prf_ptr, prf_len, work_ptr, work_len) -> 0 | 1`. -/
def lratCheckBytes : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%cnf_ptr:l, %cnf_len:l, %prf_ptr:l, %prf_len:l, %work_ptr:l, %work_len:l) -> l {
    %small:b = cultl %work_len, 128
    jnz %small, { ret 0 }, {
      %cnf_end:l = add %cnf_ptr, %cnf_len
      %prf_end:l = add %prf_ptr, %prf_len
      %hok:l = call $lb_parse_dimacs_header(%cnf_ptr, %cnf_end, %work_ptr)
      %hok_nz:b = cnel %hok, 0
      jnz %hok_nz, {
        %mv:l = load %work_ptr
        %p8:l = add %work_ptr, 8
        %nc:l = load %p8
        %mv1:l = add %mv, 1
        %mv8:l = add %mv, 8
        %v_bytes:l = and %mv8, -8
        %t_raw:l = shl %mv1, 2
        %t_pad:l = add %t_raw, 7
        %t_bytes:l = and %t_pad, -8
        %vt:l = add %v_bytes, %t_bytes
        %fixed:l = add 80, %vt
        %no_fit:b = cultl %work_len, %fixed
        jnz %no_fit, { ret 0 }, {
          %rem:l = sub %work_len, %fixed
          %c_half:l = shr %rem, 4
          %p_cap:l = and %prf_len, 268435455
          %w1:l = add %nc, %p_cap
          %want:l = add %w1, 32
          @got_cap(%cap:l) {
            %bad_cap:b = culel %cap, %nc
            jnz %bad_cap, { ret 0 }, {
              %vb:l = add %work_ptr, 80
              %tb:l = add %vb, %v_bytes
              %tlim:l = add %tb, %t_raw
              %cb:l = add %tb, %t_bytes
              %cb_bytes:l = shl %cap, 3
              %pbase:l = add %cb, %cb_bytes
              %pool_rem:l = sub %rem, %cb_bytes
              %pool_bytes:l = and %pool_rem, -4
              %plim:l = add %pbase, %pool_bytes
              @zv_done() {
                @zcb_done() {
                  %p16:l = add %work_ptr, 16
                  store %cap, %p16
                  %p24:l = add %work_ptr, 24
                  store %vb, %p24
                  %p32:l = add %work_ptr, 32
                  store %tb, %p32
                  %p40:l = add %work_ptr, 40
                  store %tlim, %p40
                  %p48:l = add %work_ptr, 48
                  store %cb, %p48
                  %p56:l = add %work_ptr, 56
                  store %plim, %p56
                  %p64:l = add %work_ptr, 64
                  store %pbase, %p64
                  %bok:l = call $lb_parse_dimacs_body(%cnf_end, %work_ptr)
                  %bok_nz:b = cnel %bok, 0
                  jnz %bok_nz, {
                    %p72:l = add %work_ptr, 72
                    store %prf_ptr, %p72
                    %pok:l = call $lb_check_prf(%work_ptr, %prf_end)
                    ret %pok
                  }, { ret 0 }
                }
                {
                  @zcb(%j:l) {
                    %ltc:b = cultl %j, %cap
                    jnz %ltc, {
                      %joff:l = shl %j, 3
                      %jslot:l = add %cb, %joff
                      store 0:l, %jslot
                      %j2:l = add %j, 1
                      jmp @zcb(%j2)
                    }, @zcb_done
                  }
                  jmp @zcb(0)
                }
              }
              {
                @zv(%i:l) {
                  %lem:b = culel %i, %mv
                  jnz %lem, {
                    %vp:l = add %vb, %i
                    store 0:i8, %vp
                    %i2:l = add %i, 1
                    jmp @zv(%i2)
                  }, @zv_done
                }
                jmp @zv(0)
              }
            }
          }
          %use_half:b = cultl %c_half, %want
          jnz %use_half, @got_cap(%c_half), @got_cap(%want)
        }
      }, { ret 0 }
    }
  }

/-- The acyclic 8-function list (callees first, `lrat_check_bytes` last). -/
def lratBytesFns : List Fn :=
  [ ⟨"lb_parse_dimacs_header", [i64, i64, i64], [i64], lbParseDimacsHeader⟩,
    ⟨"lb_parse_dimacs_body", [i64, i64], [i64], lbParseDimacsBody⟩,
    ⟨"lb_read_add_lits", [i64, i64], [i64], lbReadAddLits⟩,
    ⟨"lb_rat_exhaustive", [i64, i64, i64, i64], [i64], lbRatExhaustive⟩,
    ⟨"lb_rat_check", [i64, i64, i64, i64, i64], [i64], lbRatCheck⟩,
    ⟨"lb_rup_check", [i64, i64, i64, i64], [i64], lbRupCheck⟩,
    ⟨"lb_check_prf", [i64, i64], [i64], lbCheckPrf⟩,
    ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩ ]

end LeanQbe.T.Examples.LratBytes
