/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Codecs.Program
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.Codecs.Program
meta import LeanQbe.T.Frontend.C0.Elab

namespace LeanQbe.T.Examples.Codecs

section
private def jsonSrc : String := "
u64 json_is_ws(u64 b) {
  if (b == 32) { return 1; }
  if (b == 9) { return 1; }
  if (b == 10) { return 1; }
  if (b == 13) { return 1; }
  return 0;
}

u64 json_is_digit(u64 b) {
  if (b < 48) { return 0; }
  if (b <= 57) { return 1; }
  return 0;
}

u64 json_is_hex(u64 b) {
  if (b < 48) { return 0; }
  if (b <= 57) { return 1; }
  if (b < 65) { return 0; }
  if (b <= 70) { return 1; }
  if (b < 97) { return 0; }
  if (b <= 102) { return 1; }
  return 0;
}

u64 json_is_simple_esc(u64 b) {
  if (b == 34) { return 1; }
  if (b == 92) { return 1; }
  if (b == 47) { return 1; }
  if (b == 98) { return 1; }
  if (b == 102) { return 1; }
  if (b == 110) { return 1; }
  if (b == 114) { return 1; }
  if (b == 116) { return 1; }
  return 0;
}

u64 json_is_exp_ch(u64 b) {
  if (b == 101) { return 1; }
  if (b == 69) { return 1; }
  return 0;
}

extern u64 json_utf8_step(u64 state, u64 b);

u64 json_skip_ws(u64 buf, u64 len, u64 pos) {
  while (pos < len) {
    u64 b = (u64)(((u8 *)buf)[pos]);
    if (json_is_ws(b) == 0) { return pos; }
    pos = pos + 1;
  }
  return pos;
}

u64 json_skip_digits(u64 buf, u64 len, u64 pos) {
  while (pos < len) {
    u64 b = (u64)(((u8 *)buf)[pos]);
    if (json_is_digit(b) == 0) { return pos; }
    pos = pos + 1;
  }
  return pos;
}

u64 json_scan_frac(u64 buf, u64 len, u64 p2) {
  if (p2 >= len) { return p2; }
  if ((u64)(((u8 *)buf)[p2]) != 46) { return p2; }
  if (len - p2 <= 1) { return 0xffffffffffffffff; }
  if (json_is_digit((u64)(((u8 *)buf)[p2 + 1])) == 0) { return 0xffffffffffffffff; }
  return json_skip_digits(buf, len, p2 + 2);
}

u64 json_exp_digit_pos(u64 buf, u64 len, u64 p3) {
  if (len - p3 > 1) {
    u64 s = (u64)(((u8 *)buf)[p3 + 1]);
    if (s == 43) { return p3 + 2; }
    if (s == 45) { return p3 + 2; }
  }
  return p3 + 1;
}

u64 json_scan_exp(u64 buf, u64 len, u64 p3) {
  if (p3 >= len) { return p3; }
  if (json_is_exp_ch((u64)(((u8 *)buf)[p3])) == 0) { return p3; }
  u64 p5 = json_exp_digit_pos(buf, len, p3);
  if (p5 >= len) { return 0xffffffffffffffff; }
  if (json_is_digit((u64)(((u8 *)buf)[p5])) == 0) { return 0xffffffffffffffff; }
  return json_skip_digits(buf, len, p5 + 1);
}

u64 json_scan_num_tail(u64 buf, u64 len, u64 p2) {
  u64 p3 = json_scan_frac(buf, len, p2);
  if (p3 == 0xffffffffffffffff) { return 0xffffffffffffffff; }
  return json_scan_exp(buf, len, p3);
}

u64 json_num_int_start(u64 buf, u64 pos) {
  if ((u64)(((u8 *)buf)[pos]) == 45) { return pos + 1; }
  return pos;
}

u64 json_lead_zero_bad(u64 buf, u64 len, u64 p2) {
  if (p2 >= len) { return 0; }
  return json_is_digit((u64)(((u8 *)buf)[p2]));
}

u64 json_scan_number(u64 buf, u64 len, u64 pos) {
  if (pos >= len) { return 0xffffffffffffffff; }
  u64 p1 = json_num_int_start(buf, pos);
  if (p1 >= len) { return 0xffffffffffffffff; }
  u64 d = (u64)(((u8 *)buf)[p1]);
  if (d == 48) {
    if (json_lead_zero_bad(buf, len, p1 + 1) != 0) { return 0xffffffffffffffff; }
    return json_scan_num_tail(buf, len, p1 + 1);
  }
  if (d < 49) { return 0xffffffffffffffff; }
  if (d > 57) { return 0xffffffffffffffff; }
  u64 p2 = json_skip_digits(buf, len, p1 + 1);
  return json_scan_num_tail(buf, len, p2);
}

u64 json_scan_escape(u64 buf, u64 len, u64 p) {
  if (len - p <= 1) { return 0xffffffffffffffff; }
  u64 e = (u64)(((u8 *)buf)[p + 1]);
  if (json_is_simple_esc(e) != 0) { return p + 2; }
  if (e != 117) { return 0xffffffffffffffff; }
  if (len - p <= 5) { return 0xffffffffffffffff; }
  if (json_is_hex((u64)(((u8 *)buf)[p + 2])) == 0) { return 0xffffffffffffffff; }
  if (json_is_hex((u64)(((u8 *)buf)[p + 3])) == 0) { return 0xffffffffffffffff; }
  if (json_is_hex((u64)(((u8 *)buf)[p + 4])) == 0) { return 0xffffffffffffffff; }
  if (json_is_hex((u64)(((u8 *)buf)[p + 5])) == 0) { return 0xffffffffffffffff; }
  return p + 6;
}

u64 json_scan_string(u64 buf, u64 len, u64 pos) {
  if (pos >= len) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos]) != 34) { return 0xffffffffffffffff; }
  u64 p = pos + 1;
  u64 state = 0;
  while (p < len) {
    u64 b = (u64)(((u8 *)buf)[p]);
    if (state == 0) {
      if (b == 34) { return p + 1; }
      if (b == 92) {
        u64 np = json_scan_escape(buf, len, p);
        if (np == 0xffffffffffffffff) { return 0xffffffffffffffff; }
        p = np;
      } else {
        if (b < 32) { return 0xffffffffffffffff; }
        state = json_utf8_step(0, b);
        if (state == 1) { return 0xffffffffffffffff; }
        p = p + 1;
      }
    } else {
      state = json_utf8_step(state, b);
      if (state == 1) { return 0xffffffffffffffff; }
      p = p + 1;
    }
  }
  return 0xffffffffffffffff;
}

u64 json_match_true(u64 buf, u64 len, u64 pos) {
  if (len - pos < 4) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 0]) != 116) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 1]) != 114) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 2]) != 117) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 3]) != 101) { return 0xffffffffffffffff; }
  return pos + 4;
}

u64 json_match_false(u64 buf, u64 len, u64 pos) {
  if (len - pos < 5) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 0]) != 102) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 1]) != 97) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 2]) != 108) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 3]) != 115) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 4]) != 101) { return 0xffffffffffffffff; }
  return pos + 5;
}

u64 json_match_null(u64 buf, u64 len, u64 pos) {
  if (len - pos < 4) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 0]) != 110) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 1]) != 117) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 2]) != 108) { return 0xffffffffffffffff; }
  if ((u64)(((u8 *)buf)[pos + 3]) != 108) { return 0xffffffffffffffff; }
  return pos + 4;
}

u64 json_scan_atom(u64 buf, u64 len, u64 p) {
  u64 b = (u64)(((u8 *)buf)[p]);
  if (b == 34) { return json_scan_string(buf, len, p); }
  if (b == 116) { return json_match_true(buf, len, p); }
  if (b == 102) { return json_match_false(buf, len, p); }
  if (b == 110) { return json_match_null(buf, len, p); }
  if (b == 45) { return json_scan_number(buf, len, p); }
  if (json_is_digit(b) != 0) { return json_scan_number(buf, len, p); }
  return 0xffffffffffffffff;
}

u64 json_atom_kind(u64 b) {
  if (b == 34) { return 4; }
  if (b == 116) { return 2; }
  if (b == 102) { return 2; }
  if (b == 110) { return 1; }
  return 3;
}

u64 json_next_rk(u64 rk, u64 kind) {
  if (rk == 0) { return kind; }
  return rk;
}

u64 json_max_u64(u64 a, u64 b) {
  if (a > b) { return a; }
  return b;
}

u64 json_scan_core(u64 buf, u64 len, u64 work, u64 work_cap, u64 out_stats, u64 write_stats) {
  u64 pos = 0;
  u64 mode = 0;
  u64 sp = 0;
  u64 vc = 0;
  u64 md = 0;
  u64 rk = 0;
  while (pos <= len) {
    u64 p = json_skip_ws(buf, len, pos);
    if (mode == 0) {
      if (p >= len) { return 0; }
      u64 b = (u64)(((u8 *)buf)[p]);
      if (b == 123) {
        u64 p2 = json_skip_ws(buf, len, p + 1);
        if (p2 >= len) { return 0; }
        if ((u64)(((u8 *)buf)[p2]) == 125) {
          vc = vc + 1;
          rk = json_next_rk(rk, 6);
          md = json_max_u64(md, sp + 1);
          pos = p2 + 1;
          mode = 1;
        } else {
          if (sp >= work_cap) { return 0; }
          ((u8 *)work)[sp] = 1;
          sp = sp + 1;
          vc = vc + 1;
          rk = json_next_rk(rk, 6);
          md = json_max_u64(md, sp);
          pos = p2;
          mode = 2;
        }
      } else if (b == 91) {
        u64 p2 = json_skip_ws(buf, len, p + 1);
        if (p2 >= len) { return 0; }
        if ((u64)(((u8 *)buf)[p2]) == 93) {
          vc = vc + 1;
          rk = json_next_rk(rk, 5);
          md = json_max_u64(md, sp + 1);
          pos = p2 + 1;
          mode = 1;
        } else {
          if (sp >= work_cap) { return 0; }
          ((u8 *)work)[sp] = 0;
          sp = sp + 1;
          vc = vc + 1;
          rk = json_next_rk(rk, 5);
          md = json_max_u64(md, sp);
          pos = p2;
          mode = 0;
        }
      } else {
        u64 p2 = json_scan_atom(buf, len, p);
        if (p2 == 0xffffffffffffffff) { return 0; }
        vc = vc + 1;
        rk = json_next_rk(rk, json_atom_kind(b));
        pos = p2;
        mode = 1;
      }
    } else if (mode == 1) {
      if (sp == 0) {
        if (p == len) {
          if (write_stats != 0) {
            ((u64 *)out_stats)[0] = vc;
            ((u64 *)out_stats)[1] = md;
            ((u64 *)out_stats)[2] = rk;
          }
          return 1;
        }
        return 0;
      }
      if (p >= len) { return 0; }
      u64 b = (u64)(((u8 *)buf)[p]);
      u64 frm = (u64)(((u8 *)work)[sp - 1]);
      if (frm == 0) {
        if (b == 93) {
          sp = sp - 1;
          pos = p + 1;
          mode = 1;
        } else if (b == 44) {
          pos = p + 1;
          mode = 0;
        } else {
          return 0;
        }
      } else {
        if (b == 125) {
          sp = sp - 1;
          pos = p + 1;
          mode = 1;
        } else if (b == 44) {
          pos = p + 1;
          mode = 2;
        } else {
          return 0;
        }
      }
    } else {
      u64 p2 = json_scan_string(buf, len, p);
      if (p2 == 0xffffffffffffffff) { return 0; }
      u64 p3 = json_skip_ws(buf, len, p2);
      if (p3 >= len) { return 0; }
      if ((u64)(((u8 *)buf)[p3]) != 58) { return 0; }
      pos = p3 + 1;
      mode = 0;
    }
  }
  return 0;
}

u64 json_validate_bytes(u64 buf, u64 len, u64 work, u64 work_cap) {
  return json_scan_core(buf, len, work, work_cap, 0, 0);
}

u64 json_scan_stats(u64 buf, u64 len, u64 work, u64 work_cap, u64 out_stats) {
  return json_scan_core(buf, len, work, work_cap, out_stats, 1);
}
"
end

@[expose] public section

run_cmd
  LeanQbe.T.Frontend.C0.elabC0Module none jsonSrc
    (forceExpose := true) (emitModule := false) (emitWf := false) (pruneInline := true)

abbrev json_utf8_step_body : LeanQbe.T.Func [LeanQbe.T.i64, LeanQbe.T.i64] [LeanQbe.T.i64] :=
  utf8_step_body

def json_utf8_step : LeanQbe.T.Fn :=
  { utf8_step with name := "json_utf8_step" }

def json_fns : List LeanQbe.T.Fn :=
  [ json_utf8_step, json_is_ws, json_is_digit, json_is_hex, json_is_simple_esc, json_is_exp_ch
  , json_skip_ws, json_skip_digits, json_scan_frac, json_exp_digit_pos, json_scan_exp
  , json_scan_num_tail, json_num_int_start, json_lead_zero_bad, json_scan_number
  , json_scan_escape, json_scan_string, json_match_true, json_match_false, json_match_null
  , json_scan_atom, json_atom_kind, json_next_rk, json_max_u64
  , json_scan_core, json_validate_bytes, json_scan_stats ]

/-- QBE module containing the zero-alloc strict UTF-8 RFC 8259 JSON scanner/validator. -/
def jsonModule : LeanQbe.T.Module :=
  { fns := json_fns, externs := [], exits := [] }

end

public section

#guard jsonModule.checkAcyclic == true
#guard jsonModule.externs.isEmpty
#guard jsonModule.exits.isEmpty
#guard jsonModule.fns.all (fun f => f.as.length <= 6)

end

end LeanQbe.T.Examples.Codecs
