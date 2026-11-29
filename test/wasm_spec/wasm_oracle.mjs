#!/usr/bin/env node
/**
 * Differential reference oracle for Wasm `.wast` verification using V8's
 * spec-compliant WebAssembly engine (`WebAssembly.validate`, `Module`,
 * `Instance`). Reads a JSON batch from stdin and emits JSON results on stdout.
 */
import fs from 'node:fs';

function formatVal(ty, raw) {
  if (ty === 'i32') {
    const v = Number(raw) | 0;
    return ['i32', String(v)];
  }
  if (ty === 'i64') {
    const v = BigInt.asIntN(64, BigInt(raw));
    return ['i64', v.toString()];
  }
  throw new Error(`Unsupported valtype ${ty}`);
}

function parseArg(ty, s) {
  if (ty === 'i32') return Number(BigInt.asIntN(32, BigInt(s)));
  if (ty === 'i64') return BigInt.asIntN(64, BigInt(s));
  throw new Error(`Unsupported arg type ${ty}`);
}

function runAction(inst, act) {
  const fn = inst.exports[act.export_name];
  if (typeof fn !== 'function') {
    return { status: 'err', kind: 'missing_export', msg: `missing export ${act.export_name}` };
  }
  const args = act.args.map(([ty, val]) => parseArg(ty, val));
  try {
    const res = fn(...args);
    let outVals = [];
    if (act.expected_tys && act.expected_tys.length > 0) {
      if (act.expected_tys.length === 1) {
        outVals = [formatVal(act.expected_tys[0], res)];
      } else if (Array.isArray(res)) {
        outVals = act.expected_tys.map((ty, i) => formatVal(ty, res[i]));
      } else {
        return { status: 'err', kind: 'arity_mismatch', msg: 'expected array return' };
      }
    } else if (res !== undefined) {
      if (Array.isArray(res)) {
        outVals = res.map((x) =>
          typeof x === 'bigint' ? formatVal('i64', x) : formatVal('i32', x)
        );
      } else {
        outVals = [
          typeof res === 'bigint' ? formatVal('i64', res) : formatVal('i32', res),
        ];
      }
    }
    return { status: 'ok', values: outVals };
  } catch (e) {
    return {
      status: 'trap',
      kind: e && e.constructor ? e.constructor.name : 'Error',
      msg: e && e.message ? String(e.message) : String(e),
    };
  }
}

function main() {
  const req = JSON.parse(fs.readFileSync(0, 'utf8'));
  const results = [];

  for (const modReq of req.modules) {
    const bytes = Uint8Array.from(Buffer.from(modReq.wasm_b64, 'base64'));
    const valid = WebAssembly.validate(bytes);
    const modRes = { id: modReq.id, valid, compile_ok: false, instantiate_ok: false, actions: [] };

    let modObj = null;
    try {
      modObj = new WebAssembly.Module(bytes);
      modRes.compile_ok = true;
    } catch (e) {
      modRes.compile_error = `${e.constructor.name}: ${e.message}`;
      results.push(modRes);
      continue;
    }

    let instObj = null;
    try {
      instObj = new WebAssembly.Instance(modObj, {});
      modRes.instantiate_ok = true;
    } catch (e) {
      modRes.instantiate_error = `${e.constructor.name}: ${e.message}`;
      results.push(modRes);
      continue;
    }

    for (const act of modReq.actions || []) {
      const ar = runAction(instObj, act);
      ar.action_id = act.action_id;
      modRes.actions.push(ar);
    }
    results.push(modRes);
  }

  process.stdout.write(JSON.stringify({ results }) + '\n');
}

main();
