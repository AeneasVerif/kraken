/*
 * T25: Multi-Threaded Determinism, ThreadSanitizer (TSan), ASan + UBSan + LSan Stress Test
 *
 * Spawns 8 concurrent pthreads, each owning its own completely independent BrepCtx,
 * BrepShells, BrepBoolWitnesses, and BrepMeshOuts (zero shared mutable state), running
 * a multi-round mix of:
 *   - B01   (Disjoint 6x6 boxes UNION, L0 ZBG fast path + verified x86-64 BVH cover tree)
 *   - T01a  (Steinmetz equal crossing cylinders 0 deg INTER)
 *   - T08   (Coincident coaxial cylinders 45 deg seam UNION over Q(sqrt(2)))
 *   - T10b  (Coplanar through-hole cylinder DIFF)
 *   - T14   (Full 10-step 45/30 deg Q(sqrt(2)+sqrt(3)) union chain with exact coplanar merge!)
 *   - T19   (Box minus inner sphere cavity DIFF, L2 BVH + centered proxy ZBG fast path)
 *   - T20   (Torus bitangent Villarceau 30 deg cut over Q(sqrt(3)))
 *   - T22a-d (4 adversarial corruption rejections, verifying BREP_ERR_CERT_FAIL!)
 *
 * Verifies:
 *   1. 100% live kernel-verified LeanQbe x86-64 certifier execution on every operation
 *   2. Bit-identical deterministic output counts (n_faces, n_sheets, n_tris) AND IEEE-754
 *      bit-identical signed volumes across all 8 concurrent threads & all rounds
 *   3. 0 TSan data races, 0 ASan errors, 0 UBSan errors, 0 bytes leaked under LSan!
 */
#define _POSIX_C_SOURCE 200809L
#include "brep_exact_core.h"

#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N_THREADS 8
#define N_ROUNDS  2
#define N_POS_CASES 7

typedef struct {
    u32    n_faces;
    u32    n_sheets;
    u32    n_tris;
    u64    vol_bits;
    double vol;
    u64    cert_rc;
    u64    x64_calls;
    bool   x64_active;
} CaseSnap;

typedef struct {
    int      tid;
    int      fail_count;
    u64      total_x64_calls;
    BrepX64CallStats x64_stats;
    u64      total_merged;
    int      t22_rejected;
    int      t22_total;
    CaseSnap snaps[N_ROUNDS][N_POS_CASES];
} ThreadRes;

static u64 dbl_bits(double v) {
    u64 b = 0;
    memcpy(&b, &v, sizeof(b));
    return b;
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static void make_cyl_z(BrepShell *out, BrepNfKind fk, i64 cx, i64 cy, i64 z0, i64 z1, i64 r, i32 phase_mul15) {
    u32 d = (fk == BREP_NF_Q) ? 1u : ((fk == BREP_NF_SQRT2_SQRT3) ? 4u : 2u);
    BrepNfElem ncx, ncy, nz0, nz1, nr, cp, sp;
    nfe_init(&ncx, d); nfe_init(&ncy, d); nfe_init(&nz0, d);
    nfe_init(&nz1, d); nfe_init(&nr, d); nfe_init(&cp, d); nfe_init(&sp, d);
    nfe_set_i64(&ncx, d, cx, 1); nfe_set_i64(&ncy, d, cy, 1);
    nfe_set_i64(&nz0, d, z0, 1); nfe_set_i64(&nz1, d, z1, 1);
    nfe_set_i64(&nr, d, r, 1);
    brep_exact_angle_trig(fk, phase_mul15, &cp, &sp);
    brep_make_cyl_z_nf(out, fk, ncx, ncy, nz0, nz1, nr, cp, sp);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&nz0);
    nfe_clear(&nz1); nfe_clear(&nr); nfe_clear(&cp); nfe_clear(&sp);
}

static void make_sphere(BrepShell *out, i64 cx, i64 cy, i64 cz, i64 r) {
    BrepNfElem ncx, ncy, ncz, nr;
    nfe_init(&ncx, 1); nfe_init(&ncy, 1); nfe_init(&ncz, 1); nfe_init(&nr, 1);
    nfe_set_i64(&ncx, 1, cx, 1); nfe_set_i64(&ncy, 1, cy, 1);
    nfe_set_i64(&ncz, 1, cz, 1); nfe_set_i64(&nr, 1, r, 1);
    brep_make_sphere_nf(out, BREP_NF_Q, ncx, ncy, ncz, nr);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&ncz); nfe_clear(&nr);
}

static void make_torus(BrepShell *out, i64 R, i64 r) {
    BrepNfElem nR, nr;
    nfe_init(&nR, 1); nfe_init(&nr, 1);
    nfe_set_i64(&nR, 1, R, 1); nfe_set_i64(&nr, 1, r, 1);
    brep_make_torus_nf(out, BREP_NF_Q, nR, nr);
    nfe_clear(&nR); nfe_clear(&nr);
}

static void transform_axis_angle(BrepShell *out, const BrepShell *in, BrepNfKind fk,
                                 int axis, i32 mul15) {
    u32 d = (fk == BREP_NF_Q) ? 1u : ((fk == BREP_NF_SQRT2_SQRT3) ? 4u : 2u);
    BrepNfElem rot[3][3], c, s;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&c, d); nfe_init(&s, d);
    brep_exact_angle_trig(fk, mul15, &c, &s);
    if (axis == 0) {
        nfe_copy(&rot[1][1], &c); nfe_neg(&rot[1][2], &s);
        nfe_copy(&rot[2][1], &s); nfe_copy(&rot[2][2], &c);
    } else if (axis == 2) {
        nfe_copy(&rot[0][0], &c); nfe_neg(&rot[0][1], &s);
        nfe_copy(&rot[1][0], &s); nfe_copy(&rot[1][1], &c);
    }
    BrepVec3Nf tr;
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    brep_shell_transform_nf(out, in, fk, rot, &tr);
    nfe_clear(&c); nfe_clear(&s);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
}

static CaseSnap run_bool_snap(BrepCtx *ctx, const BrepShell *a, const BrepShell *b, u64 op) {
    CaseSnap sn;
    memset(&sn, 0, sizeof(sn));
    BrepShell c;
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, &c, &wit, a, b, op);
    BrepCertReport rep;
    u64 crc = (rc == BREP_OK) ? brep_cert_check(ctx, &rep, &wit, &c, a, b) : BREP_ERR_CERT_FAIL;

    BrepMeshOut m;
    brep_mesh_init(&m);
    brep_export_mesh(ctx, &m, &c, 8u, 0);
    double v = brep_mesh_signed_volume(&m);

    sn.n_faces = c.n_faces;
    sn.n_sheets = c.n_sheets;
    sn.n_tris = m.n_tris;
    sn.vol = v;
    sn.vol_bits = dbl_bits(v);
    sn.cert_rc = (rc == BREP_OK && crc == BREP_OK) ? BREP_OK : BREP_ERR_CERT_FAIL;
    sn.x64_calls = rep.verified_x64_calls;
    sn.x64_active = rep.verified_x64_active;

    brep_mesh_free(&m);
    brep_witness_free(&wit);
    brep_shell_free(&c);
    return sn;
}

static void *worker_main(void *arg) {
    ThreadRes *res = (ThreadRes *)arg;
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0);

    for (int r = 0; r < N_ROUNDS; r++) {
        /* 0: B01 Disjoint boxes 6x6 UNION (L0 ZBG) */
        {
            BrepShell a, b;
            brep_make_box_i64(&a, 0, 0, 0, 10, 10, 10);
            brep_make_box_i64(&b, 20, 0, 0, 30, 10, 10);
            res->snaps[r][0] = run_bool_snap(&ctx, &a, &b, BREP_OP_UNION);
            brep_shell_free(&a); brep_shell_free(&b);
        }
        /* 1: T01a Steinmetz 0 deg INTER */
        {
            BrepShell a, bz, b;
            make_cyl_z(&a, BREP_NF_Q, 0, 0, -20, 20, 10, 0);
            make_cyl_z(&bz, BREP_NF_Q, 0, 0, -20, 20, 10, 0);
            transform_axis_angle(&b, &bz, BREP_NF_Q, 0, 6);
            res->snaps[r][1] = run_bool_snap(&ctx, &a, &b, BREP_OP_INTERSECTION);
            brep_shell_free(&a); brep_shell_free(&bz); brep_shell_free(&b);
        }
        /* 2: T08 Coincident cyls 45 deg UNION over Q(sqrt(2)) */
        {
            BrepShell a, b;
            make_cyl_z(&a, BREP_NF_Q, 0, 0, 0, 10, 10, 0);
            make_cyl_z(&b, BREP_NF_SQRT2, 0, 0, 5, 15, 10, 3);
            res->snaps[r][2] = run_bool_snap(&ctx, &a, &b, BREP_OP_UNION);
            brep_shell_free(&a); brep_shell_free(&b);
        }
        /* 3: T10b Coplanar through-hole DIFF */
        {
            BrepShell a, b;
            brep_make_box_i64(&a, 0, 0, 0, 20, 20, 20);
            make_cyl_z(&b, BREP_NF_Q, 10, 10, 0, 20, 5, 0);
            res->snaps[r][3] = run_bool_snap(&ctx, &a, &b, BREP_OP_DIFFERENCE);
            brep_shell_free(&a); brep_shell_free(&b);
        }
        /* 4: T14 Full 10-step 45/30 deg Q(sqrt(2)+sqrt(3)) union chain with exact coplanar merge! */
        {
            BrepShell acc;
            brep_make_box_i64(&acc, -5, -5, 0, 5, 5, 10);
            bool all_ok = true;
            u64 sum_calls = 0;
            bool xact = false;
            for (int k = 1; k <= 9; k++) {
                i32 mul15 = (k % 2 == 1) ? (k * 3) : (k * 2);
                BrepNfKind fk = (k % 2 == 1) ? BREP_NF_SQRT2 : BREP_NF_SQRT3;
                BrepShell base, rot, nxt;
                brep_make_box_i64(&base, -5, -5, 0, 5, 5, 10);
                transform_axis_angle(&rot, &base, fk, 2, mul15);
                BrepBoolWitness wit; brep_witness_init(&wit);
                u64 rc = brep_boolean_exec(&ctx, &nxt, &wit, &acc, &rot, BREP_OP_UNION);
                BrepCertReport rep;
                u64 crc = (rc == BREP_OK) ? brep_cert_check(&ctx, &rep, &wit, &nxt, &acc, &rot) : BREP_ERR_CERT_FAIL;
                if (rc != BREP_OK || crc != BREP_OK) all_ok = false;
                xact = rep.verified_x64_active;
                sum_calls += rep.verified_x64_calls;
                brep_witness_free(&wit);
                brep_shell_free(&base); brep_shell_free(&rot); brep_shell_free(&acc);
                acc = nxt;
            }
            BrepMeshOut m; brep_mesh_init(&m);
            brep_export_mesh(&ctx, &m, &acc, 8u, 0);
            double v = brep_mesh_signed_volume(&m);
            CaseSnap sn;
            sn.n_faces = acc.n_faces;
            sn.n_sheets = acc.n_sheets;
            sn.n_tris = m.n_tris;
            sn.vol = v;
            sn.vol_bits = dbl_bits(v);
            sn.cert_rc = all_ok ? BREP_OK : BREP_ERR_CERT_FAIL;
            sn.x64_calls = sum_calls;
            sn.x64_active = xact;
            res->snaps[r][4] = sn;
            brep_mesh_free(&m);
            brep_shell_free(&acc);
        }
        /* 5: T19 Box minus inner sphere cavity DIFF (L2 ZBG) */
        {
            BrepShell a, b;
            brep_make_box_i64(&a, 0, 0, 0, 20, 20, 20);
            make_sphere(&b, 10, 10, 10, 4);
            res->snaps[r][5] = run_bool_snap(&ctx, &a, &b, BREP_OP_DIFFERENCE);
            brep_shell_free(&a); brep_shell_free(&b);
        }
        /* 6: T20 Torus bitangent Villarceau 30 deg cut over Q(sqrt(3)) */
        {
            BrepShell tor, box0, box;
            make_torus(&tor, 10, 5);
            brep_make_box_i64(&box0, -25, -25, 0, 25, 25, 25);
            transform_axis_angle(&box, &box0, BREP_NF_SQRT3, 0, 2);
            res->snaps[r][6] = run_bool_snap(&ctx, &tor, &box, BREP_OP_DIFFERENCE);
            brep_shell_free(&tor); brep_shell_free(&box0); brep_shell_free(&box);
        }

        /* Negative T22a-d adversarial rejections on every round & thread! */
        {
            /* T22a: dropped inner sphere cavity (T19) */
            BrepShell a, b, c; BrepBoolWitness wit; brep_witness_init(&wit);
            brep_make_box_i64(&a, 0, 0, 0, 20, 20, 20);
            make_sphere(&b, 10, 10, 10, 4);
            brep_boolean_exec(&ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
            brep_corrupt_drop_sheet(&c, 1);
            BrepCertReport rep;
            u64 crc = brep_cert_check(&ctx, &rep, &wit, &c, &a, &b);
            res->t22_total++;
            if (crc == BREP_ERR_CERT_FAIL) res->t22_rejected++; else res->fail_count++;
            brep_witness_free(&wit); brep_shell_free(&c); brep_shell_free(&b); brep_shell_free(&a);
        }
        {
            /* T22b: dropped inner hole ring (T10b) */
            BrepShell a, b, c; BrepBoolWitness wit; brep_witness_init(&wit);
            brep_make_box_i64(&a, 0, 0, 0, 20, 20, 20);
            make_cyl_z(&b, BREP_NF_Q, 10, 10, 0, 20, 5, 0);
            brep_boolean_exec(&ctx, &c, &wit, &a, &b, BREP_OP_DIFFERENCE);
            for (u32 i = 0; i < c.n_faces; i++) {
                if (c.faces[i].n_loops > 1u) { brep_corrupt_drop_hole(&c, i); break; }
            }
            BrepCertReport rep;
            u64 crc = brep_cert_check(&ctx, &rep, &wit, &c, &a, &b);
            res->t22_total++;
            if (crc == BREP_ERR_CERT_FAIL) res->t22_rejected++; else res->fail_count++;
            brep_witness_free(&wit); brep_shell_free(&c); brep_shell_free(&b); brep_shell_free(&a);
        }
        {
            /* T22c: single flipped face (B01) */
            BrepShell a, b, c; BrepBoolWitness wit; brep_witness_init(&wit);
            brep_make_box_i64(&a, 0, 0, 0, 10, 10, 10);
            brep_make_box_i64(&b, 20, 0, 0, 30, 10, 10);
            brep_boolean_exec(&ctx, &c, &wit, &a, &b, BREP_OP_UNION);
            brep_corrupt_flip_face(&c, 0);
            BrepCertReport rep;
            u64 crc = brep_cert_check(&ctx, &rep, &wit, &c, &a, &b);
            res->t22_total++;
            if (crc == BREP_ERR_CERT_FAIL) res->t22_rejected++; else res->fail_count++;
            brep_witness_free(&wit); brep_shell_free(&c); brep_shell_free(&b); brep_shell_free(&a);
        }
        {
            /* T22d: globally inverted shell (B01) */
            BrepShell a, b, c; BrepBoolWitness wit; brep_witness_init(&wit);
            brep_make_box_i64(&a, 0, 0, 0, 10, 10, 10);
            brep_make_box_i64(&b, 20, 0, 0, 30, 10, 10);
            brep_boolean_exec(&ctx, &c, &wit, &a, &b, BREP_OP_UNION);
            brep_corrupt_invert_shell(&c);
            BrepCertReport rep;
            u64 crc = brep_cert_check(&ctx, &rep, &wit, &c, &a, &b);
            res->t22_total++;
            if (crc == BREP_ERR_CERT_FAIL) res->t22_rejected++; else res->fail_count++;
            brep_witness_free(&wit); brep_shell_free(&c); brep_shell_free(&b); brep_shell_free(&a);
        }

        for (int c_i = 0; c_i < N_POS_CASES; c_i++) {
            if (res->snaps[r][c_i].cert_rc != BREP_OK ||
                !res->snaps[r][c_i].x64_active ||
                res->snaps[r][c_i].x64_calls == 0) {
                res->fail_count++;
            }
        }
    }

    res->total_x64_calls = ctx.stat_verified_x64_calls;
    res->x64_stats = ctx.x64_stats;
    res->total_merged = ctx.stat_coplanar_faces_merged;
    return NULL;
}

int main(void) {
    static const char *case_names[N_POS_CASES] = {
        "B01 (Disjoint boxes UNION)",
        "T01a (Steinmetz 0deg INTER)",
        "T08 (Coinc cyls 45deg UNION)",
        "T10b (Coplanar through-hole)",
        "T14 (10-step Q(sqrt2+sqrt3))",
        "T19 (Box-sphere cavity ZBG)",
        "T20 (Torus Villarceau Q(sqrt3))"
    };

    pthread_t tids[N_THREADS];
    ThreadRes results[N_THREADS];
    memset(results, 0, sizeof(results));

    double t0 = now_ms();
    for (int i = 0; i < N_THREADS; i++) {
        results[i].tid = i;
        if (pthread_create(&tids[i], NULL, worker_main, &results[i]) != 0) {
            fprintf(stderr, "FATAL: pthread_create failed for thread %d\n", i);
            return 1;
        }
    }
    for (int i = 0; i < N_THREADS; i++) {
        pthread_join(tids[i], NULL);
    }
    double elapsed_ms = now_ms() - t0;

    int total_fails = 0;
    int bit_identical_ok = 1;
    u64 sum_x64_calls = 0;
    BrepX64CallStats agg_x64;
    memset(&agg_x64, 0, sizeof(agg_x64));
    u64 sum_merged = 0;
    int sum_t22_rej = 0, sum_t22_tot = 0;

    for (int t = 0; t < N_THREADS; t++) {
        total_fails += results[t].fail_count;
        sum_x64_calls += results[t].total_x64_calls;
        brep_x64_stats_merge(&agg_x64, &results[t].x64_stats);
        sum_merged += results[t].total_merged;
        sum_t22_rej += results[t].t22_rejected;
        sum_t22_tot += results[t].t22_total;

        for (int r = 0; r < N_ROUNDS; r++) {
            for (int c = 0; c < N_POS_CASES; c++) {
                const CaseSnap *ref = &results[0].snaps[0][c];
                const CaseSnap *cur = &results[t].snaps[r][c];
                if (cur->n_faces != ref->n_faces ||
                    cur->n_sheets != ref->n_sheets ||
                    cur->n_tris != ref->n_tris ||
                    cur->vol_bits != ref->vol_bits ||
                    cur->cert_rc != BREP_OK) {
                    bit_identical_ok = 0;
                    fprintf(stderr,
                            "DETERMINISM MISMATCH: thread=%d round=%d case=%s "
                            "(got F=%u S=%u T=%u vol=%.6f rc=%llu vs ref F=%u S=%u T=%u vol=%.6f)\n",
                            t, r, case_names[c],
                            cur->n_faces, cur->n_sheets, cur->n_tris, cur->vol, (unsigned long long)cur->cert_rc,
                            ref->n_faces, ref->n_sheets, ref->n_tris, ref->vol);
                }
            }
        }
    }

    printf("=========================================================================================\n");
    printf(" T25 Multi-Threaded Stress Test (%d threads x %d rounds x [%d pos + 4 T22 neg])\n",
           N_THREADS, N_ROUNDS, N_POS_CASES);
    printf("=========================================================================================\n");
    for (int c = 0; c < N_POS_CASES; c++) {
        const CaseSnap *ref = &results[0].snaps[0][c];
        printf("  %-32s | F=%3u S=%u Tris=%4u | Vol=%10.2f | x64_calls/run=%2llu | BIT-IDENTICAL: %s\n",
               case_names[c], ref->n_faces, ref->n_sheets, ref->n_tris, ref->vol,
               (unsigned long long)ref->x64_calls, bit_identical_ok ? "YES" : "NO");
    }
    printf("-----------------------------------------------------------------------------------------\n");
    printf("  Wall time (%d threads):   %.1f ms\n", N_THREADS, elapsed_ms);
    char x64_buf[512];
    brep_x64_stats_snprint(&agg_x64, x64_buf, sizeof(x64_buf));
    printf("  Live verified x86-64:    %llu total calls across all %d threads (100%% active)\n",
           (unsigned long long)sum_x64_calls, N_THREADS);
    printf("  x86-64 coverage (T25):   %s\n", x64_buf);
    printf("  Coplanar faces merged:   %llu total\n", (unsigned long long)sum_merged);
    printf("  Adversarial T22a-d:      %d / %d REJECTED\n", sum_t22_rej, sum_t22_tot);
    printf("  Determinism (8 threads): %s (exact F, S, Tris, IEEE-754 vol bits)\n",
           bit_identical_ok ? "BIT-IDENTICAL PASS" : "MISMATCH FAIL");
    printf("=========================================================================================\n");

    return (total_fails == 0 && bit_identical_ok && sum_t22_rej == sum_t22_tot) ? 0 : 1;
}
