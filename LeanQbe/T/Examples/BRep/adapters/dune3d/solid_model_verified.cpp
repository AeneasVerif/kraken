#include "solid_model_verified.hpp"

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <unordered_map>

namespace dune3d {

static uint32_t nf_deg(BrepNfKind k) {
    if (k == BREP_NF_Q) return 1;
    if (k == BREP_NF_SQRT2 || k == BREP_NF_SQRT3) return 2;
    return 4;
}

SolidModelVerified::SolidModelVerified() = default;

SolidModelVerified::~SolidModelVerified() {
    if (m_has_shell) brep_shell_free(&m_shell);
    if (m_has_acc) brep_shell_free(&m_shell_acc);
}

static void copy_shell_identity(BrepShell *dst, const BrepShell *src) {
    BrepNfElem rot[3][3] = {};
    uint32_t deg = nf_deg(src->nf.kind);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) {
            nfe_init(&rot[r][c], deg);
            nfe_set_i64(&rot[r][c], deg, (r == c) ? 1 : 0, 1);
        }
    BrepVec3Nf tr{};
    nfe_init(&tr.x, deg); nfe_init(&tr.y, deg); nfe_init(&tr.z, deg);
    nfe_set_i64(&tr.x, deg, 0, 1);
    nfe_set_i64(&tr.y, deg, 0, 1);
    nfe_set_i64(&tr.z, deg, 0, 1);
    brep_shell_transform_nf(dst, src, src->nf.kind, rot, &tr);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_clear(&rot[r][c]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_box(
    double x0, double y0, double z0, double x1, double y1, double z1,
    BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    brep_shell_init(&mod->m_shell, BREP_NF_Q);
    brep_make_box_f64_exact(&mod->m_shell, x0, y0, z0, x1, y1, z1);
    mod->m_has_shell = true;
    if (nf != BREP_NF_Q) {
        BrepNfElem rot[3][3] = {};
        uint32_t deg = nf_deg(nf);
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++) {
                nfe_init(&rot[r][c], deg);
                nfe_set_i64(&rot[r][c], deg, (r == c) ? 1 : 0, 1);
            }
        BrepVec3Nf tr{};
        nfe_init(&tr.x, deg); nfe_init(&tr.y, deg); nfe_init(&tr.z, deg);
        nfe_set_i64(&tr.x, deg, 0, 1);
        nfe_set_i64(&tr.y, deg, 0, 1);
        nfe_set_i64(&tr.z, deg, 0, 1);
        brep_shell_init(&mod->m_shell_acc, nf);
        brep_shell_transform_nf(&mod->m_shell_acc, &mod->m_shell, nf, rot, &tr);
        mod->m_has_acc = true;
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++)
                nfe_clear(&rot[r][c]);
        nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    } else {
        brep_shell_init(&mod->m_shell_acc, BREP_NF_Q);
        copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
        mod->m_has_acc = true;
    }
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_rotated_box(
    double cx, double cy, double z0, double z1, double half_w,
    int angle_deg, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepShell base{};
    brep_shell_init(&base, BREP_NF_Q);
    brep_make_box_f64_exact(&base, -half_w, -half_w, z0, half_w, half_w, z1);

    uint32_t deg = nf_deg(nf);
    BrepNfElem ca{}, sa{};
    brep_exact_angle_trig(nf, angle_deg / 15, &ca, &sa);

    BrepNfElem rot[3][3] = {};
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) {
            nfe_init(&rot[r][c], deg);
            nfe_set_i64(&rot[r][c], deg, 0, 1);
        }
    nfe_copy(&rot[0][0], &ca);
    nfe_neg(&rot[0][1], &sa);
    nfe_copy(&rot[1][0], &sa);
    nfe_copy(&rot[1][1], &ca);
    nfe_set_i64(&rot[2][2], deg, 1, 1);

    BrepBigRat rcx{}, rcy{};
    br_set_double_exact(&rcx, cx);
    br_set_double_exact(&rcy, cy);
    BrepVec3Nf tr{};
    nfe_set_rat(&tr.x, deg, &rcx);
    nfe_set_rat(&tr.y, deg, &rcy);
    nfe_set_i64(&tr.z, deg, 0, 1);

    brep_shell_init(&mod->m_shell, nf);
    brep_shell_transform_nf(&mod->m_shell, &base, nf, rot, &tr);
    mod->m_has_shell = true;

    brep_shell_init(&mod->m_shell_acc, nf);
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&base);
    nfe_clear(&ca); nfe_clear(&sa);
    br_clear(&rcx); br_clear(&rcy);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_clear(&rot[r][c]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_cylinder(
    double cx, double cy, double z0, double z1, double r,
    int axis, double tilt_rad, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    uint32_t deg = nf_deg(nf);
    BrepBigRat rcx{}, rcy{}, rz0{}, rz1{}, rr{};
    br_set_double_exact(&rcx, cx);
    br_set_double_exact(&rcy, cy);
    br_set_double_exact(&rz0, z0);
    br_set_double_exact(&rz1, z1);
    br_set_double_exact(&rr, r);

    BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{}, c1{}, s0{};
    nfe_set_rat(&ncx, deg, &rcx);
    nfe_set_rat(&ncy, deg, &rcy);
    nfe_set_rat(&nz0, deg, &rz0);
    nfe_set_rat(&nz1, deg, &rz1);
    nfe_set_rat(&nr, deg, &rr);
    nfe_set_i64(&c1, deg, 1, 1);
    nfe_set_i64(&s0, deg, 0, 1);

    BrepShell cyl{};
    brep_shell_init(&cyl, nf);
    brep_make_cyl_z_nf(&cyl, nf, ncx, ncy, nz0, nz1, nr, c1, s0);

    if (axis == 2 && tilt_rad == 0.0) {
        brep_shell_init(&mod->m_shell, nf);
        copy_shell_identity(&mod->m_shell, &cyl);
    } else {
        BrepNfElem rot[3][3] = {};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], deg);
                nfe_set_i64(&rot[a][b], deg, 0, 1);
            }
        if (axis == 0) {
            /* Rotate Z -> X (Ry(+90)): x' = z, y' = y, z' = -x */
            nfe_set_i64(&rot[0][2], deg, 1, 1);
            nfe_set_i64(&rot[1][1], deg, 1, 1);
            nfe_set_i64(&rot[2][0], deg, -1, 1);
        } else {
            /* Exact Cayley rational tilt around X by tan(tilt/2) */
            BrepBigRat t{};
            br_set_double_exact(&t, std::tan(tilt_rad * 0.5));
            BrepNfElem ct{}, st{};
            brep_cayley_angle_trig(nf, &t, &ct, &st);
            nfe_set_i64(&rot[0][0], deg, 1, 1);
            nfe_copy(&rot[1][1], &ct);
            nfe_neg(&rot[1][2], &st);
            nfe_copy(&rot[2][1], &st);
            nfe_copy(&rot[2][2], &ct);
            br_clear(&t); nfe_clear(&ct); nfe_clear(&st);
        }
        BrepVec3Nf tr{};
        nfe_set_i64(&tr.x, deg, 0, 1);
        nfe_set_i64(&tr.y, deg, 0, 1);
        nfe_set_i64(&tr.z, deg, 0, 1);
        brep_shell_init(&mod->m_shell, nf);
        brep_shell_transform_nf(&mod->m_shell, &cyl, nf, rot, &tr);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    }
    mod->m_has_shell = true;
    brep_shell_init(&mod->m_shell_acc, nf);
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&cyl);
    br_clear(&rcx); br_clear(&rcy); br_clear(&rz0); br_clear(&rz1); br_clear(&rr);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&nz0); nfe_clear(&nz1); nfe_clear(&nr);
    nfe_clear(&c1); nfe_clear(&s0);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_sphere(
    double cx, double cy, double cz, double r, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    uint32_t deg = nf_deg(nf);
    BrepBigRat rcx{}, rcy{}, rcz{}, rr{};
    br_set_double_exact(&rcx, cx);
    br_set_double_exact(&rcy, cy);
    br_set_double_exact(&rcz, cz);
    br_set_double_exact(&rr, r);
    BrepNfElem ncx{}, ncy{}, ncz{}, nr{};
    nfe_set_rat(&ncx, deg, &rcx);
    nfe_set_rat(&ncy, deg, &rcy);
    nfe_set_rat(&ncz, deg, &rcz);
    nfe_set_rat(&nr, deg, &rr);

    brep_shell_init(&mod->m_shell, nf);
    brep_make_sphere_nf(&mod->m_shell, nf, ncx, ncy, ncz, nr);
    mod->m_has_shell = true;
    brep_shell_init(&mod->m_shell_acc, nf);
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    br_clear(&rcx); br_clear(&rcy); br_clear(&rcz); br_clear(&rr);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&ncz); nfe_clear(&nr);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_torus(
    double cx, double cy, double cz, double R_maj, double r_min, BrepNfKind nf)
{
    auto mod = std::make_shared<SolidModelVerified>();
    uint32_t deg = nf_deg(nf);
    BrepBigRat rR{}, rr{}, rcx{}, rcy{}, rcz{};
    br_set_double_exact(&rR, R_maj);
    br_set_double_exact(&rr, r_min);
    br_set_double_exact(&rcx, cx);
    br_set_double_exact(&rcy, cy);
    br_set_double_exact(&rcz, cz);
    BrepNfElem nR{}, nr{};
    nfe_set_rat(&nR, deg, &rR);
    nfe_set_rat(&nr, deg, &rr);

    BrepShell tor{};
    brep_shell_init(&tor, nf);
    brep_make_torus_nf(&tor, nf, nR, nr);

    BrepNfElem rot[3][3] = {};
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++) {
            nfe_init(&rot[a][b], deg);
            nfe_set_i64(&rot[a][b], deg, (a == b) ? 1 : 0, 1);
        }
    BrepVec3Nf tr{};
    nfe_set_rat(&tr.x, deg, &rcx);
    nfe_set_rat(&tr.y, deg, &rcy);
    nfe_set_rat(&tr.z, deg, &rcz);

    brep_shell_init(&mod->m_shell, nf);
    brep_shell_transform_nf(&mod->m_shell, &tor, nf, rot, &tr);
    mod->m_has_shell = true;
    brep_shell_init(&mod->m_shell_acc, nf);
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&tor);
    br_clear(&rR); br_clear(&rr); br_clear(&rcx); br_clear(&rcy); br_clear(&rcz);
    nfe_clear(&nR); nfe_clear(&nr);
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            nfe_clear(&rot[a][b]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_cylinder(
    double cx, double cy, double z0, double z1, double r,
    int axis, BrepNfKind nf)
{
    /* Exact lathe/revolve of a rectangular profile around axis (0=X, 2=Z) */
    return create_extrude_cylinder(cx, cy, z0, z1, r, axis, 0.0, nf);
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_disjoint_grid(
    int nx, int ny, double pitch, double size)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepShell acc{};
    bool has = false;
    for (int ix = 0; ix < nx; ix++) {
        for (int iy = 0; iy < ny; iy++) {
            BrepShell box{};
            brep_shell_init(&box, BREP_NF_Q);
            double x0 = ix * pitch;
            double y0 = iy * pitch;
            brep_make_box_f64_exact(&box, x0, y0, 0.0, x0 + size, y0 + size, size);
            if (!has) {
                acc = box;
                has = true;
            } else {
                BrepShell merged{};
                brep_shell_init(&merged, BREP_NF_Q);
                brep_shell_assemble(&merged, &acc, &box);
                brep_shell_free(&acc);
                brep_shell_free(&box);
                acc = merged;
            }
        }
    }
    mod->m_shell = acc;
    mod->m_has_shell = true;
    brep_shell_init(&mod->m_shell_acc, BREP_NF_Q);
    copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_boolean(
    SolidOp op,
    const SolidModelVerified &arg,
    const SolidModelVerified &tool,
    BrepCtx &ctx)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepNfKind nf = nf_join_kind(arg.m_shell_acc.nf.kind, tool.m_shell_acc.nf.kind);
    brep_shell_init(&mod->m_shell_acc, nf);
    mod->m_has_acc = true;

    BrepBoolWitness wit{};
    brep_witness_init(&wit);

    u64 op_code = (op == SolidOp::UNION) ? BREP_OP_UNION
                : (op == SolidOp::INTERSECTION) ? BREP_OP_INTERSECTION
                : BREP_OP_DIFFERENCE;

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit,
                               &arg.m_shell_acc, &tool.m_shell_acc, op_code);
    auto t1 = std::chrono::steady_clock::now();

    BrepCertReport rep{};
    auto tc0 = std::chrono::steady_clock::now();
    u64 crc = (rc == BREP_OK)
        ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc,
                          &arg.m_shell_acc, &tool.m_shell_acc)
        : BREP_ERR_CERT_FAIL;
    auto tc1 = std::chrono::steady_clock::now();

    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    mod->m_stats.cert_rc = (int)crc;
    mod->m_stats.wit_kind = (int)wit.kind;
    mod->m_stats.n_faces = mod->m_shell_acc.n_faces;
    mod->m_stats.n_sheets = mod->m_shell_acc.n_sheets;

    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK) {
        return nullptr;
    }
    mod->triangulate_and_find_edges(ctx);
    return mod;
}

/* Exact quantized vertex key for topological watertightness verification on dune3d::face::Faces */
struct QVertKey {
    int64_t x, y, z;
    bool operator==(const QVertKey &o) const { return x == o.x && y == o.y && z == o.z; }
};
struct QVertHash {
    size_t operator()(const QVertKey &k) const {
        return ((size_t)k.x * 73856093ULL) ^ ((size_t)k.y * 19349663ULL) ^ ((size_t)k.z * 83492791ULL);
    }
};
struct DirEdgeKey {
    uint64_t a, b;
    bool operator==(const DirEdgeKey &o) const { return a == o.a && b == o.b; }
};
struct DirEdgeHash {
    size_t operator()(const DirEdgeKey &k) const {
        return (size_t)(k.a * 2654435761ULL ^ (k.b + 0x9e3779b97f4a7c15ULL));
    }
};

void SolidModelVerified::triangulate_and_find_edges(BrepCtx &ctx) {
    m_faces.clear();
    m_edges.clear();

    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    brep_export_mesh(&ctx, &mesh, &m_shell_acc, 8, 0);

    /* LIVE kernel-verified x86-64 watertightness certification on every exported STL mesh! */
    u64 wt_rc = brep_x64_verify_mesh_out_watertight(&ctx, &mesh);
    m_stats.x64_watertight_ok = (wt_rc == BREP_OK);

    m_stats.volume = brep_mesh_signed_volume(&mesh);
    m_stats.n_tris = mesh.n_tris;

    /* Group mesh triangles by face_id into Dune 3D `dune3d::face::Faces` */
    std::unordered_map<uint32_t, size_t> face_slot;
    std::unordered_map<QVertKey, uint64_t, QVertHash> vmap;
    std::unordered_map<DirEdgeKey, int, DirEdgeHash> edge_cnt;
    uint64_t next_vid = 0;

    auto get_vid = [&](double x, double y, double z) -> uint64_t {
        QVertKey k{(int64_t)std::llround(x * 1e7),
                   (int64_t)std::llround(y * 1e7),
                   (int64_t)std::llround(z * 1e7)};
        auto it = vmap.find(k);
        if (it != vmap.end()) return it->second;
        uint64_t id = next_vid++;
        vmap.emplace(k, id);
        return id;
    };

    for (uint32_t t = 0; t < mesh.n_tris; t++) {
        const BrepTri &tr = mesh.tris[t];
        uint32_t fid = tr.face_id;
        auto it = face_slot.find(fid);
        size_t idx = 0;
        if (it == face_slot.end()) {
            idx = m_faces.size();
            face_slot.emplace(fid, idx);
            face::Face f;
            f.color = face::Color(0.75, 0.78, 0.82);
            m_faces.push_back(std::move(f));
        } else {
            idx = it->second;
        }
        auto &df = m_faces[idx];
        const double *p0 = tr.a;
        const double *p1 = tr.b;
        const double *p2 = tr.c;
        double nx = tr.n[0], ny = tr.n[1], nz = tr.n[2];

        size_t base = df.vertices.size();
        df.vertices.emplace_back((float)p0[0], (float)p0[1], (float)p0[2]);
        df.vertices.emplace_back((float)p1[0], (float)p1[1], (float)p1[2]);
        df.vertices.emplace_back((float)p2[0], (float)p2[1], (float)p2[2]);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.triangle_indices.emplace_back(base, base + 1, base + 2);

        uint64_t a = get_vid(p0[0], p0[1], p0[2]);
        uint64_t b = get_vid(p1[0], p1[1], p1[2]);
        uint64_t c = get_vid(p2[0], p2[1], p2[2]);
        if (a != b && b != c && c != a) {
            edge_cnt[{a, b}]++;
            edge_cnt[{b, c}]++;
            edge_cnt[{c, a}]++;
        }
    }

    int naked = 0;
    for (const auto &kv : edge_cnt) {
        DirEdgeKey rev{kv.first.b, kv.first.a};
        auto it = edge_cnt.find(rev);
        if (it == edge_cnt.end() || it->second != kv.second) {
            naked++;
        }
    }
    m_stats.naked_edges = naked;

    /* Extract Dune 3D `m_edges` directly from exact canonical `BrepGeomCurve` polylines! */
    unsigned int eid = 0;
    for (uint32_t gc = 0; gc < m_shell_acc.n_gcurves; gc++) {
        const auto &c = m_shell_acc.gcurves[gc];
        if (c.is_pole || c.n_pts < 2) continue;
        std::vector<DVec3> poly;
        poly.reserve(c.n_pts);
        for (uint32_t p = 0; p < c.n_pts; p++) {
            poly.push_back({c.pts_xyz[3*p], c.pts_xyz[3*p+1], c.pts_xyz[3*p+2]});
        }
        m_edges.emplace(eid++, std::move(poly));
    }
    m_stats.n_edges = (uint32_t)m_edges.size();

    brep_mesh_free(&mesh);
}

void SolidModelVerified::export_stl(const std::filesystem::path &path) const {
    std::ofstream out(path, std::ios::binary);
    char header[80] = "SolidModelVerified - Exact Algebraic B-Rep Kernel (Dune3D)";
    out.write(header, 80);
    uint32_t total_tris = 0;
    for (const auto &f : m_faces) total_tris += (uint32_t)f.triangle_indices.size();
    out.write(reinterpret_cast<const char *>(&total_tris), 4);
    uint16_t attr = 0;
    for (const auto &f : m_faces) {
        for (const auto &tri : f.triangle_indices) {
            auto [i0, i1, i2] = tri;
            float rec[12] = {
                f.normals[i0].x, f.normals[i0].y, f.normals[i0].z,
                f.vertices[i0].x, f.vertices[i0].y, f.vertices[i0].z,
                f.vertices[i1].x, f.vertices[i1].y, f.vertices[i1].z,
                f.vertices[i2].x, f.vertices[i2].y, f.vertices[i2].z,
            };
            out.write(reinterpret_cast<const char *>(rec), 48);
            out.write(reinterpret_cast<const char *>(&attr), 2);
        }
    }
}

} // namespace dune3d
