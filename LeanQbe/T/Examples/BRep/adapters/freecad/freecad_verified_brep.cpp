#include "freecad_verified_brep.hpp"

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <sstream>

namespace freecad_verified {

static const char *surf_tag(uint32_t kind) {
    switch (kind) {
        case BREP_SURF_PLANE:  return "PL";
        case BREP_SURF_CYLINDER: return "CY";
        case BREP_SURF_SPHERE: return "SP";
        case BREP_SURF_TORUS:  return "TO";
        default:               return "SF";
    }
}

std::string BrepTopoName::to_element_name() const {
    std::ostringstream os;
    os << "Face;F" << creator_feature;
    if (tool_feature != 0) os << "xT" << tool_feature;
    os << ":" << surf_tag(surf_kind) << ":" << origin_face
       << (orient >= 0 ? "+" : "-") << "#" << cell_rank;
    return os.str();
}

bool BrepTopoName::operator==(const BrepTopoName &o) const {
    return creator_feature == o.creator_feature &&
           tool_feature == o.tool_feature &&
           surf_kind == o.surf_kind &&
           origin_face == o.origin_face &&
           cell_rank == o.cell_rank &&
           orient == o.orient;
}

bool BrepTopoName::operator<(const BrepTopoName &o) const {
    if (creator_feature != o.creator_feature) return creator_feature < o.creator_feature;
    if (tool_feature != o.tool_feature) return tool_feature < o.tool_feature;
    if (surf_kind != o.surf_kind) return surf_kind < o.surf_kind;
    if (origin_face != o.origin_face) return origin_face < o.origin_face;
    if (orient != o.orient) return orient < o.orient;
    return cell_rank < o.cell_rank;
}

VerifiedTopoShape::~VerifiedTopoShape() {
    if (valid) brep_shell_free(&shell);
}

static void build_x64_toponame_tables(VerifiedTopoShape &s, BrepCtx *ctx) {
    s.x64_shell_names.clear();
    s.x64_shell_names.reserve(s.face_names.size());
    for (uint32_t i = 0; i < (uint32_t)s.face_names.size(); i++) {
        const auto &fn = s.face_names[i];
        BrepX64TopoName e = {
            fn.creator_feature, fn.tool_feature, fn.surf_kind, fn.origin_face,
            fn.cell_rank, (fn.orient > 0) ? 1u : 0u, 0u /* FACE */, i
        };
        s.x64_shell_names.push_back(e);
    }
    s.x64_sorted_map = s.x64_shell_names;
    std::sort(s.x64_sorted_map.begin(), s.x64_sorted_map.end(),
              [ctx](const BrepX64TopoName &a, const BrepX64TopoName &b) {
                  return brep_x64_toponame_cmp(ctx, &a, &b) == 0ULL;
              });
    s.last_sorted_rc = (int)brep_x64_toponame_map_check_sorted(
        ctx, s.x64_sorted_map.data(), (u64)s.x64_sorted_map.size());
}

static void populate_primitive_names(VerifiedTopoShape &s, uint32_t fid) {
    s.feature_id = fid;
    s.face_names.clear();
    s.element_map.clear();
    for (uint32_t i = 0; i < s.shell.n_faces; i++) {
        const BrepFace &f = s.shell.faces[i];
        BrepTopoName tn{};
        tn.creator_feature = fid;
        tn.tool_feature = 0;
        tn.surf_kind = (f.surf_id < s.shell.n_surfs) ? (uint32_t)s.shell.surfs[f.surf_id].kind : 0;
        tn.origin_face = i;
        tn.cell_rank = 0;
        tn.orient = f.orient;
        s.face_names.push_back(tn);
        s.element_map[tn.to_element_name()] = i;
    }
    build_x64_toponame_tables(s, nullptr);
    s.last_lineage_rc = BREP_OK;
}

static double compute_vol(BrepCtx &ctx, const BrepShell &sh) {
    BrepMeshOut m{};
    brep_mesh_init(&m);
    brep_export_mesh(&ctx, &m, &sh, 6, 0);
    double v = brep_mesh_signed_volume(&m);
    brep_mesh_free(&m);
    return v;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::make_box(
    uint32_t feature_id, double x0, double y0, double z0,
    double x1, double y1, double z1)
{
    auto s = std::make_shared<VerifiedTopoShape>();
    brep_shell_init(&s->shell, BREP_NF_Q);
    brep_make_box_f64_exact(&s->shell, x0, y0, z0, x1, y1, z1);
    s->valid = true;
    populate_primitive_names(*s, feature_id);
    return s;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::make_box_rat(
    uint32_t feature_id,
    i64 x0n, i64 x0d, i64 y0n, i64 y0d, i64 z0n, i64 z0d,
    i64 x1n, i64 x1d, i64 y1n, i64 y1d, i64 z1n, i64 z1d)
{
    auto s = std::make_shared<VerifiedTopoShape>();
    BrepBigRat rx0{}, ry0{}, rz0{}, rx1{}, ry1{}, rz1{};
    br_init(&rx0); br_init(&ry0); br_init(&rz0);
    br_init(&rx1); br_init(&ry1); br_init(&rz1);
    br_set_i64(&rx0, x0n, x0d); br_set_i64(&ry0, y0n, y0d); br_set_i64(&rz0, z0n, z0d);
    br_set_i64(&rx1, x1n, x1d); br_set_i64(&ry1, y1n, y1d); br_set_i64(&rz1, z1n, z1d);
    brep_make_box_rat(&s->shell, rx0, ry0, rz0, rx1, ry1, rz1);
    br_clear(&rx0); br_clear(&ry0); br_clear(&rz0);
    br_clear(&rx1); br_clear(&ry1); br_clear(&rz1);
    s->valid = true;
    populate_primitive_names(*s, feature_id);
    return s;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::make_extruded_poly(
    uint32_t feature_id, const i64 *xs, const i64 *ys, u32 n_verts, i64 z0, i64 z1)
{
    auto s = std::make_shared<VerifiedTopoShape>();
    brep_make_extruded_poly_z_i64(&s->shell, xs, ys, n_verts, z0, z1);
    s->valid = true;
    populate_primitive_names(*s, feature_id);
    return s;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::make_assembled(
    uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b)
{
    auto s = std::make_shared<VerifiedTopoShape>();
    brep_shell_assemble(&s->shell, &a.shell, &b.shell);
    s->valid = true;
    populate_primitive_names(*s, feature_id);
    return s;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::transform_z(
    uint32_t feature_id, const VerifiedTopoShape &in, BrepNfKind dst_nf, i32 deg_mul_15)
{
    auto s = std::make_shared<VerifiedTopoShape>();
    u32 d = (dst_nf == BREP_NF_Q) ? 1u : ((dst_nf == BREP_NF_SQRT2 || dst_nf == BREP_NF_SQRT3) ? 2u : 4u);
    BrepNfElem rot[3][3] = {}, ca{}, sa{}, nsa{};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, d); nfe_init(&sa, d); nfe_init(&nsa, d);
    brep_exact_angle_trig(dst_nf, deg_mul_15, &ca, &sa);
    nfe_neg(&nsa, &sa);
    nfe_copy(&rot[0][0], &ca); nfe_copy(&rot[0][1], &nsa);
    nfe_copy(&rot[1][0], &sa); nfe_copy(&rot[1][1], &ca);
    BrepVec3Nf tr{};
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    brep_shell_transform_nf(&s->shell, &in.shell, dst_nf, rot, &tr);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    s->valid = true;
    populate_primitive_names(*s, feature_id);
    return s;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::make_cylinder(
    uint32_t feature_id, double cx, double cy, double z0, double z1, double r)
{
    auto s = std::make_shared<VerifiedTopoShape>();
    BrepBigRat rcx{}, rcy{}, rz0{}, rz1{}, rr{};
    br_set_double_exact(&rcx, cx);
    br_set_double_exact(&rcy, cy);
    br_set_double_exact(&rz0, z0);
    br_set_double_exact(&rz1, z1);
    br_set_double_exact(&rr, r);
    BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{}, c1{}, s0{};
    nfe_set_rat(&ncx, 1, &rcx); nfe_set_rat(&ncy, 1, &rcy);
    nfe_set_rat(&nz0, 1, &rz0); nfe_set_rat(&nz1, 1, &rz1);
    nfe_set_rat(&nr, 1, &rr);
    nfe_set_i64(&c1, 1, 1, 1); nfe_set_i64(&s0, 1, 0, 1);
    brep_shell_init(&s->shell, BREP_NF_Q);
    brep_make_cyl_z_nf(&s->shell, BREP_NF_Q, ncx, ncy, nz0, nz1, nr, c1, s0);
    s->valid = true;
    populate_primitive_names(*s, feature_id);
    br_clear(&rcx); br_clear(&rcy); br_clear(&rz0); br_clear(&rz1); br_clear(&rr);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&nz0); nfe_clear(&nz1); nfe_clear(&nr);
    nfe_clear(&c1); nfe_clear(&s0);
    return s;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::make_sphere(
    uint32_t feature_id, double cx, double cy, double cz, double r)
{
    auto s = std::make_shared<VerifiedTopoShape>();
    BrepBigRat rcx{}, rcy{}, rcz{}, rr{};
    br_set_double_exact(&rcx, cx); br_set_double_exact(&rcy, cy);
    br_set_double_exact(&rcz, cz); br_set_double_exact(&rr, r);
    BrepNfElem ncx{}, ncy{}, ncz{}, nr{};
    nfe_set_rat(&ncx, 1, &rcx); nfe_set_rat(&ncy, 1, &rcy);
    nfe_set_rat(&ncz, 1, &rcz); nfe_set_rat(&nr, 1, &rr);
    brep_shell_init(&s->shell, BREP_NF_Q);
    brep_make_sphere_nf(&s->shell, BREP_NF_Q, ncx, ncy, ncz, nr);
    s->valid = true;
    populate_primitive_names(*s, feature_id);
    br_clear(&rcx); br_clear(&rcy); br_clear(&rcz); br_clear(&rr);
    nfe_clear(&ncx); nfe_clear(&ncy); nfe_clear(&ncz); nfe_clear(&nr);
    return s;
}

static std::shared_ptr<VerifiedTopoShape> exec_bool(
    uint32_t feature_id, u64 op_code,
    const VerifiedTopoShape &a, const VerifiedTopoShape &b, BrepCtx &ctx)
{
    auto out = std::make_shared<VerifiedTopoShape>();
    BrepNfKind nf = nf_join_kind(a.shell.nf.kind, b.shell.nf.kind);
    brep_shell_init(&out->shell, nf);
    out->valid = true;
    out->feature_id = feature_id;

    BrepBoolWitness wit{};
    brep_witness_init(&wit);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &out->shell, &wit, &a.shell, &b.shell, op_code);
    auto t1 = std::chrono::steady_clock::now();

    BrepCertReport rep{};
    auto tc0 = std::chrono::steady_clock::now();
    u64 crc = (rc == BREP_OK)
        ? brep_cert_check(&ctx, &rep, &wit, &out->shell, &a.shell, &b.shell)
        : BREP_ERR_CERT_FAIL;
    auto tc1 = std::chrono::steady_clock::now();

    out->last_bool_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    out->last_cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    out->last_cert_rc = (int)crc;
    brep_witness_free(&wit);

    if (rc != BREP_OK || crc != BREP_OK) {
        return nullptr;
    }

    /*
     * Stage 3 TNP: Deterministic Algebraic ElementMap Propagation!
     * Inherit exact creator provenance from `a.face_names` / `b.face_names` via
     * `(origin_shell, origin_face)` and rank split sub-faces by their exact
     * rational witness coordinates `(wit_u, wit_v)` — completely invariant to
     * unrelated edits elsewhere in the model!
     */
    struct Key {
        uint32_t creator, tool, skind, oface;
        int32_t orient;
        bool operator<(const Key &o) const {
            if (creator != o.creator) return creator < o.creator;
            if (tool != o.tool) return tool < o.tool;
            if (skind != o.skind) return skind < o.skind;
            if (oface != o.oface) return oface < o.oface;
            return orient < o.orient;
        }
    };
    std::map<Key, std::vector<uint32_t>> groups;
    out->face_names.resize(out->shell.n_faces);

    for (uint32_t i = 0; i < out->shell.n_faces; i++) {
        const BrepFace &f = out->shell.faces[i];
        BrepTopoName base{};
        if (f.origin_shell == 0 && f.origin_face < a.face_names.size()) {
            base = a.face_names[f.origin_face];
        } else if (f.origin_shell == 1 && f.origin_face < b.face_names.size()) {
            base = b.face_names[f.origin_face];
            base.tool_feature = feature_id;
        } else {
            base.creator_feature = feature_id;
            base.origin_face = f.origin_face;
        }
        base.surf_kind = (f.surf_id < out->shell.n_surfs)
            ? (uint32_t)out->shell.surfs[f.surf_id].kind : base.surf_kind;
        base.orient = f.orient;
        Key k{base.creator_feature, base.tool_feature, base.surf_kind, base.origin_face, base.orient};
        groups[k].push_back(i);
        out->face_names[i] = base;
    }

    for (auto &[k, idxs] : groups) {
        std::sort(idxs.begin(), idxs.end(), [&](uint32_t ia, uint32_t ib) {
            int cu = br_cmp(&out->shell.faces[ia].wit_u, &out->shell.faces[ib].wit_u);
            if (cu != 0) return cu < 0;
            return br_cmp(&out->shell.faces[ia].wit_v, &out->shell.faces[ib].wit_v) < 0;
        });
        for (uint32_t r = 0; r < (uint32_t)idxs.size(); r++) {
            uint32_t fi = idxs[r];
            out->face_names[fi].cell_rank = r;
            out->element_map[out->face_names[fi].to_element_name()] = fi;
        }
    }

    /* Build shell-indexed + TopoKey-sorted ElementMap and certify BOTH sortedness AND
     * exact parent->child Boolean lineage LIVE via kernel-verified x86-64 TopoName! */
    build_x64_toponame_tables(*out, &ctx);
    std::vector<BrepX64FaceMapEntry> lin_fmap;
    lin_fmap.reserve(out->shell.n_faces);
    for (uint32_t i = 0; i < out->shell.n_faces; i++) {
        const BrepFace &f = out->shell.faces[i];
        uint32_t sh_tag = (f.origin_shell <= 1u) ? f.origin_shell : 0u;
        uint32_t of = f.origin_face;
        uint32_t par_ori = 1u;
        if (sh_tag == 0u && of < a.x64_shell_names.size()) par_ori = a.x64_shell_names[of].orient_bit;
        else if (sh_tag == 1u && of < b.x64_shell_names.size()) par_ori = b.x64_shell_names[of].orient_bit;
        uint32_t ch_ori = out->x64_shell_names[i].orient_bit;
        uint32_t flip = (par_ori != ch_ori) ? 1u : 0u;
        BrepX64FaceMapEntry fe = { sh_tag, of, 0u, 1u, i, flip, 1u, 1u };
        lin_fmap.push_back(fe);
    }
    if (!lin_fmap.empty()) {
        BrepX64TopoLineageView lview = {
            a.x64_shell_names.data(), b.x64_shell_names.data(), out->x64_shell_names.data(),
            (u64)a.x64_shell_names.size(), (u64)b.x64_shell_names.size(), (u64)out->x64_shell_names.size()
        };
        out->last_lineage_rc = (int)brep_x64_toponame_check_lineage(
            &ctx, &lview, lin_fmap.data(), (u64)lin_fmap.size(), (u64)feature_id);
    } else {
        out->last_lineage_rc = BREP_OK;
    }

    out->volume = compute_vol(ctx, out->shell);
    return out;
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::fuse(
    uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b, BrepCtx &ctx)
{
    return exec_bool(feature_id, BREP_OP_UNION, a, b, ctx);
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::common(
    uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b, BrepCtx &ctx)
{
    return exec_bool(feature_id, BREP_OP_INTERSECTION, a, b, ctx);
}

std::shared_ptr<VerifiedTopoShape> VerifiedTopoShape::cut(
    uint32_t feature_id, const VerifiedTopoShape &a, const VerifiedTopoShape &b, BrepCtx &ctx)
{
    return exec_bool(feature_id, BREP_OP_DIFFERENCE, a, b, ctx);
}

int32_t VerifiedTopoShape::resolve_element(const std::string &elem_name) const {
    auto it = element_map.find(elem_name);
    return (it != element_map.end()) ? (int32_t)it->second : -1;
}

int32_t VerifiedTopoShape::resolve_element_x64(const BrepX64TopoName &key, BrepCtx *ctx) const {
    if (x64_sorted_map.empty()) return -1;
    u64 idx = brep_x64_toponame_bsearch(ctx, x64_sorted_map.data(), (u64)x64_sorted_map.size(), &key);
    if (idx >= (u64)x64_sorted_map.size()) return -1;
    return (int32_t)x64_sorted_map[idx].entity_idx;
}

bool VerifiedTopoShape::export_step(const std::string &path, bool ap242, BrepCtx *ctx) const {
    if (!valid || path.empty()) return false;
    u64 flags = ap242 ? BREP_STEP_FLAG_AP242 : BREP_STEP_FLAG_AP214;
    return brep_export_step_verified_v2(ctx, &shell, path.c_str(), "FreeCAD_VerifiedBRep", flags) == BREP_OK;
}

bool VerifiedTopoShape::verify_step_file_x64(const std::string &path, BrepStepVerifyReport *rep,
                                             bool strict, BrepCtx *ctx) {
    if (path.empty()) return false;
    u64 sflags = strict ? BREP_STEPV_FLAG_STRICT : BREP_STEPV_FLAG_COMPAT;
    return brep_verify_step_file_x64(ctx, path.c_str(), sflags, rep) == BREP_OK;
}

} // namespace freecad_verified
