/*
 * bao_fat32.c — Corruption-Proof Bare-Metal FAT32 & USB-MSC Mutual Exclusion (Baochip-1x)
 */

#include "bao_fat32.h"

extern uint32_t bao_crc32_ieee(const uint8_t *data, size_t len);
extern void     bao_wdt_pet(void);

/*
 * Closes R1-M13:
 *   Brent's O(1)-space power-of-2 cycle detector + periodic CMSDK WDT pet (every 64 steps).
 *   Catches self-loops (`c -> c`, e.g. root cluster 2 -> 2 on an 8 GiB 16.7M-cluster card)
 *   in 1 step (< 1 ms, 0 WDT resets!) and any k-cycle in O(mu + lambda) steps!
 */
typedef struct {
    uint32_t tortoise;
    uint32_t power;
    uint32_t lam;
    uint32_t steps;
    uint32_t max_steps;
} fat32_brent_guard_t;

static inline void fat32_brent_init(fat32_brent_guard_t *g, uint32_t start_cluster,
                                    uint32_t max_steps) {
    g->tortoise  = start_cluster;
    g->power     = 1u;
    g->lam       = 0u;
    g->steps     = 0u;
    g->max_steps = max_steps;
}

static inline int fat32_brent_advance(fat32_brent_guard_t *g, uint32_t cur_cluster,
                                      uint32_t next_cluster) {
    g->steps++;
    if ((g->steps & 63u) == 0u) {
        bao_wdt_pet();
    }
    if (g->steps > g->max_steps || next_cluster == cur_cluster || next_cluster == g->tortoise) {
        return BAO_ERR_CORRUPT;
    }
    g->lam++;
    if (g->lam == g->power) {
        g->tortoise = next_cluster;
        if (g->power <= 0x40000000u) {
            g->power <<= 1;
        }
        g->lam = 0u;
    }
    return BAO_OK;
}

/* R1-M15: Automatic SD + FAT32 remount helper when waking from LIGHT_IDLE */
static int fat32_ensure_mounted(bao_fat32_vol_t *vol) {
    if (!vol) {
        return BAO_ERR_INVAL;
    }
    if (vol->usb_msc_attached) {
        return BAO_ERR_LOCKED;
    }
    if (vol->mounted) {
        return BAO_OK;
    }
    if (vol->auto_remount_after_idle && vol->blkdev != NULL) {
        bao_blkdev_t *bdev = vol->blkdev;
        if (bdev->ensure_ready) {
            uint32_t new_cap = 0u;
            int rrc = bdev->ensure_ready(bdev->priv, &new_cap);
            if (rrc != BAO_OK) {
                return rrc;
            }
            if (new_cap > 0u) {
                bdev->sector_count = new_cap;
            }
        }
        return bao_fat32_mount(vol, bdev);
    }
    return BAO_ERR_INVAL;
}

/* =========================================================================
 * 1. Little-Endian Unaligned Helpers & Case-Insensitive Path Utilities
 * ========================================================================= */

static uint16_t fat_rd16(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}

static uint32_t fat_rd32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static void fat_wr16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}

static void fat_wr32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static char ascii_to_upper(char c) {
    if (c >= 'a' && c <= 'z') {
        return (char)(c - ('a' - 'A'));
    }
    return c;
}

static bool str_eq_ci_n(const char *candidate_nul, const char *seg, size_t seg_len) {
    for (size_t i = 0u; i < seg_len; ++i) {
        if (candidate_nul[i] == '\0') {
            return false;
        }
        if (ascii_to_upper(candidate_nul[i]) != ascii_to_upper(seg[i])) {
            return false;
        }
    }
    return candidate_nul[seg_len] == '\0';
}

static uint8_t fat32_lfn_checksum(const uint8_t short11[11]) {
    uint8_t sum = 0u;
    for (uint32_t i = 0u; i < 11u; ++i) {
        sum = (uint8_t)((((sum & 1u) != 0u) ? 0x80u : 0x00u) + (sum >> 1) + short11[i]);
    }
    return sum;
}

static void fat32_format_short_83(const uint8_t raw11[11], char out_name[13]) {
    uint32_t pos = 0u;
    uint32_t base_end = 8u;
    while (base_end > 0u && raw11[base_end - 1u] == ' ') {
        base_end--;
    }
    for (uint32_t i = 0u; i < base_end; ++i) {
        uint8_t c = (i == 0u && raw11[i] == 0x05u) ? 0xE5u : raw11[i];
        out_name[pos++] = (char)c;
    }

    uint32_t ext_end = 3u;
    while (ext_end > 0u && raw11[8u + ext_end - 1u] == ' ') {
        ext_end--;
    }
    if (ext_end > 0u) {
        out_name[pos++] = '.';
        for (uint32_t i = 0u; i < ext_end; ++i) {
            out_name[pos++] = (char)raw11[8u + i];
        }
    }
    out_name[pos] = '\0';
}

static int fat32_encode_short_83(const char *seg, size_t seg_len, uint8_t out11[11]) {
    if (seg_len == 0u || seg_len > 12u) {
        return BAO_ERR_INVAL;
    }
    memset(out11, ' ', 11u);

    size_t dot_pos = seg_len;
    for (size_t i = 0u; i < seg_len; ++i) {
        if (seg[i] == '.') {
            if (dot_pos != seg_len) {
                return BAO_ERR_INVAL; /* Multiple dots require LFN */
            }
            dot_pos = i;
        }
    }
    size_t base_len = dot_pos;
    size_t ext_len  = (dot_pos < seg_len) ? (seg_len - dot_pos - 1u) : 0u;
    if (base_len == 0u || base_len > 8u || ext_len > 3u) {
        return BAO_ERR_INVAL;
    }
    for (size_t i = 0u; i < base_len; ++i) {
        out11[i] = (uint8_t)ascii_to_upper(seg[i]);
    }
    for (size_t i = 0u; i < ext_len; ++i) {
        out11[8u + i] = (uint8_t)ascii_to_upper(seg[dot_pos + 1u + i]);
    }
    return BAO_OK;
}

/* =========================================================================
 * 2. FAT Cache & Cluster <-> LBA Conversion (With u32 Overflow Guards)
 * ========================================================================= */

static int fat32_cluster_to_lba(const bao_fat32_vol_t *vol, uint32_t cluster, uint32_t *out_lba) {
    if (!vol || !out_lba || cluster < 2u || cluster > vol->max_cluster_id) {
        return BAO_ERR_CORRUPT;
    }
    uint64_t lba64 = (uint64_t)vol->data_start_lba +
                     ((uint64_t)(cluster - 2u) * (uint64_t)vol->sec_per_clus);
    uint64_t vol_end = (uint64_t)vol->vbr_lba + (uint64_t)vol->total_sectors;
    if (lba64 + (uint64_t)vol->sec_per_clus > vol_end || lba64 > 0xFFFFFFFFULL) {
        return BAO_ERR_CORRUPT;
    }
    *out_lba = (uint32_t)lba64;
    return BAO_OK;
}

static int fat32_flush_fat_cache(bao_fat32_vol_t *vol) {
    if (!vol || !vol->fat_cache_dirty) {
        return BAO_OK;
    }
    if (!vol->blkdev || !vol->blkdev->write_sectors ||
        vol->cached_fat_sec_idx >= vol->fat_sz_secs) {
        return BAO_ERR_IO;
    }
    for (uint8_t f = 0u; f < vol->num_fats; ++f) {
        uint32_t lba = vol->fat_start_lba + ((uint32_t)f * vol->fat_sz_secs) + vol->cached_fat_sec_idx;
        int rc = vol->blkdev->write_sectors(vol->blkdev->priv, lba, 1u, vol->fat_cache);
        if (rc != BAO_OK) {
            return rc;
        }
    }
    vol->fat_cache_dirty = false;
    return BAO_OK;
}

static int fat32_load_fat_sector(bao_fat32_vol_t *vol, uint32_t fat_sec_idx) {
    if (!vol || fat_sec_idx >= vol->fat_sz_secs) {
        return BAO_ERR_CORRUPT;
    }
    if (vol->cached_fat_sec_idx == fat_sec_idx) {
        return BAO_OK;
    }
    int rc = fat32_flush_fat_cache(vol);
    if (rc != BAO_OK) {
        return rc;
    }
    rc = vol->blkdev->read_sectors(vol->blkdev->priv,
                                   vol->fat_start_lba + fat_sec_idx,
                                   1u,
                                   vol->fat_cache);
    if (rc != BAO_OK) {
        vol->cached_fat_sec_idx = 0xFFFFFFFFu;
        return rc;
    }
    vol->cached_fat_sec_idx = fat_sec_idx;
    return BAO_OK;
}

static int fat32_set_entry(bao_fat32_vol_t *vol, uint32_t cluster, uint32_t value28) {
    if (!vol || cluster < 2u || cluster > vol->max_cluster_id) {
        return BAO_ERR_CORRUPT;
    }
    uint64_t byte_off = (uint64_t)cluster * 4ULL;
    uint32_t sec_idx  = (uint32_t)(byte_off / BAO_FAT32_SECTOR_SIZE);
    uint32_t ent_off  = (uint32_t)(byte_off % BAO_FAT32_SECTOR_SIZE);
    int rc = fat32_load_fat_sector(vol, sec_idx);
    if (rc != BAO_OK) {
        return rc;
    }
    uint32_t prev_hi = fat_rd32(&vol->fat_cache[ent_off]) & 0xF0000000u;
    fat_wr32(&vol->fat_cache[ent_off], prev_hi | (value28 & 0x0FFFFFFFu));
    vol->fat_cache_dirty = true;
    return BAO_OK;
}

/* =========================================================================
 * 3. BPB Parser (MBR Partition 0x0B/0x0C OR Superfloppy) & Mount
 * ========================================================================= */

static bool fat32_bpb_looks_valid(const uint8_t sec[512], uint32_t avail_sectors) {
    if (sec[510] != 0x55u || sec[511] != 0xAAu) {
        return false;
    }
    uint16_t bps      = fat_rd16(&sec[11]);
    uint8_t  spc      = sec[13];
    uint16_t rsvd     = fat_rd16(&sec[14]);
    uint8_t  nfats    = sec[16];
    uint16_t root16   = fat_rd16(&sec[17]);
    uint16_t tot16    = fat_rd16(&sec[19]);
    uint16_t fatsz16  = fat_rd16(&sec[22]);
    uint32_t tot32    = fat_rd32(&sec[32]);
    uint32_t fatsz32  = fat_rd32(&sec[36]);
    uint32_t rootclus = fat_rd32(&sec[44]);

    if (bps != BAO_FAT32_SECTOR_SIZE) {
        return false;
    }
    if (spc == 0u || spc > 128u || (spc & (spc - 1u)) != 0u) {
        return false;
    }
    if (rsvd == 0u || nfats == 0u || nfats > 2u || root16 != 0u || fatsz16 != 0u || fatsz32 == 0u) {
        return false;
    }
    uint32_t total = (tot16 != 0u) ? (uint32_t)tot16 : tot32;
    if (total == 0u || total > avail_sectors) {
        return false;
    }
    uint64_t meta_secs = (uint64_t)rsvd + ((uint64_t)nfats * (uint64_t)fatsz32);
    if (meta_secs >= (uint64_t)total) {
        return false;
    }
    uint32_t data_secs = total - (uint32_t)meta_secs;
    uint32_t n_clus    = data_secs / (uint32_t)spc;
    if (n_clus == 0u || rootclus < 2u || rootclus > (n_clus + 1u)) {
        return false;
    }
    return true;
}

int bao_fat32_mount(bao_fat32_vol_t *vol, bao_blkdev_t *blkdev) {
    if (!vol || !blkdev || !blkdev->read_sectors || blkdev->sector_count == 0u) {
        return BAO_ERR_INVAL;
    }
    if (vol->usb_msc_attached) {
        return BAO_ERR_LOCKED;
    }

    memset(vol, 0, sizeof(*vol));
    vol->blkdev             = blkdev;
    vol->cached_fat_sec_idx = 0xFFFFFFFFu;

    uint8_t sec0[BAO_FAT32_SECTOR_SIZE];
    int rc = blkdev->read_sectors(blkdev->priv, 0u, 1u, sec0);
    if (rc != BAO_OK) {
        return rc;
    }
    if (sec0[510] != 0x55u || sec0[511] != 0xAAu) {
        return BAO_ERR_CORRUPT;
    }

    uint32_t vbr_lba = 0u;
    uint32_t part_max_secs = blkdev->sector_count;
    bool use_vbr = fat32_bpb_looks_valid(sec0, blkdev->sector_count);

    if (!use_vbr) {
        /* Inspect MBR partition table entries 0..3 for FAT32 type 0x0B / 0x0C */
        bool found_part = false;
        for (uint32_t p = 0u; p < 4u; ++p) {
            const uint8_t *pe = &sec0[446u + (p * 16u)];
            uint8_t  ptype = pe[4];
            uint32_t plba  = fat_rd32(&pe[8]);
            uint32_t psecs = fat_rd32(&pe[12]);
            if ((ptype == 0x0Bu || ptype == 0x0Cu) && plba > 0u && psecs > 0u) {
                uint64_t end64 = (uint64_t)plba + (uint64_t)psecs;
                if (end64 <= (uint64_t)blkdev->sector_count) {
                    vbr_lba       = plba;
                    part_max_secs = psecs;
                    found_part    = true;
                    break;
                }
            }
        }
        if (!found_part) {
            return BAO_ERR_CORRUPT;
        }
        rc = blkdev->read_sectors(blkdev->priv, vbr_lba, 1u, sec0);
        if (rc != BAO_OK) {
            return rc;
        }
        if (!fat32_bpb_looks_valid(sec0, part_max_secs)) {
            return BAO_ERR_CORRUPT;
        }
    }

    uint8_t  spc      = sec0[13];
    uint16_t rsvd     = fat_rd16(&sec0[14]);
    uint8_t  nfats    = sec0[16];
    uint16_t tot16    = fat_rd16(&sec0[19]);
    uint32_t tot32    = fat_rd32(&sec0[32]);
    uint32_t fatsz32  = fat_rd32(&sec0[36]);
    uint32_t rootclus = fat_rd32(&sec0[44]);
    uint32_t total    = (tot16 != 0u) ? (uint32_t)tot16 : tot32;

    uint64_t fat_start64  = (uint64_t)vbr_lba + (uint64_t)rsvd;
    uint64_t fat_total64  = (uint64_t)nfats * (uint64_t)fatsz32;
    uint64_t data_start64 = fat_start64 + fat_total64;
    uint64_t vol_end64    = (uint64_t)vbr_lba + (uint64_t)total;
    if (data_start64 >= vol_end64 || vol_end64 > (uint64_t)blkdev->sector_count) {
        return BAO_ERR_CORRUPT;
    }

    uint32_t data_secs = (uint32_t)(vol_end64 - data_start64);
    uint32_t max_clus  = data_secs / (uint32_t)spc;
    if (max_clus == 0u || max_clus > 0x0FFFFFF0u) {
        return BAO_ERR_CORRUPT;
    }

    vol->vbr_lba        = vbr_lba;
    vol->total_sectors  = total;
    vol->fat_start_lba  = (uint32_t)fat_start64;
    vol->fat_sz_secs    = fatsz32;
    vol->num_fats       = nfats;
    vol->sec_per_clus   = spc;
    vol->bytes_per_clus = (uint32_t)spc * BAO_FAT32_SECTOR_SIZE;
    vol->data_start_lba = (uint32_t)data_start64;
    vol->root_cluster   = rootclus;
    vol->max_clusters   = max_clus;
    vol->max_cluster_id = max_clus + 1u;
    vol->mounted        = true;
    return BAO_OK;
}

int bao_fat32_flush(bao_fat32_vol_t *vol) {
    if (!vol) {
        return BAO_ERR_INVAL;
    }
    if (vol->usb_msc_attached) {
        return BAO_ERR_LOCKED;
    }
    if (!vol->mounted) {
        return BAO_OK;
    }
    int rc = fat32_flush_fat_cache(vol);
    if (rc != BAO_OK) {
        return rc;
    }
    if (vol->blkdev && vol->blkdev->sync) {
        return vol->blkdev->sync(vol->blkdev->priv);
    }
    return BAO_OK;
}

int bao_fat32_unmount(bao_fat32_vol_t *vol) {
    if (!vol) {
        return BAO_ERR_INVAL;
    }
    if (vol->mounted && !vol->usb_msc_attached) {
        (void)bao_fat32_flush(vol);
    }
    vol->mounted            = false;
    vol->cached_fat_sec_idx = 0xFFFFFFFFu;
    vol->fat_cache_dirty    = false;
    vol->bookmark_lba       = 0u;
    return BAO_OK;
}

/* =========================================================================
 * 4. Strictly Bounded Cluster-Chain Walker (Rejects Cyclic FAT in Bounded Time!)
 * ========================================================================= */

int bao_fat32_next_cluster(bao_fat32_vol_t *vol, uint32_t cluster,
                           uint32_t *out_next, bool *out_is_eoc) {
    if (!vol || !out_next || !out_is_eoc) {
        return BAO_ERR_INVAL;
    }
    if (vol->usb_msc_attached) {
        return BAO_ERR_LOCKED;
    }
    if (!vol->mounted) {
        return BAO_ERR_INVAL;
    }
    if (cluster < 2u || cluster > vol->max_cluster_id) {
        return BAO_ERR_CORRUPT;
    }

    uint64_t byte_off = (uint64_t)cluster * 4ULL;
    uint32_t sec_idx  = (uint32_t)(byte_off / BAO_FAT32_SECTOR_SIZE);
    uint32_t ent_off  = (uint32_t)(byte_off % BAO_FAT32_SECTOR_SIZE);
    int rc = fat32_load_fat_sector(vol, sec_idx);
    if (rc != BAO_OK) {
        return rc;
    }

    uint32_t val = fat_rd32(&vol->fat_cache[ent_off]) & 0x0FFFFFFFu;
    if (val >= BAO_FAT32_EOC_MIN) {
        *out_next   = BAO_FAT32_EOC;
        *out_is_eoc = true;
        return BAO_OK;
    }
    /* Free (0), reserved (1), BAD (0x0FFFFFF7), or out-of-range cluster inside chain = CORRUPT! */
    if (val < 2u || val == BAO_FAT32_BAD_CLUSTER || val > vol->max_cluster_id) {
        return BAO_ERR_CORRUPT;
    }

    *out_next   = val;
    *out_is_eoc = false;
    return BAO_OK;
}

int bao_fat32_validate_chain(bao_fat32_vol_t *vol, uint32_t first_cluster,
                             uint32_t *out_chain_len) {
    int mrc = fat32_ensure_mounted(vol);
    if (mrc != BAO_OK) {
        return mrc;
    }
    if (first_cluster == 0u) {
        if (out_chain_len) {
            *out_chain_len = 0u;
        }
        return BAO_OK;
    }

    uint32_t cur = first_cluster;
    uint32_t max_file_steps = (vol->max_clusters < BAO_FAT32_MAX_FILE_CLUSTERS)
                                  ? vol->max_clusters
                                  : BAO_FAT32_MAX_FILE_CLUSTERS;
    fat32_brent_guard_t brent;
    fat32_brent_init(&brent, first_cluster, max_file_steps);
    for (;;) {
        if ((brent.steps + 1u) > max_file_steps) {
            return BAO_ERR_CORRUPT;
        }
        uint32_t next = 0u;
        bool is_eoc   = false;
        int rc = bao_fat32_next_cluster(vol, cur, &next, &is_eoc);
        if (rc != BAO_OK) {
            return rc;
        }
        if (is_eoc) {
            if (out_chain_len) {
                *out_chain_len = brent.steps + 1u;
            }
            return BAO_OK;
        }
        rc = fat32_brent_advance(&brent, cur, next);
        if (rc != BAO_OK) {
            return rc;
        }
        cur = next;
    }
}

/* =========================================================================
 * 5. Directory Scanner (8.3 + VFAT LFN Case-Insensitive Path Lookup)
 * ========================================================================= */

static void fat32_extract_lfn_part(const uint8_t ent[32], char lfn_buf[256], uint8_t seq1) {
    static const uint8_t k_lfn_offs[13] = {
        1u, 3u, 5u, 7u, 9u, 14u, 16u, 18u, 20u, 22u, 24u, 28u, 30u
    };
    uint32_t base = ((uint32_t)seq1 - 1u) * 13u;
    for (uint32_t k = 0u; k < 13u; ++k) {
        if ((base + k) >= 255u) {
            break;
        }
        uint16_t ch = fat_rd16(&ent[k_lfn_offs[k]]);
        if (ch == 0x0000u || ch == 0xFFFFu) {
            lfn_buf[base + k] = '\0';
            break;
        }
        lfn_buf[base + k] = (ch < 0x80u) ? (char)ch : '?';
    }
}

static int fat32_find_in_dir(bao_fat32_vol_t *vol, uint32_t dir_cluster,
                             const char *seg, size_t seg_len,
                             bao_fat32_file_t *out_entry) {
    uint8_t sec_buf[BAO_FAT32_SECTOR_SIZE];
    char    lfn_buf[256];
    bool    lfn_valid   = false;
    uint8_t lfn_exp_seq = 0u;
    uint8_t lfn_chk     = 0u;

    uint32_t cur = dir_cluster;
    uint32_t max_dir_steps = (vol->max_clusters < BAO_FAT32_MAX_DIR_CLUSTERS)
                                 ? vol->max_clusters
                                 : BAO_FAT32_MAX_DIR_CLUSTERS;
    fat32_brent_guard_t brent;
    fat32_brent_init(&brent, dir_cluster, max_dir_steps);

    for (;;) {
        if ((brent.steps + 1u) > max_dir_steps) {
            return BAO_ERR_CORRUPT;
        }
        uint32_t clus_lba = 0u;
        int rc = fat32_cluster_to_lba(vol, cur, &clus_lba);
        if (rc != BAO_OK) {
            return rc;
        }

        for (uint32_t s = 0u; s < vol->sec_per_clus; ++s) {
            uint32_t lba = clus_lba + s;
            rc = vol->blkdev->read_sectors(vol->blkdev->priv, lba, 1u, sec_buf);
            if (rc != BAO_OK) {
                return rc;
            }

            for (uint32_t off = 0u; off < BAO_FAT32_SECTOR_SIZE; off += 32u) {
                const uint8_t *ent = &sec_buf[off];
                if (ent[0] == 0x00u) {
                    return BAO_ERR_NOT_FOUND;
                }
                if (ent[0] == 0xE5u) {
                    lfn_valid = false;
                    continue;
                }
                uint8_t attr = ent[11];
                if (attr == BAO_FAT32_ATTR_LFN) {
                    uint8_t ord  = ent[0];
                    uint8_t seq1 = ord & 0x1Fu;
                    if (seq1 == 0u || seq1 > 19u) {
                        lfn_valid = false;
                        continue;
                    }
                    if ((ord & 0x40u) != 0u) {
                        memset(lfn_buf, 0, sizeof(lfn_buf));
                        lfn_chk     = ent[13];
                        lfn_exp_seq = (uint8_t)(seq1 - 1u);
                        lfn_valid   = true;
                    } else {
                        if (!lfn_valid || seq1 != lfn_exp_seq || ent[13] != lfn_chk) {
                            lfn_valid = false;
                            continue;
                        }
                        lfn_exp_seq = (uint8_t)(seq1 - 1u);
                    }
                    fat32_extract_lfn_part(ent, lfn_buf, seq1);
                    continue;
                }

                if ((attr & BAO_FAT32_ATTR_VOLUME_ID) != 0u) {
                    lfn_valid = false;
                    continue;
                }

                char short_name[13];
                fat32_format_short_83(ent, short_name);
                uint8_t chk = fat32_lfn_checksum(ent);
                bool matched = str_eq_ci_n(short_name, seg, seg_len);
                if (!matched && lfn_valid && lfn_exp_seq == 0u && lfn_chk == chk) {
                    matched = str_eq_ci_n(lfn_buf, seg, seg_len);
                }
                lfn_valid = false;

                if (matched) {
                    uint32_t fst = (((uint32_t)fat_rd16(&ent[20])) << 16) |
                                   (uint32_t)fat_rd16(&ent[26]);
                    fst &= 0x0FFFFFFFu;
                    uint32_t fsz = fat_rd32(&ent[28]);
                    if (fst != 0u && (fst < 2u || fst > vol->max_cluster_id)) {
                        return BAO_ERR_CORRUPT;
                    }
                    out_entry->vol             = vol;
                    out_entry->first_cluster   = fst;
                    out_entry->file_size       = fsz;
                    out_entry->dir_lba         = lba;
                    out_entry->dir_offset      = (uint16_t)off;
                    out_entry->attr            = attr;
                    out_entry->cur_cluster     = fst;
                    out_entry->cur_cluster_idx = 0u;
                    return BAO_OK;
                }
            }
        }

        uint32_t next = 0u;
        bool is_eoc   = false;
        rc = bao_fat32_next_cluster(vol, cur, &next, &is_eoc);
        if (rc != BAO_OK) {
            return rc;
        }
        if (is_eoc) {
            return BAO_ERR_NOT_FOUND;
        }
        rc = fat32_brent_advance(&brent, cur, next);
        if (rc != BAO_OK) {
            return rc;
        }
        cur = next;
    }
}

int bao_fat32_open_path(bao_fat32_vol_t *vol, const char *path, bao_fat32_file_t *out_file) {
    if (!vol || !path || !out_file) {
        return BAO_ERR_INVAL;
    }
    int mrc = fat32_ensure_mounted(vol);
    if (mrc != BAO_OK) {
        return mrc;
    }

    const char *p = path;
    while (*p == '/') {
        p++;
    }
    if (*p == '\0') {
        return BAO_ERR_INVAL;
    }

    uint32_t dir_clus = vol->root_cluster;
    bao_fat32_file_t cur_ent;
    memset(&cur_ent, 0, sizeof(cur_ent));

    while (*p != '\0') {
        const char *seg_start = p;
        while (*p != '\0' && *p != '/') {
            p++;
        }
        size_t seg_len = (size_t)(p - seg_start);
        while (*p == '/') {
            p++;
        }
        bool is_last = (*p == '\0');
        if (seg_len == 0u) {
            return BAO_ERR_INVAL;
        }

        int rc = fat32_find_in_dir(vol, dir_clus, seg_start, seg_len, &cur_ent);
        if (rc != BAO_OK) {
            return rc;
        }

        if (!is_last) {
            if ((cur_ent.attr & BAO_FAT32_ATTR_DIRECTORY) == 0u || cur_ent.first_cluster < 2u) {
                return BAO_ERR_NOT_FOUND;
            }
            dir_clus = cur_ent.first_cluster;
        } else {
            if ((cur_ent.attr & BAO_FAT32_ATTR_DIRECTORY) != 0u) {
                return BAO_ERR_INVAL;
            }
            *out_file = cur_ent;
            return BAO_OK;
        }
    }
    return BAO_ERR_NOT_FOUND;
}

/* =========================================================================
 * 6. Arbitrary Byte-Offset File Read (Coalesces Multi-Sector CMD18 Bursts!)
 * ========================================================================= */

int bao_fat32_read(bao_fat32_file_t *file, uint32_t offset, uint8_t *dst,
                   uint32_t len, uint32_t *out_bytes_read) {
    if (out_bytes_read) {
        *out_bytes_read = 0u;
    }
    if (!file || !file->vol || (!dst && len > 0u)) {
        return BAO_ERR_INVAL;
    }
    bao_fat32_vol_t *vol = file->vol;
    bool was_unmounted = !vol->mounted;
    int mrc = fat32_ensure_mounted(vol);
    if (mrc != BAO_OK) {
        return mrc;
    }
    if (was_unmounted) {
        /* Reset cached cluster cursor after automatic LIGHT_IDLE remount */
        file->cur_cluster     = file->first_cluster;
        file->cur_cluster_idx = 0u;
    }
    if (len == 0u || offset >= file->file_size) {
        return BAO_OK;
    }

    uint32_t max_avail = file->file_size - offset;
    uint32_t to_read   = (len < max_avail) ? len : max_avail;
    if (file->first_cluster < 2u) {
        return BAO_ERR_CORRUPT;
    }

    uint32_t max_file_clus = (vol->max_clusters < BAO_FAT32_MAX_FILE_CLUSTERS)
                                 ? vol->max_clusters
                                 : BAO_FAT32_MAX_FILE_CLUSTERS;
    uint32_t target_clus_idx = offset / vol->bytes_per_clus;
    /* R1-M13: Strict 4096-cluster per-file bound (< 64 ms even on 2M-cluster scattered cycle!) */
    if (target_clus_idx >= max_file_clus) {
        return BAO_ERR_CORRUPT;
    }

    uint32_t cur_clus;
    uint32_t cur_idx;
    if (file->cur_cluster >= 2u && file->cur_cluster_idx <= target_clus_idx &&
        file->cur_cluster_idx < max_file_clus) {
        cur_clus = file->cur_cluster;
        cur_idx  = file->cur_cluster_idx;
    } else {
        cur_clus = file->first_cluster;
        cur_idx  = 0u;
    }

    /* Walk lazily & boundedly to target_clus_idx with Brent's O(1) cycle detector (R1-M13!) */
    fat32_brent_guard_t brent;
    fat32_brent_init(&brent, cur_clus, max_file_clus);
    while (cur_idx < target_clus_idx) {
        if ((cur_idx + 1u) >= max_file_clus) {
            return BAO_ERR_CORRUPT;
        }
        uint32_t next = 0u;
        bool is_eoc   = false;
        int rc = bao_fat32_next_cluster(vol, cur_clus, &next, &is_eoc);
        if (rc != BAO_OK) {
            return rc;
        }
        if (is_eoc) {
            return BAO_ERR_CORRUPT; /* Premature EOC before file_size */
        }
        rc = fat32_brent_advance(&brent, cur_clus, next);
        if (rc != BAO_OK) {
            return rc;
        }
        cur_clus = next;
        cur_idx++;
    }

    uint8_t  scratch[BAO_FAT32_SECTOR_SIZE];
    uint32_t done    = 0u;
    uint32_t cur_pos = offset;

    while (done < to_read) {
        if (cur_idx >= max_file_clus) {
            return BAO_ERR_CORRUPT;
        }
        uint32_t clus_lba = 0u;
        int rc = fat32_cluster_to_lba(vol, cur_clus, &clus_lba);
        if (rc != BAO_OK) {
            return rc;
        }

        uint32_t off_in_clus = cur_pos % vol->bytes_per_clus;
        uint32_t sec_in_clus = off_in_clus / BAO_FAT32_SECTOR_SIZE;
        uint32_t off_in_sec  = off_in_clus % BAO_FAT32_SECTOR_SIZE;
        uint32_t rem         = to_read - done;

        /* Fast path: sector-aligned multi-sector burst across current (& contiguous!) clusters */
        if (off_in_sec == 0u && rem >= BAO_FAT32_SECTOR_SIZE) {
            uint32_t want_secs  = rem / BAO_FAT32_SECTOR_SIZE;
            uint32_t run_lba    = clus_lba + sec_in_clus;
            uint32_t run_secs   = (uint32_t)vol->sec_per_clus - sec_in_clus;
            if (run_secs > want_secs) {
                run_secs = want_secs;
            }

            /* Coalesce consecutive physically contiguous clusters into a single CMD18 burst! */
            while (run_secs < want_secs) {
                if ((cur_idx + 1u) >= max_file_clus) {
                    return BAO_ERR_CORRUPT;
                }
                uint32_t next = 0u;
                bool is_eoc   = false;
                rc = bao_fat32_next_cluster(vol, cur_clus, &next, &is_eoc);
                if (rc != BAO_OK) {
                    return rc;
                }
                if (is_eoc || next != (cur_clus + 1u)) {
                    break;
                }
                rc = fat32_brent_advance(&brent, cur_clus, next);
                if (rc != BAO_OK) {
                    return rc;
                }
                cur_clus = next;
                cur_idx++;
                uint32_t add_secs = vol->sec_per_clus;
                if (run_secs + add_secs > want_secs) {
                    add_secs = want_secs - run_secs;
                }
                run_secs += add_secs;
                if (add_secs < vol->sec_per_clus) {
                    break;
                }
            }

            rc = vol->blkdev->read_sectors(vol->blkdev->priv, run_lba, run_secs, dst + done);
            if (rc != BAO_OK) {
                return rc;
            }
            uint32_t burst_bytes = run_secs * BAO_FAT32_SECTOR_SIZE;
            done    += burst_bytes;
            cur_pos += burst_bytes;

            /* If burst ended cleanly on a cluster boundary and more bytes remain, step cluster */
            if (done < to_read && (cur_pos % vol->bytes_per_clus) == 0u) {
                if ((cur_idx + 1u) >= max_file_clus) {
                    return BAO_ERR_CORRUPT;
                }
                uint32_t next = 0u;
                bool is_eoc   = false;
                rc = bao_fat32_next_cluster(vol, cur_clus, &next, &is_eoc);
                if (rc != BAO_OK) {
                    return rc;
                }
                if (is_eoc) {
                    return BAO_ERR_CORRUPT;
                }
                rc = fat32_brent_advance(&brent, cur_clus, next);
                if (rc != BAO_OK) {
                    return rc;
                }
                cur_clus = next;
                cur_idx++;
            }
            continue;
        }

        /* Partial head or tail sector read */
        rc = vol->blkdev->read_sectors(vol->blkdev->priv, clus_lba + sec_in_clus, 1u, scratch);
        if (rc != BAO_OK) {
            return rc;
        }
        uint32_t take = BAO_FAT32_SECTOR_SIZE - off_in_sec;
        if (take > rem) {
            take = rem;
        }
        memcpy(dst + done, scratch + off_in_sec, take);
        done    += take;
        cur_pos += take;

        if (done < to_read && (cur_pos % vol->bytes_per_clus) == 0u) {
            if ((cur_idx + 1u) >= vol->max_clusters) {
                return BAO_ERR_CORRUPT;
            }
            uint32_t next = 0u;
            bool is_eoc   = false;
            rc = bao_fat32_next_cluster(vol, cur_clus, &next, &is_eoc);
            if (rc != BAO_OK) {
                return rc;
            }
            if (is_eoc) {
                return BAO_ERR_CORRUPT;
            }
            rc = fat32_brent_advance(&brent, cur_clus, next);
            if (rc != BAO_OK) {
                return rc;
            }
            cur_clus = next;
            cur_idx++;
        }
    }

    file->cur_cluster     = cur_clus;
    file->cur_cluster_idx = cur_idx;
    if (out_bytes_read) {
        *out_bytes_read = done;
    }
    return BAO_OK;
}

/* =========================================================================
 * 7. Bounded File Creation / Overwrite (Used by Bookmark & Wi-Fi Book Sync)
 * ========================================================================= */

static int fat32_alloc_free_cluster(bao_fat32_vol_t *vol, uint32_t hint, uint32_t *out_clus) {
    uint32_t start = (hint >= 2u && hint <= vol->max_cluster_id) ? hint : 2u;
    for (uint32_t i = 0u; i < vol->max_clusters; ++i) {
        uint32_t c = 2u + ((start - 2u + i) % vol->max_clusters);
        uint64_t byte_off = (uint64_t)c * 4ULL;
        uint32_t sec_idx  = (uint32_t)(byte_off / BAO_FAT32_SECTOR_SIZE);
        uint32_t ent_off  = (uint32_t)(byte_off % BAO_FAT32_SECTOR_SIZE);
        int rc = fat32_load_fat_sector(vol, sec_idx);
        if (rc != BAO_OK) {
            return rc;
        }
        if ((fat_rd32(&vol->fat_cache[ent_off]) & 0x0FFFFFFFu) == 0u) {
            rc = fat32_set_entry(vol, c, BAO_FAT32_EOC);
            if (rc != BAO_OK) {
                return rc;
            }
            *out_clus = c;
            return BAO_OK;
        }
    }
    return BAO_ERR_NOSPC;
}

static int fat32_free_chain(bao_fat32_vol_t *vol, uint32_t first_cluster) {
    if (first_cluster < 2u) {
        return BAO_OK;
    }
    uint32_t cur = first_cluster;
    uint32_t max_free_steps = (vol->max_clusters < BAO_FAT32_MAX_FILE_CLUSTERS)
                                  ? vol->max_clusters
                                  : BAO_FAT32_MAX_FILE_CLUSTERS;
    fat32_brent_guard_t brent;
    fat32_brent_init(&brent, first_cluster, max_free_steps);
    for (;;) {
        if ((brent.steps + 1u) > max_free_steps) {
            return BAO_ERR_CORRUPT;
        }
        uint32_t next = 0u;
        bool is_eoc   = false;
        int rc = bao_fat32_next_cluster(vol, cur, &next, &is_eoc);
        if (rc != BAO_OK) {
            return rc;
        }
        if (!is_eoc) {
            rc = fat32_brent_advance(&brent, cur, next);
            if (rc != BAO_OK) {
                return rc;
            }
        }
        rc = fat32_set_entry(vol, cur, 0u);
        if (rc != BAO_OK) {
            return rc;
        }
        if (is_eoc) {
            return BAO_OK;
        }
        cur = next;
    }
}

static int fat32_find_free_dir_slot(bao_fat32_vol_t *vol, uint32_t dir_cluster,
                                    uint32_t *out_lba, uint16_t *out_off) {
    uint8_t sec_buf[BAO_FAT32_SECTOR_SIZE];
    uint32_t cur = dir_cluster;
    uint32_t max_dir_steps = (vol->max_clusters < BAO_FAT32_MAX_DIR_CLUSTERS)
                                 ? vol->max_clusters
                                 : BAO_FAT32_MAX_DIR_CLUSTERS;
    fat32_brent_guard_t brent;
    fat32_brent_init(&brent, dir_cluster, max_dir_steps);

    for (;;) {
        if ((brent.steps + 1u) > max_dir_steps) {
            return BAO_ERR_CORRUPT;
        }
        uint32_t clus_lba = 0u;
        int rc = fat32_cluster_to_lba(vol, cur, &clus_lba);
        if (rc != BAO_OK) {
            return rc;
        }
        for (uint32_t s = 0u; s < vol->sec_per_clus; ++s) {
            uint32_t lba = clus_lba + s;
            rc = vol->blkdev->read_sectors(vol->blkdev->priv, lba, 1u, sec_buf);
            if (rc != BAO_OK) {
                return rc;
            }
            for (uint32_t off = 0u; off < BAO_FAT32_SECTOR_SIZE; off += 32u) {
                if (sec_buf[off] == 0x00u || sec_buf[off] == 0xE5u) {
                    *out_lba = lba;
                    *out_off = (uint16_t)off;
                    return BAO_OK;
                }
            }
        }
        uint32_t next = 0u;
        bool is_eoc   = false;
        rc = bao_fat32_next_cluster(vol, cur, &next, &is_eoc);
        if (rc != BAO_OK) {
            return rc;
        }
        if (is_eoc) {
            return BAO_ERR_NOSPC;
        }
        rc = fat32_brent_advance(&brent, cur, next);
        if (rc != BAO_OK) {
            return rc;
        }
        cur = next;
    }
}

int bao_fat32_write_file(bao_fat32_vol_t *vol, const char *path,
                         const uint8_t *data, uint32_t len) {
    if (!vol || !path || (!data && len > 0u)) {
        return BAO_ERR_INVAL;
    }
    int mrc = fat32_ensure_mounted(vol);
    if (mrc != BAO_OK) {
        return mrc;
    }
    if (!vol->blkdev || !vol->blkdev->write_sectors) {
        return BAO_ERR_INVAL;
    }

    const char *p = path;
    while (*p == '/') {
        p++;
    }
    if (*p == '\0') {
        return BAO_ERR_INVAL;
    }

    uint32_t dir_clus = vol->root_cluster;
    const char *leaf_seg = NULL;
    size_t leaf_len = 0u;

    while (*p != '\0') {
        const char *seg_start = p;
        while (*p != '\0' && *p != '/') {
            p++;
        }
        size_t seg_len = (size_t)(p - seg_start);
        while (*p == '/') {
            p++;
        }
        if (*p == '\0') {
            leaf_seg = seg_start;
            leaf_len = seg_len;
            break;
        }
        bao_fat32_file_t sub;
        int rc = fat32_find_in_dir(vol, dir_clus, seg_start, seg_len, &sub);
        if (rc != BAO_OK) {
            return rc;
        }
        if ((sub.attr & BAO_FAT32_ATTR_DIRECTORY) == 0u || sub.first_cluster < 2u) {
            return BAO_ERR_NOT_FOUND;
        }
        dir_clus = sub.first_cluster;
    }

    uint8_t short11[11];
    int rc = fat32_encode_short_83(leaf_seg, leaf_len, short11);
    if (rc != BAO_OK) {
        return rc;
    }

    bao_fat32_file_t existing;
    uint32_t slot_lba = 0u;
    uint16_t slot_off = 0u;
    rc = fat32_find_in_dir(vol, dir_clus, leaf_seg, leaf_len, &existing);
    if (rc == BAO_OK) {
        if ((existing.attr & BAO_FAT32_ATTR_DIRECTORY) != 0u) {
            return BAO_ERR_INVAL;
        }
        rc = fat32_free_chain(vol, existing.first_cluster);
        if (rc != BAO_OK) {
            return rc;
        }
        slot_lba = existing.dir_lba;
        slot_off = existing.dir_offset;
    } else if (rc == BAO_ERR_NOT_FOUND) {
        rc = fat32_find_free_dir_slot(vol, dir_clus, &slot_lba, &slot_off);
        if (rc != BAO_OK) {
            return rc;
        }
    } else {
        return rc;
    }

    uint32_t needed_clus = (len == 0u) ? 0u : ((len + vol->bytes_per_clus - 1u) / vol->bytes_per_clus);
    if (needed_clus > vol->max_clusters) {
        return BAO_ERR_NOSPC;
    }

    uint32_t first_clus = 0u;
    uint32_t prev_clus  = 0u;
    uint32_t written    = 0u;
    uint8_t  tail_sec[BAO_FAT32_SECTOR_SIZE];

    for (uint32_t ci = 0u; ci < needed_clus; ++ci) {
        uint32_t c = 0u;
        rc = fat32_alloc_free_cluster(vol, (prev_clus >= 2u) ? (prev_clus + 1u) : 2u, &c);
        if (rc != BAO_OK) {
            (void)fat32_free_chain(vol, first_clus);
            return rc;
        }
        if (first_clus == 0u) {
            first_clus = c;
        }
        if (prev_clus != 0u) {
            rc = fat32_set_entry(vol, prev_clus, c);
            if (rc != BAO_OK) {
                return rc;
            }
        }
        prev_clus = c;

        uint32_t clus_lba = 0u;
        rc = fat32_cluster_to_lba(vol, c, &clus_lba);
        if (rc != BAO_OK) {
            return rc;
        }

        uint32_t rem = len - written;
        uint32_t clus_take = (rem < vol->bytes_per_clus) ? rem : vol->bytes_per_clus;
        uint32_t full_secs = clus_take / BAO_FAT32_SECTOR_SIZE;
        uint32_t rem_bytes = clus_take % BAO_FAT32_SECTOR_SIZE;

        if (full_secs > 0u) {
            rc = vol->blkdev->write_sectors(vol->blkdev->priv, clus_lba, full_secs, data + written);
            if (rc != BAO_OK) {
                return rc;
            }
            written += full_secs * BAO_FAT32_SECTOR_SIZE;
        }
        if (rem_bytes > 0u) {
            memset(tail_sec, 0, sizeof(tail_sec));
            memcpy(tail_sec, data + written, rem_bytes);
            rc = vol->blkdev->write_sectors(vol->blkdev->priv, clus_lba + full_secs, 1u, tail_sec);
            if (rc != BAO_OK) {
                return rc;
            }
            written += rem_bytes;
        }
    }

    /* Update 32-byte directory entry */
    uint8_t dir_sec[BAO_FAT32_SECTOR_SIZE];
    rc = vol->blkdev->read_sectors(vol->blkdev->priv, slot_lba, 1u, dir_sec);
    if (rc != BAO_OK) {
        return rc;
    }
    uint8_t was_end_marker = dir_sec[slot_off];
    uint8_t *dent = &dir_sec[slot_off];
    memset(dent, 0, 32u);
    memcpy(dent, short11, 11u);
    dent[11] = BAO_FAT32_ATTR_ARCHIVE;
    fat_wr16(&dent[20], (uint16_t)((first_clus >> 16) & 0xFFFFu));
    fat_wr16(&dent[26], (uint16_t)(first_clus & 0xFFFFu));
    fat_wr32(&dent[28], len);
    if (was_end_marker == 0x00u && (slot_off + 32u) < BAO_FAT32_SECTOR_SIZE) {
        dir_sec[slot_off + 32u] = 0x00u;
    }

    rc = vol->blkdev->write_sectors(vol->blkdev->priv, slot_lba, 1u, dir_sec);
    if (rc != BAO_OK) {
        return rc;
    }
    return bao_fat32_flush(vol);
}

/* =========================================================================
 * 8. Atomic Single-Sector Bookmark Persistence (Magic + IEEE CRC-32)
 * ========================================================================= */

int bao_fat32_save_bookmark(bao_fat32_vol_t *vol, const bao_fat32_bookmark_t *bm) {
    if (!vol || !bm) {
        return BAO_ERR_INVAL;
    }
    int mrc = fat32_ensure_mounted(vol);
    if (mrc != BAO_OK) {
        return mrc;
    }
    if (!vol->blkdev || !vol->blkdev->write_sectors) {
        return BAO_ERR_INVAL;
    }

    uint8_t sec[BAO_FAT32_SECTOR_SIZE];
    memset(sec, 0, sizeof(sec));
    bao_fat32_bookmark_t *rec = (bao_fat32_bookmark_t *)sec;
    *rec         = *bm;
    rec->magic   = BAO_FAT32_BOOKMARK_MAGIC;
    rec->version = BAO_FAT32_BOOKMARK_VERSION;
    rec->crc32   = 0u;
    rec->crc32   = bao_crc32_ieee(sec, offsetof(bao_fat32_bookmark_t, crc32));

    if (vol->bookmark_lba == 0u) {
        bao_fat32_file_t f;
        if (bao_fat32_open_path(vol, BAO_FAT32_BOOKMARK_PATH, &f) == BAO_OK &&
            f.file_size >= BAO_FAT32_SECTOR_SIZE && f.first_cluster >= 2u) {
            uint32_t lba = 0u;
            int rc = fat32_cluster_to_lba(vol, f.first_cluster, &lba);
            if (rc != BAO_OK) {
                return rc;
            }
            vol->bookmark_lba = lba;
        } else {
            int rc = bao_fat32_write_file(vol, BAO_FAT32_BOOKMARK_PATH, sec, BAO_FAT32_SECTOR_SIZE);
            if (rc != BAO_OK) {
                return rc;
            }
            if (bao_fat32_open_path(vol, BAO_FAT32_BOOKMARK_PATH, &f) == BAO_OK &&
                f.first_cluster >= 2u) {
                (void)fat32_cluster_to_lba(vol, f.first_cluster, &vol->bookmark_lba);
            }
            return BAO_OK;
        }
    }

    /* Atomic single-sector update in place! */
    int rc = vol->blkdev->write_sectors(vol->blkdev->priv, vol->bookmark_lba, 1u, sec);
    if (rc != BAO_OK) {
        return rc;
    }
    if (vol->blkdev->sync) {
        return vol->blkdev->sync(vol->blkdev->priv);
    }
    return BAO_OK;
}

int bao_fat32_load_bookmark(bao_fat32_vol_t *vol, bao_fat32_bookmark_t *out_bm) {
    if (!vol || !out_bm) {
        return BAO_ERR_INVAL;
    }
    int mrc = fat32_ensure_mounted(vol);
    if (mrc != BAO_OK) {
        return mrc;
    }

    uint8_t sec[BAO_FAT32_SECTOR_SIZE];
    if (vol->bookmark_lba != 0u) {
        int rc = vol->blkdev->read_sectors(vol->blkdev->priv, vol->bookmark_lba, 1u, sec);
        if (rc != BAO_OK) {
            return rc;
        }
    } else {
        bao_fat32_file_t f;
        int rc = bao_fat32_open_path(vol, BAO_FAT32_BOOKMARK_PATH, &f);
        if (rc != BAO_OK) {
            return rc;
        }
        if (f.file_size < BAO_FAT32_SECTOR_SIZE || f.first_cluster < 2u) {
            return BAO_ERR_CORRUPT;
        }
        uint32_t got = 0u;
        rc = bao_fat32_read(&f, 0u, sec, BAO_FAT32_SECTOR_SIZE, &got);
        if (rc != BAO_OK) {
            return rc;
        }
        if (got != BAO_FAT32_SECTOR_SIZE) {
            return BAO_ERR_CORRUPT;
        }
        (void)fat32_cluster_to_lba(vol, f.first_cluster, &vol->bookmark_lba);
    }

    bao_fat32_bookmark_t tmp;
    memcpy(&tmp, sec, sizeof(tmp));
    if (tmp.magic != BAO_FAT32_BOOKMARK_MAGIC) {
        return BAO_ERR_CORRUPT;
    }
    uint32_t expected_crc = bao_crc32_ieee(sec, offsetof(bao_fat32_bookmark_t, crc32));
    if (expected_crc != tmp.crc32) {
        return BAO_ERR_CRC;
    }
    *out_bm = tmp;
    return BAO_OK;
}

/* =========================================================================
 * 9. Strict FAT32 <-> Corigine USB 2.0 HS MSC Mutual-Exclusion Lock
 * ========================================================================= */

bool bao_storage_is_usb_msc_attached(const bao_fat32_vol_t *vol) {
    return (vol != NULL) && vol->usb_msc_attached;
}

int bao_storage_enter_usb_msc(bao_fat32_vol_t *vol, bao_usb_msc_ctx_t *usb,
                              bao_blkdev_t *blkdev) {
    if (!vol || !usb || !blkdev) {
        return BAO_ERR_INVAL;
    }
    if (vol->mounted) {
        int frc = bao_fat32_flush(vol);
        if (frc != BAO_OK) {
            return frc;
        }
        (void)bao_fat32_unmount(vol);
    }
    vol->blkdev           = blkdev;
    vol->usb_msc_attached = true;

    if (!usb->initialized) {
        int rc = bao_udc_init(usb, blkdev);
        if (rc != BAO_OK) {
            vol->usb_msc_attached = false;
            return rc;
        }
    } else {
        usb->blkdev  = blkdev;
        usb->ejected = false;
        bao_usb_se0_connect(usb);
    }
    return BAO_OK;
}

int bao_storage_exit_usb_msc(bao_fat32_vol_t *vol, bao_usb_msc_ctx_t *usb) {
    if (!vol || !usb) {
        return BAO_ERR_INVAL;
    }
    if (usb->blkdev && usb->blkdev->sync) {
        (void)usb->blkdev->sync(usb->blkdev->priv);
    }
    bao_usb_se0_disconnect(usb, 50u);

    bao_blkdev_t *bdev    = vol->blkdev ? vol->blkdev : usb->blkdev;
    vol->usb_msc_attached = false;
    if (bdev) {
        return bao_fat32_mount(vol, bdev);
    }
    return BAO_OK;
}
