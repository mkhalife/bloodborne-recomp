/* tools/recomp/bbrecomp.c ELF FUNCTIONS_TSV OUT.c OFFSET...: the recompiler (docs/RECOMPILATION.md). Writes
 * one C function per game function (image offsets; sizes from tools/recomp/scan.c's functions.tsv)
 * against src/recomp/rc.h, in files OUT_<n>.c, and the library's table and entry point in OUT.c.
 * Build: tools/recomp/recomp.sh.
 *
 * Generated code keeps the guest registers in local arrays (of the vector ones, those it uses)
 * and the flags lazily; every instruction gets a label. Instructions the generator does not
 * translate run in the interpreter (rc->step) with the state spilled around them; a branch to an
 * unknown place goes back to the translator (rc->bail) or, out of the function, is a tail call
 * (rc->tail). */
#include "cpu/trace.h"
#include "tso_stack.h"
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

#define M(name) ZYDIS_MNEMONIC_##name

void *runtime_low_map(size_t size, int prot) {
    void *p = mmap(NULL, size, prot, MAP_PRIVATE | MAP_ANON, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}
uint64_t bb_image_base;

/* ---- the image ---- */

typedef struct { unsigned char e_ident[16]; uint16_t e_type, e_machine; uint32_t e_version;
    uint64_t e_entry, e_phoff, e_shoff; uint32_t e_flags; uint16_t e_ehsize, e_phentsize, e_phnum,
    e_shentsize, e_shnum, e_shstrndx; } Elf64_Ehdr;
typedef struct { uint32_t p_type, p_flags; uint64_t p_offset, p_vaddr, p_paddr, p_filesz, p_memsz,
    p_align; } Elf64_Phdr;

static uint64_t base; /* where the image is mapped here */
static uint64_t image_end;
typedef struct { uint64_t start, end; int writable, exec; } Seg;
typedef struct { uint64_t d_tag, d_val; } Elf64_Dyn;
typedef struct { uint64_t r_offset, r_info; int64_t r_addend; } Elf64_Rela;
static Seg segments[64];
static int segment_count;
static uint64_t *ro_got;
static size_t ro_got_count;
static int by_offset(const void *a, const void *b);
static int tso_stack;
static uint64_t stack_chk_guard_got;
static int has_stack_chk_guard_got;
static int v16_enabled = 1;
static int use_v16;
static int use_xh;
static int tso_spill_band_enabled = 1;
static uint64_t *jt_ro_loads;
static size_t jt_ro_load_count, jt_ro_load_cap;
static uint32_t guard_ptr_mask;
static uint64_t v16_funcs, v16_zero_ymm_funcs, v16_xh_funcs, bbvec_funcs, vst_st_downgraded, ret_blocks_cloned;
static uint64_t cs_verified_funcs, cs_calls_preserved;
static uint64_t no_vec_verified_funcs, no_vec_calls_preserved;
static uint64_t noescape_fn_count;
static uint64_t spill_band_funcs, canary_slot_funcs;
static uint8_t *cs_verified;
static uint8_t *no_vec_verified;
static uint8_t *param_noescape;
static uint32_t *callee_max_stack_arg_bytes;
static uint64_t stack_arg_zero_fns;
static int bbrecomp_has_cs_verified(uint64_t t);
static int bbrecomp_has_no_vec_verified(uint64_t t);
static uint32_t bbrecomp_callee_stack_args(uint64_t target, void *ctx);
static int is_jt_ro_load(uint64_t off) {
    for (size_t i = 0; i < jt_ro_load_count; ++i)
        if (jt_ro_loads[i] == off) return 1;
    return 0;
}
/* True iff the entire [off, off + size) span is covered by 8-byte R_X86_64_GLOB_DAT slots. */
static int is_ro_got(uint64_t off, uint64_t size) {
    if (!ro_got_count || !size || off + size < off) return 0;
    uint64_t cur = off;
    const uint64_t end = off + size;
    while (cur < end) {
        size_t lo = 0, hi = ro_got_count;
        while (lo < hi) {
            const size_t mid = lo + (hi - lo) / 2;
            if (ro_got[mid] <= cur) lo = mid + 1;
            else hi = mid;
        }
        if (lo == 0) return 0;
        const uint64_t slot = ro_got[lo - 1];
        if (cur - slot >= 8) return 0;
        const uint64_t slot_end = slot + 8;
        if (slot_end <= cur) return 0;
        cur = slot_end < end ? slot_end : end;
    }
    return 1;
}
static int is_ro_offset(uint64_t off, uint64_t size) {
    if (!size || off + size < off) return 0;
    for (int i = 0; i < segment_count; ++i)
        if (off >= segments[i].start && off + size <= segments[i].end)
            return !segments[i].writable || (tso_stack && is_ro_got(off, size));
    return 0;
}

static int snippet_mode;
static int trace_points;
static int tso_sync;
static int direct_imports;
static int dead_flags_enabled = 1;
static uint64_t flag_writes_total, flag_writes_killed;
static int func_ordered = 1;
static TsoStackInfo func_tso_stack;
static int current_cs_priv;
static uint64_t ordered_funcs, relaxed_funcs, stack_private_funcs, fp_valid_funcs, callee_save_funcs;
static uint64_t epilogue_ind_tails;
static uint64_t vld_vst_coalesced;
static uint32_t ro_base_mask;
static uint64_t ro_base_off[16];
enum { TSO_STACK_RSP = 1, TSO_STACK_PRIV = 2 };
typedef struct {
    uint64_t total, ro, ro_const, ro_base_hits, ro_guard_hits, ro_jt_hits, stack, cs, ret, func, live;
} TsoMemStats;
static TsoMemStats tso_mem;
static void tso_count(uint64_t *bucket) {
    if (snippet_mode) return;
    ++tso_mem.total;
    if (bucket) ++(*bucket);
}
static const char *cs_ld_fn(void) {
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_ld_plain"; }
    if (func_tso_stack.stack_private) { tso_count(&tso_mem.stack); return "rc_ld_stack"; }
    if (current_cs_priv) { tso_count(&tso_mem.cs); return "rc_ld_stack"; }
    tso_count(NULL);
    return "rc_lds";
}
static const char *cs_st_fn(void) {
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_st_plain"; }
    if (func_tso_stack.stack_private) { tso_count(&tso_mem.stack); return "rc_st_stack"; }
    if (current_cs_priv) { tso_count(&tso_mem.cs); return "rc_st_stack"; }
    tso_count(NULL);
    return "rc_sts";
}
static const char *ld_fn(int stack, int ro) {
    if (ro) { tso_count(&tso_mem.ro); return "rc_ld_ro"; }
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_ld_plain"; }
    if (stack & TSO_STACK_PRIV) { tso_count(&tso_mem.stack); return "rc_ld_stack"; }
    tso_count(NULL);
    return (stack & TSO_STACK_RSP) ? "rc_lds" : "rc_ld";
}
static const char *st_fn(int stack) {
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_st_plain"; }
    if (stack & TSO_STACK_PRIV) { tso_count(&tso_mem.stack); return "rc_st_stack"; }
    tso_count(NULL);
    return (stack & TSO_STACK_RSP) ? "rc_sts" : "rc_st";
}
static const char *ld_ret_fn(void) {
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_ld_plain"; }
    if (tso_stack && !snippet_mode) { tso_count(&tso_mem.ret); return "rc_ld_stack"; }
    tso_count(NULL);
    return "rc_lds";
}
static const char *st_ret_fn(void) {
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_st_plain"; }
    if (tso_stack && !snippet_mode) { tso_count(&tso_mem.ret); return "rc_st_stack"; }
    tso_count(NULL);
    return "rc_sts";
}
static int is_gpr_self_xor(const BbInsn *in);
static int is_vec_self_xor(const BbInsn *in);
static const char *vld_fn(int ro, int stack) {
    if (ro) { tso_count(&tso_mem.ro); return use_v16 ? "rc_v16_ld_ro" : "rc_vld_ro"; }
    if (!func_ordered) { tso_count(&tso_mem.func); return use_v16 ? "rc_v16_ld_plain" : "rc_vld_plain"; }
    if (stack & TSO_STACK_PRIV) { tso_count(&tso_mem.stack); return use_v16 ? "rc_v16_ld_plain" : "rc_vld_plain"; }
    tso_count(NULL);
    return use_v16 ? "rc_v16_ld" : "rc_vld";
}
static const char *vst_fn(int stack) {
    if (!func_ordered) { tso_count(&tso_mem.func); return use_v16 ? "rc_v16_st_plain" : "rc_vst_plain"; }
    if (stack & TSO_STACK_PRIV) { tso_count(&tso_mem.stack); return use_v16 ? "rc_v16_st_plain" : "rc_vst_plain"; }
    tso_count(NULL);
    return use_v16 ? "rc_v16_st" : "rc_vst";
}

static void map_image(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END);
    const long size = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *data = malloc((size_t)size);
    if (!data || fread(data, 1, (size_t)size, f) != (size_t)size) exit(1);
    fclose(f);
    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)data;
    uint64_t end = 0;
    for (int i = 0; i < eh->e_phnum; ++i) {
        const Elf64_Phdr *ph = (const Elf64_Phdr *)(data + eh->e_phoff + (uint64_t)i * eh->e_phentsize);
        if (ph->p_type == 1 && ph->p_vaddr + ph->p_memsz > end) end = ph->p_vaddr + ph->p_memsz;
    }
    uint8_t *image = mmap(NULL, (end + 16383) & ~UINT64_C(16383), PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANON, -1, 0);
    if (image == MAP_FAILED) exit(1);
    base = (uint64_t)(uintptr_t)image;
    image_end = end;
    segment_count = 0;
    for (int i = 0; i < eh->e_phnum; ++i) {
        const Elf64_Phdr *ph = (const Elf64_Phdr *)(data + eh->e_phoff + (uint64_t)i * eh->e_phentsize);
        if (ph->p_type != 1) continue;
        memcpy(image + ph->p_vaddr, data + ph->p_offset, ph->p_filesz);
        if (segment_count < 64) segments[segment_count++] = (Seg){ph->p_vaddr, ph->p_vaddr + ph->p_memsz, !!(ph->p_flags & 2), !!(ph->p_flags & 1)};
        if (ph->p_flags & 1) bbcpu_add_guest_code(base + ph->p_vaddr, ph->p_memsz);
    }
    /* Generic ELF-only immutable GOT slots (R_X86_64_GLOB_DAT) and __stack_chk_guard
     * (f7uOxY9mM1U#p#J) from PT_DYNAMIC + PT_SCE_DYNLIBDATA. Strictly populated by the dynamic
     * linker before guest execution starts. */
    typedef struct {
        uint32_t st_name;
        uint8_t st_info, st_other;
        uint16_t st_shndx;
        uint64_t st_value, st_size;
    } Elf64_Sym;
    enum {
        BB_PT_DYNAMIC = 2u,
        BB_PT_SCE_DYNLIBDATA = 0x61000000u,
        BB_DT_NULL = 0u,
        BB_DT_SCE_RELA = 0x6100002fu,
        BB_DT_SCE_RELASZ = 0x61000031u,
        BB_DT_SCE_RELAENT = 0x61000033u,
        BB_DT_SCE_STRTAB = 0x61000035u,
        BB_DT_SCE_STRTABSZ = 0x61000037u,
        BB_DT_SCE_SYMTAB = 0x61000039u,
        BB_DT_SCE_SYMENT = 0x6100003bu,
        BB_DT_SCE_SYMTABSZ = 0x6100003fu,
        BB_R_X86_64_GLOB_DAT = 6u,
    };
    uint64_t dyn_off = 0, dyn_sz = 0, dld_off = 0, dld_sz = 0;
    for (int i = 0; i < eh->e_phnum; ++i) {
        const Elf64_Phdr *ph = (const Elf64_Phdr *)(data + eh->e_phoff + (uint64_t)i * eh->e_phentsize);
        if (ph->p_type == BB_PT_DYNAMIC && ph->p_offset <= (uint64_t)size &&
            ph->p_filesz <= (uint64_t)size - ph->p_offset) {
            dyn_off = ph->p_offset; dyn_sz = ph->p_filesz;
        } else if (ph->p_type == BB_PT_SCE_DYNLIBDATA && ph->p_offset <= (uint64_t)size &&
                   ph->p_filesz <= (uint64_t)size - ph->p_offset) {
            dld_off = ph->p_offset; dld_sz = ph->p_filesz;
        }
    }
    free(ro_got);
    ro_got = NULL;
    ro_got_count = 0;
    stack_chk_guard_got = 0;
    has_stack_chk_guard_got = 0;
    if (dyn_sz >= sizeof(Elf64_Dyn) && dld_sz >= sizeof(Elf64_Rela)) {
        uint64_t rela_off = 0, rela_sz = 0, rela_ent = 0;
        uint64_t sym_off = 0, sym_sz = 0, sym_ent = 0;
        uint64_t str_off = 0, str_sz = 0;
        for (uint64_t pos = 0; pos + sizeof(Elf64_Dyn) <= dyn_sz; pos += sizeof(Elf64_Dyn)) {
            Elf64_Dyn d;
            memcpy(&d, data + dyn_off + pos, sizeof(d));
            if (d.d_tag == BB_DT_NULL) break;
            if (d.d_tag == BB_DT_SCE_RELA) rela_off = d.d_val;
            else if (d.d_tag == BB_DT_SCE_RELASZ) rela_sz = d.d_val;
            else if (d.d_tag == BB_DT_SCE_RELAENT) rela_ent = d.d_val;
            else if (d.d_tag == BB_DT_SCE_SYMTAB) sym_off = d.d_val;
            else if (d.d_tag == BB_DT_SCE_SYMTABSZ) sym_sz = d.d_val;
            else if (d.d_tag == BB_DT_SCE_SYMENT) sym_ent = d.d_val;
            else if (d.d_tag == BB_DT_SCE_STRTAB) str_off = d.d_val;
            else if (d.d_tag == BB_DT_SCE_STRTABSZ) str_sz = d.d_val;
        }
        uint64_t guard_sym_idx = UINT64_MAX;
        if (sym_ent == sizeof(Elf64_Sym) && sym_off <= dld_sz && sym_sz <= dld_sz - sym_off &&
            str_off <= dld_sz && str_sz <= dld_sz - str_off && str_sz > 0) {
            const char *strs = (const char *)(data + dld_off + str_off);
            const uint64_t nsyms = sym_sz / sym_ent;
            for (uint64_t sidx = 0; sidx < nsyms; ++sidx) {
                Elf64_Sym sym;
                memcpy(&sym, data + dld_off + sym_off + sidx * sym_ent, sizeof(sym));
                if (sym.st_name < str_sz) {
                    const char *name = strs + sym.st_name;
                    const size_t max_len = (size_t)(str_sz - sym.st_name);
                    if (strnlen(name, max_len) == 15 && !memcmp(name, "f7uOxY9mM1U#p#J", 15)) {
                        guard_sym_idx = sidx;
                        break;
                    }
                }
            }
        }
        if (rela_ent == sizeof(Elf64_Rela) && rela_off <= dld_sz && rela_sz <= dld_sz - rela_off) {
            for (uint64_t pos = 0; pos + sizeof(Elf64_Rela) <= rela_sz; pos += sizeof(Elf64_Rela)) {
                Elf64_Rela r;
                memcpy(&r, data + dld_off + rela_off + pos, sizeof(r));
                if ((r.r_info & 0xffffffffu) == BB_R_X86_64_GLOB_DAT) {
                    ro_got = realloc(ro_got, (ro_got_count + 1) * sizeof(*ro_got));
                    ro_got[ro_got_count++] = r.r_offset;
                    if (guard_sym_idx != UINT64_MAX && (r.r_info >> 32) == guard_sym_idx && r.r_addend == 0) {
                        stack_chk_guard_got = r.r_offset;
                        has_stack_chk_guard_got = 1;
                    }
                }
            }
            if (ro_got_count) {
                qsort(ro_got, ro_got_count, sizeof(*ro_got), by_offset);
                size_t uniq = 0;
                for (size_t i = 0; i < ro_got_count; ++i)
                    if (!uniq || ro_got[i] != ro_got[uniq - 1]) ro_got[uniq++] = ro_got[i];
                ro_got_count = uniq;
            }
        }
    }
    free(data);
}

/* ---- functions ---- */

typedef struct { uint64_t offset, size; } Function;
static Function *functions;
static size_t function_count;

static uint64_t size_of(const char *tsv, uint64_t offset) {
    static uint64_t *starts, *sizes;
    static size_t count;
    if (!starts) {
        FILE *f = fopen(tsv, "r");
        if (!f) { perror(tsv); exit(1); }
        char line[256];
        size_t capacity = 0;
        while (fgets(line, sizeof(line), f)) {
            if (line[0] != '0') continue;
            if (count == capacity) {
                capacity = capacity ? capacity * 2 : 1 << 18;
                starts = realloc(starts, capacity * 8);
                sizes = realloc(sizes, capacity * 8);
            }
            char *end;
            starts[count] = strtoull(line, &end, 16);
            sizes[count++] = strtoull(end, NULL, 10);
        }
        fclose(f);
    }
    for (size_t lo = 0, hi = count; lo < hi;) { /* functions.tsv is sorted */
        const size_t mid = (lo + hi) / 2;
        if (starts[mid] == offset) return sizes[mid];
        if (starts[mid] < offset) lo = mid + 1; else hi = mid;
    }
    return 0;
}

/* ---- output ---- */

static FILE *out;
static void emit(const char *format, ...) __attribute__((format(printf, 1, 2)));
static void emit(const char *format, ...) {
    va_list args;
    va_start(args, format);
    vfprintf(out, format, args);
    va_end(args);
}

/* Closes `out` where writing ended: a translation that gave up may have written past it. */
static void close_output(void) {
    fflush(out);
    ftruncate(fileno(out), ftell(out));
    fclose(out);
}

/* The guest registers to and from the BbCpu around what reads or writes them there (calls, the
 * interpreter, returns): markers that generate replaces with the copies each place needs (see
 * sync_scan). SPILL before what reads them, RELOAD after what may change them, RELOAD_IF there on
 * a path that may not be taken (a slow path inside a translation). */
#define SPILL "@S"
#define RELOAD "@R"
#define RELOAD_IF "@r"
#define COND "rc_cond(%d, fk, fa, fb, fr, fz, fcf, fl)"
#define FLAGS_OUT "c->flags = fl = rc_flags(fk, fa, fb, fr, fz, fcf, fl); fk = FK_CPU;"
#define FLAGS_NOW "rc_flags(fk, fa, fb, fr, fz, fcf, fl)"

typedef struct { char s[1024]; } Str;
static Str str(const char *format, ...) __attribute__((format(printf, 1, 2)));
static Str str(const char *format, ...) {
    Str v;
    va_list args;
    va_start(args, format);
    vsnprintf(v.s, sizeof(v.s), format, args);
    va_end(args);
    return v;
}
static uint64_t mask(int size) { return size >= 8 ? ~UINT64_C(0) : (UINT64_C(1) << (size * 8)) - 1; }

static uint64_t *redirect_sites;
static size_t redirect_count;
typedef struct { uint64_t offset; uint8_t bytes[16]; uint8_t size; } LivePatch;
static LivePatch *live_patches;
static size_t live_patch_count;
static uint64_t *emitted_live_sites;
static size_t emitted_live_site_count;
static uint64_t *rejected_live_sites;
static size_t rejected_live_site_count;
static uint64_t pending_redir_site;

static int live_site_in(const uint64_t *list, size_t count, uint64_t key) {
    for (size_t i = 0; i < count; ++i)
        if (list[i] == key) return 1;
    return 0;
}

static void reject_live_site(uint64_t off, uint8_t size) {
    const uint64_t key = (off << 8) | (uint64_t)size;
    if (!live_site_in(rejected_live_sites, rejected_live_site_count, key)) {
        rejected_live_sites = realloc(rejected_live_sites, (rejected_live_site_count + 1) * sizeof(*rejected_live_sites));
        rejected_live_sites[rejected_live_site_count++] = key;
    }
}

static void record_live_site(uint64_t off, uint8_t size) {
    const uint64_t key = (off << 8) | (uint64_t)size;
    if (live_site_in(rejected_live_sites, rejected_live_site_count, key)) return;
    if (live_site_in(emitted_live_sites, emitted_live_site_count, key)) return;
    emitted_live_sites = realloc(emitted_live_sites, (emitted_live_site_count + 1) * sizeof(*emitted_live_sites));
    emitted_live_sites[emitted_live_site_count++] = key;
}

static int by_offset(const void *a, const void *b);

static int hex_nibble(char ch) {
    if (ch >= '0' && ch <= '9') return ch - '0';
    if (ch >= 'a' && ch <= 'f') return ch - 'a' + 10;
    if (ch >= 'A' && ch <= 'F') return ch - 'A' + 10;
    return -1;
}

static void load_live_sites(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(1); }
    char line[512];
    for (int number = 1; fgets(line, sizeof(line), f); ++number) {
        const char *t = line;
        while (*t == ' ' || *t == '\t' || *t == '\r' || *t == '\n') ++t;
        if (!*t || *t == '#') continue; /* blank (also CRLF or spaces only) or a comment */
        char kind[32], hex[64];
        unsigned long long off;
        if (sscanf(line, "%31s %llx", kind, &off) == 2 && !strcmp(kind, "redirect")) {
            redirect_sites = realloc(redirect_sites, (redirect_count + 1) * sizeof(*redirect_sites));
            redirect_sites[redirect_count++] = (uint64_t)off;
        } else if (sscanf(line, "%31s %llx %63s", kind, &off, hex) == 3 && !strcmp(kind, "patch")) {
            const size_t hlen = strlen(hex);
            if (!hlen || (hlen & 1) || hlen > 32) {
                fprintf(stderr, "%s:%d: invalid patch byte length\n", path, number);
                exit(1);
            }
            LivePatch p = {.offset = (uint64_t)off, .size = (uint8_t)(hlen / 2)};
            for (size_t i = 0; i < p.size; ++i) {
                const int hi = hex_nibble(hex[i * 2]), lo = hex_nibble(hex[i * 2 + 1]);
                if (hi < 0 || lo < 0) {
                    fprintf(stderr, "%s:%d: invalid hex byte\n", path, number);
                    exit(1);
                }
                p.bytes[i] = (uint8_t)((hi << 4) | lo);
            }
            live_patches = realloc(live_patches, (live_patch_count + 1) * sizeof(*live_patches));
            live_patches[live_patch_count++] = p;
        } else {
            fprintf(stderr, "%s:%d: expected 'redirect <off>' or 'patch <off> <hex>'\n", path, number);
            exit(1);
        }
    }
    fclose(f);
    if (redirect_count) qsort(redirect_sites, redirect_count, sizeof(*redirect_sites), by_offset);
    if (live_patch_count) qsort(live_patches, live_patch_count, sizeof(*live_patches), by_offset);
}

static int is_redirect_site(uint64_t off, int *disp_at) {
    if (snippet_mode || !base || !redirect_count) return 0;
    size_t lo = 0, hi = redirect_count;
    while (lo < hi) {
        const size_t mid = (lo + hi) / 2;
        if (redirect_sites[mid] == off) {
            const uint8_t *p = (const uint8_t *)(uintptr_t)(base + off);
            const int d = p[0] == 0xc5 ? 4 : p[0] == 0xc4 ? 5 : 0;
            if (!d) return 0;
            if (disp_at) *disp_at = d;
            return 1;
        }
        if (redirect_sites[mid] < off) lo = mid + 1; else hi = mid;
    }
    return 0;
}
/* A rip-relative operand (or a hoisted intra-basic-block base pointer from a non-redirect RIP-rel
 * LEA) read from immutable .rodata: plain loads are enough. Not at a live redirect site, whose
 * target the runtime may move to writable memory. */
static int rip_ro_ex(uint64_t off, const BbInsn *in, const BbOp *op, int *is_const) {
    if (is_const) *is_const = 0;
    if (op->segment) return 0;
    if (op->base == 0xfe) {
        if (!is_redirect_site(off, NULL) &&
            is_ro_offset(off + in->length + (uint64_t)op->disp, op->size)) {
            if (is_const) *is_const = 1;
            return 1;
        }
        return 0;
    }
    if (!snippet_mode && tso_stack && has_stack_chk_guard_got &&
        op->base < 16 && op->index == 0xff && op->disp == 0 && op->size == 8 &&
        (guard_ptr_mask & (1u << op->base))) {
        ++tso_mem.ro_guard_hits;
        return 1;
    }
    if (!snippet_mode && tso_stack && in->mnemonic == M(MOVSXD) && op->type == OP_MEM && op->size == 4 &&
        is_jt_ro_load(off)) {
        ++tso_mem.ro_jt_hits;
        return 1;
    }
    if (!snippet_mode && op->base < 16 && op->index == 0xff && (ro_base_mask & (1u << op->base))) {
        if (is_ro_offset(ro_base_off[op->base] + (uint64_t)op->disp, op->size)) {
            ++tso_mem.ro_base_hits;
            if (is_const && !is_redirect_site(off, NULL)) *is_const = 1;
            return 1;
        }
    }
    return 0;
}
static int rip_ro(uint64_t off, const BbInsn *in, const BbOp *op) {
    return rip_ro_ex(off, in, op, NULL);
}
static const char *ld_op_fn(uint64_t off, const BbInsn *in, const BbOp *op, int stack) {
    int is_const = 0;
    if (rip_ro_ex(off, in, op, &is_const)) {
        tso_count(&tso_mem.ro);
        if (is_const) ++tso_mem.ro_const;
        return is_const ? "rc_ld_ro_const" : "rc_ld_ro";
    }
    return ld_fn(stack, 0);
}
/* The vector load for a memory operand: in a relaxed function a live redirect site still needs a
 * volatile load (rc_vld_live / rc_v16_ld_live); ordered functions use the ordered load. */
static const char *vld_op_fn(uint64_t off, const BbInsn *in, const BbOp *op, int stack) {
    if (!func_ordered && op->base == 0xfe && is_redirect_site(off, NULL)) {
        tso_count(&tso_mem.live);
        return use_v16 ? "rc_v16_ld_live" : "rc_vld_live";
    }
    int is_const = 0;
    if (rip_ro_ex(off, in, op, &is_const)) {
        tso_count(&tso_mem.ro);
        if (is_const) ++tso_mem.ro_const;
        if (use_v16)
            return is_const ? "rc_v16_ld_ro_const" : "rc_v16_ld_ro";
        return "rc_vld_ro";
    }
    return vld_fn(0, stack);
}

static const char *vld32_op_fn(uint64_t off, const BbInsn *in, const BbOp *op, int stack) {
    if (!func_ordered && op->base == 0xfe && is_redirect_site(off, NULL)) {
        tso_count(&tso_mem.live);
        return "rc_v32_ld_plain_into";
    }
    int is_const = 0;
    if (rip_ro_ex(off, in, op, &is_const)) {
        tso_count(&tso_mem.ro);
        if (is_const) ++tso_mem.ro_const;
        return is_const ? "rc_v32_ld_ro_const_into" : "rc_v32_ld_ro_into";
    }
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_v32_ld_plain_into"; }
    if (stack & TSO_STACK_PRIV) { tso_count(&tso_mem.stack); return "rc_v32_ld_plain_into"; }
    tso_count(NULL);
    return "rc_v32_ld_into";
}
static const char *vst32_fn(int stack) {
    if (!func_ordered) { tso_count(&tso_mem.func); return "rc_v32_st_plain"; }
    if (stack & TSO_STACK_PRIV) { tso_count(&tso_mem.stack); return "rc_v32_st_plain"; }
    tso_count(NULL);
    return "rc_v32_st";
}
/* The address of a memory operand (image offsets for rip-relative); 0: not translatable. */
static int address(uint64_t off, const BbInsn *in, const BbOp *op, Str *s, int *stack) {
    if (op->segment) return 0;
    char text[200] = "";
    size_t n = 0;
    int disp_at = 0;
    if (op->base == 0xfe && is_redirect_site(off, &disp_at)) {
        pending_redir_site = ((off + (uint64_t)disp_at) << 8) | 4u;
        n += (size_t)snprintf(text + n, sizeof(text) - n,
                              "((B + 0x%" PRIx64 "ull) + (uint64_t)(int64_t)(int32_t)rc_ld_plain(B + 0x%" PRIx64 "ull, 4))",
                              off + in->length, off + (uint64_t)disp_at);
    } else if (op->base == 0xfe) {
        n += (size_t)snprintf(text + n, sizeof(text) - n, "(B + 0x%" PRIx64 "ull)", off + in->length + (uint64_t)op->disp);
    } else {
        n += (size_t)snprintf(text + n, sizeof(text) - n, "(0x%" PRIx64 "ull", (uint64_t)op->disp);
        if (op->base != 0xff) n += (size_t)snprintf(text + n, sizeof(text) - n, " + r[%d]", op->base);
        if (op->index != 0xff) n += (size_t)snprintf(text + n, sizeof(text) - n, " + r[%d] * %d", op->index, op->scale);
        n += (size_t)snprintf(text + n, sizeof(text) - n, ")");
    }
    *stack = (op->base == RSP && op->index == 0xff ? TSO_STACK_RSP : 0) |
             (tso_op_is_priv_stack(func_tso_stack, op) ? TSO_STACK_PRIV : 0);
    *s = str("%s", text);
    return 1;
}

static int gpr(const BbOp *op) { return op->type == OP_REG && op->kind == RK_GPR; }

/* An operand's value, zero-extended (immediates: sign-extended to `size`, then masked). */
static int read_op(uint64_t off, const BbInsn *in, const BbOp *op, int size, Str *v) {
    if (gpr(op)) {
        if (op->size == 1 && op->high8) *v = str("((r[%d] >> 8) & 0xff)", op->reg);
        else if (op->size == 8) *v = str("r[%d]", op->reg);
        else *v = str("(r[%d] & 0x%" PRIx64 "ull)", op->reg, mask(op->size));
        return 1;
    }
    if (op->type == OP_IMM) {
        *v = str("0x%" PRIx64 "ull", (uint64_t)op->disp & mask(size));
        return 1;
    }
    if (op->type == OP_MEM) {
        Str a;
        int stack;
        if (!address(off, in, op, &a, &stack)) return 0;
        *v = str("%s(%s, %d)", ld_op_fn(off, in, op, stack), a.s, op->size); /* volatile unless ro */
        return 1;
    }
    return 0;
}

/* A statement writing `v` to a register or memory operand. */
static int write_op(uint64_t off, const BbInsn *in, const BbOp *op, const char *v, Str *s) {
    if (gpr(op)) {
        const int x = op->reg;
        switch (op->size) {
        case 8: *s = str("r[%d] = (%s);", x, v); break;
        case 4: *s = str("r[%d] = (uint32_t)(%s);", x, v); break;
        case 2: *s = str("r[%d] = (r[%d] & ~0xffffull) | ((%s) & 0xffff);", x, x, v); break;
        default:
            if (op->high8) *s = str("r[%d] = (r[%d] & ~0xff00ull) | (((%s) & 0xff) << 8);", x, x, v);
            else *s = str("r[%d] = (r[%d] & ~0xffull) | ((%s) & 0xff);", x, x, v);
        }
        return 1;
    }
    if (op->type == OP_MEM) {
        Str a;
        int stack;
        if (!address(off, in, op, &a, &stack)) return 0;
        if (func_tso_stack.canary_prologue_plain && off == func_tso_stack.canary_store_off &&
            in->mnemonic == M(MOV) && op == &in->op[0]) stack |= TSO_STACK_PRIV;
        *s = str("%s(%s, %d, (%s));", st_fn(stack), a.s, op->size, v);
        return 1;
    }
    return 0;
}

static int cc_of(int m) {
    static const int jcc[16] = {M(JO), M(JNO), M(JB), M(JNB), M(JZ), M(JNZ), M(JBE), M(JNBE),
                                M(JS), M(JNS), M(JP), M(JNP), M(JL), M(JNL), M(JLE), M(JNLE)};
    static const int setcc[16] = {M(SETO), M(SETNO), M(SETB), M(SETNB), M(SETZ), M(SETNZ), M(SETBE),
                                  M(SETNBE), M(SETS), M(SETNS), M(SETP), M(SETNP), M(SETL), M(SETNL),
                                  M(SETLE), M(SETNLE)};
    static const int cmovcc[16] = {M(CMOVO), M(CMOVNO), M(CMOVB), M(CMOVNB), M(CMOVZ), M(CMOVNZ),
                                   M(CMOVBE), M(CMOVNBE), M(CMOVS), M(CMOVNS), M(CMOVP), M(CMOVNP),
                                   M(CMOVL), M(CMOVNL), M(CMOVLE), M(CMOVNLE)};
    for (int i = 0; i < 16; ++i) {
        if (jcc[i] == m) return i;
        if (setcc[i] == m) return 16 + i;
        if (cmovcc[i] == m) return 32 + i;
    }
    return -1;
}

typedef struct { uint64_t start, end; } Range;

/* The functions being recompiled, by offset: calls of them go through their direct-call slot
 * (d_<offset>, rc.h) when the program filled it. */
static uint64_t *recompiled;
/* Import stubs by name (imports.tsv): calls of them are labelled. */
typedef struct { uint64_t stub; char name[64]; } Import;
static Import *imports;
static size_t import_count;
static const char *import_name(uint64_t t) {
    for (size_t lo = 0, hi = import_count; lo < hi;) {
        const size_t mid = (lo + hi) / 2;
        if (imports[mid].stub == t) return imports[mid].name;
        if (imports[mid].stub < t) lo = mid + 1; else hi = mid;
    }
    return NULL;
}
/* The project's names for the game's functions (annotations/functions.tsv, given by
 * BB_RECOMP_ANNOTATIONS): written at each function and at calls of it ("?" when a guess). */
typedef struct { uint64_t offset; char name[256]; } Annotation;
static Annotation *annotations;
static size_t annotation_count;
static const char *annotation(uint64_t offset) {
    for (size_t lo = 0, hi = annotation_count; lo < hi;) {
        const size_t mid = (lo + hi) / 2;
        if (annotations[mid].offset == offset) return annotations[mid].name;
        if (annotations[mid].offset < offset) lo = mid + 1; else hi = mid;
    }
    return NULL;
}
static void load_annotations(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(1); }
    char line[1024];
    for (int number = 1; fgets(line, sizeof(line), f); ++number) {
        if (line[0] == '#' || line[0] == '\n') continue;
        unsigned long long offset;
        char name[250], confidence[16];
        if (sscanf(line, "%llx\t%249[^\t\n]\t%15[^\t\n]", &offset, name, confidence) != 3 || strstr(name, "*/") ||
            (strcmp(confidence, "sure") && strcmp(confidence, "guess")) ||
            (annotation_count && offset <= annotations[annotation_count - 1].offset)) {
            fprintf(stderr, "%s:%d: not offset, name, sure or guess, in offset order\n", path, number);
            exit(1);
        }
        annotations = realloc(annotations, (annotation_count + 1) * sizeof(*annotations));
        annotations[annotation_count].offset = offset;
        snprintf(annotations[annotation_count++].name, sizeof(annotations->name), "%s%s", name,
                 strcmp(confidence, "guess") ? "" : "?");
    }
    fclose(f);
}
static int by_offset(const void *a, const void *b);
static int is_recompiled(uint64_t t) {
    return recompiled && bsearch(&t, recompiled, function_count, sizeof(*recompiled), by_offset) != NULL;
}

typedef enum {
    DI_NONE, DI_LDIV, DI_TSC, DI_WCSLEN, DI_WMEMCMP, DI_WCSCMP, DI_WCSCHR, DI_WCSRCHR,
    DI_PTHREAD_SELF, DI_CXA_GUARD_ACQUIRE,
    DI_I0_U8, DI_I0_U64, DI_I1_I32, DI_I1_U64, DI_I2_I32, DI_I2_U64, DI_I3_I32, DI_I3_U64,
    DI_F1, DI_F2, DI_FSIN, DI_FLOG, DI_MODFF, DI_D1, DI_D2, DI_MODF,
    DI_GNM_POP, DI_GNM_PS, DI_GNM_VS
} DirectImportKind;

static DirectImportKind direct_import_kind(const char *name) {
    if (!name) return DI_NONE;
    if (!strcmp(name, "ldiv")) return DI_LDIV;
    if (!strcmp(name, "sceKernelReadTsc")) return DI_TSC;
    if (!strcmp(name, "wcslen")) return DI_WCSLEN;
    if (!strcmp(name, "wmemcmp")) return DI_WMEMCMP;
    if (!strcmp(name, "wcscmp")) return DI_WCSCMP;
    if (!strcmp(name, "wcschr")) return DI_WCSCHR;
    if (!strcmp(name, "wcsrchr")) return DI_WCSRCHR;
    if (!strcmp(name, "sceGnmIsUserPaEnabled")) return DI_I0_U8;
    if (!strcmp(name, "pthread_self") || !strcmp(name, "scePthreadSelf")) return DI_PTHREAD_SELF;
    if (!strcmp(name, "__cxa_guard_acquire")) return DI_CXA_GUARD_ACQUIRE;
    if (!strcmp(name, "_Getpctype") || !strcmp(name, "_Getptolower") || !strcmp(name, "_Getptoupper")) return DI_I0_U64;
    if (!strcmp(name, "pthread_mutex_lock") || !strcmp(name, "pthread_mutex_unlock") ||
        !strcmp(name, "pthread_mutex_trylock") ||
        !strcmp(name, "scePthreadMutexLock") || !strcmp(name, "scePthreadMutexUnlock") ||
        !strcmp(name, "scePthreadMutexTrylock") ||
        !strcmp(name, "scePthreadRwlockRdlock") || !strcmp(name, "scePthreadRwlockWrlock") ||
        !strcmp(name, "scePthreadRwlockTryrdlock") || !strcmp(name, "scePthreadRwlockTrywrlock") ||
        !strcmp(name, "scePthreadRwlockUnlock")) return DI_I1_I32;
    if (!strcmp(name, "strlen")) return DI_I1_U64;
    if (!strcmp(name, "strcmp") || !strcmp(name, "strcasecmp")) return DI_I2_I32;
    if (!strcmp(name, "strchr") || !strcmp(name, "strstr") || !strcmp(name, "wcscpy")) return DI_I2_U64;
    if (!strcmp(name, "strncmp") || !strcmp(name, "memcmp") || !strcmp(name, "wcsncmp")) return DI_I3_I32;
    if (!strcmp(name, "memcpy") || !strcmp(name, "memset") || !strcmp(name, "memmove") ||
        !strcmp(name, "memchr") || !strcmp(name, "strncpy") ||
        !strcmp(name, "wmemcpy") || !strcmp(name, "wmemset") || !strcmp(name, "wmemmove") ||
        !strcmp(name, "wmemchr") || !strcmp(name, "wcsncpy")) return DI_I3_U64;
    if (!strcmp(name, "expf") || !strcmp(name, "exp2f") || !strcmp(name, "tanf") ||
        !strcmp(name, "tanhf") || !strcmp(name, "atanf") || !strcmp(name, "asinf") ||
        !strcmp(name, "acosf")) return DI_F1;
    if (!strcmp(name, "powf") || !strcmp(name, "fmodf") || !strcmp(name, "atan2f")) return DI_F2;
    if (!strcmp(name, "_FSin")) return DI_FSIN;
    if (!strcmp(name, "_FLog")) return DI_FLOG;
    if (!strcmp(name, "modff")) return DI_MODFF;
    if (!strcmp(name, "exp") || !strcmp(name, "exp2") || !strcmp(name, "tan") ||
        !strcmp(name, "atan") || !strcmp(name, "asin") || !strcmp(name, "acos")) return DI_D1;
    if (!strcmp(name, "pow") || !strcmp(name, "fmod") || !strcmp(name, "atan2")) return DI_D2;
    if (!strcmp(name, "modf")) return DI_MODF;
    if (!strcmp(name, "sceGnmInsertPopMarker")) return DI_GNM_POP;
    if (!strcmp(name, "sceGnmSetPsShader") || !strcmp(name, "sceGnmSetCsShader") ||
        !strcmp(name, "sceGnmInsertPushMarker")) return DI_GNM_PS;
    if (!strcmp(name, "sceGnmSetVsShader") || !strcmp(name, "sceGnmSetHsShader") ||
        !strcmp(name, "sceGnmSetLsShader")) return DI_GNM_VS;
    return DI_NONE;
}

static void emit_direct_import_body(DirectImportKind di) {
    switch (di) {
    case DI_TSC:     emit("r[RAX] = rc_tsc();"); break;
    case DI_WCSLEN:  emit("r[RAX] = rc_wcslen(r[RDI]);"); break;
    case DI_WMEMCMP: emit("r[RAX] = (uint32_t)rc_wmemcmp(r[RDI], r[RSI], r[RDX]);"); break;
    case DI_WCSCMP:  emit("r[RAX] = (uint32_t)rc_wcscmp(r[RDI], r[RSI]);"); break;
    case DI_WCSCHR:  emit("r[RAX] = rc_wcschr(r[RDI], (uint32_t)r[RSI]);"); break;
    case DI_WCSRCHR: emit("r[RAX] = rc_wcsrchr(r[RDI], (uint32_t)r[RSI]);"); break;
    case DI_PTHREAD_SELF:
        emit("if (__builtin_expect(c->tcb != 0, 1)) r[RAX] = ((const uint64_t *)(uintptr_t)c->tcb)[2]; else r[RAX] = ((uint64_t (*)(void))(uintptr_t)fp)();");
        break;
    case DI_CXA_GUARD_ACQUIRE:
        emit("if (__builtin_expect((__atomic_load_n((const uint64_t *)(uintptr_t)r[RDI], __ATOMIC_ACQUIRE) & 1u) != 0, 1)) r[RAX] = 0; else r[RAX] = (uint32_t)((int32_t (*)(uint64_t))(uintptr_t)fp)(r[RDI]);");
        break;
    case DI_I0_U8:   emit("r[RAX] = (uint32_t)((uint8_t (*)(void))(uintptr_t)fp)();"); break;
    case DI_I0_U64:  emit("r[RAX] = ((uint64_t (*)(void))(uintptr_t)fp)();"); break;
    case DI_I1_I32:  emit("r[RAX] = (uint32_t)((int32_t (*)(uint64_t))(uintptr_t)fp)(r[RDI]);"); break;
    case DI_I1_U64:  emit("r[RAX] = ((uint64_t (*)(uint64_t))(uintptr_t)fp)(r[RDI]);"); break;
    case DI_I2_I32:  emit("r[RAX] = (uint32_t)((int32_t (*)(uint64_t, uint64_t))(uintptr_t)fp)(r[RDI], r[RSI]);"); break;
    case DI_I2_U64:  emit("r[RAX] = ((uint64_t (*)(uint64_t, uint64_t))(uintptr_t)fp)(r[RDI], r[RSI]);"); break;
    case DI_I3_I32:  emit("r[RAX] = (uint32_t)((int32_t (*)(uint64_t, uint64_t, uint64_t))(uintptr_t)fp)(r[RDI], r[RSI], r[RDX]);"); break;
    case DI_I3_U64:  emit("r[RAX] = ((uint64_t (*)(uint64_t, uint64_t, uint64_t))(uintptr_t)fp)(r[RDI], r[RSI], r[RDX]);"); break;
    case DI_F1:
        if (use_v16) emit("xv[0] = rc_v16_from_f((rc_v4f){((float (*)(float))(uintptr_t)fp)(rc_v16_as_f(xv[0])[0]), 0.0f, 0.0f, 0.0f});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.f[0] = ((float (*)(float))(uintptr_t)fp)(xmm[0].f[0]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_F2:
        if (use_v16) emit("xv[0] = rc_v16_from_f((rc_v4f){((float (*)(float, float))(uintptr_t)fp)(rc_v16_as_f(xv[0])[0], rc_v16_as_f(xv[1])[0]), 0.0f, 0.0f, 0.0f});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.f[0] = ((float (*)(float, float))(uintptr_t)fp)(xmm[0].f[0], xmm[1].f[0]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_FSIN:
        if (use_v16) emit("xv[0] = rc_v16_from_f((rc_v4f){((float (*)(float, uint32_t))(uintptr_t)fp)(rc_v16_as_f(xv[0])[0], (uint32_t)r[RDI]), 0.0f, 0.0f, 0.0f});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.f[0] = ((float (*)(float, uint32_t))(uintptr_t)fp)(xmm[0].f[0], (uint32_t)r[RDI]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_FLOG:
        if (use_v16) emit("xv[0] = rc_v16_from_f((rc_v4f){((float (*)(float, int32_t))(uintptr_t)fp)(rc_v16_as_f(xv[0])[0], (int32_t)r[RDI]), 0.0f, 0.0f, 0.0f});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.f[0] = ((float (*)(float, int32_t))(uintptr_t)fp)(xmm[0].f[0], (int32_t)r[RDI]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_MODFF:
        if (use_v16) emit("xv[0] = rc_v16_from_f((rc_v4f){((float (*)(float, uint64_t))(uintptr_t)fp)(rc_v16_as_f(xv[0])[0], r[RDI]), 0.0f, 0.0f, 0.0f});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.f[0] = ((float (*)(float, uint64_t))(uintptr_t)fp)(xmm[0].f[0], r[RDI]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_D1:
        if (use_v16) emit("xv[0] = rc_v16_from_d((rc_v2d){((double (*)(double))(uintptr_t)fp)(rc_v16_as_d(xv[0])[0]), 0.0});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.fd[0] = ((double (*)(double))(uintptr_t)fp)(xmm[0].fd[0]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_D2:
        if (use_v16) emit("xv[0] = rc_v16_from_d((rc_v2d){((double (*)(double, double))(uintptr_t)fp)(rc_v16_as_d(xv[0])[0], rc_v16_as_d(xv[1])[0]), 0.0});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.fd[0] = ((double (*)(double, double))(uintptr_t)fp)(xmm[0].fd[0], xmm[1].fd[0]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_MODF:
        if (use_v16) emit("xv[0] = rc_v16_from_d((rc_v2d){((double (*)(double, uint64_t))(uintptr_t)fp)(rc_v16_as_d(xv[0])[0], r[RDI]), 0.0});%s", use_xh ? " xh[0] = rc_v16_zero();" : "");
        else emit("BbVec rv; memset(&rv, 0, sizeof(rv)); rv.fd[0] = ((double (*)(double, uint64_t))(uintptr_t)fp)(xmm[0].fd[0], r[RDI]); rc_vset(&xmm[0], rv, 16, 1);");
        break;
    case DI_GNM_POP: emit("r[RAX] = (uint32_t)((int32_t (*)(uint64_t, uint32_t))(uintptr_t)fp)(r[RDI], (uint32_t)r[RSI]);"); break;
    case DI_GNM_PS:  emit("r[RAX] = (uint32_t)((int32_t (*)(uint64_t, uint32_t, uint64_t))(uintptr_t)fp)(r[RDI], (uint32_t)r[RSI], r[RDX]);"); break;
    case DI_GNM_VS:  emit("r[RAX] = (uint32_t)((int32_t (*)(uint64_t, uint32_t, uint64_t, uint32_t))(uintptr_t)fp)(r[RDI], (uint32_t)r[RSI], r[RDX], (uint32_t)r[RCX]);"); break;
    default: break;
    }
}

static uint64_t stub_got_offset(uint64_t stub) {
    if (!base || stub + 6 > image_end) return 0;
    const uint8_t *p = (const uint8_t *)(uintptr_t)(base + stub);
    if (p[0] != 0xff || p[1] != 0x25) return 0;
    int32_t disp;
    memcpy(&disp, p + 2, 4);
    return stub + 6 + (uint64_t)(int64_t)disp;
}

/* A call of an import that never returns: nothing after it is this call's fall-through (a
 * function can end with one, data such as a jump table right after it). */
static int no_return(uint64_t off, const BbInsn *in) {
    if (in->mnemonic != M(CALL) || in->op[0].type != OP_IMM) return 0;
    const char *name = import_name(off + (uint64_t)in->op[0].disp);
    return name && (!strcmp(name, "__stack_chk_fail") || !strcmp(name, "abort") || !strcmp(name, "exit") ||
                    !strcmp(name, "_exit"));
}
/* Whether execution can go on to the instruction after this one. */
static int falls_through(uint64_t off, const BbInsn *in) {
    const int m = in->mnemonic;
    return !(m == M(JMP) || m == M(RET) || m == M(INVALID) || m == M(UD2) || m == M(HLT) || no_return(off, in));
}

/* A jump to image offset `t`: a goto inside the function. Out of it: a tail call when the stack is
 * back at the entry (the return address on top), else code of this function elsewhere (a part the
 * compiler moved out, a shared block): the translator runs the rest, the function's return address
 * at entry_rsp (rc->bail). */
static void jump(Range f, uint64_t t, int unconditional) {
    if (t >= f.start && t < f.end) emit("goto L_%" PRIx64 ";", t);
    else if (is_recompiled(t))
        emit("{ extern RcFn d_%" PRIx64 "; const RcFn fn = d_%" PRIx64 "; " SPILL " " FLAGS_OUT " c->rip = B + 0x%" PRIx64 "ull; if (__builtin_expect(r[RSP] == entry_rsp, 1)) { if (__builtin_expect(fn != 0, 1)) fn(c); else api->tail(c); } else api->bail(c, entry_rsp); return; }", t, t, t);
    else {
        const char *iname = unconditional ? import_name(t) : NULL;
        const uint64_t got = (direct_imports && iname) ? stub_got_offset(t) : 0;
        const DirectImportKind di = got ? direct_import_kind(iname) : DI_NONE;
        if (di == DI_LDIV) {
            emit("/* %s (direct tail) */ { const int64_t qa = (int64_t)r[RDI], qb = (int64_t)r[RSI]; "
                 "if (__builtin_expect(r[RSP] == entry_rsp && qb != 0 && !(qa == INT64_MIN && qb == -1), 1)) { "
                 "r[RAX] = (uint64_t)(qa / qb); r[RDX] = (uint64_t)(qa %% qb); "
                 "const uint64_t ret = %s(r[RSP], 8); r[RSP] += 8; " SPILL " c->rip = ret; return; } "
                 SPILL " " FLAGS_OUT " c->rip = B + 0x%" PRIx64 "ull; "
                 "if (__builtin_expect(r[RSP] == entry_rsp, 1)) api->tail(c); else api->bail(c, entry_rsp); return; }",
                 iname, ld_ret_fn(), t);
        } else if (di != DI_NONE) {
            emit("/* %s (direct tail) */ { extern uint64_t di_%" PRIx64 "; const uint64_t fp = rc_ld_plain(B + 0x%" PRIx64 "ull, 8); "
                 "const uint64_t ok = __atomic_load_n(&di_%" PRIx64 ", __ATOMIC_RELAXED); "
                 "if (__builtin_expect(r[RSP] == entry_rsp && fp && (fp == ok || (api->is_host && api->is_host(fp) && (__atomic_store_n(&di_%" PRIx64 ", fp, __ATOMIC_RELAXED), 1))), 1)) { ",
                 iname, t, got, t, t);
            emit_direct_import_body(di);
            emit(" const uint64_t ret = %s(r[RSP], 8); r[RSP] += 8; " SPILL " c->rip = ret; return; } "
                 SPILL " " FLAGS_OUT " c->rip = B + 0x%" PRIx64 "ull; "
                 "if (__builtin_expect(r[RSP] == entry_rsp, 1)) api->tail(c); else api->bail(c, entry_rsp); return; }",
                 ld_ret_fn(), t);
        } else {
            emit("{ " SPILL " " FLAGS_OUT " c->rip = B + 0x%" PRIx64 "ull; if (__builtin_expect(r[RSP] == entry_rsp, 1)) api->tail(c); else api->bail(c, entry_rsp); return; }", t);
        }
    }
}

/* The instruction in the interpreter: state spilled, flags in cpu->flags; an unexpected next rip
 * dispatches. Also the slow path of translations (division faults). */
static void emit_interp(uint64_t off, const BbInsn *in, int slow_path) {
    emit("/* %s */ { " SPILL " " FLAGS_OUT " c->rip = B + 0x%" PRIx64 "ull; const uint64_t n = api->step(c); %s fl = c->flags;"
         " if (__builtin_expect(n != B + 0x%" PRIx64 "ull, 0)) { dn = n; goto L_dispatch; } }",
         ZydisMnemonicGetString((ZydisMnemonic)in->mnemonic), off, slow_path ? RELOAD_IF : RELOAD, off + in->length);
}

static int translate_string(const BbInsn *in);
static int translate_vector(uint64_t off, const BbInsn *in);
static int translate_bits(uint64_t off, const BbInsn *in);
static int translate_shift_mul(uint64_t off, const BbInsn *in);
static int translate_extra(uint64_t off, const BbInsn *in);
static int translate_atomic(uint64_t off, const BbInsn *in);

/* One instruction natively; 0: it goes to the interpreter. */
static int translate(Range f, uint64_t off, const BbInsn *in, uint64_t *stats) {
    const uint64_t next = off + in->length;
    const int m = in->mnemonic;
    const BbOp *d = &in->op[0], *s = &in->op[1];
    Str a, b, w;
    if (!in->lock && translate_string(in)) return 1;
    if (in->rep || in->repne) return 0;
    if (in->lock || m == M(XADD) || m == M(CMPXCHG)) return translate_atomic(off, in);
    const int cc = cc_of(m);
    if (cc >= 0 && cc < 16) { /* jcc */
        if (d->type != OP_IMM) return 0;
        emit("if (" COND ") ", cc);
        jump(f, off + (uint64_t)d->disp, 0);
        emit("\n");
        return 1;
    }
    if (cc >= 16 && cc < 32) { /* setcc */
        if (!write_op(off, in, d, str(COND, cc - 16).s, &w)) return 0;
        emit("%s\n", w.s);
        return 1;
    }
    if (cc >= 32) { /* cmovcc */
        if (!gpr(d) || !read_op(off, in, s, d->size, &b) || !write_op(off, in, d, b.s, &w)) return 0;
        emit("if (" COND ") { %s }", cc - 32, w.s);
        if (d->size == 4) emit(" else { r[%d] = (uint32_t)r[%d]; }", d->reg, d->reg);
        emit("\n");
        return 1;
    }
    if (bbcpu_is_tcb_load(in)) { /* mov reg, fs:[0] (the loader makes it a gs load): the TCB */
        emit("r[%d] = c->tcb;\n", d->reg);
        return 1;
    }
    switch (m) {
    case M(NOP): case M(ENDBR64): case M(PAUSE): case M(LFENCE): case M(SFENCE):
    case M(PREFETCHNTA): case M(PREFETCHT0): case M(PREFETCHT1): case M(PREFETCHT2):
    case M(PREFETCHW): case M(PREFETCH): case M(CLFLUSH): case M(CLDEMOTE):
        emit("/* %s */\n", ZydisMnemonicGetString((ZydisMnemonic)m));
        return 1;
    case M(MFENCE):
        emit("__atomic_thread_fence(__ATOMIC_SEQ_CST);\n");
        return 1;
    case M(UD2): case M(HLT):
        emit("{ " SPILL " " FLAGS_OUT " c->rip = B + 0x%" PRIx64 "ull; api->step(c); __builtin_trap(); }\n", off);
        return 1;
    case M(CLD):
        emit("fl &= ~(uint64_t)F_DF; c->flags = fl;\n");
        return 1;
    case M(STD):
        emit("fl |= F_DF; c->flags = fl;\n");
        return 1;
    case M(MOV):
        if (d->type == OP_REG && d->kind != RK_GPR) return 0;
        if (s->type == OP_REG && s->kind != RK_GPR) return 0;
        if (!read_op(off, in, s, d->size, &b) || !write_op(off, in, d, b.s, &w)) return 0;
        emit("%s\n", w.s);
        return 1;
    case M(MOVZX):
        if (!gpr(d) || !read_op(off, in, s, s->size, &b) || !write_op(off, in, d, b.s, &w)) return 0;
        emit("%s\n", w.s);
        return 1;
    case M(MOVSX): case M(MOVSXD): {
        if (!gpr(d) || !read_op(off, in, s, s->size, &b)) return 0;
        static const char *const ext[9] = {0, "int8_t", "int16_t", 0, "int32_t", 0, 0, 0, "int64_t"};
        if (!ext[s->size]) return 0;
        const Str v = str("(uint64_t)(int64_t)(%s)(%s)", ext[s->size], b.s);
        if (!write_op(off, in, d, v.s, &w)) return 0;
        emit("%s\n", w.s);
        return 1;
    }
    case M(LEA): {
        int stack;
        if (!gpr(d) || s->type != OP_AGEN || !address(off, in, s, &a, &stack)) return 0;
        if (!write_op(off, in, d, str("%s & 0x%" PRIx64 "ull", a.s, mask(d->size)).s, &w)) return 0;
        emit("%s\n", w.s);
        return 1;
    }
    case M(ADD): case M(SUB): case M(CMP): case M(AND): case M(OR): case M(XOR): case M(TEST): {
        const int size = d->size;
        if (!(gpr(d) || d->type == OP_MEM)) return 0;
        if (m == M(XOR) && is_gpr_self_xor(in)) {
            if (!write_op(off, in, d, "v", &w)) return 0;
            emit("{ const uint64_t v = 0; @Ffk = FK_LOGIC; fa = 0; fb = 0; fr = 0; fz = %d; @f %s }\n",
                 size, w.s);
            return 1;
        }
        if (!read_op(off, in, s, size, &b)) return 0;
        const int kind = m == M(ADD) ? 1 : (m == M(SUB) || m == M(CMP)) ? 2 : 3;
        const char *op = m == M(ADD) ? "+" : (m == M(SUB) || m == M(CMP)) ? "-" : (m == M(OR)) ? "|" : (m == M(XOR)) ? "^" : "&";
        emit("{ ");
        Str da;
        int stack = 0;
        if (d->type == OP_MEM) { /* read-modify-write: the address once */
            if (!address(off, in, d, &da, &stack)) return 0;
            emit("const uint64_t ea = %s; const uint64_t a = %s(ea, %d); ", da.s, ld_fn(stack, 0), size);
        } else {
            if (!read_op(off, in, d, size, &a)) return 0;
            emit("const uint64_t a = %s; ", a.s);
        }
        emit("const uint64_t b = %s; const uint64_t v = (a %s b) & 0x%" PRIx64 "ull; ", b.s, op, mask(size));
        emit("@Ffk = %s; fa = a; fb = b; fr = v; fz = %d; @f ", kind == 1 ? "FK_ADD" : kind == 2 ? "FK_SUB" : "FK_LOGIC", size);
        if (m != M(CMP) && m != M(TEST)) {
            if (d->type == OP_MEM) emit("%s(ea, %d, v);", st_fn(stack), size);
            else {
                if (!write_op(off, in, d, "v", &w)) return 0;
                emit("%s", w.s);
            }
        }
        emit(" }\n");
        return 1;
    }
    case M(INC): case M(DEC): case M(NEG): case M(NOT): {
        const int size = d->size;
        emit("{ ");
        Str da;
        int stack = 0;
        if (d->type == OP_MEM) {
            if (!address(off, in, d, &da, &stack)) return 0;
            emit("const uint64_t ea = %s; const uint64_t a = %s(ea, %d); ", da.s, ld_fn(stack, 0), size);
        } else if (gpr(d)) {
            if (!read_op(off, in, d, size, &a)) return 0;
            emit("const uint64_t a = %s; ", a.s);
        } else {
            return 0;
        }
        const char *calc = m == M(INC) ? "a + 1" : m == M(DEC) ? "a - 1" : m == M(NEG) ? "0 - a" : "~a";
        emit("const uint64_t v = (%s) & 0x%" PRIx64 "ull; ", calc, mask(size));
        if (m == M(INC) || m == M(DEC)) emit("@Ffcf = " COND "; fk = %s; fa = a; fb = 1; fr = v; fz = %d; @f ", 2, m == M(INC) ? "FK_INC" : "FK_DEC", size);
        if (m == M(NEG)) emit("@Ffk = FK_SUB; fa = 0; fb = a; fr = v; fz = %d; @f ", size);
        if (d->type == OP_MEM) emit("%s(ea, %d, v);", st_fn(stack), size);
        else {
            if (!write_op(off, in, d, "v", &w)) return 0;
            emit("%s", w.s);
        }
        emit(" }\n");
        return 1;
    }
    case M(PUSH):
        if (d->size == 2) return 0;
        if (d->type == OP_REG && d->kind != RK_GPR) return 0;
        if (!read_op(off, in, d, 8, &b)) return 0;
        if (d->type == OP_IMM) b = str("0x%" PRIx64 "ull", (uint64_t)d->disp);
        emit("{ const uint64_t v = %s; r[RSP] -= 8; %s(r[RSP], 8, v); }\n", b.s, cs_st_fn());
        return 1;
    case M(POP):
        if (!gpr(d) || d->size != 8) return 0;
        emit("{ const uint64_t v = %s(r[RSP], 8); r[RSP] += 8; r[%d] = v; }\n", cs_ld_fn(), d->reg);
        return 1;
    case M(LEAVE):
        emit("r[RSP] = r[RBP]; r[RBP] = %s(r[RSP], 8); r[RSP] += 8;\n", cs_ld_fn());
        return 1;
    case M(JMP):
        if (d->type == OP_IMM) {
            jump(f, off + (uint64_t)d->disp, 1);
            emit("\n");
            return 1;
        }
        if (!read_op(off, in, d, 8, &b)) return 0;
        emit("{ dn = %s; goto L_dispatch; }\n", b.s);
        ++stats[1];
        return 1;
    case M(CALL): {
        const int noret = no_return(off, in);
        if (d->type == OP_IMM) {
            /* A recompiled callee directly, when the program filled its slot (the game: the ones it
             * runs; the replay leaves them empty and answers each call from the record). */
            const uint64_t t = off + (uint64_t)d->disp;
            if (annotation(t)) emit("/* %s */ ", annotation(t));
            if (is_recompiled(t)) {
                const int cs_ok = !snippet_mode && !trace_points && bbrecomp_has_cs_verified(t);
                const int nv_ok = !snippet_mode && !trace_points && bbrecomp_has_no_vec_verified(t);
                if (cs_ok && nv_ok && !noret) {
                    ++cs_calls_preserved;
                    ++no_vec_calls_preserved;
                    emit("{ extern RcFn d_%" PRIx64 "; const RcFn fn = d_%" PRIx64 "; @s if (__builtin_expect(fn != 0, 1)) { c->r[RSP] -= 8; %s(c->r[RSP], 8, B + 0x%" PRIx64
                         "ull); c->rip = B + 0x%" PRIx64 "ull; fn(c); } else { @v api->call(c, B + 0x%" PRIx64 "ull, B + 0x%" PRIx64
                         "ull); @c @V } @M fl = c->flags; fk = FK_CPU; }\n", t, t, st_ret_fn(), next, t, t, next);
                } else if (nv_ok && !noret) {
                    ++no_vec_calls_preserved;
                    emit("{ extern RcFn d_%" PRIx64 "; const RcFn fn = d_%" PRIx64 "; @s if (__builtin_expect(fn != 0, 1)) { c->r[RSP] -= 8; %s(c->r[RSP], 8, B + 0x%" PRIx64
                         "ull); c->rip = B + 0x%" PRIx64 "ull; fn(c); } else { @v api->call(c, B + 0x%" PRIx64 "ull, B + 0x%" PRIx64
                         "ull); @V } @N fl = c->flags; fk = FK_CPU; }\n", t, t, st_ret_fn(), next, t, t, next);
                } else if (cs_ok) {
                    ++cs_calls_preserved;
                    emit("{ extern RcFn d_%" PRIx64 "; const RcFn fn = d_%" PRIx64 "; " SPILL " if (__builtin_expect(fn != 0, 1)) { c->r[RSP] -= 8; %s(c->r[RSP], 8, B + 0x%" PRIx64
                         "ull); c->rip = B + 0x%" PRIx64 "ull; fn(c); } else { api->call(c, B + 0x%" PRIx64 "ull, B + 0x%" PRIx64
                         "ull); %s } %s }\n", t, t, st_ret_fn(), next, t, t, next,
                         noret ? "" : "@c",
                         noret ? "__builtin_trap();" : "@K fl = c->flags; fk = FK_CPU;");
                } else {
                    emit("{ extern RcFn d_%" PRIx64 "; const RcFn fn = d_%" PRIx64 "; " SPILL " if (__builtin_expect(fn != 0, 1)) { c->r[RSP] -= 8; %s(c->r[RSP], 8, B + 0x%" PRIx64
                         "ull); c->rip = B + 0x%" PRIx64 "ull; fn(c); } else api->call(c, B + 0x%" PRIx64 "ull, B + 0x%" PRIx64
                         "ull); %s }\n", t, t, st_ret_fn(), next, t, t, next,
                         noret ? "__builtin_trap();" : RELOAD " fl = c->flags; fk = FK_CPU;");
                }
                return 1;
            }
            const char *iname = import_name(t);
            const uint64_t got = (direct_imports && iname) ? stub_got_offset(t) : 0;
            const DirectImportKind di = got ? direct_import_kind(iname) : DI_NONE;
            if (di != DI_NONE) {
                emit("/* %s (direct) */ ", iname);
                if (di == DI_LDIV) {
                    emit("{ const int64_t qa = (int64_t)r[RDI], qb = (int64_t)r[RSI]; "
                         "if (__builtin_expect(qb != 0 && !(qa == INT64_MIN && qb == -1), 1)) { "
                         "r[RAX] = (uint64_t)(qa / qb); r[RDX] = (uint64_t)(qa %% qb); } else { "
                         SPILL " api->call(c, B + 0x%" PRIx64 "ull, B + 0x%" PRIx64 "ull); " RELOAD_IF " fl = c->flags; } fk = FK_CPU; }\n", t, next);
                    return 1;
                }
                emit("{ extern uint64_t di_%" PRIx64 "; const uint64_t fp = rc_ld_plain(B + 0x%" PRIx64 "ull, 8); "
                     "const uint64_t ok = __atomic_load_n(&di_%" PRIx64 ", __ATOMIC_RELAXED); "
                     "if (__builtin_expect(fp && (fp == ok || (api->is_host && api->is_host(fp) && (__atomic_store_n(&di_%" PRIx64 ", fp, __ATOMIC_RELAXED), 1))), 1)) { ",
                     t, got, t, t);
                emit_direct_import_body(di);
                emit(" } else { " SPILL " api->call(c, B + 0x%" PRIx64 "ull, B + 0x%" PRIx64 "ull); " RELOAD_IF " fl = c->flags; } fk = FK_CPU; }\n", t, next);
                return 1;
            }
            b = str("B + 0x%" PRIx64 "ull", t);
            if (iname) emit("/* %s */ ", iname);
        } else if (!read_op(off, in, d, 8, &b)) {
            return 0;
        }
        emit("{ const uint64_t t = %s; " SPILL " api->call(c, t, B + 0x%" PRIx64 "ull); %s }\n",
             b.s, next, noret ? "__builtin_trap();" : RELOAD " fl = c->flags; fk = FK_CPU;");
        return 1;
    }
    case M(RET): {
        const uint64_t pop = 8 + (in->count && d->type == OP_IMM ? (uint64_t)d->disp : 0);
        emit("{ const uint64_t t = %s(r[RSP], 8); r[RSP] += %" PRIu64 "; " SPILL " c->rip = t; return; }\n", ld_ret_fn(), pop);
        return 1;
    }
    default:
        return translate_shift_mul(off, in) || translate_extra(off, in) || translate_bits(off, in) || translate_vector(off, in);
    }
}


/* String moves and stores (movs/stos, with optional rep/repne). */
static int translate_string(const BbInsn *in) {
    const int m = in->mnemonic;
    int size = 0, is_stos = 0;
    switch (m) {
    case M(MOVSB): size = 1; break;
    case M(MOVSW): size = 2; break;
    case M(MOVSD):
        if ((in->count && in->op[0].type == OP_REG && in->op[0].kind == RK_VEC) ||
            (in->count >= 2 && in->op[1].type == OP_REG && in->op[1].kind == RK_VEC))
            return 0;
        size = 4;
        break;
    case M(MOVSQ): size = 8; break;
    case M(STOSB): size = 1; is_stos = 1; break;
    case M(STOSW): size = 2; is_stos = 1; break;
    case M(STOSD): size = 4; is_stos = 1; break;
    case M(STOSQ): size = 8; is_stos = 1; break;
    default: return 0;
    }
    const int repeat = in->rep || in->repne;
    if (!is_stos) {
        if (!repeat) {
            emit("{ const int64_t step = (fl & F_DF) ? -%d : %d; "
                 "%s(r[RDI], %d, %s(r[RSI], %d)); r[RSI] += step; r[RDI] += step; }\n",
                 size, size, st_fn(0), size, ld_fn(0, 0), size);
        } else {
            emit("{ const int64_t step = (fl & F_DF) ? -%d : %d; uint64_t cnt = r[RCX]; "
                 "if (step > 0 && cnt > 16 && cnt <= (1ull << 30)) { "
                 "const uint64_t sp = r[RSI], dp = r[RDI], bytes = cnt * %d; "
                 "if (dp + bytes <= sp || sp + bytes <= dp || dp <= sp) { "
                 "%smemmove((void *)dp, (const void *)sp, bytes);%s "
                 "r[RSI] = sp + bytes; r[RDI] = dp + bytes; r[RCX] = 0; cnt = 0; } } "
                 "if (cnt) { while (cnt) { %s(r[RDI], %d, %s(r[RSI], %d)); "
                 "r[RSI] += step; r[RDI] += step; --cnt; } r[RCX] = 0; } }\n",
                 size, size, size,
                 func_ordered ? "bb_fence_store(); " : "",
                 func_ordered ? " bb_fence_load();" : "",
                 st_fn(0), size, ld_fn(0, 0), size);
        }
    } else {
        if (!repeat) {
            emit("{ const int64_t step = (fl & F_DF) ? -%d : %d; "
                 "%s(r[RDI], %d, r[RAX]); r[RDI] += step; }\n",
                 size, size, st_fn(0), size);
        } else if (size == 1) {
            emit("{ const int64_t step = (fl & F_DF) ? -1 : 1; uint64_t cnt = r[RCX]; "
                 "if (step > 0 && cnt > 16) { %s"
                 "memset((void *)r[RDI], (int)(r[RAX] & 0xff), cnt); "
                 "r[RDI] += cnt; r[RCX] = 0; cnt = 0; } "
                 "if (cnt) { while (cnt) { %s(r[RDI], 1, r[RAX]); r[RDI] += step; --cnt; } r[RCX] = 0; } }\n",
                 func_ordered ? "bb_fence_store(); " : "", st_fn(0));
        } else {
            emit("{ const int64_t step = (fl & F_DF) ? -%d : %d; uint64_t cnt = r[RCX]; "
                 "if (cnt) { while (cnt) { %s(r[RDI], %d, r[RAX]); r[RDI] += step; --cnt; } r[RCX] = 0; } }\n",
                 size, size, st_fn(0), size);
        }
    }
    return 1;
}

/* ---- vector instructions (as src/cpu/interp_vec.c does them) ---- */

/* The vector registers the function being generated keeps in locals (xmm[], see generate): the
 * ones its instructions name. A translation that reaches another is a generator bug. */
static uint32_t vused;
static int vlocal(int reg) {
    if (reg < 0 || reg > 15 || !(vused >> reg & 1)) {
        fprintf(stderr, "bbrecomp: xmm%d is not kept in a local\n", reg);
        exit(1);
    }
    return reg;
}
static int vreg(const BbOp *op) { return op->type == OP_REG && op->kind == RK_VEC && vlocal(op->reg) >= 0; }
static int vwidth(const BbInsn *in) { return in->vex && in->vl ? in->vl : 16; }

/* A vector operand's value (a BbVec expression; wraps xv[] when use_v16 is active). */
static int vread(uint64_t off, const BbInsn *in, const BbOp *op, Str *v) {
    if (vreg(op)) {
        *v = use_v16 ? str("rc_v16_to_vec(xv[%d])", op->reg) : str("xmm[%d]", op->reg);
        return 1;
    }
    if (op->type == OP_MEM) {
        Str a;
        int stack;
        if (!address(off, in, op, &a, &stack)) return 0;
        const char *fn = vld_op_fn(off, in, op, stack);
        *v = use_v16 ? str("rc_v16_to_vec(%s(%s, %d))", fn, a.s, op->size)
                     : str("%s(%s, %d)", fn, a.s, op->size);
        return 1;
    }
    if (gpr(op)) {
        Str g;
        if (!read_op(off, in, op, 8, &g)) return 0;
        *v = str("rc_vgpr(%s)", g.s);
        return 1;
    }
    return 0;
}

/* A statement writing BbVec `v` (`bytes` of it to a register; converts to xv[] when use_v16 is active). */
static int vwrite(uint64_t off, const BbInsn *in, const BbOp *op, const char *v, int bytes, Str *s) {
    if (vreg(op)) {
        if (use_v16) {
            if (use_xh) *s = str("xv[%d] = rc_v16_from_vec(%s); xh[%d] = rc_v16_zero();", op->reg, v, op->reg);
            else *s = str("xv[%d] = rc_v16_from_vec(%s);", op->reg, v);
        } else {
            *s = str("rc_vset(&xmm[%d], %s, %d, %d);", op->reg, v, bytes, in->vex ? 1 : 0);
        }
        return 1;
    }
    if (op->type == OP_MEM) {
        Str a;
        int stack;
        if (!address(off, in, op, &a, &stack)) return 0;
        *s = use_v16 ? str("%s(%s, %d, rc_v16_from_vec(%s));", vst_fn(stack), a.s, op->size, v)
                     : str("%s(%s, %d, %s);", vst_fn(stack), a.s, op->size, v);
        return 1;
    }
    return 0;
}

/* Native 128-bit rc_v4u operand reader/writer (used when use_v16 == 1). */
static int v16read(uint64_t off, const BbInsn *in, const BbOp *op, Str *v) {
    if (vreg(op)) { *v = str("xv[%d]", op->reg); return 1; }
    if (op->type == OP_MEM) {
        Str a;
        int stack;
        if (!address(off, in, op, &a, &stack)) return 0;
        *v = str("%s(%s, %d)", vld_op_fn(off, in, op, stack), a.s, op->size);
        return 1;
    }
    if (gpr(op)) {
        Str g;
        if (!read_op(off, in, op, 8, &g)) return 0;
        *v = str("rc_v16_gpr(%s)", g.s);
        return 1;
    }
    return 0;
}

static int v16write(uint64_t off, const BbInsn *in, const BbOp *op, const char *v, Str *s) {
    if (vreg(op)) {
        if (use_xh && in->vex) *s = str("xv[%d] = %s; xh[%d] = rc_v16_zero();", op->reg, v, op->reg);
        else *s = str("xv[%d] = %s;", op->reg, v);
        return 1;
    }
    if (op->type == OP_MEM) {
        Str a;
        int stack;
        if (!address(off, in, op, &a, &stack)) return 0;
        *s = str("%s(%s, %d, %s);", vst_fn(stack), a.s, op->size, v);
        return 1;
    }
    return 0;
}

typedef struct { const BbOp *dst, *s1, *s2, *imm; } VOps;
static VOps vops3(const BbInsn *in) {
    VOps o = {&in->op[0], NULL, NULL, NULL};
    if (in->vex && in->count >= 3 && in->op[2].type != OP_IMM) {
        o.s1 = &in->op[1]; o.s2 = &in->op[2];
        if (in->count >= 4 && in->op[3].type == OP_IMM) o.imm = &in->op[3];
    } else {
        o.s1 = &in->op[0]; o.s2 = &in->op[1];
        if (in->count >= 3 && in->op[2].type == OP_IMM) o.imm = &in->op[2];
    }
    return o;
}
static VOps vops1(const BbInsn *in) {
    VOps o = {&in->op[0], NULL, NULL, NULL};
    int last = in->count - 1;
    if (in->op[last].type == OP_IMM) { o.imm = &in->op[last]; --last; }
    o.s2 = &in->op[last];
    o.s1 = &in->op[0];
    return o;
}

/* Two sources, a lane loop, the destination: `body` sets rr from a and b (i: the lane). */
static int vbinary(uint64_t off, const BbInsn *in, int lanes, int bytes, int zero, const char *body) {
    const VOps o = vops3(in);
    Str a, b, w;
    if (!vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", bytes, &w)) return 0;
    emit("{ const BbVec a = %s, b = %s; BbVec rr = a; %s for (int i = 0; i < %d; ++i) { %s } %s }\n", a.s, b.s,
         zero ? "memset(&rr, 0, sizeof(rr));" : "", lanes, body, w.s);
    return 1;
}

static int translate_vector_v16_256(uint64_t off, const BbInsn *in) {
    const int m = in->mnemonic;
    Str a, b, ad, s;
    int stack = 0;
    /* Handle zero-idiom YMM (Phase 4a, !use_xh) and VZEROUPPER/VZEROALL in both modes. */
    if (m == M(VZEROUPPER)) {
        emit("{");
        for (int k = 0; k < 16; ++k) {
            if (use_xh && (vused >> k & 1)) emit(" xh[%d] = rc_v16_zero();", k);
            else emit(" c->v[%d].q[2] = 0; c->v[%d].q[3] = 0;", k, k);
        }
        emit(" }\n");
        return 1;
    }
    if (m == M(VZEROALL)) {
        emit("{");
        for (int k = 0; k < 16; ++k) {
            if (vused >> k & 1) {
                emit(" xv[%d] = rc_v16_zero();", k);
                if (use_xh) emit(" xh[%d] = rc_v16_zero();", k);
            } else {
                emit(" memset(&c->v[%d], 0, 32);", k);
            }
        }
        emit(" }\n");
        return 1;
    }
    if (!use_xh) {
        /* Phase 4a: provably-zero YMM self-xor and 32B stores of zeroed YMM registers. */
        if ((m == M(VXORPS) || m == M(VXORPD) || m == M(VPXOR)) && is_vec_self_xor(in) && vreg(&in->op[0])) {
            emit("xv[%d] = rc_v16_zero();\n", in->op[0].reg);
            return 1;
        }
        switch (m) {
        case M(VMOVAPS): case M(VMOVUPS): case M(VMOVAPD): case M(VMOVUPD):
        case M(VMOVDQA): case M(VMOVDQU): case M(VMOVNTPS): case M(VMOVNTDQ): case M(VMOVNTPD):
            if (in->op[0].type == OP_MEM && in->op[0].size == 32 && vreg(&in->op[1])) {
                if (!address(off, in, &in->op[0], &ad, &stack)) return 0;
                emit("%s(%s, rc_v16_zero(), rc_v16_zero());\n", vst32_fn(stack), ad.s);
                return 1;
            }
            break;
        default:
            break;
        }
        return 0;
    }
    /* Phase 4b: split-lane 256-bit VEX (xv[k], xh[k]). */
    switch (m) {
    case M(VMOVAPS): case M(VMOVUPS): case M(VMOVAPD): case M(VMOVUPD):
    case M(VMOVDQA): case M(VMOVDQU): case M(VLDDQU):
    case M(VMOVNTPS): case M(VMOVNTDQ): case M(VMOVNTPD): case M(VMOVNTDQA):
        if (vreg(&in->op[0]) && vreg(&in->op[1])) {
            emit("{ const rc_v4u vl = xv[%d], vh = xh[%d]; xv[%d] = vl; xh[%d] = vh; }\n",
                 in->op[1].reg, in->op[1].reg, in->op[0].reg, in->op[0].reg);
            return 1;
        }
        if (vreg(&in->op[0]) && in->op[1].type == OP_MEM && in->op[1].size == 32) {
            if (!address(off, in, &in->op[1], &ad, &stack)) return 0;
            emit("{ rc_v4u vl, vh; %s(%s, &vl, &vh); xv[%d] = vl; xh[%d] = vh; }\n",
                 vld32_op_fn(off, in, &in->op[1], stack), ad.s, in->op[0].reg, in->op[0].reg);
            return 1;
        }
        if (in->op[0].type == OP_MEM && in->op[0].size == 32 && vreg(&in->op[1])) {
            if (!address(off, in, &in->op[0], &ad, &stack)) return 0;
            emit("%s(%s, xv[%d], xh[%d]);\n", vst32_fn(stack), ad.s, in->op[1].reg, in->op[1].reg);
            return 1;
        }
        return 0;
    case M(VINSERTF128): case M(VINSERTI128): {
        if (in->count < 4 || in->op[3].type != OP_IMM || !vreg(&in->op[0]) || !vreg(&in->op[1])) return 0;
        if (!v16read(off, in, &in->op[2], &b)) return 0;
        if (in->op[3].disp & 1)
            emit("{ const rc_v4u vl = xv[%d], vh = %s; xv[%d] = vl; xh[%d] = vh; }\n",
                 in->op[1].reg, b.s, in->op[0].reg, in->op[0].reg);
        else
            emit("{ const rc_v4u vl = %s, vh = xh[%d]; xv[%d] = vl; xh[%d] = vh; }\n",
                 b.s, in->op[1].reg, in->op[0].reg, in->op[0].reg);
        return 1;
    }
    case M(VEXTRACTF128): case M(VEXTRACTI128): {
        if (in->count < 3 || in->op[2].type != OP_IMM || !vreg(&in->op[1])) return 0;
        const Str src = (in->op[2].disp & 1) ? str("xh[%d]", in->op[1].reg) : str("xv[%d]", in->op[1].reg);
        if (!v16write(off, in, &in->op[0], src.s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VBROADCASTF128): case M(VBROADCASTI128): {
        if (!vreg(&in->op[0]) || in->op[1].type != OP_MEM || in->op[1].size != 16) return 0;
        if (!address(off, in, &in->op[1], &ad, &stack)) return 0;
        emit("{ const rc_v4u vl = %s(%s, 16); xv[%d] = vl; xh[%d] = vl; }\n",
             vld_op_fn(off, in, &in->op[1], stack), ad.s, in->op[0].reg, in->op[0].reg);
        return 1;
    }
    case M(VPERM2F128): case M(VPERM2I128): {
        if (in->count < 4 || in->op[3].type != OP_IMM || !vreg(&in->op[0]) || !vreg(&in->op[1])) return 0;
        const int imm = (int)in->op[3].disp;
        const int s0 = imm & 0xf, s1 = (imm >> 4) & 0xf;
        const char *e0 = (s0 & 8) ? "rc_v16_zero()" : (s0 & 2) ? ((s0 & 1) ? "bh" : "bl") : ((s0 & 1) ? "ah" : "al");
        const char *e1 = (s1 & 8) ? "rc_v16_zero()" : (s1 & 2) ? ((s1 & 1) ? "bh" : "bl") : ((s1 & 1) ? "ah" : "al");
        if (vreg(&in->op[2])) {
            emit("{ const rc_v4u al = xv[%d], ah = xh[%d], bl = xv[%d], bh = xh[%d]; "
                 "const rc_v4u rl = %s, rh = %s; xv[%d] = rl; xh[%d] = rh; }\n",
                 in->op[1].reg, in->op[1].reg, in->op[2].reg, in->op[2].reg,
                 e0, e1, in->op[0].reg, in->op[0].reg);
            return 1;
        }
        if (in->op[2].type == OP_MEM && in->op[2].size == 32) {
            if (!address(off, in, &in->op[2], &ad, &stack)) return 0;
            emit("{ const rc_v4u al = xv[%d], ah = xh[%d]; rc_v4u bl, bh; %s(%s, &bl, &bh); "
                 "const rc_v4u rl = %s, rh = %s; xv[%d] = rl; xh[%d] = rh; }\n",
                 in->op[1].reg, in->op[1].reg, vld32_op_fn(off, in, &in->op[2], stack), ad.s,
                 e0, e1, in->op[0].reg, in->op[0].reg);
            return 1;
        }
        return 0;
    }
    case M(VXORPS): case M(VXORPD): case M(VPXOR):
        if (is_vec_self_xor(in) && vreg(&in->op[0])) {
            emit("xv[%d] = rc_v16_zero(); xh[%d] = rc_v16_zero();\n", in->op[0].reg, in->op[0].reg);
            return 1;
        }
        /* fall through */
    case M(VHADDPS):
    case M(VORPS): case M(VORPD): case M(VPOR):
    case M(VANDPS): case M(VANDPD): case M(VPAND):
    case M(VANDNPS): case M(VANDNPD): case M(VPANDN):
    case M(VADDPS): case M(VADDPD): case M(VSUBPS): case M(VSUBPD):
    case M(VMULPS): case M(VMULPD): case M(VDIVPS): case M(VDIVPD):
    case M(VMAXPS): case M(VMAXPD): case M(VMINPS): case M(VMINPD): {
        const VOps o = vops3(in);
        if (!vreg(o.dst) || !vreg(o.s1)) return 0;
        const char *fn = (m == M(VXORPS) || m == M(VXORPD) || m == M(VPXOR)) ? "rc_v16_xor"
                       : (m == M(VORPS) || m == M(VORPD) || m == M(VPOR)) ? "rc_v16_or"
                       : (m == M(VANDPS) || m == M(VANDPD) || m == M(VPAND)) ? "rc_v16_and"
                       : (m == M(VANDNPS) || m == M(VANDNPD) || m == M(VPANDN)) ? "rc_v16_andn"
                       : m == M(VHADDPS) ? "rc_v16_haddps"
                       : m == M(VADDPS) ? "rc_v16_addps" : m == M(VADDPD) ? "rc_v16_addpd"
                       : m == M(VSUBPS) ? "rc_v16_subps" : m == M(VSUBPD) ? "rc_v16_subpd"
                       : m == M(VMULPS) ? "rc_v16_mulps" : m == M(VMULPD) ? "rc_v16_mulpd"
                       : m == M(VDIVPS) ? "rc_v16_divps" : m == M(VDIVPD) ? "rc_v16_divpd"
                       : m == M(VMAXPS) ? "rc_v16_maxps" : m == M(VMAXPD) ? "rc_v16_maxpd"
                       : m == M(VMINPS) ? "rc_v16_minps" : "rc_v16_minpd";
        if (vreg(o.s2)) {
            emit("{ const rc_v4u rl = %s(xv[%d], xv[%d]), rh = %s(xh[%d], xh[%d]); xv[%d] = rl; xh[%d] = rh; }\n",
                 fn, o.s1->reg, o.s2->reg, fn, o.s1->reg, o.s2->reg, o.dst->reg, o.dst->reg);
            return 1;
        }
        if (o.s2->type == OP_MEM && o.s2->size == 32) {
            if (!address(off, in, o.s2, &ad, &stack)) return 0;
            emit("{ const rc_v4u al = xv[%d], ah = xh[%d]; rc_v4u bl, bh; %s(%s, &bl, &bh); "
                 "xv[%d] = %s(al, bl); xh[%d] = %s(ah, bh); }\n",
                 o.s1->reg, o.s1->reg, vld32_op_fn(off, in, o.s2, stack), ad.s,
                 o.dst->reg, fn, o.dst->reg, fn);
            return 1;
        }
        return 0;
    }
    case M(VMOVSHDUP): case M(VCVTDQ2PS): case M(VCVTTPS2DQ): {
        if (!vreg(&in->op[0])) return 0;
        const char *fn = m == M(VMOVSHDUP) ? "rc_v16_movshdup"
                       : m == M(VCVTDQ2PS) ? "rc_v16_cvtdq2ps" : "rc_v16_cvttps2dq";
        if (vreg(&in->op[1])) {
            emit("{ const rc_v4u rl = %s(xv[%d]), rh = %s(xh[%d]); xv[%d] = rl; xh[%d] = rh; }\n",
                 fn, in->op[1].reg, fn, in->op[1].reg, in->op[0].reg, in->op[0].reg);
            return 1;
        }
        if (in->op[1].type == OP_MEM && in->op[1].size == 32) {
            if (!address(off, in, &in->op[1], &ad, &stack)) return 0;
            emit("{ rc_v4u bl, bh; %s(%s, &bl, &bh); xv[%d] = %s(bl); xh[%d] = %s(bh); }\n",
                 vld32_op_fn(off, in, &in->op[1], stack), ad.s, in->op[0].reg, fn, in->op[0].reg, fn);
            return 1;
        }
        return 0;
    }
    case M(VBLENDVPS): {
        const VOps o = vops3(in);
        if (in->count != 4 || !vreg(o.dst) || !vreg(o.s1) || !vreg(&in->op[3])) return 0;
        const int mask = in->op[3].reg;
        if (vreg(o.s2)) {
            emit("{ const rc_v4u bl = xv[%d], bh = xh[%d]; ", o.s2->reg, o.s2->reg);
        } else if (o.s2->type == OP_MEM && o.s2->size == 32) {
            if (!address(off, in, o.s2, &ad, &stack)) return 0;
            emit("{ rc_v4u bl, bh; %s(%s, &bl, &bh); ", vld32_op_fn(off, in, o.s2, stack), ad.s);
        } else return 0;
        emit("const rc_v4u rl = rc_v16_blendvps(xv[%d], bl, xv[%d]), "
             "rh = rc_v16_blendvps(xh[%d], bh, xh[%d]); xv[%d] = rl; xh[%d] = rh; }\n",
             o.s1->reg, mask, o.s1->reg, mask, o.dst->reg, o.dst->reg);
        return 1;
    }
    case M(VCMPPS): case M(VBLENDPS): case M(VBLENDPD): case M(VSHUFPS): case M(VSHUFPD): {
        const VOps o = vops3(in);
        if (!o.imm || !vreg(o.dst) || !vreg(o.s1)) return 0;
        const int imm = (int)o.imm->disp & (m == M(VCMPPS) ? 31 : 0xff);
        const int imm_lo = (m == M(VBLENDPS)) ? (imm & 0xf)
                         : (m == M(VBLENDPD) || m == M(VSHUFPD)) ? (imm & 0x3) : imm;
        const int imm_hi = (m == M(VBLENDPS)) ? ((imm >> 4) & 0xf)
                         : (m == M(VBLENDPD) || m == M(VSHUFPD)) ? ((imm >> 2) & 0x3) : imm;
        const char *fn = m == M(VCMPPS) ? "rc_v16_cmpps"
                       : m == M(VBLENDPS) ? "rc_v16_blendps" : m == M(VBLENDPD) ? "rc_v16_blendpd"
                       : m == M(VSHUFPS) ? "rc_v16_shufps" : "rc_v16_shufpd";
        if (vreg(o.s2)) {
            emit("{ const rc_v4u rl = %s(xv[%d], xv[%d], %d), rh = %s(xh[%d], xh[%d], %d); xv[%d] = rl; xh[%d] = rh; }\n",
                 fn, o.s1->reg, o.s2->reg, imm_lo, fn, o.s1->reg, o.s2->reg, imm_hi, o.dst->reg, o.dst->reg);
            return 1;
        }
        if (o.s2->type == OP_MEM && o.s2->size == 32) {
            if (!address(off, in, o.s2, &ad, &stack)) return 0;
            emit("{ const rc_v4u al = xv[%d], ah = xh[%d]; rc_v4u bl, bh; %s(%s, &bl, &bh); "
                 "xv[%d] = %s(al, bl, %d); xh[%d] = %s(ah, bh, %d); }\n",
                 o.s1->reg, o.s1->reg, vld32_op_fn(off, in, o.s2, stack), ad.s,
                 o.dst->reg, fn, imm_lo, o.dst->reg, fn, imm_hi);
            return 1;
        }
        return 0;
    }
    default:
        return 0;
    }
    (void)a;
}

static int translate_vector_v16(uint64_t off, const BbInsn *in) {
    const int m = in->mnemonic;
    if (m == M(VZEROUPPER) || m == M(VZEROALL) ||
        m == M(VINSERTF128) || m == M(VINSERTI128) ||
        m == M(VEXTRACTF128) || m == M(VEXTRACTI128) ||
        m == M(VBROADCASTF128) || m == M(VBROADCASTI128) ||
        m == M(VPERM2F128) || m == M(VPERM2I128) ||
        vwidth(in) > 16) {
        return translate_vector_v16_256(off, in);
    }
    Str a, b, mk, s;
    /* Legacy SSE stays on the BbVec path, which preserves upper lanes. */
    if (!in->vex) return 0;
    const char *binary = NULL;
    switch (m) {
    case M(VPMINSB): binary = "rc_v16_pminsb"; break;
    case M(VPMINUB): binary = "rc_v16_pminub"; break;
    case M(VPMINSW): binary = "rc_v16_pminsw"; break;
    case M(VPMINUW): binary = "rc_v16_pminuw"; break;
    case M(VPMINSD): binary = "rc_v16_pminsd"; break;
    case M(VPMINUD): binary = "rc_v16_pminud"; break;
    case M(VPMINSQ): binary = "rc_v16_pminsq"; break;
    case M(VPMINUQ): binary = "rc_v16_pminuq"; break;
    case M(VPMAXSB): binary = "rc_v16_pmaxsb"; break;
    case M(VPMAXUB): binary = "rc_v16_pmaxub"; break;
    case M(VPMAXSW): binary = "rc_v16_pmaxsw"; break;
    case M(VPMAXUW): binary = "rc_v16_pmaxuw"; break;
    case M(VPMAXSD): binary = "rc_v16_pmaxsd"; break;
    case M(VPMAXUD): binary = "rc_v16_pmaxud"; break;
    case M(VPMAXSQ): binary = "rc_v16_pmaxsq"; break;
    case M(VPMAXUQ): binary = "rc_v16_pmaxuq"; break;
    case M(VPCMPGTB): binary = "rc_v16_pcmpgtb"; break;
    case M(VPCMPGTW): binary = "rc_v16_pcmpgtw"; break;
    case M(VPCMPGTD): binary = "rc_v16_pcmpgtd"; break;
    case M(VPCMPGTQ): binary = "rc_v16_pcmpgtq"; break;
    case M(VPUNPCKLBW): binary = "rc_v16_punpcklbw"; break;
    case M(VPUNPCKLWD): binary = "rc_v16_punpcklwd"; break;
    case M(VPUNPCKLDQ): binary = "rc_v16_punpckldq"; break;
    case M(VPUNPCKLQDQ): binary = "rc_v16_punpcklqdq"; break;
    case M(VPUNPCKHBW): binary = "rc_v16_punpckhbw"; break;
    case M(VPUNPCKHWD): binary = "rc_v16_punpckhwd"; break;
    case M(VPUNPCKHDQ): binary = "rc_v16_punpckhdq"; break;
    case M(VPUNPCKHQDQ): binary = "rc_v16_punpckhqdq"; break;
    case M(VHADDPS): binary = "rc_v16_haddps"; break;
    case M(VHSUBPS): binary = "rc_v16_hsubps"; break;
    case M(VHADDPD): binary = "rc_v16_haddpd"; break;
    default: break;
    }
    if (binary) {
        /* EVEX qword min/max exposes k0 even for unmasked operations.
         * Reject active masks and scalar broadcast operands. */
        const int k0 = in->count == 4 && in->op[1].type == OP_REG && in->op[1].kind == RK_OTHER &&
                       in->op[1].reg == (ZYDIS_REGISTER_K0 & 0xff);
        const BbOp *lhs = &in->op[1 + k0], *rhs = &in->op[2 + k0];
        if (in->count != 3 + k0 || !vreg(&in->op[0]) || !vreg(lhs) || rhs->size != 16 ||
            !(vreg(rhs) || rhs->type == OP_MEM) ||
            !v16read(off, in, lhs, &a) || !v16read(off, in, rhs, &b) ||
            !v16write(off, in, &in->op[0], str("%s(%s, %s)", binary, a.s, b.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    switch (m) {
    case M(VPEXTRB): case M(VPEXTRW): case M(VPEXTRD): case M(VPEXTRQ): case M(VEXTRACTPS): {
        if (in->count != 3 || !vreg(&in->op[1]) || in->op[2].type != OP_IMM) return 0;
        const unsigned imm = (unsigned)in->op[2].disp;
        const Str lane = m == M(VPEXTRB) ? str("rc_v16_as_u8(x)[%u]", imm & 15)
                       : m == M(VPEXTRW) ? str("rc_v16_as_u16(x)[%u]", imm & 7)
                       : m == M(VPEXTRQ) ? str("rc_v16_as_u64(x)[%u]", imm & 1)
                       : str("x[%u]", imm & 3);
        BbOp dst = in->op[0];
        if (gpr(&dst) && dst.size < 4) dst.size = 4;
        if (!write_op(off, in, &dst, lane.s, &s)) return 0;
        emit("{ const rc_v4u x = xv[%d]; %s }\n", in->op[1].reg, s.s);
        return 1;
    }
    case M(VCVTSI2SS): case M(VCVTSI2SD): {
        const VOps o = vops3(in);
        if (in->count != 3 || !vreg(o.dst) || !vreg(o.s1) || (o.s2->size != 4 && o.s2->size != 8) ||
            !read_op(off, in, o.s2, o.s2->size, &b)) return 0;
        const int dbl = m == M(VCVTSI2SD);
        if (!v16write(off, in, o.dst, dbl ? "rc_v16_from_d(x)" : "rc_v16_from_f(x)", &s)) return 0;
        emit("{ %s x = %s(xv[%d]); x[0] = (%s)(%s)(%s); %s }\n",
             dbl ? "rc_v2d" : "rc_v4f", dbl ? "rc_v16_as_d" : "rc_v16_as_f", o.s1->reg,
             dbl ? "double" : "float", o.s2->size == 8 ? "int64_t" : "int32_t", b.s, s.s);
        return 1;
    }
    case M(VCVTTSS2SI): case M(VCVTTSD2SI): {
        const BbOp *d = &in->op[0];
        if (in->count != 2 || !gpr(d) || (d->size != 4 && d->size != 8) ||
            !v16read(off, in, &in->op[1], &a) ||
            !write_op(off, in, d, d->size == 8 ? "(uint64_t)rc_f2i64(x, 1, c->mxcsr)"
                                                : "(uint32_t)rc_f2i32(x, 1, c->mxcsr)", &s)) return 0;
        emit("{ const double x = %s(%s)[0]; %s }\n",
             m == M(VCVTTSD2SI) ? "rc_v16_as_d" : "rc_v16_as_f", a.s, s.s);
        return 1;
    }
    case M(VPTEST): case M(VTESTPS): case M(VTESTPD): {
        if (!v16read(off, in, &in->op[0], &a) || !v16read(off, in, &in->op[1], &b)) return 0;
        const char *mask = m == M(VTESTPS) ? "0x8000000080000000ull" :
                           m == M(VTESTPD) ? "0x8000000000000000ull" : "~0ull";
        emit("fl = rc_v16_test(" FLAGS_NOW ", %s, %s, %s); fk = FK_CPU;\n", a.s, b.s, mask);
        return 1;
    }
    case M(VMOVAPS): case M(VMOVUPS): case M(VMOVAPD): case M(VMOVUPD): case M(VMOVDQA): case M(VMOVDQU):
    case M(VLDDQU): case M(VMOVNTPS): case M(VMOVNTDQ): case M(VMOVNTPD): case M(VMOVNTDQA):
        if (!v16read(off, in, &in->op[1], &a) || !v16write(off, in, &in->op[0], a.s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    case M(VMOVSS): case M(VMOVSD): {
        const int bytes = m == M(VMOVSS) ? 4 : 8;
        const BbOp *d = &in->op[0];
        if (d->type == OP_MEM) {
            Str ad;
            int stack;
            if (!v16read(off, in, &in->op[in->count - 1], &a) || !address(off, in, d, &ad, &stack)) return 0;
            emit("%s(%s, %d, %s);\n", vst_fn(stack), ad.s, bytes, a.s);
            return 1;
        }
        if (!vreg(d)) return 0;
        if (in->count == 3) {
            if (!v16read(off, in, &in->op[1], &a) || !v16read(off, in, &in->op[2], &b)) return 0;
            emit("xv[%d] = %s(%s, %s);%s\n", d->reg, bytes == 4 ? "rc_v16_movss_rr" : "rc_v16_movsd_rr", a.s, b.s,
                 use_xh ? str(" xh[%d] = rc_v16_zero();", d->reg).s : "");
            return 1;
        }
        const BbOp *src = &in->op[1];
        if (src->type == OP_MEM) {
            Str ad;
            int stack;
            if (!address(off, in, src, &ad, &stack)) return 0;
            emit("xv[%d] = %s(%s, %d);%s\n", d->reg, vld_op_fn(off, in, src, stack), ad.s, bytes,
                 use_xh ? str(" xh[%d] = rc_v16_zero();", d->reg).s : "");
            return 1;
        }
        if (!vreg(src)) return 0;
        emit("xv[%d] = %s(xv[%d], xv[%d]);%s\n", d->reg, bytes == 4 ? "rc_v16_movss_rr" : "rc_v16_movsd_rr", d->reg, src->reg,
             use_xh ? str(" xh[%d] = rc_v16_zero();", d->reg).s : "");
        return 1;
    }
    case M(VADDPS): case M(VSUBPS): case M(VMULPS): case M(VDIVPS): case M(VMINPS): case M(VMAXPS):
    case M(VADDSS): case M(VSUBSS): case M(VMULSS): case M(VDIVSS): case M(VMINSS): case M(VMAXSS):
    case M(VADDPD): case M(VSUBPD): case M(VMULPD): case M(VDIVPD): case M(VMINPD): case M(VMAXPD):
    case M(VADDSD): case M(VSUBSD): case M(VMULSD): case M(VDIVSD): case M(VMINSD): case M(VMAXSD): {
        const char *name = ZydisMnemonicGetString((ZydisMnemonic)m) + 1;
        const VOps o = vops3(in);
        if (!v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const Str rhs = str("rc_v16_%s(%s, %s)", name, a.s, b.s);
        if (!v16write(off, in, o.dst, rhs.s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VANDPS): case M(VANDPD): case M(VPAND):
    case M(VANDNPS): case M(VANDNPD): case M(VPANDN):
    case M(VORPS): case M(VORPD): case M(VPOR):
    case M(VXORPS): case M(VXORPD): case M(VPXOR): {
        if ((m == M(VXORPS) || m == M(VXORPD) || m == M(VPXOR)) && is_vec_self_xor(in)) {
            if (!v16write(off, in, &in->op[0], "rc_v16_zero()", &s)) return 0;
            emit("%s\n", s.s);
            return 1;
        }
        const VOps o = vops3(in);
        if (!v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const char *fn = (m == M(VANDPS) || m == M(VANDPD) || m == M(VPAND)) ? "rc_v16_and"
                       : (m == M(VANDNPS) || m == M(VANDNPD) || m == M(VPANDN)) ? "rc_v16_andn"
                       : (m == M(VORPS) || m == M(VORPD) || m == M(VPOR)) ? "rc_v16_or"
                       : "rc_v16_xor";
        if (!v16write(off, in, o.dst, str("%s(%s, %s)", fn, a.s, b.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VMOVSHDUP): case M(VMOVSLDUP): case M(VMOVDDUP): {
        const char *fn = m == M(VMOVSHDUP) ? "rc_v16_movshdup" : m == M(VMOVSLDUP) ? "rc_v16_movsldup" : "rc_v16_movddup";
        if (!v16read(off, in, &in->op[1], &a) || !v16write(off, in, &in->op[0], str("%s(%s)", fn, a.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VPADDD): case M(VPSUBD): case M(VPADDQ): case M(VPSUBQ):
    case M(VPCMPEQB): case M(VPCMPEQD): case M(VPCMPEQQ): {
        const VOps o = vops3(in);
        if (!v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const char *fn = m == M(VPADDD) ? "rc_v16_paddd" : m == M(VPSUBD) ? "rc_v16_psubd"
                       : m == M(VPADDQ) ? "rc_v16_paddq" : m == M(VPSUBQ) ? "rc_v16_psubq"
                       : m == M(VPCMPEQB) ? "rc_v16_pcmpeqb" : m == M(VPCMPEQD) ? "rc_v16_pcmpeqd"
                       : "rc_v16_pcmpeqq";
        if (!v16write(off, in, o.dst, str("%s(%s, %s)", fn, a.s, b.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VCMPPS): case M(VCMPPD): case M(VCMPSS): case M(VCMPSD): {
        const VOps o = vops3(in);
        if (!o.imm || !v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const char *fn = m == M(VCMPPS) ? "rc_v16_cmpps" : m == M(VCMPPD) ? "rc_v16_cmppd"
                       : m == M(VCMPSS) ? "rc_v16_cmpss" : "rc_v16_cmpsd";
        if (!v16write(off, in, o.dst, str("%s(%s, %s, %d)", fn, a.s, b.s, (int)o.imm->disp & 31).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VCOMISS): case M(VUCOMISS): case M(VCOMISD): case M(VUCOMISD): {
        const int dbl = m == M(VCOMISD) || m == M(VUCOMISD);
        if (!v16read(off, in, &in->op[0], &a) || !v16read(off, in, &in->op[1], &b)) return 0;
        emit("{ const rc_v4u a = %s, b = %s; fl = rc_comis(fl, %s(a)[0], %s(b)[0]); fk = FK_CPU; }\n",
             a.s, b.s, dbl ? "rc_v16_as_d" : "rc_v16_as_f", dbl ? "rc_v16_as_d" : "rc_v16_as_f");
        return 1;
    }
    case M(VBLENDPS): case M(VBLENDPD): case M(VSHUFPS): case M(VSHUFPD): {
        const VOps o = vops3(in);
        if (!o.imm || !v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const char *fn = m == M(VBLENDPS) ? "rc_v16_blendps" : m == M(VBLENDPD) ? "rc_v16_blendpd"
                       : m == M(VSHUFPS) ? "rc_v16_shufps" : "rc_v16_shufpd";
        if (!v16write(off, in, o.dst, str("%s(%s, %s, %d)", fn, a.s, b.s, (int)o.imm->disp & 0xff).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VPSHUFD): case M(VPERMILPS): {
        if (m == M(VPERMILPS) && in->op[2].type != OP_IMM) return 0;
        const VOps o = vops1(in);
        if (!o.imm || !v16read(off, in, o.s2, &a)) return 0;
        if (!v16write(off, in, o.dst, str("rc_v16_pshufd(%s, %d)", a.s, (int)o.imm->disp & 0xff).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(PSHUFB): case M(VPSHUFB): {
        if (vwidth(in) != 16) return 0;
        const VOps o = vops3(in);
        if (!v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        if (!v16write(off, in, o.dst, str("rc_v16_pshufb(%s, %s)", a.s, b.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(PALIGNR): case M(VPALIGNR): {
        if (vwidth(in) != 16) return 0;
        const VOps o = vops3(in);
        if (!o.imm || !v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        if (!v16write(off, in, o.dst, str("rc_v16_palignr(%s, %s, %d)", a.s, b.s, (int)o.imm->disp & 0xff).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(PSRLD): case M(VPSRLD): case M(PSLLD): case M(VPSLLD): case M(PSRAD): case M(VPSRAD):
    case M(PSLLDQ): case M(VPSLLDQ): case M(PSRLDQ): case M(VPSRLDQ): {
        if (vwidth(in) != 16) return 0;
        const BbOp *src = in->vex ? &in->op[1] : &in->op[0], *cnt = in->vex ? &in->op[2] : &in->op[1];
        if (cnt->type != OP_IMM) return 0;
        if (!v16read(off, in, src, &a)) return 0;
        const char *fn = (m == M(PSRLD) || m == M(VPSRLD)) ? "rc_v16_psrld_imm"
                       : (m == M(PSLLD) || m == M(VPSLLD)) ? "rc_v16_pslld_imm"
                       : (m == M(PSRAD) || m == M(VPSRAD)) ? "rc_v16_psrad_imm"
                       : (m == M(PSLLDQ) || m == M(VPSLLDQ)) ? "rc_v16_pslldq_imm"
                       : "rc_v16_psrldq_imm";
        if (!v16write(off, in, &in->op[0], str("%s(%s, %d)", fn, a.s, (int)cnt->disp & 0xff).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(CVTDQ2PS): case M(VCVTDQ2PS): case M(CVTTPS2DQ): case M(VCVTTPS2DQ): {
        if (vwidth(in) != 16) return 0;
        if (!v16read(off, in, &in->op[1], &a)) return 0;
        const char *fn = (m == M(CVTDQ2PS) || m == M(VCVTDQ2PS)) ? "rc_v16_cvtdq2ps" : "rc_v16_cvttps2dq";
        if (!v16write(off, in, &in->op[0], str("%s(%s)", fn, a.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(INSERTPS): case M(VINSERTPS): {
        if (vwidth(in) != 16) return 0;
        const VOps o = vops3(in);
        if (!o.imm || !v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        if (!v16write(off, in, o.dst,
                      str("rc_v16_insertps(%s, %s, %d, %d)", a.s, b.s, (int)o.imm->disp & 0xff,
                          o.s2->type == OP_MEM ? 1 : 0).s,
                      &s))
            return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VMOVMSKPS): case M(VMOVMSKPD): case M(VPMOVMSKB): {
        if (!v16read(off, in, &in->op[1], &a)) return 0;
        const char *fn = m == M(VMOVMSKPS) ? "rc_v16_movmskps" : m == M(VMOVMSKPD) ? "rc_v16_movmskpd" : "rc_v16_pmovmskb";
        Str wr;
        if (!write_op(off, in, &in->op[0], str("(uint64_t)%s(%s)", fn, a.s).s, &wr)) return 0;
        emit("%s\n", wr.s);
        return 1;
    }
    case M(VMOVHLPS): case M(VMOVLHPS): {
        const VOps o = vops3(in);
        if (!v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const char *fn = m == M(VMOVHLPS) ? "rc_v16_movhlps" : "rc_v16_movlhps";
        if (!v16write(off, in, o.dst, str("%s(%s, %s)", fn, a.s, b.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VUNPCKLPS): case M(VUNPCKHPS): case M(VUNPCKLPD): case M(VUNPCKHPD): {
        const VOps o = vops3(in);
        if (!v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const char *fn = m == M(VUNPCKLPS) ? "rc_v16_unpcklps" : m == M(VUNPCKHPS) ? "rc_v16_unpckhps"
                       : m == M(VUNPCKLPD) ? "rc_v16_unpcklpd" : "rc_v16_unpckhpd";
        if (!v16write(off, in, o.dst, str("%s(%s, %s)", fn, a.s, b.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VMOVD): case M(VMOVQ): {
        const BbOp *d = &in->op[0], *src = &in->op[1];
        const int bytes = m == M(VMOVD) ? 4 : 8;
        if (vreg(d)) {
            const Str zhi = use_xh ? str(" xh[%d] = rc_v16_zero();", d->reg) : str("");
            if (gpr(src)) {
                Str g;
                if (!read_op(off, in, src, bytes, &g)) return 0;
                emit("xv[%d] = %s;%s\n", d->reg,
                     bytes == 4 ? str("(rc_v4u){(uint32_t)(%s), 0, 0, 0}", g.s).s
                                : str("rc_v16_gpr(%s)", g.s).s,
                     zhi.s);
                return 1;
            }
            if (src->type == OP_MEM) {
                Str ad;
                int stack;
                if (!address(off, in, src, &ad, &stack)) return 0;
                emit("xv[%d] = %s(%s, %d);%s\n", d->reg, vld_op_fn(off, in, src, stack), ad.s, bytes, zhi.s);
                return 1;
            }
            if (vreg(src)) {
                emit("xv[%d] = %s;%s\n", d->reg,
                     bytes == 4 ? str("(rc_v4u){xv[%d][0], 0, 0, 0}", src->reg).s
                                : str("rc_v16_gpr(rc_v16_as_u64(xv[%d])[0])", src->reg).s,
                     zhi.s);
                return 1;
            }
            return 0;
        }
        if (!v16read(off, in, src, &a)) return 0;
        if (d->type == OP_MEM) {
            Str ad;
            int stack;
            if (!address(off, in, d, &ad, &stack)) return 0;
            emit("%s(%s, %d, %s);\n", vst_fn(stack), ad.s, bytes, a.s);
            return 1;
        }
        Str wr;
        if (!write_op(off, in, d, bytes == 4 ? str("(%s)[0]", a.s).s : str("rc_v16_as_u64(%s)[0]", a.s).s, &wr)) return 0;
        emit("%s\n", wr.s);
        return 1;
    }
    case M(VDPPS): case M(VDPPD): {
        const VOps o = vops3(in);
        if (!o.imm || !v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        if (!v16write(off, in, o.dst, str("%s(%s, %s, %d)", m == M(VDPPS) ? "rc_v16_dpps" : "rc_v16_dppd", a.s, b.s, (int)o.imm->disp & 0xff).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VBLENDVPS): case M(VBLENDVPD): case M(VPBLENDVB): {
        if (in->count < 4 || !v16read(off, in, &in->op[1], &a) || !v16read(off, in, &in->op[2], &b) ||
            !v16read(off, in, &in->op[3], &mk)) return 0;
        const char *fn = m == M(VBLENDVPS) ? "rc_v16_blendvps" : m == M(VBLENDVPD) ? "rc_v16_blendvpd" : "rc_v16_pblendvb";
        if (!v16write(off, in, &in->op[0], str("%s(%s, %s, %s)", fn, a.s, b.s, mk.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VSQRTPS): case M(VSQRTPD): case M(VRCPPS): case M(VRSQRTPS): {
        const VOps o = vops1(in);
        if (o.imm || !v16read(off, in, o.s2, &a)) return 0;
        const char *fn = m == M(VSQRTPS) ? "rc_v16_sqrtps" : m == M(VSQRTPD) ? "rc_v16_sqrtpd"
                       : m == M(VRCPPS) ? "rc_v16_rcpps" : "rc_v16_rsqrtps";
        if (!v16write(off, in, o.dst, str("%s(%s)", fn, a.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VSQRTSS): case M(VSQRTSD): case M(VRCPSS): case M(VRSQRTSS): {
        const VOps o = vops3(in);
        if (o.imm || !v16read(off, in, o.s1, &a) || !v16read(off, in, o.s2, &b)) return 0;
        const char *fn = m == M(VSQRTSS) ? "rc_v16_sqrtss" : m == M(VSQRTSD) ? "rc_v16_sqrtsd"
                       : m == M(VRCPSS) ? "rc_v16_rcpss" : "rc_v16_rsqrtss";
        if (!v16write(off, in, o.dst, str("%s(%s, %s)", fn, a.s, b.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VBROADCASTSS): case M(VBROADCASTSD): case M(VPBROADCASTD): case M(VPBROADCASTQ):
    case M(VPBROADCASTB): case M(VPBROADCASTW): {
        if (!v16read(off, in, &in->op[1], &a)) return 0;
        const char *fn = (m == M(VBROADCASTSS) || m == M(VPBROADCASTD)) ? "rc_v16_bcast_d"
                       : (m == M(VBROADCASTSD) || m == M(VPBROADCASTQ)) ? "rc_v16_bcast_q"
                       : m == M(VPBROADCASTW) ? "rc_v16_bcast_w" : "rc_v16_bcast_b";
        if (!v16write(off, in, &in->op[0], str("%s(%s)", fn, a.s).s, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    }
    case M(VMOVLPS): case M(VMOVLPD): case M(VMOVHPS): case M(VMOVHPD): {
        const int high = m == M(VMOVHPS) || m == M(VMOVHPD);
        const BbOp *d = &in->op[0], *last = &in->op[in->count - 1];
        Str ad;
        int stack;
        if (d->type == OP_MEM) {
            if (!v16read(off, in, &in->op[1], &a) || !address(off, in, d, &ad, &stack)) return 0;
            emit("%s(%s, 8, rc_v16_as_u64(%s)[%d]);\n", st_fn(stack), ad.s, a.s, high);
            return 1;
        }
        if (!vreg(d) || last->type != OP_MEM || !v16read(off, in, in->count == 3 ? &in->op[1] : d, &a) ||
            !address(off, in, last, &ad, &stack)) return 0;
        emit("{ rc_v2u64 rr = rc_v16_as_u64(%s); rr[%d] = %s(%s, 8); xv[%d] = rc_v16_from_u64(rr);%s }\n",
             a.s, high, ld_op_fn(off, in, last, stack), ad.s, d->reg,
             use_xh ? str(" xh[%d] = rc_v16_zero();", d->reg).s : "");
        return 1;
    }
    default:
        return 0;
    }
}

static int translate_vector(uint64_t off, const BbInsn *in) {
    if (use_v16 && translate_vector_v16(off, in)) return 1;
    const int m = in->mnemonic, w = vwidth(in);
    Str a, b, s;
    switch (m) {
    case M(MOVAPS): case M(MOVUPS): case M(MOVAPD): case M(MOVUPD): case M(MOVDQA): case M(MOVDQU):
    case M(VMOVAPS): case M(VMOVUPS): case M(VMOVAPD): case M(VMOVUPD): case M(VMOVDQA): case M(VMOVDQU):
    case M(LDDQU): case M(VLDDQU): case M(MOVNTPS): case M(VMOVNTPS):
    case M(MOVNTDQ): case M(VMOVNTDQ): case M(MOVNTPD): case M(VMOVNTPD):
    case M(MOVNTDQA): case M(VMOVNTDQA):
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], a.s, in->op[0].size, &s)) return 0;
        emit("%s\n", s.s);
        return 1;
    case M(MOVSS): case M(VMOVSS): case M(MOVSD): case M(VMOVSD): {
        if (m == M(MOVSD) && !(in->count && vreg(&in->op[0])) && !(in->count >= 2 && vreg(&in->op[1]))) return 0;
        const int bytes = (m == M(MOVSS) || m == M(VMOVSS)) ? 4 : 8;
        const BbOp *d = &in->op[0];
        if (d->type == OP_MEM) {
            Str ad;
            int stack;
            if (!vread(off, in, &in->op[in->count - 1], &a) || !address(off, in, d, &ad, &stack)) return 0;
            emit("%s(%s, %d, %s);\n", vst_fn(stack), ad.s, bytes, a.s);
            return 1;
        }
        if (!vreg(d)) return 0;
        if (in->count == 3) {
            if (!vread(off, in, &in->op[1], &a) || !vread(off, in, &in->op[2], &b)) return 0;
            emit("{ BbVec rr = %s; const BbVec b = %s; memcpy(rr.b, b.b, %d); rc_vset(&xmm[%d], rr, 16, %d); }\n", a.s, b.s,
                 bytes, d->reg, in->vex ? 1 : 0);
            return 1;
        }
        const BbOp *src = &in->op[1];
        if (src->type == OP_MEM) {
            Str ad;
            int stack;
            if (!address(off, in, src, &ad, &stack)) return 0;
            const char *fn = vld_op_fn(off, in, src, stack);
            if (in->vex) emit("rc_vset(&xmm[%d], %s(%s, %d), 16, 1);\n", d->reg, fn, ad.s, bytes);
            else emit("{ const BbVec rr = %s(%s, %d); memcpy(xmm[%d].b, rr.b, 16); }\n", fn, ad.s, bytes, d->reg);
            return 1;
        }
        if (!vreg(src)) return 0;
        emit("{ BbVec rr = xmm[%d]; memcpy(rr.b, xmm[%d].b, %d); rc_vset(&xmm[%d], rr, 16, %d); }\n", d->reg,
             src->reg, bytes, d->reg, in->vex ? 1 : 0);
        return 1;
    }
    case M(ADDPS): case M(VADDPS): case M(SUBPS): case M(VSUBPS): case M(MULPS): case M(VMULPS):
    case M(DIVPS): case M(VDIVPS): case M(MINPS): case M(VMINPS): case M(MAXPS): case M(VMAXPS):
    case M(ADDSS): case M(VADDSS): case M(SUBSS): case M(VSUBSS): case M(MULSS): case M(VMULSS):
    case M(DIVSS): case M(VDIVSS): case M(MINSS): case M(VMINSS): case M(MAXSS): case M(VMAXSS):
    case M(ADDPD): case M(VADDPD): case M(SUBPD): case M(VSUBPD): case M(MULPD): case M(VMULPD):
    case M(DIVPD): case M(VDIVPD): case M(MINPD): case M(VMINPD): case M(MAXPD): case M(VMAXPD):
    case M(ADDSD): case M(VADDSD): case M(SUBSD): case M(VSUBSD):
    case M(MULSD): case M(VMULSD): case M(DIVSD): case M(VDIVSD):
    case M(MINSD): case M(VMINSD): case M(MAXSD): case M(VMAXSD): {
        const char *name = ZydisMnemonicGetString((ZydisMnemonic)m);
        const char *base = name[0] == 'v' ? name + 1 : name;
        const int dbl = base[strlen(base) - 1] == 'd', scalar = base[strlen(base) - 2] == 's';
        const char *f = dbl ? "fd" : "f", *t = dbl ? "double" : "float";
        const char *op = !strncmp(base, "add", 3) ? "x + y" : !strncmp(base, "sub", 3) ? "x - y"
                       : !strncmp(base, "mul", 3) ? "x * y" : !strncmp(base, "div", 3) ? "x / y"
                       : !strncmp(base, "min", 3) ? "x < y ? x : y" : "x > y ? x : y";
        const Str body = str("const %s x = a.%s[i], y = b.%s[i]; rr.%s[i] = %s;", t, f, f, f, op);
        return vbinary(off, in, scalar ? 1 : w / (dbl ? 8 : 4), scalar ? 16 : w, 0, body.s);
    }
    case M(ANDPS): case M(VANDPS): case M(ANDPD): case M(VANDPD): case M(PAND): case M(VPAND):
        return vbinary(off, in, 4, w, 0, "rr.q[i] = a.q[i] & b.q[i];");
    case M(ANDNPS): case M(VANDNPS): case M(ANDNPD): case M(VANDNPD): case M(PANDN): case M(VPANDN):
        return vbinary(off, in, 4, w, 0, "rr.q[i] = ~a.q[i] & b.q[i];");
    case M(ORPS): case M(VORPS): case M(ORPD): case M(VORPD): case M(POR): case M(VPOR):
        return vbinary(off, in, 4, w, 0, "rr.q[i] = a.q[i] | b.q[i];");
    case M(XORPS): case M(VXORPS): case M(XORPD): case M(VXORPD): case M(PXOR): case M(VPXOR):
        if (is_vec_self_xor(in)) {
            if (!vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
            emit("{ BbVec rr; memset(&rr, 0, sizeof(rr)); %s }\n", s.s);
            return 1;
        }
        return vbinary(off, in, 4, w, 0, "rr.q[i] = a.q[i] ^ b.q[i];");
    case M(MOVSHDUP): case M(VMOVSHDUP): case M(MOVSLDUP): case M(VMOVSLDUP): {
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
        const int odd = m == M(MOVSHDUP) || m == M(VMOVSHDUP);
        emit("{ const BbVec a = %s; BbVec rr = a; for (int i = 0; i < %d; ++i) rr.d[i] = a.d[(i & ~1) + %d]; %s }\n",
             a.s, w / 4, odd, s.s);
        return 1;
    }
    /* SSE4A, as the interpreter: a bit field of the low quadword; the upper quadword zeroed. */
    case M(EXTRQ): case M(INSERTQ): {
        const BbOp *d0 = &in->op[0];
        if (!vreg(d0) || !vread(off, in, d0, &a) || !vwrite(off, in, d0, "dd", 16, &s)) return 0;
        Str ctl;
        if (m == M(EXTRQ) && in->op[1].type == OP_IMM) {
            ctl = str("%lluull", (unsigned long long)((in->op[1].disp & 63) | (in->op[2].disp & 63) << 8));
            b = str("dd");
        } else {
            if (!vread(off, in, &in->op[1], &b)) return 0;
            if (m == M(EXTRQ)) ctl = str("sv.q[0]");
            else if (in->count > 2 && in->op[2].type == OP_IMM)
                ctl = str("%lluull", (unsigned long long)((in->op[2].disp & 63) | (in->op[3].disp & 63) << 8));
            else ctl = str("sv.q[1]");
        }
        emit("{ BbVec dd = %s; const BbVec sv = %s; const uint64_t ctl = %s; const unsigned length = ctl & 63, index = ctl >> 8 & 63; "
             "const uint64_t mask = length == 0 ? ~0ull : (1ull << length) - 1; ", a.s, b.s, ctl.s);
        if (m == M(EXTRQ)) emit("dd.q[0] = dd.q[0] >> index & mask; ");
        else emit("const uint64_t field = mask << index; dd.q[0] = (dd.q[0] & ~field) | (sv.q[0] << index & field); ");
        emit("dd.q[1] = 0; %s }\n", s.s);
        return 1;
    }
    case M(PADDD): case M(VPADDD): return vbinary(off, in, w / 4, w, 1, "rr.d[i] = a.d[i] + b.d[i];");
    case M(PSUBD): case M(VPSUBD): return vbinary(off, in, w / 4, w, 1, "rr.d[i] = a.d[i] - b.d[i];");
    case M(PADDQ): case M(VPADDQ): return vbinary(off, in, w / 8, w, 1, "rr.q[i] = a.q[i] + b.q[i];");
    case M(PSUBQ): case M(VPSUBQ): return vbinary(off, in, w / 8, w, 1, "rr.q[i] = a.q[i] - b.q[i];");
    case M(PCMPEQB): case M(VPCMPEQB): return vbinary(off, in, w, w, 1, "rr.b[i] = a.b[i] == b.b[i] ? 0xff : 0;");
    case M(PCMPEQD): case M(VPCMPEQD): return vbinary(off, in, w / 4, w, 1, "rr.d[i] = a.d[i] == b.d[i] ? ~0u : 0;");
    case M(PCMPEQQ): case M(VPCMPEQQ): return vbinary(off, in, w / 8, w, 1, "rr.q[i] = a.q[i] == b.q[i] ? ~0ull : 0;");
    case M(HADDPS): case M(VHADDPS): case M(HSUBPS): case M(VHSUBPS): {
        const char *op = (m == M(HADDPS) || m == M(VHADDPS)) ? "+" : "-";
        const Str body = str("const float *x = a.f + i * 4, *y = b.f + i * 4; rr.f[i * 4] = x[0] %s x[1]; "
                             "rr.f[i * 4 + 1] = x[2] %s x[3]; rr.f[i * 4 + 2] = y[0] %s y[1]; rr.f[i * 4 + 3] = y[2] %s y[3];",
                             op, op, op, op);
        return vbinary(off, in, w / 16, w, 1, body.s);
    }
    case M(HADDPD): case M(VHADDPD):
        return vbinary(off, in, w / 16, w, 1,
                       "rr.fd[i * 2] = a.fd[i * 2] + a.fd[i * 2 + 1]; "
                       "rr.fd[i * 2 + 1] = b.fd[i * 2] + b.fd[i * 2 + 1];");
    case M(PHADDD): case M(VPHADDD):
        return vbinary(off, in, w / 16, w, 1,
                       "rr.d[i * 4 + 0] = a.d[i * 4] + a.d[i * 4 + 1]; "
                       "rr.d[i * 4 + 1] = a.d[i * 4 + 2] + a.d[i * 4 + 3]; "
                       "rr.d[i * 4 + 2] = b.d[i * 4] + b.d[i * 4 + 1]; "
                       "rr.d[i * 4 + 3] = b.d[i * 4 + 2] + b.d[i * 4 + 3];");
    case M(PHADDW): case M(VPHADDW):
        return vbinary(off, in, w / 16, w, 1,
                       "for (int k = 0; k < 4; ++k) { "
                       "rr.w[i * 8 + k] = (uint16_t)(a.w[i * 8 + k * 2] + a.w[i * 8 + k * 2 + 1]); "
                       "rr.w[i * 8 + 4 + k] = (uint16_t)(b.w[i * 8 + k * 2] + b.w[i * 8 + k * 2 + 1]); }");
    case M(PSADBW): case M(VPSADBW):
        return vbinary(off, in, w / 8, w, 1,
                       "uint32_t sum = 0; for (int k = 0; k < 8; ++k) { "
                       "int df = (int)a.b[i * 8 + k] - (int)b.b[i * 8 + k]; "
                       "sum += (uint32_t)(df < 0 ? -df : df); } rr.q[i] = sum;");
    case M(MOVDDUP): case M(VMOVDDUP):
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
        emit("{ const BbVec a = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); "
             "for (int i = 0; i < %d; i += 2) rr.q[i] = rr.q[i + 1] = a.q[i]; %s }\n",
             a.s, w / 8, s.s);
        return 1;
    case M(CVTPS2PD): case M(VCVTPS2PD): case M(CVTDQ2PD): case M(VCVTDQ2PD): {
        const int out_w = in->op[0].size;
        const int lanes = out_w / 8;
        const int from_ps = m == M(CVTPS2PD) || m == M(VCVTPS2PD);
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", out_w, &s)) return 0;
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); for (int i = 0; i < %d; ++i) rr.fd[i] = %s; %s }\n",
             a.s, lanes, from_ps ? "(double)x.f[i]" : "(double)x.sd[i]", s.s);
        return 1;
    }
    case M(CVTPD2PS): case M(VCVTPD2PS): case M(CVTPD2DQ): case M(VCVTPD2DQ):
    case M(CVTTPD2DQ): case M(VCVTTPD2DQ): {
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", 16, &s)) return 0;
        const int lanes = in->op[1].size / 8;
        const int to_ps = m == M(CVTPD2PS) || m == M(VCVTPD2PS);
        const int trunc = m == M(CVTTPD2DQ) || m == M(VCVTTPD2DQ);
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); for (int i = 0; i < %d; ++i) %s %s }\n",
             a.s, lanes,
             to_ps ? "rr.f[i] = (float)x.fd[i];"
                   : str("rr.sd[i] = rc_f2i32(x.fd[i], %d, c->mxcsr);", trunc).s,
             s.s);
        return 1;
    }
    case M(STMXCSR): case M(VSTMXCSR): {
        Str ad;
        int stack;
        if (in->op[0].type != OP_MEM || !address(off, in, &in->op[0], &ad, &stack)) return 0;
        emit("%s(%s, 4, c->mxcsr);\n", st_fn(stack), ad.s);
        return 1;
    }
    case M(CMPPS): case M(VCMPPS): case M(CMPPD): case M(VCMPPD): case M(CMPSS): case M(VCMPSS): case M(CMPSD): case M(VCMPSD): {
        const VOps o = vops3(in);
        if (!o.imm) return 0;
        const int predicate = (int)o.imm->disp & 31;
        const int dbl = m == M(CMPPD) || m == M(VCMPPD) || m == M(CMPSD) || m == M(VCMPSD);
        const int scalar = m == M(CMPSS) || m == M(VCMPSS) || m == M(CMPSD) || m == M(VCMPSD);
        const Str body = dbl ? str("rr.q[i] = rc_fcompare(a.fd[i], b.fd[i], %d) ? ~0ull : 0;", predicate)
                             : str("rr.d[i] = rc_fcompare(a.f[i], b.f[i], %d) ? ~0u : 0;", predicate);
        return vbinary(off, in, scalar ? 1 : w / (dbl ? 8 : 4), scalar ? 16 : w, 0, body.s);
    }
    case M(COMISS): case M(VCOMISS): case M(UCOMISS): case M(VUCOMISS): case M(COMISD): case M(VCOMISD):
    case M(UCOMISD): case M(VUCOMISD): {
        const int dbl = m == M(COMISD) || m == M(VCOMISD) || m == M(UCOMISD) || m == M(VUCOMISD);
        if (!vread(off, in, &in->op[0], &a) || !vread(off, in, &in->op[1], &b)) return 0;
        emit("{ const BbVec a = %s, b = %s; fl = rc_comis(fl, a.%s[0], b.%s[0]); fk = FK_CPU; }\n", a.s, b.s,
             dbl ? "fd" : "f", dbl ? "fd" : "f");
        return 1;
    }
    case M(SHUFPS): case M(VSHUFPS): {
        const VOps o = vops3(in);
        if (!o.imm) return 0;
        const int imm = (int)o.imm->disp;
        const Str body = str("rr.d[i * 4] = a.d[i * 4 + %d]; rr.d[i * 4 + 1] = a.d[i * 4 + %d]; rr.d[i * 4 + 2] = b.d[i * 4 + %d]; "
                             "rr.d[i * 4 + 3] = b.d[i * 4 + %d];", imm & 3, (imm >> 2) & 3, (imm >> 4) & 3, (imm >> 6) & 3);
        return vbinary(off, in, w / 16, w, 1, body.s);
    }
    case M(PSHUFD): case M(VPSHUFD): case M(VPERMILPS): {
        if (m == M(VPERMILPS) && in->op[2].type != OP_IMM) /* the variable form */
            return vbinary(off, in, w / 16, w, 1, "for (int k = 0; k < 4; ++k) rr.d[i * 4 + k] = a.d[i * 4 + (b.d[i * 4 + k] & 3)];");
        const VOps o = vops1(in);
        if (!o.imm || !vread(off, in, o.s2, &a) || !vwrite(off, in, o.dst, "rr", w, &s)) return 0;
        const int imm = (int)o.imm->disp;
        emit("{ const BbVec a = %s; BbVec rr = a; for (int h = 0; h < %d; ++h) { rr.d[h * 4] = a.d[h * 4 + %d]; "
             "rr.d[h * 4 + 1] = a.d[h * 4 + %d]; rr.d[h * 4 + 2] = a.d[h * 4 + %d]; rr.d[h * 4 + 3] = a.d[h * 4 + %d]; } %s }\n",
             a.s, w / 16, imm & 3, (imm >> 2) & 3, (imm >> 4) & 3, (imm >> 6) & 3, s.s);
        return 1;
    }
    case M(MOVMSKPS): case M(VMOVMSKPS): case M(MOVMSKPD): case M(VMOVMSKPD): case M(PMOVMSKB): case M(VPMOVMSKB): {
        if (!vread(off, in, &in->op[1], &a)) return 0;
        Str wr;
        if (!write_op(off, in, &in->op[0], "mask", &wr)) return 0;
        const char *bit = (m == M(MOVMSKPS) || m == M(VMOVMSKPS)) ? "(uint64_t)(a.d[i] >> 31)"
                        : (m == M(MOVMSKPD) || m == M(VMOVMSKPD)) ? "(a.q[i] >> 63)" : "(uint64_t)(a.b[i] >> 7)";
        const int lanes = (m == M(MOVMSKPS) || m == M(VMOVMSKPS)) ? w / 4 : (m == M(MOVMSKPD) || m == M(VMOVMSKPD)) ? w / 8 : w;
        emit("{ const BbVec a = %s; uint64_t mask = 0; for (int i = 0; i < %d; ++i) mask |= %s << i; %s }\n", a.s, lanes, bit, wr.s);
        return 1;
    }
    case M(MOVHLPS): case M(VMOVHLPS): case M(MOVLHPS): case M(VMOVLHPS): {
        const VOps o = vops3(in);
        if (!vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        emit("{ BbVec rr = %s; const BbVec b = %s; %s %s }\n", a.s, b.s,
             (m == M(MOVHLPS) || m == M(VMOVHLPS)) ? "rr.q[0] = b.q[1];" : "rr.q[1] = b.q[0];", s.s);
        return 1;
    }
    case M(MOVD): case M(VMOVD): case M(MOVQ): case M(VMOVQ): {
        const BbOp *d = &in->op[0], *src = &in->op[1];
        const int bytes = (m == M(MOVD) || m == M(VMOVD)) ? 4 : 8;
        if (!vread(off, in, src, &a)) return 0;
        if (vreg(d)) {
            emit("{ BbVec rr; memset(&rr, 0, sizeof(rr)); const BbVec s = %s; memcpy(rr.b, s.b, %d); memcpy(xmm[%d].b, rr.b, 16);%s }\n",
                 a.s, bytes, d->reg, in->vex ? str(" memset(xmm[%d].b + 16, 0, 16);", d->reg).s : "");
            return 1;
        }
        if (d->type == OP_MEM) {
            Str ad;
            int stack;
            if (!address(off, in, d, &ad, &stack)) return 0;
            emit("%s(%s, %d, %s);\n", vst_fn(stack), ad.s, bytes, a.s);
            return 1;
        }
        Str wr;
        if (!write_op(off, in, d, bytes == 4 ? "s.d[0]" : "s.q[0]", &wr)) return 0;
        emit("{ const BbVec s = %s; %s }\n", a.s, wr.s);
        return 1;
    }
    case M(DPPS): case M(VDPPS): { /* the hardware's pairwise order: (p0 + p1) + (p2 + p3) */
        const VOps o = vops3(in);
        if (!o.imm) return 0;
        const int imm = (int)o.imm->disp & 0xff;
        const Str body = str("float p[4]; for (int k = 0; k < 4; ++k) p[k] = (%d & (0x10 << k)) ? a.f[i * 4 + k] * b.f[i * 4 + k] : 0.0f; "
                             "const float sum = (p[0] + p[1]) + (p[2] + p[3]); "
                             "for (int k = 0; k < 4; ++k) rr.f[i * 4 + k] = (%d & (1 << k)) ? sum : 0.0f;", imm, imm);
        return vbinary(off, in, w / 16, w, 1, body.s);
    }
    case M(DPPD): case M(VDPPD): {
        const VOps o = vops3(in);
        if (!o.imm || !vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        const int imm = (int)o.imm->disp & 0xff;
        emit("{ const BbVec a = %s, b = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); "
             "const double sum = (%s) + (%s); rr.fd[0] = %s; rr.fd[1] = %s; %s }\n",
             a.s, b.s,
             (imm & 0x10) ? "a.fd[0] * b.fd[0]" : "0.0",
             (imm & 0x20) ? "a.fd[1] * b.fd[1]" : "0.0",
             (imm & 1) ? "sum" : "0.0",
             (imm & 2) ? "sum" : "0.0",
             s.s);
        return 1;
    }
    case M(INSERTPS): case M(VINSERTPS): {
        const VOps o = vops3(in);
        if (!o.imm || !vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        const int imm = (int)o.imm->disp & 0xff;
        emit("{ BbVec rr = %s; const BbVec b = %s; rr.d[%d] = b.d[%d];", a.s, b.s, (imm >> 4) & 3,
             o.s2->type == OP_MEM ? 0 : (imm >> 6) & 3);
        for (int i = 0; i < 4; ++i) if (imm & (1 << i)) emit(" rr.d[%d] = 0;", i);
        emit(" %s }\n", s.s);
        return 1;
    }
    case M(BLENDVPS): case M(VBLENDVPS): case M(BLENDVPD): case M(VBLENDVPD): case M(PBLENDVB): case M(VPBLENDVB): {
        Str mk;
        if (in->vex) {
            if (in->count < 4 || !vread(off, in, &in->op[1], &a) || !vread(off, in, &in->op[2], &b) ||
                !vread(off, in, &in->op[3], &mk)) return 0;
        } else {
            if (!vread(off, in, &in->op[0], &a) || !vread(off, in, &in->op[1], &b)) return 0;
            mk = str("xmm[%d]", vlocal(0));
        }
        if (!vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
        const int es = (m == M(BLENDVPS) || m == M(VBLENDVPS)) ? 4 : (m == M(BLENDVPD) || m == M(VBLENDVPD)) ? 8 : 1;
        emit("{ BbVec rr = %s; const BbVec b = %s, mk = %s; for (int i = 0; i < %d; ++i) if (mk.b[i * %d + %d] & 0x80) "
             "memcpy(rr.b + i * %d, b.b + i * %d, %d); %s }\n", a.s, b.s, mk.s, w / es, es, es - 1, es, es, es, s.s);
        return 1;
    }
    case M(BLENDPS): case M(VBLENDPS): case M(BLENDPD): case M(VBLENDPD): case M(PBLENDW): case M(VPBLENDW): case M(VPBLENDD): {
        const VOps o = vops3(in);
        if (!o.imm || !vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", w, &s)) return 0;
        const int imm = (int)o.imm->disp & 0xff;
        const int es = (m == M(BLENDPS) || m == M(VBLENDPS) || m == M(VPBLENDD)) ? 4 : (m == M(BLENDPD) || m == M(VBLENDPD)) ? 8 : 2;
        emit("{ BbVec rr = %s; const BbVec b = %s;", a.s, b.s);
        for (int i = 0; i < w / es; ++i)
            if (imm & (1 << (es == 2 ? (i & 7) : i))) emit(" memcpy(rr.b + %d, b.b + %d, %d);", i * es, i * es, es);
        emit(" %s }\n", s.s);
        return 1;
    }
    case M(SQRTPS): case M(VSQRTPS): case M(RSQRTPS): case M(VRSQRTPS): case M(RCPPS): case M(VRCPPS): case M(SQRTPD): case M(VSQRTPD): {
        const VOps o = vops1(in);
        if (o.imm || !vread(off, in, o.s2, &a) || !vwrite(off, in, o.dst, "rr", w, &s)) return 0;
        const char *body = (m == M(SQRTPD) || m == M(VSQRTPD)) ? "for (int i = 0; i < %d; ++i) rr.fd[i] = __builtin_sqrt(x.fd[i]);"
                         : (m == M(SQRTPS) || m == M(VSQRTPS)) ? "for (int i = 0; i < %d; ++i) rr.f[i] = __builtin_sqrtf(x.f[i]);"
                         : (m == M(RCPPS) || m == M(VRCPPS)) ? "for (int i = 0; i < %d; ++i) rr.f[i] = 1.0f / x.f[i];"
                         : "for (int i = 0; i < %d; ++i) rr.f[i] = 1.0f / __builtin_sqrtf(x.f[i]);";
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); ", a.s);
        emit(body, (m == M(SQRTPD) || m == M(VSQRTPD)) ? w / 8 : w / 4);
        emit(" %s }\n", s.s);
        return 1;
    }
    case M(SQRTSS): case M(VSQRTSS): case M(RSQRTSS): case M(VRSQRTSS): case M(RCPSS): case M(VRCPSS): case M(SQRTSD): case M(VSQRTSD): {
        const VOps o = vops3(in);
        if (o.imm || !vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        const char *calc = (m == M(SQRTSD) || m == M(VSQRTSD)) ? "rr.fd[0] = __builtin_sqrt(x.fd[0]);"
                         : (m == M(SQRTSS) || m == M(VSQRTSS)) ? "rr.f[0] = __builtin_sqrtf(x.f[0]);"
                         : (m == M(RCPSS) || m == M(VRCPSS)) ? "rr.f[0] = 1.0f / x.f[0];" : "rr.f[0] = 1.0f / __builtin_sqrtf(x.f[0]);";
        emit("{ BbVec rr = %s; const BbVec x = %s; %s %s }\n", a.s, b.s, calc, s.s);
        return 1;
    }
    case M(CVTSI2SS): case M(VCVTSI2SS): case M(CVTSI2SD): case M(VCVTSI2SD): {
        const VOps o = vops3(in);
        Str g;
        if (o.imm || (o.s2->size != 4 && o.s2->size != 8) || !vread(off, in, o.s1, &a) || !read_op(off, in, o.s2, o.s2->size, &g) ||
            !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        emit("{ BbVec rr = %s; const int64_t x = (int64_t)(%s)(%s); %s %s }\n", a.s, o.s2->size == 8 ? "int64_t" : "int32_t", g.s,
             (m == M(CVTSI2SS) || m == M(VCVTSI2SS)) ? "rr.f[0] = (float)x;" : "rr.fd[0] = (double)x;", s.s);
        return 1;
    }
    case M(CVTTSS2SI): case M(VCVTTSS2SI): case M(CVTSS2SI): case M(VCVTSS2SI): case M(CVTTSD2SI): case M(VCVTTSD2SI):
    case M(CVTSD2SI): case M(VCVTSD2SI): {
        const BbOp *d = &in->op[0];
        Str wr;
        if (!gpr(d) || (d->size != 4 && d->size != 8) || !vread(off, in, &in->op[1], &a)) return 0;
        const int truncate = m == M(CVTTSS2SI) || m == M(VCVTTSS2SI) || m == M(CVTTSD2SI) || m == M(VCVTTSD2SI);
        const int dbl = m == M(CVTTSD2SI) || m == M(VCVTTSD2SI) || m == M(CVTSD2SI) || m == M(VCVTSD2SI);
        if (!write_op(off, in, d, d->size == 8 ? str("(uint64_t)rc_f2i64(x, %d, c->mxcsr)", truncate).s
                                               : str("(uint32_t)rc_f2i32(x, %d, c->mxcsr)", truncate).s, &wr)) return 0;
        emit("{ const BbVec sv = %s; const double x = sv.%s[0]; %s }\n", a.s, dbl ? "fd" : "f", wr.s);
        return 1;
    }
    case M(CVTDQ2PS): case M(VCVTDQ2PS): case M(CVTPS2DQ): case M(VCVTPS2DQ): case M(CVTTPS2DQ): case M(VCVTTPS2DQ): {
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
        const char *calc = (m == M(CVTDQ2PS) || m == M(VCVTDQ2PS)) ? "rr.f[i] = (float)x.sd[i];"
                         : (m == M(CVTTPS2DQ) || m == M(VCVTTPS2DQ)) ? "rr.sd[i] = rc_f2i32(x.f[i], 1, c->mxcsr);"
                         : "rr.sd[i] = rc_f2i32(x.f[i], 0, c->mxcsr);";
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); for (int i = 0; i < %d; ++i) %s %s }\n", a.s, w / 4, calc, s.s);
        return 1;
    }
    case M(VBROADCASTSS): case M(VBROADCASTSD): case M(VBROADCASTF128): case M(VPBROADCASTD): case M(VPBROADCASTQ):
    case M(VPBROADCASTB): case M(VPBROADCASTW): {
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
        const int es = (m == M(VBROADCASTSS) || m == M(VPBROADCASTD)) ? 4 : (m == M(VBROADCASTSD) || m == M(VPBROADCASTQ)) ? 8
                     : m == M(VPBROADCASTB) ? 1 : m == M(VPBROADCASTW) ? 2 : 16;
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); for (int i = 0; i < %d; i += %d) memcpy(rr.b + i, x.b, %d); %s }\n",
             a.s, w, es, es, s.s);
        return 1;
    }
    case M(UNPCKLPS): case M(VUNPCKLPS): case M(UNPCKHPS): case M(VUNPCKHPS):
        return vbinary(off, in, w / 16, w, 1, (m == M(UNPCKLPS) || m == M(VUNPCKLPS))
            ? "rr.d[i * 4] = a.d[i * 4]; rr.d[i * 4 + 1] = b.d[i * 4]; rr.d[i * 4 + 2] = a.d[i * 4 + 1]; rr.d[i * 4 + 3] = b.d[i * 4 + 1];"
            : "rr.d[i * 4] = a.d[i * 4 + 2]; rr.d[i * 4 + 1] = b.d[i * 4 + 2]; rr.d[i * 4 + 2] = a.d[i * 4 + 3]; rr.d[i * 4 + 3] = b.d[i * 4 + 3];");
    case M(UNPCKLPD): case M(VUNPCKLPD): case M(UNPCKHPD): case M(VUNPCKHPD):
        return vbinary(off, in, w / 16, w, 1, (m == M(UNPCKLPD) || m == M(VUNPCKLPD))
            ? "rr.q[i * 2] = a.q[i * 2]; rr.q[i * 2 + 1] = b.q[i * 2];" : "rr.q[i * 2] = a.q[i * 2 + 1]; rr.q[i * 2 + 1] = b.q[i * 2 + 1];");
    case M(PSLLW): case M(VPSLLW): case M(PSLLD): case M(VPSLLD): case M(PSLLQ): case M(VPSLLQ): case M(PSRLW): case M(VPSRLW):
    case M(PSRLD): case M(VPSRLD): case M(PSRLQ): case M(VPSRLQ): case M(PSRAW): case M(VPSRAW): case M(PSRAD): case M(VPSRAD):
    case M(PSLLDQ): case M(VPSLLDQ): case M(PSRLDQ): case M(VPSRLDQ): {
        const BbOp *src = in->vex ? &in->op[1] : &in->op[0], *cnt = in->vex ? &in->op[2] : &in->op[1];
        Str n;
        if (!vread(off, in, src, &a) || !vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
        if (cnt->type == OP_IMM) n = str("%" PRIu64 "ull", (uint64_t)cnt->disp & 0xff);
        else if (!vread(off, in, cnt, &b)) return 0;
        else n = str("(%s).q[0]", b.s);
        const char *body;
        switch (m) {
        case M(PSLLW): case M(VPSLLW): body = "for (int i = 0; i < %d / 2; ++i) rr.w[i] = n > 15 ? 0 : (uint16_t)(x.w[i] << n);"; break;
        case M(PSLLD): case M(VPSLLD): body = "for (int i = 0; i < %d / 4; ++i) rr.d[i] = n > 31 ? 0 : x.d[i] << n;"; break;
        case M(PSLLQ): case M(VPSLLQ): body = "for (int i = 0; i < %d / 8; ++i) rr.q[i] = n > 63 ? 0 : x.q[i] << n;"; break;
        case M(PSRLW): case M(VPSRLW): body = "for (int i = 0; i < %d / 2; ++i) rr.w[i] = n > 15 ? 0 : (uint16_t)(x.w[i] >> n);"; break;
        case M(PSRLD): case M(VPSRLD): body = "for (int i = 0; i < %d / 4; ++i) rr.d[i] = n > 31 ? 0 : x.d[i] >> n;"; break;
        case M(PSRLQ): case M(VPSRLQ): body = "for (int i = 0; i < %d / 8; ++i) rr.q[i] = n > 63 ? 0 : x.q[i] >> n;"; break;
        case M(PSRAW): case M(VPSRAW): body = "for (int i = 0; i < %d / 2; ++i) rr.sw[i] = (int16_t)(x.sw[i] >> (n > 15 ? 15 : n));"; break;
        case M(PSRAD): case M(VPSRAD): body = "for (int i = 0; i < %d / 4; ++i) rr.sd[i] = x.sd[i] >> (n > 31 ? 31 : n);"; break;
        case M(PSLLDQ): case M(VPSLLDQ):
            body = "for (int h = 0; h < %d / 16; ++h) for (int i = 0; i < 16; ++i) rr.b[h * 16 + i] = (uint64_t)i >= n ? x.b[h * 16 + i - n] : 0;"; break;
        default:
            body = "for (int h = 0; h < %d / 16; ++h) for (int i = 0; i < 16; ++i) rr.b[h * 16 + i] = i + n < 16 ? x.b[h * 16 + i + n] : 0;"; break;
        }
        emit("{ const BbVec x = %s; const uint64_t n = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); ", a.s, n.s);
        emit(body, w);
        emit(" %s }\n", s.s);
        return 1;
    }
    case M(EXTRACTPS): case M(VEXTRACTPS): case M(PEXTRD): case M(VPEXTRD): case M(PEXTRQ): case M(VPEXTRQ):
    case M(PEXTRW): case M(VPEXTRW): case M(PEXTRB): case M(VPEXTRB): {
        if (in->count < 3 || in->op[2].type != OP_IMM || !vread(off, in, &in->op[1], &a)) return 0;
        const int imm = (int)in->op[2].disp;
        const Str v = (m == M(PEXTRQ) || m == M(VPEXTRQ)) ? str("x.q[%d]", imm & 1) : (m == M(PEXTRW) || m == M(VPEXTRW)) ? str("x.w[%d]", imm & 7)
                    : (m == M(PEXTRB) || m == M(VPEXTRB)) ? str("x.b[%d]", imm & 15) : str("x.d[%d]", imm & 3);
        BbOp dst = in->op[0];
        if (dst.type == OP_REG && dst.size < 4) dst.size = 4;
        Str wr;
        if (!write_op(off, in, &dst, v.s, &wr)) return 0;
        emit("{ const BbVec x = %s; %s }\n", a.s, wr.s);
        return 1;
    }
    case M(PINSRD): case M(VPINSRD): case M(PINSRQ): case M(VPINSRQ): case M(PINSRW): case M(VPINSRW): case M(PINSRB): case M(VPINSRB): {
        const VOps o = vops3(in);
        Str g;
        if (!o.imm || !vread(off, in, o.s1, &a) || !read_op(off, in, o.s2, o.s2->size, &g) || !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        const int imm = (int)o.imm->disp;
        const Str set = (m == M(PINSRQ) || m == M(VPINSRQ)) ? str("rr.q[%d] = v;", imm & 1)
                      : (m == M(PINSRW) || m == M(VPINSRW)) ? str("rr.w[%d] = (uint16_t)v;", imm & 7)
                      : (m == M(PINSRB) || m == M(VPINSRB)) ? str("rr.b[%d] = (uint8_t)v;", imm & 15) : str("rr.d[%d] = (uint32_t)v;", imm & 3);
        emit("{ BbVec rr = %s; const uint64_t v = %s; %s %s }\n", a.s, g.s, set.s, s.s);
        return 1;
    }
    case M(PALIGNR): case M(VPALIGNR): {
        const VOps o = vops3(in);
        if (!o.imm) return 0;
        const Str body = str("uint8_t cat[32]; memcpy(cat, b.b + i * 16, 16); memcpy(cat + 16, a.b + i * 16, 16); "
                             "for (int k = 0; k < 16; ++k) rr.b[i * 16 + k] = k + %d < 32 ? cat[k + %d] : 0;",
                             (int)o.imm->disp & 0xff, (int)o.imm->disp & 0xff);
        return vbinary(off, in, w / 16, w, 1, body.s);
    }
    case M(PSHUFB): case M(VPSHUFB):
        return vbinary(off, in, w, w, 1, "rr.b[i] = (b.b[i] & 0x80) ? 0 : a.b[(i & ~15) + (b.b[i] & 15)];");
    case M(PUNPCKLBW): case M(VPUNPCKLBW): case M(PUNPCKHBW): case M(VPUNPCKHBW): case M(PUNPCKLWD): case M(VPUNPCKLWD):
    case M(PUNPCKHWD): case M(VPUNPCKHWD): case M(PUNPCKLDQ): case M(VPUNPCKLDQ): case M(PUNPCKHDQ): case M(VPUNPCKHDQ):
    case M(PUNPCKLQDQ): case M(VPUNPCKLQDQ): case M(PUNPCKHQDQ): case M(VPUNPCKHQDQ): {
        const char *name = ZydisMnemonicGetString((ZydisMnemonic)m);
        const char *kind = strstr(name, "unpck") + 5; /* lbw, hwd, ldq, hqdq... */
        const int high = kind[0] == 'h';
        const int es = !strcmp(kind + 1, "bw") ? 1 : !strcmp(kind + 1, "wd") ? 2 : !strcmp(kind + 1, "dq") ? 4 : 8;
        const Str body = str("for (int k = 0; k < %d; ++k) { memcpy(rr.b + i * 16 + k * %d, a.b + i * 16 + %d + k * %d, %d); "
                             "memcpy(rr.b + i * 16 + k * %d + %d, b.b + i * 16 + %d + k * %d, %d); }",
                             8 / es, 2 * es, high ? 8 : 0, es, es, 2 * es, es, high ? 8 : 0, es, es);
        return vbinary(off, in, w / 16, w, 1, body.s);
    }
    case M(PACKSSDW): case M(VPACKSSDW): case M(PACKUSDW): case M(VPACKUSDW):
    case M(PACKSSWB): case M(VPACKSSWB): case M(PACKUSWB): case M(VPACKUSWB): {
        const int dw = m == M(PACKSSDW) || m == M(VPACKSSDW) || m == M(PACKUSDW) || m == M(VPACKUSDW);
        const int us = m == M(PACKUSDW) || m == M(VPACKUSDW) || m == M(PACKUSWB) || m == M(VPACKUSWB);
        const Str body = dw ? str("for (int k = 0; k < 4; ++k) { rr.%s[i * 8 + k] = %s(a.sd[i * 4 + k]); rr.%s[i * 8 + 4 + k] = %s(b.sd[i * 4 + k]); }",
                                  us ? "w" : "sw", us ? "rc_usat16" : "rc_sat16", us ? "w" : "sw", us ? "rc_usat16" : "rc_sat16")
                            : str("for (int k = 0; k < 8; ++k) { rr.%s[i * 16 + k] = %s(a.sw[i * 8 + k]); rr.%s[i * 16 + 8 + k] = %s(b.sw[i * 8 + k]); }",
                                  us ? "b" : "sb", us ? "rc_usat8" : "rc_sat8", us ? "b" : "sb", us ? "rc_usat8" : "rc_sat8");
        return vbinary(off, in, w / 16, w, 1, body.s);
    }
    case M(MOVLPS): case M(VMOVLPS): case M(MOVLPD): case M(VMOVLPD): case M(MOVHPS): case M(VMOVHPS): case M(MOVHPD): case M(VMOVHPD): {
        const int high = m == M(MOVHPS) || m == M(VMOVHPS) || m == M(MOVHPD) || m == M(VMOVHPD);
        const BbOp *d = &in->op[0], *last = &in->op[in->count - 1];
        Str ad;
        int stack;
        if (d->type == OP_MEM) {
            if (!vread(off, in, &in->op[1], &a) || !address(off, in, d, &ad, &stack)) return 0;
            emit("{ const BbVec x = %s; %s(%s, 8, x.q[%d]); }\n", a.s, st_fn(stack), ad.s, high);
            return 1;
        }
        if (!vreg(d) || last->type != OP_MEM || !vread(off, in, in->count == 3 ? &in->op[1] : d, &a) ||
            !address(off, in, last, &ad, &stack) || !vwrite(off, in, d, "rr", 16, &s)) return 0;
        {
            emit("{ BbVec rr = %s; rr.q[%d] = %s(%s, 8); %s }\n", a.s, high, ld_op_fn(off, in, last, stack), ad.s, s.s);
        }
        return 1;
    }
    case M(VINSERTF128): case M(VINSERTI128):
        if (in->count < 4 || in->op[3].type != OP_IMM || !vread(off, in, &in->op[1], &a) || !vread(off, in, &in->op[2], &b) ||
            !vwrite(off, in, &in->op[0], "rr", 32, &s)) return 0;
        emit("{ BbVec rr = %s; const BbVec x = %s; memcpy(rr.b + %d, x.b, 16); %s }\n", a.s, b.s, (in->op[3].disp & 1) ? 16 : 0, s.s);
        return 1;
    case M(VEXTRACTF128): case M(VEXTRACTI128):
        if (in->count < 3 || in->op[2].type != OP_IMM || !vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", 16, &s)) return 0;
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); memcpy(rr.b, x.b + %d, 16); %s }\n", a.s,
             (in->op[2].disp & 1) ? 16 : 0, s.s);
        return 1;
    case M(VPERM2F128): case M(VPERM2I128): {
        if (in->count < 4 || in->op[3].type != OP_IMM || !vread(off, in, &in->op[1], &a) || !vread(off, in, &in->op[2], &b) ||
            !vwrite(off, in, &in->op[0], "rr", 32, &s)) return 0;
        const int imm = (int)in->op[3].disp;
        emit("{ const BbVec a = %s, b = %s; BbVec rr;", a.s, b.s);
        for (int h = 0; h < 2; ++h) {
            const int sel = (imm >> (h * 4)) & 0xf;
            if (sel & 8) emit(" memset(rr.b + %d, 0, 16);", h * 16);
            else emit(" memcpy(rr.b + %d, %s.b + %d, 16);", h * 16, (sel & 2) ? "b" : "a", (sel & 1) ? 16 : 0);
        }
        emit(" %s }\n", s.s);
        return 1;
    }
    case M(PTEST): case M(VPTEST): case M(VTESTPS): case M(VTESTPD): {
        if (!vread(off, in, &in->op[0], &a) || !vread(off, in, &in->op[1], &b)) return 0;
        const uint64_t lane = m == M(VTESTPS) ? UINT64_C(0x8000000080000000) :
                              m == M(VTESTPD) ? UINT64_C(0x8000000000000000) : ~UINT64_C(0);
        emit("{ const BbVec a = %s, b = %s; uint64_t and_ = 0, andn = 0; for (int i = 0; i < %d; ++i) { and_ |= a.q[i] & b.q[i] & 0x%" PRIx64 "ull; "
             "andn |= ~a.q[i] & b.q[i] & 0x%" PRIx64 "ull; } fl = (" FLAGS_NOW " & ~(uint64_t)F_ARITH) | (and_ ? 0 : F_ZF) | (andn ? 0 : F_CF); "
             "fk = FK_CPU; }\n", a.s, b.s, w / 8, lane, lane);
        return 1;
    }
    case M(CVTSS2SD): case M(VCVTSS2SD): case M(CVTSD2SS): case M(VCVTSD2SS): {
        const VOps o = vops3(in);
        if (o.imm || !vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        emit("{ BbVec rr = %s; const BbVec x = %s; %s %s }\n", a.s, b.s,
             (m == M(CVTSS2SD) || m == M(VCVTSS2SD)) ? "rr.fd[0] = x.f[0];" : "rr.f[0] = (float)x.fd[0];", s.s);
        return 1;
    }
    case M(ROUNDSS): case M(VROUNDSS): case M(ROUNDSD): case M(VROUNDSD): {
        const VOps o = vops3(in);
        if (!o.imm || !vread(off, in, o.s1, &a) || !vread(off, in, o.s2, &b) || !vwrite(off, in, o.dst, "rr", 16, &s)) return 0;
        const int imm = (int)o.imm->disp;
        emit("{ BbVec rr = %s; const BbVec x = %s; %s %s }\n", a.s, b.s, (m == M(ROUNDSD) || m == M(VROUNDSD))
             ? str("rr.fd[0] = rc_round_mode(x.fd[0], %d, c->mxcsr);", imm).s : str("rr.f[0] = (float)rc_round_mode(x.f[0], %d, c->mxcsr);", imm).s, s.s);
        return 1;
    }
    case M(ROUNDPS): case M(VROUNDPS): case M(ROUNDPD): case M(VROUNDPD): {
        const VOps o = vops1(in);
        if (!o.imm || !vread(off, in, o.s2, &a) || !vwrite(off, in, o.dst, "rr", w, &s)) return 0;
        const int imm = (int)o.imm->disp, dbl = m == M(ROUNDPD) || m == M(VROUNDPD);
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); for (int i = 0; i < %d; ++i) %s %s }\n", a.s, dbl ? w / 8 : w / 4,
             dbl ? str("rr.fd[i] = rc_round_mode(x.fd[i], %d, c->mxcsr);", imm).s : str("rr.f[i] = (float)rc_round_mode(x.f[i], %d, c->mxcsr);", imm).s, s.s);
        return 1;
    }
    case M(PMOVZXBW): case M(VPMOVZXBW): case M(PMOVZXBD): case M(VPMOVZXBD): case M(PMOVZXWD): case M(VPMOVZXWD):
    case M(PMOVZXDQ): case M(VPMOVZXDQ): case M(PMOVSXBW): case M(VPMOVSXBW): case M(PMOVSXWD): case M(VPMOVSXWD):
    case M(PMOVSXDQ): case M(VPMOVSXDQ): case M(PMOVSXBD): case M(VPMOVSXBD): {
        if (!vread(off, in, &in->op[1], &a) || !vwrite(off, in, &in->op[0], "rr", w, &s)) return 0;
        const char *body;
        int lanes;
        switch (m) {
        case M(PMOVZXBW): case M(VPMOVZXBW): body = "rr.w[i] = x.b[i];"; lanes = w / 2; break;
        case M(PMOVZXBD): case M(VPMOVZXBD): body = "rr.d[i] = x.b[i];"; lanes = w / 4; break;
        case M(PMOVZXWD): case M(VPMOVZXWD): body = "rr.d[i] = x.w[i];"; lanes = w / 4; break;
        case M(PMOVZXDQ): case M(VPMOVZXDQ): body = "rr.q[i] = x.d[i];"; lanes = w / 8; break;
        case M(PMOVSXBW): case M(VPMOVSXBW): body = "rr.sw[i] = x.sb[i];"; lanes = w / 2; break;
        case M(PMOVSXWD): case M(VPMOVSXWD): body = "rr.sd[i] = x.sw[i];"; lanes = w / 4; break;
        case M(PMOVSXDQ): case M(VPMOVSXDQ): body = "rr.sq[i] = x.sd[i];"; lanes = w / 8; break;
        default: body = "rr.sd[i] = x.sb[i];"; lanes = w / 4; break;
        }
        emit("{ const BbVec x = %s; BbVec rr; memset(&rr, 0, sizeof(rr)); for (int i = 0; i < %d; ++i) %s %s }\n", a.s, lanes, body, s.s);
        return 1;
    }
    case M(SHUFPD): case M(VSHUFPD): {
        const VOps o = vops3(in);
        if (!o.imm) return 0;
        const int imm = (int)o.imm->disp;
        const Str body = str("rr.q[i * 2] = a.q[i * 2 + ((%d >> (i * 2)) & 1)]; rr.q[i * 2 + 1] = b.q[i * 2 + ((%d >> (i * 2 + 1)) & 1)];", imm, imm);
        return vbinary(off, in, w / 16, w, 1, body.s);
    }
    case M(VPERMILPD): case M(PSHUFLW): case M(VPSHUFLW): case M(PSHUFHW): case M(VPSHUFHW): {
        if (m == M(VPERMILPD) && in->op[2].type != OP_IMM) /* the variable form */
            return vbinary(off, in, w / 16, w, 1, "for (int k = 0; k < 2; ++k) rr.q[i * 2 + k] = a.q[i * 2 + ((b.q[i * 2 + k] >> 1) & 1)];");
        const VOps o = vops1(in);
        if (!o.imm || !vread(off, in, o.s2, &a) || !vwrite(off, in, o.dst, "rr", w, &s)) return 0;
        const int imm = (int)o.imm->disp;
        const Str body = m == M(VPERMILPD) ? str("for (int k = 0; k < 2; ++k) rr.q[h * 2 + k] = a.q[h * 2 + ((%d >> (h * 2 + k)) & 1)];", imm)
                       : (m == M(PSHUFLW) || m == M(VPSHUFLW)) ? str("for (int k = 0; k < 4; ++k) rr.w[h * 8 + k] = a.w[h * 8 + ((%d >> (k * 2)) & 3)];", imm)
                       : str("for (int k = 0; k < 4; ++k) rr.w[h * 8 + 4 + k] = a.w[h * 8 + 4 + ((%d >> (k * 2)) & 3)];", imm);
        emit("{ const BbVec a = %s; BbVec rr = a; for (int h = 0; h < %d; ++h) { %s } %s }\n", a.s, w / 16, body.s, s.s);
        return 1;
    }
    case M(MASKMOVDQU): case M(VMASKMOVDQU):
        if (in->count >= 3 && in->op[2].type == OP_MEM && in->op[2].segment) return 0;
        if (!vread(off, in, &in->op[0], &a) || !vread(off, in, &in->op[1], &b)) return 0;
        /* Keep dst volatile so -O2 cannot hoist/vectorize into unconditional accesses on unmasked bytes. */
        emit("{ const BbVec v = %s, mk = %s; volatile uint8_t *dst = (volatile uint8_t *)(uintptr_t)r[RDI]; %s"
             "for (int i = 0; i < 16; ++i) if (mk.b[i] & 0x80) dst[i] = v.b[i]; }\n",
             a.s, b.s, func_ordered ? "bb_fence_store(); " : "");
        return 1;
    case M(VZEROUPPER): case M(VZEROALL): {
        const int off_b = (m == M(VZEROUPPER)) ? 16 : 0;
        const int len_b = (m == M(VZEROUPPER)) ? 16 : 32;
        emit("{");
        for (int k = 0; k < 16; ++k) {
            if (vused >> k & 1) emit(" memset(xmm[%d].b + %d, 0, %d);", k, off_b, len_b);
            else emit(" memset(c->v[%d].b + %d, 0, %d);", k, off_b, len_b);
        }
        emit(" }\n");
        return 1;
    }
    default: {
        /* Integer lanes (the interpreter's ibinary): rr.field[i] = (type)(expr). */
        static const struct { int m, vm, es; const char *field, *type, *expr; } lanes[] = {
            {M(PADDB), M(VPADDB), 1, "b", "uint8_t", "a.b[i] + b.b[i]"},
            {M(PADDW), M(VPADDW), 2, "w", "uint16_t", "a.w[i] + b.w[i]"},
            {M(PSUBB), M(VPSUBB), 1, "b", "uint8_t", "a.b[i] - b.b[i]"},
            {M(PSUBW), M(VPSUBW), 2, "w", "uint16_t", "a.w[i] - b.w[i]"},
            {M(PADDSW), M(VPADDSW), 2, "sw", "int16_t", "rc_sat16(a.sw[i] + b.sw[i])"},
            {M(PADDUSW), M(VPADDUSW), 2, "w", "uint16_t", "rc_usat16(a.w[i] + b.w[i])"},
            {M(PSUBSW), M(VPSUBSW), 2, "sw", "int16_t", "rc_sat16(a.sw[i] - b.sw[i])"},
            {M(PSUBUSW), M(VPSUBUSW), 2, "w", "uint16_t", "rc_usat16(a.w[i] - b.w[i])"},
            {M(PADDSB), M(VPADDSB), 1, "sb", "int8_t", "rc_sat8(a.sb[i] + b.sb[i])"},
            {M(PADDUSB), M(VPADDUSB), 1, "b", "uint8_t", "rc_usat8(a.b[i] + b.b[i])"},
            {M(PSUBSB), M(VPSUBSB), 1, "sb", "int8_t", "rc_sat8(a.sb[i] - b.sb[i])"},
            {M(PSUBUSB), M(VPSUBUSB), 1, "b", "uint8_t", "rc_usat8(a.b[i] - b.b[i])"},
            {M(PMULLW), M(VPMULLW), 2, "w", "uint16_t", "a.sw[i] * b.sw[i]"},
            {M(PMULHW), M(VPMULHW), 2, "w", "uint16_t", "(a.sw[i] * b.sw[i]) >> 16"},
            {M(PMULHUW), M(VPMULHUW), 2, "w", "uint16_t", "((uint32_t)a.w[i] * b.w[i]) >> 16"},
            {M(PMULLD), M(VPMULLD), 4, "d", "uint32_t", "(uint32_t)((int64_t)a.sd[i] * b.sd[i])"},
            {M(PMULUDQ), M(VPMULUDQ), 8, "q", "uint64_t", "(uint64_t)a.d[i * 2] * b.d[i * 2]"},
            {M(PMULDQ), M(VPMULDQ), 8, "q", "uint64_t", "(uint64_t)((int64_t)a.sd[i * 2] * b.sd[i * 2])"},
            {M(PAVGB), M(VPAVGB), 1, "b", "uint8_t", "(a.b[i] + b.b[i] + 1) >> 1"},
            {M(PAVGW), M(VPAVGW), 2, "w", "uint16_t", "(a.w[i] + b.w[i] + 1) >> 1"},
            {M(PMINSD), M(VPMINSD), 4, "sd", "int32_t", "a.sd[i] < b.sd[i] ? a.sd[i] : b.sd[i]"},
            {M(PMAXSD), M(VPMAXSD), 4, "sd", "int32_t", "a.sd[i] > b.sd[i] ? a.sd[i] : b.sd[i]"},
            {M(PMINUD), M(VPMINUD), 4, "d", "uint32_t", "a.d[i] < b.d[i] ? a.d[i] : b.d[i]"},
            {M(PMAXUD), M(VPMAXUD), 4, "d", "uint32_t", "a.d[i] > b.d[i] ? a.d[i] : b.d[i]"},
            {M(PMINSW), M(VPMINSW), 2, "sw", "int16_t", "a.sw[i] < b.sw[i] ? a.sw[i] : b.sw[i]"},
            {M(PMAXSW), M(VPMAXSW), 2, "sw", "int16_t", "a.sw[i] > b.sw[i] ? a.sw[i] : b.sw[i]"},
            {M(PMINUW), M(VPMINUW), 2, "w", "uint16_t", "a.w[i] < b.w[i] ? a.w[i] : b.w[i]"},
            {M(PMAXUW), M(VPMAXUW), 2, "w", "uint16_t", "a.w[i] > b.w[i] ? a.w[i] : b.w[i]"},
            {M(PMINUB), M(VPMINUB), 1, "b", "uint8_t", "a.b[i] < b.b[i] ? a.b[i] : b.b[i]"},
            {M(PMAXUB), M(VPMAXUB), 1, "b", "uint8_t", "a.b[i] > b.b[i] ? a.b[i] : b.b[i]"},
            {M(PMINSB), M(VPMINSB), 1, "sb", "int8_t", "a.sb[i] < b.sb[i] ? a.sb[i] : b.sb[i]"},
            {M(PMAXSB), M(VPMAXSB), 1, "sb", "int8_t", "a.sb[i] > b.sb[i] ? a.sb[i] : b.sb[i]"},
            {M(PCMPEQW), M(VPCMPEQW), 2, "w", "uint16_t", "a.w[i] == b.w[i] ? 0xffff : 0"},
            {M(PCMPGTB), M(VPCMPGTB), 1, "b", "uint8_t", "a.sb[i] > b.sb[i] ? 0xff : 0"},
            {M(PCMPGTW), M(VPCMPGTW), 2, "w", "uint16_t", "a.sw[i] > b.sw[i] ? 0xffff : 0"},
            {M(PCMPGTD), M(VPCMPGTD), 4, "d", "uint32_t", "a.sd[i] > b.sd[i] ? ~0u : 0"},
            {M(PCMPGTQ), M(VPCMPGTQ), 8, "q", "uint64_t", "a.sq[i] > b.sq[i] ? ~0ull : 0"},
            {M(PABSD), M(VPABSD), 4, "d", "uint32_t", "b.sd[i] < 0 ? -(uint32_t)b.sd[i] : (uint32_t)b.sd[i]"},
            {M(PABSW), M(VPABSW), 2, "w", "uint16_t", "b.sw[i] < 0 ? -b.sw[i] : b.sw[i]"},
            {M(PABSB), M(VPABSB), 1, "b", "uint8_t", "b.sb[i] < 0 ? -b.sb[i] : b.sb[i]"},
        };
        for (size_t k = 0; k < sizeof(lanes) / sizeof(lanes[0]); ++k)
            if (lanes[k].m == m || lanes[k].vm == m)
                return vbinary(off, in, w / lanes[k].es, w, 1, str("rr.%s[i] = (%s)(%s);", lanes[k].field, lanes[k].type, lanes[k].expr).s);
        return 0;
    }
    }
}

/* Locked read-modify-writes (and xadd, cmpxchg): a compare-and-exchange loop, as the interpreter. */
static int translate_atomic(uint64_t off, const BbInsn *in) {
    const int m = in->mnemonic;
    const BbOp *d = &in->op[0], *src = &in->op[1];
    if (d->type != OP_MEM) return 0;
    const int size = d->size;
    if (size != 1 && size != 2 && size != 4 && size != 8) return 0;
    Str ad, b, w;
    int stack;
    if (!address(off, in, d, &ad, &stack)) return 0;
    const uint64_t mk = mask(size);
    switch (m) {
    case M(ADD): case M(SUB): case M(AND): case M(OR): case M(XOR): {
        const char *op = m == M(ADD) ? "+" : m == M(SUB) ? "-" : m == M(AND) ? "&" : m == M(OR) ? "|" : "^";
        if (!read_op(off, in, src, size, &b)) return 0;
        emit("{ const uint64_t ea = %s; const uint64_t b = %s; uint64_t a, seen; do a = rc_ld(ea, %d); "
             "while (!rc_cas(ea, %d, a, (a %s b) & 0x%" PRIx64 "ull, &seen)); const uint64_t v = (a %s b) & 0x%" PRIx64 "ull; "
             "@Ffk = %s; fa = a; fb = b; fr = v; fz = %d; @f }\n", ad.s, b.s, size, size, op, mk, op, mk,
             m == M(ADD) ? "FK_ADD" : m == M(SUB) ? "FK_SUB" : "FK_LOGIC", size);
        return 1;
    }
    case M(INC): case M(DEC): {
        const char *op = m == M(INC) ? "+" : "-";
        emit("{ const uint64_t ea = %s; @Ffcf = " COND "; @f uint64_t a, seen; do a = rc_ld(ea, %d); "
             "while (!rc_cas(ea, %d, a, (a %s 1) & 0x%" PRIx64 "ull, &seen)); const uint64_t v = (a %s 1) & 0x%" PRIx64 "ull; "
             "@Ffk = %s; fa = a; fb = 1; fr = v; fz = %d; @f }\n", ad.s, 2, size, size, op, mk, op, mk,
             m == M(INC) ? "FK_INC" : "FK_DEC", size);
        return 1;
    }
    case M(XADD): {
        if (!gpr(src) || !read_op(off, in, src, size, &b) || !write_op(off, in, src, "a", &w)) return 0;
        emit("{ const uint64_t ea = %s; const uint64_t b = %s; uint64_t a, seen; do a = rc_ld(ea, %d); "
             "while (!rc_cas(ea, %d, a, (a + b) & 0x%" PRIx64 "ull, &seen)); @Ffk = FK_ADD; fa = a; fb = b; "
             "fr = (a + b) & 0x%" PRIx64 "ull; fz = %d; @f %s }\n", ad.s, b.s, size, size, mk, mk, size, w.s);
        return 1;
    }
    case M(CMPXCHG): {
        const BbOp rax = {.type = OP_REG, .kind = RK_GPR, .reg = RAX, .size = (uint8_t)size};
        Str e;
        if (!gpr(src) || !read_op(off, in, src, size, &b) || !read_op(off, in, &rax, size, &e) ||
            !write_op(off, in, &rax, "seen", &w))
            return 0;
        emit("{ const uint64_t ea = %s; const uint64_t e = (%s) & 0x%" PRIx64 "ull; uint64_t seen; "
             "const int ok = rc_cas(ea, %d, e, %s, &seen); @Ffk = FK_SUB; fa = e; fb = seen; fr = (e - seen) & 0x%" PRIx64 "ull; "
             "fz = %d; @f if (!ok) { %s } }\n", ad.s, e.s, mk, size, b.s, mk, size, w.s);
        return 1;
    }
    default:
        return 0;
    }
}

/* Sign extensions of rax; adc/sbb; bt/bts/btr/btc; shifts by cl. */
static int translate_extra(uint64_t off, const BbInsn *in) {
    const int m = in->mnemonic;
    const BbOp *d = &in->op[0], *src = &in->op[1];
    static const char *const sext[9] = {0, "int8_t", "int16_t", 0, "int32_t", 0, 0, 0, "int64_t"};
    Str a, b, w, ad;
    int stack = 0;
    switch (m) {
    case M(CBW): emit("r[RAX] = (r[RAX] & ~0xffffull) | ((uint64_t)(int16_t)(int8_t)r[RAX] & 0xffff);\n"); return 1;
    case M(CWDE): emit("r[RAX] = (uint32_t)(int32_t)(int16_t)r[RAX];\n"); return 1;
    case M(CDQE): emit("r[RAX] = (uint64_t)(int64_t)(int32_t)r[RAX];\n"); return 1;
    case M(CWD): emit("r[RDX] = (r[RDX] & ~0xffffull) | (((int16_t)r[RAX] < 0) ? 0xffff : 0);\n"); return 1;
    case M(CDQ): emit("r[RDX] = ((int32_t)r[RAX] < 0) ? 0xffffffffu : 0;\n"); return 1;
    case M(CQO): emit("r[RDX] = ((int64_t)r[RAX] < 0) ? ~0ull : 0;\n"); return 1;
    case M(ADC): case M(SBB): {
        const int size = d->size;
        if (!(gpr(d) || d->type == OP_MEM) || !read_op(off, in, src, size, &b)) return 0;
        emit("{ const uint64_t cy = " COND "; ", 2);
        if (d->type == OP_MEM) {
            if (!address(off, in, d, &ad, &stack)) return 0;
            emit("const uint64_t ea = %s; const uint64_t a = %s(ea, %d); ", ad.s, ld_fn(stack, 0), size);
        } else {
            if (!read_op(off, in, d, size, &a)) return 0;
            emit("const uint64_t a = %s; ", a.s);
        }
        const char *op = m == M(ADC) ? "+" : "-";
        emit("const uint64_t b = %s; const uint64_t v = (a %s b %s cy) & 0x%" PRIx64 "ull; "
             "@Ffl = rc_carry_flags(rc_flags(fk, fa, fb, fr, fz, fcf, fl), %d, a, b, cy, v, %d); fk = FK_CPU;@f ",
             b.s, op, op, mask(size), m == M(SBB), size);
        if (d->type == OP_MEM) emit("%s(ea, %d, v);", st_fn(stack), size);
        else {
            if (!write_op(off, in, d, "v", &w)) return 0;
            emit("%s", w.s);
        }
        emit(" }\n");
        return 1;
    }
    case M(BT): case M(BTS): case M(BTR): case M(BTC): {
        const int size = d->size, bits = size * 8;
        if (size < 2 || !read_op(off, in, src, size, &b)) return 0;
        const char *calc = m == M(BTS) ? "a | bm" : m == M(BTR) ? "a & ~bm" : m == M(BTC) ? "a ^ bm" : "a";
        emit("{ ");
        if (d->type == OP_MEM) { /* register bit offsets (reaching outside the operand): the interpreter */
            if (src->type != OP_IMM || !address(off, in, d, &ad, &stack)) return 0;
            emit("const uint64_t ea = %s; const unsigned bit = (unsigned)(%s) & %d; ", ad.s, b.s, bits - 1);
            emit("const uint64_t a = %s(ea, %d); ", ld_fn(stack, 0), size);
        } else if (gpr(d)) {
            if (!read_op(off, in, d, size, &a)) return 0;
            emit("const uint64_t a = %s; const unsigned bit = (unsigned)(%s) & %d; ", a.s, b.s, bits - 1);
        } else {
            return 0;
        }
        emit("const uint64_t bm = 1ull << bit; fl = (rc_flags(fk, fa, fb, fr, fz, fcf, fl) & ~(uint64_t)F_CF) | "
             "((a & bm) ? F_CF : 0); fk = FK_CPU; ");
        if (m != M(BT)) {
            emit("const uint64_t v = %s; ", calc);
            if (d->type == OP_MEM) emit("%s(ea, %d, v);", st_fn(stack), size);
            else {
                if (!write_op(off, in, d, "v", &w)) return 0;
                emit("%s", w.s);
            }
        }
        emit(" }\n");
        return 1;
    }
    case M(SHL): case M(SHR): case M(SAR): {
        if (in->count < 2 || src->type != OP_REG || src->reg != RCX || src->size != 1) return 0;
        const int size = d->size, bits = size * 8;
        if (!sext[size]) return 0;
        emit("{ const unsigned n = (unsigned)r[RCX] & %d; if (n) { ", size == 8 ? 63 : 31);
        if (d->type == OP_MEM) {
            if (!address(off, in, d, &ad, &stack)) return 0;
            emit("const uint64_t ea = %s; const uint64_t a = %s(ea, %d); ", ad.s, ld_fn(stack, 0), size);
        } else if (gpr(d)) {
            if (!read_op(off, in, d, size, &a)) return 0;
            emit("const uint64_t a = %s; ", a.s);
        } else {
            return 0;
        }
        if (m == M(SHL)) emit("const uint64_t v = n >= %d ? 0 : (a << n) & 0x%" PRIx64 "ull; ", bits, mask(size));
        else if (m == M(SHR)) emit("const uint64_t v = n >= %d ? 0 : a >> n; ", bits);
        else emit("const uint64_t v = (uint64_t)((int64_t)(%s)a >> (n >= %d ? %d : n)) & 0x%" PRIx64 "ull; ", sext[size], bits,
                  bits - 1, mask(size));
        emit("@Ffl = rc_shift_flags(rc_flags(fk, fa, fb, fr, fz, fcf, fl), %d, %s, n, v, %d); fk = FK_CPU;@f ",
             m == M(SHL) ? 0 : m == M(SHR) ? 1 : 2, m == M(SAR) ? str("(uint64_t)(int64_t)(%s)a", sext[size]).s : "a", size);
        if (d->type == OP_MEM) emit("%s(ea, %d, v);", st_fn(stack), size);
        else {
            if (!write_op(off, in, d, "v", &w)) return 0;
            emit("%s", w.s);
        }
        emit(" } }\n");
        return 1;
    }
    default:
        return 0;
    }
}

/* shl/shr/sar by a constant; imul with two or three operands. */
static int translate_shift_mul(uint64_t off, const BbInsn *in) {
    const int m = in->mnemonic;
    const BbOp *d = &in->op[0];
    const int size = d->size;
    if (size != 4 && size != 8 && size != 2 && size != 1) return 0;
    static const char *const sext[9] = {0, "int8_t", "int16_t", 0, "int32_t", 0, 0, 0, "int64_t"};
    Str a, w;
    if (m == M(SHL) || m == M(SHR) || m == M(SAR)) {
        unsigned count = 1;
        if (in->count > 1) {
            if (in->op[1].type != OP_IMM) return 0; /* by cl */
            count = (unsigned)in->op[1].disp;
        }
        count &= size == 8 ? 63 : 31;
        if (!count) { emit("/* shift by 0 */\n"); return 1; }
        const int bits = size * 8;
        Str da;
        int stack = 0;
        emit("{ ");
        if (d->type == OP_MEM) {
            if (!address(off, in, d, &da, &stack)) return 0;
            emit("const uint64_t ea = %s; const uint64_t a = %s(ea, %d); ", da.s, ld_fn(stack, 0), size);
        } else if (gpr(d)) {
            if (!read_op(off, in, d, size, &a)) return 0;
            emit("const uint64_t a = %s; ", a.s);
        } else {
            return 0;
        }
        if (m == M(SHL)) emit("const uint64_t v = %s; ", count >= (unsigned)bits ? "0" : str("(a << %u) & 0x%" PRIx64 "ull", count, mask(size)).s);
        else if (m == M(SHR)) emit("const uint64_t v = %s; ", count >= (unsigned)bits ? "0" : str("a >> %u", count).s);
        else emit("const uint64_t v = (uint64_t)((int64_t)(%s)a >> %u) & 0x%" PRIx64 "ull; ", sext[size],
                  count >= (unsigned)bits ? (unsigned)bits - 1 : count, mask(size));
        emit("@Ffl = rc_shift_flags(rc_flags(fk, fa, fb, fr, fz, fcf, fl), %d, %s, %u, v, %d); fk = FK_CPU;@f ",
             m == M(SHL) ? 0 : m == M(SHR) ? 1 : 2, m == M(SAR) ? str("(uint64_t)(int64_t)(%s)a", sext[size]).s : "a", count, size);
        if (d->type == OP_MEM) emit("%s(ea, %d, v);", st_fn(stack), size);
        else {
            if (!write_op(off, in, d, "v", &w)) return 0;
            emit("%s", w.s);
        }
        emit(" }\n");
        return 1;
    }
    if (m == M(IMUL) && in->count >= 2 && gpr(d) && size >= 2) {
        Str x, y;
        if (!read_op(off, in, in->count == 3 ? &in->op[1] : d, size, &x)) return 0;
        if (in->count == 3) {
            if (in->op[2].type != OP_IMM) return 0;
            y = str("(int64_t)%" PRId64 "ll", in->op[2].disp);
        } else {
            Str t;
            if (!read_op(off, in, &in->op[1], size, &t)) return 0;
            y = str("(int64_t)(%s)(%s)", sext[size], t.s);
        }
        if (!write_op(off, in, d, "v", &w)) return 0;
        emit("{ const __int128 full = (__int128)(int64_t)(%s)(%s) * %s; const uint64_t v = (uint64_t)full & 0x%" PRIx64 "ull; "
             "@Fconst int ov = (__int128)(int64_t)(%s)v != full; "
             "fl = rc_szp((rc_flags(fk, fa, fb, fr, fz, fcf, fl) & ~(uint64_t)(F_CF | F_OF)) | (ov ? F_CF | F_OF : 0), v, %d); "
             "fk = FK_CPU;@f %s }\n", sext[size], x.s, y.s, mask(size), sext[size], size, w.s);
        return 1;
    }
    return 0;
}

/* A read-modify-write destination: `a` its value (zero-extended), `put` the statement storing v. */
static int rmw_dest(uint64_t off, const BbInsn *in, const BbOp *d, Str *load, Str *put) {
    Str ad, w;
    int stack = 0;
    if (d->type == OP_MEM) {
        if (!address(off, in, d, &ad, &stack)) return 0;
        *load = str("const uint64_t ea = %s; const uint64_t a = %s(ea, %d);", ad.s, ld_fn(stack, 0), d->size);
        *put = str("%s(ea, %d, v);", st_fn(stack), d->size);
        return 1;
    }
    if (!gpr(d) || !read_op(off, in, d, d->size, &ad) || !write_op(off, in, d, "v", &w)) return 0;
    *load = str("const uint64_t a = %s;", ad.s);
    *put = w;
    return 1;
}

/* Bit scans and counts, BMI1, mul/imul/div/idiv of rdx:rax, rotates, bswap/movbe, xchg, rdtsc (as
 * src/cpu/interp.c does them: flags it leaves alone stay as they were). */
static int translate_bits(uint64_t off, const BbInsn *in) {
    const int m = in->mnemonic;
    const BbOp *d = &in->op[0], *src = &in->op[1];
    const int size = d->size, bits = size * 8;
    static const char *const sext[9] = {0, "int8_t", "int16_t", 0, "int32_t", 0, 0, 0, "int64_t"};
    Str a, b, w, load, put;
    switch (m) {
    case M(BSF): case M(BSR): case M(TZCNT): case M(LZCNT): case M(POPCNT): {
        if (!gpr(d) || (size != 2 && size != 4 && size != 8) || !read_op(off, in, src, size, &a) || !write_op(off, in, d, "v", &w))
            return 0;
        emit("{ const uint64_t a = %s; @Fconst uint64_t f = " FLAGS_NOW ";@f ", a.s);
        if (m == M(BSF) || m == M(BSR))
            emit("if (!a) { @Ffl = f | F_ZF;@f } else { const uint64_t v = %s; @Ffl = f & ~(uint64_t)F_ZF;@f %s } ",
                 m == M(BSF) ? "(uint64_t)__builtin_ctzll(a)" : "(uint64_t)(63 - __builtin_clzll(a))", w.s);
        else if (m == M(POPCNT))
            emit("const uint64_t v = (uint64_t)__builtin_popcountll(a); @Ffl = (f & ~(uint64_t)F_ARITH) | (a ? 0 : F_ZF);@f %s ", w.s);
        else
            emit("const uint64_t v = !a ? %d : %s; @Ffl = (f & ~(uint64_t)(F_CF | F_ZF)) | (!a ? F_CF : 0) | (!v ? F_ZF : 0);@f %s ",
                 bits, m == M(TZCNT) ? "(uint64_t)__builtin_ctzll(a)" : str("(uint64_t)(__builtin_clzll(a) - %d)", 64 - bits).s, w.s);
        emit("@Ffk = FK_CPU;@f }\n");
        return 1;
    }
    case M(ANDN): case M(BEXTR): case M(BLSR): case M(BLSI): case M(BLSMSK): {
        if (!gpr(d) || (size != 4 && size != 8) || !read_op(off, in, src, size, &a) || !write_op(off, in, d, "v", &w)) return 0;
        if ((m == M(ANDN) || m == M(BEXTR)) && (in->count < 3 || !read_op(off, in, &in->op[2], size, &b))) return 0;
        const uint64_t mk = mask(size);
        emit("{ uint64_t f = " FLAGS_NOW " & ~(uint64_t)F_ARITH; const uint64_t s = %s; ", a.s);
        if (m == M(ANDN)) emit("const uint64_t v = ~s & (%s) & 0x%" PRIx64 "ull; ", b.s, mk);
        else if (m == M(BEXTR))
            emit("const uint64_t ctl = %s; const unsigned start = ctl & 0xff, len = (ctl >> 8) & 0xff; uint64_t v = start >= %d ? 0 : s >> start; "
                 "if (len < 64) v &= (1ull << len) - 1; v &= 0x%" PRIx64 "ull; ", b.s, bits, mk);
        else if (m == M(BLSR)) emit("const uint64_t v = s & (s - 1) & 0x%" PRIx64 "ull; if (!s) f |= F_CF; ", mk);
        else if (m == M(BLSI)) emit("const uint64_t v = s & (0 - s) & 0x%" PRIx64 "ull; if (s) f |= F_CF; ", mk);
        else emit("const uint64_t v = (s ^ (s - 1)) & 0x%" PRIx64 "ull; if (!s) f |= F_CF; ", mk);
        emit("if (!v) f |= F_ZF; if (v & 0x%" PRIx64 "ull) f |= F_SF; fl = f; fk = FK_CPU; %s }\n", mk ^ (mk >> 1), w.s);
        return 1;
    }
    case M(MUL): case M(IMUL): { /* one operand: rdx:rax = rax * it (two and three: translate_shift_mul) */
        if (in->count != 1 || !sext[size] || !read_op(off, in, d, size, &a)) return 0;
        const uint64_t mk = mask(size);
        emit("{ const uint64_t s = %s; const uint64_t a = r[RAX] & 0x%" PRIx64 "ull; uint64_t lo, hi; ", a.s, mk);
        if (m == M(MUL) && size == 8)
            emit("const unsigned __int128 full = (unsigned __int128)a * s; lo = (uint64_t)full; hi = (uint64_t)(full >> 64); const int ov = hi != 0; ");
        else if (m == M(MUL))
            emit("const uint64_t full = a * s; lo = full & 0x%" PRIx64 "ull; hi = (full >> %d) & 0x%" PRIx64 "ull; const int ov = hi != 0; ", mk, bits, mk);
        else if (size == 8)
            emit("const __int128 full = (__int128)(int64_t)a * (int64_t)s; lo = (uint64_t)full; hi = (uint64_t)((unsigned __int128)full >> 64); ");
        else
            emit("const int64_t full = (int64_t)(%s)a * (int64_t)(%s)s; lo = (uint64_t)full & 0x%" PRIx64 "ull; "
                 "hi = ((uint64_t)full >> %d) & 0x%" PRIx64 "ull; ", sext[size], sext[size], mk, bits, mk);
        if (size == 1) emit("r[RAX] = (r[RAX] & ~0xffffull) | lo | (hi << 8); ");
        else if (size == 2) emit("r[RAX] = (r[RAX] & ~0xffffull) | lo; r[RDX] = (r[RDX] & ~0xffffull) | hi; ");
        else emit("r[RAX] = lo; r[RDX] = hi; ");
        if (m == M(IMUL) && size == 8)
            emit("@Fconst int ov = (__int128)(int64_t)lo != full; fl = (" FLAGS_NOW " & ~(uint64_t)(F_CF | F_OF)) | (ov ? F_CF | F_OF : 0); fk = FK_CPU;@f }\n");
        else if (m == M(IMUL))
            emit("@Fconst int ov = (int64_t)(%s)lo != full; fl = (" FLAGS_NOW " & ~(uint64_t)(F_CF | F_OF)) | (ov ? F_CF | F_OF : 0); fk = FK_CPU;@f }\n", sext[size]);
        else
            emit("fl = (" FLAGS_NOW " & ~(uint64_t)(F_CF | F_OF)) | (ov ? F_CF | F_OF : 0); fk = FK_CPU; }\n");
        return 1;
    }
    case M(DIV): case M(IDIV): { /* 8, 16, 32 and 64 bits; a zero divisor or a quotient too wide: the interpreter */
        if ((size != 1 && size != 2 && size != 4 && size != 8) || !read_op(off, in, d, size, &a)) return 0;
        if (m == M(DIV) && size == 1)
            emit("{ const uint64_t s = %s; const uint64_t n = r[RAX] & 0xffffull; "
                 "const int ok = s && (n / s) <= 0xffull; uint64_t q = 0, rem = 0; if (ok) { q = n / s; rem = n %% s; } "
                 "if (ok) { r[RAX] = (r[RAX] & ~0xffffull) | q | (rem << 8); } else ", a.s);
        else if (m == M(DIV) && size == 2)
            emit("{ const uint64_t s = %s; const uint64_t n = ((r[RDX] & 0xffffull) << 16) | (r[RAX] & 0xffffull); "
                 "const int ok = s && (n / s) <= 0xffffull; uint64_t q = 0, rem = 0; if (ok) { q = n / s; rem = n %% s; } "
                 "if (ok) { r[RAX] = (r[RAX] & ~0xffffull) | (q & 0xffffull); r[RDX] = (r[RDX] & ~0xffffull) | (rem & 0xffffull); } else ", a.s);
        else if (m == M(DIV) && size == 4)
            emit("{ const uint64_t s = %s; const uint64_t n = ((r[RDX] & 0xffffffffull) << 32) | (r[RAX] & 0xffffffffull); "
                 "const int ok = s && (n >> 32) < s; uint64_t q = 0, rem = 0; if (ok) { q = n / s; rem = n %% s; } "
                 "if (ok) { r[RAX] = (uint32_t)q; r[RDX] = (uint32_t)rem; } else ", a.s);
        else if (m == M(DIV))
            emit("{ const uint64_t s = %s, hi = r[RDX], lo = r[RAX]; const int ok = s && hi < s; uint64_t q = 0, rem = 0; "
                 "if (ok && !hi) { q = lo / s; rem = lo %% s; } else if (ok) { const unsigned __int128 n = ((unsigned __int128)hi << 64) | lo; "
                 "q = (uint64_t)(n / s); rem = (uint64_t)(n %% s); } "
                 "if (ok) { r[RAX] = (uint64_t)q; r[RDX] = (uint64_t)rem; } else ", a.s);
        else if (size == 1)
            emit("{ const int64_t s = (int8_t)(%s); const int64_t n = (int16_t)(r[RAX] & 0xffffull); "
                 "int ok = s && !(s == -1 && n == -32768); int64_t q = 0, rem = 0; if (ok) { q = n / s; rem = n %% s; ok = q == (int8_t)q; } "
                 "if (ok) { r[RAX] = (r[RAX] & ~0xffffull) | ((uint64_t)q & 0xffull) | (((uint64_t)rem & 0xffull) << 8); } else ", a.s);
        else if (size == 2)
            emit("{ const int64_t s = (int16_t)(%s); const int64_t n = (int32_t)(((r[RDX] & 0xffffull) << 16) | (r[RAX] & 0xffffull)); "
                 "int ok = s && !(s == -1 && n == INT32_MIN); int64_t q = 0, rem = 0; if (ok) { q = n / s; rem = n %% s; ok = q == (int16_t)q; } "
                 "if (ok) { r[RAX] = (r[RAX] & ~0xffffull) | ((uint64_t)q & 0xffffull); r[RDX] = (r[RDX] & ~0xffffull) | ((uint64_t)rem & 0xffffull); } else ", a.s);
        else if (size == 4)
            emit("{ const int64_t s = (int32_t)(%s); const int64_t n = (int64_t)(((r[RDX] & 0xffffffffull) << 32) | (r[RAX] & 0xffffffffull)); "
                 "int ok = s && !(s == -1 && n == INT64_MIN); int64_t q = 0, rem = 0; if (ok) { q = n / s; rem = n %% s; ok = q == (int32_t)q; } "
                 "if (ok) { r[RAX] = (uint32_t)q; r[RDX] = (uint32_t)rem; } else ", a.s);
        else
            emit("{ const int64_t s = (int64_t)(%s); const uint64_t hi = r[RDX], lo = r[RAX]; int ok = s != 0; int64_t q = 0, rem = 0; "
                 "if (ok && hi == (uint64_t)((int64_t)lo >> 63)) { if (s == -1 && lo == 0x8000000000000000ull) ok = 0; "
                 "else { q = (int64_t)lo / s; rem = (int64_t)lo %% s; } } else if (ok && s != -1) { "
                 "const __int128 n = (__int128)(((unsigned __int128)hi << 64) | lo), qq = n / s; ok = qq == (int64_t)qq; "
                 "q = (int64_t)qq; rem = (int64_t)(n %% s); } else ok = 0; "
                 "if (ok) { r[RAX] = (uint64_t)q; r[RDX] = (uint64_t)rem; } else ", a.s);
        emit_interp(off, in, 1);
        emit(" }\n");
        return 1;
    }
    case M(ROL): case M(ROR): {
        if (!sext[size] || !rmw_dest(off, in, d, &load, &put)) return 0;
        const unsigned cmask = size == 8 ? 63 : 31;
        Str n;
        if (in->count < 2) n = str("1u");
        else if (src->type == OP_IMM) {
            if (!((unsigned)src->disp & cmask)) { emit("/* rotate by 0 */\n"); return 1; }
            n = str("%uu", (unsigned)src->disp & cmask);
        } else if (gpr(src) && src->reg == RCX && src->size == 1) n = str("((unsigned)r[RCX] & %u)", cmask);
        else return 0;
        const uint64_t mk = mask(size), sign = mk ^ (mk >> 1);
        emit("{ const unsigned n = %s; if (n) { %s const unsigned k = n %% %d; ", n.s, load.s, bits);
        if (m == M(ROL))
            emit("const uint64_t v = k ? ((a << k) | (a >> (%d - k))) & 0x%" PRIx64 "ull : a; @Fconst int cf = (int)(v & 1); "
                 "fl = (" FLAGS_NOW " & ~(uint64_t)(F_CF | F_OF)) | (cf ? F_CF : 0) | ((((v & 0x%" PRIx64 "ull) != 0) != cf) ? F_OF : 0); fk = FK_CPU;@f ",
                 bits, mk, sign);
        else
            emit("const uint64_t v = k ? ((a >> k) | (a << (%d - k))) & 0x%" PRIx64 "ull : a; @Fconst int msb = (v & 0x%" PRIx64 "ull) != 0, "
                 "msb2 = (v & 0x%" PRIx64 "ull) != 0; fl = (" FLAGS_NOW " & ~(uint64_t)(F_CF | F_OF)) | (msb ? F_CF : 0) | (msb != msb2 ? F_OF : 0); fk = FK_CPU;@f ",
                 bits, mk, sign, sign >> 1);
        emit("%s } }\n", put.s);
        return 1;
    }
    case M(BSWAP):
        if (!gpr(d) || (size != 4 && size != 8)) return 0;
        emit("r[%d] = %s;\n", d->reg, size == 8 ? str("__builtin_bswap64(r[%d])", d->reg).s : str("__builtin_bswap32((uint32_t)r[%d])", d->reg).s);
        return 1;
    case M(MOVBE): {
        if (size != 2 && size != 4 && size != 8) return 0;
        static const char *const swap[9] = {0, 0, "__builtin_bswap16((uint16_t)", 0, "__builtin_bswap32((uint32_t)", 0, 0, 0, "__builtin_bswap64((uint64_t)"};
        if (!read_op(off, in, src, size, &a) || !write_op(off, in, d, str("%s(%s))", swap[size], a.s).s, &w)) return 0;
        emit("%s\n", w.s);
        return 1;
    }
    case M(XCHG): {
        if (in->count != 2) return 0;
        if (gpr(d) && gpr(src)) {
            Str wa, wb;
            if (!read_op(off, in, d, size, &a) || !read_op(off, in, src, size, &b) || !write_op(off, in, d, "vb", &wa) ||
                !write_op(off, in, src, "va", &wb)) return 0;
            emit("{ const uint64_t va = %s, vb = %s; %s %s }\n", a.s, b.s, wa.s, wb.s);
            return 1;
        }
        const BbOp *mem = d->type == OP_MEM ? d : src, *reg = d->type == OP_MEM ? src : d;
        Str ad;
        int stack;
        static const char *const type[9] = {0, "uint8_t", "uint16_t", 0, "uint32_t", 0, 0, 0, "uint64_t"};
        if (mem->type != OP_MEM || !gpr(reg) || !type[mem->size] || !address(off, in, mem, &ad, &stack) ||
            !read_op(off, in, reg, reg->size, &b) || !write_op(off, in, reg, "old", &w)) return 0;
        emit("{ const uint64_t old = __atomic_exchange_n((%s *)(%s), (%s)(%s), __ATOMIC_SEQ_CST); %s }\n", type[mem->size], ad.s,
             type[mem->size], b.s, w.s);
        return 1;
    }
    case M(RDTSC):
        emit("{ const uint64_t t = rc_tsc(); r[RAX] = (uint32_t)t; r[RDX] = t >> 32; }\n");
        return 1;
    case M(RDTSCP):
        emit("{ const uint64_t t = rc_tsc(); r[RAX] = (uint32_t)t; r[RDX] = t >> 32; r[RCX] = 0; }\n");
        return 1;
    case M(FNSTCW): {
        Str ad;
        int stack;
        if (d->type != OP_MEM || !address(off, in, d, &ad, &stack)) return 0;
        emit("%s(%s, 2, c->fcw);\n", st_fn(stack), ad.s);
        return 1;
    }
    default:
        return 0;
    }
}

/* The instructions of [start, start + size) the code reaches from the entry: fall-through, direct
 * jumps and branches inside the function (data between them, such as jump tables, is never decoded;
 * a place only an indirect jump reaches goes back to the translator). Sorted by offset. */
typedef TsoInsn Insn;
/* Instructions that need no cross-thread ordering: every memory access is to the function's own
 * stack frame (rsp plus a constant, with rsp never copied and no stack slot's address taken) or
 * to immutable .rodata that no live redirect retargets. Anything else may be shared and keeps
 * x86-TSO ordering. */
static int relaxed_safe(const Insn *list, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        const int m = in->mnemonic;
        if (in->lock || m == M(MFENCE) || m == M(XCHG)) return 0;
        switch (m) { /* memory reached through registers that are not listed as operands */
        case M(MOVSB): case M(MOVSW): case M(MOVSD): case M(MOVSQ):
        case M(STOSB): case M(STOSW): case M(STOSD): case M(STOSQ):
        case M(LODSB): case M(LODSW): case M(LODSD): case M(LODSQ):
        case M(CMPSB): case M(CMPSW): case M(CMPSD): case M(CMPSQ):
        case M(SCASB): case M(SCASW): case M(SCASD): case M(SCASQ):
        case M(MASKMOVDQU): case M(VMASKMOVDQU): case M(XLAT):
            return 0;
        case M(NOP): case M(ENDBR64):
            continue; /* memory operands that are never accessed */
        default: break;
        }
        for (int k = 0; k < in->count && k < 5; ++k) {
            const BbOp *op = &in->op[k];
            if (op->type == OP_REG && op->kind == RK_GPR && op->reg == RSP &&
                (k > 0 || !(m == M(SUB) || m == M(ADD) || m == M(AND)))) return 0; /* rsp copied or replaced */
            if (op->type == OP_AGEN) { /* lea: no access, but a stack slot's address escapes */
                if (op->base == RSP || op->index == RSP) return 0;
                continue;
            }
            if (op->type != OP_MEM) continue;
            if (op->segment) return 0;
            if (op->base == RSP && op->index == 0xff) continue;
            if (op->index == 0xff && rip_ro(list[i].off, in, op)) continue;
            return 0;
        }
    }
    return 1;
}
static int insn_order(const void *a, const void *b) {
    const uint64_t x = ((const Insn *)a)->off, y = ((const Insn *)b)->off;
    return x < y ? -1 : x > y;
}
/* Targets of the jump tables decode found (labels too), for the function being generated. */
static uint64_t *table_targets;
/* The function has a jmp through a register that is not a jump table decode recognized (a
 * computed jump, such as into an unrolled loop): every decoded instruction gets a label, so its
 * targets inside the function dispatch there instead of going back to the translator. */
static int computed_jump;
static int all_jt_bounds_verified = 1;
static size_t table_target_count, table_target_capacity;
/* Over the run: jump tables decoded, and indirect jumps left to the translator (the stats line). */
static uint64_t tables_decoded, jumps_left;

/* The decoded instruction before `off` on a path to it: the one ending there that falls through,
 * else the single decoded branch that jumps there (`taken`: by its jump). NULL: none or several. */
static const Insn *path_before(const Insn *list, size_t n, uint64_t off, int *taken) {
    const Insn *found = NULL;
    for (size_t i = 0; i < n; ++i)
        if (list[i].off + list[i].in.length == off && falls_through(list[i].off, &list[i].in) &&
            list[i].in.mnemonic != M(JMP)) {
            *taken = 0;
            return &list[i];
        }
    for (size_t i = 0; i < n; ++i) {
        const BbInsn *x = &list[i].in;
        const int cc = cc_of(x->mnemonic);
        if (((cc >= 0 && cc < 16) || x->mnemonic == M(JMP)) && x->op[0].type == OP_IMM &&
            list[i].off + (uint64_t)x->op[0].disp == off) {
            if (found) return NULL;
            found = &list[i];
        }
    }
    *taken = 1;
    return found;
}

static int callee_saved(int r) {
    return r == RBX || r == RBP || r == R12 || r == R13 || r == R14 || r == R15;
}

static int leaves_alone(const BbInsn *x, int c);

/* A jump table's size from the code before its load when the bound check is not next to it: back
 * along the path (through the branch into the table's block), the index followed as `reg & mask`
 * through copies and masks, to `cmp X, N` with ja falling through (or jbe taken) where X is the
 * index, a copy of it, or `mov X, reg; and X, mask` of it. 0: not found. */
static uint64_t table_bound(const Insn *list, size_t n, int index, uint64_t load_at) {
    int reg = index, taken = 0;
    uint64_t mask = ~UINT64_C(0);
    uint64_t at = load_at;
    for (int steps = 0; steps < 96; ++steps) {
        const Insn *p = path_before(list, n, at, &taken);
        if (!p) return 0;
        const BbInsn *x = &p->in;
        const int m = x->mnemonic;
        if (m == M(JNBE) || m == M(JBE)) {
            if ((m == M(JNBE)) == taken) return 0; /* the path where the index is above the bound */
            const Insn *c = path_before(list, n, p->off, &taken);
            if (!c || taken || c->in.mnemonic != M(CMP) || c->in.op[0].type != OP_REG || c->in.op[1].type != OP_IMM)
                return 0;
            const uint64_t entries = (uint64_t)c->in.op[1].disp + 1;
            const int r = c->in.op[0].reg;
            if (r == reg && mask == ~UINT64_C(0)) return entries;
            if (mask == ~UINT64_C(0) && r != reg) {
                /* Follow `MOV reg, r` / `MOV r, reg` backwards from the cmp across NOP, PUSH, BT,
                 * fallthrough Jcc, instructions guaranteed by leaves_alone() not to write either
                 * tracked register, and calls when both tracked registers are callee-saved. */
                int a = reg, b = r, ctaken = 0;
                uint64_t cat = c->off;
                for (int cs = 0; cs < 64; ++cs) {
                    const Insn *q = path_before(list, n, cat, &ctaken);
                    if (!q || ctaken) break;
                    const BbInsn *qx = &q->in;
                    const int qm = qx->mnemonic;
                    if (qm == M(CALL)) {
                        if (!(callee_saved(a) && callee_saved(b))) break;
                        cat = q->off;
                        continue;
                    }
                    if (qm == M(MOV) && gpr(&qx->op[0]) && qx->op[0].size >= 4 &&
                        gpr(&qx->op[1]) && qx->op[1].size >= 4) {
                        const int dst = qx->op[0].reg, src = qx->op[1].reg;
                        if (dst == a) a = src;
                        else if (dst == b) b = src;
                        if (a == b) return entries;
                        cat = q->off;
                        continue;
                    }
                    const int qcc = cc_of(qm);
                    if (qm != M(NOP) && qm != M(PUSH) && qm != M(BT) && !(qcc >= 0 && qcc < 16) &&
                        !(leaves_alone(qx, a) && leaves_alone(qx, b)))
                        break;
                    cat = q->off;
                }
            }
            /* mov X, reg; and X, mask; cmp X, N: X is the index too */
            const Insn *a = path_before(list, n, c->off, &taken);
            const Insn *v = a && !taken ? path_before(list, n, a->off, &taken) : NULL;
            if (!v || taken || a->in.mnemonic != M(AND) || !gpr(&a->in.op[0]) || a->in.op[0].reg != r ||
                a->in.op[1].type != OP_IMM || (uint64_t)a->in.op[1].disp != mask || v->in.mnemonic != M(MOV) ||
                !gpr(&v->in.op[0]) || v->in.op[0].reg != r || !gpr(&v->in.op[1]) || v->in.op[1].reg != reg)
                return 0;
            return entries <= mask + 1 ? entries : mask + 1;
        }
        if (taken || m == M(CALL) || m == M(RET)) return 0;
        /* What the step back passes: writes of the index's register are copies or masks. */
        if (x->count && gpr(&x->op[0]) && x->op[0].reg == reg) {
            if (m == M(AND) && x->op[1].type == OP_IMM && x->op[1].disp > 0 && x->op[1].disp < 4096 &&
                !((x->op[1].disp + 1) & x->op[1].disp))
                mask &= (uint64_t)x->op[1].disp;
            else if (m == M(MOV) && gpr(&x->op[1]) && x->op[0].size >= 4) reg = x->op[1].reg;
            else return 0;
        }
        at = p->off;
    }
    return 0;
}

/* Whether `x`, placed between a jump table's add and its jmp, leaves general register `c` alone:
 * the instructions clang moves there (the case's common code: moves, lea, xor, vector moves) and
 * nothing with an implicit register write (push, pop, mul, div, call, string instructions). */
static int leaves_alone(const BbInsn *x, int c) {
    const int m = x->mnemonic;
    if (x->count && x->op[0].type == OP_REG && x->op[0].kind == RK_VEC) return 1;
    if (!(m == M(MOV) || m == M(LEA) || m == M(XOR) || m == M(AND) || m == M(OR) || m == M(SUB) || m == M(ADD) ||
          m == M(MOVZX) || m == M(MOVSX) || m == M(MOVSXD) || m == M(SHL) || m == M(SHR) || m == M(SAR) ||
          m == M(NEG) || m == M(NOT) || m == M(INC) || m == M(DEC) || m == M(TEST) || m == M(CMP)))
        return 0;
    return !(x->count && gpr(&x->op[0]) && x->op[0].reg == c);
}

/* A compiler's jump table ending at list[n - 1] (jmp reg): lea T, [rip + table]; movsxd C,
 * dword [T + 4 * I]; add C, T; jmp C, its size from cmp I, N; ja (N + 1 entries; or jbe to the
 * table, the default case falling through). Between the add and the jmp, instructions that leave C
 * alone; T may be a copy (mov T, X) of the register the lea wrote. Its targets
 * are pushed to `work` and kept in table_targets; 0 if it is not one. */
static int jump_table(Function fn, const Insn *list, size_t n, uint64_t *work, size_t *pending, const uint8_t *seen) {
    if (n < 4) return 0;
    const BbInsn *jmp = &list[n - 1].in;
    if (jmp->op[0].type != OP_REG || jmp->op[0].kind != RK_GPR || jmp->op[0].size != 8) return 0;
    const int c = jmp->op[0].reg;
    size_t a = n - 1;
    while (a-- > 1 && a + 16 > n) {
        const BbInsn *x = &list[a].in;
        if (x->mnemonic == M(ADD) && gpr(&x->op[0]) && x->op[0].reg == c) break;
        if (!leaves_alone(x, c)) return 0;
    }
    const BbInsn *add = &list[a].in, *load = &list[a - 1].in;
    if (add->mnemonic != M(ADD) || add->op[0].type != OP_REG || add->op[0].reg != c || add->op[1].type != OP_REG ||
        add->op[0].size != 8) return 0;
    const int t = add->op[1].reg;
    if (load->mnemonic != M(MOVSXD) || load->op[0].type != OP_REG || load->op[0].reg != c || load->op[1].type != OP_MEM ||
        load->op[1].base != t || load->op[1].scale != 4 || load->op[1].index == 0xff || load->op[1].disp != 0) return 0;
    const int index = load->op[1].index;
    uint64_t table = 0, entries = 0;
    int bound_verified = 0;
    int tr = t; /* the register the table's address was in: T, or what T was copied from */
    uint64_t best_cmp_off = 0, best_copy_off = 0, copy_entries = 0, fb_entries = 0;
    /* The bound: the valid cmp nearest the table load in address order, among the 96 instructions
     * decoded before the jmp; a cmp further away can belong to another switch on the same register. */
    for (size_t k = a - 1; k-- > 0 && k + 96 > n;) {
        const Insn *x = &list[k];
        if (!table && x->in.mnemonic == M(LEA) && x->in.op[0].type == OP_REG && x->in.op[0].reg == tr &&
            x->in.op[1].base == 0xfe && x->in.op[1].index == 0xff)
            table = x->off + x->in.length + (uint64_t)x->in.op[1].disp;
        else if (!table && x->in.mnemonic == M(MOV) && gpr(&x->in.op[0]) && x->in.op[0].reg == tr &&
                 x->in.op[0].size == 8 && gpr(&x->in.op[1]) && x->in.op[1].size == 8)
            tr = x->in.op[1].reg;
        if (k + 1 < n && x->in.mnemonic == M(CMP) &&
            x->in.op[0].type == OP_REG && x->in.op[0].reg == index && x->in.op[1].type == OP_IMM &&
            (list[k + 1].in.mnemonic == M(JNBE) || list[k + 1].in.mnemonic == M(JBE))) {
            const uint64_t cand = (uint64_t)x->in.op[1].disp + 1;
            if (!fb_entries) fb_entries = cand;
            if (x->off < list[a - 1].off) {
                const uint64_t bt = list[k + 1].off + (uint64_t)list[k + 1].in.op[0].disp;
                const int valid = list[k + 1].in.mnemonic == M(JNBE)
                    ? ((bt < x->off || bt > list[n - 1].off) && bt >= fn.offset && bt < fn.offset + fn.size)
                    : (bt > x->off && bt <= list[a - 1].off);
                if (valid && x->off >= best_cmp_off) {
                    best_cmp_off = x->off;
                    entries = cand;
                    bound_verified = 1;
                }
            }
        }
    }
    /* Also: cmp R, N, then flag-free moves (the index copied from R: mov I, R), then ja/jbe
     * (clang interleaves the stores of the case's common code). Pick nearest valid in address order,
     * within the same window. */
    uint64_t fb_copy_entries = 0;
    for (size_t k = a - 1; !entries && k-- > 0 && k + 96 > n;) {
        if (list[k].in.mnemonic != M(JNBE) && list[k].in.mnemonic != M(JBE)) continue;
        int from = -1; /* the register the bound applies to */
        uint64_t cand = 0, cmp_off = 0;
        for (size_t j = k; j-- > 0 && j + 8 > k;) {
            const BbInsn *x = &list[j].in;
            if (x->mnemonic == M(CMP)) {
                if (x->op[0].type == OP_REG && x->op[1].type == OP_IMM) {
                    from = x->op[0].reg;
                    cand = (uint64_t)x->op[1].disp + 1;
                    cmp_off = list[j].off;
                }
                break;
            }
            if (x->mnemonic != M(MOV) && x->mnemonic != M(LEA) && x->mnemonic != M(MOVZX) && x->mnemonic != M(MOVSXD)) break;
        }
        if (!cand) continue;
        /* The index is R, or a copy of R made after the cmp (before the table load). */
        int ok = from == index;
        for (size_t j = k + 1; !ok && j < a - 1; ++j) {
            const BbInsn *x = &list[j].in;
            if (x->mnemonic == M(MOV) && x->op[0].type == OP_REG && x->op[0].reg == index && x->op[1].type == OP_REG &&
                x->op[1].reg == from) ok = 1;
        }
        for (size_t j = k; !ok && j-- > 0 && j + 8 > k;) { /* or just before it: mov I, R; cmp R, N */
            const BbInsn *x = &list[j].in;
            if (x->mnemonic == M(CMP)) continue;
            if (x->mnemonic == M(MOV) && x->op[0].type == OP_REG && x->op[0].reg == index && x->op[1].type == OP_REG &&
                x->op[1].reg == from) ok = 1;
        }
        /* Or copied earlier in the function before intervening non-clobbering instructions
         * (e.g., clang's mov r0d, r3d before test/je/cmp r3d, N; ja). */
        for (size_t j = k; !ok && j-- > 0 && j + 128 > k;) {
            const BbInsn *x = &list[j].in;
            const int xm = x->mnemonic;
            if (xm == M(RET) || (xm == M(CALL) && !(callee_saved(index) && callee_saved(from)))) break;
            if (xm == M(MOV) && gpr(&x->op[0]) && x->op[0].size >= 4 && x->op[0].reg == index &&
                gpr(&x->op[1]) && x->op[1].size >= 4 && x->op[1].reg == from) {
                ok = 1;
                break;
            }
            if (xm == M(CMP) || xm == M(TEST) || xm == M(BT)) continue; /* read only: flags */
            if (x->count && gpr(&x->op[0]) && (x->op[0].reg == index || x->op[0].reg == from)) break;
        }
        if (!ok) continue;
        if (!fb_copy_entries && k + 32 > n) fb_copy_entries = cand;
        if (list[k].off < list[a - 1].off && cmp_off >= best_copy_off) {
            const uint64_t bt = list[k].off + (uint64_t)list[k].in.op[0].disp;
            const int valid = list[k].in.mnemonic == M(JNBE)
                ? ((bt < list[k].off || bt > list[n - 1].off) && bt >= fn.offset && bt < fn.offset + fn.size)
                : (bt > list[k].off && bt <= list[a - 1].off);
            if (valid) { best_copy_off = cmp_off; copy_entries = cand; }
        }
    }
    if (!entries && copy_entries) { entries = copy_entries; bound_verified = 1; }
    if (!entries) entries = fb_entries ? fb_entries : fb_copy_entries;
    if (!table) { /* the lea hoisted out of a loop: the nearest one before the load, in address order */
        uint64_t best_off = 0;
        for (size_t k = 0; k + 1 < a; ++k) {
            const Insn *x = &list[k];
            if (x->in.mnemonic == M(LEA) && x->in.op[0].type == OP_REG && x->in.op[0].reg == tr &&
                x->in.op[1].base == 0xfe && x->in.op[1].index == 0xff && x->off < list[a - 1].off && x->off >= best_off) {
                best_off = x->off;
                table = x->off + x->in.length + (uint64_t)x->in.op[1].disp;
            }
        }
    }
    if (table && !entries) {
        entries = table_bound(list, n, index, list[a - 1].off);
        if (entries) bound_verified = 1;
    }
    if (!table || !entries || entries > 4096) return 0;
    for (uint64_t e = 0; e < entries; ++e) {
        int32_t rel;
        memcpy(&rel, (const void *)(uintptr_t)(base + table + 4 * e), 4);
        const uint64_t target = table + (uint64_t)(int64_t)rel;
        if (target < fn.offset || target >= fn.offset + fn.size) return 0; /* not what it looked like */
        if (table_target_count == table_target_capacity) {
            table_target_capacity = table_target_capacity ? table_target_capacity * 2 : 256;
            table_targets = realloc(table_targets, table_target_capacity * sizeof(*table_targets));
        }
        table_targets[table_target_count++] = target;
        if (!seen[target - fn.offset]) work[(*pending)++] = target;
    }
    if (bound_verified && is_ro_offset(table, 4 * entries)) {
        if (jt_ro_load_count == jt_ro_load_cap) {
            jt_ro_load_cap = jt_ro_load_cap ? jt_ro_load_cap * 2 : 64;
            jt_ro_loads = realloc(jt_ro_loads, jt_ro_load_cap * sizeof(*jt_ro_loads));
        }
        jt_ro_loads[jt_ro_load_count++] = list[a - 1].off;
    }
    if (!bound_verified) all_jt_bounds_verified = 0;
    return 1;
}

static int bbrecomp_is_verified_ind_tail(const Insn *list, size_t count, size_t jmp_idx,
                                         const uint64_t *targets, size_t target_count) {
    if (!tso_is_epilogue_indirect_tail_at(list, count, jmp_idx, targets, target_count)) return 0;
    int tgt_reg = -1, is_mem = 0;
    if (!tso_indirect_tail_target(&list[jmp_idx].in, &tgt_reg, &is_mem)) return 0;
    if (!is_mem) return 1;
    const int fp_cand = count >= 2 &&
        list[0].in.mnemonic == M(PUSH) && list[0].in.count >= 1 &&
        tso_is_reg(&list[0].in.op[0], RBP) && list[0].in.op[0].size == 8 &&
        list[1].in.mnemonic == M(MOV) && list[1].in.count >= 2 &&
        tso_is_reg(&list[1].in.op[0], RBP) && tso_is_reg(&list[1].in.op[1], RSP) &&
        list[1].in.op[0].size == 8 && list[1].in.op[1].size == 8 &&
        !tso_has_target(targets, target_count, list[1].off);
    size_t ts = jmp_idx;
    while (ts > 0 && list[ts - 1].off + list[ts - 1].in.length == list[ts].off) {
        const BbInsn *pk = &list[ts - 1].in;
        const int pm = pk->mnemonic;
        if (pm == M(LEAVE)) { --ts; break; }
        if (pm == M(POP) && pk->count >= 1 && tso_is_gpr64(&pk->op[0])) {
            if (pk->op[0].reg == RSP || (tgt_reg >= 0 && pk->op[0].reg == tgt_reg)) return 0;
            --ts;
            if (tso_has_target(targets, target_count, list[ts].off)) break;
            continue;
        }
        if (pm == M(NOP) || (pm == M(ADD) && pk->count >= 2 && tso_is_reg(&pk->op[0], RSP) &&
                             pk->op[1].type == OP_IMM && pk->op[1].disp >= 0)) {
            --ts;
            if (tso_has_target(targets, target_count, list[ts].off)) break;
            continue;
        }
        break;
    }
    uint64_t cs_bytes = 0, pro_depth = 0;
    int saw_and = 0;
    for (size_t pi = fp_cand ? 2 : 0; pi < count; ++pi) {
        if (pi > 0 && list[pi - 1].off + list[pi - 1].in.length != list[pi].off) break;
        if (pi > 0 && tso_has_target(targets, target_count, list[pi].off)) break;
        const BbInsn *in = &list[pi].in;
        if (in->mnemonic == M(NOP)) continue;
        if (in->mnemonic == M(PUSH) && in->count >= 1 && tso_is_gpr64(&in->op[0]) &&
            in->op[0].reg != RSP) {
            cs_bytes += 8;
            continue;
        }
        break;
    }
    for (size_t i = 0; i < count; ++i) {
        if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
        if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
        const BbInsn *in = &list[i].in;
        const int m = in->mnemonic;
        if (m == M(NOP)) continue;
        if (!saw_and && m == M(PUSH) && in->count >= 1 && in->op[0].size != 2 &&
            !tso_is_mem_base_or_index(&in->op[0], RSP)) {
            pro_depth += 8;
            continue;
        }
        if (fp_cand && i == 1 && m == M(MOV) && in->count >= 2 &&
            tso_is_reg(&in->op[0], RBP) && tso_is_reg(&in->op[1], RSP) &&
            in->op[0].size == 8 && in->op[1].size == 8) continue;
        if (fp_cand && !saw_and && m == M(AND) && in->count >= 2 &&
            tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
            in->op[1].type == OP_IMM && in->op[1].disp <= -16 && in->op[1].disp >= -4096 &&
            ((uint64_t)(-in->op[1].disp) & ((uint64_t)(-in->op[1].disp) - 1)) == 0) {
            saw_and = 1;
            pro_depth = 0;
            continue;
        }
        if (m == M(SUB) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
            in->op[0].size == 8 && in->op[1].type == OP_IMM && in->op[1].disp > 0 &&
            in->op[1].disp <= 0x100000) {
            pro_depth += (uint64_t)in->op[1].disp;
            break;
        }
        break;
    }
    return tso_tail_restores_rsp(list, count, ts, jmp_idx, fp_cand, saw_and, pro_depth, cs_bytes);
}

static Insn *decode(Function fn, size_t *count) {
    Insn *list = NULL;
    size_t n = 0, capacity = 0;
    uint8_t *seen = calloc(fn.size + 16, 1);
    size_t work_capacity = fn.size + 16 + 4096;
    uint64_t *work = malloc(work_capacity * sizeof(*work));
    size_t pending = 0;
    table_target_count = 0;
    jt_ro_load_count = 0;
    computed_jump = 0;
    all_jt_bounds_verified = 1;
    uint64_t *ind_jmps = NULL;
    size_t ind_jmp_count = 0;
    work[pending++] = fn.offset;
    while (pending) {
        uint64_t off = work[--pending];
        while (off >= fn.offset && off < fn.offset + fn.size && !seen[off - fn.offset]) {
            const BbBlock *block = bbcpu_block(base + off);
            if (!block->count) break;
            int ended = 0;
            for (uint32_t i = 0; i < block->count && !ended; ++i) {
                if (off >= fn.offset + fn.size || seen[off - fn.offset]) { ended = 1; break; }
                const BbInsn *in = &block->insn[i];
                seen[off - fn.offset] = 1;
                if (n == capacity) {
                    capacity = capacity ? capacity * 2 : 256;
                    list = realloc(list, capacity * sizeof(*list));
                }
                list[n++] = (Insn){off, *in};
                const int m = in->mnemonic, cc = cc_of(m);
                if (((cc >= 0 && cc < 16) || m == M(JMP) || m == M(JRCXZ) || m == M(JECXZ) || m == M(LOOP) ||
                     m == M(LOOPE) || m == M(LOOPNE)) && in->op[0].type == OP_IMM) {
                    const uint64_t t = off + (uint64_t)in->op[0].disp;
                    if (t >= fn.offset && t < fn.offset + fn.size && !seen[t - fn.offset]) work[pending++] = t;
                }
                if (m == M(JMP) && in->op[0].type != OP_IMM) {
                    if (in->op[0].type == OP_REG && pending + 4096 < work_capacity &&
                        jump_table(fn, list, n, work, &pending, seen)) ++tables_decoded;
                    else {
                        ind_jmps = realloc(ind_jmps, (ind_jmp_count + 1) * sizeof(*ind_jmps));
                        ind_jmps[ind_jmp_count++] = off;
                    }
                }
                /* No fall-through after these. */
                if (!falls_through(off, in)) ended = 2;
                off += in->length;
            }
            if (ended == 2) break;
        }
    }
    free(work);
    free(seen);
    qsort(list, n, sizeof(*list), insn_order);
    if (ind_jmp_count) {
        uint64_t *bt = malloc((n + table_target_count + 1) * sizeof(*bt));
        size_t bt_count = 0;
        for (size_t i = 0; i < table_target_count; ++i) bt[bt_count++] = table_targets[i];
        for (size_t i = 0; i < n; ++i) {
            const BbInsn *in = &list[i].in;
            const int cc = cc_of(in->mnemonic);
            if (((cc >= 0 && cc < 16) || in->mnemonic == M(JMP) || in->mnemonic == M(JRCXZ) ||
                 in->mnemonic == M(JECXZ) || in->mnemonic == M(LOOP) || in->mnemonic == M(LOOPE) ||
                 in->mnemonic == M(LOOPNE)) && in->op[0].type == OP_IMM) {
                const uint64_t t = list[i].off + (uint64_t)in->op[0].disp;
                if (t >= fn.offset && t < fn.offset + fn.size) bt[bt_count++] = t;
            }
        }
        qsort(bt, bt_count, sizeof(*bt), by_offset);
        for (size_t k = 0; k < ind_jmp_count; ++k) {
            const Insn *found = bsearch(&ind_jmps[k], list, n, sizeof(*list), by_offset);
            if (found && bbrecomp_is_verified_ind_tail(list, n, (size_t)(found - list), bt, bt_count)) {
                ++epilogue_ind_tails;
            } else {
                computed_jump = 1;
                ++jumps_left;
            }
        }
        free(bt);
        free(ind_jmps);
    }
    if (getenv("BB_RECOMP_OVERLAPS"))
        for (size_t i = 0; i + 1 < n; ++i)
            if (list[i].off + list[i].in.length > list[i + 1].off) {
                fprintf(stderr, "overlap %#llx at %#llx\n", (unsigned long long)fn.offset, (unsigned long long)list[i + 1].off);
                break;
            }
    *count = n;
    return list;
}

/* Snippet mode (fuzzing, tests/fuzz_recomp.c): one instruction, then a return at its end. */
/* BB_RECOMP_TRACE=1: a trace point before each instruction (replay --lockstep). */
static uint64_t snippet_line;

static int by_offset(const void *a, const void *b) {
    const uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

/* ---- register sync ---- */

/* generate writes a function's instructions with the SPILL/RELOAD markers, then fills them in from
 * the text, with two analyses over the gotos between the instructions (registers as masks: r[n]
 * bits 0-15, xmm[n]/xv[n] bits 16-31):
 * - dirty (forward): the registers whose local may differ from the BbCpu's, written since the
 *   last RELOAD. A SPILL stores those.
 * - live (backward): the registers read before they are written again; a SPILL reads its dirty
 *   ones. A RELOAD loads those, and the entry; the others keep their value in the BbCpu only,
 *   until an instruction overwrites them whole. */
#define CS_GPR_MASK ((1u << RBX) | (1u << RBP) | (1u << R12) | (1u << R13) | (1u << R14) | (1u << R15) | (1u << RSP))
enum { EV_USE, EV_WRITE, EV_KILL, EV_SPILL, EV_SPILL_NOVEC, EV_SPILL_COLD_VEC,
       EV_RELOAD, EV_RELOAD_IF, EV_RELOAD_COLD_CS, EV_RELOAD_NOCS,
       EV_RELOAD_NOVEC, EV_RELOAD_NOVEC_NOCS, EV_RELOAD_COLD_VEC,
       EV_GOTO, EV_DISPATCH };
typedef struct { int kind; uint32_t mask; uint64_t target; } SyncEvent;
static SyncEvent *events;
static size_t event_count, event_capacity;
static const uint32_t *marker_masks; /* for the markers in order, while writing the text */
static size_t marker_next;

static int ident_char(char ch) { return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') || ch == '_'; }

static void event(int kind, uint32_t mask, uint64_t target) {
    if (event_count == event_capacity) {
        event_capacity = event_capacity ? 2 * event_capacity : 4096;
        events = realloc(events, event_capacity * sizeof(*events));
    }
    events[event_count++] = (SyncEvent){kind, mask, target};
}

static void sync_copy(FILE *o, uint32_t mask, int load) {
    for (int k = 0; k < 16; ++k)
        if (mask >> k & 1) fprintf(o, load ? " r[%d] = c->r[%d];" : " c->r[%d] = r[%d];", k, k);
    for (int k = 0; k < 16; ++k)
        if (mask >> (16 + k) & 1) {
            if (use_v16) {
                if (use_xh) {
                    if (load)
                        fprintf(o, " xv[%d] = rc_v16_unpack(&c->v[%d]); xh[%d] = rc_v16_unpack_hi(&c->v[%d]);", k, k, k, k);
                    else
                        fprintf(o, " rc_v16_pack_lohi(&c->v[%d], xv[%d], xh[%d]);", k, k, k);
                } else {
                    fprintf(o, load ? " xv[%d] = rc_v16_unpack(&c->v[%d]);"
                                    : " rc_v16_pack_zero(&c->v[%d], xv[%d]);", k, k);
                }
            } else {
                fprintf(o, load ? " xmm[%d] = c->v[%d];" : " c->v[%d] = xmm[%d];", k, k);
            }
        }
}

/* A register index as generated code writes it (r[3], r[RSP]) at s, or -1. */
static int sync_index(const char *s, size_t n, size_t *end) {
    static const char *const names[16] = {"RAX", "RCX", "RDX", "RBX", "RSP", "RBP", "RSI", "RDI",
                                          "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"};
    size_t j = 0;
    while (j < n && ident_char(s[j])) ++j;
    if (!j || j >= n || s[j] != ']') return -1;
    *end = j + 1;
    if (s[0] >= '0' && s[0] <= '9') {
        const long v = strtol(s, NULL, 10);
        return v >= 0 && v < 16 ? (int)v : -1;
    }
    for (int k = 0; k < 16; ++k)
        if (strlen(names[k]) == j && !memcmp(s, names[k], j)) return k;
    return -1;
}

/* Goes through the generated text of one instruction. Without `o`, notes its events in order: a
 * register's mention is a use, and a write too where an assignment follows it (after any .member
 * or [index]), its address is taken or a member array of it is (xmm[n].b, as memcpy's
 * destination); a bare r or xmm is all of them. `kill` (or -1): the register the instruction
 * overwrites whole, if this is its only mention. With `o`, writes the text there with the
 * markers filled in from marker_masks. */
static void sync_scan(const char *s, size_t n, int kill, int self_xor, FILE *o, int drop_flags) {
    size_t i = 0, run = 0;
    const size_t first = event_count;
    const int kill_vec = kill >= 16;
    const int kill_reg = kill_vec ? (kill - 16) : kill;
    int kill_mentions = 0, kill_saw_write = 0, kill_bad_ctrl = 0, kill_saw_exit = 0;
    int kill_saw_flag_at = 0, kill_saw_nonflag_at = 0, kill_saw_qmark = 0, kill_saw_rmw = 0;
    int after_marker = 0;
    while (i < n) {
        if (s[i] == '/' && i + 1 < n && s[i + 1] == '*') { /* comments name instructions and imports */
            i += 2;
            while (i + 1 < n && !(s[i] == '*' && s[i + 1] == '/')) ++i;
            i += 2;
            after_marker = 0;
            continue;
        }
        if (s[i] == '@' && i + 1 < n) {
            if (s[i + 1] == 'F' || s[i + 1] == 'f') {
                kill_saw_flag_at = 1;
                if (o) {
                    fwrite(s + run, 1, i - run, o);
                    if (s[i + 1] == 'F' && drop_flags) {
                        i += 2;
                        while (i + 1 < n && !(s[i] == '@' && s[i + 1] == 'f')) ++i;
                        if (i + 1 < n) i += 2;
                    } else {
                        i += 2;
                    }
                    run = i;
                } else {
                    i += 2;
                }
                after_marker = 1;
                continue;
            }
            const int kind = s[i + 1] == 'S' ? EV_SPILL
                           : s[i + 1] == 's' ? EV_SPILL_NOVEC
                           : s[i + 1] == 'v' ? EV_SPILL_COLD_VEC
                           : s[i + 1] == 'R' ? EV_RELOAD
                           : s[i + 1] == 'r' ? EV_RELOAD_IF
                           : s[i + 1] == 'c' ? EV_RELOAD_COLD_CS
                           : s[i + 1] == 'K' ? EV_RELOAD_NOCS
                           : s[i + 1] == 'N' ? EV_RELOAD_NOVEC
                           : s[i + 1] == 'M' ? EV_RELOAD_NOVEC_NOCS
                           : s[i + 1] == 'V' ? EV_RELOAD_COLD_VEC
                           : -1;
            if (kind < 0) {
                fprintf(stderr, "bbrecomp: unknown sync marker @%c\n", s[i + 1]);
                exit(1);
            }
            kill_saw_nonflag_at = 1;
            if (o) {
                fwrite(s + run, 1, i - run, o);
                const int is_load = (kind != EV_SPILL && kind != EV_SPILL_NOVEC && kind != EV_SPILL_COLD_VEC);
                sync_copy(o, marker_masks[marker_next++], is_load);
            } else {
                event(kind, 0, 0);
            }
            i += 2;
            run = i;
            after_marker = 1;
            continue;
        }
        if (s[i] == '?') kill_saw_qmark = 1;
        if (!ident_char(s[i]) || (!after_marker && i && ident_char(s[i - 1]))) { after_marker = 0; ++i; continue; }
        after_marker = 0;
        size_t j = i;
        while (j < n && ident_char(s[j])) ++j;
        const size_t len = j - i;
        const int vec = (len == 3 && !memcmp(s + i, "xmm", 3)) ||
                        (len == 2 && (!memcmp(s + i, "xv", 2) || !memcmp(s + i, "xh", 2)));
        if (o) {
        } else if (len == 2 && !memcmp(s + i, "if", 2)) {
            kill_bad_ctrl = 1;
        } else if (len == 3 && !memcmp(s + i, "api", 3)) {
            kill_bad_ctrl = 1;
            kill_saw_exit = 1;
        } else if (len == 4 && !memcmp(s + i, "goto", 4)) {
            kill_bad_ctrl = 1;
            kill_saw_exit = 1;
            size_t k = j;
            while (k < n && s[k] == ' ') ++k;
            if (k + 10 <= n && !memcmp(s + k, "L_dispatch", 10)) event(EV_DISPATCH, 0, 0);
            else if (k + 2 < n && !memcmp(s + k, "L_", 2)) event(EV_GOTO, 0, strtoull(s + k + 2, NULL, 16));
            else {
                fprintf(stderr, "bbrecomp: a goto the register sync does not know: %.40s\n", s + i);
                exit(1);
            }
        } else if (len == 7 && !memcmp(s + i, "RC_VOUT", 7)) { /* trace points */
            kill_bad_ctrl = 1;
            kill_saw_exit = 1;
            event(EV_USE, 0xffff0000u, 0);
        } else if ((vec || (len == 1 && s[i] == 'r')) && !(i && (s[i - 1] == '.' || s[i - 1] == '>'))) {
            if (j < n && s[j] == '[') {
                size_t end;
                const int k = sync_index(s + j + 1, n - j - 1, &end);
                if (k < 0) {
                    fprintf(stderr, "bbrecomp: a register the register sync does not know: %.40s\n", s + i);
                    exit(1);
                }
                const uint32_t bit = 1u << (k + (vec ? 16 : 0));
                int write = i && s[i - 1] == '&', assign = 0;
                if (i >= 2 && ((s[i - 1] == '+' && s[i - 2] == '+') || (s[i - 1] == '-' && s[i - 2] == '-'))) write = 1;
                size_t p = j + 1 + end;
                int array = 0;
                for (;;) { /* .member, [index] */
                    if (p < n && s[p] == '.') {
                        ++p;
                        while (p < n && ident_char(s[p])) ++p;
                        array = 1;
                    } else if (p < n && s[p] == '[') {
                        int depth = 0;
                        do depth += s[p] == '[' ? 1 : s[p] == ']' ? -1 : 0;
                        while (++p < n && depth);
                        array = 0;
                    } else {
                        break;
                    }
                }
                int rmw = 0;
                if (array) write = 1; /* xmm[n].b as a pointer: memcpy's destination */
                while (p < n && s[p] == ' ') ++p;
                if (p + 1 < n) {
                    const char a = s[p], b = s[p + 1];
                    if (a == '=' && b != '=') { write = 1; assign = p == j + 1 + end + 1; }
                    if (b == '=' && strchr("+-*/%&|^", a)) { write = 1; rmw = 1; }
                    if ((a == '+' && b == '+') || (a == '-' && b == '-')) { write = 1; rmw = 1; }
                    if (p + 2 < n && ((a == '<' && b == '<') || (a == '>' && b == '>')) && s[p + 2] == '=') { write = 1; rmw = 1; }
                }
                const int is_target = (kill >= 0) && (k == kill_reg) && ((vec != 0) == (kill_vec != 0));
                if (is_target) {
                    ++kill_mentions;
                    if (write) kill_saw_write = 1;
                    if (rmw) kill_saw_rmw = 1;
                    if (!kill_vec && !self_xor && (!assign || !write)) kill_bad_ctrl = 1;
                    if (!kill_vec && self_xor && write && !assign) kill_bad_ctrl = 1;
                    if (kill_vec && !self_xor && !write) kill_bad_ctrl = 1;
                }
                event(is_target ? EV_KILL : EV_USE, bit, 0);
                if (write) event(EV_WRITE, bit, 0);
            } else {
                const uint32_t all = vec ? 0xffff0000u : 0xffffu;
                event(EV_USE, all, 0);
                event(EV_WRITE, all, 0);
            }
        }
        i = j;
    }
    if (o) {
        fwrite(s + run, 1, n - run, o);
        return;
    }
    int kill_ok = 0;
    if (kill >= 0 && !kill_saw_nonflag_at) {
        if (kill_vec) {
            kill_ok = kill_saw_write && !kill_saw_flag_at && !kill_saw_exit && !kill_saw_rmw;
        } else if (self_xor) {
            kill_ok = kill_saw_write && !kill_bad_ctrl && !kill_saw_qmark;
        } else {
            kill_ok = (kill_mentions == 1) && kill_saw_write && !kill_bad_ctrl && !kill_saw_qmark && !kill_saw_flag_at;
        }
    }
    if (!kill_ok) {
        for (size_t e = first; e < event_count; ++e)
            if (events[e].kind == EV_KILL) events[e].kind = EV_USE;
    }
}

/* Exact arithmetic flag masks for dead-flag elimination (matched strictly to what bbrecomp.c's
 * emitter reads and unconditionally overwrites, NOT Zydis's undefined bits). */
static uint16_t flag_written_of(const BbInsn *in) {
    switch (in->mnemonic) {
    case M(ADD): case M(SUB): case M(CMP): case M(AND): case M(OR): case M(XOR): case M(TEST):
    case M(NEG): case M(XADD): case M(CMPXCHG): case M(ADC): case M(SBB): case M(POPCNT):
        return (uint16_t)F_ARITH;
    case M(INC): case M(DEC):
        return (uint16_t)(F_PF | F_AF | F_ZF | F_SF | F_OF); /* never CF */
    case M(SHL): case M(SHR): case M(SAR):
        return (uint16_t)(F_CF | F_OF | F_ZF | F_SF | F_PF);
    case M(IMUL):
        return (uint16_t)(in->count >= 2 ? (F_CF | F_OF | F_ZF | F_SF | F_PF) : (F_CF | F_OF));
    case M(ROL): case M(ROR):
        return (uint16_t)(F_CF | F_OF);
    case M(BSF): case M(BSR):
        return (uint16_t)F_ZF;
    case M(TZCNT): case M(LZCNT):
        return (uint16_t)(F_CF | F_ZF);
    default:
        return 0;
    }
}

static uint16_t flag_kills_of(const BbInsn *in, int is_interp, int has_patch) {
    if (is_interp || has_patch || in->rep || in->repne) return 0;
    const int m = in->mnemonic;
    const int size = in->op[0].size;
    switch (m) {
    case M(ADD): case M(SUB): case M(CMP): case M(AND): case M(OR): case M(XOR): case M(TEST):
    case M(NEG): case M(XADD): case M(CMPXCHG): case M(ADC): case M(SBB):
    case M(POPCNT): case M(ANDN): case M(BEXTR): case M(BLSR): case M(BLSI): case M(BLSMSK):
    case M(PTEST): case M(VPTEST): case M(VTESTPS): case M(VTESTPD):
        return (uint16_t)F_ARITH;
    case M(INC): case M(DEC):
        return (uint16_t)(F_PF | F_AF | F_ZF | F_SF | F_OF); /* never CF */
    case M(BT): case M(BTS): case M(BTR): case M(BTC):
        return (uint16_t)F_CF;
    case M(BSF): case M(BSR):
        return (uint16_t)F_ZF;
    case M(TZCNT): case M(LZCNT):
        return (uint16_t)(F_CF | F_ZF);
    case M(MUL):
        return (uint16_t)(F_CF | F_OF);
    case M(IMUL):
        return (uint16_t)(in->count >= 2 ? (F_CF | F_OF | F_ZF | F_SF | F_PF) : (F_CF | F_OF));
    case M(SHL): case M(SHR): case M(SAR): {
        if (in->count > 1 && in->op[1].type != OP_IMM) return 0; /* variable CL: cl==0 leaves flags unchanged */
        const unsigned count = (in->count > 1 ? (unsigned)in->op[1].disp : 1u) & (size == 8 ? 63u : 31u);
        return count ? (uint16_t)(F_CF | F_OF | F_ZF | F_SF | F_PF) : 0;
    }
    case M(ROL): case M(ROR): {
        if (in->count > 1 && in->op[1].type != OP_IMM) return 0; /* variable CL: cl==0 leaves flags unchanged */
        const unsigned count = (in->count > 1 ? (unsigned)in->op[1].disp : 1u) & (size == 8 ? 63u : 31u);
        return count ? (uint16_t)(F_CF | F_OF) : 0;
    }
    default:
        return 0; /* conservative: DIV/IDIV, COMIS*, calls, returns, unknown ops kill nothing */
    }
}

static uint16_t flag_reads_of(Range f, uint64_t off, const BbInsn *in, int is_interp, int has_patch) {
    if (is_interp || has_patch || in->rep || in->repne) return (uint16_t)F_ARITH;
    const int m = in->mnemonic;
    const int cc = cc_of(m);
    if (cc >= 0) {
        if (cc < 16 && (in->op[0].type != OP_IMM || off + (uint64_t)in->op[0].disp < f.start || off + (uint64_t)in->op[0].disp >= f.end))
            return (uint16_t)F_ARITH; /* exiting branch: flags conservatively live-out */
        static const uint16_t cc_mask[8] = {
            F_OF, F_CF, F_ZF, F_CF | F_ZF, F_SF, F_PF, F_SF | F_OF, F_ZF | F_SF | F_OF
        };
        return (uint16_t)(cc_mask[(cc >> 1) & 7] | (in->freads & F_ARITH));
    }
    switch (m) {
    case M(CALL): case M(RET): case M(SYSCALL): case M(INT): case M(INT3): case M(UD2): case M(HLT):
    case M(INVALID): case M(PUSHF): case M(PUSHFQ): case M(LAHF): case M(POPF): case M(POPFQ): case M(SAHF):
    case M(DIV): case M(IDIV):
    case M(COMISS): case M(VCOMISS): case M(UCOMISS): case M(VUCOMISS):
    case M(COMISD): case M(VCOMISD): case M(UCOMISD): case M(VUCOMISD):
        return (uint16_t)F_ARITH;
    case M(JMP):
        if (in->op[0].type != OP_IMM) return (uint16_t)F_ARITH;
        {
            const uint64_t t = off + (uint64_t)in->op[0].disp;
            return (t < f.start || t >= f.end) ? (uint16_t)F_ARITH : 0;
        }
    case M(ADC): case M(SBB): case M(RCL): case M(RCR): case M(CMC):
        return (uint16_t)F_CF;
    case M(INC): case M(DEC):
        return 0; /* CF flows straight through live_out -> live_in since INC/DEC do not kill CF */
    default:
        return (uint16_t)(in->freads & F_ARITH);
    }
}

static int is_gpr_self_xor(const BbInsn *in) {
    return in->mnemonic == M(XOR) && in->count >= 2 && !in->lock && !in->rep && !in->repne &&
           gpr(&in->op[0]) && gpr(&in->op[1]) &&
           in->op[0].reg == in->op[1].reg && in->op[0].reg < 16 &&
           (in->op[0].size == 4 || in->op[0].size == 8) && in->op[1].size == in->op[0].size;
}

static int is_vec_self_xor(const BbInsn *in) {
    const int m = in->mnemonic;
    return in->vex && (m == M(VXORPS) || m == M(VXORPD) || m == M(VPXOR)) &&
           in->count >= 3 && in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16 &&
           in->op[1].type == OP_REG && in->op[1].kind == RK_VEC &&
           in->op[2].type == OP_REG && in->op[2].kind == RK_VEC &&
           in->op[1].reg == in->op[2].reg;
}

/* The register an instruction overwrites whole (its 32 or 64 bits), or -1 (GPR 0..15). */
static int sync_kill(const BbInsn *in) {
    const int m = in->mnemonic;
    const BbOp *d = &in->op[0];
    if (!in->count || d->type != OP_REG || d->kind != RK_GPR || d->reg > 15 || (d->size != 4 && d->size != 8)) return -1;
    if (is_gpr_self_xor(in)) return d->reg;
    if (m == M(MOV) || m == M(MOVZX) || m == M(MOVSX) || m == M(MOVSXD) || m == M(LEA)) return d->reg;
    return m == M(POP) && d->size == 8 ? d->reg : -1;
}

/* Returns 0..15 for GPR kill, 16..31 for VEX vec kill, or -1 for none.
 * *self_xor is set to 1 for self-XOR (GPR xor r32/64, same or VEX vxorps/vxorpd/vpxor d, s, s). */
static int sync_kill_ex(const BbInsn *in, int is_interp, int has_patch, int *self_xor) {
    *self_xor = 0;
    if (is_interp || has_patch || !in->count || in->lock || in->rep || in->repne) return -1;
    const int m = in->mnemonic;
    const BbOp *d = &in->op[0];
    if (is_gpr_self_xor(in)) { *self_xor = 1; return d->reg; }
    if (d->type == OP_REG && d->kind == RK_GPR && d->reg < 16 && (d->size == 4 || d->size == 8)) {
        if (m == M(MOV) || m == M(MOVZX) || m == M(MOVSX) || m == M(MOVSXD) || m == M(LEA)) return d->reg;
        return m == M(POP) && d->size == 8 ? d->reg : -1;
    }
    if (in->vex && d->type == OP_REG && d->kind == RK_VEC && d->reg < 16) {
        if (is_vec_self_xor(in)) { *self_xor = 1; return 16 + d->reg; }
        switch (m) {
        case M(VCOMISS): case M(VUCOMISS): case M(VCOMISD): case M(VUCOMISD):
        case M(VPTEST): case M(VTESTPS): case M(VTESTPD): case M(VMASKMOVDQU):
        case M(VMASKMOVPS): case M(VMASKMOVPD): case M(VPMASKMOVD): case M(VPMASKMOVQ):
        case M(VGATHERDPS): case M(VGATHERDPD): case M(VGATHERQPS): case M(VGATHERQPD):
        case M(VPGATHERDD): case M(VPGATHERDQ): case M(VPGATHERQD): case M(VPGATHERQQ):
        case M(VZEROUPPER): case M(VZEROALL):
            return -1;
        case M(VMOVSS): case M(VMOVSD):
            if (in->count == 2 && in->op[1].type == OP_REG && in->op[1].kind == RK_VEC) return -1;
            break;
        default:
            break;
        }
        for (int k = 1; k < in->count && k < 5; ++k) {
            const BbOp *op = &in->op[k];
            if (op->type == OP_REG && op->kind == RK_VEC && op->reg == d->reg) return -1;
        }
        return 16 + d->reg;
    }
    return -1;
}

/* Where instruction i goes on to: 0 the next one in address order (or past the function's end), 1
 * another decoded instruction (a label), 2 an address not decoded (the dispatcher), -1 nowhere. */
static int falls_to(const Insn *list, size_t count, size_t i, Range f) {
    if (!falls_through(list[i].off, &list[i].in)) return -1;
    const uint64_t next = list[i].off + list[i].in.length;
    if (i + 1 < count ? list[i + 1].off == next : next == f.end) return 0;
    return bsearch(&next, list, count, sizeof(*list), by_offset) ? 1 : 2;
}

typedef struct {
    const LivePatch *patch;
    size_t start_idx;
    Insn insns[16];
    size_t count;
    int falls_to_end;
} ActivePatch;

static int decode_live_patch(Range f, const Insn *list, size_t list_count,
                             const uint64_t *targets, size_t target_count,
                             const LivePatch *p, ActivePatch *out_ap) {
    const uint64_t pend = p->offset + p->size;
    if (p->offset < f.start || pend > f.end || pend > image_end) return 0;
    size_t idx = 0;
    while (idx < list_count && list[idx].off < p->offset) ++idx;
    if (idx == list_count || list[idx].off != p->offset) return 0;
    /* Original instructions must cleanly span [p->offset, pend). */
    uint64_t cursor = p->offset;
    for (size_t k = idx; k < list_count && cursor < pend; ++k) {
        if (list[k].off != cursor) return 0;
        cursor += list[k].in.length;
    }
    if (cursor != pend) return 0;
    /* Reject if any branch target falls strictly inside the patched range. */
    for (size_t k = 0; k < target_count; ++k)
        if (targets[k] > p->offset && targets[k] < pend) return 0;
    uint8_t orig[16];
    memcpy(orig, (const void *)(uintptr_t)(base + p->offset), p->size);
    int diff_idx = -1;
    for (int k = 0; k < p->size; ++k) {
        if (p->bytes[k] != orig[k]) { diff_idx = k; break; }
    }
    if (diff_idx < 0) return 0;
    /* Temporarily place patch bytes, decode with uncached blocks, then restore original bytes. */
    memcpy((void *)(uintptr_t)(base + p->offset), p->bytes, p->size);
    memset(out_ap, 0, sizeof(*out_ap));
    out_ap->patch = p;
    out_ap->start_idx = idx;
    uint64_t at = p->offset;
    int ok = 1, ended = 0;
    while (at < pend && !ended) {
        BbBlock *blk = bbcpu_block_uncached(base + at);
        if (!blk || !blk->count) { free(blk); ok = 0; break; }
        for (uint32_t i = 0; i < blk->count && at < pend && !ended; ++i) {
            const BbInsn *in = &blk->insn[i];
            if (at + in->length > pend || out_ap->count == 16) { ok = 0; break; }
            out_ap->insns[out_ap->count++] = (Insn){at, *in};
            const int m = in->mnemonic, cc = cc_of(m);
            if (((cc >= 0 && cc < 16) || m == M(JMP)) && in->op[0].type == OP_IMM) {
                const uint64_t t = at + (uint64_t)in->op[0].disp;
                if (t > p->offset && t < pend) { ok = 0; break; }
                if (t >= f.start && t < f.end && !bsearch(&t, list, list_count, sizeof(*list), by_offset)) {
                    ok = 0;
                    break;
                }
            }
            if (!falls_through(at, in)) ended = 1;
            at += in->length;
        }
        free(blk);
        if (!ok) break;
    }
    memcpy((void *)(uintptr_t)(base + p->offset), orig, p->size);
    if (!ok || !out_ap->count) return 0;
    out_ap->falls_to_end = !ended && at == pend;
    if (out_ap->falls_to_end && pend < f.end && !bsearch(&pend, list, list_count, sizeof(*list), by_offset)) {
        return 0;
    }
    return 1;
}

static int is_ident_char(unsigned char ch) {
    return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
           (ch >= '0' && ch <= '9') || ch == '_';
}

static const char *find_word(const char *s, size_t len, const char *word) {
    const size_t wlen = strlen(word);
    if (wlen > len) return NULL;
    for (size_t i = 0; i + wlen <= len; ++i) {
        if (memcmp(s + i, word, wlen) != 0) continue;
        if (i > 0 && is_ident_char((unsigned char)s[i - 1])) continue;
        return s + i;
    }
    return NULL;
}

static int has_any_mem_or_effect(const char *s, size_t len) {
    static const char *const bad[] = {
        "rc_ld(", "rc_lds(", "rc_ld_plain(", "rc_ld_ro(", "rc_ld_ro_const(", "rc_ld_stack(",
        "rc_st(", "rc_sts(", "rc_st_plain(", "rc_st_stack(",
        "rc_vld(", "rc_vld_plain(", "rc_vld_ro(", "rc_vld_live(",
        "rc_vst(", "rc_vst_plain(", "rc_vst_st(",
        "rc_v16_ld(", "rc_v16_ld_plain(", "rc_v16_ld_ro(", "rc_v16_ld_ro_const(", "rc_v16_ld_live(",
        "rc_v16_st(", "rc_v16_st_plain(", "rc_v16_st_st(",
        "rc_v32_ld_into(", "rc_v32_ld_plain_into(", "rc_v32_ld_ro_into(", "rc_v32_ld_ro_const_into(",
        "rc_v32_st(", "rc_v32_st_plain(", "rc_v32_st_st(",
        "rc_cas(", "rc_tsc(", "bb_fence", "rc_fence", "__atomic", "__sync",
        "api->", "fn(c)", "c->", "goto ", "if (", "switch",
        "volatile", "__asm", "rc_wcslen", "rc_wmemcmp", "rc_wcscmp", "rc_wcschr", "rc_wcsrchr"
    };
    for (size_t i = 0; i < sizeof(bad) / sizeof(bad[0]); ++i) {
        const char *p = find_word(s, len, bad[i]);
        if (p) return 1;
    }
    return 0;
}

/* True iff the emitted instruction contains no shared memory access, fence, atomic, call,
 * control flow, or opaque effect (private stack and immutable .rodata accesses are allowed). */
static int has_shared_mem_or_effect(const char *s, size_t len) {
    static const char *const bad[] = {
        "rc_ld(", "rc_lds(", "rc_ld_plain(",
        "rc_st(", "rc_sts(", "rc_st_plain(",
        "rc_vld(", "rc_vld_plain(", "rc_vld_live(",
        "rc_vst(", "rc_vst_plain(", "rc_vst_st(",
        "rc_v16_ld(", "rc_v16_ld_plain(", "rc_v16_ld_live(",
        "rc_v16_st(", "rc_v16_st_plain(", "rc_v16_st_st(",
        "rc_v32_ld_into(", "rc_v32_ld_plain_into(",
        "rc_v32_st(", "rc_v32_st_plain(", "rc_v32_st_st(",
        "rc_cas(", "rc_tsc(", "bb_fence", "rc_fence", "__atomic", "__sync",
        "api->", "fn(c)", "c->", "goto ", "if (", "switch",
        "volatile", "__asm", "rc_wcslen", "rc_wmemcmp", "rc_wcscmp", "rc_wcschr", "rc_wcsrchr"
    };
    for (size_t i = 0; i < sizeof(bad) / sizeof(bad[0]); ++i) {
        const char *p = find_word(s, len, bad[i]);
        if (p) return 1;
    }
    return 0;
}

/* True iff this single emitted straight-line statement establishes a full release/seq-cst barrier
 * (scalar rc_st/rc_sts, 4/8/16B rc_v16_st/rc_vst, rc_cas, __atomic_exchange_n, __atomic_fetch_*,
 * MFENCE/ACQ_REL fence) with no control flow and no subsequent shared load or plain store on the
 * same line. */
static int line_establishes_full_barrier(const char *s, size_t len) {
    static const char *const forbid[] = {
        "if (", "goto ", "switch", "api->", "fn(c)", "rc_tsc(",
        "volatile", "__asm", "rc_wcslen", "rc_wmemcmp", "rc_wcscmp", "rc_wcschr", "rc_wcsrchr"
    };
    for (size_t k = 0; k < sizeof(forbid) / sizeof(forbid[0]); ++k)
        if (find_word(s, len, forbid[k])) return 0;
    static const char *const barriers[] = {
        "rc_st(", "rc_sts(", "rc_v16_st(", "rc_vst(", "rc_v32_st(", "rc_cas(",
        "__atomic_exchange_n(", "__atomic_thread_fence(__ATOMIC_SEQ_CST)",
        "__atomic_thread_fence(__ATOMIC_ACQ_REL)", "bb_fence_full(", "bb_fence_store("
    };
    const char *last_end = NULL;
    for (size_t k = 0; k < sizeof(barriers) / sizeof(barriers[0]); ++k) {
        const char *cur = s;
        size_t rem = len;
        while (rem > 0) {
            const char *p = find_word(cur, rem, barriers[k]);
            if (!p) break;
            const char *lp = memchr(p, '(', (size_t)((s + len) - p));
            const char *end = p + strlen(barriers[k]);
            if (lp && lp < end) {
                int depth = 1;
                const char *q = lp + 1;
                while (q < s + len && depth > 0) {
                    if (*q == '(') ++depth;
                    else if (*q == ')') --depth;
                    ++q;
                }
                if (depth != 0) return 0;
                end = q;
            }
            if (!last_end || end > last_end) last_end = end;
            cur = p + 1;
            rem = (size_t)((s + len) - cur);
        }
    }
    if (!last_end) return 0;
    const size_t tail_len = (size_t)((s + len) - last_end);
    static const char *const after_bad[] = {
        "rc_ld(", "rc_lds(", "rc_ld_plain(",
        "rc_vld(", "rc_vld_plain(", "rc_vld_live(",
        "rc_v16_ld(", "rc_v16_ld_plain(", "rc_v16_ld_live(",
        "rc_v32_ld_into(", "rc_v32_ld_plain_into(",
        "rc_st_plain(", "rc_vst_plain(", "rc_v16_st_plain(", "rc_v32_st_plain("
    };
    for (size_t k = 0; k < sizeof(after_bad) / sizeof(after_bad[0]); ++k)
        if (find_word(last_end, tail_len, after_bad[k])) return 0;
    return 1;
}

static int is_vop_16_or_32(const char *call_start, size_t rem, const char *fn_name, int is_store) {
    const size_t fn_len = strlen(fn_name);
    if (rem <= fn_len) return 0;
    const char *p = call_start + fn_len;
    const char *end = call_start + rem;
    int depth = 1;
    while (p < end && depth > 0) {
        if (*p == '(') ++depth;
        else if (*p == ')') --depth;
        else if (depth == 1 && *p == ',') {
            ++p;
            while (p < end && *p == ' ') ++p;
            const int is16 = (p + 2 <= end && memcmp(p, "16", 2) == 0);
            const int is32 = (p + 2 <= end && memcmp(p, "32", 2) == 0);
            if (!is16 && !is32) return 0;
            p += 2;
            while (p < end && *p == ' ') ++p;
            return is_store ? (p < end && *p == ',') : (p < end && *p == ')');
        }
        ++p;
    }
    return 0;
}

static int is_single_ordered_vld16(const char *s, size_t len, size_t *out_off, int *out_is_v16) {
    /* Restrict barrier coalescing to 32B rc_v32 and BbVec (rc_vld); 16B rc_v16 uses dual ldapr/stlr. */
    const char *fn = "rc_vld(";
    int is_v16 = 0;
    const char *p = find_word(s, len, fn);
    if (!p) { fn = "rc_v32_ld_into("; is_v16 = 2; p = find_word(s, len, fn); }
    if (!p) return 0;
    const size_t flen = strlen(fn);
    const size_t off = (size_t)(p - s);
    if (find_word(p + flen, len - off - flen, fn)) return 0;
    if (is_v16 != 2 && !is_vop_16_or_32(p, len - off, fn, 0)) return 0;
    static const char *const other[] = {
        "rc_ld(", "rc_lds(", "rc_ld_plain(",
        "rc_st(", "rc_sts(", "rc_st_plain(",
        "rc_vld_plain(", "rc_vld_live(",
        "rc_vst(", "rc_vst_plain(", "rc_vst_st(",
        "rc_v16_ld_plain(", "rc_v16_ld_live(",
        "rc_v16_st(", "rc_v16_st_plain(", "rc_v16_st_st(",
        "rc_v32_ld_plain_into(",
        "rc_v32_st(", "rc_v32_st_plain(", "rc_v32_st_st(",
        "rc_cas(", "rc_tsc(", "bb_fence", "rc_fence", "__atomic", "__sync",
        "api->", "fn(c)", "c->", "goto ", "if (", "switch", "volatile", "__asm",
        "rc_wcslen", "rc_wmemcmp", "rc_wcscmp", "rc_wcschr", "rc_wcsrchr"
    };
    for (size_t k = 0; k < sizeof(other) / sizeof(other[0]); ++k)
        if (find_word(s, len, other[k])) return 0;
    if (is_v16 == 0 && find_word(s, len, "rc_v16_ld(")) return 0;
    if (is_v16 != 2 && find_word(s, len, "rc_v32_ld_into(")) return 0;
    *out_off = off;
    if (out_is_v16) *out_is_v16 = is_v16;
    return 1;
}

static int is_single_ordered_vst16(const char *s, size_t len, size_t *out_off, int *out_is_v16) {
    /* Restrict barrier coalescing to 32B rc_v32 and BbVec (rc_vst); 16B rc_v16 uses dual ldapr/stlr. */
    const char *fn = "rc_vst(";
    int is_v16 = 0;
    const char *p = find_word(s, len, fn);
    if (!p) { fn = "rc_v32_st("; is_v16 = 2; p = find_word(s, len, fn); }
    if (!p) return 0;
    const size_t flen = strlen(fn);
    const size_t off = (size_t)(p - s);
    if (find_word(p + flen, len - off - flen, fn)) return 0;
    if (is_v16 != 2 && !is_vop_16_or_32(p, len - off, fn, 1)) return 0;
    static const char *const other[] = {
        "rc_ld(", "rc_lds(", "rc_ld_plain(",
        "rc_st(", "rc_sts(", "rc_st_plain(",
        "rc_vld(", "rc_vld_plain(", "rc_vld_live(",
        "rc_vst_plain(", "rc_vst_st(",
        "rc_v16_ld(", "rc_v16_ld_plain(", "rc_v16_ld_live(",
        "rc_v16_st_plain(", "rc_v16_st_st(",
        "rc_v32_ld_into(", "rc_v32_ld_plain_into(",
        "rc_v32_st_plain(", "rc_v32_st_st(",
        "rc_cas(", "rc_tsc(", "bb_fence", "rc_fence", "__atomic", "__sync",
        "api->", "fn(c)", "c->", "goto ", "if (", "switch", "volatile", "__asm",
        "rc_wcslen", "rc_wmemcmp", "rc_wcscmp", "rc_wcschr", "rc_wcsrchr"
    };
    for (size_t k = 0; k < sizeof(other) / sizeof(other[0]); ++k)
        if (find_word(s, len, other[k])) return 0;
    if (is_v16 == 0 && find_word(s, len, "rc_v16_st(")) return 0;
    if (is_v16 != 2 && find_word(s, len, "rc_v32_st(")) return 0;
    *out_off = off;
    if (out_is_v16) *out_is_v16 = is_v16;
    return 1;
}

static void ro_base_invalidate_from_c(const char *s, size_t len, const BbInsn *in) {
    if (has_any_mem_or_effect(s, len)) {
        static const char *const wipe[] = {
            "api->", "fn(c)", "goto ", "if (", "switch", "rc_tsc(", "rc_cas(", "__atomic", "__sync",
            "volatile", "__asm", "rc_wcslen", "rc_wmemcmp", "rc_wcscmp", "rc_wcschr", "rc_wcsrchr"
        };
        for (size_t k = 0; k < sizeof(wipe) / sizeof(wipe[0]); ++k) {
            if (find_word(s, len, wipe[k])) { ro_base_mask = 0; guard_ptr_mask = 0; return; }
        }
    }
    const int kill = sync_kill(in);
    if (kill >= 0 && kill < 16) {
        ro_base_mask &= ~(1u << kill);
        guard_ptr_mask &= ~(1u << kill);
    }
    for (size_t i = 0; i + 4 < len; ++i) {
        if (s[i] != 'r' || s[i + 1] != '[') continue;
        if (i > 0 && is_ident_char((unsigned char)s[i - 1])) continue;
        int reg = -1;
        size_t j = i + 2;
        if (s[j] >= '0' && s[j] <= '9') {
            reg = s[j++] - '0';
            if (j < len && s[j] >= '0' && s[j] <= '9') reg = reg * 10 + (s[j++] - '0');
        } else if (j + 3 <= len && memcmp(s + j, "RAX", 3) == 0) { reg = RAX; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "RCX", 3) == 0) { reg = RCX; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "RDX", 3) == 0) { reg = RDX; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "RBX", 3) == 0) { reg = RBX; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "RSP", 3) == 0) { reg = RSP; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "RBP", 3) == 0) { reg = RBP; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "RSI", 3) == 0) { reg = RSI; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "RDI", 3) == 0) { reg = RDI; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "R10", 3) == 0) { reg = R10; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "R11", 3) == 0) { reg = R11; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "R12", 3) == 0) { reg = R12; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "R13", 3) == 0) { reg = R13; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "R14", 3) == 0) { reg = R14; j += 3; }
        else if (j + 3 <= len && memcmp(s + j, "R15", 3) == 0) { reg = R15; j += 3; }
        else if (j + 2 <= len && memcmp(s + j, "R8", 2) == 0) { reg = R8; j += 2; }
        else if (j + 2 <= len && memcmp(s + j, "R9", 2) == 0) { reg = R9; j += 2; }
        if (reg < 0 || reg >= 16 || j >= len || s[j] != ']') continue;
        ++j;
        while (j < len && s[j] == ' ') ++j;
        if (j < len && ((s[j] == '=' && (j + 1 >= len || s[j + 1] != '=')) ||
                        (j + 1 < len && ((s[j] == '+' && s[j + 1] == '=') ||
                                         (s[j] == '-' && s[j + 1] == '=') ||
                                         (s[j] == '+' && s[j + 1] == '+') ||
                                         (s[j] == '-' && s[j + 1] == '-') ||
                                         (s[j] == '&' && s[j + 1] == '=') ||
                                         (s[j] == '|' && s[j + 1] == '=') ||
                                         (s[j] == '^' && s[j + 1] == '='))))) {
            ro_base_mask &= ~(1u << reg);
            guard_ptr_mask &= ~(1u << reg);
        }
    }
}

static int bbrecomp_has_cs_verified(uint64_t target) {
    if (!cs_verified || !recompiled) return 0;
    const uint64_t *found = bsearch(&target, recompiled, function_count, sizeof(*recompiled), by_offset);
    return found ? cs_verified[(size_t)(found - recompiled)] : 0;
}

static int bbrecomp_has_no_vec_verified(uint64_t target) {
    if (!no_vec_verified || !recompiled) return 0;
    const uint64_t *found = bsearch(&target, recompiled, function_count, sizeof(*recompiled), by_offset);
    return found ? no_vec_verified[(size_t)(found - recompiled)] : 0;
}

static uint32_t bbrecomp_callee_stack_args(uint64_t target, void *ctx) {
    (void)ctx;
    const char *name = import_name(target);
    if (name) return direct_import_kind(name) != DI_NONE ? 0u : UINT32_MAX;
    if (!callee_max_stack_arg_bytes || !recompiled) return UINT32_MAX;
    const uint64_t *found = bsearch(&target, recompiled, function_count, sizeof(*recompiled), by_offset);
    return found ? callee_max_stack_arg_bytes[(size_t)(found - recompiled)] : UINT32_MAX;
}

static uint8_t bbrecomp_callee_noescape(uint64_t target, void *ctx) {
    (void)ctx;
    const char *name = import_name(target);
    if (name) {
        if (!strcmp(name, "memcpy") || !strcmp(name, "memmove") ||
            !strcmp(name, "wmemcpy") || !strcmp(name, "wmemmove") ||
            !strcmp(name, "strncpy") || !strcmp(name, "wcsncpy"))
            return 0x07u | TSO_CALLEE_RET_ARG0;
        if (!strcmp(name, "wcscpy")) return 0x03u | TSO_CALLEE_RET_ARG0;
        if (!strcmp(name, "memset") || !strcmp(name, "wmemset"))
            return 0x05u | TSO_CALLEE_RET_ARG0;
        if (!strcmp(name, "strchr") || !strcmp(name, "strstr") ||
            !strcmp(name, "wcschr") || !strcmp(name, "wcsrchr"))
            return 0x03u | TSO_CALLEE_RET_ARG0;
        if (!strcmp(name, "memchr") || !strcmp(name, "wmemchr"))
            return 0x07u | TSO_CALLEE_RET_ARG0;
        if (!strcmp(name, "memcmp") || !strcmp(name, "wmemcmp") ||
            !strcmp(name, "strncmp") || !strcmp(name, "wcsncmp"))
            return 0x07u;
        if (!strcmp(name, "strcmp") || !strcmp(name, "strcasecmp") ||
            !strcmp(name, "wcscmp") || !strcmp(name, "gettimeofday") ||
            !strcmp(name, "clock_gettime"))
            return 0x03u;
        if (!strcmp(name, "strlen") || !strcmp(name, "wcslen") ||
            !strcmp(name, "modff") || !strcmp(name, "modf") ||
            !strcmp(name, "perror"))
            return 0x01u;
        if (!strcmp(name, "fmod") || !strcmp(name, "fmodf") ||
            !strcmp(name, "atan2") || !strcmp(name, "atan2f") ||
            !strcmp(name, "pow") || !strcmp(name, "powf") ||
            !strcmp(name, "tan") || !strcmp(name, "tanf") ||
            !strcmp(name, "exp") || !strcmp(name, "expf") ||
            !strcmp(name, "exp2") || !strcmp(name, "exp2f") ||
            !strcmp(name, "atan") || !strcmp(name, "atanf") ||
            !strcmp(name, "asin") || !strcmp(name, "asinf") ||
            !strcmp(name, "acos") || !strcmp(name, "acosf") ||
            !strcmp(name, "_FSin") || !strcmp(name, "_FLog"))
            return 0x3fu;
        return 0;
    }
    if (!param_noescape || !recompiled) return 0;
    const uint64_t *found = bsearch(&target, recompiled, function_count, sizeof(*recompiled), by_offset);
    return found ? param_noescape[(size_t)(found - recompiled)] : 0;
}

/* Conservative bitmask of GPRs written by `in` for cross-BB ro_base/guard_ptr dataflow. */
static uint16_t ro_written_gpr_mask(const BbInsn *in) {
    const int m = in->mnemonic;
    if (tso_is_dangerous_insn(in) || m == M(UD2) || m == M(HLT) || m == M(CPUID) ||
        m == M(SYSCALL) || m == M(INVALID))
        return 0xffffu;
    if (m == M(CMP) || m == M(TEST) || m == M(BT) || m == M(NOP) || m == M(ENDBR64) ||
        m == M(PAUSE) || m == M(CLD) || m == M(STD) || m == M(LFENCE) || m == M(SFENCE) ||
        m == M(MFENCE) || m == M(RET) || m == M(JMP) || tso_is_cond_branch(m) ||
        m == M(PUSHF) || m == M(PUSHFD) || m == M(PUSHFQ) || m == M(LAHF) || m == M(SAHF) ||
        m == M(COMISS) || m == M(VCOMISS) || m == M(UCOMISS) || m == M(VUCOMISS) ||
        m == M(COMISD) || m == M(VCOMISD) || m == M(UCOMISD) || m == M(VUCOMISD) ||
        m == M(PTEST) || m == M(VPTEST) || m == M(VTESTPS) || m == M(VTESTPD) || m == M(VZEROUPPER) || m == M(VZEROALL))
        return 0;
    if (m == M(PUSH)) return (uint16_t)(1u << RSP);
    if (m == M(POP)) {
        uint16_t w = (uint16_t)(1u << RSP);
        if (in->count >= 1 && gpr(&in->op[0]) && in->op[0].reg < 16) w |= (uint16_t)(1u << in->op[0].reg);
        else return 0xffffu;
        return w;
    }
    if (m == M(LEAVE)) return (uint16_t)((1u << RSP) | (1u << RBP));
    if (m == M(RDTSC)) return (uint16_t)((1u << RAX) | (1u << RDX));
    if (m == M(RDTSCP)) return (uint16_t)((1u << RAX) | (1u << RDX) | (1u << RCX));
    if (m == M(CDQ) || m == M(CQO) || m == M(CWD)) return (uint16_t)(1u << RDX);
    if (m == M(CBW) || m == M(CWDE) || m == M(CDQE)) return (uint16_t)(1u << RAX);
    if (m == M(MUL) || m == M(DIV) || m == M(IDIV) || (m == M(IMUL) && in->count == 1))
        return (uint16_t)((1u << RAX) | (1u << RDX));
    if (m == M(MULX)) {
        uint16_t w = 0;
        if (in->count >= 1 && gpr(&in->op[0]) && in->op[0].reg < 16) w |= (uint16_t)(1u << in->op[0].reg);
        if (in->count >= 2 && gpr(&in->op[1]) && in->op[1].reg < 16) w |= (uint16_t)(1u << in->op[1].reg);
        return w ? w : 0xffffu;
    }
    if (m == M(XCHG) || m == M(XADD)) {
        uint16_t w = 0;
        for (int k = 0; k < in->count && k < 2; ++k)
            if (gpr(&in->op[k]) && in->op[k].reg < 16) w |= (uint16_t)(1u << in->op[k].reg);
        return w;
    }
    if (m == M(CMPXCHG)) {
        uint16_t w = (uint16_t)(1u << RAX);
        if (in->count >= 1 && gpr(&in->op[0]) && in->op[0].reg < 16) w |= (uint16_t)(1u << in->op[0].reg);
        return w;
    }
    if (m == M(CMPXCHG8B) || m == M(CMPXCHG16B)) return (uint16_t)((1u << RAX) | (1u << RDX));
    if (in->count >= 1 && in->op[0].type == OP_MEM) return 0; /* stores write memory, not GPRs */
    if (in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_VEC) return 0;
    if (in->count >= 1 && gpr(&in->op[0]) && in->op[0].reg < 16) {
        if (m == M(MOV) || m == M(MOVZX) || m == M(MOVSX) || m == M(MOVSXD) || m == M(MOVBE) ||
            m == M(LEA) || m == M(ADD) || m == M(SUB) || m == M(ADC) || m == M(SBB) ||
            m == M(AND) || m == M(OR) || m == M(XOR) || m == M(NEG) || m == M(NOT) ||
            m == M(INC) || m == M(DEC) || m == M(SHL) || m == M(SHR) || m == M(SAR) ||
            m == M(ROL) || m == M(ROR) || m == M(RCL) || m == M(RCR) || m == M(IMUL) ||
            m == M(BSF) || m == M(BSR) || m == M(TZCNT) || m == M(LZCNT) || m == M(POPCNT) ||
            m == M(BSWAP) || m == M(BTS) || m == M(BTR) || m == M(BTC) ||
            m == M(ANDN) || m == M(BEXTR) || m == M(BLSR) || m == M(BLSI) || m == M(BLSMSK) ||
            m == M(CVTSS2SI) || m == M(CVTTSS2SI) || m == M(CVTSD2SI) || m == M(CVTTSD2SI) ||
            m == M(VCVTSS2SI) || m == M(VCVTTSS2SI) || m == M(VCVTSD2SI) || m == M(VCVTTSD2SI) ||
            m == M(MOVMSKPS) || m == M(VMOVMSKPS) || m == M(MOVMSKPD) || m == M(VMOVMSKPD) ||
            m == M(PMOVMSKB) || m == M(VPMOVMSKB) || m == M(PEXTRB) || m == M(PEXTRW) ||
            m == M(PEXTRD) || m == M(PEXTRQ) || m == M(VPEXTRB) || m == M(VPEXTRW) ||
            m == M(VPEXTRD) || m == M(VPEXTRQ) || m == M(MOVD) || m == M(VMOVD) ||
            m == M(MOVQ) || m == M(VMOVQ) || tso_is_cmov(m) ||
            (m >= M(SETB) && m <= M(SETZ)))
            return (uint16_t)(1u << in->op[0].reg);
    }
    return 0xffffu;
}

static void ro_guard_join(size_t dst, uint16_t g_out, uint16_t r_out, const uint64_t r_off_out[16],
                          uint8_t *visited, uint16_t *guard_in, uint16_t *ro_mask_in,
                          uint64_t (*ro_off_in)[16], int *changed) {
    if (!visited[dst]) {
        visited[dst] = 1;
        guard_in[dst] = g_out;
        ro_mask_in[dst] = r_out;
        memcpy(ro_off_in[dst], r_off_out, 16 * sizeof(uint64_t));
        *changed = 1;
        return;
    }
    const uint16_t new_g = (uint16_t)(guard_in[dst] & g_out);
    uint16_t new_r = (uint16_t)(ro_mask_in[dst] & r_out);
    uint16_t chk = new_r;
    while (chk) {
        const int b = __builtin_ctz(chk);
        chk &= (uint16_t)(chk - 1);
        if (ro_off_in[dst][b] != r_off_out[b]) new_r &= (uint16_t)~(1u << b);
    }
    if (new_g != guard_in[dst] || new_r != ro_mask_in[dst]) {
        guard_in[dst] = new_g;
        ro_mask_in[dst] = new_r;
        *changed = 1;
    }
}

/* Cross-BB forward intersection dataflow computing `guard_ptr` and `ro_base` facts valid on ALL
 * incoming paths to each instruction `i` (index == 0xff checks happen at use sites in rip_ro()). */
static void compute_bb_ro_guard_in(Range f, const Insn *list, size_t count,
                                   const uint8_t *has_patch, const uint8_t *is_interp,
                                   uint16_t *guard_in, uint16_t *ro_mask_in,
                                   uint64_t (*ro_off_in)[16]) {
    memset(guard_in, 0, count * sizeof(uint16_t));
    memset(ro_mask_in, 0, count * sizeof(uint16_t));
    memset(ro_off_in, 0, count * sizeof(*ro_off_in));
    if (snippet_mode || trace_points || !count || count > 16384 || computed_jump ||
        (!all_jt_bounds_verified && table_target_count > 0))
        return;
    uint8_t *visited = calloc(count, 1);
    if (!visited) return;
    visited[0] = 1;
    int converged = 0;
    for (int iter = 0; iter < 32; ++iter) {
        int changed = 0;
        for (size_t i = 0; i < count; ++i) {
            if (!visited[i]) continue;
            const Insn *x = &list[i];
            const BbInsn *in = &x->in;
            const int m = in->mnemonic;
            uint16_t g_out = guard_in[i];
            uint16_t r_out = ro_mask_in[i];
            uint64_t r_off_out[16];
            memcpy(r_off_out, ro_off_in[i], sizeof(r_off_out));

            if ((has_patch && has_patch[i]) || (is_interp && is_interp[i])) {
                g_out = 0;
                r_out = 0;
            } else if (m == M(CALL)) {
                if (no_return(x->off, in)) continue;
                if (in->count >= 1 && in->op[0].type == OP_IMM) {
                    const uint64_t tgt = x->off + (uint64_t)in->op[0].disp;
                    if (direct_import_kind(import_name(tgt)) != DI_NONE || bbrecomp_has_cs_verified(tgt)) {
                        const uint16_t keep = (uint16_t)(CS_GPR_MASK & ~(1u << RSP));
                        g_out &= keep;
                        r_out &= keep;
                    } else {
                        g_out = 0;
                        r_out = 0;
                    }
                } else {
                    g_out = 0;
                    r_out = 0;
                }
            } else if (m == M(LEA) && in->count >= 2 &&
                       gpr(&in->op[0]) && in->op[0].size == 8 && in->op[0].reg < 16 &&
                       in->op[1].type == OP_AGEN && in->op[1].base == 0xfe &&
                       in->op[1].index == 0xff && !in->op[1].segment &&
                       !is_redirect_site(x->off, NULL)) {
                const int d = in->op[0].reg;
                r_off_out[d] = x->off + in->length + (uint64_t)in->op[1].disp;
                r_out |= (uint16_t)(1u << d);
                g_out &= (uint16_t)~(1u << d);
            } else if (tso_stack && has_stack_chk_guard_got &&
                       m == M(MOV) && in->count >= 2 &&
                       gpr(&in->op[0]) && in->op[0].size == 8 && in->op[0].reg < 16 &&
                       in->op[1].type == OP_MEM && in->op[1].size == 8 &&
                       in->op[1].base == 0xfe && in->op[1].index == 0xff && !in->op[1].segment &&
                       !is_redirect_site(x->off, NULL) &&
                       x->off + in->length + (uint64_t)in->op[1].disp == stack_chk_guard_got) {
                const int d = in->op[0].reg;
                g_out |= (uint16_t)(1u << d);
                r_out &= (uint16_t)~(1u << d);
            } else if (m == M(MOV) && in->count >= 2 && !in->lock && !in->rep && !in->repne &&
                       gpr(&in->op[0]) && in->op[0].size == 8 && in->op[0].reg < 16 &&
                       gpr(&in->op[1]) && in->op[1].size == 8 && in->op[1].reg < 16) {
                const int d = in->op[0].reg, s = in->op[1].reg;
                if (g_out & (1u << s)) g_out |= (uint16_t)(1u << d);
                else g_out &= (uint16_t)~(1u << d);
                if (r_out & (1u << s)) {
                    r_out |= (uint16_t)(1u << d);
                    r_off_out[d] = r_off_out[s];
                } else {
                    r_out &= (uint16_t)~(1u << d);
                }
            } else if (m == M(ADD) && in->count >= 2 && !in->lock && !in->rep && !in->repne &&
                       gpr(&in->op[0]) && in->op[0].size == 8 && in->op[0].reg < 16 &&
                       in->op[1].type == OP_IMM && (r_out & (1u << in->op[0].reg))) {
                const int d = in->op[0].reg;
                r_off_out[d] += (uint64_t)in->op[1].disp;
                g_out &= (uint16_t)~(1u << d);
            } else if (m == M(LEA) && in->count >= 2 &&
                       gpr(&in->op[0]) && in->op[0].size == 8 && in->op[0].reg < 16 &&
                       in->op[1].type == OP_AGEN && in->op[1].base < 16 &&
                       in->op[1].index == 0xff && !in->op[1].segment &&
                       (r_out & (1u << in->op[1].base))) {
                const int d = in->op[0].reg;
                r_off_out[d] = r_off_out[in->op[1].base] + (uint64_t)in->op[1].disp;
                r_out |= (uint16_t)(1u << d);
                g_out &= (uint16_t)~(1u << d);
            } else {
                const uint16_t w = ro_written_gpr_mask(in);
                g_out &= (uint16_t)~w;
                r_out &= (uint16_t)~w;
            }

            if (m == M(JMP)) {
                if (in->count >= 1 && in->op[0].type == OP_IMM) {
                    const uint64_t tgt = x->off + (uint64_t)in->op[0].disp;
                    if (tgt >= f.start && tgt < f.end) {
                        const Insn *found = bsearch(&tgt, list, count, sizeof(*list), by_offset);
                        if (found)
                            ro_guard_join((size_t)(found - list), g_out, r_out, r_off_out,
                                          visited, guard_in, ro_mask_in, ro_off_in, &changed);
                    }
                } else if (all_jt_bounds_verified && table_target_count > 0) {
                    for (size_t k = 0; k < table_target_count; ++k) {
                        const Insn *found = bsearch(&table_targets[k], list, count, sizeof(*list), by_offset);
                        if (found)
                            ro_guard_join((size_t)(found - list), g_out, r_out, r_off_out,
                                          visited, guard_in, ro_mask_in, ro_off_in, &changed);
                    }
                }
                continue;
            }
            if (tso_is_cond_branch(m) && in->count >= 1 && in->op[0].type == OP_IMM) {
                const uint64_t tgt = x->off + (uint64_t)in->op[0].disp;
                if (tgt >= f.start && tgt < f.end) {
                    const Insn *found = bsearch(&tgt, list, count, sizeof(*list), by_offset);
                    if (found)
                        ro_guard_join((size_t)(found - list), g_out, r_out, r_off_out,
                                      visited, guard_in, ro_mask_in, ro_off_in, &changed);
                }
            }
            const int to = falls_to(list, count, i, f);
            if (to == 0 && i + 1 < count) {
                ro_guard_join(i + 1, g_out, r_out, r_off_out,
                              visited, guard_in, ro_mask_in, ro_off_in, &changed);
            } else if (to == 1) {
                const uint64_t next = x->off + in->length;
                const Insn *found = bsearch(&next, list, count, sizeof(*list), by_offset);
                if (found)
                    ro_guard_join((size_t)(found - list), g_out, r_out, r_off_out,
                                  visited, guard_in, ro_mask_in, ro_off_in, &changed);
            }
        }
        if (!changed) { converged = 1; break; }
    }
    free(visited);
    if (!converged) {
        memset(guard_in, 0, count * sizeof(uint16_t));
        memset(ro_mask_in, 0, count * sizeof(uint16_t));
        memset(ro_off_in, 0, count * sizeof(*ro_off_in));
    }
}

static int is_vec_256_or_nonvex_insn(const BbInsn *in) {
    const int m = in->mnemonic;
    if (in->vl > 16) return 1;
    if (m == M(VINSERTF128) || m == M(VINSERTI128) ||
        m == M(VEXTRACTF128) || m == M(VEXTRACTI128) ||
        m == M(VPERM2F128) || m == M(VPERM2I128) ||
        m == M(VBROADCASTF128) || m == M(VZEROUPPER) || m == M(VZEROALL))
        return 1;
    int touches_vec = 0;
    for (int k = 0; k < 5 && k < in->count; ++k) {
        const BbOp *op = &in->op[k];
        if (op->type == OP_REG && op->kind == RK_VEC) {
            touches_vec = 1;
            if (op->size > 16) return 1;
        }
        if (op->type == OP_MEM && op->size > 16) return 1;
    }
    if (!in->vex && (touches_vec ||
                     m == M(MASKMOVDQU) || m == M(BLENDVPS) || m == M(BLENDVPD) || m == M(PBLENDVB) ||
                     m == M(LDMXCSR) || m == M(STMXCSR)))
        return 1;
    if (m == M(VMASKMOVDQU)) return 1;
    return 0;
}

static int is_vec_zero_store_256(const BbInsn *in) {
    if (!in->vex) return 0;
    const int m = in->mnemonic;
    switch (m) {
    case M(VMOVAPS): case M(VMOVUPS): case M(VMOVAPD): case M(VMOVUPD):
    case M(VMOVDQA): case M(VMOVDQU): case M(VMOVNTPS): case M(VMOVNTDQ): case M(VMOVNTPD):
        return in->count >= 2 && in->op[0].type == OP_MEM && in->op[0].size == 32 &&
               !in->op[0].segment && in->op[1].type == OP_REG && in->op[1].kind == RK_VEC &&
               in->op[1].reg < 16;
    default:
        return 0;
    }
}

static int is_vec_256_supported_xh(const BbInsn *in) {
    if (!in->vex) return 0;
    const int m = in->mnemonic;
    for (int k = 0; k < 5 && k < in->count; ++k) {
        if ((in->op[k].type == OP_REG && in->op[k].kind == RK_VEC && in->op[k].size > 32) ||
            (in->op[k].type == OP_MEM && (in->op[k].size > 32 || in->op[k].segment)))
            return 0;
    }
    switch (m) {
    case M(VZEROUPPER): case M(VZEROALL):
        return 1;
    case M(VMOVAPS): case M(VMOVUPS): case M(VMOVAPD): case M(VMOVUPD):
    case M(VMOVDQA): case M(VMOVDQU): case M(VLDDQU):
    case M(VMOVNTPS): case M(VMOVNTDQ): case M(VMOVNTPD): case M(VMOVNTDQA):
        if (in->count < 2) return 0;
        if (in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16 &&
            ((in->op[1].type == OP_REG && in->op[1].kind == RK_VEC && in->op[1].reg < 16) ||
             (in->op[1].type == OP_MEM && in->op[1].size == 32)))
            return 1;
        if (in->op[0].type == OP_MEM && in->op[0].size == 32 &&
            in->op[1].type == OP_REG && in->op[1].kind == RK_VEC && in->op[1].reg < 16)
            return 1;
        return 0;
    case M(VINSERTF128): case M(VINSERTI128):
        return in->count >= 4 && in->op[3].type == OP_IMM &&
               in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16 &&
               in->op[1].type == OP_REG && in->op[1].kind == RK_VEC && in->op[1].reg < 16 &&
               ((in->op[2].type == OP_REG && in->op[2].kind == RK_VEC && in->op[2].reg < 16) ||
                (in->op[2].type == OP_MEM && in->op[2].size == 16));
    case M(VEXTRACTF128): case M(VEXTRACTI128):
        return in->count >= 3 && in->op[2].type == OP_IMM &&
               in->op[1].type == OP_REG && in->op[1].kind == RK_VEC && in->op[1].reg < 16 &&
               ((in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16) ||
                (in->op[0].type == OP_MEM && in->op[0].size == 16));
    case M(VBROADCASTF128): case M(VBROADCASTI128):
        return in->count >= 2 &&
               in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16 &&
               in->op[1].type == OP_MEM && in->op[1].size == 16;
    case M(VPERM2F128): case M(VPERM2I128):
        return in->count >= 4 && in->op[3].type == OP_IMM &&
               in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16 &&
               in->op[1].type == OP_REG && in->op[1].kind == RK_VEC && in->op[1].reg < 16 &&
               ((in->op[2].type == OP_REG && in->op[2].kind == RK_VEC && in->op[2].reg < 16) ||
                (in->op[2].type == OP_MEM && in->op[2].size == 32));
    case M(VXORPS): case M(VXORPD): case M(VPXOR):
    case M(VHADDPS):
    case M(VORPS): case M(VORPD): case M(VPOR):
    case M(VANDPS): case M(VANDPD): case M(VPAND):
    case M(VANDNPS): case M(VANDNPD): case M(VPANDN):
    case M(VADDPS): case M(VADDPD): case M(VSUBPS): case M(VSUBPD):
    case M(VMULPS): case M(VMULPD): case M(VDIVPS): case M(VDIVPD):
    case M(VMAXPS): case M(VMAXPD): case M(VMINPS): case M(VMINPD): {
        const VOps o = vops3(in);
        return o.dst && o.s1 && o.s2 &&
               o.dst->type == OP_REG && o.dst->kind == RK_VEC && o.dst->reg < 16 &&
               o.s1->type == OP_REG && o.s1->kind == RK_VEC && o.s1->reg < 16 &&
               ((o.s2->type == OP_REG && o.s2->kind == RK_VEC && o.s2->reg < 16) ||
                (o.s2->type == OP_MEM && o.s2->size == 32));
    }
    case M(VMOVSHDUP): case M(VCVTDQ2PS): case M(VCVTTPS2DQ):
        return in->count >= 2 &&
               in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16 &&
               ((in->op[1].type == OP_REG && in->op[1].kind == RK_VEC && in->op[1].reg < 16) ||
                (in->op[1].type == OP_MEM && in->op[1].size == 32));
    case M(VBLENDVPS):
        if (in->count != 4 || in->op[3].type != OP_REG || in->op[3].kind != RK_VEC ||
            in->op[3].reg >= 16 || in->op[3].size != 32) return 0;
        /* fall through */
    case M(VCMPPS): case M(VBLENDPS): case M(VBLENDPD): case M(VSHUFPS): case M(VSHUFPD): {
        const VOps o = vops3(in);
        return (m == M(VBLENDVPS) || o.imm) && o.dst && o.s1 && o.s2 &&
               o.dst->type == OP_REG && o.dst->kind == RK_VEC && o.dst->reg < 16 &&
               o.s1->type == OP_REG && o.s1->kind == RK_VEC && o.s1->reg < 16 &&
               ((o.s2->type == OP_REG && o.s2->kind == RK_VEC && o.s2->reg < 16) ||
                (o.s2->type == OP_MEM && o.s2->size == 32));
    }
    default:
        return 0;
    }
}

/* Greatest fixed-point check for Phase 4a (Zero-Idiom YMM): returns 1 iff every 256-bit op in
 * list[] is either a self-xor zero idiom, a 32B store of a provably-zero YMM register, or
 * vzeroupper/vzeroall (with zero 256-bit ops inside patches). */
static int vec_zero_ymm_safe(const Insn *list, size_t count, Range f,
                             const ActivePatch *patches, size_t patch_count) {
    if (computed_jump || table_target_count > 0 || !count) return 0;
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        if (in->mnemonic == M(JMP) && in->count >= 1 && in->op[0].type != OP_IMM) return 0;
    }
    for (size_t p = 0; p < patch_count; ++p)
        for (size_t k = 0; k < patches[p].count; ++k)
            if (is_vec_256_or_nonvex_insn(&patches[p].insns[k].in)) return 0;
    uint16_t *zero_in = malloc(count * sizeof(*zero_in));
    uint8_t *visited = calloc(count, 1);
    if (!zero_in || !visited) { free(zero_in); free(visited); return 0; }
    memset(zero_in, 0xff, count * sizeof(*zero_in));
    zero_in[0] = 0;
    visited[0] = 1;
    int converged = 0;
    for (int iter = 0; iter < 64; ++iter) {
        int changed = 0;
        for (size_t i = 0; i < count; ++i) {
            if (!visited[i]) continue;
            uint16_t out = zero_in[i];
            const BbInsn *in = &list[i].in;
            const int m = in->mnemonic;
            int has_p = 0;
            for (size_t p = 0; p < patch_count; ++p)
                if (patches[p].start_idx == i) { has_p = 1; break; }
            if (has_p || (m == M(CALL) && !no_return(list[i].off, in)) ||
                m == M(INVALID) || m == M(SYSCALL) || m == M(INT) || m == M(INT3) ||
                m == M(FXRSTOR) || m == M(FXRSTOR64) ||
                m == M(XRSTOR) || m == M(XRSTOR64) || m == M(XRSTORS) || m == M(XRSTORS64) ||
                m == M(XSAVE) || m == M(XSAVE64) || m == M(XSAVEC) || m == M(XSAVEC64) ||
                m == M(XSAVEOPT) || m == M(XSAVEOPT64) || m == M(XSAVES) || m == M(XSAVES64) ||
                m == M(MASKMOVDQU)) {
                out = 0;
            } else if (m == M(VZEROALL)) {
                out = 0xffffu;
            } else if ((m == M(VXORPS) || m == M(VXORPD) || m == M(VPXOR)) && is_vec_self_xor(in) &&
                       in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16) {
                out |= (uint16_t)(1u << in->op[0].reg);
            } else if (m == M(VZEROUPPER)) {
                /* upper halves already zeroed in Phase 4a; low halves unchanged */
            } else if (in->count >= 1 && in->op[0].type == OP_REG && in->op[0].kind == RK_VEC &&
                       in->op[0].reg < 16) {
                out &= (uint16_t)~(1u << in->op[0].reg);
            }
            /* Propagate to fall-through and direct branch targets. */
            const int ft = falls_to(list, count, i, f);
            if (ft == 0 && i + 1 < count) {
                const uint16_t mval = visited[i + 1] ? (uint16_t)(zero_in[i + 1] & out) : out;
                if (!visited[i + 1] || mval != zero_in[i + 1]) {
                    visited[i + 1] = 1;
                    zero_in[i + 1] = mval;
                    changed = 1;
                }
            } else if (ft == 1) {
                const uint64_t nxt = list[i].off + in->length;
                const Insn *found = bsearch(&nxt, list, count, sizeof(*list), by_offset);
                if (found) {
                    const size_t ni = (size_t)(found - list);
                    const uint16_t mval = visited[ni] ? (uint16_t)(zero_in[ni] & out) : out;
                    if (!visited[ni] || mval != zero_in[ni]) { visited[ni] = 1; zero_in[ni] = mval; changed = 1; }
                }
            }
            const int cc = cc_of(m);
            if (((cc >= 0 && cc < 16) || m == M(JMP) || m == M(JRCXZ) || m == M(JECXZ) ||
                 m == M(LOOP) || m == M(LOOPE) || m == M(LOOPNE)) &&
                in->count >= 1 && in->op[0].type == OP_IMM) {
                const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                if (tgt >= f.start && tgt < f.end) {
                    const Insn *found = bsearch(&tgt, list, count, sizeof(*list), by_offset);
                    if (found) {
                        const size_t ti = (size_t)(found - list);
                        const uint16_t mval = visited[ti] ? (uint16_t)(zero_in[ti] & out) : out;
                        if (!visited[ti] || mval != zero_in[ti]) { visited[ti] = 1; zero_in[ti] = mval; changed = 1; }
                    }
                }
            }
        }
        if (!changed) { converged = 1; break; }
    }
    int ok = converged;
    for (size_t i = 0; i < count && ok; ++i) {
        const BbInsn *in = &list[i].in;
        if (!is_vec_256_or_nonvex_insn(in)) continue;
        const int m = in->mnemonic;
        if (m == M(VZEROUPPER) || m == M(VZEROALL)) continue;
        if ((m == M(VXORPS) || m == M(VXORPD) || m == M(VPXOR)) && is_vec_self_xor(in) &&
            in->op[0].type == OP_REG && in->op[0].kind == RK_VEC && in->op[0].reg < 16)
            continue;
        if (is_vec_zero_store_256(in) && visited[i] && (zero_in[i] & (1u << in->op[1].reg)))
            continue;
        ok = 0;
    }
    free(zero_in);
    free(visited);
    return ok;
}

/* Returns: 0 = BbVec, 1 = pure 128-bit v16, 2 = Phase 4a zero-idiom YMM v16, 3 = Phase 4b split-lane xh v16. */
static int classify_vec_mode(const Insn *list, size_t count, Range f,
                             const ActivePatch *patches, size_t patch_count) {
    int any_256 = 0;
    int any_nonvex = 0;
    int all_xh_ok = 1;
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        if (!is_vec_256_or_nonvex_insn(in)) continue;
        if (!in->vex || in->mnemonic == M(VMASKMOVDQU)) { any_nonvex = 1; break; }
        any_256 = 1;
        if (!is_vec_256_supported_xh(in)) all_xh_ok = 0;
    }
    for (size_t p = 0; p < patch_count && !any_nonvex; ++p) {
        for (size_t k = 0; k < patches[p].count; ++k) {
            const BbInsn *in = &patches[p].insns[k].in;
            if (!is_vec_256_or_nonvex_insn(in)) continue;
            if (!in->vex || in->mnemonic == M(VMASKMOVDQU)) { any_nonvex = 1; break; }
            any_256 = 1;
            if (!is_vec_256_supported_xh(in)) all_xh_ok = 0;
        }
    }
    if (any_nonvex) return 0;
    if (!any_256) return 1;
    if (vec_zero_ymm_safe(list, count, f, patches, patch_count)) return 2;
    if (all_xh_ok) return 3;
    return 0;
}

static int is_noret_target_block(const Insn *list, size_t count, size_t idx, Range f) {
    if (idx >= count) return 0;
    const BbInsn *in = &list[idx].in;
    if (in->mnemonic == M(CALL) && no_return(list[idx].off, in)) return 1;
    if (in->mnemonic == M(JMP) && in->count >= 1 && in->op[0].type == OP_IMM) {
        const uint64_t tgt = list[idx].off + (uint64_t)in->op[0].disp;
        if (tgt >= f.start && tgt < f.end) {
            const Insn *found = bsearch(&tgt, list, count, sizeof(*list), by_offset);
            if (found && found != &list[idx]) {
                const size_t t2 = (size_t)(found - list);
                return list[t2].in.mnemonic == M(CALL) && no_return(list[t2].off, &list[t2].in);
            }
        }
    }
    return 0;
}

static int is_vec_insn_for_novec(const BbInsn *in) {
    const int m = in->mnemonic;
    for (int k = 0; k < 5 && k < in->count; ++k)
        if (in->op[k].type == OP_REG && in->op[k].kind == RK_VEC) return 1;
    switch (m) {
    case M(BLENDVPS): case M(BLENDVPD): case M(PBLENDVB):
    case M(MASKMOVDQU): case M(VMASKMOVDQU):
    case M(VZEROUPPER): case M(VZEROALL):
    case M(LDMXCSR): case M(STMXCSR): case M(VLDMXCSR): case M(VSTMXCSR):
    case M(FXSAVE): case M(FXRSTOR): case M(XSAVE): case M(XRSTOR):
    case M(XSAVEOPT): case M(XSAVEC): case M(XGETBV): case M(XSETBV):
    case M(RDRAND): case M(RDSEED):
    case M(SYSCALL): case M(INT): case M(INT3): case M(INVALID):
        return 1;
    default:
        return 0;
    }
}

static int is_nonvec_direct_import(DirectImportKind di) {
    switch (di) {
    case DI_LDIV: case DI_TSC:
    case DI_WCSLEN: case DI_WMEMCMP: case DI_WCSCMP: case DI_WCSCHR: case DI_WCSRCHR:
    case DI_PTHREAD_SELF: case DI_CXA_GUARD_ACQUIRE:
    case DI_I0_U8: case DI_I0_U64:
    case DI_I1_I32: case DI_I1_U64:
    case DI_I2_I32: case DI_I2_U64:
    case DI_I3_I32: case DI_I3_U64:
    case DI_GNM_POP: case DI_GNM_PS: case DI_GNM_VS:
        return 1;
    default:
        return 0;
    }
}

static void generate(Function fn, uint64_t *stats) {
    size_t count;
    Insn *list = decode(fn, &count);
    const Range f = {fn.offset, fn.offset + fn.size};
    /* Labels only where a direct jump goes (and the entry), or everywhere in a function with a
     * computed jump: every other address an indirect jump or an interpreted branch reaches goes
     * back to the translator (L_dispatch). */
    uint64_t *targets = malloc((3 * count + 1 + table_target_count + live_patch_count * 17) * sizeof(*targets));
    size_t target_count = 0;
    targets[target_count++] = f.start;
    /* Up to 1000 instructions: a label everywhere in a larger function made clang's -O2 run for
     * over ten minutes on one file. */
    if (computed_jump && count <= 1000) {
        for (size_t i = 0; i < count; ++i) targets[target_count++] = list[i].off;
    }
    for (size_t i = 0; i < table_target_count; ++i) targets[target_count++] = table_targets[i]; /* jump tables */
    /* Instructions decoded from different starting points can overlap (data decoded as code after
     * a jump table, a branch into the middle of an instruction): the instruction after one in
     * address order is then not where it continues, so it gets an explicit jump (falls_to). */
    for (size_t i = 0; i < count; ++i)
        if (falls_to(list, count, i, f) == 1) targets[target_count++] = list[i].off + list[i].in.length;
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        const int cc = cc_of(in->mnemonic);
        if (((cc >= 0 && cc < 16) || in->mnemonic == M(JMP)) && in->op[0].type == OP_IMM) {
            const uint64_t t = list[i].off + (uint64_t)in->op[0].disp;
            if (t >= f.start && t < f.end) targets[target_count++] = t;
        }
    }
    qsort(targets, target_count, sizeof(*targets), by_offset);
    ActivePatch *active_patches = NULL;
    size_t active_patch_count = 0;
    if (!snippet_mode && base && live_patch_count) {
        for (size_t p = 0; p < live_patch_count; ++p) {
            const uint64_t pend = live_patches[p].offset + live_patches[p].size;
            if (pend <= f.start || live_patches[p].offset >= f.end) continue;
            if (live_patches[p].offset < f.start || pend > f.end) {
                reject_live_site(live_patches[p].offset, live_patches[p].size);
                fprintf(stderr, "bbrecomp: warning: live patch 0x%" PRIx64 " (%u bytes) straddles boundary of "
                                "0x%" PRIx64 "; omitted from manifest\n",
                        live_patches[p].offset, (unsigned)live_patches[p].size, f.start);
                continue;
            }
            ActivePatch ap;
            if (!decode_live_patch(f, list, count, targets, target_count, &live_patches[p], &ap)) {
                reject_live_site(live_patches[p].offset, live_patches[p].size);
                fprintf(stderr, "bbrecomp: warning: live patch 0x%" PRIx64 " (%u bytes) could not be decoded in "
                                "0x%" PRIx64 "; omitted from manifest\n",
                        live_patches[p].offset, live_patches[p].size, f.start);
                continue;
            }
            active_patches = realloc(active_patches, (active_patch_count + 1) * sizeof(*active_patches));
            active_patches[active_patch_count++] = ap;
            if (ap.falls_to_end && pend < f.end) targets[target_count++] = pend;
            for (size_t k = 0; k < ap.count; ++k) {
                const BbInsn *in = &ap.insns[k].in;
                const int cc = cc_of(in->mnemonic);
                if (((cc >= 0 && cc < 16) || in->mnemonic == M(JMP)) && in->op[0].type == OP_IMM) {
                    const uint64_t t = ap.insns[k].off + (uint64_t)in->op[0].disp;
                    if (t >= f.start && t < f.end) targets[target_count++] = t;
                }
            }
        }
        if (active_patch_count) qsort(targets, target_count, sizeof(*targets), by_offset);
    }
    emit("\n/* 0x%" PRIx64 ", %" PRIu64 " bytes, %zu instructions%s%s */\n", fn.offset, fn.size, count,
         annotation(fn.offset) ? ": " : "", annotation(fn.offset) ? annotation(fn.offset) : "");
    /* Per-function ordering (BB_RECOMP_TSO=sync): implies stack relaxation and also relaxes every
     * access in functions where relaxed_safe() shows only unescaped stack and immutable .rodata.
     * Synchronizing through plain movs (C++ acquire/release on x86) cannot be seen in the code,
     * so a function is never relaxed for lacking lock prefixes, fences or sync calls. */
    func_ordered = snippet_mode || !tso_sync || !relaxed_safe(list, count);
    for (size_t ap_i = 0; ap_i < active_patch_count && !func_ordered; ++ap_i) /* patched code runs here too */
        if (!relaxed_safe(active_patches[ap_i].insns, active_patches[ap_i].count)) func_ordered = 1;
    TsoPatchSpan *tsp = NULL;
    uint8_t *noret_calls = NULL;
    if (!snippet_mode && tso_stack) {
        tsp = active_patch_count ? malloc(active_patch_count * sizeof(*tsp)) : NULL;
        for (size_t ap_i = 0; ap_i < active_patch_count; ++ap_i)
            tsp[ap_i] = (TsoPatchSpan){active_patches[ap_i].insns, active_patches[ap_i].count,
                                       active_patches[ap_i].start_idx};
        if (count) {
            noret_calls = calloc(count, 1);
            for (size_t i = 0; i < count; ++i)
                if (no_return(list[i].off, &list[i].in)) noret_calls[i] = 1;
        }
        func_tso_stack = analyze_stack_frame_ip_guard_sa(list, count, targets, target_count, tsp,
                                                         active_patch_count, computed_jump, f.start, f.end,
                                                         noret_calls, 0, bbrecomp_callee_noescape,
                                                         bbrecomp_callee_stack_args, NULL,
                                                         table_targets, table_target_count, all_jt_bounds_verified,
                                                         has_stack_chk_guard_got ? stack_chk_guard_got : 0);
        if (!tso_spill_band_enabled) {
            func_tso_stack.has_priv_spill_band = 0;
            func_tso_stack.has_canary_slot = 0;
            func_tso_stack.canary_prologue_plain = 0;
        }
    } else {
        func_tso_stack = (TsoStackInfo){0};
    }
    const int vec_mode = (v16_enabled && !trace_points)
                             ? classify_vec_mode(list, count, f, active_patches, active_patch_count)
                             : 0;
    use_v16 = (vec_mode != 0);
    use_xh = (vec_mode == 3);
    if (!snippet_mode) {
        if (func_ordered) ++ordered_funcs; else ++relaxed_funcs;
        if (use_v16) {
            ++v16_funcs;
            if (vec_mode == 2) ++v16_zero_ymm_funcs;
            else if (vec_mode == 3) ++v16_xh_funcs;
        } else {
            ++bbvec_funcs;
        }
    }
    /* Vector registers in locals: the ones the instructions name (non-VEX blendv reads xmm0). */
    vused = 0;
    for (size_t i = 0; i < count; ++i) {
        const BbInsn *in = &list[i].in;
        for (int k = 0; k < 5; ++k)
            if (in->op[k].type == OP_REG && in->op[k].kind == RK_VEC && in->op[k].reg < 16) vused |= 1u << in->op[k].reg;
        const int m = in->mnemonic;
        if (!in->vex && (m == M(BLENDVPS) || m == M(BLENDVPD) || m == M(PBLENDVB))) vused |= 1;
        if (direct_imports && (m == M(CALL) || m == M(JMP)) && in->op[0].type == OP_IMM) {
            const uint64_t t = list[i].off + (uint64_t)in->op[0].disp;
            const DirectImportKind di = direct_import_kind(import_name(t));
            if (di == DI_F1 || di == DI_FSIN || di == DI_FLOG || di == DI_MODFF || di == DI_D1 || di == DI_MODF) vused |= 1u;
            else if (di == DI_F2 || di == DI_D2) vused |= 3u;
        }
    }
    for (size_t ap_i = 0; ap_i < active_patch_count; ++ap_i) {
        const ActivePatch *ap = &active_patches[ap_i];
        for (size_t k = 0; k < ap->count; ++k) {
            const BbInsn *in = &ap->insns[k].in;
            for (int op_i = 0; op_i < 5; ++op_i)
                if (in->op[op_i].type == OP_REG && in->op[op_i].kind == RK_VEC && in->op[op_i].reg < 16)
                    vused |= 1u << in->op[op_i].reg;
            const int m = in->mnemonic;
            if (!in->vex && (m == M(BLENDVPS) || m == M(BLENDVPD) || m == M(PBLENDVB))) vused |= 1;
            if (direct_imports && (m == M(CALL) || m == M(JMP)) && in->op[0].type == OP_IMM) {
                const uint64_t t = ap->insns[k].off + (uint64_t)in->op[0].disp;
                const DirectImportKind di = direct_import_kind(import_name(t));
                if (di == DI_F1 || di == DI_FSIN || di == DI_FLOG || di == DI_MODFF || di == DI_D1 || di == DI_MODF) vused |= 1u;
                else if (di == DI_F2 || di == DI_D2) vused |= 3u;
            }
        }
    }
    if (trace_points) { /* the trace reads the locals: all of them are kept */
        emit("#define RC_VOUT");
        for (int k = 0; k < 16; ++k) if (vused >> k & 1) emit(" c->v[%d] = xmm[%d];", k, k);
        emit("\n");
    }
    if (snippet_mode) emit("static void s_%" PRIx64 "(BbCpu *c) {\n", snippet_line);
    else emit("__attribute__((visibility(\"hidden\"))) void f_%" PRIx64 "(BbCpu *c) {\n", fn.offset);
    /* The instructions, each from starts[i]; then the copies filled in (register sync). */
    const long body = ftell(out);
    long *starts = malloc((count + 1) * sizeof(*starts));
    uint8_t *is_interp = calloc(count ? count : 1, 1);
    uint8_t *has_patch = calloc(count ? count : 1, 1);
    uint16_t *bb_guard_in = calloc(count ? count : 1, sizeof(*bb_guard_in));
    uint16_t *bb_ro_mask_in = calloc(count ? count : 1, sizeof(*bb_ro_mask_in));
    uint64_t (*bb_ro_off_in)[16] = calloc(count ? count : 1, sizeof(*bb_ro_off_in));
    if (!snippet_mode && !trace_points && count && active_patch_count) {
        for (size_t ap_i = 0; ap_i < active_patch_count; ++ap_i)
            if (active_patches[ap_i].start_idx < count)
                has_patch[active_patches[ap_i].start_idx] = 1;
    }
    compute_bb_ro_guard_in(f, list, count, has_patch, NULL, bb_guard_in, bb_ro_mask_in, bb_ro_off_in);
    const TsoMemStats body_tso_saved = tso_mem;
    const uint64_t body_stats_saved[3] = {stats[0], stats[1], stats[2]};
    const size_t body_live_saved = emitted_live_site_count;
    const size_t body_rej_saved = rejected_live_site_count;
    char *text = NULL;
    for (int pass = 0; pass < 2; ++pass) {
        int any_is_interp = 0;
        if (pass == 1) {
            free(text);
            text = NULL;
            tso_mem = body_tso_saved;
            stats[0] = body_stats_saved[0];
            stats[1] = body_stats_saved[1];
            stats[2] = body_stats_saved[2];
            emitted_live_site_count = body_live_saved;
            rejected_live_site_count = body_rej_saved;
            compute_bb_ro_guard_in(f, list, count, has_patch, is_interp,
                                   bb_guard_in, bb_ro_mask_in, bb_ro_off_in);
            memset(is_interp, 0, count ? count : 1);
            memset(has_patch, 0, count ? count : 1);
            fseek(out, body, SEEK_SET);
            if (!snippet_mode && tso_stack) {
                func_tso_stack = analyze_stack_frame_ip_guard_sa(list, count, targets, target_count, tsp,
                                                                 active_patch_count, computed_jump, f.start, f.end,
                                                                 noret_calls, 1, bbrecomp_callee_noescape,
                                                                 bbrecomp_callee_stack_args, NULL,
                                                                 table_targets, table_target_count, all_jt_bounds_verified,
                                                                 has_stack_chk_guard_got ? stack_chk_guard_got : 0);
                if (!tso_spill_band_enabled) {
                    func_tso_stack.has_priv_spill_band = 0;
                    func_tso_stack.has_canary_slot = 0;
                    func_tso_stack.canary_prologue_plain = 0;
                }
            } else {
                func_tso_stack = (TsoStackInfo){0};
            }
        }
        ro_base_mask = 0;
        guard_ptr_mask = 0;
        for (size_t i = 0; i < count; ++i) {
            const Insn *x = &list[i];
            starts[i] = ftell(out) - body;
            const int at_target = bsearch(&x->off, targets, target_count, sizeof(*targets), by_offset) != NULL;
            if (at_target) {
                emit("L_%" PRIx64 ": ", x->off);
                ro_base_mask = bb_ro_mask_in[i];
                memcpy(ro_base_off, bb_ro_off_in[i], sizeof(ro_base_off));
                guard_ptr_mask = bb_guard_in[i];
            }
            if (trace_points) emit("RC_VOUT c->flags = fl; api->trace(0x%" PRIx64 ", r, c); ", x->off);
            for (size_t ap_i = 0; ap_i < active_patch_count; ++ap_i) {
                const ActivePatch *ap = &active_patches[ap_i];
                if (ap->start_idx != i) continue;
                has_patch[i] = 1;
                ro_base_mask = 0;
                guard_ptr_mask = 0; /* patch bodies do not track register writes */
                const long pmark = ftell(out);
                const uint64_t pend = ap->patch->offset + ap->patch->size;
                /* Every byte of the patch is compared: variants at one offset may share their first
                 * differing byte, and only the full bytes say which one the runtime applied. */
                emit("if (");
                for (unsigned k = 0; k < ap->patch->size; ++k)
                    emit("%s*(const volatile uint8_t *)(uintptr_t)(B + 0x%" PRIx64 "ull) == 0x%02x", k ? " && " : "",
                         ap->patch->offset + (uint64_t)k, ap->patch->bytes[k]);
                emit(") { ");
                int ok = 1;
                const TsoMemStats p_saved = tso_mem;
                current_cs_priv = 0;
                for (size_t k = 0; k < ap->count; ++k) {
                    uint64_t pstats[3] = {0, 0, 0};
                    if (!translate(f, ap->insns[k].off, &ap->insns[k].in, pstats)) { ok = 0; break; }
                }
                if (ok) {
                    if (ap->falls_to_end) {
                        if (pend < f.end) emit("goto L_%" PRIx64 "; ", pend);
                        else emit("{ dn = B + 0x%" PRIx64 "ull; goto L_dispatch; } ", f.end);
                    }
                    emit("}\n");
                    record_live_site(ap->patch->offset, ap->patch->size);
                } else {
                    tso_mem = p_saved;
                    fseek(out, pmark, SEEK_SET);
                    reject_live_site(ap->patch->offset, ap->patch->size);
                    fprintf(stderr, "bbrecomp: warning: live patch 0x%" PRIx64 " (%u bytes) could not be translated in "
                                    "0x%" PRIx64 "; omitted from manifest\n",
                            ap->patch->offset, ap->patch->size, f.start);
                }
            }
            ++stats[2];
            const long mark = ftell(out);
            const TsoMemStats m_saved = tso_mem;
            pending_redir_site = 0;
            current_cs_priv = (!snippet_mode && tso_stack && func_tso_stack.callee_save_private &&
                               !func_tso_stack.stack_private && !has_patch[i])
                ? tso_is_callee_save_insn(func_tso_stack, list, count, i, tsp, active_patch_count,
                                          targets, target_count, f.start, f.end)
                : 0;
            if (has_patch[i]) { ro_base_mask = 0; guard_ptr_mask = 0; }
            const long insn_c_start = ftell(out);
            if (translate(f, x->off, &x->in, stats)) {
                if (pending_redir_site) record_live_site(pending_redir_site >> 8, (uint8_t)(pending_redir_site & 0xffu));
                ++stats[0];
                if (!snippet_mode) {
                    const long insn_c_end = ftell(out);
                    const size_t c_len = (size_t)(insn_c_end - insn_c_start);
                    if (has_patch[i]) {
                        ro_base_mask = 0;
                        guard_ptr_mask = 0;
                    } else if (x->in.mnemonic == M(LEA) && x->in.count >= 2 &&
                               x->in.op[0].type == OP_REG && x->in.op[0].kind == RK_GPR && x->in.op[0].size == 8 &&
                               x->in.op[0].reg < 16 && x->in.op[1].type == OP_AGEN &&
                               x->in.op[1].base == 0xfe && x->in.op[1].index == 0xff && !x->in.op[1].segment &&
                               !is_redirect_site(x->off, NULL)) {
                        ro_base_off[x->in.op[0].reg] = x->off + x->in.length + (uint64_t)x->in.op[1].disp;
                        ro_base_mask |= 1u << x->in.op[0].reg;
                        guard_ptr_mask &= ~(1u << x->in.op[0].reg);
                    } else if (x->in.mnemonic == M(ADD) && x->in.count >= 2 && !x->in.lock && !x->in.rep && !x->in.repne &&
                               gpr(&x->in.op[0]) && x->in.op[0].size == 8 && x->in.op[0].reg < 16 &&
                               x->in.op[1].type == OP_IMM && (ro_base_mask & (1u << x->in.op[0].reg))) {
                        ro_base_off[x->in.op[0].reg] += (uint64_t)x->in.op[1].disp;
                        guard_ptr_mask &= ~(1u << x->in.op[0].reg);
                    } else if (x->in.mnemonic == M(LEA) && x->in.count >= 2 &&
                               gpr(&x->in.op[0]) && x->in.op[0].size == 8 && x->in.op[0].reg < 16 &&
                               x->in.op[1].type == OP_AGEN && x->in.op[1].base < 16 &&
                               x->in.op[1].index == 0xff && !x->in.op[1].segment &&
                               (ro_base_mask & (1u << x->in.op[1].base))) {
                        ro_base_off[x->in.op[0].reg] = ro_base_off[x->in.op[1].base] + (uint64_t)x->in.op[1].disp;
                        ro_base_mask |= 1u << x->in.op[0].reg;
                        guard_ptr_mask &= ~(1u << x->in.op[0].reg);
                    } else if (tso_stack && has_stack_chk_guard_got &&
                               x->in.mnemonic == M(MOV) && x->in.count >= 2 &&
                               x->in.op[0].type == OP_REG && x->in.op[0].kind == RK_GPR && x->in.op[0].size == 8 &&
                               x->in.op[0].reg < 16 && x->in.op[1].type == OP_MEM && x->in.op[1].size == 8 &&
                               x->in.op[1].base == 0xfe && x->in.op[1].index == 0xff && !x->in.op[1].segment &&
                               !is_redirect_site(x->off, NULL) &&
                               x->off + x->in.length + (uint64_t)x->in.op[1].disp == stack_chk_guard_got) {
                        guard_ptr_mask |= 1u << x->in.op[0].reg;
                        ro_base_mask &= ~(1u << x->in.op[0].reg);
                    } else if ((ro_base_mask || guard_ptr_mask) && c_len > 0) {
                        char *tmp = malloc(c_len + 1);
                        fseek(out, insn_c_start, SEEK_SET);
                        if (fread(tmp, 1, c_len, out) == c_len) {
                            tmp[c_len] = '\0';
                            ro_base_invalidate_from_c(tmp, c_len, &x->in);
                        } else {
                            ro_base_mask = 0;
                            guard_ptr_mask = 0;
                        }
                        fseek(out, insn_c_end, SEEK_SET);
                        free(tmp);
                    }
                }
            } else {
                tso_mem = m_saved;
                fseek(out, mark, SEEK_SET); /* what a translation wrote before it gave up */
                is_interp[i] = 1;
                any_is_interp = 1;
                ro_base_mask = 0;
                guard_ptr_mask = 0;
                emit_interp(x->off, &x->in, 0);
                emit("\n");
            }
            current_cs_priv = 0;
            const uint64_t next = x->off + x->in.length;
            const int to = falls_to(list, count, i, f);
            if (to == 1) { emit("goto L_%" PRIx64 "; /* not the next one in address order */\n", next); ro_base_mask = 0; guard_ptr_mask = 0; }
            else if (to == 2) { emit("{ dn = B + 0x%" PRIx64 "ull; goto L_dispatch; }\n", next); ro_base_mask = 0; guard_ptr_mask = 0; }
        }
        ro_base_mask = 0;
        guard_ptr_mask = 0;
        starts[count] = ftell(out) - body;
        text = malloc((size_t)starts[count] + 1);
        fseek(out, body, SEEK_SET);
        if (fread(text, 1, (size_t)starts[count], out) != (size_t)starts[count]) { perror("bbrecomp: reading back"); exit(1); }
        fseek(out, body, SEEK_SET);
        if (pass == 0 && !snippet_mode && any_is_interp &&
            ((tso_stack && (func_tso_stack.is_leaf || func_tso_stack.leaf_lea_private)) ||
             (!trace_points && count <= 16384 && !computed_jump))) {
            continue;
        }
        break;
    }
    free(bb_guard_in);
    free(bb_ro_mask_in);
    free(bb_ro_off_in);
    if (!snippet_mode && tso_stack) {
        if (func_tso_stack.stack_private) ++stack_private_funcs;
        if (func_tso_stack.fp_valid) ++fp_valid_funcs;
        if (func_tso_stack.callee_save_private && !func_tso_stack.stack_private) ++callee_save_funcs;
        if (func_tso_stack.has_priv_spill_band) ++spill_band_funcs;
        if (func_tso_stack.has_canary_slot) ++canary_slot_funcs;
    }
    free(noret_calls);
    /* The events of each instruction, from evs[i]. */
    size_t *evs = malloc((count + 1) * sizeof(*evs));
    event_count = 0;
    for (size_t i = 0; i < count; ++i) {
        evs[i] = event_count;
        int self_xor = 0;
        const int kill = sync_kill_ex(&list[i].in, is_interp[i], has_patch[i], &self_xor);
        sync_scan(text + starts[i], (size_t)(starts[i + 1] - starts[i]), kill, self_xor, NULL, 0);
    }
    evs[count] = event_count;
    if (trace_points) event(EV_USE, 0xffffu, 0); /* the entry: the trace reads all of r */
    for (size_t e = 0; e < evs[count]; ++e) {
        if (events[e].kind != EV_GOTO) continue;
        const Insn *t = bsearch(&events[e].target, list, count, sizeof(*list), by_offset);
        if (!t) { fprintf(stderr, "bbrecomp: goto L_%" PRIx64 " without its instruction\n", events[e].target); exit(1); }
        events[e].target = (uint64_t)(t - list); /* the instruction it goes to */
    }
    unsigned char *is_case = malloc(count); /* L_dispatch's cases */
    for (size_t i = 0; i < count; ++i) is_case[i] = bsearch(&list[i].off, targets, target_count, sizeof(*targets), by_offset) != NULL;
    /* Dead-flag elimination: backward arithmetic flag liveness over the decoded CFG. */
    uint8_t *drop_flags = calloc(count ? count : 1, 1);
    if (dead_flags_enabled && !snippet_mode && !trace_points && count) {
        uint16_t *flive_in = calloc(count + 1, sizeof(*flive_in));
        uint16_t *flive_out = calloc(count, sizeof(*flive_out));
        flive_in[count] = (uint16_t)F_ARITH;
        for (int changed = 1; changed;) {
            changed = 0;
            for (size_t i = count; i-- > 0;) {
                const int to = falls_to(list, count, i, f);
                uint16_t lo = to == 0 ? flive_in[i + 1] : to == 2 ? (uint16_t)F_ARITH : 0;
                for (size_t e = evs[i]; e < evs[i + 1]; ++e) {
                    const SyncEvent *v = &events[e];
                    if (v->kind == EV_GOTO) lo |= flive_in[v->target];
                    else if (v->kind == EV_DISPATCH) lo |= (uint16_t)F_ARITH;
                }
                if (has_patch[i]) lo = (uint16_t)F_ARITH;
                flive_out[i] = lo;
                const uint16_t kills = flag_kills_of(&list[i].in, is_interp[i], has_patch[i]);
                const uint16_t reads = flag_reads_of(f, list[i].off, &list[i].in, is_interp[i], has_patch[i]);
                const uint16_t li = (uint16_t)((lo & ~kills) | reads);
                if (li != flive_in[i]) { flive_in[i] = li; changed = 1; }
            }
        }
        for (size_t i = 0; i < count; ++i) {
            if (!memmem(text + starts[i], (size_t)(starts[i + 1] - starts[i]), "@F", 2)) continue;
            ++flag_writes_total;
            const uint16_t w = flag_written_of(&list[i].in);
            if (!is_interp[i] && !has_patch[i] && w && (flive_out[i] & w) == 0) {
                drop_flags[i] = 1;
                ++flag_writes_killed;
            }
        }
        free(flive_in);
        free(flive_out);
    }
    /* Intra-basic-block 16/32-byte vector barrier coalescing (allowing private stack and
     * immutable .rodata accesses between load and store), followed by store-store downgrading
     * (dmb ishst) when a 16/32B ordered vector store is strictly preceded in straight-line code
     * by a full store barrier (dmb ish) with zero intervening shared loads/effects. */
    uint8_t *vld_coal = calloc(count ? count : 1, 1);
    uint8_t *vst_coal = calloc(count ? count : 1, 1);
    uint8_t *vst_st_opt = calloc(count ? count : 1, 1);
    uint8_t *v_is_v16 = calloc(count ? count : 1, 1);
    size_t *vld_pos = calloc(count ? count : 1, sizeof(*vld_pos));
    size_t *vst_pos = calloc(count ? count : 1, sizeof(*vst_pos));
    if (!snippet_mode && !trace_points && func_ordered && count >= 2) {
        for (size_t i = 0; i < count; ++i) {
            if (is_interp[i] || has_patch[i] || falls_to(list, count, i, f) != 0) continue;
            const char *si = text + starts[i];
            const size_t li = (size_t)(starts[i + 1] - starts[i]);
            size_t loff = 0;
            int lv16 = 0;
            if (!is_single_ordered_vld16(si, li, &loff, &lv16)) continue;
            for (size_t j = i + 1; j < count; ++j) {
                if (is_case[j] || is_interp[j] || has_patch[j]) break;
                if (list[j - 1].off + list[j - 1].in.length != list[j].off) break;
                const char *sj = text + starts[j];
                const size_t lj = (size_t)(starts[j + 1] - starts[j]);
                size_t soff = 0;
                int sv16 = 0;
                if (is_single_ordered_vst16(sj, lj, &soff, &sv16)) {
                    vld_coal[i] = 1;
                    vld_pos[i] = loff;
                    v_is_v16[i] = (uint8_t)lv16;
                    vst_coal[j] = 1;
                    vst_pos[j] = soff;
                    v_is_v16[j] = (uint8_t)sv16;
                    ++vld_vst_coalesced;
                    i = j;
                    break;
                }
                if (falls_to(list, count, j, f) != 0) break;
                if (has_shared_mem_or_effect(sj, lj)) break;
            }
        }
        int have_full_vst_barrier = 0;
        for (size_t i = 0; i < count; ++i) {
            if (is_case[i] || is_interp[i] || has_patch[i] ||
                (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off))
                have_full_vst_barrier = 0;
            const char *si = text + starts[i];
            const size_t li = (size_t)(starts[i + 1] - starts[i]);
            size_t soff = 0;
            int sv16 = 0;
            if (vst_coal[i]) {
                have_full_vst_barrier = 1;
            } else if (!vld_coal[i] && is_single_ordered_vst16(si, li, &soff, &sv16)) {
                if (have_full_vst_barrier) {
                    vst_st_opt[i] = 1;
                    vst_pos[i] = soff;
                    v_is_v16[i] = (uint8_t)sv16;
                    ++vst_st_downgraded;
                } else {
                    have_full_vst_barrier = 1;
                }
            } else if (line_establishes_full_barrier(si, li)) {
                have_full_vst_barrier = 1;
            } else if (has_shared_mem_or_effect(si, li)) {
                have_full_vst_barrier = 0;
            }
            if (falls_to(list, count, i, f) != 0) have_full_vst_barrier = 0;
        }
    }
    /* Short early-exit RET block cloning: clone straight-line 1..16 instruction RET blocks shared
     * by >= 2 incoming edges (allowing at most 1 conditional goto to a verified no_return block)
     * into out-of-line L_clone_<id>: blocks before L_dispatch so early exits do not inherit dirty
     * vector registers from the main body and force dead entry loads. */
    typedef struct { size_t start, len, node_base; } CloneBlock;
    typedef struct { size_t insn_idx; uint64_t orig_target; int clone_id; } CloneSite;
    enum { MAX_RET_CLONE_LEN = 16, MAX_RET_CLONES = 16 };
    CloneBlock clones[MAX_RET_CLONES];
    CloneSite clone_sites[MAX_RET_CLONES];
    size_t clone_count = 0, clone_site_count = 0, clone_nodes_total = 0;
    if (!snippet_mode && !trace_points && count >= 2) {
        size_t *in_edges = calloc(count, sizeof(*in_edges));
        for (size_t i = 0; i < count; ++i) {
            if (!has_patch[i] && falls_to(list, count, i, f) == 0 && i + 1 < count) ++in_edges[i + 1];
            for (size_t e = evs[i]; e < evs[i + 1]; ++e)
                if (events[e].kind == EV_GOTO && events[e].target < count) ++in_edges[events[e].target];
        }
        for (size_t i = 0; i < count && clone_count < MAX_RET_CLONES; ++i) {
            if (has_patch[i] || is_interp[i]) continue;
            for (size_t e = evs[i]; e < evs[i + 1] && clone_count < MAX_RET_CLONES; ++e) {
                if (events[e].kind != EV_GOTO) continue;
                const size_t t = (size_t)events[e].target;
                if (t >= count || in_edges[t] < 2) continue;
                /* Check if t begins a straight-line 1..MAX_RET_CLONE_LEN block ending in RET,
                 * optionally with at most 1 conditional branch to a verified no_return block. */
                size_t rlen = 0;
                int cond_noret_count = 0;
                for (size_t k = 0; k < MAX_RET_CLONE_LEN && t + k < count; ++k) {
                    const size_t idx = t + k;
                    if (k > 0 && (is_case[idx] || list[idx - 1].off + list[idx - 1].in.length != list[idx].off)) break;
                    if (is_interp[idx] || has_patch[idx] || vld_coal[idx] || vst_coal[idx] || vst_st_opt[idx]) break;
                    const char *sk = text + starts[idx];
                    const size_t lk = (size_t)(starts[idx + 1] - starts[idx]);
                    if (find_word(sk, lk, "api->") || find_word(sk, lk, "L_dispatch")) break;
                    const int mn = list[idx].in.mnemonic;
                    if (mn == M(RET)) {
                        if (find_word(sk, lk, "goto ")) break;
                        rlen = k + 1;
                        break;
                    }
                    if (mn == M(CALL) || mn == M(JMP)) break;
                    if (cc_of(mn) >= 0 && cc_of(mn) < 16) {
                        if (cond_noret_count > 0 || list[idx].in.count < 1 || list[idx].in.op[0].type != OP_IMM)
                            break;
                        const uint64_t ntgt = list[idx].off + (uint64_t)list[idx].in.op[0].disp;
                        if (ntgt < f.start || ntgt >= f.end) break;
                        const Insn *nfound = bsearch(&ntgt, list, count, sizeof(*list), by_offset);
                        if (!nfound || !is_noret_target_block(list, count, (size_t)(nfound - list), f)) break;
                        const char *gpos = find_word(sk, lk, "goto ");
                        if (!gpos || find_word(gpos + 5, lk - (size_t)(gpos - sk) - 5, "goto ")) break;
                        char expected_lbl[32];
                        snprintf(expected_lbl, sizeof(expected_lbl), "goto L_%" PRIx64 ";", ntgt);
                        if (!find_word(sk, lk, expected_lbl)) break;
                        if (falls_to(list, count, idx, f) != 0) break;
                        ++cond_noret_count;
                        continue;
                    }
                    if (find_word(sk, lk, "goto ")) break;
                    if (falls_to(list, count, idx, f) != 0) break;
                }
                if (!rlen) continue;
                const int cid = (int)clone_count;
                clones[clone_count] = (CloneBlock){t, rlen, count + clone_nodes_total};
                clone_sites[clone_site_count++] = (CloneSite){i, list[t].off, cid};
                ++clone_count;
                clone_nodes_total += rlen;
                ++ret_blocks_cloned;
            }
        }
        free(in_edges);
    }
    const size_t total_nodes = count + clone_nodes_total;
    size_t *node_evs = malloc((total_nodes + 1) * sizeof(*node_evs));
    uint8_t *node_falls_next = calloc(total_nodes ? total_nodes : 1, 1);
    for (size_t i = 0; i < count; ++i) {
        node_evs[i] = evs[i];
        node_falls_next[i] = (uint8_t)(has_patch[i] || falls_to(list, count, i, f) == 0);
    }
    /* Re-scan cloned RET block instructions as fresh event nodes and redirect jump sites. */
    for (size_t c = 0; c < clone_count; ++c) {
        const CloneBlock *cb = &clones[c];
        for (size_t k = 0; k < cb->len; ++k) {
            const size_t orig = cb->start + k;
            const size_t node = cb->node_base + k;
            node_evs[node] = event_count;
            const char *seg = text + starts[orig];
            size_t seg_len = (size_t)(starts[orig + 1] - starts[orig]);
            if (k == 0 && seg_len > 2 && seg[0] == 'L' && seg[1] == '_') {
                const char *colon = memchr(seg, ':', seg_len);
                if (colon) {
                    size_t skip = (size_t)(colon - seg) + 1;
                    while (skip < seg_len && seg[skip] == ' ') ++skip;
                    seg += skip;
                    seg_len -= skip;
                }
            }
            int self_xor = 0;
            const int kill = sync_kill_ex(&list[orig].in, 0, 0, &self_xor);
            sync_scan(seg, seg_len, kill, self_xor, NULL, 0);
            for (size_t e = node_evs[node]; e < event_count; ++e) {
                if (events[e].kind != EV_GOTO) continue;
                const Insn *gt = bsearch(&events[e].target, list, count, sizeof(*list), by_offset);
                if (!gt) { fprintf(stderr, "bbrecomp: clone goto L_%" PRIx64 " without its instruction\n", events[e].target); exit(1); }
                events[e].target = (uint64_t)(gt - list);
            }
            node_falls_next[node] = (uint8_t)(k + 1 < cb->len);
        }
    }
    node_evs[total_nodes] = event_count;
    for (size_t s = 0; s < clone_site_count; ++s) {
        const CloneSite *cs = &clone_sites[s];
        const CloneBlock *cb = &clones[cs->clone_id];
        for (size_t e = node_evs[cs->insn_idx]; e < node_evs[cs->insn_idx + 1]; ++e) {
            if (events[e].kind == EV_GOTO && events[e].target == cb->start) {
                events[e].target = cb->node_base;
                break;
            }
        }
    }
    /* Dirty sets at each node's start (the entry clean), to a fixed point; L_dispatch takes
     * its set to every case and to the exit. The set at each SPILL goes in mask[]. */
    uint32_t *mask = calloc(node_evs[total_nodes] + 1, sizeof(*mask));
    uint32_t *dirty_in = calloc(total_nodes + 1, sizeof(*dirty_in)), dispatch = 0;
    for (int changed = 1; changed;) {
        changed = 0;
        for (size_t i = 0; i < total_nodes; ++i) {
            uint32_t dirty = dirty_in[i];
            for (size_t e = node_evs[i]; e < node_evs[i + 1]; ++e) {
                const SyncEvent *v = &events[e];
                if (v->kind == EV_WRITE) dirty |= v->mask;
                else if (v->kind == EV_SPILL) mask[e] = dirty;
                else if (v->kind == EV_SPILL_NOVEC) mask[e] = dirty & ~0xffff0000u;
                else if (v->kind == EV_SPILL_COLD_VEC) mask[e] = dirty & 0xffff0000u;
                else if (v->kind == EV_RELOAD || v->kind == EV_RELOAD_NOCS) dirty = 0;
                else if (v->kind == EV_RELOAD_NOVEC || v->kind == EV_RELOAD_NOVEC_NOCS) dirty &= 0xffff0000u;
                else if (v->kind == EV_DISPATCH) dispatch |= dirty;
                else if (v->kind == EV_GOTO && (dirty_in[v->target] | dirty) != dirty_in[v->target]) {
                    dirty_in[v->target] |= dirty;
                    changed = 1;
                }
            }
            if (node_falls_next[i] && (dirty_in[i + 1] | dirty) != dirty_in[i + 1]) {
                dirty_in[i + 1] |= dirty;
                changed = 1;
            }
        }
        for (size_t i = 0; i < count; ++i)
            if (is_case[i] && (dirty_in[i] | dispatch) != dirty_in[i]) { dirty_in[i] |= dispatch; changed = 1; }
    }
    const uint32_t dirty_out = dispatch | dirty_in[count]; /* L_dispatch's default, past the end */
    const uint32_t end_out = snippet_mode ? dirty_in[count] : dirty_out;
    /* Live sets at each node's start, to a fixed point; the exits read their dirty registers
     * and RSP. The set after each RELOAD goes in mask[]. */
    uint32_t *live_in = calloc(total_nodes + 1, sizeof(*live_in)), live_dispatch = 0;
    live_in[count] = end_out | 1u << RSP;
    for (int changed = 1; changed;) {
        changed = 0;
        uint32_t cases = dirty_out | 1u << RSP;
        for (size_t i = 0; i < count; ++i) cases |= is_case[i] ? live_in[i] : 0;
        if (cases != live_dispatch) { live_dispatch = cases; changed = 1; }
        for (size_t i = total_nodes; i-- > 0;) {
            uint32_t live = node_falls_next[i] ? live_in[i + 1] : 0;
            for (size_t e = node_evs[i + 1]; e-- > node_evs[i];) {
                const SyncEvent *v = &events[e];
                if (v->kind == EV_USE) live |= v->mask;
                else if (v->kind == EV_KILL) live &= ~v->mask;
                else if (v->kind == EV_SPILL || v->kind == EV_SPILL_NOVEC || v->kind == EV_SPILL_COLD_VEC) live |= mask[e];
                else if (v->kind == EV_RELOAD) { mask[e] = live; live = 0; }
                else if (v->kind == EV_RELOAD_IF) mask[e] = live;
                else if (v->kind == EV_RELOAD_NOCS) { mask[e] = live & ~CS_GPR_MASK; live &= CS_GPR_MASK; }
                else if (v->kind == EV_RELOAD_COLD_CS) { mask[e] = live & CS_GPR_MASK; }
                else if (v->kind == EV_RELOAD_NOVEC) { mask[e] = live & ~0xffff0000u; live &= 0xffff0000u; }
                else if (v->kind == EV_RELOAD_NOVEC_NOCS) { mask[e] = live & ~(0xffff0000u | CS_GPR_MASK); live &= (0xffff0000u | CS_GPR_MASK); }
                else if (v->kind == EV_RELOAD_COLD_VEC) { mask[e] = live & 0xffff0000u; }
                else if (v->kind == EV_GOTO) live |= live_in[v->target];
                else if (v->kind == EV_DISPATCH) live |= live_dispatch;
            }
            if ((live_in[i] | live) != live_in[i]) { live_in[i] |= live; changed = 1; }
        }
    }
    uint32_t entry = live_in[0] | 1u << RSP; /* entry_rsp */
    for (size_t e = node_evs[total_nodes]; e < event_count; ++e) entry |= events[e].mask;
    emit("    const RcApi *const api = rc;\n");
    emit("    const uint64_t B = api->image_base;\n");
    if (!snippet_mode && base) emit("    __builtin_assume((B & 4095) == 0);\n");
    emit("    uint64_t r[16];\n");
    if (vused) {
        if (use_v16) {
            emit("    rc_v4u xv[16];\n");
            if (use_xh) emit("    rc_v4u xh[16];\n");
        } else {
            emit("    BbVec xmm[16];\n");
        }
    }
    emit("   ");
    sync_copy(out, entry, 1);
    emit("\n    int fk = FK_CPU, fz = 8, fcf = 0;\n    uint64_t fa = 0, fb = 0, fr = 0, dn = 0, fl = c->flags;\n");
    emit("    const uint64_t entry_rsp = r[RSP];\n");
    emit("    (void)fa; (void)fb; (void)fr; (void)fz; (void)fcf; (void)entry_rsp; (void)dn; (void)fl;\n");
    /* The text with the copies: the masks of the markers in order. */
    size_t markers = 0;
    for (size_t e = 0; e < node_evs[total_nodes]; ++e) {
        const int ek = events[e].kind;
        if (ek == EV_SPILL || ek == EV_SPILL_NOVEC || ek == EV_SPILL_COLD_VEC ||
            ek == EV_RELOAD || ek == EV_RELOAD_IF ||
            ek == EV_RELOAD_COLD_CS || ek == EV_RELOAD_NOCS ||
            ek == EV_RELOAD_NOVEC || ek == EV_RELOAD_NOVEC_NOCS || ek == EV_RELOAD_COLD_VEC) mask[markers++] = mask[e];
    }
    marker_masks = mask;
    marker_next = 0;
    for (size_t i = 0; i < count; ++i) {
        const char *seg = text + starts[i];
        const size_t seg_len = (size_t)(starts[i + 1] - starts[i]);
        char *cloned_buf = NULL;
        for (size_t s = 0; s < clone_site_count; ++s) {
            if (clone_sites[s].insn_idx != i) continue;
            const char *base_s = cloned_buf ? cloned_buf : seg;
            const size_t base_l = cloned_buf ? strlen(cloned_buf) : seg_len;
            char needle[32], repl[32];
            const int nlen = snprintf(needle, sizeof(needle), "goto L_%" PRIx64 ";", clone_sites[s].orig_target);
            const int rlen = snprintf(repl, sizeof(repl), "goto L_clone_%d;", clone_sites[s].clone_id);
            const char *hit = find_word(base_s, base_l, needle);
            if (hit) {
                const size_t off = (size_t)(hit - base_s);
                const size_t new_l = base_l - (size_t)nlen + (size_t)rlen;
                char *nb = malloc(new_l + 1);
                memcpy(nb, base_s, off);
                memcpy(nb + off, repl, (size_t)rlen);
                memcpy(nb + off + (size_t)rlen, base_s + off + (size_t)nlen, base_l - off - (size_t)nlen);
                nb[new_l] = '\0';
                free(cloned_buf);
                cloned_buf = nb;
            }
        }
        const char *cur_seg = cloned_buf ? cloned_buf : seg;
        const size_t cur_len = cloned_buf ? strlen(cloned_buf) : seg_len;
        if (vld_coal[i]) {
            const size_t p = vld_pos[i];
            const char *from = v_is_v16[i] == 2 ? "rc_v32_ld_into(" : v_is_v16[i] ? "rc_v16_ld(" : "rc_vld(";
            const char *to = v_is_v16[i] == 2 ? "rc_v32_ld_plain_into(" : v_is_v16[i] ? "rc_v16_ld_plain(" : "rc_vld_plain(";
            const size_t fl = strlen(from), tl = strlen(to);
            const size_t nlen = cur_len - fl + tl;
            char *buf = malloc(nlen);
            memcpy(buf, cur_seg, p);
            memcpy(buf + p, to, tl);
            memcpy(buf + p + tl, cur_seg + p + fl, cur_len - p - fl);
            sync_scan(buf, nlen, -1, 0, out, drop_flags[i]);
            free(buf);
        } else if (vst_coal[i]) {
            const size_t p = vst_pos[i];
            const char *from = v_is_v16[i] == 2 ? "rc_v32_st(" : v_is_v16[i] ? "rc_v16_st(" : "rc_vst(";
            const char *to = v_is_v16[i] == 2 ? "__atomic_thread_fence(__ATOMIC_ACQ_REL); rc_v32_st_plain("
                           : v_is_v16[i] ? "__atomic_thread_fence(__ATOMIC_ACQ_REL); rc_v16_st_plain("
                                         : "__atomic_thread_fence(__ATOMIC_ACQ_REL); rc_vst_plain(";
            const size_t fl = strlen(from), tl = strlen(to);
            const size_t nlen = cur_len - fl + tl;
            char *buf = malloc(nlen);
            memcpy(buf, cur_seg, p);
            memcpy(buf + p, to, tl);
            memcpy(buf + p + tl, cur_seg + p + fl, cur_len - p - fl);
            sync_scan(buf, nlen, -1, 0, out, drop_flags[i]);
            free(buf);
        } else if (vst_st_opt[i]) {
            const size_t p = vst_pos[i];
            const char *from = v_is_v16[i] == 2 ? "rc_v32_st(" : v_is_v16[i] ? "rc_v16_st(" : "rc_vst(";
            const char *to = v_is_v16[i] == 2 ? "rc_v32_st_st(" : v_is_v16[i] ? "rc_v16_st_st(" : "rc_vst_st(";
            const size_t fl = strlen(from), tl = strlen(to);
            const size_t nlen = cur_len - fl + tl;
            char *buf = malloc(nlen);
            memcpy(buf, cur_seg, p);
            memcpy(buf + p, to, tl);
            memcpy(buf + p + tl, cur_seg + p + fl, cur_len - p - fl);
            sync_scan(buf, nlen, -1, 0, out, drop_flags[i]);
            free(buf);
        } else {
            sync_scan(cur_seg, cur_len, -1, 0, out, drop_flags[i]);
        }
        free(cloned_buf);
    }
    for (size_t c = 0; c < clone_count; ++c) {
        const CloneBlock *cb = &clones[c];
        emit("L_clone_%zu:\n", c);
        for (size_t k = 0; k < cb->len; ++k) {
            const size_t orig = cb->start + k;
            const char *seg = text + starts[orig];
            size_t seg_len = (size_t)(starts[orig + 1] - starts[orig]);
            if (k == 0 && seg_len > 2 && seg[0] == 'L' && seg[1] == '_') {
                const char *colon = memchr(seg, ':', seg_len);
                if (colon) {
                    size_t skip = (size_t)(colon - seg) + 1;
                    while (skip < seg_len && seg[skip] == ' ') ++skip;
                    seg += skip;
                    seg_len -= skip;
                }
            }
            sync_scan(seg, seg_len, -1, 0, out, drop_flags[orig]);
        }
    }
    free(node_falls_next);
    free(node_evs);
    free(vld_coal);
    free(vst_coal);
    free(vst_st_opt);
    free(v_is_v16);
    free(vld_pos);
    free(vst_pos);
    free(drop_flags);
    free(has_patch);
    free(is_interp);
    if (snippet_mode) {
        emit("   ");
        sync_copy(out, end_out, 0);
        emit(" " FLAGS_OUT " c->rip = B + 0x%" PRIx64 "ull; return;\n", f.end);
    }
    emit("    dn = B + 0x%" PRIx64 "ull; /* past the end */\n", f.end);
    emit("L_dispatch:\n    switch (dn - B) {\n");
    for (size_t i = 0; i < target_count; ++i)
        if (!i || targets[i] != targets[i - 1]) emit("    case 0x%" PRIx64 ": goto L_%" PRIx64 ";\n", targets[i], targets[i]);
    emit("    default: break;\n    }\n   ");
    sync_copy(out, dirty_out, 0);
    emit(" " FLAGS_OUT "\n    c->rip = dn;\n");
    emit("    if ((dn - B >= 0x%" PRIx64 "ull && dn - B < 0x%" PRIx64 "ull) || r[RSP] != entry_rsp) api->bail(c, entry_rsp); /* the translator */\n", f.start, f.end);
    emit("    else api->tail(c); /* out of the function, the stack as at its entry: a tail call */\n}\n");
    if (trace_points) emit("#undef RC_VOUT\n");
    free(tsp);
    free(active_patches);
    free(live_in);
    free(dirty_in);
    free(mask);
    free(is_case);
    free(evs);
    free(text);
    free(starts);
    free(targets);
    free(list);
}

/* --snippets ENCODINGS OUT.c: each instruction (hex bytes per line) at CODE_AT, alone; the ones
 * translated natively get a function s_<line number>, in a table (offset: the line number). */
#define SNIPPET_AT UINT64_C(0x30000000000)
static int snippets(const char *encodings, const char *path) {
    uint8_t *code = mmap((void *)SNIPPET_AT, 0x4000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
    if (code == MAP_FAILED) { perror("mmap"); return 1; }
    base = SNIPPET_AT;
    bbcpu_add_guest_code(SNIPPET_AT, 0x4000);
    static BbCpu warm;
    bbcpu_run(&warm, 0);
    snippet_mode = 1;
    FILE *in = fopen(encodings, "r");
    out = fopen(path, "w+"); /* generate reads each function back */
    if (!in || !out) { perror(encodings); return 1; }
    emit("/* Written by tools/recomp/bbrecomp.c --snippets (tests/fuzz_recomp.c). */\n");
    emit("#include \"recomp/rc.h\"\n\nstatic const RcApi *rc;\n");
    char line[128];
    uint64_t stats[3] = {0, 0, 0}, number = 0;
    uint64_t *lines = NULL;
    size_t count = 0, capacity = 0;
    while (fgets(line, sizeof(line), in)) {
        ++number;
        uint8_t bytes[16];
        int len = 0;
        for (const char *p = line; p[0] && p[1] && p[0] != '\n' && len < 15; p += 2) {
            unsigned v;
            if (sscanf(p, "%2x", &v) != 1) break;
            bytes[len++] = (uint8_t)v;
        }
        if (!len) continue;
        memset(code, 0x90, 64);
        memcpy(code, bytes, (size_t)len);
        bbcpu_invalidate(SNIPPET_AT, 64);
        const BbBlock *block = bbcpu_block(SNIPPET_AT);
        if (!block->count || block->insn[0].length != len || block->insn[0].branch) continue;
        /* Natively translated only: a fallback is the interpreter itself. */
        const long mark = ftell(out);
        const uint64_t before = stats[0];
        snippet_line = number;
        generate((Function){0, (uint64_t)len}, stats);
        if (stats[0] == before) { fseek(out, mark, SEEK_SET); continue; }
        if (count == capacity) { capacity = capacity ? capacity * 2 : 4096; lines = realloc(lines, capacity * 8); }
        lines[count++] = number;
    }
    emit("\nstatic const RcFunction table[] = {\n");
    for (size_t i = 0; i < count; ++i) emit("    {%" PRIu64 ", 0, 0, s_%" PRIx64 "},\n", lines[i], lines[i]);
    emit("};\n\nconst RcFunction *bb_recomp_init(const RcApi *api, size_t *count) {\n");
    emit("    rc = api;\n    *count = sizeof(table) / sizeof(table[0]);\n    return table;\n}\n");
    close_output();
    printf("%zu instructions translated natively (of %" PRIu64 " lines)\n", count, number);
    return 0;
}

int main(int argc, char **argv) {
    {
        const char *v16_env = getenv("BB_RECOMP_V16");
        v16_enabled = !(v16_env && v16_env[0] == '0');
    }
    if (argc == 4 && !strcmp(argv[1], "--snippets")) return snippets(argv[2], argv[3]);
    if (argc < 5) {
        fprintf(stderr, "usage: %s ELF FUNCTIONS_TSV OUT.c OFFSET...\n", argv[0]);
        return 2;
    }
    map_image(argv[1]);
    static BbCpu warm;
    bbcpu_run(&warm, 0); /* the interpreter's tables */
    trace_points = getenv("BB_RECOMP_TRACE") && getenv("BB_RECOMP_TRACE")[0] == '1';
    {
        const char *tso_env = getenv("BB_RECOMP_TSO");
        if (!tso_env || !*tso_env || !strcmp(tso_env, "strict") || !strcmp(tso_env, "all") || !strcmp(tso_env, "0")) {
            tso_stack = 0;
            tso_sync = 0;
        } else if (!strcmp(tso_env, "stack")) {
            tso_stack = 1;
            tso_sync = 0;
        } else if (!strcmp(tso_env, "sync")) {
            tso_stack = 1;
            tso_sync = 1;
        } else {
            fprintf(stderr, "bbrecomp: unknown BB_RECOMP_TSO='%s' (expected strict, all, 0, stack, or sync)\n", tso_env);
            return 2;
        }
    }
    {
        const char *di_env = getenv("BB_RECOMP_DIRECT_IMPORTS");
        direct_imports = !(di_env && di_env[0] == '0');
    }
    {
        const char *df_env = getenv("BB_RECOMP_DEAD_FLAGS");
        dead_flags_enabled = !(df_env && df_env[0] == '0');
    }
    {
        const char *sb_env = getenv("BB_RECOMP_TSO_SPILL_BAND");
        tso_spill_band_enabled = !(sb_env && sb_env[0] == '0');
    }
    if (getenv("BB_RECOMP_ANNOTATIONS") && *getenv("BB_RECOMP_ANNOTATIONS")) load_annotations(getenv("BB_RECOMP_ANNOTATIONS"));
    if (getenv("BB_RECOMP_LIVE_SITES") && *getenv("BB_RECOMP_LIVE_SITES")) load_live_sites(getenv("BB_RECOMP_LIVE_SITES"));
    /* OFFSET... or @LIST (one offset a line). */
    size_t capacity = (size_t)argc;
    functions = calloc(capacity, sizeof(*functions));
    for (int i = 4; i < argc; ++i) {
        FILE *list = argv[i][0] == '@' ? fopen(argv[i] + 1, "r") : NULL;
        if (argv[i][0] == '@' && !list) { perror(argv[i] + 1); return 1; }
        char line[64];
        while (list ? fgets(line, sizeof(line), list) != NULL : (snprintf(line, sizeof(line), "%s", argv[i]), 1)) {
            const uint64_t offset = strtoull(line, NULL, 0);
            if (offset || !list) {
                const uint64_t size = size_of(argv[2], offset);
                if (!size) { fprintf(stderr, "%#" PRIx64 ": not in %s\n", offset, argv[2]); return 1; }
                if (function_count == capacity) { capacity *= 2; functions = realloc(functions, capacity * sizeof(*functions)); }
                functions[function_count++] = (Function){offset, size};
            }
            if (!list) break;
        }
        if (list) fclose(list);
    }
    /* Functions that call setjmp stay with the translator: the setjmp's return address would be
     * the runtime's (rc->call), and a longjmp cannot come back into a C function that went on.
     * From calls.tsv and imports.tsv next to FUNCTIONS_TSV (tools/recomp/scan.c, imports.py). */
    {
        char dir[1024];
        snprintf(dir, sizeof(dir), "%s", argv[2]);
        char *slash = strrchr(dir, '/');
        if (slash) slash[1] = 0; else dir[0] = 0;
        char path[1100], line[512];
        snprintf(path, sizeof(path), "%simports.tsv", dir);
        uint64_t jumps[8];
        int jump_count = 0;
        FILE *f = fopen(path, "r");
        while (f && fgets(line, sizeof(line), f)) {
            char name[256];
            unsigned long long stub;
            if (sscanf(line, "%llx\t%255s", &stub, name) == 2) {
                imports = realloc(imports, (import_count + 1) * sizeof(*imports));
                imports[import_count].stub = stub;
                snprintf(imports[import_count].name, sizeof(imports[import_count].name), "%s", name);
                ++import_count; /* imports.tsv is sorted */
            }
            if (sscanf(line, "%llx\t%255s", &stub, name) == 2 &&
                (!strcmp(name, "setjmp") || !strcmp(name, "_setjmp") || !strcmp(name, "sigsetjmp")) && jump_count < 8)
                jumps[jump_count++] = stub;
        }
        if (f) fclose(f);
        else fprintf(stderr, "%s: none (functions that call setjmp are not known)\n", path);
        snprintf(path, sizeof(path), "%scalls.tsv", dir);
        f = jump_count ? fopen(path, "r") : NULL;
        size_t skipped = 0;
        while (f && fgets(line, sizeof(line), f)) {
            unsigned long long caller, callee;
            if (sscanf(line, "%llx\t%llx", &caller, &callee) != 2) continue;
            for (int j = 0; j < jump_count; ++j) {
                if (callee != jumps[j]) continue;
                for (size_t i = 0; i < function_count; ++i)
                    if (functions[i].offset == caller) { functions[i] = functions[--function_count]; ++skipped; break; }
            }
        }
        if (f) fclose(f);
        if (skipped) printf("%zu functions call setjmp: left to the translator\n", skipped);
        /* Import stubs (a jump through a slot the loader fills) stay too: recompiled, the jump is a
         * tail call through the runtime, which puts its own return address on the stack, and
         * setjmp saved that one. They gain nothing in C. */
        size_t stubs = 0;
        for (size_t i = 0; i < function_count;) {
            if (import_name(functions[i].offset)) { functions[i] = functions[--function_count]; ++stubs; }
            else ++i;
        }
        if (stubs) printf("%zu import stubs: left to the translator\n", stubs);
    }
    /* By offset, once each. */
    qsort(functions, function_count, sizeof(*functions), by_offset); /* offset first in Function */
    size_t unique = 0;
    for (size_t i = 0; i < function_count; ++i)
        if (!unique || functions[i].offset != functions[unique - 1].offset) functions[unique++] = functions[i];
    function_count = unique;
    recompiled = malloc(function_count * sizeof(*recompiled));
    for (size_t i = 0; i < function_count; ++i) recompiled[i] = functions[i].offset;
    /* Interprocedural pre-pass (single decode per function):
     * 1) Verified callee-saved GPR preservation ({rbx, rbp, r12..r15, rsp}) across direct fn(c)
     *    calls via greatest fixed point elimination over the verified call graph.
     * 2) Bottom-up 3-round 6-bit param_noescape[fn] summaries over verified non-patched decoded
     *    functions (plus known-pure direct import allowlist) for BB_RECOMP_TSO=stack. */
    if (!snippet_mode && !trace_points && function_count) {
        cs_verified = calloc(function_count, 1);
        no_vec_verified = calloc(function_count, 1);
        param_noescape = calloc(function_count, 1);
        callee_max_stack_arg_bytes = malloc(function_count * sizeof(*callee_max_stack_arg_bytes));
        for (size_t fi = 0; fi < function_count; ++fi) callee_max_stack_arg_bytes[fi] = UINT32_MAX;
        size_t *sa_edge_start = calloc(function_count, sizeof(*sa_edge_start));
        size_t *sa_edge_end = calloc(function_count, sizeof(*sa_edge_end));
        size_t *sa_edges = NULL;
        size_t sa_edge_count = 0, sa_edge_cap = 0;
        size_t *cs_edge_start = calloc(function_count, sizeof(*cs_edge_start));
        size_t *cs_edge_end = calloc(function_count, sizeof(*cs_edge_end));
        size_t *cs_edges = NULL;
        size_t cs_edge_count = 0, cs_edge_cap = 0;
        size_t *nv_edge_start = calloc(function_count, sizeof(*nv_edge_start));
        size_t *nv_edge_end = calloc(function_count, sizeof(*nv_edge_end));
        size_t *nv_edges = NULL;
        size_t nv_edge_count = 0, nv_edge_cap = 0;
        FILE *nv_null_out = fopen("/dev/null", "wb");
        typedef struct {
            size_t fn_idx;
            Insn *list;
            size_t count;
            uint8_t *noret;
            uint8_t *in_tail_arr;
            uint64_t *jt_targets;
            size_t jt_target_count;
            int all_jt_bounds_verified;
            int fp_candidate;
            uint64_t callee_saved_bytes;
            size_t pro_push_end;
            int frame_depth_ok;
            uint64_t frame_bottom;
            uint64_t frame_depth;
            int saw_and_align;
            int is_leaf;
        } NeCand;
        NeCand *ne_cands = NULL;
        size_t ne_cand_count = 0, ne_cand_cap = 0;
        static const int ne_arg_regs[6] = { RDI, RSI, RDX, RCX, R8, R9 };
        for (size_t fi = 0; fi < function_count; ++fi) {
            const Function fn = functions[fi];
            const Range f = {fn.offset, fn.offset + fn.size};
            int has_ov_patch = 0;
            for (size_t p = 0; p < live_patch_count; ++p) {
                if (live_patches[p].offset < f.end && live_patches[p].offset + live_patches[p].size > f.start) {
                    has_ov_patch = 1;
                    break;
                }
            }
            if (has_ov_patch) continue;
            size_t count = 0;
            Insn *list = decode(fn, &count);
            if (!count) { free(list); continue; }
            /* Build sorted branch-target list for prologue/epilogue verification. */
            uint64_t *targets = malloc((count + 1 + table_target_count) * sizeof(*targets));
            size_t target_count = 0;
            targets[target_count++] = f.start;
            for (size_t i = 0; i < table_target_count; ++i) targets[target_count++] = table_targets[i];
            for (size_t i = 0; i < count; ++i) {
                const BbInsn *in = &list[i].in;
                const int cc = cc_of(in->mnemonic);
                if (((cc >= 0 && cc < 16) || in->mnemonic == M(JMP)) && in->op[0].type == OP_IMM) {
                    const uint64_t t = list[i].off + (uint64_t)in->op[0].disp;
                    if (t >= f.start && t < f.end) targets[target_count++] = t;
                }
            }
            qsort(targets, target_count, sizeof(*targets), by_offset);
            uint8_t *noret = calloc(count, 1);
            for (size_t i = 0; i < count; ++i)
                if (no_return(list[i].off, &list[i].in)) noret[i] = 1;

            /* ---- Interprocedural incoming stack-argument byte bound (local + tail edges) ---- */
            if (tso_stack) {
                const int jt_ok_sa = all_jt_bounds_verified && table_target_count > 0;
                uint32_t local_sa = tso_local_max_stack_arg_bytes(
                    list, count, targets, target_count, computed_jump, f.start, f.end,
                    0, 0, jt_ok_sa ? table_targets : NULL, jt_ok_sa ? table_target_count : 0,
                    all_jt_bounds_verified);
                sa_edge_start[fi] = sa_edge_count;
                if (local_sa != UINT32_MAX) {
                    for (size_t i = 0; i < count; ++i) {
                        const BbInsn *in = &list[i].in;
                        if (!tso_is_out_of_func_jmp(list[i].off, in, f.start, f.end)) continue;
                        const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                        const char *iname = import_name(tgt);
                        if (iname) {
                            if (direct_import_kind(iname) == DI_NONE) {
                                local_sa = UINT32_MAX;
                                break;
                            }
                            continue;
                        }
                        const uint64_t *found = bsearch(&tgt, recompiled, function_count, sizeof(*recompiled), by_offset);
                        if (!found) {
                            local_sa = UINT32_MAX;
                            break;
                        }
                        if (sa_edge_count == sa_edge_cap) {
                            sa_edge_cap = sa_edge_cap ? sa_edge_cap * 2 : 4096;
                            sa_edges = realloc(sa_edges, sa_edge_cap * sizeof(*sa_edges));
                        }
                        sa_edges[sa_edge_count++] = (size_t)(found - recompiled);
                    }
                }
                callee_max_stack_arg_bytes[fi] = local_sa;
                if (local_sa != UINT32_MAX) sa_edge_end[fi] = sa_edge_count;
                else sa_edge_end[fi] = sa_edge_start[fi];
            }

            /* ---- Callee-saved GPR preservation local check ---- */
            if (!computed_jump) {
                int fp_cand = count >= 2 &&
                              list[0].in.mnemonic == M(PUSH) && list[0].in.count >= 1 &&
                              tso_is_reg(&list[0].in.op[0], RBP) && list[0].in.op[0].size == 8 &&
                              list[1].in.mnemonic == M(MOV) && list[1].in.count >= 2 &&
                              tso_is_reg(&list[1].in.op[0], RBP) && tso_is_reg(&list[1].in.op[1], RSP) &&
                              list[1].in.op[0].size == 8 && list[1].in.op[1].size == 8 &&
                              !tso_has_target(targets, target_count, list[1].off);
                int saved_regs[8];
                size_t nsaved = 0, pro_push_end = 0, pro_end = 0;
                uint32_t saved_mask = 0;
                uint64_t cs_bytes = 0, pro_depth = 0;
                int saw_and_align = 0;
                int pro_ok = 1;
                size_t pi = 0;
                if (fp_cand) {
                    saved_regs[nsaved++] = RBP;
                    saved_mask |= 1u << RBP;
                    pro_push_end = 2;
                    pro_end = 2;
                    pi = 2;
                }
                for (; pi < count; ++pi) {
                    if (pi > 0 && list[pi - 1].off + list[pi - 1].in.length != list[pi].off) break;
                    if (pi > 0 && tso_has_target(targets, target_count, list[pi].off)) break;
                    const BbInsn *in = &list[pi].in;
                    if (in->mnemonic == M(NOP)) { pro_push_end = pi + 1; pro_end = pi + 1; continue; }
                    if (in->mnemonic == M(PUSH) && in->count >= 1 && tso_is_gpr64(&in->op[0])) {
                        const int reg = in->op[0].reg;
                        if (!(CS_GPR_MASK & (1u << reg)) || reg == RSP || (saved_mask & (1u << reg)) || nsaved >= 8) {
                            pro_ok = 0;
                            break;
                        }
                        saved_regs[nsaved++] = reg;
                        saved_mask |= 1u << reg;
                        cs_bytes += 8;
                        pro_push_end = pi + 1;
                        pro_end = pi + 1;
                        continue;
                    }
                    break;
                }
                if (pro_ok) {
                    for (size_t i = pro_push_end; i < count; ++i) {
                        if (i > 0 && list[i - 1].off + list[i - 1].in.length != list[i].off) break;
                        if (i > 0 && tso_has_target(targets, target_count, list[i].off)) break;
                        const BbInsn *in = &list[i].in;
                        if (in->mnemonic == M(NOP)) { pro_end = i + 1; continue; }
                        if (fp_cand && !saw_and_align && in->mnemonic == M(AND) && in->count >= 2 &&
                            tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
                            in->op[1].type == OP_IMM && in->op[1].disp <= -16 && in->op[1].disp >= -4096 &&
                            ((uint64_t)(-in->op[1].disp) & ((uint64_t)(-in->op[1].disp) - 1)) == 0) {
                            saw_and_align = 1;
                            pro_end = i + 1;
                            continue;
                        }
                        if (in->mnemonic == M(SUB) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
                            in->op[0].size == 8 && in->op[1].type == OP_IMM && in->op[1].disp > 0 &&
                            in->op[1].disp <= 0x100000) {
                            pro_depth = (uint64_t)in->op[1].disp;
                            pro_end = i + 1;
                            break;
                        }
                        break;
                    }
                }
                if (pro_ok) {
                    uint8_t *in_epi = calloc(count, 1);
                    int local_ok = 1;
                    cs_edge_start[fi] = cs_edge_count;
                    for (size_t i = 0; i < count && local_ok; ++i) {
                        const BbInsn *in = &list[i].in;
                        const int mn = in->mnemonic;
                        const int is_out_jmp = tso_is_out_of_func_jmp(list[i].off, in, f.start, f.end);
                        if (mn == M(RET) || is_out_jmp) {
                            if (mn == M(RET) && in->count > 0 && in->op[0].type == OP_IMM && in->op[0].disp != 0) {
                                local_ok = 0;
                                break;
                            }
                            if (is_out_jmp) {
                                const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                                const uint64_t *found = bsearch(&tgt, recompiled, function_count, sizeof(*recompiled), by_offset);
                                if (!found) { local_ok = 0; break; }
                                if (cs_edge_count == cs_edge_cap) {
                                    cs_edge_cap = cs_edge_cap ? cs_edge_cap * 2 : 4096;
                                    cs_edges = realloc(cs_edges, cs_edge_cap * sizeof(*cs_edges));
                                }
                                cs_edges[cs_edge_count++] = (size_t)(found - recompiled);
                            }
                            /* Verify exact reverse-order pop sequence and rsp restoration before exit. */
                            size_t cur = i;
                            size_t matched = 0;
                            int used_leave = 0;
                            while (matched < nsaved && cur > 0) {
                                --cur;
                                if (list[cur].off + list[cur].in.length != list[cur + 1].off) { local_ok = 0; break; }
                                if (tso_has_target(targets, target_count, list[cur + 1].off)) { local_ok = 0; break; }
                                const BbInsn *pk = &list[cur].in;
                                if (pk->mnemonic == M(NOP)) { in_epi[cur] = 1; continue; }
                                if (pk->mnemonic == M(LEAVE) && fp_cand && matched == 0 && nsaved == 1 &&
                                    saved_regs[0] == RBP) {
                                    in_epi[cur] = 1;
                                    used_leave = 1;
                                    matched = 1;
                                    break;
                                }
                                if (pk->mnemonic == M(POP) && pk->count >= 1 && tso_is_gpr64(&pk->op[0]) &&
                                    pk->op[0].reg == saved_regs[matched]) {
                                    in_epi[cur] = 1;
                                    ++matched;
                                    continue;
                                }
                                local_ok = 0;
                                break;
                            }
                            if (!local_ok || matched != nsaved) { local_ok = 0; break; }
                            if (!used_leave && (pro_depth > 0 || saw_and_align)) {
                                int rsp_restored = 0;
                                while (cur > 0) {
                                    --cur;
                                    if (list[cur].off + list[cur].in.length != list[cur + 1].off) break;
                                    if (tso_has_target(targets, target_count, list[cur + 1].off)) break;
                                    const BbInsn *pk = &list[cur].in;
                                    if (pk->mnemonic == M(NOP)) { in_epi[cur] = 1; continue; }
                                    if (!saw_and_align && pro_depth > 0 && pk->mnemonic == M(ADD) &&
                                        pk->count >= 2 && tso_is_reg(&pk->op[0], RSP) && pk->op[0].size == 8 &&
                                        pk->op[1].type == OP_IMM && (uint64_t)pk->op[1].disp == pro_depth) {
                                        in_epi[cur] = 1;
                                        rsp_restored = 1;
                                        break;
                                    }
                                    if (fp_cand && pk->mnemonic == M(MOV) && pk->count >= 2 &&
                                        tso_is_reg(&pk->op[0], RSP) && tso_is_reg(&pk->op[1], RBP) &&
                                        pk->op[0].size == 8 && pk->op[1].size == 8 && cs_bytes == 0) {
                                        in_epi[cur] = 1;
                                        rsp_restored = 1;
                                        break;
                                    }
                                    if (fp_cand && tso_is_lea_rsp_rbp_cs(pk, cs_bytes)) {
                                        in_epi[cur] = 1;
                                        rsp_restored = 1;
                                        break;
                                    }
                                    break;
                                }
                                if (!rsp_restored) { local_ok = 0; break; }
                            }
                        }
                    }
                    for (size_t i = 0; i < count && local_ok; ++i) {
                        const BbInsn *in = &list[i].in;
                        const int mn = in->mnemonic;
                        if (tso_is_dangerous_insn(in) || mn == M(INVALID) || mn == M(CPUID) ||
                            mn == M(SYSCALL) || mn == M(INT) || mn == M(INT3) ||
                            mn == M(PUSHF) || mn == M(PUSHFD) || mn == M(PUSHFQ) ||
                            mn == M(POPF) || mn == M(POPFD) || mn == M(POPFQ) ||
                            mn == M(IRET) || mn == M(IRETD) || mn == M(IRETQ)) {
                            local_ok = 0;
                            break;
                        }
                        if (mn == M(UD2) || mn == M(HLT) || mn == M(RET) ||
                            tso_is_out_of_func_jmp(list[i].off, in, f.start, f.end))
                            continue;
                        if (mn == M(CALL)) {
                            if (noret[i]) continue;
                            if (in->count < 1 || in->op[0].type != OP_IMM) { local_ok = 0; break; }
                            const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                            if (direct_import_kind(import_name(tgt)) != DI_NONE) continue;
                            const uint64_t *found = bsearch(&tgt, recompiled, function_count, sizeof(*recompiled), by_offset);
                            if (!found) { local_ok = 0; break; }
                            if (cs_edge_count == cs_edge_cap) {
                                cs_edge_cap = cs_edge_cap ? cs_edge_cap * 2 : 4096;
                                cs_edges = realloc(cs_edges, cs_edge_cap * sizeof(*cs_edges));
                            }
                            cs_edges[cs_edge_count++] = (size_t)(found - recompiled);
                            continue;
                        }
                        if (i < pro_end || in_epi[i]) continue;
                        if (mn == M(PUSH) || mn == M(POP) || mn == M(LEAVE)) { local_ok = 0; break; }
                        if (mn == M(CMP) || mn == M(TEST) || mn == M(BT) || mn == M(NOP) ||
                            mn == M(ENDBR64) || mn == M(PAUSE))
                            continue;
                        const uint32_t unsaved_cs = (uint32_t)CS_GPR_MASK & ~saved_mask;
                        if (mn == M(XCHG) || mn == M(XADD)) {
                            for (int k = 0; k < in->count && k < 2; ++k) {
                                if (gpr(&in->op[k]) && (unsaved_cs & (1u << in->op[k].reg))) {
                                    local_ok = 0;
                                    break;
                                }
                                if (gpr(&in->op[k]) && fp_cand && in->op[k].reg == RBP) {
                                    local_ok = 0;
                                    break;
                                }
                            }
                            continue;
                        }
                        if (mn == M(MULX)) {
                            for (int k = 0; k < in->count && k < 2; ++k) {
                                if (gpr(&in->op[k]) && (unsaved_cs & (1u << in->op[k].reg))) {
                                    local_ok = 0;
                                    break;
                                }
                                if (gpr(&in->op[k]) && fp_cand && in->op[k].reg == RBP) {
                                    local_ok = 0;
                                    break;
                                }
                            }
                            continue;
                        }
                        if (in->count >= 1 && gpr(&in->op[0]) && (unsaved_cs & (1u << in->op[0].reg))) {
                            local_ok = 0;
                            break;
                        }
                        if (in->count >= 1 && gpr(&in->op[0]) && in->op[0].reg == RBP && fp_cand) {
                            local_ok = 0;
                            break;
                        }
                    }
                    free(in_epi);
                    cs_edge_end[fi] = cs_edge_count;
                    if (local_ok) cs_verified[fi] = 1;
                    else cs_edge_end[fi] = cs_edge_start[fi];
                }
            }

            /* ---- Vector-untouched (no_vec_verified) local check ---- */
            if (!computed_jump && !has_ov_patch) {
                int nv_ok = nv_null_out != NULL;
                nv_edge_start[fi] = nv_edge_count;
                for (size_t i = 0; i < count && nv_ok; ++i) {
                    const BbInsn *in = &list[i].in;
                    const int mn = in->mnemonic;
                    if (tso_is_hard_dangerous_insn(in) || is_vec_insn_for_novec(in)) {
                        nv_ok = 0;
                        break;
                    }
                    if (mn == M(JMP) && in->count >= 1 && in->op[0].type != OP_IMM) {
                        nv_ok = 0;
                        break;
                    }
                    if (tso_is_out_of_func_jmp(list[i].off, in, f.start, f.end)) {
                        const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                        const char *iname = direct_imports ? import_name(tgt) : NULL;
                        if (iname && stub_got_offset(tgt) &&
                            is_nonvec_direct_import(direct_import_kind(iname)))
                            continue;
                        const uint64_t *found = bsearch(&tgt, recompiled, function_count, sizeof(*recompiled), by_offset);
                        if (!found) { nv_ok = 0; break; }
                        if (nv_edge_count == nv_edge_cap) {
                            nv_edge_cap = nv_edge_cap ? nv_edge_cap * 2 : 4096;
                            nv_edges = realloc(nv_edges, nv_edge_cap * sizeof(*nv_edges));
                        }
                        nv_edges[nv_edge_count++] = (size_t)(found - recompiled);
                        continue;
                    }
                    if (mn == M(CALL)) {
                        if (noret[i]) continue;
                        if (in->count < 1 || in->op[0].type != OP_IMM) { nv_ok = 0; break; }
                        const uint64_t tgt = list[i].off + (uint64_t)in->op[0].disp;
                        const char *iname = direct_imports ? import_name(tgt) : NULL;
                        if (iname && stub_got_offset(tgt) &&
                            is_nonvec_direct_import(direct_import_kind(iname)))
                            continue;
                        const uint64_t *found = bsearch(&tgt, recompiled, function_count, sizeof(*recompiled), by_offset);
                        if (!found) { nv_ok = 0; break; }
                        if (nv_edge_count == nv_edge_cap) {
                            nv_edge_cap = nv_edge_cap ? nv_edge_cap * 2 : 4096;
                            nv_edges = realloc(nv_edges, nv_edge_cap * sizeof(*nv_edges));
                        }
                        nv_edges[nv_edge_count++] = (size_t)(found - recompiled);
                    }
                }
                if (nv_ok) {
                    FILE *saved_out = out;
                    const TsoMemStats saved_tso = tso_mem;
                    const uint64_t saved_cs_calls = cs_calls_preserved;
                    const uint64_t saved_nv_calls = no_vec_calls_preserved;
                    const uint64_t saved_redir = pending_redir_site;
                    const int saved_ord = func_ordered;
                    const TsoStackInfo saved_stack = func_tso_stack;
                    const int saved_cs_priv = current_cs_priv;
                    const uint16_t saved_ro = ro_base_mask;
                    const uint16_t saved_gp = guard_ptr_mask;
                    const uint32_t saved_vused = vused;
                    const int saved_v16 = use_v16, saved_xh = use_xh;
                    uint64_t dummy_stats[3] = {0, 0, 0};
                    out = nv_null_out;
                    func_ordered = 1;
                    func_tso_stack = (TsoStackInfo){0};
                    current_cs_priv = 0;
                    ro_base_mask = 0;
                    guard_ptr_mask = 0;
                    vused = 0;
                    use_v16 = 0;
                    use_xh = 0;
                    for (size_t i = 0; i < count; ++i) {
                        if (!translate(f, list[i].off, &list[i].in, dummy_stats)) {
                            nv_ok = 0;
                            break;
                        }
                    }
                    out = saved_out;
                    tso_mem = saved_tso;
                    cs_calls_preserved = saved_cs_calls;
                    no_vec_calls_preserved = saved_nv_calls;
                    pending_redir_site = saved_redir;
                    func_ordered = saved_ord;
                    func_tso_stack = saved_stack;
                    current_cs_priv = saved_cs_priv;
                    ro_base_mask = saved_ro;
                    guard_ptr_mask = saved_gp;
                    vused = saved_vused;
                    use_v16 = saved_v16;
                    use_xh = saved_xh;
                }
                nv_edge_end[fi] = nv_edge_count;
                if (nv_ok) no_vec_verified[fi] = 1;
                else nv_edge_end[fi] = nv_edge_start[fi];
            }

            /* ---- Collect candidate for interprocedural param_noescape ---- */
            if (!computed_jump && count <= 16384) {
                const int jt_ok_cand = all_jt_bounds_verified && table_target_count > 0;
                int has_bad = 0;
                for (size_t i = 0; i < count; ++i) {
                    const BbInsn *in = &list[i].in;
                    if (tso_is_hard_dangerous_insn(in)) {
                        has_bad = 1;
                        break;
                    }
                    if (in->mnemonic == M(JMP) && in->count >= 1 && in->op[0].type != OP_IMM) {
                        if (!jt_ok_cand &&
                            !bbrecomp_is_verified_ind_tail(list, count, i, targets, target_count)) {
                            has_bad = 1;
                            break;
                        }
                    }
                }
                if (!has_bad) {
                    int fp_cand = count >= 2 &&
                                  list[0].in.mnemonic == M(PUSH) && list[0].in.count >= 1 &&
                                  tso_is_reg(&list[0].in.op[0], RBP) && list[0].in.op[0].size == 8 &&
                                  list[1].in.mnemonic == M(MOV) && list[1].in.count >= 2 &&
                                  tso_is_reg(&list[1].in.op[0], RBP) && tso_is_reg(&list[1].in.op[1], RSP) &&
                                  list[1].in.op[0].size == 8 && list[1].in.op[1].size == 8 &&
                                  !tso_has_target(targets, target_count, list[1].off);
                    size_t pro_push_end = fp_cand ? 2 : 0;
                    uint64_t cs_bytes = 0;
                    for (size_t pi = pro_push_end; pi < count; ++pi) {
                        if (pi > 0 && list[pi - 1].off + list[pi - 1].in.length != list[pi].off) break;
                        if (pi > 0 && tso_has_target(targets, target_count, list[pi].off)) break;
                        const BbInsn *in = &list[pi].in;
                        if (in->mnemonic == M(NOP)) { pro_push_end = pi + 1; continue; }
                        if (in->mnemonic == M(PUSH) && in->count >= 1 && tso_is_gpr64(&in->op[0]) &&
                            in->op[0].reg != RSP) {
                            cs_bytes += 8;
                            pro_push_end = pi + 1;
                            continue;
                        }
                        break;
                    }
                    size_t pro_end_ne = 0;
                    uint64_t pro_depth_ne = 0;
                    int saw_and_ne = 0;
                    for (size_t pi = 0; pi < count; ++pi) {
                        if (pi > 0 && list[pi - 1].off + list[pi - 1].in.length != list[pi].off) break;
                        if (pi > 0 && tso_has_target(targets, target_count, list[pi].off)) break;
                        const BbInsn *in = &list[pi].in;
                        const int mn = in->mnemonic;
                        if (mn == M(NOP)) { pro_end_ne = pi + 1; continue; }
                        if (!saw_and_ne && mn == M(PUSH) && in->count >= 1 && in->op[0].size != 2 &&
                            !tso_is_mem_base_or_index(&in->op[0], RSP)) {
                            pro_depth_ne += 8; pro_end_ne = pi + 1; continue;
                        }
                        if (fp_cand && pi == 1 && mn == M(MOV) && in->count >= 2 &&
                            tso_is_reg(&in->op[0], RBP) && tso_is_reg(&in->op[1], RSP) &&
                            in->op[0].size == 8 && in->op[1].size == 8) {
                            pro_end_ne = pi + 1; continue;
                        }
                        if (fp_cand && !saw_and_ne && mn == M(AND) && in->count >= 2 &&
                            tso_is_reg(&in->op[0], RSP) && in->op[0].size == 8 &&
                            in->op[1].type == OP_IMM && in->op[1].disp <= -16 && in->op[1].disp >= -4096 &&
                            ((uint64_t)(-in->op[1].disp) & ((uint64_t)(-in->op[1].disp) - 1)) == 0) {
                            saw_and_ne = 1; pro_depth_ne = 0; pro_end_ne = pi + 1; continue;
                        }
                        if (mn == M(SUB) && in->count >= 2 && tso_is_reg(&in->op[0], RSP) &&
                            in->op[0].size == 8 && in->op[1].type == OP_IMM && in->op[1].disp > 0 &&
                            in->op[1].disp <= 0x100000) {
                            pro_depth_ne += (uint64_t)in->op[1].disp; pro_end_ne = pi + 1; break;
                        }
                        break;
                    }
                    int fdepth_ok_ne = (pro_depth_ne > 0);
                    int has_any_call_ne = 0, has_body_rsp_mod_ne = 0, has_bad_tail_ne = 0;
                    int has_ind_jmp_ne = 0, has_dangerous_ne = 0;
                    uint8_t *in_tail_ne = calloc(count, 1);
                    for (size_t i = 0; i < count; ++i) {
                        const BbInsn *in_i = &list[i].in;
                        const int td = tso_is_epilogue_tail_cs(list, count, i, NULL, 0,
                                                               targets, target_count, f.start, f.end,
                                                               fp_cand, cs_bytes);
                        const int ti = td || tso_is_epilogue_indirect_tail_at(list, count, i, targets, target_count);
                        in_tail_ne[i] = (uint8_t)ti;
                        if (in_i->mnemonic == M(CALL)) has_any_call_ne = 1;
                        if (tso_is_dangerous_insn(in_i)) has_dangerous_ne = 1;
                        if (in_i->mnemonic == M(JMP) && in_i->count >= 1 && in_i->op[0].type != OP_IMM)
                            has_ind_jmp_ne = 1;
                        if (tso_is_out_of_func_jmp(list[i].off, in_i, f.start, f.end)) {
                            if (!td) {
                                has_bad_tail_ne = 1;
                            } else {
                                size_t ts = i;
                                while (ts > 0 && in_tail_ne[ts - 1] &&
                                       list[ts - 1].off + list[ts - 1].in.length == list[ts].off)
                                    --ts;
                                if (!tso_tail_restores_rsp(list, count, ts, i, fp_cand, saw_and_ne,
                                                           pro_depth_ne, cs_bytes))
                                    has_bad_tail_ne = 1;
                            }
                        }
                        int mod_rsp = 0, dummy_cs = 0;
                        tso_check_insn_escape_ex(in_i, fp_cand && i == 0, fp_cand && i == 1,
                                                 fp_cand, td, 0, i < pro_push_end, i >= pro_end_ne,
                                                 saw_and_ne, pro_depth_ne, cs_bytes, &mod_rsp, &dummy_cs, NULL);
                        if (i >= pro_end_ne && mod_rsp && !td) {
                            fdepth_ok_ne = 0;
                            has_body_rsp_mod_ne = 1;
                        }
                    }
                    const int is_leaf_ne = !has_any_call_ne && !has_body_rsp_mod_ne && !has_bad_tail_ne &&
                                           !has_ind_jmp_ne && !has_dangerous_ne;
                    uint64_t *jt_copy = NULL;
                    if (jt_ok_cand) {
                        jt_copy = malloc(table_target_count * sizeof(*jt_copy));
                        memcpy(jt_copy, table_targets, table_target_count * sizeof(*jt_copy));
                    }
                    const uint64_t fbottom_ne = (fp_cand && fdepth_ok_ne && !saw_and_ne && pro_depth_ne >= 8) ? (pro_depth_ne - 8) : 0;
                    if (ne_cand_count == ne_cand_cap) {
                        ne_cand_cap = ne_cand_cap ? ne_cand_cap * 2 : 4096;
                        ne_cands = realloc(ne_cands, ne_cand_cap * sizeof(*ne_cands));
                    }
                    ne_cands[ne_cand_count++] = (NeCand){
                        fi, list, count, noret, in_tail_ne,
                        jt_copy, jt_ok_cand ? table_target_count : 0, all_jt_bounds_verified,
                        fp_cand, cs_bytes, pro_push_end, fdepth_ok_ne, fbottom_ne,
                        fdepth_ok_ne ? pro_depth_ne : 0, saw_and_ne, is_leaf_ne
                    };
                    free(targets);
                    continue; /* keep list & noret for multi-round propagation */
                }
            }
            free(noret);
            free(targets);
            free(list);
        }
        /* Greatest fixed point elimination for cs_verified[]. */
        for (int changed = 1; changed;) {
            changed = 0;
            for (size_t fi = 0; fi < function_count; ++fi) {
                if (!cs_verified[fi]) continue;
                for (size_t e = cs_edge_start[fi]; e < cs_edge_end[fi]; ++e) {
                    if (!cs_verified[cs_edges[e]]) {
                        cs_verified[fi] = 0;
                        changed = 1;
                        break;
                    }
                }
            }
        }
        for (size_t fi = 0; fi < function_count; ++fi)
            if (cs_verified[fi]) ++cs_verified_funcs;
        free(cs_edge_start);
        free(cs_edge_end);
        free(cs_edges);

        /* Greatest fixed point elimination for no_vec_verified[]. */
        for (int changed = 1; changed;) {
            changed = 0;
            for (size_t fi = 0; fi < function_count; ++fi) {
                if (!no_vec_verified[fi]) continue;
                for (size_t e = nv_edge_start[fi]; e < nv_edge_end[fi]; ++e) {
                    if (!no_vec_verified[nv_edges[e]]) {
                        no_vec_verified[fi] = 0;
                        changed = 1;
                        break;
                    }
                }
            }
        }
        for (size_t fi = 0; fi < function_count; ++fi)
            if (no_vec_verified[fi]) ++no_vec_verified_funcs;
        free(nv_edge_start);
        free(nv_edge_end);
        free(nv_edges);
        if (nv_null_out) fclose(nv_null_out);

        /* Least-fixed-point propagation for callee_max_stack_arg_bytes[] over tail-call edges. */
        if (tso_stack) {
            int sa_converged = 0;
            for (int round = 0; round < 256; ++round) {
                int sa_changed = 0;
                for (size_t fi = 0; fi < function_count; ++fi) {
                    uint32_t cur = callee_max_stack_arg_bytes[fi];
                    if (cur == UINT32_MAX) continue;
                    for (size_t e = sa_edge_start[fi]; e < sa_edge_end[fi]; ++e) {
                        const uint32_t tv = callee_max_stack_arg_bytes[sa_edges[e]];
                        if (tv > cur) {
                            cur = tv;
                            sa_changed = 1;
                            if (cur == UINT32_MAX) break;
                        }
                    }
                    callee_max_stack_arg_bytes[fi] = cur;
                }
                if (!sa_changed) {
                    sa_converged = 1;
                    break;
                }
            }
            if (!sa_converged) {
                /* Safe over-approximation if any deep tail-call chain did not converge. */
                for (size_t fi = 0; fi < function_count; ++fi) {
                    for (size_t e = sa_edge_start[fi]; e < sa_edge_end[fi]; ++e) {
                        if (callee_max_stack_arg_bytes[sa_edges[e]] > callee_max_stack_arg_bytes[fi]) {
                            callee_max_stack_arg_bytes[fi] = UINT32_MAX;
                            break;
                        }
                    }
                }
            }
            for (size_t fi = 0; fi < function_count; ++fi)
                if (callee_max_stack_arg_bytes[fi] == 0) ++stack_arg_zero_fns;
        }
        free(sa_edge_start);
        free(sa_edge_end);
        free(sa_edges);

        /* Up to 16-round bottom-up least fixed point for param_noescape[]. */
        if (tso_stack && ne_cand_count) {
            uint8_t *next_ne = calloc(function_count, 1);
            for (int round = 0; round < 16; ++round) {
                int any_new = 0;
                memcpy(next_ne, param_noescape, function_count);
                for (size_t ci = 0; ci < ne_cand_count; ++ci) {
                    const NeCand *nc = &ne_cands[ci];
                    const Function fn = functions[nc->fn_idx];
                    uint8_t mask = next_ne[nc->fn_idx];
                    if (mask == 0x3fu) continue;
                    for (int a = 0; a < 6; ++a) {
                        if (mask & (1u << a)) continue;
                        if (tso_taint_non_escaping_sa(nc->list, nc->count, nc->fp_candidate,
                                                      nc->callee_saved_bytes, nc->pro_push_end,
                                                      fn.offset, fn.offset + fn.size, nc->noret,
                                                      nc->in_tail_arr, (uint16_t)(1u << ne_arg_regs[a]),
                                                      bbrecomp_callee_noescape,
                                                      bbrecomp_callee_stack_args, NULL,
                                                      0, nc->jt_targets, nc->jt_target_count,
                                                      nc->all_jt_bounds_verified,
                                                      nc->frame_depth_ok, nc->frame_bottom,
                                                      nc->frame_depth, nc->saw_and_align,
                                                      nc->is_leaf)) {
                            mask |= (uint8_t)(1u << a);
                            any_new = 1;
                        }
                    }
                    next_ne[nc->fn_idx] = mask;
                }
                memcpy(param_noescape, next_ne, function_count);
                if (!any_new) break;
            }
            for (size_t fi = 0; fi < function_count; ++fi)
                if (param_noescape[fi]) ++noescape_fn_count;
            free(next_ne);
        }
        for (size_t ci = 0; ci < ne_cand_count; ++ci) {
            free(ne_cands[ci].list);
            free(ne_cands[ci].noret);
            free(ne_cands[ci].in_tail_arr);
            free(ne_cands[ci].jt_targets);
        }
        free(ne_cands);
        tables_decoded = 0;
        epilogue_ind_tails = 0;
        jumps_left = 0;
    }
    /* A file per WINDOW of the image (OUT_<window>.c, compiled in parallel; the table in OUT.c):
     * adding functions changes only the files of their windows, and recomp.sh compiles only files
     * that changed. */
    enum { WINDOW = 0x20000 };
    char path[1024];
    const size_t stem = strlen(argv[3]) - (strlen(argv[3]) > 2 && !strcmp(argv[3] + strlen(argv[3]) - 2, ".c") ? 2 : 0);
    uint64_t stats[3] = {0, 0, 0}; /* translated, indirect jumps, instructions */
    int files = 0;
    uint64_t window = UINT64_MAX;
    out = NULL;
    for (size_t i = 0; i < function_count; ++i) {
        if (functions[i].offset / WINDOW != window) {
            if (out) close_output();
            window = functions[i].offset / WINDOW;
            snprintf(path, sizeof(path), "%.*s_%05" PRIx64 ".c", (int)stem, argv[3], window);
            out = fopen(path, "w+"); /* generate reads each function back */
            if (!out) { perror(path); return 1; }
            ++files;
            emit("/* Written by tools/recomp/bbrecomp.c from the game's eboot.bin: not to be distributed. */\n");
            emit("#include \"recomp/rc.h\"\n\nextern const RcApi *rc;\n");
        }
        generate(functions[i], stats);
    }
    if (out) close_output();
    out = fopen(argv[3], "w");
    if (!out) { perror(argv[3]); return 1; }
    emit("/* Written by tools/recomp/bbrecomp.c from the game's eboot.bin: not to be distributed. */\n");
    emit("#include \"recomp/rc.h\"\n\n__attribute__((visibility(\"hidden\"))) const RcApi *rc;\n");
    for (size_t i = 0; i < function_count; ++i)
        emit("void f_%" PRIx64 "(BbCpu *c);\n__attribute__((visibility(\"hidden\"))) RcFn d_%" PRIx64 ";\n",
             functions[i].offset, functions[i].offset);
    for (size_t i = 0; i < import_count; ++i) {
        const DirectImportKind di = direct_import_kind(imports[i].name);
        if (direct_imports && di != DI_NONE && di != DI_LDIV)
            emit("__attribute__((visibility(\"hidden\"))) uint64_t di_%" PRIx64 ";\n", imports[i].stub);
    }
    emit("\nstatic const RcFunction table[] = {\n");
    for (size_t i = 0; i < function_count; ++i)
        emit("    {0x%" PRIx64 ", %" PRIu64 ", 0x%" PRIx64 "ull, f_%" PRIx64 ", &d_%" PRIx64 "},\n", functions[i].offset,
             functions[i].size, bbcpu_recomp_hash(base + functions[i].offset, functions[i].size), functions[i].offset,
             functions[i].offset);
    emit("};\n\n__attribute__((visibility(\"default\"))) const uint64_t bb_recomp_live_sites[] = {\n");
    for (size_t i = 0; i < emitted_live_site_count; ++i)
        if (!live_site_in(rejected_live_sites, rejected_live_site_count, emitted_live_sites[i]))
            emit("    0x%" PRIx64 "ull,\n", emitted_live_sites[i]);
    emit("    0,\n};\n\n__attribute__((visibility(\"default\"))) const RcFunction *bb_recomp_init(const RcApi *api, size_t *count) {\n");
    emit("    rc = api;\n    *count = sizeof(table) / sizeof(table[0]);\n    return table;\n}\n");
    fclose(out);
    const uint64_t tso_relaxed = tso_mem.ro + tso_mem.stack + tso_mem.cs + tso_mem.ret + tso_mem.func;
    printf("%zu functions (%llu ordered, %llu relaxed; v16 %llu [zero_ymm %llu, xh %llu], bbvec %llu; stack_private %llu, spill_band %llu, canary_slot %llu, callee_save_only %llu, fp_valid %llu, ro_got %zu, guard_got %s, noescape_fns %llu, stack_arg_zero %llu, cs_verified %llu, cs_calls %llu, no_vec_verified %llu, no_vec_calls %llu; direct imports %s; dead-flag elim %s: %" PRIu64 "/%" PRIu64 " = %.1f%%), %" PRIu64 " instructions: %" PRIu64 " in C (%.0f%%), the rest in the interpreter; %d files; %" PRIu64 " jump tables decoded, %" PRIu64 " epilogue ind tails, %" PRIu64 " indirect jumps left; ret clones %" PRIu64 "\n",
           function_count, (unsigned long long)ordered_funcs, (unsigned long long)relaxed_funcs,
           (unsigned long long)v16_funcs, (unsigned long long)v16_zero_ymm_funcs, (unsigned long long)v16_xh_funcs, (unsigned long long)bbvec_funcs,
           (unsigned long long)stack_private_funcs, (unsigned long long)spill_band_funcs, (unsigned long long)canary_slot_funcs,
           (unsigned long long)callee_save_funcs,
           (unsigned long long)fp_valid_funcs, ro_got_count,
           has_stack_chk_guard_got ? "yes" : "no",
           (unsigned long long)noescape_fn_count, (unsigned long long)stack_arg_zero_fns,
           (unsigned long long)cs_verified_funcs, (unsigned long long)cs_calls_preserved,
           (unsigned long long)no_vec_verified_funcs, (unsigned long long)no_vec_calls_preserved,
           direct_imports ? "on" : "off",
           dead_flags_enabled ? "on" : "off", flag_writes_killed, flag_writes_total,
           flag_writes_total ? 100.0 * (double)flag_writes_killed / (double)flag_writes_total : 0.0,
           stats[2], stats[0], stats[2] ? 100.0 * (double)stats[0] / (double)stats[2] : 0.0, files,
           tables_decoded, (unsigned long long)epilogue_ind_tails, jumps_left,
           (unsigned long long)ret_blocks_cloned);
    printf("generated plain accesses (%s): %" PRIu64 "/%" PRIu64 " (%.2f%%) — stack %" PRIu64 " (%.2f%%), cs %" PRIu64 " (%.2f%%), ret %" PRIu64 " (%.2f%%), ro %" PRIu64 " (%.2f%%, ro_const %" PRIu64 ", hoisted %" PRIu64 ", guard %" PRIu64 ", jt %" PRIu64 "), func %" PRIu64 " (%.2f%%), live %" PRIu64 "; vec barrier coalesced %" PRIu64 ", vst_st %" PRIu64 "\n",
           tso_sync ? "sync" : (tso_stack ? "stack" : "strict"),
           tso_relaxed, tso_mem.total,
           tso_mem.total ? 100.0 * (double)tso_relaxed / (double)tso_mem.total : 0.0,
           tso_mem.stack, tso_mem.total ? 100.0 * (double)tso_mem.stack / (double)tso_mem.total : 0.0,
           tso_mem.cs, tso_mem.total ? 100.0 * (double)tso_mem.cs / (double)tso_mem.total : 0.0,
           tso_mem.ret, tso_mem.total ? 100.0 * (double)tso_mem.ret / (double)tso_mem.total : 0.0,
           tso_mem.ro, tso_mem.total ? 100.0 * (double)tso_mem.ro / (double)tso_mem.total : 0.0,
           tso_mem.ro_const, tso_mem.ro_base_hits, tso_mem.ro_guard_hits, tso_mem.ro_jt_hits,
           tso_mem.func, tso_mem.total ? 100.0 * (double)tso_mem.func / (double)tso_mem.total : 0.0,
           tso_mem.live, vld_vst_coalesced, (unsigned long long)vst_st_downgraded);
    free(cs_verified);
    free(no_vec_verified);
    free(param_noescape);
    free(callee_max_stack_arg_bytes);
    return 0;
}
