// z3 for the browser, driven by text as z3 -in drives it: z3_eval takes SMT-LIB commands and returns
// what z3 answers. One context per session (0 and 1: the second solver of Quod), kept between calls
// (the frames, the declarations); z3_reset starts a session over.
#include <stdlib.h>
#include <string.h>
#include "z3.h"
#ifdef __cplusplus
#include <string>
#include <exception>
#endif

#ifdef __cplusplus
#define EXPORT extern "C"
#else
#define EXPORT
#endif

static Z3_context ctxs[2] = {0, 0};

static void ignore_error(Z3_context c, Z3_error_code e) { (void)c; (void)e; }

EXPORT void z3_reset(int id) {
    Z3_context ctx = ctxs[id];
    if (ctx) Z3_del_context(ctx);
    Z3_config cfg = Z3_mk_config();
    ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(ctx, ignore_error);
    ctxs[id] = ctx;
}

// The answer stays valid until the next call.
EXPORT const char *z3_eval(int id, const char *commands) {
    if (!ctxs[id]) z3_reset(id);
    Z3_context ctx = ctxs[id];
#ifdef __cplusplus
    static std::string failure;
    try { return Z3_eval_smtlib2_string(ctx, commands); }
    catch (std::exception &e) { failure = std::string("(error \"exception: ") + e.what() + "\")\n"; }
    catch (...) { failure = "(error \"exception\")\n"; }
    return failure.c_str();
#else
    return Z3_eval_smtlib2_string(ctx, commands);
#endif
}

// The text buffer the page writes its commands into.
EXPORT char *z3_buffer(int n) {
    static char *buf = 0;
    static int size = 0;
    if (n + 1 > size) { free(buf); size = n + 1; buf = (char *)malloc(size); }
    buf[n] = 0;
    return buf;
}
