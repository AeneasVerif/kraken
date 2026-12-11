#ifndef TEST_HELPERS_H
#define TEST_HELPERS_H

#include "flint_compat.h"

#define FLINT_TEST(e) do { \
    if (!(e)) { \
        fprintf(stderr, "FAIL: %s at %s:%d\n", #e, __FILE__, __LINE__); \
        flint_abort(); \
    } \
} while (0)

#define TEST_FUNCTION_START(label, state) \
int main(void) { \
    flint_rand_t state; \
    flint_compat_init(); \
    flint_rand_init(state);

#define TEST_FUNCTION_END(state) \
    flint_rand_clear(state); \
    flint_compat_cleanup(); \
    return 0; \
}

#endif /* TEST_HELPERS_H */
