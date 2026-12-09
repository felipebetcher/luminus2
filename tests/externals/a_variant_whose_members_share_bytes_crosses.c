#include <stdint.h>

typedef struct {
    uint8_t tag;
    union {
        struct { uint32_t value; } whole;
        struct { float value; } real;
    } u;
} Either;

/* The whole number, or the real one as a whole. */
uint64_t take(Either value) {
    return value.tag == 0 ? value.u.whole.value : (uint64_t)value.u.real.value;
}

/* The real one doubled, the whole one and one. */
Either flipped(Either value) {
    if (value.tag == 0) {
        value.u.whole.value += 1;
    } else {
        value.u.real.value *= 2;
    }
    return value;
}
