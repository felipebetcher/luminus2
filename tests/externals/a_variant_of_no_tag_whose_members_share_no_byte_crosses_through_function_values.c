#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint8_t *at;
    uint64_t n;
} Span;

/* `Maybe`, of no tag: `.Nothing` holds no byte, `.Just` a span, which
   may be at the null address and is still `.Just`. */
typedef union {
    struct { Span value; } just;
} Maybe;

static uint8_t bytes[8];

Span spanned(uint64_t n) {
    Span span = { bytes, n };
    return span;
}

/* 10 for a span of 4 at `bytes`; `nothing` gives no byte C reads. */
uint64_t made_in_c(Maybe (*just)(uint64_t), Maybe (*nothing)(uint64_t)) {
    uint64_t status = 0;
    Maybe made = just(4);
    if (made.just.value.at == bytes && made.just.value.n == 4) status += 10;
    (void)nothing(4);
    return status;
}

/* 0 of a span of none at the null address, which no niche says here,
   21 of a span of 21, and 7 of `.Nothing`. */
uint64_t read_in_c(uint64_t (*read)(Maybe), uint64_t (*read_nothing)(Maybe)) {
    Maybe at_null = { { { NULL, 0 } } };
    Maybe some = { { { bytes, 21 } } };
    Maybe nothing = { { { NULL, 0 } } };
    return read(at_null) + read(some) + read_nothing(nothing);
}
