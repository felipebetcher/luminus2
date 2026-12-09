#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint8_t *at;
    uint64_t n;
} Span;

/* `Option(Span)`, `.None` the null `at`, and `Maybe`, of no tag: one
   union. */
typedef union {
    struct { Span value; } held;
} Variant;

typedef struct {
    Variant option;
    Variant maybe;
} Pair;

static uint8_t bytes[8];

Span spanned(uint64_t n) {
    Span span = { bytes, n };
    return span;
}

/* 10 for each of a `.Some` of 4, a `.Just` of 4 and a `.None`. */
uint64_t made_in_c(Pair (*some)(uint64_t), Pair (*none)(uint64_t)) {
    uint64_t status = 0;
    Pair made = some(4);
    if (made.option.held.value.at == bytes && made.option.held.value.n == 4) status += 10;
    if (made.maybe.held.value.at == bytes && made.maybe.held.value.n == 4) status += 10;
    if (none(4).option.held.value.at == NULL) status += 10;
    return status;
}

/* 0 of the `.None` and 3 of a `.Just` of 3 at the null address, which
   no niche says in a value of no tag. */
uint64_t read_in_c(uint64_t (*read)(Pair)) {
    Pair pair = { { { { NULL, 99 } } }, { { { NULL, 3 } } } };
    return read(pair);
}
