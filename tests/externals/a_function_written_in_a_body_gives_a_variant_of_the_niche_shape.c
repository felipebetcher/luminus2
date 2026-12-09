#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint8_t *at;
    uint64_t n;
} Span;

/* `Option(Span)`: `.Some` holds the span, `.None` is the null `at`. */
typedef union {
    struct { Span value; } some;
} OptionSpan;

static uint8_t bytes[8];

Span spanned(uint64_t n) {
    Span span = { bytes, n };
    return span;
}

/* 10 for a span of 4 at `bytes`, 10 for the null `at`. */
uint64_t made_in_c(OptionSpan (*some)(uint64_t), OptionSpan (*none)(uint64_t)) {
    uint64_t status = 0;
    OptionSpan made = some(4);
    if (made.some.value.at == bytes && made.some.value.n == 4) status += 10;
    if (none(4).some.value.at == NULL) status += 10;
    return status;
}

/* 7 of `.None` and 12 of a span of 12. */
uint64_t read_in_c(uint64_t (*read)(OptionSpan)) {
    OptionSpan none = { { { NULL, 99 } } };
    OptionSpan some = { { { bytes, 12 } } };
    return read(none) + read(some);
}
