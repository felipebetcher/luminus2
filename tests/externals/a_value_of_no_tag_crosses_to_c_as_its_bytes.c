#include <stdint.h>

typedef union {
    struct { uint32_t x; } narrow;
    struct { uint64_t y; } long_;
} Wide;

Wide long_made(uint64_t y);
Wide narrow_next(Wide v);

Wide narrow_doubled(Wide v) {
    v.narrow.x *= 2;
    return v;
}

Wide long_doubled(Wide v) {
    v.long_.y *= 2;
    return v;
}

/* 10 for 10 doubled, 10 for 2^32 + 2 doubled, 10 for 7 made in the
   program, 6 for 20 and one in the program called from C and 6 for it
   called from the program: 42. */
uint64_t through_c(Wide narrow, Wide long_, Wide next) {
    uint64_t status = 0;
    if (narrow.narrow.x == 20) status += 10;
    if (long_.long_.y == 0x200000004) status += 10;
    if (long_made(7).long_.y == 7) status += 10;
    if (narrow_next(narrow).narrow.x == 21) status += 6;
    if (next.narrow.x == 21) status += 6;
    return status;
}
