// examples/binary_search.lus written in C as a C programmer would, for the
// measure of design.md: the same half-open search over u64, the same order
// of comparisons as `decide_order_of_fixed_integer` (`==`, then `>`), and
// the same result, a found flag and an index.

#include <stdint.h>

struct found {
    uint8_t some;
    uint64_t index;
};

static struct found binary_search(const uint64_t *values, uint64_t count, uint64_t key) {
    uint64_t lower = 0, upper = count;
    while (lower < upper) {
        uint64_t mid = lower + (upper - lower) / 2;
        uint64_t probe = values[mid];
        if (probe == key) {
            return (struct found){1, mid};
        } else if (key < probe) {
            upper = mid;
        } else {
            lower = mid + 1;
        }
    }
    return (struct found){0, 0};
}

uint64_t c_count_found(const uint64_t *values, uint64_t count, const uint64_t *keys, uint64_t keys_count) {
    uint64_t sum = 0;
    for (uint64_t i = 0; i < keys_count; i++) {
        struct found found = binary_search(values, count, keys[i]);
        if (found.some) {
            sum += found.index + 1;
        }
    }
    return sum;
}
