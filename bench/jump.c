// jump.c
// Pointer jumping: 500 turns of two rounds over 65,536 nodes, as jump.lus.
// The two generations of weights are the halves of one block, and those of
// successors the halves of another.

#include "bench.h"

static void links(uint64_t *values, uint64_t count, uint64_t seed) {
    uint64_t x = seed;
    for (uint64_t i = 0; i < count; i++) {
        x = next(x);
        values[i] = (x >> 33) % count;
    }
}

static void round_of(const uint64_t *weight, const uint64_t *next, uint64_t *weight2, uint64_t *next2,
                     uint64_t count) {
    for (uint64_t i = 0; i < count; i++) {
        uint64_t k = next[i];
        weight2[i] = weight[i] + weight[k];
        next2[i] = next[k];
    }
}

int main(void) {
    uint64_t count = 65536;
    uint64_t turns = 500;
    uint64_t *weights = malloc(2 * count * sizeof *weights);
    uint64_t *links_of = malloc(2 * count * sizeof *links_of);
    if (weights == NULL || links_of == NULL) {
        return 1;
    }
    uint64_t *weight = weights;
    uint64_t *weight2 = weights + count;
    uint64_t *next = links_of;
    uint64_t *next2 = links_of + count;
    random_u64(weight2, count, 2);
    random_u64(weight, count, 1);
    links(next2, count, 4);
    links(next, count, 3);
    uint64_t total = 0;
    for (uint64_t r = 0; r < turns; r++) {
        round_of(weight, next, weight2, next2, count);
        round_of(weight2, next2, weight, next, count);
        total += weight[r % count];
    }
    free(weights);
    free(links_of);
    print_hex(total);
    return 0;
}
