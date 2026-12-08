// The measure of design.md: 2^20 sorted u64 (the even numbers), 2^22 keys
// from a fixed generator, half of them present; each build counts what it
// finds. Built once against each entry; `measure.sh` reads the
// instructions retired of each.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint64_t ENTRY(const uint64_t *values, uint64_t count, const uint64_t *keys, uint64_t keys_count);

int main(void) {
    uint64_t count = 1u << 20, keys_count = 1u << 22;
    uint64_t *values = malloc(count * sizeof *values);
    uint64_t *keys = malloc(keys_count * sizeof *keys);
    if (!values || !keys) return 1;
    for (uint64_t i = 0; i < count; i++) values[i] = 2 * i;
    uint64_t state = 0x9e3779b97f4a7c15u;
    for (uint64_t i = 0; i < keys_count; i++) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        keys[i] = state % (2 * count);
    }
    printf("%llu\n", (unsigned long long)ENTRY(values, count, keys, keys_count));
    return 0;
}
