#include <stdint.h>

typedef struct {
    uint64_t head;
    uint64_t cells[5000];
    uint64_t tail;
} Big;

Big made(uint64_t n);
uint64_t ends(Big big);

/* Gives `big` with its ends swapped, or with a head of 0 where a cell is
   not the head it was made with. */
Big swapped_in_c(Big big) {
    Big swapped = big;
    swapped.head = big.tail;
    swapped.tail = big.head;
    for (int i = 0; i < 5000; i++) {
        if (big.cells[i] != big.head) swapped.head = 0;
    }
    return swapped;
}

/* Made with 21 of the 10 + 11 of `main`: 21 + 22 - 1, or 1 where a cell
   is not 21. */
uint64_t through_c(uint64_t n) {
    Big big = made(n);
    for (int i = 0; i < 5000; i++) {
        if (big.cells[i] != n) return 1;
    }
    return ends(big) - 1;
}
