#include <stdint.h>

typedef struct {
    uint64_t head;
    uint64_t cells[5000];
    uint64_t tail;
} Big;

Big SCREEN;

/* Writes the ends 20 and 22, and each cell its index. */
uint64_t filled(void) {
    SCREEN.head = 20;
    SCREEN.tail = 22;
    for (int i = 0; i < 5000; i++) SCREEN.cells[i] = (uint64_t)i;
    return 0;
}

/* The ends swapped, 22 + 20, where every cell is still its index; else 1. */
uint64_t checked(void) {
    for (int i = 0; i < 5000; i++) {
        if (SCREEN.cells[i] != (uint64_t)i) return 1;
    }
    if (SCREEN.head != 22) return 1;
    return SCREEN.head + SCREEN.tail;
}
