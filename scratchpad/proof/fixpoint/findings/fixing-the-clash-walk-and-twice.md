# Fixing: the clash walk in list order, and a fault no run reaches

- Track: explanation (`explore/necessary-explanation`).
- Covers the engine A session's two findings (`explore/engine-rust`).
  - `told_in` walks the groups inside a tell in list order. Where a group
    and a group inside it both clash, which state results follows that
    order. The fix is to walk outside-in, as the meeting does
    (cause 26).
  - `Twice`, two decisions that Root's view holds, may be a fault no run
    reaches: Root holds no equation and runs no task. If none does, it
    leaves the model, `engine.md` and the interface.
