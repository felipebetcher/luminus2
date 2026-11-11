# Tests

A test is a program in Luminus and what the compiler must say of it. There
are three kinds:

- the program is accepted;
- the program is refused, with a given code at a given line, written on
  that line as `//~ ERROR LUS2051`;
- the program runs and prints a given output.

No test reads the text of a message, so a message can be reworded and no
test changes.
