# Pairs of steps, for `local_confluence`

Every pair of steps enabled at every machine reached in the sweeps
witness, nested, trials, pairs and rounds (`CLASSES=1 CONFLUENCE=1
./run.sh wide SWEEP`), on Machine.v at 4f3bd6f9. A pair is classed by
what each step is and how the groups they are steps of stand: the
same group, one inside the other, or apart. How they met:
- equal: the two steps reach one machine, the log left out;
- one side only: one step after the other reaches what the other step
  reaches alone;
- one step each: a step after each reaches one machine.

No pair failed to meet. `search/README.md` folds this table by
failures, task steps and group steps.

A task's step is named by its verb and what it does. A group's step is
named by which of a settled group's steps it is. "A failure" is a
check that fails or a tell that fails: each drops the attempt it is in.

| Step | Step | Their groups | Pairs | Equal | One side | Each | Not met |
|---|---|---|---|---|---|---|---|
| a block's question answers | a block's question answers | same group | 41,996 | 0 | 0 | 41,996 | 0 |
| a block's question answers | a body answers its group | second inside first | 513,956 | 0 | 0 | 513,956 | 0 |
| a block's question answers | a cell made | second inside first | 6,092 | 0 | 0 | 6,092 | 0 |
| a block's question answers | a check fails | second inside first | 325,192 | 0 | 0 | 325,192 | 0 |
| a block's question answers | a check made | second inside first | 174,845 | 0 | 0 | 174,845 | 0 |
| a block's question answers | a check passes | second inside first | 506,885 | 0 | 0 | 506,885 | 0 |
| a block's question answers | a put entered | second inside first | 12,752 | 0 | 0 | 12,752 | 0 |
| a block's question answers | a put's body ends | second inside first | 20,009 | 0 | 0 | 20,009 | 0 |
| a block's question answers | a question asked | same group | 83,698 | 0 | 0 | 83,698 | 0 |
| a block's question answers | a question asked | second inside first | 833,056 | 0 | 0 | 833,056 | 0 |
| a block's question answers | a question opens a round | second inside first | 177,517 | 0 | 0 | 177,517 | 0 |
| a block's question answers | a read | second inside first | 5,740 | 0 | 0 | 5,740 | 0 |
| a block's question answers | a reading of the scope | second inside first | 38,734 | 0 | 0 | 38,734 | 0 |
| a block's question answers | a rule answers its asker | same group | 83,992 | 0 | 0 | 83,992 | 0 |
| a block's question answers | a rule answers its asker | second inside first | 598,084 | 0 | 0 | 598,084 | 0 |
| a block's question answers | a tell | second inside first | 232,382 | 0 | 0 | 232,382 | 0 |
| a block's question answers | a tell fails | second inside first | 61,710 | 0 | 0 | 61,710 | 0 |
| a block's question answers | an attempt opened | same group | 83,698 | 0 | 0 | 83,698 | 0 |
| a block's question answers | group: choose an item | second inside first | 19,090 | 0 | 0 | 19,090 | 0 |
| a block's question answers | group: give a refusal | second inside first | 37,362 | 0 | 0 | 37,362 | 0 |
| a block's question answers | group: keep a group | second inside first | 47,519 | 0 | 0 | 47,519 | 0 |
| a block's question answers | group: keep a trial | second inside first | 3,000 | 0 | 0 | 3,000 | 0 |
| a block's question answers | group: open a trial | second inside first | 6,500 | 0 | 0 | 6,500 | 0 |
| a block's question answers | group: refuse a stuck group | second inside first | 4,947 | 0 | 0 | 4,947 | 0 |
| a block's question answers | group: start a round again | second inside first | 38,080 | 0 | 0 | 38,080 | 0 |
| a body answers its group | a body answers its group | apart | 698,669 | 0 | 0 | 698,669 | 0 |
| a body answers its group | a body answers its group | first inside second | 73,290 | 0 | 0 | 73,290 | 0 |
| a body answers its group | a body answers its group | second inside first | 64,974 | 0 | 0 | 64,974 | 0 |
| a body answers its group | a cell made | apart | 11,482 | 0 | 0 | 11,482 | 0 |
| a body answers its group | a cell made | second inside first | 2,205 | 0 | 0 | 2,205 | 0 |
| a body answers its group | a check fails | apart | 516,488 | 0 | 191,296 | 325,192 | 0 |
| a body answers its group | a check fails | first inside second | 375,389 | 0 | 375,389 | 0 | 0 |
| a body answers its group | a check fails | same group | 543,802 | 0 | 543,802 | 0 | 0 |
| a body answers its group | a check fails | second inside first | 20,664 | 0 | 20,664 | 0 | 0 |
| a body answers its group | a check made | apart | 345,855 | 0 | 0 | 345,855 | 0 |
| a body answers its group | a check made | same group | 2,625 | 0 | 0 | 2,625 | 0 |
| a body answers its group | a check made | second inside first | 35,623 | 0 | 0 | 35,623 | 0 |
| a body answers its group | a check passes | apart | 739,145 | 0 | 0 | 739,145 | 0 |
| a body answers its group | a check passes | first inside second | 623,875 | 0 | 0 | 623,875 | 0 |
| a body answers its group | a check passes | same group | 852,964 | 0 | 0 | 852,964 | 0 |
| a body answers its group | a check passes | second inside first | 51,044 | 0 | 0 | 51,044 | 0 |
| a body answers its group | a put entered | apart | 23,532 | 0 | 0 | 23,532 | 0 |
| a body answers its group | a put entered | second inside first | 4,410 | 0 | 0 | 4,410 | 0 |
| a body answers its group | a put's body ends | apart | 30,789 | 0 | 0 | 30,789 | 0 |
| a body answers its group | a put's body ends | second inside first | 4,410 | 0 | 0 | 4,410 | 0 |
| a body answers its group | a question asked | apart | 1,262,002 | 0 | 0 | 1,262,002 | 0 |
| a body answers its group | a question asked | first inside second | 1,468,973 | 0 | 0 | 1,468,973 | 0 |
| a body answers its group | a question asked | same group | 1,352,120 | 0 | 0 | 1,352,120 | 0 |
| a body answers its group | a question asked | second inside first | 73,913 | 0 | 0 | 73,913 | 0 |
| a body answers its group | a question opens a round | apart | 177,517 | 0 | 0 | 177,517 | 0 |
| a body answers its group | a question opens a round | first inside second | 136,486 | 0 | 0 | 136,486 | 0 |
| a body answers its group | a question opens a round | same group | 81,816 | 0 | 0 | 81,816 | 0 |
| a body answers its group | a read | apart | 5,740 | 0 | 0 | 5,740 | 0 |
| a body answers its group | a read | same group | 15,995 | 0 | 0 | 15,995 | 0 |
| a body answers its group | a reading of the scope | apart | 49,514 | 0 | 0 | 49,514 | 0 |
| a body answers its group | a reading of the scope | first inside second | 15,309 | 0 | 0 | 15,309 | 0 |
| a body answers its group | a reading of the scope | same group | 58,779 | 0 | 0 | 58,779 | 0 |
| a body answers its group | a reading of the scope | second inside first | 4,410 | 0 | 0 | 4,410 | 0 |
| a body answers its group | a rule answers its asker | apart | 598,084 | 0 | 0 | 598,084 | 0 |
| a body answers its group | a rule answers its asker | first inside second | 1,512,674 | 0 | 0 | 1,512,674 | 0 |
| a body answers its group | a rule answers its asker | same group | 294,042 | 0 | 0 | 294,042 | 0 |
| a body answers its group | a tell | apart | 429,362 | 0 | 0 | 429,362 | 0 |
| a body answers its group | a tell | first inside second | 61,985 | 0 | 0 | 61,985 | 0 |
| a body answers its group | a tell | same group | 5,978 | 0 | 0 | 5,978 | 0 |
| a body answers its group | a tell | second inside first | 65,310 | 0 | 0 | 65,310 | 0 |
| a body answers its group | a tell fails | apart | 61,710 | 0 | 0 | 61,710 | 0 |
| a body answers its group | a tell fails | second inside first | 12,180 | 0 | 12,180 | 0 | 0 |
| a body answers its group | an attempt opened | first inside second | 513,662 | 0 | 0 | 513,662 | 0 |
| a body answers its group | group: choose an item | apart | 19,090 | 0 | 0 | 19,090 | 0 |
| a body answers its group | group: give a refusal | apart | 68,758 | 0 | 0 | 68,758 | 0 |
| a body answers its group | group: give a refusal | second inside first | 10,962 | 0 | 0 | 10,962 | 0 |
| a body answers its group | group: keep a group | apart | 469,803 | 0 | 0 | 469,803 | 0 |
| a body answers its group | group: keep a trial | apart | 3,000 | 0 | 0 | 3,000 | 0 |
| a body answers its group | group: open a trial | apart | 6,500 | 0 | 0 | 6,500 | 0 |
| a body answers its group | group: refuse a stuck group | apart | 4,947 | 0 | 0 | 4,947 | 0 |
| a body answers its group | group: start a round again | apart | 85,512 | 0 | 0 | 85,512 | 0 |
| a body answers its group | group: start a round again | second inside first | 14,294 | 0 | 0 | 14,294 | 0 |
| a cell made | a cell made | apart | 2,695 | 0 | 0 | 2,695 | 0 |
| a cell made | a check fails | first inside second | 5,075 | 0 | 5,075 | 0 | 0 |
| a cell made | a check passes | first inside second | 5,985 | 0 | 0 | 5,985 | 0 |
| a cell made | a question asked | first inside second | 17,152 | 0 | 0 | 17,152 | 0 |
| a cell made | a question opens a round | first inside second | 3,430 | 0 | 0 | 3,430 | 0 |
| a cell made | a rule answers its asker | first inside second | 22,297 | 0 | 0 | 22,297 | 0 |
| a cell made | a tell | first inside second | 700 | 0 | 0 | 700 | 0 |
| a cell made | an attempt opened | first inside second | 6,092 | 0 | 0 | 6,092 | 0 |
| a cell made | group: give a refusal | apart | 980 | 0 | 0 | 980 | 0 |
| a cell made | group: keep a group | apart | 6,092 | 0 | 0 | 6,092 | 0 |
| a cell made | group: start a round again | apart | 1,960 | 0 | 0 | 1,960 | 0 |
| a check fails | a check fails | apart | 142,296 | 142,296 | 0 | 0 | 0 |
| a check fails | a check fails | first inside second | 35,840 | 35,840 | 0 | 0 | 0 |
| a check fails | a check fails | same group | 255,724 | 255,724 | 0 | 0 | 0 |
| a check fails | a check fails | second inside first | 129,836 | 129,836 | 0 | 0 | 0 |
| a check fails | a check made | apart | 122,892 | 0 | 122,892 | 0 | 0 |
| a check fails | a check made | same group | 65,219 | 0 | 65,219 | 0 | 0 |
| a check fails | a check made | second inside first | 150,409 | 0 | 150,409 | 0 | 0 |
| a check fails | a check passes | apart | 48,804 | 0 | 48,804 | 0 | 0 |
| a check fails | a check passes | first inside second | 134,064 | 0 | 134,064 | 0 | 0 |
| a check fails | a check passes | same group | 545,013 | 0 | 545,013 | 0 | 0 |
| a check fails | a check passes | second inside first | 150,248 | 0 | 150,248 | 0 | 0 |
| a check fails | a put entered | second inside first | 11,690 | 0 | 11,690 | 0 | 0 |
| a check fails | a put's body ends | same group | 2,310 | 0 | 2,310 | 0 | 0 |
| a check fails | a put's body ends | second inside first | 11,690 | 0 | 11,690 | 0 | 0 |
| a check fails | a question asked | apart | 333,396 | 0 | 333,396 | 0 | 0 |
| a check fails | a question asked | first inside second | 640,416 | 0 | 315,224 | 325,192 | 0 |
| a check fails | a question asked | same group | 917,126 | 0 | 917,126 | 0 | 0 |
| a check fails | a question asked | second inside first | 320,999 | 0 | 320,999 | 0 | 0 |
| a check fails | a question opens a round | first inside second | 62,328 | 0 | 62,328 | 0 | 0 |
| a check fails | a question opens a round | same group | 183,631 | 0 | 183,631 | 0 | 0 |
| a check fails | a reading of the scope | second inside first | 10,150 | 0 | 10,150 | 0 | 0 |
| a check fails | a rule answers its asker | first inside second | 609,868 | 0 | 284,676 | 325,192 | 0 |
| a check fails | a rule answers its asker | same group | 767,256 | 0 | 767,256 | 0 | 0 |
| a check fails | a tell | apart | 43,512 | 0 | 43,512 | 0 | 0 |
| a check fails | a tell | first inside second | 6,720 | 0 | 6,720 | 0 | 0 |
| a check fails | a tell | same group | 109,144 | 0 | 109,144 | 0 | 0 |
| a check fails | a tell | second inside first | 194,838 | 0 | 194,838 | 0 | 0 |
| a check fails | a tell fails | apart | 11,760 | 11,760 | 0 | 0 | 0 |
| a check fails | a tell fails | same group | 35,700 | 35,700 | 0 | 0 | 0 |
| a check fails | a tell fails | second inside first | 46,200 | 46,200 | 0 | 0 | 0 |
| a check fails | an attempt opened | first inside second | 325,192 | 0 | 0 | 325,192 | 0 |
| a check fails | group: give a refusal | apart | 892 | 0 | 0 | 892 | 0 |
| a check fails | group: give a refusal | second inside first | 31,934 | 0 | 31,934 | 0 | 0 |
| a check fails | group: keep a group | apart | 324,300 | 0 | 0 | 324,300 | 0 |
| a check fails | group: start a round again | second inside first | 35,798 | 0 | 35,798 | 0 | 0 |
| a check made | a check made | apart | 47,481 | 0 | 0 | 47,481 | 0 |
| a check made | a check passes | apart | 103,978 | 0 | 0 | 103,978 | 0 |
| a check made | a check passes | first inside second | 223,468 | 0 | 0 | 223,468 | 0 |
| a check made | a check passes | same group | 73,871 | 0 | 0 | 73,871 | 0 |
| a check made | a question asked | apart | 226,870 | 0 | 0 | 226,870 | 0 |
| a check made | a question asked | first inside second | 542,016 | 0 | 0 | 542,016 | 0 |
| a check made | a question asked | same group | 150,465 | 0 | 0 | 150,465 | 0 |
| a check made | a question opens a round | first inside second | 45,962 | 0 | 0 | 45,962 | 0 |
| a check made | a reading of the scope | first inside second | 5,103 | 0 | 0 | 5,103 | 0 |
| a check made | a rule answers its asker | first inside second | 507,758 | 0 | 0 | 507,758 | 0 |
| a check made | a rule answers its asker | same group | 28,455 | 0 | 0 | 28,455 | 0 |
| a check made | a tell | apart | 43,512 | 0 | 0 | 43,512 | 0 |
| a check made | a tell | first inside second | 20,755 | 0 | 0 | 20,755 | 0 |
| a check made | a tell fails | apart | 20,580 | 0 | 20,580 | 0 | 0 |
| a check made | an attempt opened | first inside second | 174,845 | 0 | 0 | 174,845 | 0 |
| a check made | group: give a refusal | apart | 3,752 | 0 | 0 | 3,752 | 0 |
| a check made | group: keep a group | apart | 174,425 | 0 | 0 | 174,425 | 0 |
| a check made | group: start a round again | apart | 6,664 | 0 | 0 | 6,664 | 0 |
| a check passes | a check passes | apart | 107,408 | 0 | 0 | 107,408 | 0 |
| a check passes | a check passes | first inside second | 80,388 | 0 | 0 | 80,388 | 0 |
| a check passes | a check passes | same group | 671,608 | 0 | 0 | 671,608 | 0 |
| a check passes | a check passes | second inside first | 261,219 | 0 | 0 | 261,219 | 0 |
| a check passes | a put entered | second inside first | 13,510 | 0 | 0 | 13,510 | 0 |
| a check passes | a put's body ends | same group | 15,064 | 0 | 0 | 15,064 | 0 |
| a check passes | a put's body ends | second inside first | 13,510 | 0 | 0 | 13,510 | 0 |
| a check passes | a question asked | apart | 263,620 | 0 | 0 | 263,620 | 0 |
| a check passes | a question asked | first inside second | 968,416 | 0 | 0 | 968,416 | 0 |
| a check passes | a question asked | same group | 1,667,232 | 0 | 0 | 1,667,232 | 0 |
| a check passes | a question asked | second inside first | 504,819 | 0 | 0 | 504,819 | 0 |
| a check passes | a question opens a round | first inside second | 36,260 | 0 | 0 | 36,260 | 0 |
| a check passes | a question opens a round | same group | 227,220 | 0 | 0 | 227,220 | 0 |
| a check passes | a read | same group | 6,300 | 0 | 0 | 6,300 | 0 |
| a check passes | a read | second inside first | 6,510 | 0 | 0 | 6,510 | 0 |
| a check passes | a reading of the scope | same group | 11,592 | 0 | 0 | 11,592 | 0 |
| a check passes | a reading of the scope | second inside first | 26,418 | 0 | 0 | 26,418 | 0 |
| a check passes | a rule answers its asker | first inside second | 940,535 | 0 | 0 | 940,535 | 0 |
| a check passes | a rule answers its asker | same group | 1,413,272 | 0 | 0 | 1,413,272 | 0 |
| a check passes | a rule answers its asker | second inside first | 6,510 | 0 | 0 | 6,510 | 0 |
| a check passes | a tell | apart | 59,388 | 0 | 0 | 59,388 | 0 |
| a check passes | a tell | first inside second | 23,688 | 0 | 0 | 23,688 | 0 |
| a check passes | a tell | same group | 276,066 | 0 | 0 | 276,066 | 0 |
| a check passes | a tell | second inside first | 262,038 | 0 | 0 | 262,038 | 0 |
| a check passes | a tell fails | apart | 8,820 | 0 | 8,820 | 0 | 0 |
| a check passes | a tell fails | same group | 20,790 | 0 | 20,790 | 0 | 0 |
| a check passes | a tell fails | second inside first | 46,200 | 0 | 46,200 | 0 | 0 |
| a check passes | an attempt opened | first inside second | 506,885 | 0 | 0 | 506,885 | 0 |
| a check passes | group: give a refusal | apart | 13,286 | 0 | 0 | 13,286 | 0 |
| a check passes | group: give a refusal | second inside first | 23,408 | 0 | 0 | 23,408 | 0 |
| a check passes | group: keep a group | apart | 502,419 | 0 | 0 | 502,419 | 0 |
| a check passes | group: start a round again | apart | 13,916 | 0 | 0 | 13,916 | 0 |
| a check passes | group: start a round again | second inside first | 64,078 | 0 | 0 | 64,078 | 0 |
| a put entered | a put entered | apart | 5,390 | 0 | 0 | 5,390 | 0 |
| a put entered | a put's body ends | apart | 10,780 | 0 | 0 | 10,780 | 0 |
| a put entered | a question asked | first inside second | 37,952 | 0 | 0 | 37,952 | 0 |
| a put entered | a question opens a round | first inside second | 6,860 | 0 | 0 | 6,860 | 0 |
| a put entered | a rule answers its asker | first inside second | 48,242 | 0 | 0 | 48,242 | 0 |
| a put entered | a tell | first inside second | 1,400 | 0 | 0 | 1,400 | 0 |
| a put entered | an attempt opened | first inside second | 12,752 | 0 | 0 | 12,752 | 0 |
| a put entered | group: give a refusal | apart | 1,960 | 0 | 0 | 1,960 | 0 |
| a put entered | group: keep a group | apart | 12,752 | 0 | 0 | 12,752 | 0 |
| a put entered | group: start a round again | apart | 3,920 | 0 | 0 | 3,920 | 0 |
| a put's body ends | a put's body ends | apart | 5,390 | 0 | 0 | 5,390 | 0 |
| a put's body ends | a question asked | first inside second | 45,209 | 0 | 0 | 45,209 | 0 |
| a put's body ends | a question asked | same group | 21,168 | 0 | 0 | 21,168 | 0 |
| a put's body ends | a question opens a round | first inside second | 6,860 | 0 | 0 | 6,860 | 0 |
| a put's body ends | a read | same group | 4,725 | 0 | 0 | 4,725 | 0 |
| a put's body ends | a reading of the scope | same group | 19,467 | 0 | 0 | 19,467 | 0 |
| a put's body ends | a rule answers its asker | first inside second | 55,499 | 0 | 0 | 55,499 | 0 |
| a put's body ends | a rule answers its asker | same group | 17,374 | 0 | 0 | 17,374 | 0 |
| a put's body ends | a tell | first inside second | 1,400 | 0 | 0 | 1,400 | 0 |
| a put's body ends | a tell | same group | 5,103 | 0 | 0 | 5,103 | 0 |
| a put's body ends | an attempt opened | first inside second | 20,009 | 0 | 0 | 20,009 | 0 |
| a put's body ends | group: give a refusal | apart | 1,960 | 0 | 0 | 1,960 | 0 |
| a put's body ends | group: keep a group | apart | 20,009 | 0 | 0 | 20,009 | 0 |
| a put's body ends | group: start a round again | apart | 3,920 | 0 | 0 | 3,920 | 0 |
| a question asked | a question asked | apart | 301,203 | 0 | 0 | 301,203 | 0 |
| a question asked | a question asked | first inside second | 1,492,918 | 0 | 0 | 1,492,918 | 0 |
| a question asked | a question asked | same group | 1,136,313 | 0 | 0 | 1,136,313 | 0 |
| a question asked | a question asked | second inside first | 152,901 | 0 | 0 | 152,901 | 0 |
| a question asked | a question opens a round | first inside second | 102,018 | 0 | 0 | 102,018 | 0 |
| a question asked | a question opens a round | same group | 461,825 | 0 | 0 | 461,825 | 0 |
| a question asked | a question opens a round | second inside first | 177,517 | 0 | 0 | 177,517 | 0 |
| a question asked | a read | same group | 3,465 | 0 | 0 | 3,465 | 0 |
| a question asked | a read | second inside first | 5,740 | 0 | 0 | 5,740 | 0 |
| a question asked | a reading of the scope | first inside second | 18,711 | 0 | 0 | 18,711 | 0 |
| a question asked | a reading of the scope | same group | 28,980 | 0 | 0 | 28,980 | 0 |
| a question asked | a reading of the scope | second inside first | 74,462 | 0 | 0 | 74,462 | 0 |
| a question asked | a rule answers its asker | first inside second | 1,590,750 | 0 | 0 | 1,590,750 | 0 |
| a question asked | a rule answers its asker | same group | 2,042,445 | 0 | 0 | 2,042,445 | 0 |
| a question asked | a rule answers its asker | second inside first | 598,084 | 0 | 0 | 598,084 | 0 |
| a question asked | a tell | apart | 102,900 | 0 | 0 | 102,900 | 0 |
| a question asked | a tell | first inside second | 49,819 | 0 | 0 | 49,819 | 0 |
| a question asked | a tell | same group | 360,514 | 0 | 0 | 360,514 | 0 |
| a question asked | a tell | second inside first | 691,610 | 0 | 0 | 691,610 | 0 |
| a question asked | a tell fails | apart | 20,580 | 0 | 20,580 | 0 | 0 |
| a question asked | a tell fails | same group | 56,490 | 0 | 56,490 | 0 | 0 |
| a question asked | a tell fails | second inside first | 196,740 | 0 | 135,030 | 61,710 | 0 |
| a question asked | an attempt opened | first inside second | 833,056 | 0 | 0 | 833,056 | 0 |
| a question asked | an attempt opened | same group | 83,404 | 0 | 0 | 83,404 | 0 |
| a question asked | group: choose an item | second inside first | 19,090 | 0 | 0 | 19,090 | 0 |
| a question asked | group: give a refusal | apart | 13,398 | 0 | 0 | 13,398 | 0 |
| a question asked | group: give a refusal | second inside first | 92,704 | 0 | 0 | 92,704 | 0 |
| a question asked | group: keep a group | apart | 829,458 | 0 | 0 | 829,458 | 0 |
| a question asked | group: keep a group | second inside first | 47,225 | 0 | 0 | 47,225 | 0 |
| a question asked | group: keep a trial | second inside first | 3,000 | 0 | 0 | 3,000 | 0 |
| a question asked | group: open a trial | second inside first | 6,500 | 0 | 0 | 6,500 | 0 |
| a question asked | group: refuse a stuck group | second inside first | 4,947 | 0 | 0 | 4,947 | 0 |
| a question asked | group: start a round again | apart | 15,876 | 0 | 0 | 15,876 | 0 |
| a question asked | group: start a round again | second inside first | 133,994 | 0 | 0 | 133,994 | 0 |
| a question opens a round | a question opens a round | same group | 90,195 | 0 | 0 | 90,195 | 0 |
| a question opens a round | a reading of the scope | same group | 5,103 | 0 | 0 | 5,103 | 0 |
| a question opens a round | a reading of the scope | second inside first | 6,860 | 0 | 0 | 6,860 | 0 |
| a question opens a round | a rule answers its asker | first inside second | 177,517 | 0 | 0 | 177,517 | 0 |
| a question opens a round | a rule answers its asker | same group | 522,739 | 0 | 0 | 522,739 | 0 |
| a question opens a round | a tell | same group | 17,843 | 0 | 0 | 17,843 | 0 |
| a question opens a round | a tell | second inside first | 105,252 | 0 | 0 | 105,252 | 0 |
| a question opens a round | a tell fails | second inside first | 85,260 | 0 | 85,260 | 0 | 0 |
| a question opens a round | an attempt opened | first inside second | 177,517 | 0 | 0 | 177,517 | 0 |
| a question opens a round | group: give a refusal | apart | 3,020 | 0 | 0 | 3,020 | 0 |
| a question opens a round | group: give a refusal | second inside first | 17,052 | 0 | 0 | 17,052 | 0 |
| a question opens a round | group: keep a group | apart | 174,497 | 0 | 0 | 174,497 | 0 |
| a question opens a round | group: start a round again | second inside first | 17,052 | 0 | 0 | 17,052 | 0 |
| a read | a rule answers its asker | first inside second | 12,250 | 0 | 0 | 12,250 | 0 |
| a read | a rule answers its asker | same group | 11,025 | 0 | 0 | 11,025 | 0 |
| a read | an attempt opened | first inside second | 5,740 | 0 | 0 | 5,740 | 0 |
| a read | group: keep a group | apart | 5,740 | 0 | 0 | 5,740 | 0 |
| a reading of the scope | a reading of the scope | apart | 5,390 | 0 | 0 | 5,390 | 0 |
| a reading of the scope | a reading of the scope | same group | 6,804 | 0 | 0 | 6,804 | 0 |
| a reading of the scope | a reading of the scope | second inside first | 10,206 | 0 | 0 | 10,206 | 0 |
| a reading of the scope | a rule answers its asker | first inside second | 85,592 | 0 | 0 | 85,592 | 0 |
| a reading of the scope | a rule answers its asker | same group | 31,059 | 0 | 0 | 31,059 | 0 |
| a reading of the scope | a tell | first inside second | 11,606 | 0 | 0 | 11,606 | 0 |
| a reading of the scope | a tell | same group | 6,804 | 0 | 0 | 6,804 | 0 |
| a reading of the scope | an attempt opened | first inside second | 38,734 | 0 | 0 | 38,734 | 0 |
| a reading of the scope | group: give a refusal | apart | 1,960 | 0 | 0 | 1,960 | 0 |
| a reading of the scope | group: keep a group | apart | 38,734 | 0 | 0 | 38,734 | 0 |
| a reading of the scope | group: start a round again | apart | 3,920 | 0 | 0 | 3,920 | 0 |
| a rule answers its asker | a rule answers its asker | first inside second | 181,166 | 0 | 0 | 181,166 | 0 |
| a rule answers its asker | a rule answers its asker | same group | 841,669 | 0 | 0 | 841,669 | 0 |
| a rule answers its asker | a rule answers its asker | second inside first | 423,428 | 0 | 0 | 423,428 | 0 |
| a rule answers its asker | a tell | same group | 95,613 | 0 | 0 | 95,613 | 0 |
| a rule answers its asker | a tell | second inside first | 784,556 | 0 | 0 | 784,556 | 0 |
| a rule answers its asker | a tell fails | same group | 5,670 | 0 | 5,670 | 0 | 0 |
| a rule answers its asker | a tell fails | second inside first | 196,740 | 0 | 135,030 | 61,710 | 0 |
| a rule answers its asker | an attempt opened | first inside second | 598,084 | 0 | 0 | 598,084 | 0 |
| a rule answers its asker | an attempt opened | same group | 83,698 | 0 | 0 | 83,698 | 0 |
| a rule answers its asker | group: choose an item | second inside first | 19,090 | 0 | 0 | 19,090 | 0 |
| a rule answers its asker | group: give a refusal | apart | 7,758 | 0 | 0 | 7,758 | 0 |
| a rule answers its asker | group: give a refusal | second inside first | 118,282 | 0 | 0 | 118,282 | 0 |
| a rule answers its asker | group: keep a group | apart | 590,326 | 0 | 0 | 590,326 | 0 |
| a rule answers its asker | group: keep a group | second inside first | 47,519 | 0 | 0 | 47,519 | 0 |
| a rule answers its asker | group: keep a trial | second inside first | 3,000 | 0 | 0 | 3,000 | 0 |
| a rule answers its asker | group: open a trial | second inside first | 6,500 | 0 | 0 | 6,500 | 0 |
| a rule answers its asker | group: refuse a stuck group | second inside first | 4,947 | 0 | 0 | 4,947 | 0 |
| a rule answers its asker | group: start a round again | second inside first | 156,100 | 0 | 0 | 156,100 | 0 |
| a tell | a tell | apart | 136,710 | 0 | 0 | 136,710 | 0 |
| a tell | a tell | first inside second | 6,216 | 0 | 0 | 6,216 | 0 |
| a tell | a tell | second inside first | 16,800 | 0 | 0 | 16,800 | 0 |
| a tell | a tell fails | apart | 17,640 | 0 | 17,640 | 0 | 0 |
| a tell | an attempt opened | first inside second | 232,382 | 0 | 0 | 232,382 | 0 |
| a tell | group: give a refusal | apart | 20,052 | 0 | 0 | 20,052 | 0 |
| a tell | group: keep a group | apart | 232,322 | 0 | 0 | 232,322 | 0 |
| a tell | group: start a round again | apart | 39,984 | 0 | 0 | 39,984 | 0 |
| a tell | group: start a round again | second inside first | 6,776 | 0 | 0 | 6,776 | 0 |
| a tell fails | a tell fails | apart | 57,330 | 57,330 | 0 | 0 | 0 |
| a tell fails | an attempt opened | first inside second | 61,710 | 0 | 0 | 61,710 | 0 |
| a tell fails | group: give a refusal | apart | 60 | 0 | 0 | 60 | 0 |
| a tell fails | group: keep a group | apart | 61,650 | 0 | 0 | 61,650 | 0 |
| an attempt opened | an attempt opened | same group | 41,702 | 0 | 0 | 41,702 | 0 |
| an attempt opened | group: choose an item | second inside first | 19,090 | 0 | 0 | 19,090 | 0 |
| an attempt opened | group: give a refusal | second inside first | 37,362 | 0 | 0 | 37,362 | 0 |
| an attempt opened | group: keep a group | second inside first | 47,225 | 0 | 0 | 47,225 | 0 |
| an attempt opened | group: keep a trial | second inside first | 3,000 | 0 | 0 | 3,000 | 0 |
| an attempt opened | group: open a trial | second inside first | 6,500 | 0 | 0 | 6,500 | 0 |
| an attempt opened | group: refuse a stuck group | second inside first | 4,947 | 0 | 0 | 4,947 | 0 |
| an attempt opened | group: start a round again | second inside first | 38,080 | 0 | 0 | 38,080 | 0 |
| group: choose an item | group: give a refusal | apart | 18 | 0 | 0 | 18 | 0 |
| group: choose an item | group: keep a group | apart | 19,072 | 0 | 0 | 19,072 | 0 |
| group: give a refusal | group: give a refusal | apart | 8,578 | 0 | 0 | 8,578 | 0 |
| group: give a refusal | group: keep a group | apart | 37,126 | 0 | 0 | 37,126 | 0 |
| group: keep a group | group: keep a group | apart | 5,707 | 0 | 0 | 5,707 | 0 |
| group: keep a group | group: keep a trial | apart | 3,000 | 0 | 0 | 3,000 | 0 |
| group: keep a group | group: open a trial | apart | 6,500 | 0 | 0 | 6,500 | 0 |
| group: keep a group | group: refuse a stuck group | apart | 4,947 | 0 | 0 | 4,947 | 0 |
| group: keep a group | group: start a round again | apart | 38,080 | 0 | 0 | 38,080 | 0 |
| group: start a round again | group: start a round again | apart | 8,526 | 0 | 0 | 8,526 | 0 |

## The smallest program for each way of meeting

The first system, in the sweeps' order, in which each class met each
way.

- a body answers its group / a body answers its group / apart, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a body answers its group / first inside second, each: `block0 := check q2 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a body answers its group / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a cell made / apart, each: `block0 := check q1 0; Ok 0; q1 := ask NewCell Hole (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a cell made / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a check fails / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a check fails / apart, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check fails / first inside second, one side: `block0 := check q3 1; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check fails / same group, one side: `block0 := check q0 1; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check fails / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a check made / apart, each: `block0 := check q1 0; Refused; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check made / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check made / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a check passes / apart, each: `block0 := check q1 0; Ok 0; q1 := Ok 0; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check passes / first inside second, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check passes / same group, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a check passes / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a put entered / apart, each: `block0 := check q1 0; Ok 0; q1 := put Bind {Refused}; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a put entered / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a question asked / apart, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a question asked / first inside second, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a question asked / same group, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a question asked / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a question opens a round / apart, each: `block0 := check q2 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a question opens a round / first inside second, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a question opens a round / same group, each: `block0 := check q2 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a read / apart, each: `block0 := check q0 0; check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {tell own0.0 2; Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a read / same group, each: `block0 := check q0 0; check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {tell own0.0 2; Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a reading of the scope / apart, each: `block0 := check q1 0; Ok 0; q1 := ask Depth (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a reading of the scope / first inside second, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a reading of the scope / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := Ok 0; q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a reading of the scope / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a rule answers its asker / apart, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a rule answers its asker / first inside second, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a rule answers its asker / same group, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a tell / apart, each: `block0 := tell own0.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a tell / same group, each: `block0 := check q0 0; check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {tell own0.0 2; Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a tell / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / a tell fails / apart, each: `block0 := tell own1.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / a tell fails / second inside first, one side: `block0 := check q2 1; Ok 0; q2 := tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / an attempt opened / first inside second, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / group: choose an item / apart, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / group: give a refusal / apart, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / group: give a refusal / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / group: keep a group / apart, each: `block0 := Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / group: keep a trial / apart, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Ok 0)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / group: open a trial / apart, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / group: refuse a stuck group / apart, each: `block0 := check q1 0; Ok 0; q1 := ask Final own0.0 (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a body answers its group / group: start a round again / apart, each: `block0 := ask q2 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a body answers its group / group: start a round again / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a cell made / a cell made / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a cell made / a check fails / first inside second, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a cell made / a check passes / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a cell made / a question asked / first inside second, each: `block0 := check q1 0; Ok 0; q1 := ask NewCell Hole (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a cell made / a question opens a round / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a cell made / a rule answers its asker / first inside second, each: `block0 := check q1 0; Ok 0; q1 := ask NewCell Hole (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a cell made / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Ok 0 | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a cell made / an attempt opened / first inside second, each: `block0 := check q1 0; Ok 0; q1 := ask NewCell Hole (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a cell made / group: give a refusal / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a cell made / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; q1 := ask NewCell Hole (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a cell made / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask NewCell Hole (ok -> Ok 1 | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check fails / apart, equal: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check fails / first inside second, equal: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check fails / same group, equal: `block0 := check q1 0; Ok 0; q1 := check q0 1; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a check fails / second inside first, equal: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Refused; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check made / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check made / same group, one side: `block0 := check q1 0; Ok 0; q1 := check q0 1; check q0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a check made / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check passes / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check passes / first inside second, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a check passes / same group, one side: `block0 := check q3 1; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a check passes / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a put entered / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a question asked / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a question asked / first inside second, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a question asked / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a question asked / same group, one side: `block0 := check q3 1; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a question asked / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a question opens a round / first inside second, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a question opens a round / same group, one side: `block0 := check q3 1; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a reading of the scope / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a rule answers its asker / first inside second, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a rule answers its asker / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a rule answers its asker / same group, one side: `block0 := check q3 1; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a tell / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; check q2 1; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a tell / first inside second, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a tell / same group, one side: `block0 := check q1 0; Ok 0; q1 := check q0 1; tell own0.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a tell / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a tell fails / apart, equal: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 1; tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / a tell fails / same group, equal: `block0 := check q1 0; Ok 0; q1 := check q0 1; tell own1.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / a tell fails / second inside first, equal: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own1.0 0; Refused; q0 := Refused; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / an attempt opened / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / group: give a refusal / apart, each: `block0 := check q0 1; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / group: give a refusal / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check fails / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check fails / group: start a round again / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Refused; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a check made / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a check passes / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a check passes / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a check passes / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / a question asked / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a question asked / first inside second, each: `block0 := check q1 0; Refused; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / a question asked / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / a question opens a round / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a reading of the scope / first inside second, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a rule answers its asker / first inside second, each: `block0 := check q1 0; Refused; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / a rule answers its asker / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / a tell / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / a tell fails / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check made / an attempt opened / first inside second, each: `block0 := check q1 0; Refused; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / group: give a refusal / apart, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / group: keep a group / apart, each: `block0 := check q0 0; Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check made / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a check passes / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a check passes / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a check passes / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a check passes / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a put entered / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a question asked / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a question asked / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Ok 0; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a question asked / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a question asked / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a question opens a round / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a question opens a round / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a read / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask Final cell (x0 - 1) (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a read / second inside first, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask Final cell (x0 - 1) (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a reading of the scope / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := Ok 0; q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a reading of the scope / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a rule answers its asker / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Ok 0; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a rule answers its asker / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a rule answers its asker / second inside first, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask Final cell (x0 - 1) (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a tell / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a tell / same group, each: `block0 := check q1 0; Ok 0; q1 := check q0 0; tell own0.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a tell / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a tell fails / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / a tell fails / same group, one side: `block0 := check q1 0; Ok 0; q1 := check q0 0; tell own1.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / a tell fails / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / an attempt opened / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Ok 0; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / group: give a refusal / apart, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / group: give a refusal / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; q1 := Ok 0; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a check passes / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a check passes / group: start a round again / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a put entered / a put entered / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a put entered / a question asked / first inside second, each: `block0 := check q1 0; Ok 0; q1 := put Bind {Refused}; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a put entered / a question opens a round / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a put entered / a rule answers its asker / first inside second, each: `block0 := check q1 0; Ok 0; q1 := put Bind {Refused}; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a put entered / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a put entered / an attempt opened / first inside second, each: `block0 := check q1 0; Ok 0; q1 := put Bind {Refused}; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a put entered / group: give a refusal / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a put entered / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; q1 := put Bind {Refused}; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a put entered / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := put Bind {Refused}; Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a question asked / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a question asked / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a question asked / same group, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a question asked / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a question opens a round / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a question opens a round / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a question opens a round / second inside first, each: `block0 := check q2 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a read / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := check q5 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask Final cell (x0 - 1) (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a read / second inside first, each: `block0 := check q0 0; check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {tell own0.0 2; Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a reading of the scope / first inside second, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a reading of the scope / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := Ok 0; q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a reading of the scope / second inside first, each: `block0 := check q1 0; Ok 0; q1 := ask Depth (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a rule answers its asker / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a rule answers its asker / same group, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a rule answers its asker / second inside first, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a tell / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; check q2 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a tell / same group, each: `block0 := check q1 0; Ok 0; q1 := check q0 0; tell own0.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a tell / second inside first, each: `block0 := tell own0.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a tell fails / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a tell fails / same group, one side: `block0 := check q1 0; Ok 0; q1 := check q0 0; tell own1.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / a tell fails / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / a tell fails / second inside first, each: `block0 := tell own1.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / an attempt opened / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / an attempt opened / same group, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: choose an item / second inside first, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: give a refusal / apart, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: give a refusal / second inside first, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: keep a group / second inside first, each: `block0 := Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: keep a trial / second inside first, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Ok 0)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: open a trial / second inside first, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: refuse a stuck group / second inside first, each: `block0 := check q1 0; Ok 0; q1 := ask Final own0.0 (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question asked / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := check q2 0; Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question asked / group: start a round again / second inside first, each: `block0 := ask q2 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question opens a round / a question opens a round / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question opens a round / a reading of the scope / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question opens a round / a reading of the scope / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question opens a round / a rule answers its asker / first inside second, each: `block0 := check q2 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question opens a round / a rule answers its asker / same group, each: `block0 := check q3 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question opens a round / a tell / same group, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question opens a round / a tell / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question opens a round / a tell fails / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question opens a round / an attempt opened / first inside second, each: `block0 := check q2 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question opens a round / group: give a refusal / apart, each: `block0 := check q2 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question opens a round / group: give a refusal / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a question opens a round / group: keep a group / apart, each: `block0 := check q2 0; Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a question opens a round / group: start a round again / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a read / a rule answers its asker / first inside second, each: `block0 := check q0 0; check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {tell own0.0 2; Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a read / a rule answers its asker / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask Final cell (x0 - 1) (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a read / an attempt opened / first inside second, each: `block0 := check q0 0; check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {tell own0.0 2; Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a read / group: keep a group / apart, each: `block0 := check q0 0; check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {tell own0.0 2; Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a reading of the scope / a reading of the scope / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a reading of the scope / a reading of the scope / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a reading of the scope / a reading of the scope / second inside first, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a reading of the scope / a rule answers its asker / first inside second, each: `block0 := check q1 0; Ok 0; q1 := ask Depth (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a reading of the scope / a rule answers its asker / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := Ok 0; q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a reading of the scope / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Ok 0 | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a reading of the scope / a tell / same group, each: `block0 := ask NewCell Hole (ok -> define x0 {check q0 [slot 0] 0; ask q2 [slot 0] (ok -> Ok 0 | no -> Refused)}; Ok 0 | no -> Ok 9); q0 := ask ValueAt 0 (ok -> tell cell (x0 - 1) 0; Ok 0 | no -> Refused); q2 := ask q2 [slot 0] (ok -> check q5 [slot 0] x0; Ok 0 | no -> Refused); q5 := ask ValueAt 0 (ok -> ask AtLeast cell (x0 - 1) 1 (ok -> Ok 0 | no -> Refused) | no -> Refused); block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a reading of the scope / an attempt opened / first inside second, each: `block0 := check q1 0; Ok 0; q1 := ask Depth (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a reading of the scope / group: give a refusal / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Refused | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a reading of the scope / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; q1 := ask Depth (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a reading of the scope / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := ask Depth (ok -> Ok 1 | no -> Refused); q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a rule answers its asker / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a rule answers its asker / same group, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a rule answers its asker / second inside first, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a tell / same group, each: `block0 := check q1 0; Ok 0; q1 := check q0 0; tell own0.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a tell / second inside first, each: `block0 := tell own0.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a tell fails / same group, one side: `block0 := check q1 0; Ok 0; q1 := check q0 0; tell own1.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a tell fails / second inside first, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a rule answers its asker / a tell fails / second inside first, each: `block0 := tell own1.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / an attempt opened / first inside second, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / an attempt opened / same group, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: choose an item / second inside first, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: give a refusal / apart, each: `block0 := check q0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: give a refusal / second inside first, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: keep a group / second inside first, each: `block0 := Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: keep a trial / second inside first, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Ok 0)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: open a trial / second inside first, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: refuse a stuck group / second inside first, each: `block0 := check q1 0; Ok 0; q1 := ask Final own0.0 (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a rule answers its asker / group: start a round again / second inside first, each: `block0 := ask q2 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell / a tell / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell / a tell / first inside second, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Ok 0; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell / a tell / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell / a tell fails / apart, one side: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell / an attempt opened / first inside second, each: `block0 := tell own0.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a tell / group: give a refusal / apart, each: `block0 := tell own0.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a tell / group: keep a group / apart, each: `block0 := tell own0.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a tell / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own0.0 0; Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell / group: start a round again / second inside first, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell fails / a tell fails / apart, equal: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := tell own1.0 0; Refused; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- a tell fails / an attempt opened / first inside second, each: `block0 := tell own1.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a tell fails / group: give a refusal / apart, each: `block0 := tell own1.0 0; Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- a tell fails / group: keep a group / apart, each: `block0 := tell own1.0 0; Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / an attempt opened / same group, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / group: choose an item / second inside first, each: `block0 := check q1 0; Ok 0; q1 := Refused; block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / group: give a refusal / second inside first, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / group: keep a group / second inside first, each: `block0 := Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / group: keep a trial / second inside first, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Ok 0)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / group: open a trial / second inside first, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / group: refuse a stuck group / second inside first, each: `block0 := check q1 0; Ok 0; q1 := ask Final own0.0 (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- an attempt opened / group: start a round again / second inside first, each: `block0 := ask q2 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- group: choose an item / group: give a refusal / apart, each: `block0 := check q1 0; Ok 0; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: choose an item / group: keep a group / apart, each: `block0 := check q1 0; Ok 0; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: give a refusal / group: give a refusal / apart, each: `block0 := Refused; block1 := Refused; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: give a refusal / group: keep a group / apart, each: `block0 := Refused; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: keep a group / group: keep a group / apart, each: `block0 := Ok 0; block1 := Ok 0; q0 := Ok 0; q1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: keep a group / group: keep a trial / apart, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Ok 0)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: keep a group / group: open a trial / apart, each: `block0 := check q1 0; Ok 0; q0 := ask Final own0.0 (ok -> tell own0.1 x0; Ok 0 | no -> Refused); q1 := attempt {attempt {Refused} (ok -> Refused | no -> Refused)} (ok -> Ok 0 | no -> Ok 1); block1 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: keep a group / group: refuse a stuck group / apart, each: `block0 := check q1 0; Ok 0; q1 := ask Final own0.0 (ok -> Refused | no -> Refused); block1 := Ok 0; q0 := Ok 0; q2 := Ok 0; q4 := Ok 0`
- group: keep a group / group: start a round again / apart, each: `block0 := ask q2 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
- group: start a round again / group: start a round again / apart, each: `block0 := ask q3 (ok -> tell own0.0 x0; Ok 0 | no -> Ok 1); q2 := Ok 1; q0 := Ok 1; block1 := Ok 0; q1 := Ok 0; q4 := Ok 0`
