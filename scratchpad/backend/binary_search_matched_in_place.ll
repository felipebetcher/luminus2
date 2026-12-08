; binary_search_straight.ll after the step of design.md that puts in place a callee
; whose result a `match` takes apart (the case of a known constructor): the
; body of `decide_order_of_fixed_integer` stands where it was called, and
; each of its returns jumps to the arm of its constructor, so no tag of
; `Comparison` is made. Everything else is binary_search_straight.ll.
; examples/binary_search.lus as the lowering of design.md would write it,
; by hand: the copy of `binary_search` at T = u64 and the decidable order of
; u64, and the copy of `decide_order_of_fixed_integer` it calls.
;
; - Every function of the program is `internal fastcc`; only the entry
;   `lus_count_found`, which the measure calls from C, is a C symbol.
; - The loop `search` is compiled in place: its written variables, `lower`
;   and `upper`, are block parameters (phis), a call of `search` jumps to
;   the top.
; - `Found(items, key)` is `Option((index: u64, holds: ghost))`: the tag
;   shape, a tag of one byte and a u64 (compilation.md, Layout). As a value
;   it is its scalars, `{ i8, i64 }`, never memory.
; - `Comparison(...)` has three constructors and every field erased: an i8.
; - The facts, each from a proof the checker holds:
;   `sub nuw`  upper - lower: `fixed_integer_difference` takes `fits`;
;   `add nuw`  lower + d / 2 and mid + 1: `fixed_integer_sum` takes `fits`;
;   `getelementptr inbounds nuw`  values[mid]: `index` takes `mid < length`;
;   `noalias readonly nonnull align 8`  values: the `Access` at 1/1 that the
;   function holds from entry to exit, through which alone it reads;
;   `noundef`  every scalar of the program (not a proof: a fact of the form).
; - The facts are marked FACT at the end of their line: `measure.sh` drops
;   them for the build with `--no-attributes`, under build/.

target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"

define internal fastcc i8 @decide_order_of_fixed_integer.u64(i64 noundef %a, i64 noundef %b) {
entry:
  %same = icmp eq i64 %a, %b
  br i1 %same, label %equal, label %differ
equal:
  ret i8 1
differ:
  %above = icmp ult i64 %b, %a
  br i1 %above, label %greater, label %less
greater:
  ret i8 2
less:
  ret i8 0
}

define internal fastcc { i8, i64 } @binary_search.u64(ptr noalias nonnull readonly align 8 %values, i64 noundef %count, i64 noundef %key) { ; FACT
entry:
  br label %search
search:
  %lower = phi i64 [ 0, %entry ], [ %lower, %greater ], [ %after, %less ]
  %upper = phi i64 [ %count, %entry ], [ %mid, %greater ], [ %upper, %less ]
  %yes = icmp ult i64 %lower, %upper
  br i1 %yes, label %body, label %none
body:
  %difference = sub nuw i64 %upper, %lower ; FACT
  %half = udiv i64 %difference, 2
  %mid = add nuw i64 %lower, %half ; FACT
  %cell = getelementptr inbounds nuw [8 x i8], ptr %values, i64 %mid ; FACT
  %probe = load i64, ptr %cell, align 8, !noundef !0
  %same = icmp eq i64 %probe, %key
  br i1 %same, label %equal, label %differ
differ:
  %above = icmp ult i64 %key, %probe
  br i1 %above, label %greater, label %less
less:
  %after = add nuw i64 %mid, 1 ; FACT
  br label %search
greater:
  br label %search
equal:
  %some.tag = insertvalue { i8, i64 } poison, i8 1, 0
  %some = insertvalue { i8, i64 } %some.tag, i64 %mid, 1
  ret { i8, i64 } %some
none:
  ret { i8, i64 } { i8 0, i64 poison }
}

; The measure's entry, written as the lowering writes an export: for each
; key, binary_search, and the sum of index + 1 of each found.
define i64 @lus_count_found(ptr noundef nonnull %values, i64 noundef %count, ptr noundef nonnull %keys, i64 noundef %keys_count) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %step ]
  %sum = phi i64 [ 0, %entry ], [ %sum.next, %step ]
  %more = icmp ult i64 %i, %keys_count
  br i1 %more, label %body, label %done
body:
  %key.at = getelementptr inbounds [8 x i8], ptr %keys, i64 %i
  %key = load i64, ptr %key.at, align 8
  %found = call fastcc { i8, i64 } @binary_search.u64(ptr %values, i64 %count, i64 %key)
  %tag = extractvalue { i8, i64 } %found, 0
  %is = icmp eq i8 %tag, 1
  br i1 %is, label %some, label %step
some:
  %index = extractvalue { i8, i64 } %found, 1
  %plus = add i64 %index, 1
  br label %step
step:
  %add = phi i64 [ 0, %body ], [ %plus, %some ]
  %sum.next = add i64 %sum, %add
  %next = add i64 %i, 1
  br label %loop
done:
  ret i64 %sum
}

!0 = !{}
