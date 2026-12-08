; Does LLVM turn a function's tail call of itself, written `musttail` under
; `tailcc` as a cycle's tail calls are (code_form.md, 3), into a loop it
; optimizes? `sum_tail` is that; `sum_loop` is the same sum as a loop in
; place. `sum_tail` is `noinline`, so the answer is read in its own body.
;
;   clang -O2 -S -Wno-override-module -o - self_tail_call.ll
;
; Apple clang 21, arm64: both are one loop, vectorized to four `add.2d` a
; turn, and the one `bl _sum_tail` left is the call from `entry_tail`. So
; the form writes a tail call of a function to itself as it writes any
; tail call of its cycle, and leaves the loop to LLVM.

define internal tailcc i64 @sum_tail(ptr %p, i64 %i, i64 %n, i64 %acc) noinline {
entry:
  %more = icmp ult i64 %i, %n
  br i1 %more, label %body, label %done
body:
  %cell = getelementptr inbounds nuw [8 x i8], ptr %p, i64 %i
  %x = load i64, ptr %cell, align 8
  %acc2 = add i64 %acc, %x
  %i2 = add nuw i64 %i, 1
  %r = musttail call tailcc i64 @sum_tail(ptr %p, i64 %i2, i64 %n, i64 %acc2)
  ret i64 %r
done:
  ret i64 %acc
}
define internal fastcc i64 @sum_loop(ptr %p, i64 %i0, i64 %n, i64 %acc0) {
entry:
  br label %top
top:
  %i = phi i64 [ %i0, %entry ], [ %i2, %body ]
  %acc = phi i64 [ %acc0, %entry ], [ %acc2, %body ]
  %more = icmp ult i64 %i, %n
  br i1 %more, label %body, label %done
body:
  %cell = getelementptr inbounds nuw [8 x i8], ptr %p, i64 %i
  %x = load i64, ptr %cell, align 8
  %acc2 = add i64 %acc, %x
  %i2 = add nuw i64 %i, 1
  br label %top
done:
  ret i64 %acc
}
define i64 @entry_tail(ptr %p, i64 %n) {
  %r = call tailcc i64 @sum_tail(ptr %p, i64 0, i64 %n, i64 0)
  ret i64 %r
}
define i64 @entry_loop(ptr %p, i64 %n) {
  %r = call fastcc i64 @sum_loop(ptr %p, i64 0, i64 %n, i64 0)
  ret i64 %r
}
