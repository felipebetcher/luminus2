(* The elaborator and the kernel, two stores; what crosses between them.

   The elaborator searches and keeps its own store: holes, what it
   assumed, checks it kept, facts it told. The kernel keeps a store of
   its own: the blocks it admitted. From the elaborator to the kernel
   crosses a block and the way each comparison in it took (the evidence
   of the search, `rules/Trying.v`); #1038's `boundary/Leaving.v` proves
   over the design that both must (`the_way_leaves`), and that nothing
   else of the elaborator's store leaves.

   - `verdict_reads_only_what_crosses`: the kernel's verdict on what the
     elaborator hands it depends on the kernel's store and on what crossed,
     and on nothing else of the elaborator's store.
   - `any_way_only_refuses`: whatever way crosses, the kernel admits only
     a block the theory accepts. A wrong way, a lying or broken elaborator,
     can make the kernel refuse, never admit.
   - `admitted_is_valid`: a value that says a block is admitted carries
     the kernel's check; nothing else can make one. In the real compiler
     this is `Admitted`, which only `Kernel::admit` makes; in the
     prototype it is the fact only the kernel's admission rule tells
     (`boundary/Leaving.v`, `untold_stays_untold`).
   - `found_is_admitted`: where the elaborator found a way the kernel
     follows (the two readers of one rule text, `rules/Readers.v`), the
     block is admitted.

   The kernel's store grows only by blocks it admitted, so it is a
   function of the sequence of blocks and ways that crossed. *)
From Stdlib Require Import List.
Import ListNotations.

Section Kernel.
Variable block way : Type.
(* The kernel's store: the blocks it admitted. *)
Variable kernel : Type.
(* The theory's judgment of a block, against what the kernel admitted. *)
Variable valid : kernel -> block -> Prop.
(* The kernel follows the way given and checks each step; it does not
   search. *)
Variable follow : kernel -> block -> way -> bool.
Hypothesis follow_is_sound : forall k b w, follow k b w = true -> valid k b.

(* What crosses: a block and its way, handed by the elaborator from its
   store, whatever that holds. *)
Variable elaborator : Type.
Variable hand : elaborator -> block * way.

Definition verdict (k : kernel) (e : elaborator) := follow k (fst (hand e)) (snd (hand e)).

Theorem verdict_reads_only_what_crosses k e e' : hand e = hand e' -> verdict k e = verdict k e'.
Proof. intros H. unfold verdict. rewrite H. auto. Qed.

Theorem any_way_only_refuses k b w : follow k b w = true -> valid k b.
Proof. apply follow_is_sound. Qed.

(* What says a block is admitted: the block, its way, and the kernel's
   check of it. Its only constructor needs the check. *)
Record admitted (k : kernel) := Admitted { term : block; way_of : way; checked : follow k term way_of = true }.

Theorem admitted_is_valid k (a : admitted k) : valid k (term k a).
Proof. apply follow_is_sound with (w := way_of k a). apply checked. Qed.

(* The elaborator's search, where it ends with a way the kernel follows. *)
Variable finds : elaborator -> Prop.
Hypothesis two_readers : forall k e, finds e -> verdict k e = true.

Theorem found_is_admitted k e : finds e -> exists a : admitted k, term k a = fst (hand e).
Proof.
  intros F. exists (Admitted k (fst (hand e)) (snd (hand e)) (two_readers k e F)). auto.
Qed.

End Kernel.
