(** The effects of [library/effects.lus]: [puts], [exit], [fork_effects] and
    [join_effects].

    [Effects] has no reading. The model keeps no trace of what the program
    did, so it is any proposition, and each lemma holds whatever it is.
    [open_heap] and [close_heap] are in [heap.v].

    [fork_effects] gives a thread an [Effects] of its own, and
    [join_effects] takes it back. With no reading of [Effects] there is no
    trace to order, so what is left of each is a move of the [Effects]:
    [fork_effects] makes the child's from nothing, as [spawn_spec] of
    [threads/spawn.v] makes the [Effects] of a new thread, and
    [join_effects] gives it up. The child is a token, so the program joins
    it once; the model owes nothing for the trace the joiner then holds.

    The machine has no output. What [puts] does to memory is to read the
    bytes of its string up to the zero byte, so it is that loop, and its
    lemma says that no read of it is stuck.

    [exit] ends the process. The machine has no step that ends every
    thread, so [exit] is a loop that takes no step of memory and never
    ends. What it gives is an [Exited], a type of no constructor, which
    holds of no state: [False]. A loop that never ends gives it. A run of the program in which the process ends at [exit] is the
    beginning of a run of this machine in which the thread loops there,
    and safety is a fact of every beginning of a run: no thread of it is
    stuck. So what the model proves safe with this [exit] is safe with
    the one of the system. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode invariants new_delete.
From luminus Require Import machine.
From luminus.std Require Import static.
From iris.prelude Require Import options.

(** [puts]: the loads of the bytes from [text], up to the zero byte. *)
Definition puts : val :=
  rec: "puts" ["text"] :=
    if: !"text" = #0 then #☠ else "puts" ["text" +ₗ #1].

(** [exit]: the end of the process, read as a loop that never ends. *)
Definition exit : val :=
  rec: "exit" ["status"] := "exit" ["status"].

Section effects.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (Effects : vProp) (l : loc) (q : Qp) (s : str).

  (** [puts]: the [Effects] and an access to the string at any part, both
      given back. *)
  Lemma puts_spec Effects tid E l s q :
    ↑histN ⊆ E →
    {{{ Effects ∗ str_access l s q }}} puts [ #l ] @ tid; E
    {{{ RET #☠; Effects ∗ str_access l s q }}}.
  Proof.
    iIntros (? Φ) "[Hh [%Hs Hc]] Post".
    iInduction s as [|z s IH] forall (l Hs); simpl.
    - rewrite cells_singleton. wp_rec. wp_bind (!_)%E.
      iApply (load_spec with "Hc"); [done|]. iIntros "!> Hc". wp_op.
      wp_if. iApply "Post".
      iFrame "Hh". iSplit; [done|]. by rewrite cells_singleton.
    - apply Forall_cons in Hs as [Hz Hs].
      rewrite cells_cons. iDestruct "Hc" as "[Hz Hc]".
      wp_rec. wp_bind (!_)%E.
      iApply (load_spec with "Hz"); [done|]. iIntros "!> Hz". wp_op.
      rewrite bool_decide_false; [|lia]. wp_if. wp_op.
      iApply ("IH" with "[//] Hh Hc"). iIntros "!> [Hh [_ Hc]]".
      iApply "Post". iFrame "Hh". iSplit; [iPureIntro; by constructor|].
      rewrite cells_cons. iFrame.
  Qed.

  (** [exit]: the [Effects] and a status, and an [Exited], which is
      [False]: it never returns. *)
  Lemma exit_spec Effects tid E (status : Z) :
    {{{ Effects }}} exit [ #status ] @ tid; E {{{ RET #☠; False }}}.
  Proof.
    iIntros (Φ) "Hh Post". iLöb as "IH". wp_rec. iApply ("IH" with "Hh Post").
  Qed.

  (** [fork_effects]: the [Effects] comes back, and a second one is made
      for the child. An [Effects] is made from nothing, so the lemma holds
      for any reading that holds with no premise, as [spawn_spec] asks. *)
  Lemma fork_effects Effects : (⊢ Effects) → Effects ⊢ Effects ∗ Effects.
  Proof. iIntros (HEffects) "$". iApply HEffects. Qed.

  (** [join_effects]: the child's [Effects] is given up, and the joiner's
      comes back. It holds whatever [Effects] is. *)
  Lemma join_effects Effects : Effects ∗ Effects ⊢ Effects.
  Proof. by iIntros "[$ _]". Qed.
End effects.

