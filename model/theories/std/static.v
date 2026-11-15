(** The read-only static data of [library/memory.lus]: [Text], [text_of],
    [text_address] with [text_frozen], and [constant_address] with
    [constant_frozen].

    Static data is the work of the loader before the first step: it
    allocates the cells, stores the bytes, and no step writes or frees them
    after. The model has no loader, so that work is a program, and each
    lemma says that when it has run the address has its [Frozen] with
    nothing written. The address is a function of its key: the loader lays
    out each key once, and every mention of it is that one address.

    A string is the bytes before the first zero. The bytes of a literal
    are those the program wrote, with no zero added, and the loader lays
    them followed by one zero, so [text_spec] holds of every list, a zero
    among the bytes included. *)

From iris.proofmode Require Import proofmode.
From luminus.gpfsl.logic Require Import lifting proofmode invariants new_delete.
From luminus Require Import builtin frozen.
From iris.prelude Require Import options.

(** [Text]: the bytes of a string, with no zero among them. The zero that
    ends it is not in the value: it is where the string ends. *)
Definition str : Type := list Z.

Definition str_bytes (s : str) : Prop := Forall (λ z, 0 < z < 256)%Z s.

(** [text_of(bytes)]: the bytes before the first zero. *)
Fixpoint text_of (bs : list Z) : str :=
  match bs with
  | [] => []
  | b :: bs => if decide (b = 0%Z) then [] else b :: text_of bs
  end.

(** Where the bytes hold a zero, they are the string, its zero, and the
    rest. *)
Lemma text_of_split bs :
  0%Z ∈ bs → ∃ rest, bs = (text_of bs ++ [0%Z]) ++ rest.
Proof.
  induction bs as [|b bs IH]; intros Hin; [by apply elem_of_nil in Hin|].
  simpl. case_decide as Hb; [subst b; by exists bs|].
  apply elem_of_cons in Hin as [Heq|Hin]; [congruence|].
  destruct (IH Hin) as [rest Hrest]. exists rest. simpl. by rewrite -Hrest.
Qed.

(** The zero the loader lays after the bytes changes no string. *)
Lemma text_of_app_zero bs : text_of (bs ++ [0%Z]) = text_of bs.
Proof.
  induction bs as [|b bs IH]; simpl; [done|].
  case_decide; [done|]. by rewrite IH.
Qed.

(** The string of bytes below 256 is a string. *)
Lemma text_of_bytes bs :
  Forall (λ z, 0 ≤ z < 256)%Z bs → str_bytes (text_of bs).
Proof.
  unfold str_bytes. induction 1 as [|b bs Hb _ IH]; simpl; [constructor|].
  case_decide; [constructor|]. constructor; [lia|done].
Qed.

Section static.
  Context `{!memG Σ}.
  Local Abbreviation vProp := (vProp Σ).
  Implicit Types (l : loc) (q : Qp) (s : str).

  (** [Access(text, bytes, part)] at [Text]: the cells of the bytes of the
      string and of the zero after it, at the part [part]. [Text] has no
      size, so it is no [type] of [types.v], and this is its access. *)
  Definition str_access l (s : str) q : vProp :=
    ⌜str_bytes s⌝ ∗ cells l q ((λ z : Z, #z) <$> s ++ [0%Z]).

  (** An access at [Text] is cut and joined by part. *)
  Lemma str_access_split l s p q :
    str_access l s (p + q) ⊣⊢ str_access l s p ∗ str_access l s q.
  Proof.
    rewrite /str_access. iSplit.
    - iIntros "[%Hs [H1 H2]]". by iFrame.
    - iIntros "[[%Hs H1] [_ H2]]". iSplit; [done|]. by iCombine "H1 H2" as "H".
  Qed.

  (** Two accesses at [Text] at one address hold one string: each ends at
      the first zero, and no byte of a string is zero. *)
  Lemma str_access_agree l s1 s2 q1 q2 :
    str_access l s1 q1 -∗ str_access l s2 q2 -∗ ⌜s1 = s2⌝.
  Proof.
    rewrite /str_access. iIntros "[%H1 C1] [%H2 C2]".
    iInduction s1 as [|z1 s1 IH] forall (l s2 H1 H2);
      destruct s2 as [|z2 s2]; simpl; rewrite !cells_cons;
      iDestruct "C1" as "[c1 C1]"; iDestruct "C2" as "[c2 C2]";
      iDestruct (cell_agree with "c1 c2") as %Heq.
    - done.
    - apply Forall_cons in H2 as [? _]. simplify_eq. lia.
    - apply Forall_cons in H1 as [? _]. simplify_eq. lia.
    - apply Forall_cons in H1 as [_ H1]. apply Forall_cons in H2 as [_ H2].
      simplify_eq. by iDestruct ("IH" $! _ s2 H1 H2 with "C1 C2") as %->.
  Qed.

  (** Where two accesses at [Text] are at one address, the two parts sum to
      at most 1: the zero that ends the string is a cell. *)
  Lemma str_access_bounded l s1 s2 q1 q2 :
    str_access l s1 q1 -∗ str_access l s2 q2 -∗ ⌜(q1 + q2 ≤ 1)%Qp⌝.
  Proof.
    rewrite /str_access. iIntros "[_ C1] [_ C2]".
    destruct s1 as [|z1 s1], s2 as [|z2 s2]; simpl; rewrite !cells_cons;
      iDestruct "C1" as "[c1 _]"; iDestruct "C2" as "[c2 _]";
      iApply (cell_bounded_2 with "c1 c2").
  Qed.

  (** [Frozen(at, bytes)] at [Text]: the access is kept in an invariant, at
      the view of the thread that froze it, as [frozen] of [frozen.v] keeps
      the access to a cell of a type. *)
  Definition str_frozen l (s : str) : vProp :=
    ∃ V, ⊒V ∗ inv memN (∃ q, @{V} str_access l s q).

  Global Instance str_frozen_persistent l s : Persistent (str_frozen l s).
  Proof. apply _. Qed.

  (** [freeze] at [Text]. *)
  Lemma str_freeze E l s q : str_access l s q ⊢ |={E}=> str_frozen l s.
  Proof.
    iIntros "H". iDestruct (view_at_intro with "H") as (V) "[#HV H]".
    iMod (inv_alloc memN E (∃ q, @{V} str_access l s q) with "[H]") as "#Hinv".
    { iNext. by iExists q. }
    iModIntro. iExists V. by iFrame "#".
  Qed.

  (** [thaw] at [Text]: some part of the access, which [puts] reads. *)
  Lemma str_thaw E l s :
    ↑memN ⊆ E → str_frozen l s ⊢ |={E}=> ∃ q, str_access l s q.
  Proof.
    iIntros (?) "(%V & #HV & #Hinv)".
    iMod (inv_acc_timeless with "Hinv") as "[(%q & H) Hclose]"; [done|].
    rewrite -(Qp.div_2 q) str_access_split view_at_sep.
    iDestruct "H" as "[H1 H2]".
    iMod ("Hclose" with "[H1]") as "_"; [by iExists _|].
    iModIntro. iExists (q / 2)%Qp. iApply (view_at_elim with "HV H2").
  Qed.

  (** [below_frozen] at [Text]: where a string is frozen, every part held
      of it is below 1 and holds its bytes. So no step writes or frees
      it: a store and a free ask the whole cell. *)
  Lemma str_below_frozen E l s s' q :
    ↑memN ⊆ E →
    str_frozen l s -∗ str_access l s' q ={E}=∗
    str_access l s' q ∗ ⌜(q < 1)%Qp⌝ ∗ ⌜s' = s⌝.
  Proof.
    iIntros (?) "(%V & #HV & #Hinv) H".
    iMod (inv_acc_timeless with "Hinv") as "[(%q0 & H0) Hclose]"; [done|].
    iAssert ⌜(q0 + q ≤ 1)%Qp ∧ s' = s⌝%I as %[Hq ->].
    { iDestruct (view_at_elim with "HV H0") as "H0".
      iDestruct (str_access_bounded with "H0 H") as %?.
      by iDestruct (str_access_agree with "H H0") as %->. }
    iMod ("Hclose" with "[H0]") as "_"; [by iExists _|].
    iModIntro. iFrame. iPureIntro. split; [|done].
    eapply Qp.lt_le_trans; [|exact Hq]. apply Qp.lt_add_r.
  Qed.

  (** [text_address(bytes)] and [text_frozen(bytes)]: the loader allocates
      a cell for each byte and one more, and stores the bytes and a zero
      after them, before the program runs. What is left is
      [Frozen(text_address(bytes), text_of(bytes))]: no part of the access
      is held by anybody, and none will be whole again. A byte is a number
      below 256, the reading of a [u8]. *)
  Lemma text_spec tid E bs Φ :
    ↑histN ⊆ E → Forall (λ z, 0 ≤ z < 256)%Z bs →
    (∀ l, str_frozen l (text_of bs) -∗ Φ #l) -∗
    WP new [ #(length (bs ++ [0%Z])) ] @ tid; E
      {{ v, ∃ l : loc, ⌜v = #l⌝ ∗
          stores tid E l ((λ z : Z, #z) <$> bs ++ [0%Z]) (Φ #l) }}.
  Proof.
    intros ? Hbs. rewrite -(text_of_app_zero bs).
    assert (Hws : Forall (λ z, 0 ≤ z < 256)%Z (bs ++ [0%Z])).
    { apply Forall_app. split; [done|]. constructor; [lia|constructor]. }
    assert (Hin : 0%Z ∈ bs ++ [0%Z]).
    { apply elem_of_app. right. by apply list_elem_of_singleton. }
    iIntros "HΦ". iApply (new_spec with "[//]"); [done|].
    iIntros "!>" (l) "(Hc & _ & _ & _)". iExists l. iSplit; [done|].
    iApply (stores_spec with "Hc"); [done| |..].
    { by rewrite length_replicate length_fmap. }
    { apply Forall_fmap. eapply Forall_impl; [exact Hws|]. intros z Hz. cbn in *. lia. }
    destruct (text_of_split _ Hin) as [rest Hsplit].
    iIntros "Hc". iEval (rewrite {1}Hsplit fmap_app cells_app) in "Hc".
    iDestruct "Hc" as "[Hc _]".
    iMod (str_freeze _ l (text_of (bs ++ [0%Z])) 1 with "[Hc]") as "Hf".
    { rewrite /str_access. iFrame "Hc". iPureIntro. by apply text_of_bytes. }
    iModIntro. by iApply "HΦ".
  Qed.

  (** A program of stores whose end is an update is one whose end is not:
      the end of the stores is an update already. *)
  Lemma stores_fupd tid E l ws (Φ : vProp) :
    stores tid E l ws (|={E}=> Φ) ⊢ stores tid E l ws Φ.
  Proof.
    iInduction ws as [|w ws IH] forall (l); simpl; iIntros "H".
    - iMod "H" as "H". iMod "H" as "H". iModIntro. iExact "H".
    - iApply (wp_wand with "H"). iIntros (?) "H". by iApply "IH".
  Qed.

  (** [constant_address(value)] and [constant_frozen(value)]: the loader
      allocates a cell of [T] at its alignment and stores the words of the
      value. What is left is [Frozen(constant_address(value), value)]. *)
  Lemma constant_spec T tid E v ws Φ :
    ↑histN ⊆ E →
    ty_rep T v 1 ws -∗ (∀ l, frozen T l (Init v) -∗ Φ #l) -∗
    WP new_at (ty_align T) [ #(ty_size T) ] @ tid; E
      {{ w, ∃ l : loc, ⌜w = #l⌝ ∗ stores tid E l ws (Φ #l) }}.
  Proof.
    iIntros (?) "Hv HΦ". iApply (local_begin with "[//]"); [done|].
    iIntros "!>" (l) "[Hl _]". iExists l. iSplit; [done|].
    iApply stores_fupd. iApply (write with "Hl Hv"); [done|]. iIntros "Hl".
    iMod (freeze with "Hl") as "Hf". iModIntro. by iApply "HΦ".
  Qed.
End static.

Global Typeclasses Opaque str_frozen.
