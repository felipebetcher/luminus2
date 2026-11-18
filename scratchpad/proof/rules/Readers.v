(* One rule text, two readers.

   A rule of typing is written once, over `Typing`, and run by the
   kernel, to confirm the piece that is there, and by the elaborator, to
   write it. Here a rule text is data: a tree whose steps are what the
   text may do through `Typing` and the context, and whose continuations
   receive only what both readers give alike: the term a part stands
   for, a value, an answer. It never sees which reader runs it.

   - `Part`: a part asked, with the binders the text opened and the type
     expected; the text receives the term the part stands for and its
     type.
   - `Argument`: a part given to a function, against its parameter; the
     text receives its value.
   - `Level`: a part that is a level, evaluated and not typed.
   - `Result`: a part that is the type of the branches; it may be left
     out, and then it is the type expected.
   - `Consult`: any other question, through the context: `Equal`,
     `IsSort`, the head of a value.

   The kernel reads a text on the term it is shown (`ktype`). The
   elaborator reads it on what was written (`etype`) and writes, of each
   part, a term; the term it hands on has those parts. The elaborator's
   own part is what it does differently at each step:
   - a part whose elaboration waits is postponed: a cell stands for it,
     filled later by the same elaboration, and the term handed on holds
     the cell's value read back (`quote (eval w)`);
   - a level left out is what the language gives it;
   - a result left out is the type expected, read back;
   - an answer of the context is found with the cells not filled yet;
   - some kinds are its own (`own`): names, blanks, numbers.

   - `two_readers`: what the elaborator writes by a text, with a type,
     the kernel confirms by the same text with that type, given what is
     asked of the elaborator's own part (the hypotheses of the section):
     `own_confirmed`, `postponed_confirmed`, `quote_eval`, `blank_result`,
     `stable`. Nothing is asked of a level left out.
   - `stable_is_needed`, `postponed_is_needed`: each of the two that is
     about the shared texts cannot be dropped: where it fails, a text
     exists whose readers disagree.

   What is assumed:
   - a value here is a value up to its read-back: two values that read
     back to one term are one value (`quote_eval` holds of them, not of
     handles: terms/ shows two handles with one read-back). So a text
     must not tell apart two values with one read-back: it sees a value
     only through its kind, its data, its parts and what a closure gives.
     A text that compares handles for equality, other than as a shortcut
     whose two branches agree, is outside the theorem;
   - values are compared after the elaborator's cells are filled, as the
     engine reads a value through its filled cells;
   - what every answer passes (`fits`) is one test for both readers, the
     elaborator's told and checked before the term is handed on.
   `postponed_confirmed` is, for terms as the engine makes them, the
   kernel confirming the argument with its filled cells written in place
   (terms/): a substitution of holes, not a step of computing. *)
From Stdlib Require Import List.
Import ListNotations.
Set Warnings "-register-all".


Section Readers.
Variables value question answer : Type.

(* A term: its kind and its parts. *)
Inductive tm := Node (kind : nat) (parts : list tm).

Inductive text :=
  | Give (type_ : value)
  | Part (i : nat) (opened : list value) (expected : option value) (k : tm -> value -> text)
  | Argument (i : nat) (parameter : value) (k : value -> text)
  | Level (i : nat) (k : value -> text)
  | Result (i : nat) (k : value -> text)
  | Consult (q : question) (k : answer -> text).

(* The text of each kind both readers share: written once. *)
Variable shared : nat -> option text.
Variable eval : tm -> value.
Variable quote : value -> tm.
(* What every answer passes, against the type expected; what a type's
   type is (a sort). *)
Variable fits : value -> option value -> Prop.
Variable sort : value -> Prop.
(* The context as each reader finds it. *)
Variables kanswer eanswer : question -> option answer.

(* ------------------------------------------------------------ the kernel *)

Inductive ktype : tm -> list value -> option value -> value -> Prop :=
  | ktype_node k ps u e t v :
      shared k = Some t -> kreads ps u e t v -> fits v e -> ktype (Node k ps) u e v
with kreads : list tm -> list value -> option value -> text -> value -> Prop :=
  | kreads_give ps u e v : kreads ps u e (Give v) v
  | kreads_part ps u e i u' e' k p t v :
      nth_error ps i = Some p -> ktype p (u ++ u') e' t -> kreads ps u e (k p t) v -> kreads ps u e (Part i u' e' k) v
  | kreads_argument ps u e i x k p t v :
      nth_error ps i = Some p -> ktype p u (Some x) t -> kreads ps u e (k (eval p)) v -> kreads ps u e (Argument i x k) v
  | kreads_level ps u e i k p v :
      nth_error ps i = Some p -> kreads ps u e (k (eval p)) v -> kreads ps u e (Level i k) v
  | kreads_result ps u e i k p t v :
      nth_error ps i = Some p -> ktype p u None t -> sort t -> kreads ps u e (k (eval p)) v -> kreads ps u e (Result i k) v
  | kreads_consult ps u e q k a v :
      kanswer q = Some a -> kreads ps u e (k a) v -> kreads ps u e (Consult q k) v.

(* -------------------------------------------------------- the elaborator *)

(* Its own rules, of its own kinds: what each writes and its type. *)
Variable own : tm -> list value -> option value -> tm -> value -> Prop.
(* A part left out, and the level the language gives one. *)
Variable blank : tm -> bool.
Variable level_of : tm -> tm.

Inductive etype : tm -> list value -> option value -> tm -> value -> Prop :=
  | etype_shared k ps u e t ws v ps' :
      shared k = Some t -> ereads ps u e t ws v -> fits v e ->
      (forall i w, In (i, w) ws -> nth_error ps' i = Some w) ->
      etype (Node k ps) u e (Node k ps') v
  | etype_own s u e w v : own s u e w v -> etype s u e w v
with ereads : list tm -> list value -> option value -> text -> list (nat * tm) -> value -> Prop :=
  | ereads_give ps u e v : ereads ps u e (Give v) [] v
  | ereads_part ps u e i u' e' k s w t ws v :
      nth_error ps i = Some s -> etype s (u ++ u') e' w t -> ereads ps u e (k w t) ws v ->
      ereads ps u e (Part i u' e' k) ((i, w) :: ws) v
  | ereads_argument ps u e i x k s w t ws v :
      nth_error ps i = Some s -> etype s u (Some x) w t -> ereads ps u e (k (eval w)) ws v ->
      ereads ps u e (Argument i x k) ((i, w) :: ws) v
  (* Postponed: the text goes on with the cell, whose value, once filled
     by the same elaboration, is the argument's; the term handed on holds
     that value read back. *)
  | ereads_postponed ps u e i x k s w t ws v :
      nth_error ps i = Some s -> etype s u (Some x) w t -> ereads ps u e (k (eval w)) ws v ->
      ereads ps u e (Argument i x k) ((i, quote (eval w)) :: ws) v
  | ereads_level ps u e i k s ws v :
      nth_error ps i = Some s ->
      ereads ps u e (k (eval (if blank s then level_of s else s))) ws v ->
      ereads ps u e (Level i k) ((i, if blank s then level_of s else s) :: ws) v
  | ereads_result ps u e i k s w t ws v :
      nth_error ps i = Some s -> blank s = false -> etype s u None w t -> sort t ->
      ereads ps u e (k (eval w)) ws v -> ereads ps u e (Result i k) ((i, w) :: ws) v
  | ereads_result_left_out ps u e i k s x ws v :
      nth_error ps i = Some s -> blank s = true -> e = Some x ->
      ereads ps u e (k x) ws v -> ereads ps u e (Result i k) ((i, quote x) :: ws) v
  | ereads_consult ps u e q k a ws v :
      eanswer q = Some a -> ereads ps u e (k a) ws v -> ereads ps u e (Consult q k) ws v.

Scheme etype_mut := Induction for etype Sort Prop with ereads_mut := Induction for ereads Sort Prop.

(* ------------------------------------------- the elaborator's own part *)

Section Obligations.
(* Each rule of its own kinds writes what the kernel confirms. *)
Hypothesis own_confirmed : forall s u e w v, own s u e w v -> ktype w u e v.
(* A postponed argument, read back from its value, is confirmed against
   its parameter: subject reduction, for the value read back. *)
Hypothesis postponed_confirmed :
  forall w u x t, ktype w u (Some x) t -> exists t', ktype (quote (eval w)) u (Some x) t'.
(* A value read back evaluates to itself. *)
Hypothesis quote_eval : forall x, eval (quote x) = x.
(* A type expected, read back, is a type. *)
Hypothesis blank_result : forall u x, exists t, ktype (quote x) u None t /\ sort t.
(* What the elaborator found of the context, the kernel finds: an answer
   found with cells empty stays the answer once they are filled. *)
Hypothesis stable : forall q a, eanswer q = Some a -> kanswer q = Some a.

Theorem two_readers : forall s u e w v, etype s u e w v -> ktype w u e v.
Proof.
  apply (etype_mut
    (fun s u e w v _ => ktype w u e v)
    (fun ps u e t ws v _ => forall ps', (forall i w, In (i, w) ws -> nth_error ps' i = Some w) -> kreads ps' u e t v));
    intros.
  - econstructor; eauto.
  - eapply own_confirmed; eauto.
  - constructor.
  - econstructor; [apply H1; left; reflexivity | eauto |]. apply H0. intros. apply H1. right. auto.
  - econstructor; [apply H1; left; reflexivity | eauto |]. apply H0. intros. apply H1. right. auto.
  - destruct (postponed_confirmed _ _ _ _ H) as [t' K].
    econstructor; [apply H1; left; reflexivity | exact K |]. rewrite quote_eval. apply H0. intros. apply H1. right. auto.
  - econstructor; [apply H0; left; reflexivity |]. apply H. intros. apply H0. right. auto.
  - econstructor; [apply H1; left; reflexivity | eauto | auto |]. apply H0. intros. apply H1. right. auto.
  - destruct (blank_result u x) as [t [K S]].
    econstructor; [apply H0; left; reflexivity | exact K | exact S |]. rewrite quote_eval. apply H. intros. apply H0. right. auto.
  - econstructor; [apply stable; eauto |]. auto.
Qed.

End Obligations.

(* ---------------------------------------------- what cannot be dropped *)

(* A kind whose text consults the context, and gives a type only where
   it finds the answer it found in the elaborator; elsewhere it asks a
   part the piece does not have. *)
Section Needed.
Hypothesis answer_dec : forall a b : answer, {a = b} + {a <> b}.

Definition consulting q a v := Consult q (fun a' => if answer_dec a' a then Give v else Part 0 [] None (fun _ _ => Give v)).

Theorem stable_is_needed k q a v u :
  shared k = Some (consulting q a v) -> fits v None ->
  eanswer q = Some a -> kanswer q <> Some a ->
  etype (Node k []) u None (Node k []) v /\ ~ ktype (Node k []) u None v.
Proof.
  intros S F E K. split.
  - apply (etype_shared k [] u None _ [] v [] S); [| exact F | intros i0 w0 []].
    eapply ereads_consult; [exact E |]. destruct (answer_dec a a); [constructor | contradiction].
  - intros T. inversion T as [k' ps u' e t v' S' R F']; subst. rewrite S in S'. inversion S'; subst.
    inversion R as [| | | | |ps0 u0 e0 q0 k0 a0 v0 A0 R0]; subst.
    destruct (answer_dec a0 a) as [->|N]; [contradiction |].
    inversion R0 as [|ps1 u1 e1 i1 u1' e1' k1 p1 t1 v1 P1| | | |]; subst. discriminate.
Qed.

Definition passing x v := Argument 0 x (fun _ => Give v).

(* Where the kernel does not confirm an argument read back from its
   value, a call that postponed it is written and not confirmed. *)
Theorem postponed_is_needed k s u x w t v :
  shared k = Some (passing x v) -> fits v None ->
  etype s u (Some x) w t -> (forall t', ~ ktype (quote (eval w)) u (Some x) t') ->
  etype (Node k [s]) u None (Node k [quote (eval w)]) v /\ ~ ktype (Node k [quote (eval w)]) u None v.
Proof.
  intros S F E N. split.
  - apply (etype_shared k [s] u None _ [(0, quote (eval w))] v [quote (eval w)] S); [| exact F |].
    + eapply ereads_postponed; [reflexivity | exact E | constructor].
    + simpl. intros i w' [I|[]]. inversion I; subst. reflexivity.
  - intros T. inversion T as [k' ps u' e t0 v' S' R F']; subst. rewrite S in S'. inversion S'; subst.
    inversion R as [| |ps0 u0 e0 i0 x0 k0 p0 t1 v0 P0 K0| | |]; subst. simpl in P0. inversion P0; subst.
    apply (N t1). auto.
Qed.

End Needed.

End Readers.
