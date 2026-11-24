(* Lemmas that are about no part of the engine: lists, paths, numbers and
   the like, stated over the standard library alone. A track that needs
   one looks for it first (`sh lemmas.sh word`), and writes it here and
   not in its own file where it is general, so that the next track finds
   it. This file imports nothing of the proof, so every file may import
   it. *)
From Stdlib Require Import List Bool Arith.
Import ListNotations.
