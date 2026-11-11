(* This file is part of the copy of gpfsl that the model keeps, taken from
   gpfsl at the commit 48b7183f and distributed under its BSD licence
   (theories/gpfsl/LICENSE).
   It is the file of gpfsl with its imports renamed. *)
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Export ectx_lifting.

Notation iwp_fupd := program_logic.weakestpre.wp_fupd.
Notation iwp_value := program_logic.weakestpre.wp_value.
Notation iwp_mono := program_logic.weakestpre.wp_mono.
Notation iwp_wand := program_logic.weakestpre.wp_wand.
Notation iwp_bind := program_logic.weakestpre.wp_bind.
