(** Menne (2010), Lemma 3.2, pp. 379–380. The compactness
    theorem used in the contradiction applies in the positive
    dimensions of the statement. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Allard Require Import AllardCompactnessTheorem.
From Menne2010 Require Import ConeLowerBoundStatement ConeLowerBoundProof.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Theorem menne_3_2 (R : realType) : menne_3_2_statement R.
Proof.
apply: menne_3_2_of_positive_dimensional_compactness.
by move=> N [|k] // /andP[_ dim]; exact: (@allard_6_4 R N k dim).
Qed.
