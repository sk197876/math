(** Allard (1972), proof of 5.3, pp. 449–450.
    The ball comparison at a contracted centre gives a
    bound involving R - lambda |a|. Letting lambda decrease
    to zero gives the required bound at the limiting radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Allard Require Import AllardMonotonicityLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma allard_5_3_contracted_centre_limit (R : realType) (k : nat) (a D c M : R) :
  0 <= a < D -> 0 <= c ->
  (forall lambda : R, 0 < lambda < 1 -> c*(D-lambda*a)^+k <= M) ->
  c*D^+k <= M.
Proof.
move=> /andP [a0 aD] c0 estimate.
case: (eqVneq a 0)=> [a_zero|a_nonzero].
- have half : 0 < (1/2 : R) < 1 by apply/andP; split; lra.
  by have bound := estimate _ half; rewrite a_zero mulr0 subr0 in bound.
- have a_pos : 0 < a by rewrite lt_def a_nonzero a0.
  pose r := D-a/2.
  have r0 : 0 < r by rewrite /r; lra.
  have rD : r < D by rewrite /r; lra.
  apply: (@allard_power_left_limit R c M r D k c0 r0 rD)=> s rs sD.
  pose lambda := (D-s)/a.
  have lambda01 : 0 < lambda < 1.
    apply/andP; split.
    + by rewrite /lambda divr_gt0 ?subr_gt0.
    + rewrite /lambda ltr_pdivrMr // mul1r.
      by move: rs; rewrite /r; lra.
  have equal : D-lambda*a = s.
    rewrite /lambda divfK ?gt_eqF //; lra.
  by have bound := estimate lambda lambda01; rewrite equal in bound.
Qed.
