(** Allard (1972), use of 3.4 in 5.5(1), p. 451.
    The inner-product metric and its norm metric induce
    the same closed balls and hence the same densities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness NormMetric MetricClosedBalls MetricDensities PartialFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section MetricDensityRepresentation.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation F := (real_norm_metric_space (inner_norm_real_norm IP)).
Variables (a : X) (mu : set X -> \bar R).

Lemma allard_ball_density_inner_norm :
  @metric_ball_density R F k mu a = @metric_ball_density R X k mu a.
Proof.
apply: funext=> r; rewrite /metric_ball_density.
have same : @metric_closed_ball R F a r = @metric_closed_ball R X a r.
  by apply/seteqP; split=> x; rewrite /metric_closed_ball /=
    real_norm_metric_distanceE inner_metric_distanceE.
by rewrite same.
Qed.

Lemma allard_density_graph_inner_norm d :
  partial_function_graph (@metric_density R F k mu) a d <->
  partial_function_graph (@metric_density R X k mu) a d.
Proof.
by rewrite !metric_density_graph /upper_metric_density /lower_metric_density
  allard_ball_density_inner_norm.
Qed.

End MetricDensityRepresentation.
