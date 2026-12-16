(** Kolasiński, Lemma 10.11. The small-ball estimate with
    radius threshold and the dyadic annuli imply Santilli's
    approximate Taylor condition on the original base set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  MetricClosedBalls MetricDensityZeroUnions EuclideanLebesgueDimensions PolynomialFunctions PolynomialRepresentations.
From Santilli2019d Require Import ApproximateFunctionDifferentiability.
From MK2 Require Import SetToFunctionDyadicDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SetToFunctionApproximation.
Variables (R : realType) (m l k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variables (A : set (X m)) (x : X m) (f : E m -> E l).
Variable P : PolynomialFunction (E m) (E l).
Local Notation error := (fun y : X m => mdist (f y : X l) (P y)).
Local Notation B r := (metric_closed_ball x r).

Theorem mk2_10_11_approximate_polynomial_from_radius_estimate :
  (0 < m)%N -> (0 < l)%N -> @santilli_2_3_density_zero R m (~` A) x ->
  (polynomial_degree P <= k)%N -> P x = f x ->
  (forall e eta : R, 0 < e -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (L (B r `&` [set y | (e*r^+k < error y)%R]) <= (eta*r^+m)%:E)%E) ->
  @santilli_2_3_approximately_differentiable R m l A f x k 0.
Proof.
move=> m0 l0 density degree_P Px radius_error.
split=> //; split=> //; split; first by rewrite lexx ler01.
split=> //; exists P; split=> //; split; first by move=> _.
split; last by rewrite ltxx.
move=> _ e e0.
have measure_L := @euclidean_lebesgue_is_measure R m.
have density_bad := @mk2_10_11_dyadic_error_density R (X m) m k L x error m0 measure_L radius_error e e0.
apply: (@metric_restricted_density_zero_subset R (X m) m L _ _ x measure_L _ density_bad).
move=> y [[_ y_x] large]; split=> //.
have dist0 : 0 < mdist x y.
  by rewrite mdist_gt0 eq_sym; apply/eqP.
change (is_true (e*(mdist x y)^+k < error y)).
rewrite (metric_sym x y) !inner_metric_distanceE.
have hpow : 0 < (N m (y-x))^+k by apply: exprn_gt0; rewrite -inner_metric_distanceE metric_sym.
by move: large; rewrite /mkset (ltr_pdivlMr _ _ hpow).
Qed.

End SetToFunctionApproximation.
