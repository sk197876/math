(** Santilli (2019), proof of Theorems 5.4 and 5.6, pp. 1043–1045.
    Convert the bound at the ball radius to the Hölder bound
    at the distance from the base point, using the annuli of
    Lemma 3.6. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  MetricClosedBalls MetricDensityZeroUnions EuclideanLebesgueDimensions PolynomialFunctions PolynomialRepresentations
  RealPower.
From Santilli2019d Require Import ApproximateFunctionDifferentiability DyadicDensityRealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SetToFunctionHolderApproximation.
Variables (R : realType) (m l k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variables (A : set (X m)) (x : X m) (f : E m -> E l).
Variable P : PolynomialFunction (E m) (E l).
Variables (alpha b : R).
Local Notation error := (fun y : X m => mdist (f y : X l) (P y)).
Local Notation B r := (metric_closed_ball x r).
Local Notation power r := (real_power r (k%:R+alpha)).

Theorem mk2_10_12_holder_polynomial_from_radius_estimate :
  (0 < m)%N -> (0 < l)%N -> 0 < alpha <= 1 ->
  @santilli_2_3_density_zero R m (~` A) x ->
  (polynomial_degree P <= k)%N -> P x = f x -> 0 < b ->
  (forall eta : R, 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (L (B r `&` [set y | (b*power r < error y)%R]) <= (eta*r^+m)%:E)%E) ->
  @santilli_2_3_approximately_differentiable R m l A f x k alpha.
Proof.
move=> m0 l0 /andP[alpha0 alpha1] base_density degree_P Px b0 radius_error.
have k0 : 0 <= (k%:R:R) by rewrite ler0n.
have q0 : 0 < (k%:R+alpha) by lra.
have measure_L := @euclidean_lebesgue_is_measure R m.
have [e [e0 density_bad]] := @santilli_3_6_dyadic_density_real_power R (X m) m (k%:R+alpha)
  L x error b m0 q0 measure_L b0 radius_error.
split; first exact m0.
split; first exact l0.
split; first by rewrite (ltW alpha0) alpha1.
split; first exact base_density.
exists P; split; first exact degree_P.
split; first by move=> _.
split; first by move=> equal; rewrite equal ltxx in alpha0.
move=> _; exists e.
apply: (@metric_restricted_density_zero_subset R (X m) m L _ _ x measure_L _ density_bad).
move=> y [[_ y_x] large]; split; last exact y_x.
have dist0 : 0 < mdist x y.
  rewrite mdist_gt0; apply/eqP=> equal; exact: y_x (esym equal).
change (is_true (e*power (mdist x y) < error y)).
have power0 := real_power_strictly_positive (k%:R+alpha) dist0.
rewrite (metric_sym x y) !inner_metric_distanceE.
have same : mdist x y = N m (y-x) by rewrite metric_sym inner_metric_distanceE.
rewrite same in power0.
by move: large; rewrite /mkset (ltr_pdivlMr _ _ power0).
Qed.

End SetToFunctionHolderApproximation.
