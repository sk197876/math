(** Federer (1969), 5.2.4, p. 538, the spatial estimate for a
    fixed segment parameter. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets
  constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm NormMetric RealNormUP AffineDilation EuclideanLebesgueDimensions
  ExtendedRealOrderTopology MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral PartialFunctionBasic SummableRealFunctionUP MeasurableFunctionUP
  SobolevDilatedSquareIntegral SobolevSquareIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_contracted_spatial_mean]: the second and third
    inequalities in the remainder estimate of Federer 5.2.4, p. 538.
    The Schwarz bound on the ball, followed by positive affine change
    of variables, gives the factor (s^{-m/2}) when (s=1-t>0). *)
Lemma sobolev_contracted_spatial_mean (R : realType) m
    (b : inner_metric_space (@euclidean_inner_productP R m))
    (r s M a : R) (g : inner_metric_space (@euclidean_inner_productP R m) -> R) :
  let L := @euclidean_lebesgue_measure R m in
  let A := [set x | inner_norm (@euclidean_inner_productP R m) (x-b) < r] in
  let B := [set x | inner_norm (@euclidean_inner_productP R m) (x-b) < s*r] in
  let F := @affine_dilation R (R_n R m) b s in
  let mu := measure_restrict L A in
  0 < r -> 0 < s <= 1 -> L A = M%:E ->
  measure_measurable L A -> measure_measurable L B ->
  is_measure_measurable_function L (real_total_integrand (fun x => (g x)^+2)) ->
  (forall x, 0 <= g x) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (g (F x) : real_norm_metric_space (scalar_absolute_value_norm R)))) ->
  is_measure_subset_integral L A (real_total_integrand (fun x => (g x)^+2)) (a^+2)%:E ->
  exists J : R,
    is_measure_integral mu (real_total_integrand (fun x => g (F x))) J%:E /\
    0 <= J <= Num.sqrt M * ((Num.sqrt (s^+m))^-1 * `|a|).
Proof.
move=> L A B F mu hr hs hM hA hB hMeas hg hF hi.
pose X := inner_metric_space (@euclidean_inner_productP R m).
have [c [hc /andP [hc0 hcLe]]] :=
  @sobolev_dilated_nonnegative_integral_bound R m b r s
    (fun x => (g x)^+2) (a^+2) hr hs hA hB hMeas (fun x => sqr_ge0 (g x)) hi.
have hm := @measure_restrict_is_measure R X L (euclidean_lebesgue_is_measure R m) A.
have hMass : mu setT = M%:E by rewrite /mu /measure_restrict setIT.
have [J [hJ /andP [hJ0 hJLe]]] := @sobolev_finite_measure_schwarz R X
  mu hm M c (fun x => g (F x)) hMass hc0 (fun x => hg _) hF hc.
exists J; split; first exact hJ.
rewrite hJ0 /=; apply: le_trans hJLe _.
apply: (ler_wpM2l (sqrtr_ge0 M)).
have hsM : 0 <= s^+m := exprn_ge0 m (ltW (andP hs).1).
have hInv : 0 <= (s^+m)^-1 by rewrite invr_ge0.
have h := ler_wsqrtr hcLe.
by rewrite (@sqrtrM R _ _ hInv) (sqrtrV hsM) sqrtr_sqr in h.
Qed.
