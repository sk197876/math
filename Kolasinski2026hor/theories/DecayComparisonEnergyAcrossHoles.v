(** Kolasiński, Lemma 9.17, equations (dg:on-X) and (dg:off-X).
    Add the integral over the holes to the good-base estimate,
    using the two Lipschitz bounds on the derivative fields. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom InnerMetric
  InnerNorm InnerNormInequalities EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure
  MeasureSubsetIntegral SubsetIntegralUpperConstant NestedSubsetIntegralDifference SummableRealFunctionUP PartialFunctionUP
  PartialFunctionBasic EuclideanHomOperator EuclideanHomCompositionBound LipschitzUP MeasureRestriction
  MeasurableFunctionUP RestrictedFunctionMeasurability EllipticSystemForms.
From MK2 Require Import DecayActualLipschitzGradient DecayFiniteGradientEnergy EnergyHessianMeasuredFields.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonEnergyAcrossHoles.
Variables (R : realType) (m l : nat).
Local Notation IP := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm IP).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation W := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variables (U E : set X) (Dg Dv : X -> W).
Local Notation G := (U `&` E).
Local Notation D := (U `\` E).
Local Notation root := (Num.sqrt (m%:R:R)).
Local Notation energy := (real_total_integrand (fun x : X => (NH (Dg x-Dv x))^+2)).

Theorem mk2_9_17_comparison_energy_across_holes (a b mass : R) :
  (0 < m)%N -> measure_measurable Leb U -> measure_measurable Leb E -> Leb D=mass%:E ->
  (forall x, U x -> NH (Dg x) <= root /\ NH (Dv x) <= root) ->
  is_measure_subset_integral Leb U energy a%:E -> is_measure_subset_integral Leb G energy b%:E ->
  a <= b+4 * m%:R*mass.
Proof.
move=> dim measured_U measured_E mass_D bound I_U I_G.
have cut_eq : U `\` G = D.
  apply/seteqP; split=> x.
  - by move=> [Ux off]; split=> // Ex; apply: off; split.
  move=> [Ux off]; split; first exact Ux.
  by move=> [_ Ex]; exact: off Ex.
have missing := @nested_subset_integral_finite_difference R X Leb energy G U b a LM (fun _ hx => hx.1) I_G I_U.
rewrite cut_eq in missing.
have measured_D := @measure_measurable_difference R X Leb LM U E measured_U measured_E.
have constant0 : (0:R) < 4 * m%:R by rewrite mulr_gt0 ?ltr0n.
have below x v : D x -> partial_function_graph energy x v -> (v <= (4 * m%:R)%:E)%E.
  move=> [Ux _] /real_total_integrand_graph <-; rewrite lee_fin.
  have [slope_g slope_v] := bound x Ux.
  have difference := inner_norm_triangle IP (Dg x) (-Dv x).
  rewrite inner_normN in difference.
  have cap := le_trans difference (lerD slope_g slope_v).
  have double : root+root = 2*root by ring.
  rewrite double in cap.
  have squared := @lerXn2r R 2 _ _ (inner_norm_nonnegative IP _) (le_trans (inner_norm_nonnegative IP _) cap) cap.
  rewrite exprMn (sqr_sqrtr (ler0n R m)) in squared.
  have four : (2:R)^+2=4 by rewrite expr2; ring.
  by rewrite four in squared.
have result := @subset_integral_positive_constant_upper_bound R X Leb LM D energy (a-b)%:E (4 * m%:R)
  measured_D constant0 below missing.
by rewrite mass_D -EFinM lee_fin lerBlDr addrC in result.
Qed.

End DecayComparisonEnergyAcrossHoles.

Section DecayComparisonEnergyOnBall.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm HP).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation W := (inner_metric_space HP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variables (U E : set (X m)) (g : X m -> X l) (Dv : X m -> W).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Local Notation mu := (measure_restrict Leb U).
Local Notation root := (Num.sqrt (m%:R:R)).
Local Notation G := (U `&` E).
Local Notation D := (fun x : X m => (Dg x-Dv x:W)).

Theorem mk2_9_17_comparison_energy_on_ball (b mass : R) :
  (0 < m)%N -> measure_measurable Leb U -> measure_measurable Leb E -> (Leb U < +oo)%E ->
  Leb (U `\` E)=mass%:E -> is_metric_lipschitz_bound setT g 1 ->
  is_measure_measurable_function mu (partial_function_total Dv) ->
  (forall x, U x -> @euclidean_operator_norm R m l (Dv x) <= 1) ->
  is_elliptic_gradient_square G D b ->
  exists a, 0 <= a /\ is_elliptic_gradient_square U D a /\ a <= b+4 * m%:R*mass.
Proof.
move=> dim measured_U measured_E finite_U mass_D lip_g measured_v bound_v integral_G.
have [measured_g [_ [_ bound_g]]] := @mk2_9_19_lipschitz_gradient_data R m l g 1 lip_g.
have restricted := @measurable_function_for_restricted_measure R (X m) W Leb LM U _ measured_g.
have measured := @mk2_6_16_measurable_hom_subtract R m l (X m) mu (measure_restrict_is_measure LM U)
  _ _ restricted measured_v.
have root0 : 0 <= root := sqrtr_ge0 _.
have hilbert_cap (Z : W) : euclidean_operator_norm Z <= 1 -> NH Z <= root.
  move=> small; apply: le_trans (euclidean_hilbert_le_dimension_operator_norm Z) _.
  by have h := @ler_wpM2l R root root0 _ _ small; rewrite mulr1 in h.
have caps x : U x -> NH (Dg x) <= root /\ NH (Dv x) <= root.
  move=> Ux; split; [exact: hilbert_cap _ (bound_g x)|exact: hilbert_cap _ (bound_v x Ux)].
have bound x : U x -> NH (D x) <= root+root.
  move=> in_U; have [hg hv] := caps x in_U.
  apply: le_trans (inner_norm_triangle HP (Dg x) (-Dv x)) _.
  by rewrite inner_normN; exact: lerD hg hv.
have [a [a0 integral_U]] := @mk2_9_17_finite_gradient_energy R m l U D (root+root)
  measured_U finite_U (addr_ge0 root0 root0) measured bound.
have compare := @mk2_9_17_comparison_energy_across_holes R m l U E (fun x => Dg x) Dv a b mass
  dim measured_U measured_E mass_D caps integral_U integral_G.
by exists a; split=> //; split.
Qed.

End DecayComparisonEnergyOnBall.
