(** Kolasiński, Lemma 9.17, eq:dg:on-X. Apply 9.4 to the
    good base and use domination by the containing varifold cut. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanHomInnerCharts EuclideanHomOperator HomOperatorNorm
  HomInner EuclideanLebesgueDimensions HausdorffMeasure LipschitzUP BorelFunctionUP RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialExtendedOrderLoci
  CountablyMeasurableUP SummableRealFunctionUP SummableRealArithmetic RealPower RealPowerNaturalHausdorff.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.
From MK2 Require Import ComparisonVarifoldMoment ComparisonDistributionIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodBaseGradient.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Variables (A : set (X k)) (C : set (X n)) (p : X n -> X k) (t : X n -> GA).
Variables (f : X k -> R) (G : X k -> H) (tilt : GB -> R) (V : set GB -> \bar R).
Local Notation W := (@set_varifold R n k C).
Local Notation mu := (measure_restrict Leb A).
Local Notation nu := (measure_restrict HK C).
Local Notation plane := (@approximate_tangent_plane R n k nu).
Local Notation g := (fun z : X n => Num.sqrt (2*Q%:R)*tilt (z, t z)).
Local Notation level f d := [set x | d < f x].
Local Notation squared f := (fun x => (f x)^+2).
Local Notation I mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem mk2_9_17_good_base_integral_bound (a b c d : R) :
  (0 < Q)%N -> @is_locally_rectifiable_set R n k C -> is_metric_lipschitz_bound setT p 1 ->
  is_measure V -> (forall S, (W S <= V S)%E) ->
  measure_countably_measurable mu setT -> measure_countably_measurable nu setT ->
  measure_countably_measurable W setT -> measure_countably_measurable V setT ->
  (forall z, 0 <= tilt z) -> (forall x, 0 <= f x) ->
  @is_borel_function GB (real_line_metric R) (squared tilt) ->
  measure_almost_everywhere nu [set z | partial_function_graph plane z (t z)] ->
  (forall e, measure_measurable mu (level f e)) -> (forall e, measure_measurable nu (level g e)) ->
  (forall e, measure_measurable W (level (squared tilt) e) /\ measure_measurable V (level (squared tilt) e)) ->
  (forall e, 0 < e -> Leb ((A `&` level f e) `\` (p @` (C `&` level g e))) = 0%E) ->
  measure_almost_everywhere mu [set x | @euclidean_operator_norm R k l (G x) <= f x] ->
  I mu (squared (fun x => NH (G x))) a -> I mu (squared f) b ->
  I W (squared tilt) c -> I V (squared tilt) d -> a <= 2*k%:R*Q%:R*d.
Proof.
move=> Q0 rect_C lips measure_V order count_mu count_nu count_W count_V tilt0 f0 borel_tilt
  tangent measured_f measured_g measured_tilt inclusion opnorm I_G I_f I_W I_V.
have dim : (k <= n)%N := leq_addr _ _.
have measure_mu := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R k) A.
have measure_W := varifold_measure (@set_varifold_is_varifold R n k C rect_C).
have b_scaled := @real_total_integral_scale R (X k) mu measure_mu _ _ (k%:R) I_f.
have first : a <= k%:R*b.
  rewrite -lee_fin; apply: (@measure_integral_monotone R (X k) mu measure_mu _ _ _ _ I_G b_scaled).
  apply: (measure_almost_everywhere_mono measure_mu _ opnorm)=> x bound.
  exists ((NH (G x))^+2)%:E, (k%:R*(f x)^+2)%:E; split; first by rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin.
  have [_ hilbert] := @hom_operator_norm_comparison R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k) (G x).
  have norms : NH (G x) = hom_norm (IP k) (IP l) (@coordinate_basisP R k) (G x).
    apply: inner_norm_value (inner_norm_nonnegative _ _) _.
    by rewrite /hom_norm inner_norm_sqr.
  have operator_bound : @euclidean_operator_norm R k l (G x) <= f x := bound.
  have vector_bound : NH (G x) <= Num.sqrt (k%:R)*f x.
    rewrite norms.
    exact: le_trans hilbert (@ler_wpM2l R (Num.sqrt (k%:R)) (sqrtr_ge0 _) _ _ operator_bound).
  have size := @lerXn2r R 2 _ _ (inner_norm_nonnegative _ _) (mulr_ge0 (sqrtr_ge0 _) (f0 x)) vector_bound.
  have factor : (Num.sqrt (k%:R)*f x)^+2 = k%:R*(f x)^+2 by rewrite exprMn sqr_sqrtr ?ler0n.
  by rewrite factor in size.
have real_square (u : R) : 0 <= u -> real_power u 2 = u^+2.
  exact: (@real_power_natural_exponent R u 2).
have I_f' : I mu (fun x => real_power (f x) 2) b.
  apply: (@measure_integral_graph_equivalent R (X k) mu _ _ _ _ I_f)=> x y.
  by rewrite !real_total_integrand_graph real_square.
have I_W' : I W (fun z => real_power (tilt z) 2) c.
  apply: (@measure_integral_graph_equivalent R GB W _ _ _ _ I_W)=> z y.
  by rewrite !real_total_integrand_graph real_square.
have power_borel : @is_borel_function GB (real_line_metric R) (fun z => real_power (tilt z) 2).
  have same : (fun z : GB => real_power (tilt z) 2) = squared tilt.
    by apply: funext=> z; exact: real_square (tilt0 z).
  by rewrite same.
have second := @mk2_9_4_comparison_varifold_moment R k n Q A C p t f tilt 2 b c dim Q0
  (ltr0n R 2) rect_C lips count_mu count_nu tilt0 f0 power_borel tangent measured_f measured_g inclusion I_f' I_W'.
have Qscale : (0:R) <= 2*Q%:R by rewrite mulr_ge0 ?ler0n.
rewrite divff ?pnatr_eq0 // (real_power_one_exponent Qscale) in second.
have third := @mk2_9_4_integral_comparison_from_superlevels R GB GB W V (squared tilt) (squared tilt) c%:E d%:E
  measure_W measure_V count_W count_V (fun _ => sqr_ge0 _) (fun _ => sqr_ge0 _)
  (fun e => (measured_tilt e).1) (fun e => (measured_tilt e).2) I_W I_V (fun e _ => order _).
rewrite lee_fin in third.
have k0 : (0:R) <= k%:R := ler0n R k.
have combined := le_trans first (@ler_wpM2l R (k%:R) k0 _ _
  (le_trans second (@ler_wpM2l R (2*Q%:R) Qscale _ _ third))).
have reorder : k%:R*((2*Q%:R)*d) = 2*k%:R*Q%:R*d by ring.
by rewrite reorder in combined.
Qed.

End DecayGoodBaseGradient.
