(** Kolasiński, Lemma 9.17, equation (dg:on-X).
    The actual measurable gradient difference has a real
    square integral on the good base. Corollary 9.4 bounds
    this integral by the tilt of the containing cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm InnerNormInequalities FiniteNormContinuity RealNormUP EuclideanHomOperator EuclideanHomCompositionBound
  EuclideanLebesgueDimensions EllipticSystemForms HausdorffMeasure LipschitzUP BorelFunctionUP BorelFunctionBasic
  RealMetricBackground MeasureUP MeasureBasic MeasureSplit MeasureRestriction RestrictedIntegralIdentity
  CountablyMeasurableBasic MeasureIntegralUP MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurablePostcomposition MeasurableTotalBasic MeasureStepIntegralIdentification BVCurveMeasurable
  RestrictedFunctionMeasurability RestrictedAlmostEverywhere RadonBorelRegularity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.
From MK2 Require Import DecayFiniteGradientEnergy DecayFiniteNonnegativeIntegrals DecayGoodBaseGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodBaseEnergies.
Variables (R : realType) (m l Q : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation W0 := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation op := (@euclidean_operator_norm R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Variables (A : set (X m)) (C : set (X n)) (p : X n -> X m) (t : X n -> GA).
Variables (D : X m -> W0) (tilt : GB -> R) (V : set GB -> \bar R).
Local Notation W := (@set_varifold R n m C).
Local Notation mu := (measure_restrict Leb A).
Local Notation nu := (measure_restrict HK C).
Local Notation plane := (@approximate_tangent_plane R n m nu).
Local Notation bigtilt := (fun z : X n => Num.sqrt (2*Q%:R)*tilt (z, t z)).
Local Notation level f d := [set x | d < f x].
Local Notation squared f := (fun x => (f x)^+2).
Local Notation f := (fun x : X m => op (D x)).

Theorem mk2_9_17_good_base_energy_of_comparison (cap cap_tilt v : R) :
  (0 < Q)%N -> @is_locally_rectifiable_set R n m C -> is_metric_lipschitz_bound setT p 1 ->
  is_varifold V -> (V setT < +oo)%E -> (forall S, (W S <= V S)%E) ->
  measure_measurable Leb A -> (Leb A < +oo)%E -> 0 <= cap -> (forall x, A x -> NH (D x) <= cap) ->
  is_measure_measurable_function mu (partial_function_total D) ->
  (forall z, 0 <= tilt z) -> 0 <= cap_tilt -> (forall z, (tilt z)^+2 <= cap_tilt) ->
  @is_borel_function GB (real_line_metric R) (squared tilt) ->
  measure_almost_everywhere nu [set z | partial_function_graph plane z (t z)] ->
  is_measure_measurable_function nu (partial_function_total (bigtilt : X n -> real_line_metric R)) ->
  (forall e, 0 < e -> Leb ((A `&` level f e) `\` (p @` (C `&` level bigtilt e)))=0%E) ->
  is_measure_integral V (real_total_integrand (squared tilt)) v%:E ->
  exists a, 0 <= a /\ is_elliptic_gradient_square A D a /\ a <= 2 * m%:R*Q%:R*v.
Proof.
move=> Q0 rect_C lips is_V finite_V order measured_A finite_A cap0 bound measured_D
  tilt0 cap_tilt0 bounded_tilt borel_tilt tangent measured_bigtilt inclusion integral_V.
have is_W := @set_varifold_is_varifold R n m C rect_C.
have measure_W := varifold_measure is_W.
have measure_V := varifold_measure is_V.
have measure_mu := measure_restrict_is_measure LM A.
have measure_nu := measure_restrict_is_measure (@hausdorff_measure_is_measure R (X n) m) C.
have finite_W : (W setT < +oo)%E := le_lt_trans (order _) finite_V.
have finite_mu : (mu setT < +oo)%E by rewrite /measure_restrict setIT.
have finite_nu : (nu setT < +oo)%E.
  rewrite -(@set_varifold_weight R n m C rect_C) varifold_weightE.
  exact finite_W.
have count_mu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_mu) finite_mu.
have count_nu := finite_measurable_set_countably_measurable (measure_measurable_whole measure_nu) finite_nu.
have count_W := finite_measurable_set_countably_measurable (measure_measurable_whole measure_W) finite_W.
have count_V := finite_measurable_set_countably_measurable (measure_measurable_whole measure_V) finite_V.
have cont_op : continuous (fun F : W0 => (op F : real_line_metric R)).
  apply: (@seminorm_inner_bound_continuous R H _ _ op (euclidean_operator_norm_is_norm R m l).1 1 ler01)=> F.
  by rewrite mul1r; exact: euclidean_operator_le_hilbert_norm.
have measured_f := @measurable_total_borel_postcomposition R (X m) W0 (real_line_metric R) mu measure_mu
  D (fun F => op F) measured_D (continuous_borel_function cont_op).
have cont_sq : continuous (fun a : real_line_metric R => (a^+2 : real_line_metric R)).
  move=> a.
  have same : (fun b : real_line_metric R => (b^+2 : real_line_metric R)) =
      (fun b : real_line_metric R => (b*b : real_line_metric R)) by apply: funext=> b; rewrite expr2.
  rewrite same.
  exact: cvgM (@cvg_id _ (nbhs a)) (@cvg_id _ (nbhs a)).
have square_f := @measurable_total_borel_postcomposition R (X m) (real_line_metric R) (real_line_metric R)
  mu measure_mu _ (fun b => b^+2) measured_f (continuous_borel_function cont_sq).
have tilt_W := @borel_map_measure_measurable R GB (real_line_metric R) W (squared tilt) measure_W
  (radon_borel_regular measure_W (varifold_radon is_W)) borel_tilt.
have tilt_V := @borel_map_measure_measurable R GB (real_line_metric R) V (squared tilt) measure_V
  (radon_borel_regular measure_V (varifold_radon is_V)) borel_tilt.
have [a [a0 integral_A]] := @mk2_9_17_finite_gradient_energy R m l A D cap
  measured_A finite_A cap0 measured_D bound.
have I_A : is_measure_integral mu (real_total_integrand (squared (fun x => NH (D x)))) a%:E.
  exact: ((@restricted_integral_zero_extension_iff R (X m) Leb LM A _ _ measured_A).2 integral_A).
have f0 x : 0 <= f x := real_seminorm_nonnegative (euclidean_operator_norm_is_norm R m l).1 _.
have square_bound : measure_almost_everywhere mu [set x | (f x)^+2 <= cap^+2].
  apply/(restricted_almost_everywhere_iff Leb A).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _ Ax.
  exact: (@lerXn2r R 2 _ _ (f0 x) cap0 (le_trans (euclidean_operator_le_hilbert_norm _) (bound x Ax))).
have [b [_ integral_f]] := @mk2_9_17_finite_nonnegative_integral R (X m) mu (squared f) (cap^+2)
  measure_mu finite_mu (sqr_ge0 _) (@measurable_partial_real_embedding R (X m) mu measure_mu _ square_f)
  (fun _ => sqr_ge0 _) square_bound.
have [c [_ integral_W]] := @mk2_9_17_finite_nonnegative_integral R GB W (squared tilt) cap_tilt
  measure_W finite_W cap_tilt0 (@measurable_partial_real_embedding R GB W measure_W _ tilt_W)
  (fun _ => sqr_ge0 _) (measure_almost_everywhere_mono measure_W (fun z _ => bounded_tilt z)
     (measure_almost_everywhere_true measure_W)).
exists a; split; first exact a0.
split; first exact integral_A.
apply: (@mk2_9_17_good_base_integral_bound R m l Q A C p t f (fun x => D x) tilt V a b c v
  Q0 rect_C lips measure_V order count_mu count_nu count_W count_V tilt0 f0 borel_tilt tangent _ _ _
  inclusion _ I_A integral_f integral_W integral_V).
- by move=> e; exact: (@mk2_9_17_measurable_real_superlevels R (X m) mu f e measured_f).
- by move=> e; exact: (@mk2_9_17_measurable_real_superlevels R (X n) nu bigtilt e measured_bigtilt).
- by move=> e; split; [exact: (@mk2_9_17_measurable_real_superlevels R GB W (squared tilt) e tilt_W)|
    exact: (@mk2_9_17_measurable_real_superlevels R GB V (squared tilt) e tilt_V)].
exact: (measure_almost_everywhere_mono measure_mu (fun x _ => lexx (f x)) (measure_almost_everywhere_true measure_mu)).
Qed.

End DecayGoodBaseEnergies.
