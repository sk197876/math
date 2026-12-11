(** Federer (1969), 4.2.28, p. 433. Exact restriction actions
    for a unit orientation representation, and transport of
    the cut test integrals to the original current domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  ExteriorGrading AlternatingPairing InnerOwnNormTopology CurrentDomain
  CurrentSpaces CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentAlmostUnitRepresentationVariation CurrentPositiveUnitRepresentation
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral MeasureDensityTransfer
  OpenSubspaceMeasure SubspaceBorelRegularMeasure MeasureRestriction
  MeasurePushforward
  InjectivePushforwardIntegral CovariantMeasureImage RestrictedIntegralIdentity
  RealSubsetIntegralGraph
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockCutAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation V := (exterior_power X m).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation UT := (current_domain R n W).
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation Tests := (@current_test_space R h2 n W hW m).
Local Notation action := (@current_value R h2 n W hW m).
Local Notation eval := (@current_test_value R h2 n W hW m).
Variable T : CT.
Hypothesis hT : @is_integration_representable_current R h2 n m W hW T.
Local Notation variation := (@NormalisedCurrent.measure R h2 n m W hW T hT).
Local Notation theta :=
  (@NormalisedCurrent.auxiliary_density R h2 n m W hW T hT).

(** Source for [analytic_block_unit_representation_restriction_action]:
    the cut in Federer 4.2.28, p. 433 is the actual measurable
    restriction of 4.1.7, p. 356. For a unit orientation density
    its action is exactly the test integral over the cut. *)
Lemma analytic_block_unit_representation_restriction_action
    (gamma : set UT -> \bar R) (xi : UT -> V)
    (A : set UT) (hA : measure_measurable variation A) (phi : Tests) :
  @is_current_integration_representation R h2 n m W hW T gamma xi ->
  measure_almost_everywhere gamma [set x |
    @current_vector_mass R h2 n m (xi x) = 1] ->
  is_measure_subset_integral gamma A
    (real_total_integrand (fun x => pairing (xi x) (eval phi (set_val x))))
    (action (@current_measurable_restriction R h2 n m W hW T hT A hA) phi)%:E.
Proof.
move=> hRep hUnit.
have eGamma := @current_almost_unit_representation_variation
  R h2 n m W hW T gamma xi hRep hUnit hT.
have hRep1 : @is_current_integration_representation R h2 n m W hW T gamma
    (fun x => 1 *: xi x).
  have -> : (fun x => 1 *: xi x) = xi by apply: funext=> x; rewrite scale1r.
  exact hRep.
have hDensity := @current_positive_unit_density_agreement
  R h2 n m W hW gamma xi 1 ltr01 T hRep1 hUnit hT.
have hm := distribution_representation_measure hRep.
have hAction := @current_measurable_restriction_action R h2 n m W hW
  T hT A hA phi.
rewrite eGamma in hDensity hAction.
pose F x := pairing (theta x) (eval phi (set_val x)).
pose G x := pairing (xi x) (eval phi (set_val x)).
have hAgree : measure_almost_equal gamma (real_total_integrand F)
    (real_total_integrand G).
  apply: (@measure_almost_everywhere_mono R UT gamma hm _ _ _ hDensity).
  move=> x hx; exists (G x)%:E; split; rewrite real_total_integrand_graph //.
  by rewrite /F /G hx.
apply: (@measure_integral_almost_equal R UT gamma hm _ _ _ hAction).
exact: (@zero_extension_almost_equal R UT (extended_real_line R)
  gamma hm 0%E A _ _ hAgree).
Qed.
End AnalyticChainBlockCutAction.

Section AnalyticChainBlockCutTrace.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Local Notation UT := (current_domain R n W).
Variable H : set XT -> \bar R.
Hypothesis hH : is_measure H.
Variable B : set X.
Hypothesis hB : measure_measurable H B.
Hypothesis hBW : B `<=` W.
Local Notation tau := (@open_subspace_measure R XT W (measure_restrict H B)).

(** Source for [analytic_block_trace_restriction_subset_integral]:
    the integration set for the cut in Federer 4.2.28, p. 433
    stays inside the original domain. A zero extension may be
    integrated there using the corresponding ambient Hausdorff integral. *)
Lemma analytic_block_trace_restriction_subset_integral (A : set X)
    (F G : X -> R) (q : R) :
  (forall x, A x -> G x = F x) -> (forall x, ~ A x -> G x = 0) ->
  (forall x, ~ B x -> G x = 0) ->
  is_measure_integral H (real_total_integrand G) q%:E ->
  is_measure_subset_integral tau (@set_val X W @^-1` A)
    (real_total_integrand (fun x : UT => F (set_val x))) q%:E.
Proof.
move=> hOn hOff hBOff hInt.
have hHR := @measure_restrict_is_measure R XT H hH B.
have hm := @subspace_image_measure_laws R XT W (measure_restrict H B) hHR.
have hBInt := (@real_subset_integral_total R XT H B G G q%:E
  (fun _ _ => erefl _) hBOff).2 hInt.
have hGTrace := (@restricted_integral_zero_extension_iff R XT H hH B
  (real_total_integrand G) q%:E hB).2 hBInt.
have eMeasure : measure_pushforward (@set_val X W) tau = measure_restrict H B.
  change (measure_pushforward (@set_val XT W) tau = measure_restrict H B).
  rewrite (@open_subspace_measure_pushforward R XT W (measure_restrict H B)).
  apply: funext=> C; rewrite /measure_restrict; congr H.
  apply/seteqP; split.
  - by move=> x [hxB [_ hxC]]; split.
  by move=> x [hxB hxC]; split=> //; split; first exact: hBW x hxB.
have hInj : injective (@set_val X W) by move=> x y e; exact: val_inj e.
have hDom := (@injective_pushforward_integral_iff R UT XT tau hm
  (@set_val X W) (real_total_integrand G) hInj q%:E).2.
have hGImage : is_measure_integral (measure_pushforward (@set_val X W) tau)
    (real_total_integrand G) q%:E by rewrite eMeasure.
have hInside := hDom hGImage.
have hReal : is_measure_integral tau
    (real_total_integrand (fun x : UT => G (set_val x))) q%:E.
  apply: (@measure_integral_graph_equivalent R UT tau _ _ _ _ hInside).
  move=> x t; by rewrite precompose_total_integrand_graph.
exact: (@real_subset_integral_total R UT tau (@set_val X W @^-1` A)
  (fun x => F (set_val x)) (fun x => G (set_val x)) q%:E
  (fun x hx => hOn (set_val x) hx) (fun x hx => hOff (set_val x) hx)).2 hReal.
Qed.
End AnalyticChainBlockCutTrace.
