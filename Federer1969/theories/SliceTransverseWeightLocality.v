(** Federer (1969), 4.3.11, p. 449: a normal chart cutoff is
    one near the support of the local weight. The weighted
    current uses only this open patch. Trace the original
    4.1.7 representation, pp. 355–358, by 2.4.10, p. 85,
    and 2.4.18, p. 90. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  AlternatingPairing CurrentSpaces CurrentDomain CurrentEvaluation CurrentPointEvaluation CurrentSupportGeometry
  CurrentIntegrationCriterion CurrentOpenRestriction CurrentOpenRestrictionLocality
  CurrentLocalOpenTraceRepresentation CurrentLocalOpenTraceDensity CurrentOpenTraceIntegral
  CurrentOpenRestrictionVariation NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness RealSubsetIntegralGraph SummableRealFunctionUP MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition CovariantMeasureImage
  SliceTransverseWeight SliceTransverseWeightAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightLocality.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NC := (fun t:R^o=>`|t|).
Variables (U W : set XT).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hW : forall x, W x -> norm_domain_interior NX W x)
  (hWU : forall x, W x -> U x).
Local Notation UT := (current_domain R N U).
Local Notation WT := (current_domain R N W).
Local Notation C U hU := (@current_space R h2 N U hU m).
Local Notation D U hU := (@current_test_space R h2 N U hU m).
Local Notation st := (@current_test_support R h2 N m U hU).
Local Notation cv U hU := (@current_value R h2 N U hU m).
Local Notation tv := (@current_test_value R h2 N U hU m).
Local Notation Rep U hU := (@is_integration_representable_current R h2 N m U hU).
Local Notation mu U hU T hT := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation eta U hU T hT x := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT x).
Local Notation Res := (@current_open_restriction R h2 N m W U hW hU hWU).
Local Notation Extend := (@current_open_test_extension R h2 N m W U hW hU hWU).
Local Notation inc := (@current_open_domain_inclusion R N W U hWU).
Variable alpha : X->R.
Hypotheses (hAlpha : norm_class_zero NX NC U alpha)
  (hOff : forall x, ~W x -> alpha x=0).
Local Notation P T hT := (@slice_transverse_weight R h2 N m U hU T hT alpha hAlpha).

(** Source for [slice_transverse_weight_trace]: in the
    localization of Federer 4.3.11, p. 449, the ordinary
    weighted integral only sees the trace of the original
    measure on the open chart. *)
Lemma slice_transverse_weight_trace (T : C U hU) (hT : Rep U hU T)
    (hS : Rep W hW (Res T)) (psi : D U hU) :
  is_measure_integral (mu W hW (Res T) hS) (real_total_integrand
    (fun x : WT=>alpha (set_val x)*pairing (eta W hW (Res T) hS x) (tv psi (set_val x))))
    (cv U hU (P T hT) psi)%:E.
Proof.
pose nu := mu U hU T hT.
pose g x := alpha (set_val x)*pairing (eta U hU T hT x) (tv psi (set_val x)).
pose A := [set x : UT | W (set_val x)].
pose a := (cv U hU (P T hT) psi)%:E.
have hI := @slice_transverse_weight_integral R h2 N m U hU T hT alpha hAlpha psi.
have hI0 : is_measure_subset_integral nu A (real_total_integrand g) a.
  apply: (@real_subset_integral_total R UT nu A g g a (fun _ _=>erefl _)
    (fun x hx=>ltac:(by rewrite /g hOff // mul0r))).2.
  exact: hI.
have hBase := normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 N m U hU T hT).
have hMu := distribution_representation_measure hBase.
have hMeas := @current_local_trace_locus_measurable R h2 N m W U hW hU T hT.
have hTr := (@open_trace_integral_zero_extension_iff R XT W U hWU nu hMu hMeas (real_total_integrand g) a).2 hI0.
have eNu := @current_local_open_restriction_variation R h2 N m W U hW hU hWU T hT hS.
rewrite -eNu in hTr.
have hAE := @current_local_open_density_almost_equal R h2 N m W U hW hU hWU T hT hS.
have hMeasure := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N m W hW (Res T) hS)).
apply: (@measure_integral_almost_equal R WT (mu W hW (Res T) hS) hMeasure _ _ a hTr).
apply: (@measure_almost_everywhere_mono R WT (mu W hW (Res T) hS) hMeasure _ _ _ hAE)=> x hx.
exists (g (inc x))%:E; split.
- change (partial_function_graph (partial_function_precompose inc (real_total_integrand g))
    x (g (inc x))%:E).
  by rewrite precompose_total_integrand_graph real_total_integrand_graph.
by rewrite real_total_integrand_graph /g
  (@current_open_domain_inclusion_value R N W U hWU x) hx.
Qed.

(** Source for [slice_transverse_weight_locality]: the compact
    normal cutoff in the chart proof of Federer 4.3.11, p. 449,
    agrees with the weighted original current on every test. *)
Theorem slice_transverse_weight_locality (T S : C U hU) (hT : Rep U hU T) (hS : Rep U hU S) :
  (forall psi : D U hU, st psi `<=` W -> cv U hU T psi=cv U hU S psi) ->
  P T hT = P S hS.
Proof.
move=> hAgree.
have eRes : Res T=Res S.
  apply: (@current_values_extensional R h2 N m W hW)=> psi.
  rewrite !current_open_restriction_evaluation.
  apply: hAgree.
  rewrite (@current_open_test_extension_support R h2 N m W U hW hU hWU psi).
  by move=> x hx; exact: hx.1.
apply: (@current_values_extensional R h2 N m U hU)=> psi.
pose pred (Z : C W hW) a := forall hZ : Rep W hW Z,
  is_measure_integral (mu W hW Z hZ) (real_total_integrand
    (fun x : WT=>alpha (set_val x)*pairing (eta W hW Z hZ x) (tv psi (set_val x)))) a%:E.
have ht : pred (Res T) (cv U hU (P T hT) psi).
  by move=> hRT; exact: (@slice_transverse_weight_trace T hT hRT psi).
have hs : pred (Res S) (cv U hU (P S hS) psi).
  by move=> hRS; exact: (@slice_transverse_weight_trace S hS hRS psi).
pose hR := @current_local_open_restriction_representable R h2 N m W U hW hU hWU S hS.
exact: (EFin_inj (measure_integral_unique
  (eq_ind (Res T) (fun Z=>pred Z (cv U hU (P T hT) psi)) ht (Res S) eRes hR) (hs hR))).
Qed.
End WeightLocality.
