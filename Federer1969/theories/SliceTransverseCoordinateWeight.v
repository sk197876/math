(** Federer (1969), 4.3.11, p. 449: the weighted current in
    the submersion coordinates has coefficient theta times alpha.
    Apply the scalar restriction of 4.1.7, pp. 355–356, to the
    top-degree Lebesgue representation of 4.1.18, p. 376.
    The representative can be replaced almost everywhere by
    2.4.9, p. 85, before its pointwise fibre values are used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassZeroScalarProduct NormOpenDomainLaws HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm ExteriorGrading FiniteExteriorPowers
  FiniteCoordinates EuclideanTopScalarCoordinate ExteriorMaps ExteriorHomogeneousProducts AlternatingForms AlternatingPairing
  PairingLinear CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentMassTestBound CurrentDegreeTransport
  CurrentCartesianZeroSwapSlice CurrentRectifiableSourceUP CurrentDensityAction
  CurrentSupportGeometry CurrentOriginalBallFormula CompactSummableMultivectors SmoothCompactSet
  SmoothTestEvaluation CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  CompactSummableMultivectorSupport EuclideanLebesgueDimensions HausdorffMeasure InnerMetric
  EuclideanHausdorffLebesgue MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP PartialFunctionBasic
  SliceTransverseCompactDensityAction SliceTransverseWeight SliceTransverseWeightAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateWeight.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation A := (A_m X R^o m).
Local Notation NA := (@current_form_comass R h2 m m).
Local Notation hNA := (@current_form_comass_real_norm R h2 m m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (euclidean_lebesgue_is_measure R m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation tv := (@current_test_value R h2 m U hU m).
Variable xi : @compact_summable_multivector_space R h2 m m U hU.
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m U hU xi).
Local Notation Q := (@compact_summable_multivector_current R h2 m m U hU xi).
Variable hQ : @is_integration_representable_current R h2 m m U hU Q.
Variables (theta beta : X->R) (b : R).
Hypotheses (hBeta : norm_class_zero NX (fun t:R^o=>`|t|) U beta)
  (hb : 0<=b) (hBound : forall x,`|beta x|<=b)
  (hAgree : measure_almost_everywhere Leb
    [set x | theta x*beta x=@euclidean_top_scalar_coordinate R h2 m (raw x)*beta x]).
Local Notation T := (@slice_transverse_weight R h2 m m U hU Q hQ beta hBeta).

(** Source for [slice_transverse_coordinate_weight]: the exact
    weighted top coefficient in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_coordinate_weight :
  @is_current_density_action R h2 m m Leb (fun x=>(theta x*beta x)*:top) T.
Proof.
move=> psi.
pose phi x := beta x*:tv psi x.
have hTest : norm_class_zero NX NA U (tv psi).
  exact: (norm_class_continuous (@smooth_test_value_smooth R X A NX NA hNX hNA U
    (@current_smooth_space R h2 m U hU m) (@current_smooth_value R h2 m U hU m)
    (@current_smooth_space_laws R h2 m U hU m) psi 0%N)).
have hPhi := @norm_class_zero_scalar_product R X A NX NA hNA U beta (tv psi) hBeta hTest.
have [c [hc hC]] := @current_test_positive_comass_bound R h2 m m U hU psi.
have hCap x : NA (phi x)<=b*c.
  rewrite /phi (real_seminorm_scale hNA.1).
  exact: (ler_pM (normr_ge0 _) (real_seminorm_nonnegative hNA.1 _) (hBound x) (@hC x Logic.I)).
have hAct := @slice_transverse_compact_density_action R h2 m m xi hQ phi (b*c) hPhi
  (mulr_ge0 hb (ltW hc)) hCap.
have [K [_ hK]] := @compact_summable_multivector_compact_index R h2 m m U hU xi.
have hSpt := @current_support_compact_bound R h2 m m U hU K Q hK.
have hEq := @slice_transverse_weight_action R h2 m m U hU Q hQ hSpt beta hBeta psi.
rewrite -hEq in hAct.
apply: (@measure_integral_almost_equal R X Leb hLeb _ _ _ hAct).
apply: (@measure_almost_everywhere_mono R X Leb hLeb _ _ _ hAgree)=> x hx.
exists (pairing ((theta x*beta x)*:top) (tv psi x))%:E; split; last by rewrite real_total_integrand_graph.
rewrite real_total_integrand_graph /phi.
have eRaw := @euclidean_top_scalar_reconstruction R h2 m (raw x).
rewrite {1}eRaw !(bilZl (@pairing_bilinear R X R^o m))
  (bilZr (@pairing_bilinear R X R^o m)).
change (((@euclidean_top_scalar_coordinate R h2 m (raw x))*(beta x*pairing top (tv psi x)))%:E =
  ((theta x*beta x)*pairing top (tv psi x))%:E).
by rewrite mulrA -hx.
Qed.

(** Source for [slice_transverse_coordinate_weight_source]: the
    coefficient of Federer 4.3.11, p. 449, viewed as the full
    chart's Hausdorff density with the actual degree of 4.3.1,
    p. 435. The top-dimensional measure is Lebesgue measure by
    2.10.35, p. 197. *)
Theorem slice_transverse_coordinate_weight_source d (e : m=d) :
  @is_current_rectifiable_source R h2 m d U hU (fun x=>
    (theta x*beta x)*:exterior_reindex e top)
    (@current_degree_transport R h2 m U hU m d e T).
Proof.
case: d / e.
move=> psi.
have h := slice_transverse_coordinate_weight psi.
change (is_measure_integral (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R m)) m)
  (real_total_integrand (fun x=>pairing ((theta x*beta x)*:top) (tv psi x)))
  (@current_value R h2 m U hU m T psi)%:E).
have eH : @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R m)) m=Leb.
  by apply: funext=> B; exact: (euclidean_hausdorff_spherical_lebesgue B).1.
rewrite eH.
exact: h.
Qed.
End CoordinateWeight.
