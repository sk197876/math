(** Federer (1969), 4.3.20, p. 461. The scalar action of
    a smooth compact parameter test gives a compact continuous
    Lebesgue density for the pushed top-degree current. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityBilinear NormClassOneUP NormClassZeroTopology
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading FiniteCoordinates FiniteExteriorPowers
  AlternatingForms AlternatingPairing CurrentSpaces CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentMeasurableProductCoefficients SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport
  SmoothCompactSet CompactSupportFunctionUP CompactContinuousVectorFields CompactSummableFieldSealed
  CompactSummableFieldLaws CompactSummableFieldContinuous EuclideanLebesgueDimensions
  EuclideanLebesgueCompactInner EuclideanRadonNormPresentation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionCompactScalarDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation A := (A_m X R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation V := (exterior_power X n).
Local Notation NV := (@current_vector_mass R h2 n n).
Local Notation hNV := (@current_vector_mass_real_norm R h2 n n).
Local Notation DT := (@current_test_space R h2 n U hU n).
Local Notation TV := (@current_test_value R h2 n U hU n).
Local Notation hE := (@current_smooth_space_laws R h2 n U hU n).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation WA := (@CompactSummableField.space R XT V NV hNV mu hm).
Local Notation value := (@compact_summable_field_value R XT V NV hNV mu hm).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).

(** Source for [current_intersection_compact_scalar_density]:
    the continuous parameter action in Federer 4.3.20, p. 461,
    defines a compact summable density by 4.1.5, p. 350, and
    the Lebesgue-density pairing of 4.1.7, p. 356. *)
Lemma current_intersection_compact_scalar_density (v : DT) c :
  let u := fun z => c * pairing top (TV v z) in
  norm_class_zero N (fun t : R^o => `|t|) U u /\
  exists F : WA, value F = (fun z => u z*:top).
Proof.
move=> u.
pose coord := @HomMap R A R^o (fun a => pairing top a)
  (introT (asboolP _) ((@pairing_bilinear R X R^o n).2 top)).
have hBound := @current_form_linear_bounded R h2 n n R^o (fun t : R^o => `|t|)
  (scalar_absolute_value_norm R) coord.
have hCoord := @norm_class_linear R A R^o NA (fun t : R^o => `|t|) hNA
  (scalar_absolute_value_norm R) setT coord 0%N (fun a _ => @norm_full_domain_interior R A NA a) hBound.
have hTest := smooth_function_evaluation_smooth hE (smooth_test_inclusion hE v) 0%N.
have hScalar := @norm_class_compose_on R X A R^o N NA (fun t : R^o => `|t|) hN hNA
  (scalar_absolute_value_norm R) U setT (TV v) coord 0%N (fun _ _ => Logic.I) hTest hCoord.
have hU0 : norm_class hN (scalar_absolute_value_norm R) U u 0%N.
  exact: (norm_class_scale c hScalar).
split; first exact: norm_class_continuous hU0.
have hTop := @norm_class_constant R X V N NV hN hNV U top 0%N hU.
have hClass := @norm_class_scalar_product R X V N NV hN hNV U u (fun _=>top) 0%N hU0 hTop.
have [K hK] := smooth_test_support_bound hE v.
have hRadon := euclidean_radon_norm_presentation hm (@euclidean_lebesgue_radon R n).
apply: (@compact_summable_continuous_field_representative R XT V NV hNV
  (@current_vector_coefficient_separable R h2 n n) mu hm hRadon).
split.
- move=> x; exact: (@norm_class_zero_continuous_at R X V N NV hN hNV U (fun z=>u z*:top) x
    (norm_class_continuous hClass) Logic.I).
- apply: (@real_function_compact_support_in_closed_set R XT _ (smooth_compact_carrier K)
    (smooth_compact_is_compact K)
    (compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact K)))=> x hx.
  have hZero := (smooth_function_compact_support_iff hE K (smooth_test_inclusion hE v)).1 hK x hx.
  change (TV v x = 0) in hZero.
  by rewrite /u hZero (bil0r (@pairing_bilinear R X R^o n)) mulr0 scale0r (real_seminorm_zero hNV.1).
Qed.
End CurrentIntersectionCompactScalarDensity.
