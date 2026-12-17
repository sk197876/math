(** Federer (1969), 4.3.3, p. 440: any compactly supported summable
    scalar coefficient gives a top-degree field with the original
    coordinate orientation of E^n in 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates FiniteExteriorPowers ExteriorGrading ExteriorDeterminant
  EuclideanCoordinateForms EuclideanTopCurrentMass AlternatingPairing PairingLinear
  CurrentCoefficientNorms CurrentMeasurableProductCoefficients CurrentDomain
  EuclideanOpenDomainMeasure EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  SmoothCompactSet RealMetricBackground MeasureUP MeasureIntegralUP MeasurableFunctionUP
  MeasurableTotalBasic MeasurableScalarVectorProduct PartialFunctionUP PartialFunctionBasic
  OpenSubspaceMeasurablePullback OpenSubspaceSupportedIntegral IsotropyGroupTopology
  CompactSummableFieldRepresentation CompactSummableMultivectors CompactSummableMultivectorAmbient
  SummableRealFunctionUP SummableRealArithmetic TotalVectorNormIntegrability
  MapSliceBallForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceTopScalarDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation V := (exterior_power X n).
Local Notation NV := (@current_vector_mass R h2 n n).
Local Notation hNV := (@current_vector_mass_real_norm R h2 n n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation UT := (current_domain R n U).
Local Notation mu := (@euclidean_open_domain_measure R n U).
Local Notation hm := (@euclidean_open_domain_measure_laws R n U hU).1.
Local Notation W := (@compact_summable_multivector_space R h2 n n U hU).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n U hU).
Local Notation value := (@compact_summable_multivector_value R h2 n n U hU).
Local Notation q xi := (fun x => pairing (raw xi x) (map_slice_volume_form h2 n)).

(** Source for [slice_top_scalar_density]: the original current E^n
    contracted by the compactly supported summable scalar r in
    Federer 4.3.3, p. 440. The ambient field has the prescribed values
    r(x) times the standard orientation at every point. *)
Theorem slice_top_scalar_density (K : smooth_compact_set hN U) (r : X -> R) :
  is_measure_measurable_function Leb
    (partial_function_total (fun x : XT => (r x : real_line_metric R))) ->
  is_measure_summable Leb (real_total_integrand r) ->
  (forall x, ~ smooth_compact_carrier K x -> r x = 0) ->
  exists xi : W, raw xi = (fun x => r x *: top) /\ q xi = r.
Proof.
move=> hMeas hSum hOff.
have hOffU x : ~ U x -> r x = 0.
  move=> hx; apply: hOff=> hKx.
  exact: hx (smooth_compact_in_domain K x hKx).
have hOpen : @open XT U.
  rewrite openE=> x hx.
  exact ((@norm_domain_interior_neighbourhood R X N hN U x).1 (@hU x hx)).
have hUMeas := @euclidean_distribution_measure_open R n U hOpen.
have hAbs := @summable_real_absolute R XT Leb hLeb r hSum.
have [a ha] := hAbs.
have hAbsOff x : ~ U x -> `|r x| = 0.
  by move=> hx; rewrite (hOffU x hx) normr0.
have hSub := @open_subspace_supported_total_integral R XT U Leb hLeb hUMeas
  (fun x => `|r x|) a%:E hAbsOff ha.
have hR := @open_subspace_total_measurable_pullback R XT U Leb hLeb
  (real_line_metric R) r hMeas.
pose v (x : UT) : real_norm_metric_space hNV := r (set_val x) *: top.
have hSep := @current_vector_coefficient_separable R h2 n n.
have hTop := @measurable_total_constant R UT
  (real_norm_metric_space hNV) mu hm top.
have hV := @measurable_scalar_vector_product R UT V NV hNV mu hm
  (fun x => r (set_val x)) (fun _ => top) hSep hR hTop.
have hNorm : (fun x : UT => NV (v x)) = (fun x => `|r (set_val x)|).
  by apply: funext=> x; rewrite /v (real_seminorm_scale hNV.1)
    euclidean_top_current_vector_mass_one mulr1.
have hSize : is_measure_integral mu (real_total_integrand (fun x => NV (v x))) a%:E.
  by rewrite hNorm.
have hLone := @total_vector_lone_from_norm_integral R UT V NV hNV mu hm
  v a hSep hV hSize.
pose C : set UT := set_val @^-1` smooth_compact_carrier K.
have hC : compact C := @set_type_compact_preimage XT U _
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hVOff x y : partial_function_graph (partial_function_total v) x y ->
    ~ C x -> y = 0.
  move=> hy hx; change (v x = y) in hy.
  by rewrite -hy /v (hOff (set_val x) hx) scale0r.
have [xi [hExtend _]] := @compact_summable_partial_field_representative
  R UT V NV hNV mu hm (partial_function_total v)
  hLone.2.1 hLone.2.2.1 C hC hVOff.
have hRaw : raw xi = (fun x => r x *: top).
  apply: funext=> x; case: (pselect (U x))=> hx.
    pose z : UT := exist _ x (mem_set hx).
    change (raw xi (set_val z) = v z).
    rewrite compact_summable_multivector_ambient_inside.
    exact: (hExtend z (v z) erefl).
  by rewrite (compact_summable_multivector_ambient_outside xi hx) (hOffU x hx) scale0r.
exists xi; split; first exact: hRaw.
(* The dual coordinate products of Federer 4.1.6, pp. 351–352. *)
have hVolume : pairing top (map_slice_volume_form h2 n) = 1.
  have h := @euclidean_coordinate_products_dual R h2 n n (Lambda_top n) (Lambda_top n).
  by rewrite eqxx in h.
apply: funext=> x; rewrite hRaw.
rewrite -pairing_leftE linearZ pairing_leftE hVolume.
change (r x * 1 = r x).
exact: mulr1.
Qed.
End SliceTopScalarDensity.
