(** Federer (1969), 4.3.11, p. 449: the weighted chart calculation
    uses the original continuous action on a compact Lebesgue
    density. Both actions extend the same smooth test action.
    Apply 4.1.14, p. 372, and the compact coefficient estimate
    in the proof of 4.1.19, p. 377. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassZeroTopology NormOpenDomainLaws HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm ExteriorGrading AlternatingForms
  AlternatingPairing CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentCoefficientNorms
  CurrentCoefficientCompleteness CurrentMeasurableProductCoefficients CurrentCovectorDual
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassBasic NormalisedCurrentSealed CurrentOriginalBallFormula
  CurrentContinuousTestActionBound CurrentContinuousTestApproximation SmoothCompactSet
  CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorSupport
  CompactSummableMultivectorAmbient CompactSummableAmbientFieldRepresentative
  CompactSummableFullCurrentAction CompactSummableDualUniformIntegral
  CompactSummableDualFunctional CompactSummableFieldSealed CompactSummableFieldLaws
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanFullDomainMeasure
  MeasureUP MeasureBasic MeasureIntegralUP MeasurableNormedFunctionUP SeparableTargetNormedMeasurability
  MeasurableIdentityCriterion MeasurableTotalBasic BorelFunctionBasic
  SummableRealFunctionUP PartialFunctionBasic ExtendedScaledErrorBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactDensityAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation A := (A_m X R^o m).
Local Notation V := (exterior_power X m).
Local Notation NA := (@current_form_comass R h2 N m).
Local Notation hNA := (@current_form_comass_real_norm R h2 N m).
Local Notation NV := (@current_vector_mass R h2 N m).
Local Notation hNV := (@current_vector_mass_real_norm R h2 N m).
Local Notation Leb := (@euclidean_lebesgue_measure R N).
Local Notation hLeb := (euclidean_lebesgue_is_measure R N).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R N U).
Local Notation ev := (@current_value R h2 N U hU m).
Local Notation tv := (@current_test_value R h2 N U hU m).
Local Notation ed := (@current_covector_evaluation R N m).
Local Notation hDual := (@current_covector_continuous_dual R h2 N m).
Local Notation W := (@compact_summable_multivector_space R h2 N m U hU).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 N m U hU).
Local Notation Size := (@compact_summable_multivector_size R h2 N m U hU).
Local Notation Rep := (@is_integration_representable_current R h2 N m U hU).
Variable xi : W.
Local Notation T := (@compact_summable_multivector_current R h2 N m U hU xi).
Local Notation mu hT := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation laws hT := (@NormalisedCurrent.laws R h2 N m U hU T hT).
Local Notation Body hT := (@current_representation_lone_integral R h2 N m U hU T
  (mu hT) (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT) (laws hT)).
Local Notation total g := (partial_function_total
  (fun x : UT=>(g (set_val x):real_norm_metric_space hNA))).

(** Source for [slice_transverse_compact_density_action]: for the
    chart pushforward of Federer 4.3.11, p. 449, the ordinary
    continuous-form action of 4.1.14, p. 372, evaluates the
    chosen literal density of 4.1.18, p. 375. *)
Theorem slice_transverse_compact_density_action (hT : Rep T) (phi : X->A) (b : R) :
  norm_class_zero NX NA U phi -> 0<=b -> (forall x, NA (phi x)<=b) ->
  is_measure_integral Leb (real_total_integrand (fun x=>pairing (raw xi x) (phi x)))
    (Body hT (total phi))%:E.
Proof.
move=> hPhi hb hBound.
have hC : continuous (fun x : XT=>(phi x:real_norm_metric_space hNA)).
  by move=> x; exact: (@norm_class_zero_continuous_at R X A NX NA hNX hNA U phi x hPhi Logic.I).
have hIdentity := (@measurable_identity_iff_open_sets R XT Leb hLeb).2
  (@euclidean_distribution_measure_open R N).
have hMeas := @measurable_total_borel_postcomposition R XT XT (real_norm_metric_space hNA)
  Leb hLeb id phi hIdentity (continuous_borel_function hC).
have hNormMeas : is_measurable_normed_function Leb
    (partial_function_total (fun x : XT=>(phi x:real_norm_metric_space hNA))).
  have [C [hCount hDense]] := @current_form_separable R h2 N m.
  exact: (@separable_target_measurable_normed R XT A NA hNA C Leb hLeb _ hCount hDense hMeas).
have [f [eF eS]] := @compact_summable_ambient_field_representative R h2 N m xi.
have [L hL] := @compact_summable_dual_functional_exists R XT V A NV hNV ed NA hNA hDual
  (@current_vector_coefficient_separable R h2 N m) (@current_form_separable R h2 N m)
  Leb hLeb phi b hb hNormMeas hBound.
pose a := L f.
have hI := hL.1 f.
change (is_measure_integral Leb (real_total_integrand
  (fun x=>pairing (@compact_summable_field_value R XT V NV hNV Leb hLeb f x) (phi x))) a%:E) in hI.
rewrite eF in hI.
have [K [hOff hK]] := @compact_summable_multivector_compact_index R h2 N m U hU xi.
have hOffF x : ~smooth_compact_carrier K x ->
    @compact_summable_field_value R XT V NV hNV Leb hLeb f x=0.
  move=> hx; rewrite eF.
  pose p : UT := exist _ x (mem_set Logic.I).
  exact: (eq_trans (@compact_summable_multivector_ambient_inside R h2 N m U hU xi p)
    (@hOff p hx)).
pose s := Size xi.
pose c := Body hT (total phi).
have hSize : 0<=s.
  have h := @current_mass_nonnegative R h2 N m U hU T.
  by rewrite (@compact_summable_multivector_current_mass R h2 N m U hU xi) lee_fin in h.
have hDiff : ((`|c-a|)%:E<=0%E)%E.
  apply: (@extended_upper_bound_from_scaled_errors R (`|c-a|)%:E 0 (s+s) (addr_ge0 hSize hSize)).
  move=> e he.
  have [psi hPsi] := @current_continuous_test_approximation_at_scale R h2 N m U hU K phi hPhi e he.
  have hP x : smooth_compact_carrier K x -> NA (phi x-tv psi x)<=e.
    move=> hx; rewrite (real_seminorm_subtract hNA.1); exact: ltW (@hPsi x hx).
  have hM : (@CurrentMass.value R h2 N m U hU T<=s%:E)%E.
    by rewrite (@compact_summable_multivector_current_mass R h2 N m U hU xi).
  have hE := @current_continuous_test_action_error_bound R h2 N m U hU K T hT s e phi psi
    hM hK hPhi (ltW he) hP.
  have hTest := @compact_summable_full_current_action R h2 N m xi psi.
  have hRaw := @compact_summable_dual_uniform_integral_error R XT V A NV hNV ed NA hDual
    Leb hLeb f (smooth_compact_carrier K) phi (tv psi) a (ev T psi) e hOffF
    (hL.1 f) (ltac:(by rewrite eF; exact: hTest)) hP.
  have hD : `|c-a|<=e*(s+s).
    have eC : c-a=(c-ev T psi)+(ev T psi-a) by ring.
    rewrite eC; apply: le_trans (ler_normD _ _) _.
    have eNorm : `|ev T psi-a| = `|a-ev T psi| by rewrite -opprB normrN.
    rewrite eNorm mulrDr.
    apply: lerD; first exact: hE.
    by rewrite eS in hRaw.
  by rewrite add0r lee_fin mulrC; exact: hD.
have hEqual : c=a.
  move: hDiff; rewrite lee_fin=> h.
  apply/eqP; rewrite -subr_eq0 -normr_eq0.
  by rewrite eq_le h normr_ge0.
by rewrite -hEqual in hI.
Qed.
End CompactDensityAction.
