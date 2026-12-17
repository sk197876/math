(** Federer (1969), 4.3.4, p. 441. The action of the
    original top-dimensional image recovers integration
    against the derivative of a Lipschitz scalar function. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  AlternatingForms AlternatingPairing PairingLinear TensorUP ExteriorGrading
  ExteriorMaps ExteriorMapScaling CurrentSpaces CurrentCoefficientNorms CurrentTestExteriorDerivative
  CurrentDensityAction CurrentTopFlatDensity CurrentLipschitzLebesgueAction
  CurrentLipschitzLebesgueActionIntegrand CurrentLipschitzLebesgueActionDensity
  CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorAmbient
  CompactSummableFullCurrentAction CompactSummableAmbientFieldRepresentative
  CompactSummableFieldSealed CompactSummableFieldLaws EuclideanLebesgueDimensions
  CurrentFlatLipschitzPushforwardSealed FlatCurrentsUP LipschitzUP LipschitzBasic
  MapSliceTopAction MapSliceBallForm SlicePropertiesIntegral
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  PartialFunctionUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarDerivativeAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation Y := (R_n R 1).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (@setT Y).
Local Notation hFull := (fun (y : Y) (_ : True) => @norm_full_domain_interior R Y NY y).
Local Notation C := (@current_space R h2 1 Full hFull 1).
Local Notation DT := (@current_test_space R h2 1 Full hFull 0%N).
Local Notation de := (@current_test_exterior_derivative R h2 1 0%N Full hFull).
Local Notation ev := (@current_test_value R h2 1 Full hFull 1).
Local Notation val := (@current_value R h2 1 Full hFull 1).
Local Notation Omega := (@map_slice_volume_form R h2 1).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation VN := (@current_vector_mass R h2 1 1).
Local Notation hVN := (@current_vector_mass_real_norm R h2 1 1).
Local Notation field_value := (@compact_summable_field_value R YT
  (exterior_power Y 1) VN hVN Leb hLeb).
Variable G : Y -> Y.
Hypothesis hG : @is_metric_lipschitz R YT YT Full G.
Local Notation hGL := (metric_lipschitz_is_local hG).

(** Source for [slice_scalar_derivative_action_on_compact]: the calculation
    with D gamma in Federer 4.3.4, p. 441. The signed density
    uses the original pushforward formula of 4.1.25, p. 383. *)
Lemma slice_scalar_derivative_action_on_compact (Q : C) (hQ : @is_flat_current R h2 1 1 Full hFull Q)
    (Phi : Y -> R) :
  @is_slice_bounded_baire_function R 1 Phi ->
  (forall y (D : Hom Y Y), has_norm_differential NY NY Full G y D ->
    forall v, D v = Phi y *: v) ->
  exists K : set YT, compact K /\ forall alpha : DT,
    (forall y, K y -> ev (de alpha) (G y) = Omega) ->
    map_slice_top_action Q (@slice_scalar_volume_form R h2 1 Phi) =
    val (@CurrentFlatLipschitzPushforward.value R h2 1 1 1
      Full Full hFull hFull G (fun _ _ => Logic.I) hGL Q hQ) (de alpha).
Proof.
move=> hPhi hDerivative.
have [xi hXi] := (@current_top_flat_density R h2 1 Full hFull Q).1 hQ.
move: hQ; rewrite hXi=> hQ.
pose hFlat := @current_lipschitz_lebesgue_action_density_flat R h2 1 1 Full hFull xi.
have -> : hQ = hFlat := Prop_irrelevance _ _.
pose P := @compact_summable_multivector_current R h2 1 1 Full hFull xi.
pose raw := @compact_summable_multivector_ambient_value R h2 1 1 Full hFull xi.
pose K := @compact_summable_multivector_ambient_support R h2 1 1 Full hFull xi.
have [hK [_ hOff]] := @compact_summable_multivector_ambient_support_laws R h2 1 1 Full hFull xi.
exists K; split=> // alpha hAlpha.
pose phi := @slice_scalar_volume_form R h2 1 Phi.
have [f [hf _]] := @compact_summable_ambient_field_representative R h2 1 1 xi.
have hDensity : @is_current_density_action R h2 1 1 Leb (field_value f) P.
  rewrite hf; exact: (@compact_summable_full_current_action R h2 1 1 xi).
have hPair := @map_slice_top_action_integral R h2 1 P phi f
  (slice_scalar_volume_form_baire h2 hPhi) hDensity.
rewrite hf in hPair.
have hImage := @current_lipschitz_lebesgue_action R h2 1 1 1 xi G hG (de alpha).
pose F := @current_lipschitz_lebesgue_action_integrand R 1 1 1 G raw (ev (de alpha)).
have hAE := measurable_function_domain hImage.1.
have hSame : measure_almost_equal Leb
    (real_total_integrand (fun y : YT => pairing (raw y) (phi y))) F.
  apply: (measure_almost_everywhere_mono hLeb _ hAE)=> y [u hu].
  have [D [hD _]] := (@current_lipschitz_lebesgue_action_integrand_graph R 1 1 1
    G raw (ev (de alpha)) y u).1 hu.
  exists (pairing (raw y) (phi y))%:E; split; first exact/real_total_integrand_graph.
  apply/current_lipschitz_lebesgue_action_integrand_graph.
  exists D; split=> //.
  case: (pselect (K y))=> hy; last first.
    have hZero : raw y = 0 := hOff y hy.
    rewrite hZero !linear0.
    by rewrite -!pairing_leftE !linear0.
  have hD' v : hom_as_linear D v = Phi y *: linear_id Y v.
    change (D v = Phi y *: v).
    exact: hDerivative y D hD v.
  rewrite (exterior_power_map_scale hD') exterior_power_map_identity expr1 (hAlpha y hy).
  rewrite /phi /slice_scalar_volume_form.
  by rewrite -[in LHS]pairing_leftE linearZ pairing_leftE
    -[in RHS]pairing_rightE linearZ pairing_rightE.
have hI := @measure_integral_almost_equal R YT Leb hLeb _ _ _ hPair hSame.
exact: EFin_inj (measure_integral_unique hI hImage).
Qed.
End SliceScalarDerivativeAction.
