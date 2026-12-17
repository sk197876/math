(** Federer (1969), 4.3.15, p. 455. The axial translation
    homotopy is zero whenever its velocity belongs to the
    approximate orientation plane of the source current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanAdditiveGroup
  ExteriorGrading ExteriorPowers ExteriorMaps ExteriorMapScaling ExteriorHomogeneousProducts
  AlternatingPairing MultivectorDualSealed
  CurrentSpaces CurrentEvaluation CurrentDomain CurrentDomainTransport CurrentEqualDomainTests CurrentIntegrationCriterion
  CurrentRadonSupport NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP DistributionVariationDomain
  CurrentTranslationChain CurrentTranslationHomotopy CurrentHomotopyUP CurrentHomotopyDomain CurrentMapDifferential
  CurrentTranslationDifferentials CurrentTranslationChainTestAction
  CurrentHomotopyTimeVelocity CurrentHomotopyTransgressionSealed
  CurrentHomotopyTransgressionVelocity CurrentHomotopyTransgressionCompactTests
  SmoothTestSpaces SmoothTestEvaluation CurrentCylinderTangent
  RealMetricBackground LebesgueScalarMeasure PartialFunctionUP
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP
  MeasureAlmostBasic SubsetIntegralAlmostZero MeasureConullZeroIntegral SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderHomotopy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X j).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation Spt := (@current_support R h2 n U hU j).
Local Notation atX d := (@current_value R h2 n U hU d).
Local Notation valX := (@current_test_value R h2 n U hU j).
Local Notation DT d := (@current_test_space R h2 n U hU d).
Local Notation Id := (hom_of_linear (@linear_id R X)).
Local Notation UT := (current_domain R n U).
Local Notation Rep := (@is_integration_representable_current R h2 n j U hU).
Variable u : X.
Variable a : R.
Local Notation z := (a*:u).
Local Notation tau := (@euclidean_translation R n z).
Local Notation H := (@current_translation_homotopy R n z).
Local Notation hH := (@current_translation_homotopy_laws R n z).
Local Notation chain := (@current_translation_chain R h2 n j z).
Local Notation hSource := (@current_homotopy_source_open R n n
  (fun _ => True) U U (fun x : X => x) tau H hH.1).
Local Notation hTarget := (@current_homotopy_target_open R n n
  (fun _ => True) U U (fun x : X => x) tau H hH.1).
Local Notation Inc := (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hTarget j.+1)).
Local Notation Raw omega := (@current_test_equal_domain R h2 n j.+1
  U U hU hTarget (erefl _) omega).
Local Notation KH := (@CurrentHomotopyTransgression.value R h2 n n j
  (fun _ => True) U U (fun x : X => x) tau H hH).
Local Notation ev := (@current_smooth_value R h2 n U hSource j).
Local Notation fv := (@current_smooth_value R h2 n U hTarget j.+1).
Local Notation I := (`[0,1]%classic : set (real_line_metric R)).
Local Notation Lam := (@lebesgue_scalar_measure R).
Local Notation Point t x := (@euclidean_block_join R 1 n (@euclidean_one_embed R t,x)).

Local Lemma cylinder_translation_chain_replacement (T : C j) (omega : DT j.+1) :
  exists beta : DT j, atX j.+1 (chain T) omega = atX j T beta /\
    forall x, Spt T x -> valX beta x = ev (KH (Inc (Raw omega))) x.
Proof.
pose S := @current_translation_chain_input R h2 n j z T.
have [alpha [W [hW [hTW [_ hAgree]]]]] :=
  @current_homotopy_test_replacement_exists R h2 n n j j (fun _ => True) U U
    (fun x : X => x) tau H hH S (@current_translation_chain_proper R h2 n j z T) (Raw omega).
pose beta := @current_test_equal_domain R h2 n j U U hSource hU (erefl _) alpha.
have hSupport : Spt T `<=` W.
  by rewrite /S /current_translation_chain_input current_domain_transport_support in hTW.
have hVal x (hx : W x) : valX beta x = ev (KH (Inc (Raw omega))) x.
  rewrite /beta current_test_equal_domain_values; exact: hAgree.
exists beta; split; last by move=> x hx; exact: hVal x (hSupport x hx).
exact: (@current_translation_chain_test_action R h2 n j z T omega beta W hW hSupport hVal).
Qed.

(** The defining homotopy action in Federer 4.1.9, p. 363,
    sends the zero current to zero for every translation in
    4.3.15, p. 455. *)
Lemma current_cylinder_translation_chain_zero : chain (0 : C j) = 0.
Proof.
apply: (@current_values_extensional R h2 n j.+1 U hU)=> omega.
have [beta [-> _]] := cylinder_translation_chain_replacement (0 : C j) omega.
by rewrite !linear0 !hom_zeroE.
Qed.

(** Source for [current_cylinder_translation_chain_tangent]:
    the homotopy argument indicated in Federer 4.3.15,
    p. 455, has integrand zero by the exterior differential
    formula of 4.1.9, p. 363. The spatial derivative is
    the identity and the time velocity is a*u. *)
Theorem current_cylinder_translation_chain_tangent (T : C j) (hT : Rep T) :
  @current_cylinder_tangent R h2 n j u T hT -> chain T = 0.
Proof.
move=> hC; apply: (@current_values_extensional R h2 n j.+1 U hU)=> omega.
have [beta [hAct hBeta]] := cylinder_translation_chain_replacement T omega.
rewrite hAct linear0 hom_zeroE.
pose mu := @NormalisedCurrent.measure R h2 n j U hU T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n j U hU T hT.
have hRep := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n j U hU T hT).
have hm := distribution_representation_measure hRep.
have hSpt : measure_almost_everywhere mu [set x : UT | Spt T (set_val x)] :=
  @current_radon_outside_support_null R h2 n j U hU T hT.
pose P := real_total_integrand (fun x : UT => pairing (xi x) (valX beta (set_val x))).
have hI : is_measure_integral mu P (atX j T beta)%:E.
  have h := distribution_representation_action hRep beta.
  change (is_measure_integral mu (real_total_integrand (fun x : UT =>
    @MultivectorDual.evaluation R X j (xi x) (valX beta (set_val x))))
    (atX j T beta)%:E) in h.
  have e x := @MultivectorDual.laws R X j (xi x) (valX beta (set_val x)).
  by rewrite (funext e) in h.
have hO := @current_cylinder_auxiliary_tangent R h2 n j u T hT hC.
have hZero : is_measure_integral mu P 0%E.
  apply: (@measure_almost_zero_integral R UT mu hm P).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_and hm hSpt hO)).
  move=> x [hx hWedge]; apply/real_total_integrand_graph.
  rewrite (hBeta (set_val x) hx).
  pose psi := Inc (Raw omega).
  pose hTime := @current_homotopy_transgression_velocity_integral R h2 n n j
    (fun _ => True) U U (fun x : X => x) tau H hH
    psi (set_val x) Logic.I (xi x).
  pose k t := pairing (exterior_product
        (exterior_first_inclusion X
          (@current_homotopy_time_velocity R n n (fun _ => True) U H t (set_val x)))
        (exterior_power_map
          (hom_as_linear (@current_map_differential R n n U
            (@current_homotopy_slice_map R n n H t) (set_val x))) j (xi x)))
        (fv psi (H (Point t (set_val x)))).
  have hAlg t : I t -> k t = 0.
    move=> _; rewrite /k current_translation_velocity current_translation_slice_differential.
    rewrite (@exterior_power_map_ext R X X (hom_as_linear Id) (@linear_id R X)
      (fun v => erefl v) j (xi x)) exterior_power_map_identity linearZ
      (bilZl (@exterior_product_bilinear R X 1 j)) hWedge scaler0.
    by rewrite (bil0l (@pairing_bilinear R X R^o j.+1)).
  have hTimeZero : is_measure_subset_integral Lam I (real_total_integrand k) 0%E.
    apply: (@subset_integral_almost_zero R (real_line_metric R) Lam
      (@lebesgue_scalar_is_measure R) I (real_total_integrand k)).
    apply/measure_almost_everywhere_on_implication.
    apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R) _
      (measure_almost_everywhere_true (@lebesgue_scalar_is_measure R))).
    move=> t _ ht; apply/real_total_integrand_graph.
    by rewrite hAlg.
  exact: measure_integral_unique hTime hTimeZero.
exact: EFin_inj (measure_integral_unique hI hZero).
Qed.
End CurrentCylinderHomotopy.
