(** Federer (1969), 4.2.28, p. 433. Cutting a signed
    degree-zero analytic block by a positive locus leaves
    its point current exactly when the point passes the cut. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  AlternatingPairing
  CurrentDomain CurrentSpaces CurrentEvaluation CurrentPointEvaluation
  CurrentIntegrationCriterion CurrentMultivectorDual MultivectorDualSealed
  CurrentDirac CurrentDiracRadonRepresentation
  CurrentMeasurableRestriction NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP
  PointMassMeasure PointMassIntegral PointMassRegularity
  CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral SlicePropertiesRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticZeroBlockCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW 0%N).
Local Notation UT := (current_domain R n W).
Local Notation Dirac := (@dirac_current R h2 n W hW).
Local Notation Rep :=
  (@is_integration_representable_current R h2 n 0%N W hW).
Local Notation variation T hT :=
  (@NormalisedCurrent.measure R h2 n 0%N W hW T hT).
Local Notation action := (@current_value R h2 n W hW 0%N).

(** Source for [analytic_zero_block_measurable_cut]:
    the degree-zero case of the cut assertion in Federer
    4.2.28, p. 433, from the signed Dirac description and
    the original characteristic test action in 4.1.7. *)
Theorem analytic_zero_block_measurable_cut (b : X) (hb : W b)
    (T : CT) (hT : Rep T) (A : set UT) :
  (T = Dirac b \/ T = - Dirac b) ->
  exists hA : measure_measurable (variation T hT) A,
    let c := @current_dirac_domain_point R n W b hb in
    @current_measurable_restriction R h2 n 0%N W hW T hT A hA =
      if pselect (A c) then T else 0.
Proof.
move=> hSign.
pose c := @current_dirac_domain_point R n W b hb.
have hD := @current_dirac_representable R h2 n W hW b hb.
have eT : variation T hT = @point_mass R UT c.
  case: hSign hT => eT hT; move: hT; rewrite eT => hT.
  - exact: (@current_dirac_variation R h2 n W hW b hb hT).
  have e : (-1 : R) *: Dirac b = - Dirac b by rewrite scaleN1r.
  move: hT; rewrite -e=> hT.
  by rewrite (@slice_variation_opp R h2 n 0%N W hW (Dirac b) hD hT)
    (@current_dirac_variation R h2 n W hW b hb hD).
have hA : measure_measurable (variation T hT) A.
  rewrite eT; exact: (@point_mass_every_set_measurable R UT c A).
exists hA.
apply: (@current_values_extensional R h2 n 0%N W hW) => phi.
pose eta := @NormalisedCurrent.auxiliary_density R h2 n 0%N W hW T hT.
pose F x := @MultivectorDual.evaluation R X 0%N (eta x)
  (@current_test_value R h2 n W hW 0%N phi (set_val x)).
pose chi := @CharacteristicFunction.value R UT A.
have hChi := @CharacteristicFunction.laws R UT A.
have hOriginal := distribution_representation_action
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n 0%N W hW T hT)) phi.
change (is_measure_integral (variation T hT) (real_total_integrand F)
  (action T phi)%:E) in hOriginal.
rewrite eT in hOriginal.
have hRestricted := @current_measurable_restriction_action R h2 n 0%N W hW
  T hT A hA phi.
have hPair x : pairing (eta x)
    (@current_test_value R h2 n W hW 0%N phi (set_val x)) = F x.
  by rewrite /F MultivectorDual.laws.
rewrite (funext hPair) eT in hRestricted.
have hCutIntegral := (@real_subset_characteristic_integral R UT
  (@point_mass R UT c) A chi F _ hChi).1 hRestricted.
have eAction := EFin_inj (measure_integral_unique hOriginal
  (@point_mass_real_integral R UT c F)).
have eCut := EFin_inj (measure_integral_unique hCutIntegral
  (@point_mass_real_integral R UT c (fun x => chi x * F x))).
rewrite eCut.
change (chi c * F c = action (if pselect (A c) then T else 0) phi).
rewrite /chi; case: pselect=> hAc.
- by rewrite (characteristic_on_set hChi hAc) mul1r eAction.
rewrite (characteristic_off_set hChi hAc) mul0r.
by rewrite -current_point_evaluation_values linear0.
Qed.
End AnalyticZeroBlockCut.
