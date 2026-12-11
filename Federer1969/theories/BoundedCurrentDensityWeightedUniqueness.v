(** Federer (1969), 4.1.31(2), p. 390:
    compare the nonnegative scalar multiples
    of two unit orientation densities on
    an overlap. Normalize both by the
    same positive constant and use the
    bounded-density uniqueness of 4.1.7,
    p. 358. This supporting implication
    requires no finiteness of total mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms CurrentCoefficientNorms CurrentDomain
  CurrentSpaces CurrentIntegrationCriterion CurrentMultivectorDual
  MultivectorDualSealed SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  DistributionVariationDomain DistributionIntegrationRepresentationUP
  DistributionIntegralFieldUP DistributionIntegralActionScale
  CurrentWeakDensityScale BoundedCurrentDensityUniqueness
  OpenFamilyTopologyMathcomp PartialFunctionBasic MeasureUP MeasureAlmostUP
  MeasureAlmostBasic RadonMeasureUP MeasurableFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeightedCurrentDensityUniqueness.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation Y := (A_m X R^o m).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation hE := (@current_smooth_space_laws R h2 n U hU m).
Local Notation dvalues := (@distribution_domain_values R
  (real_norm_metric_space hNX) U Y DT (smooth_test_values_hom hE)).

(** Source for [bounded_current_density_weighted_almost_unique]:
    the actual overlap equation between
    p1 eta1 and p2 eta2 in
    4.1.31(2), p. 390, first
    holds almost everywhere by the
    preceding bounded-density uniqueness theorem.
    The original nonnegative coefficients may
    vanish. All tests and the original
    Radon measure on U are retained. *)
Theorem bounded_current_density_weighted_almost_unique
    (mu : set UT -> \bar R) (a b : UT -> V)
    (S T : C) (p q : R) :
  @is_current_integration_representation R h2 n m U hU S mu a ->
  @is_current_integration_representation R h2 n m U hU T mu b ->
  (forall x, VN (a x) <= 1) -> (forall x, VN (b x) <= 1) ->
  0 <= p -> 0 <= q -> p*:S = q*:T ->
  measure_almost_everywhere mu [set x | p*:a x = q*:b x].
Proof.
move=> hS hT hAUnit hBUnit hP hQ hEqual.
have hMu := distribution_representation_measure hS.
have hRadon := distribution_representation_radon hS.
pose d := p+q+1.
have hD : 0<d by rewrite /d; lra.
have hD0 : d != 0 := lt0r_neq0 hD.
pose c := p/d.
pose e := q/d.
have hC : 0<=c /\ c<=1.
  split; first exact: divr_ge0 hP (ltW hD).
  rewrite /c ler_pdivrMr // mul1r /d; lra.
have hEUnit : 0<=e /\ e<=1.
  split; first exact: divr_ge0 hQ (ltW hD).
  rewrite /e ler_pdivrMr // mul1r /d; lra.
have hScaledBound (r : R) (g : UT -> V)
    (hR : 0<=r /\ r<=1) (hG : forall x, VN (g x)<=1) x :
    VN (r*:g x)<=1.
  rewrite (real_seminorm_scale hVN.1) (ger0_norm hR.1).
  have hMult : r*VN (g x)<=r*1 := ler_wpM2l hR.1 (hG x).
  rewrite mulr1 in hMult.
  exact: le_trans hMult hR.2.
have hA := @current_weak_density_scale_measurable R h2 n m UT mu hMu a c
  (distribution_representation_weak_measurable hS).
have hB := @current_weak_density_scale_measurable R h2 n m UT mu hMu b e
  (distribution_representation_weak_measurable hT).
have hSA := @distribution_integral_action_scaled R UT Y V DT mu hMu
  ed a dvalues (action S) c (distribution_representation_action hS).
have hTB := @distribution_integral_action_scaled R UT Y V DT mu hMu
  ed b dvalues (action T) e (distribution_representation_action hT).
have hScaled : c*:S=e*:T.
  change ((p*d^-1)*:S=(q*d^-1)*:T).
  by rewrite [p*d^-1]mulrC [q*d^-1]mulrC -!scalerA hEqual.
have hShared : c*:action S=e*:action T by rewrite -!linearZ hScaled.
rewrite -hShared in hTB.
have hAlmost := @bounded_current_density_almost_unique R h2 n m U hU
  mu hMu hRadon (fun x=>c*:a x) (fun x=>e*:b x) hA hB
  (@hScaledBound c a hC hAUnit) (@hScaledBound e b hEUnit hBUnit)
  (c*:action S) hSA hTB.
have hLeft : d*c=p by rewrite /c mulrC divfK.
have hRight : d*e=q by rewrite /e mulrC divfK.
apply: (@measure_almost_everywhere_mono R UT mu hMu _ _ _ hAlmost)=>x hx.
have h := congr1 (fun v : V=>d*:v) hx.
by rewrite !scalerA hLeft hRight in h.
Qed.
End WeightedCurrentDensityUniqueness.
