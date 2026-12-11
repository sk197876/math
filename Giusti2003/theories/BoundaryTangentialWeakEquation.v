(** Giusti (2003), Theorem 10.5, p. 354. Differentiating the
    homogeneous constant-coefficient equation in a tangential
    direction preserves its signed weak flux equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  Distributions DistributionIteratedDerivative SymmetricMonomialTuples EuclideanLebesgueDimensions
  MeasureUP MeasureSubsetIntegral MeasureIntegralUniqueness RealSubsetIntegralAgreement
  SummableRealFunctionUP EllipticFiniteTestIntegrals EllipticSymbolOperator SymmetricForms
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevWeakFiniteSum SobolevLocalIntegrability.
From GT2001 Require Import SobolevMixedWeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialWeakEquation.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation SM := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hSM := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU SM ev hSM D hD).
Local Notation test i theta := (Q (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta).
Local Notation W j := (has_weak_derivative hU (gt_one_coordinate_multiindex j)).
Local Notation S f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Lemma giusti_10_5_homogeneous_flux_partial (s : 'I_m) (F G : 'I_m -> X -> R) :
  (forall theta : DT, S (fun x => \sum_(i < m) F i x*tv (test i theta) x) 0) ->
  (forall i, W s (F i) (G i)) ->
  forall theta : DT, S (fun x => \sum_(i < m) G i x*tv (test i theta) x) 0.
Proof.
move=> hF hG theta.
have hSigned i : exists a,
    S (fun x => F i x*tv (test i (test s theta)) x) a /\ S (fun x => G i x*tv (test i theta) x) (-a).
  have [_ _ hTest] := hG i.
  have [a [hA hB]] := hTest (test i theta).
  exists a; split; last by rewrite expr1 mulN1r in hB.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hA)=> x hx.
  by rewrite (@gt_7_3_mixed_test_differentials R m U hU s i theta x hx).
have [a hA] := choice hSigned.
have h := @elliptic_finite_test_subset_integrals_sum R T Leb hm U [the finType of 'I_m]
  _ a (fun i => (hA i).1).
have h0 := EFin_inj (measure_integral_unique h (hF (test s theta))).
have hN := @elliptic_finite_test_subset_integrals_sum R T Leb hm U [the finType of 'I_m]
  _ (fun i => -a i) (fun i => (hA i).2).
by rewrite sumrN h0 oppr0 in hN.
Qed.

Variable k : nat.
Variable A : S_m (Hom X (R_n R k)) R^o 2.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hmu := (measure_restrict_is_measure hm (U : set T)).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Variable mass : R.
Hypotheses (hMass : 0 <= mass) (hMassE : mu setT=mass%:E).
Local Notation entry := (elliptic_coefficient A).
Local Notation flux F i j x := (\sum_(l < m) \sum_(z < k) entry i j l z*F l z x).

Theorem giusti_10_5_homogeneous_coordinate_system_partial (s : 'I_m) (F G : 'I_m -> 'I_k -> X -> R) :
  (forall l z, LP (F l z) /\ LP (G l z) /\ W s (F l z) (G l z)) ->
  (forall j theta, S (fun x => \sum_(i < m) flux F i j x*tv (test i theta) x) 0) ->
  forall j theta, S (fun x => \sum_(i < m) flux G i j x*tv (test i theta) x) 0.
Proof.
move=> hWeak hEquation j.
apply: (@giusti_10_5_homogeneous_flux_partial s (fun i x => flux F i j x) (fun i x => flux G i j x)).
- exact: hEquation j.
have hp : (1:R) < 2 by rewrite ltr1n.
have pair_scale C f g : LP f -> LP g -> W s f g ->
    LP (fun x => C*f x) /\ LP (fun x => C*g x) /\ W s (fun x => C*f x) (fun x => C*g x).
  move=> hf hg [_ _ hTest].
  have hfC := @total_scalar_lp_scale R T mu hmu (2:R)%:E C f hf.
  have hgC := @total_scalar_lp_scale R T mu hmu (2:R)%:E C g hg.
  split=> //; split=> //; split.
  - exact: (@gt_7_22_lp_locally_integrable R m U 2 mass _ hp hMass hMassE hfC).
  - exact: (@gt_7_22_lp_locally_integrable R m U 2 mass _ hp hMass hMassE hgC).
  move=> theta; have [a [ha hb]] := hTest theta.
  rewrite expr1 mulN1r in hb.
  exists (C*a); rewrite expr1 mulN1r; split.
  - apply: (@real_subset_integral_agreement R T Leb U _ _ _ _
      (@elliptic_test_subset_integral_scale R T Leb hm U _ _ C ha)).
    by move=> x _; rewrite mulrA.
  have hbC := @elliptic_test_subset_integral_scale R T Leb hm U _ _ C hb.
  rewrite mulrN in hbC.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hbC).
  by move=> x _; rewrite mulrA.
move=> i.
have hSum l := @gt_7_3_finite_weak_sum R m U hU 2 mass hp hMass hMassE s [the finType of 'I_k]
  (fun z x => entry i j l z*F l z x) (fun z x => entry i j l z*G l z x)
  (fun z => pair_scale (entry i j l z) (F l z) (G l z) (hWeak l z).1 (hWeak l z).2.1 (hWeak l z).2.2).
exact: (@gt_7_3_finite_weak_sum R m U hU 2 mass hp hMass hMassE s [the finType of 'I_m]
  _ _ hSum).2.2.
Qed.
End BoundaryTangentialWeakEquation.
