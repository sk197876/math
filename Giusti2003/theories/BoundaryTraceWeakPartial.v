(** Giusti (2003), Theorem 10.5, p. 354. Identify the selected
    trace-preserving cluster point by the distributional limit of
    the tangential difference quotients. The signed test identity
    follows Gilbarg and Trudinger Lemma 7.24. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions FiniteCoordinates
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  SmoothCompactSet SmoothTestSpaces SmoothFunctionSupport SmoothTestEvaluation
  LpConjugatePair MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff
  TotalScalarPairingValue TotalLpPairingBound.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability SobolevCompactTestLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTraceWeakPartial.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hUM : measure_measurable Leb (U : set T).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hM := (measure_restrict_is_measure hm U).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation diff j theta := (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex j)) theta).
Local Notation Pair rho f g := (total_scalar_pairing rho f g).
Variables (p q : R).
Hypothesis hC : is_lp_conjugate_pair q%:E p%:E.
Local Notation L rho := (total_scalar_lp rho p%:E).

Theorem giusti_10_5_weak_partial_of_paired_cluster (mass : R)
    (u w : X -> R) (j : 'I_n) (v : nat -> X -> R) :
  1 < p -> 0 <= mass -> mu setT=mass%:E -> L mu u -> L mu w ->
  (forall theta : DT, forall epsilon : R, 0 < epsilon -> exists n0 : nat, forall i,
    (n0 <= i)%N -> `|Pair mu (tv theta) (v i)+Pair mu (tv (diff j theta)) u| < epsilon) ->
  (forall theta : DT, forall n0 epsilon, 0 < epsilon -> exists i,
    (n0 <= i)%N /\ `|Pair mu (tv theta) (v i)-Pair mu (tv theta) w| < epsilon) ->
  has_weak_derivative hU (gt_one_coordinate_multiindex j) u w.
Proof.
move=> hp hMass0 hMass hu hw hLim hCl.
have hLocal f : L mu f -> @locally_integrable R n U f :=
  @gt_7_22_lp_locally_integrable R n U p mass f hp hMass0 hMass.
split; [exact: hLocal hu|exact: hLocal hw|move=> theta].
pose a := Pair mu (tv (diff j theta)) u.
pose b := Pair mu (tv theta) w.
have hNear epsilon : 0 < epsilon -> `|b+a| < epsilon.
  move=> he.
  have he2 : 0 < epsilon/2 by rewrite divr_gt0 ?ltr0n.
  have [n0 hn0] := hLim theta _ he2.
  have [i [hi hClose]] := hCl theta n0 _ he2.
  have hL := hn0 i hi.
  pose P := Pair mu (tv theta) (v i).
  have e : b+a = -(P-b)+(P+a) by ring.
  rewrite e; apply: le_lt_trans (ler_normD _ _) _.
  rewrite normrN.
  have hSum := ltrD hClose hL.
  have h : epsilon/2*2=epsilon by rewrite -mulrA mulVf ?mulr1 // pnatr_eq0.
  have e2 : epsilon/2+epsilon/2=epsilon by move: h; rewrite mulr_natr mulr2n.
  by rewrite e2 in hSum.
have eB : b= -a.
  have hZ : b+a=0.
    apply/eqP; rewrite -normr_le0; apply/ler_addgt0Pr=> epsilon he.
    by rewrite add0r; exact: ltW (hNear epsilon he).
  lra.
have hq : 1 <= q by move: (lp_conjugate_pair_admissible hC).1; rewrite lee_fin.
exists a; split.
- have hTheta := @gt_7_24_smooth_test_lp R n U hU (diff j theta) q hq.
  have hI := (@total_lp_pairing_specification_and_bound R T mu hM q%:E p%:E
    (tv (diff j theta)) u hC hTheta hu).1.
  apply: (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hUM).1.
  have e : (fun x : T => tv (diff j theta) x*u x) = fun x : T => u x*tv (diff j theta) x.
    by apply: funext=> x; rewrite mulrC.
  by rewrite e in hI.
have hTheta := @gt_7_24_smooth_test_lp R n U hU theta q hq.
have hI := (@total_lp_pairing_specification_and_bound R T mu hM q%:E p%:E (tv theta) w hC hTheta hw).1.
rewrite expr1 mulN1r -eB.
apply: (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hUM).1.
have e : (fun x : T => tv theta x*w x) = fun x : T => w x*tv theta x.
  by apply: funext=> x; rewrite mulrC.
by rewrite e in hI.
Qed.
End BoundaryTraceWeakPartial.
