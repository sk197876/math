(** Gilbarg and Trudinger (2001), Lemma 7.24, p. 169.
    A bounded quotient family with the printed signed pairing limit
    gives the actual first weak derivative and preserves the bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions FiniteCoordinates
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  LpConjugatePair MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral RestrictedIntegralIdentity SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarPairingValue TotalScalarPairing TotalLpPairingBound.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability.
From GT2001 Require Import WeakLpCompactness SobolevCompactTestLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuotientLimit.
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
Variables (p q mass K : R) (u : X -> R) (v : nat -> X -> R) (j : 'I_n).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Pair f g := (total_scalar_pairing mu f g).

Section IndependentInputExponent.
Variables (s t : R).

(** The original function and the bounded quotient sequence
    may use independent exponents. The signed derivative test
    for the original function uses its own conjugate exponent. *)
Theorem gt_7_24_weak_derivative_from_quotient_pairing_limit_exponents :
  1 < p -> is_lp_conjugate_pair q%:E p%:E ->
  1 < s -> is_lp_conjugate_pair t%:E s%:E ->
  0 <= mass -> mu setT=mass%:E -> measure_measurable Leb (U : set T) ->
  0 <= K -> total_scalar_lp mu s%:E u -> (forall n, L (v n) /\ N (v n) <= K) ->
  (forall theta : DT, forall epsilon : R, 0 < epsilon -> exists n0 : nat, forall i,
    (n0 <= i)%N -> `|Pair (tv theta) (v i)+Pair (tv (diff j theta)) u| < epsilon) ->
  exists w : X -> R, L w /\ N w <= K /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) u w.
Proof.
move=> hp hpq hs hst hMa hMass hUM hK hu hv hLim.
have [w [hw [hW hCluster]]] := @gt_5_4_bounded_lp_sequence_weak_cluster R T mu hM p q v K hpq hK hv.
exists w; split=> //; split=> //.
have hLocal f : L f -> @locally_integrable R n U f :=
  @gt_7_22_lp_locally_integrable R n U p mass f hp hMa hMass.
split.
- exact: (@gt_7_22_lp_locally_integrable R n U s mass u hs hMa hMass hu).
- exact: hLocal hw.
move=> theta.
have hq : 1 <= q by move: (lp_conjugate_pair_admissible hpq).1; rewrite lee_fin.
have hTheta := @gt_7_24_smooth_test_lp R n U hU theta q hq.
have ht1 : 1 <= t by move: (lp_conjugate_pair_admissible hst).1; rewrite lee_fin.
have hDTheta := @gt_7_24_smooth_test_lp R n U hU (diff j theta) t ht1.
pose c := Pair (tv (diff j theta)) u.
pose b := Pair (tv theta) w.
have hClose epsilon : 0 < epsilon -> `|b+c| < epsilon.
  move=> he.
  have he2 : 0 < epsilon/2 by rewrite divr_gt0 ?ltr0n.
  have [n0 hn0] := hLim theta _ he2.
  have hTest f : f \in [:: tv theta] -> total_scalar_lp mu q%:E f.
    by rewrite inE=> /eqP ->.
  have [i [hi hI]] := hCluster n0 [:: tv theta] _ hTest he2.
  have hf : tv theta \in [:: tv theta] by rewrite inE eqxx.
  have [d [a [hd [ha hCl]]]] := hI (tv theta) hf.
  have hPairV := (@total_lp_pairing_specification_and_bound R T mu hM q%:E p%:E
    (tv theta) (v i) hpq hTheta (hv i).1).1.
  have hPairW := (@total_lp_pairing_specification_and_bound R T mu hM q%:E p%:E
    (tv theta) w hpq hTheta hw).1.
  have ed := EFin_inj (measure_integral_unique hd hPairV).
  have ea := EFin_inj (measure_integral_unique ha hPairW).
  have ht := hn0 i hi.
  pose f := Pair (tv theta) (v i).
  rewrite -/f -/b in ed ea; subst d a.
  have ePoint : b+c = -(f-b)+(f+c) by ring.
  rewrite ePoint; apply: le_lt_trans (ler_normD _ _) _.
  rewrite normrN.
  have hSum := ltrD hCl ht.
  have eHalf : epsilon/2+epsilon/2=epsilon.
    have he2Prod : epsilon/2*2=epsilon by rewrite -mulrA mulVf ?mulr1 // pnatr_eq0.
    by move: he2Prod; rewrite mulr_natr mulr2n.
  by rewrite eHalf in hSum.
have hZ : b+c = 0.
  apply/eqP; rewrite -normr_le0.
  apply/ler_addgt0Pr=> epsilon he; rewrite add0r.
  exact: ltW (hClose epsilon he).
have eB : b = -c by lra.
exists c; split.
- apply: (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hUM).1.
  have h := (@total_lp_pairing_specification_and_bound R T mu hM t%:E s%:E
    (tv (diff j theta)) u hst hDTheta hu).1.
  have e : (fun x : T => tv (diff j theta) x*u x) = (fun x : T => u x*tv (diff j theta) x).
    by apply: funext=> x; rewrite mulrC.
  by rewrite e in h.
rewrite expr1 mulN1r -eB.
apply: (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hUM).1.
have h := (@total_lp_pairing_specification_and_bound R T mu hM q%:E p%:E (tv theta) w hpq hTheta hw).1.
have e : (fun x : T => tv theta x*w x) = (fun x : T => w x*tv theta x).
  by apply: funext=> x; rewrite mulrC.
by rewrite e in h.
Qed.
End IndependentInputExponent.

Theorem gt_7_24_weak_derivative_from_quotient_pairing_limit :
  1 < p -> is_lp_conjugate_pair q%:E p%:E ->
  0 <= mass -> mu setT=mass%:E -> measure_measurable Leb (U : set T) ->
  0 <= K -> L u -> (forall n, L (v n) /\ N (v n) <= K) ->
  (forall theta : DT, forall epsilon : R, 0 < epsilon -> exists n0 : nat, forall i,
    (n0 <= i)%N -> `|Pair (tv theta) (v i)+Pair (tv (diff j theta)) u| < epsilon) ->
  exists w : X -> R, L w /\ N w <= K /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) u w.
Proof.
move=> hp hpq.
exact: (@gt_7_24_weak_derivative_from_quotient_pairing_limit_exponents
  p q hp hpq hp hpq).
Qed.
End QuotientLimit.
