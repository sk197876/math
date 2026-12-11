(** Gilbarg and Trudinger (2001), Lemma 7.24, p. 169.
    Integrate the actual local forward quotients against compact
    tests and recover the original weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions FiniteCoordinates
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  SmoothCompactSet SmoothTestSpaces SmoothFunctionSupport SmoothTestEvaluation
  LpConjugatePair MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff
  TotalScalarPairingValue TotalLpPairingBound.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLonePassage MollificationLpRestriction.
From GT2001 Require Import SobolevWeakQuotientLimit SobolevCompactTestLp SobolevQuotientIntegration SobolevQuotientPairingLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalQuotients.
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
Local Notation delta := (@gt_7_24_difference_quotient R n).
Local Notation Pair rho f g := (total_scalar_pairing rho f g).
Variables (p q : R).
Hypothesis hC : is_lp_conjugate_pair q%:E p%:E.
Local Notation L rho := (total_scalar_lp rho p%:E).
Local Notation N rho := (finite_total_scalar_lp_norm rho p%:E).

Local Lemma gt_7_24_pairing_subset_agreement (f g w : X -> R) :
  total_scalar_lp mu q%:E f -> L mu g -> total_scalar_lp Leb q%:E f -> L Leb w ->
  (forall x, U x -> f x*w x = f x*g x) -> (forall x, ~U x -> f x*w x=0) ->
  Pair mu f g = Pair Leb f w.
Proof.
move=> hf hg hfL hw hon hoff.
have hLocal := (@total_lp_pairing_specification_and_bound R T mu hM q%:E p%:E f g hC hf hg).1.
have hWhole := (@total_lp_pairing_specification_and_bound R T Leb hm q%:E p%:E f w hC hfL hw).1.
have hI := (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hUM).1 hLocal.
have hChart := (@real_subset_integral_total R T Leb U (fun x => f x*g x)
  (fun x => f x*w x) _ hon hoff).1 hI.
exact: EFin_inj (measure_integral_unique hChart hWhole).
Qed.

(** Lemma 7.24, p. 169. The signed test integrals of the local
    quotients converge to the test integral of the derivative.
    Keeping this passage explicit lets Giusti 10.5 identify a
    weak cluster point selected for its boundary trace. *)
Lemma gt_7_24_local_difference_quotient_pairing_limit
    (mass : R) (u : X -> R) (j : 'I_n) (h : nat -> R) (v : nat -> X -> R) :
  1 < p -> 0 <= mass -> mu setT=mass%:E -> L mu u ->
  (forall i, L mu (v i)) ->
  (forall eps : R, 0 < eps -> exists n0, forall i, (n0 <= i)%N -> 0 < `|h i| < eps) ->
  (forall C : smooth_compact_set GX U, exists k, forall i, (k <= i)%N ->
    forall x, smooth_compact_carrier C x -> v i x = delta (ex j) (h i) (total_scalar_cutoff U u) x) ->
  forall theta : DT, forall epsilon : R, 0 < epsilon -> exists n0 : nat, forall i,
    (n0 <= i)%N -> `|Pair mu (tv theta) (v i)+Pair mu (tv (diff j theta)) u| < epsilon.
Proof.
move=> hp hMa hMass hu hv hLim hMatch theta epsilon he.
pose u0 := total_scalar_cutoff U u.
have hu0 := (@gt_7_2_zero_extension_lp_isometry R T Leb hm p (ltW hp) U hUM u hu).1.
have hu1 := @gt_7_5_finite_mass_lone R T mu hM p hp mass u hMa hMass hu.
have hu01 := (@gt_7_2_zero_extension_lp_isometry R T Leb hm 1 (lexx _) U hUM u hu1).1.
have hq : 1 <= q by move: (lp_conjugate_pair_admissible hC).1; rewrite lee_fin.
have [d [hd hEps]] := @gt_7_24_smooth_test_quotient_pairing_limit R n U hU p q u0 theta j hC hu0 hu01 epsilon he.
have [N0 hN0] := hLim d hd.
have [C hC0] := smooth_test_support_bound hE theta.
have hOff : forall x, ~ smooth_compact_carrier C x -> tv theta x=0.
  exact: (smooth_function_compact_support_iff hE C (smooth_test_inclusion hE theta)).1 hC0.
have [N1 hN1] := hMatch C.
exists (maxn N0 N1)=> i hi.
have hi0 := leq_trans (leq_maxl N0 N1) hi.
have hi1 := leq_trans (leq_maxr N0 N1) hi.
have hEq1 : Pair mu (tv theta) (v i) = Pair Leb (tv theta) (delta (ex j) (h i) u0).
  apply: gt_7_24_pairing_subset_agreement.
  - exact: (@gt_7_24_smooth_test_lp R n U hU theta q hq).
  - exact: (hv i).
  - exact: (@gt_7_24_smooth_test_global_lp R n U hU theta q hq).
  - exact: (@gt_7_24_difference_quotient_in_lp R n p (ex j) (h i) u0 hu0).
  - move=> x _; case: (pselect (smooth_compact_carrier C x))=> hx.
    - by rewrite (hN1 i hi1 x hx).
    by rewrite hOff // !mul0r.
  move=> x hx; have h0 : tv theta x=0 := smooth_test_value_outside hE theta hx.
  by rewrite h0 mul0r.
have hEq2 : Pair mu (tv (diff j theta)) u = Pair Leb (tv (diff j theta)) u0.
  apply: gt_7_24_pairing_subset_agreement=> //.
  - exact: (@gt_7_24_smooth_test_lp R n U hU (diff j theta) q hq).
  - exact: (@gt_7_24_smooth_test_global_lp R n U hU (diff j theta) q hq).
  - by move=> x hx; rewrite /u0 total_scalar_cutoff_on.
  by move=> x hx; rewrite /u0 total_scalar_cutoff_off // mulr0.
by rewrite hEq1 hEq2; exact: hEps _ (hN0 i hi0).
Qed.

Theorem gt_7_24_weak_derivative_from_local_difference_quotients
    (mass K : R) (u : X -> R) (j : 'I_n) (h : nat -> R) (v : nat -> X -> R) :
  1 < p -> 0 <= mass -> mu setT=mass%:E -> 0 <= K -> L mu u ->
  (forall i, L mu (v i) /\ N mu (v i) <= K) ->
  (forall eps : R, 0 < eps -> exists n0, forall i, (n0 <= i)%N -> 0 < `|h i| < eps) ->
  (forall C : smooth_compact_set GX U, exists k, forall i, (k <= i)%N ->
    forall x, smooth_compact_carrier C x -> v i x = delta (ex j) (h i) (total_scalar_cutoff U u) x) ->
  exists w : X -> R, L mu w /\ N mu w <= K /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) u w.
Proof.
move=> hp hMa hMass hK hu hv hLim hMatch.
apply: (@gt_7_24_weak_derivative_from_quotient_pairing_limit R n U hU p q mass K u v j
  hp hC hMa hMass hUM hK hu hv).
exact: (@gt_7_24_local_difference_quotient_pairing_limit mass u j h v hp hMa hMass hu
  (fun i => (hv i).1) hLim hMatch).
Qed.
End LocalQuotients.
