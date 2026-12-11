(** Federer (1969), 4.2.26, pp. 427 and 431. Compact tests that
    ignore small cubical weights exhaust the weighted integral.
    Weak convergence on those tests gives the weighted lower
    limit inequality for compactly carried variations. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanAdditiveGroup RealMetricBackground
  CompactSupportFunctionUP CompactSupportProducts CompactCutoffUP CompactCutoff
  ExtendedRealOrderTopology ExtendedRealOrderLimit ExtendedRealLimitBounds
  ExtendedRealBoundsUP
  ExtendedLowerLimitUP ExtendedLowerLimit ExtendedConvergentLowerLimit
  ExtendedLowerLimitMonotone TotalExtendedLowerLimit
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality MeasureIncreasingConvergence
  SummableRealFunctionUP RadonMeasureUP RadonCompactScalarIntegral
  CubicalRetraction CubicalRetractionIntegralWeight
  NuDeformationTranslationIntegral NuDeformationWeightedConvergenceCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationWeightedConvergenceApprox.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Kc := (@compactly_supported_continuous_functions R E).
Local Notation total := partial_function_total.
Local Notation realf := real_total_integrand.
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation u d := (@cubical_retraction_weight R n d).
Local Notation w d := (@cubical_weight_power R n d).

(** Source for [nu_deformation_compact_measure_limit]: convergence
    on compact continuous tests, the weak variation convergence
    in Federer 4.2.26, p. 427, in the Euclidean metric of 4.2.7. *)
Definition nu_deformation_compact_measure_limit
    (rho : nat -> set E -> \bar R) (mu : set E -> \bar R) : Prop :=
  forall f : E -> R, Kc f -> exists (v : nat -> R) (b : R),
    (forall i, is_measure_integral (rho i) (realf f) (v i)%:E) /\
    is_measure_integral mu (realf f) b%:E /\
    extended_order_limit (fun i => (v i)%:E) b%:E.

Variables (K : set E) (hK : compact K).
Local Notation chi := (@compact_cutoff R E K (@metric_hausdorff R E)
  (@euclidean_locally_compact R n) hK).
Local Notation hChi := (@compact_cutoff_specification R E K
  (@metric_hausdorff R E) (@euclidean_locally_compact R n) hK).

(** Source for [nu_deformation_compact_weight_test]: the continuous
    small-weight cutoff for the cubical weight of Federer 4.2.7,
    p. 404, made compactly supported for 4.2.26, p. 427. *)
Definition nu_deformation_compact_weight_test d k a (x : E) : R :=
  @nu_deformation_weight_profile R n d k a x * chi x.
Local Notation test := nu_deformation_compact_weight_test.

(** Source for [nu_deformation_compact_weight_test_laws]: the
    compact tests for 4.2.26, p. 427, are nonnegative, increase
    to the weight on the nonsingular part of K, and each
    vanishes near the singular set as used on p. 431. *)
Lemma nu_deformation_compact_weight_test_laws d k a :
  Kc (test d k a) /\
  (forall x, 0 <= test d k a x /\ ((test d k a x)%:E <= w d (a + x))%E) /\
  (forall x, u d (a + x) <= ((k.+1%:R : R)^-1) -> test d k a x = 0).
Proof.
split.
  apply: compact_support_continuous_multiplier.
    exact: nu_deformation_weight_profile_continuous.
  exact: compact_cutoff_function hChi.
split; last first.
  move=> x hx.
  by rewrite /test (@nu_deformation_weight_profile_zero R n d k a x hx) mul0r.
move=> x.
have [hG0 hG] := @nu_deformation_weight_profile_bounds R n d k a x.
have /andP [hx0 hx1] := compact_cutoff_range hChi x.
split; first exact: mulr_ge0 hG0 hx0.
apply: le_trans _ hG; rewrite lee_fin /test.
by have := ler_wpM2l hG0 hx1; rewrite mulr1.
Qed.

(** Source for [nu_deformation_compact_weight_integrals]: the
    compact tests exhaust the weighted integral of a finite
    variation, by increasing convergence 2.4.7, p. 84, and
    the singular-set property used in 4.2.9, p. 406. The
    argument includes degree zero with Federer's convention. *)
Lemma nu_deformation_compact_weight_integrals (mu : set E -> \bar R)
    (hm : is_measure mu) (hr : is_radon_measure mu) d a :
  measure_almost_everywhere mu K -> (W mu d a < +oo)%E ->
  extended_increases_to (fun k =>
    (radon_compact_integral hm hr (test d k a))%:E) (W mu d a).
Proof.
move=> hCarry hFinite.
pose f k x := (test d k a x)%:E.
pose g := total_extended_lower_limit f.
have hMon k l : (k <= l)%N -> forall x, (f k x <= f l x)%E.
  move=> hkl x; rewrite /f lee_fin /test.
  have /andP [hChi0 _] := compact_cutoff_range hChi x.
  exact: (ler_wpM2r hChi0
    (@nu_deformation_weight_profile_monotone R n d k l a x hkl)).
have hPos k : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (total (f k))).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))
    => x _; exists (f k x); split=> //.
  rewrite /f lee_fin.
  exact: ((nu_deformation_compact_weight_test_laws d k a).2.1 x).1.
have hStep k : measure_almost_everywhere mu
    (partial_extended_le_locus (total (f k)) (total (f k.+1))).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))
    => x _; exists (f k x), (f k.+1 x); split=> //; split=> //.
  exact: hMon k k.+1 (leqnSn k) x.
have hI k : is_measure_integral mu (total (f k))
    (radon_compact_integral hm hr (test d k a))%:E.
  have h := radon_compact_integral_laws hm hr
    (nu_deformation_compact_weight_test_laws d k a).1.
  apply: (measure_integral_graph_equivalent _ h) => x z.
  by rewrite real_total_integrand_graph.
have hPosWeight : measure_almost_everywhere mu [set x | 0 < u d (a + x)].
  have hNull := @nu_deformation_weighted_integral_null R n mu d a hm hFinite.
  apply: (measure_null_subset hm _ hNull) => x hx /=.
  rewrite [x + a]addrC; apply/eqP.
  have /andP [hx0 _] := federer_4_2_6_weight_bounds d (a + x).
  by rewrite eq_le hx0 andbT leNgt; apply/negP.
have hEq : measure_almost_equal mu (total (fun x => w d (a + x))) (total g).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_and hm hCarry hPosWeight)) => x [hx hPosX].
  have hUpper k : (f k x <= w d (a + x))%E :=
    ((nu_deformation_compact_weight_test_laws d k a).2.1 x).2.
  have [j hj] := @nu_deformation_weight_profile_eventual R n d a x hPosX.
  have hHit : f j x = w d (a + x).
    by rewrite /f /test (compact_cutoff_on_set hChi hx) mulr1.
  have hL := extended_lower_limit_laws (fun k => f k x).
  have hGE : (w d (a + x) <= g x)%E.
    apply: (extended_lower_limit_eventual_bound hL).
    exists j=> k hk; by rewrite -hHit; exact: hMon j k hk x.
  have hLE : (g x <= w d (a + x))%E.
    apply: (extended_real_supremum_least hL) => c [k hk].
    exact: le_trans (hk k (leqnn k)) (hUpper k).
  have eg : g x = w d (a + x) by apply/eqP; rewrite eq_le hLE hGE.
  exists (w d (a + x)); split=> //; exact: eg.
have hW := (@nu_deformation_weighted_integral_laws R n mu d a hm hr).1.
have hG := measure_integral_almost_equal hm hW hEq.
exact: (@measure_increasing_integral_values R E mu hm (fun k => total (f k))
  (total g) _ _ (total_extended_lower_limit_specification f) hPos hStep hI hG).
Qed.

(** Source for [nu_deformation_weighted_integral_lower_limit]:
    the lower bound for weighted weak variation in Federer
    4.2.26, pp. 427 and 431. Each continuous cutoff is also a
    test of the weak convergence on the common compact. *)
Lemma nu_deformation_weighted_integral_lower_limit
    (rho : nat -> set E -> \bar R) (mu : set E -> \bar R) d a :
  (forall i, is_measure (rho i) /\ is_radon_measure (rho i)) ->
  is_measure mu -> is_radon_measure mu -> measure_almost_everywhere mu K ->
  nu_deformation_compact_measure_limit rho mu -> (W mu d a < +oo)%E ->
  (W mu d a <= extended_lower_limit (fun i => W (rho i) d a))%E.
Proof.
move=> hR hm hr hCarry hWeak hFinite.
have hInc := @nu_deformation_compact_weight_integrals mu hm hr d a
  hCarry hFinite.
apply: (extended_order_limit_upper_bound hInc.2) => k.
have [hKc [hBound _]] := nu_deformation_compact_weight_test_laws d k a.
have [v [b [hV [hB hLim]]]] := hWeak _ hKc.
have eb := measure_integral_unique (radon_compact_integral_laws hm hr hKc) hB.
rewrite eb.
rewrite -(extended_lower_limit_unique (extended_lower_limit_laws _)
  (extended_convergent_lower_limit hLim)).
apply: extended_lower_limit_pointwise_monotone => i.
have [hmI hrI] := hR i.
apply: (measure_integral_monotone hmI (hV i)
  (@nu_deformation_weighted_integral_laws R n (rho i) d a hmI hrI).1).
apply: (measure_almost_everywhere_mono hmI _
  (measure_almost_everywhere_true hmI))
  => x _.
exists (test d k a x)%:E, (w d (a + x)); split.
  exact/real_total_integrand_graph.
split; first by [].
exact: (hBound x).2.
Qed.

(** Source for [nu_deformation_compact_measure_limit_subsequence]:
    the weak variation limits of 4.2.26, p. 427, remain valid
    at the common subsequence used in the deformation, p. 431. *)
Lemma nu_deformation_compact_measure_limit_subsequence
    (rho : nat -> set E -> \bar R) (mu : set E -> \bar R) (phi : nat -> nat) :
  nu_deformation_compact_measure_limit rho mu ->
  (forall i, (i <= phi i)%N) ->
  nu_deformation_compact_measure_limit (fun i => rho (phi i)) mu.
Proof.
move=> hWeak hIndex f hf.
have [v [b [hV [hB [hLo hHi]]]]] := hWeak f hf.
exists (fun i => v (phi i)), b; split=> //; split=> //; split.
  move=> c hc; have [N hN] := hLo c hc.
  exists N=> j hj; exact: hN (phi j) (leq_trans hj (hIndex j)).
move=> c hc; have [N hN] := hHi c hc.
exists N=> j hj; exact: hN (phi j) (leq_trans hj (hIndex j)).
Qed.
End NuDeformationWeightedConvergenceApprox.
