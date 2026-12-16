(** Menne (2013), Lemma 3.6, p. 725. Apply the local quotient criterion
    on a fixed interior ball with uniform bounds for small steps. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanStiefelInnerSplitting EuclideanCoordinateMetric
  InnerNorm InnerNormInequalities InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions EuclideanBallVolume
  FiniteCoordinates SphereIntegralParametric NormDifferentialUP SmoothCompactSet CompactNormDomainRadius
  EuclideanCompactLebesgueData LpConjugatePair ConjugateExponents
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction PartialFunctionBasic
  MeasureLpAlmostEquality TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff
  TotalScalarLpAlmostEquality.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevQuotientIntegration SobolevDifferenceQuotientCriterion
  PotentialMorreyMollification MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FixedBallWeakDerivativeFromQuotients.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation Q d h f := (@gt_7_24_difference_quotient R m (ex d) h f).

Theorem menne_3_6_fixed_ball_weak_derivative_from_quotients
    (r tau p K : R) (f : X -> R) (d : 'I_m) :
  0 < r -> 0 < tau -> 2 <= p -> 0 <= K -> L (B r) (2:R) f ->
  (forall h, 0 < h -> h < tau ->
    L (B r) (2:R) (Q d h f) /\
    L (B r) p (Q d h f) /\ N (B r) p (Q d h f) <= K) ->
  exists w : X -> R, L (B r) p w /\ N (B r) p w <= K /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex d) f w.
Proof.
move=> hr hTau hp hK hf hQ.
have hp1 : 1 < p := lt_le_trans (ltr1n R 2) hp.
pose U := B r.
pose mass := @euclidean_unit_ball_volume R m*r^+m.
have hMass : mu U setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hMass0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
pose q := finite_conjugate_exponent p.
have hPairP : is_lp_conjugate_pair q%:E p%:E.
  apply: lp_conjugate_pair_symmetric.
  by left; exists p.
have hPair2 : is_lp_conjugate_pair (2:R)%:E (2:R)%:E.
  left; exists 2; split; first by rewrite ltr1n.
  split=> //.
  have he : (2:R) - 1 = 1 by lra.
  by rewrite /finite_conjugate_exponent he divr1.
apply: (@gt_7_24_difference_quotient_criterion_exponents R m U (hB r)
  (@gt_ball_lebesgue_measurable R m a r) p q mass K f d 2 2
  hp1 hPairP (ltr1n R 2) hPair2 hMass0 hMass hK hf).
move=> C.
pose S := (smooth_compact_carrier C : set T).
have [e [he hTube]] := @norm_compact_uniform_domain_radius R X NX GX U S
  (smooth_compact_is_compact C)
  (fun x hx => @gt_ball_norm_domain_interior R m a r x
    (@smooth_compact_in_domain R X NX GX U C x hx)).
exists (Num.min e tau); split; first by rewrite lt_min he hTau.
move=> h hh hh0.
have /andP [hhe hht] : (h < e) && (h < tau) by rewrite -lt_min.
have hQ0 := hQ h hh hht.
have hSM := @euclidean_smooth_compact_lebesgue_measurable R m U C.
have hMS := @measure_restrict_measurable R T Leb U S hSM.
have eM : measure_restrict (mu U) S=mu S.
  apply: funext=> E; rewrite /measure_restrict; congr (Leb _).
  apply/seteqP; split=> x; first by move=> [].
  move=> [hx hE]; split; last by split.
  exact: (@smooth_compact_in_domain R X NX GX U C x hx).
have hEq : measure_almost_everywhere (mu S) [set x : T |
    Q d h f x=Q d h (total_scalar_cutoff U f) x].
  apply: (@measure_almost_everywhere_mono R T (mu S) (hm S) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb S))=> x hx.
  have hxU := @smooth_compact_in_domain R X NX GX U C x hx.
  have hN : NX (h*:ex d) < e by rewrite inner_normZ coordinate_basis_inner_norm mulr1 (ger0_norm (ltW hh)).
  have hZ := hTube x (h*:ex d) hx hN.
  change (Q d h f x=Q d h (total_scalar_cutoff U f) x).
  rewrite /gt_7_24_difference_quotient.
  by rewrite (@total_scalar_cutoff_on R T U f _ hZ) (@total_scalar_cutoff_on R T U f x hxU).
have hAlmost : measure_almost_equal (mu S) (total_scalar_function (Q d h f))
    (total_scalar_function (Q d h (total_scalar_cutoff U f))).
  apply: (@measure_almost_everywhere_mono R T (mu S) (hm S) _ _ _ hEq)=> x hx.
  by exists (Q d h f x); split=> //; rewrite hx.
have hTransfer t : 1 <= t -> L U t (Q d h f) ->
    L S t (Q d h (total_scalar_cutoff U f)) /\
    N S t (Q d h (total_scalar_cutoff U f)) <= N U t (Q d h f).
  move=> ht hL.
  have [hLS hN] := @gt_7_2_restriction_lp_bound R T (mu U) (hm U) t ht S hMS _ hL.
  rewrite eM in hLS hN.
  have hLT := (@total_scalar_lp_finite_equivalence R T (mu S) (hm S) t (Q d h f)).1 hLS.
  have hLZ := @measure_lp_function_almost_equal R T R^o NS GS (mu S) (hm S) t _ _ hLT hAlmost.
  have hLC := (@total_scalar_lp_finite_equivalence R T (mu S) (hm S) t _).2 hLZ.
  split; first exact hLC.
  rewrite /finite_total_scalar_lp_norm -(@total_scalar_lp_norm_almost_equal R T (mu S) (hm S)
    t%:E (Q d h f) _ hLS hLC hEq).
  exact hN.
split; first exact: (hTransfer 2 (ler1n R 2) hQ0.1).1.
have [hLP hNP] := hTransfer p (ltW hp1) hQ0.2.1.
by split; [exact hLP|exact: le_trans hNP hQ0.2.2].
Qed.
End FixedBallWeakDerivativeFromQuotients.
