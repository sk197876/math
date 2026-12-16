(** MK2, Definition 6.6, p. 17. Negative norms of distributions
    evaluated on the original smooth compactly supported tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP
  EuclideanLebesgueDimensions MeasureRestriction Distributions
  SmoothTestSpaces ContinuousMultilinearSealed FiniteCoordinates
  RegularityStatement SobolevHilbertDifferential TotalScalarLpUP
  TotalScalarLpNormLaws SmoothTestEvaluation SmoothFunctionDerivativesUP
  NormHigherDifferentialUnique EllipticJetFields EllipticJetBallNorm EllipticGradientJetNorm
  EllipticTestGradient CurrentMapDifferential InnerNormInequalities NormMetricContinuity PartialFunctionUP PartialFunctionBasic
  MeasureEssentialNormAttainment MeasureAlmostUP MeasureAlmostBasic MeasureBasic NormRegularity
  CoveringFamilyUP MetricClosedBalls EuclideanOpenPositiveMass NormClassOneUP
  EllipticLocalMeasurability ScalarInnerProduct NormMetric
  FiniteNormMetricCompactness BorelFunctionBasic MeasurableTotalBasic MeasurableFunctionUP
  RestrictedAlmostEverywhere MeasureLpNormAlmostEquality MeasureExponentDomain
  TotalScalarLpFiniteSeminorm MeasureLpNorm MeasureAlmostUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NegativeNorms.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation hE := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation derivative :=
  (@distribution_smooth_derivatives R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb (U : set T)).

(** Source for [mk2_6_6_test_norm]: the norm of the positive-order
    derivative in Definition 6.6, p. 17. Use the Hilbert differential
    length of Federer 5.2.1, so that the first-order length is the
    Euclidean length on Hom. The exponent is allowed to be infinity. *)
Definition mk2_6_6_test_norm (i : nat) (q : \bar R) (theta : DT) : \bar R :=
  total_scalar_lp_norm mu q (fun x : T =>
    regularity_jet_length (derivative i.+1 x (smooth_test_inclusion hE theta))).

(** Source for [mk2_6_6_negative_norm]: Definition 6.6, p. 17.
    The raw evaluations are used in the supremum. The exponent q
    of the unit tests is supplied directly, and corresponds to
    the conjugate of p in the manuscript. The order is -(i+1). *)
Definition mk2_6_6_negative_norm (i : nat) (q : \bar R) (S : DD) : \bar R :=
  ereal_sup [set (value S theta)%:E |
    theta in [set theta : DT | (mk2_6_6_test_norm i q theta <= 1)%E]].

(** Source for [mk2_6_6_test_norm_neg]: the unit tests in
    Definition 6.6 are invariant under negation. *)
Local Lemma mk2_6_6_test_norm_neg i q (theta : DT) :
  mk2_6_6_test_norm i q (-theta) = mk2_6_6_test_norm i q theta.
Proof.
rewrite /mk2_6_6_test_norm; congr (total_scalar_lp_norm _ _ _).
apply: funext=> x; rewrite !linearN.
rewrite /regularity_jet_length /sobolev_hilbert_differential_length.
congr (Num.sqrt (_ * _)).
by apply: eq_bigr=> s _; rewrite linearN inner_normN.
Qed.

(** Source for [mk2_6_6_negative_norm_le]: the unit-test bound
    of Definition 6.6, pp. 17 and 21. Either sign of a test is
    admissible, so raw evaluations and absolute values give
    the same bounds. *)
Theorem mk2_6_6_negative_norm_le i q (S : DD) (a : R) :
  (mk2_6_6_negative_norm i q S <= a%:E)%E <->
  forall theta : DT, (mk2_6_6_test_norm i q theta <= 1)%E ->
    `|value S theta| <= a.
Proof.
split.
- move/ereal_supP=> hab theta htheta.
  have hu t : (mk2_6_6_test_norm i q t <= 1)%E -> value S t <= a.
    move=> ht; suff h : ((value S t)%:E <= a%:E)%E by move: h; rewrite lee_fin.
    by apply: hab; exists t.
  have hntheta : (mk2_6_6_test_norm i q (-theta) <= 1)%E.
    by rewrite mk2_6_6_test_norm_neg.
  have hp := hu theta htheta.
  have hn := hu (-theta) hntheta.
  by move: hn; rewrite linearN lerNl=> hn; rewrite ler_norml hn hp.
- move=> hab; apply/ereal_supP=> _ [theta htheta <-].
  by rewrite lee_fin; exact: (le_trans (ler_norm _) (hab theta htheta)).
Qed.

(** Source for [mk2_6_6_negative_norm_nonnegative]: the zero test
    belongs to the unit ball in Definition 6.6, p. 17. *)
Lemma mk2_6_6_negative_norm_nonnegative i q (S : DD) :
  (1 <= q)%E -> (0 <= mk2_6_6_negative_norm i q S)%E.
Proof.
move=> hq.
have hzero : (fun x : T =>
      regularity_jet_length (derivative i.+1 x (smooth_test_inclusion hE 0))) =
    (fun _ : T => 0).
  apply: funext=> x; rewrite !linear0 /regularity_jet_length
    /sobolev_hilbert_differential_length.
  have e : (\sum_(s : {ffun 'I_i.+1 -> 'I_m})
      (inner_norm hY
        (@ContinuousMultilinear.evaluation R i.+1 X Y NX NY GX GY
          [ffun j => @coordinate_basis R m (s j)] 0))^+2) = 0.
    by apply: big1=> s _; rewrite linear0 inner_norm0 expr0n.
  by rewrite e mulr0 sqrtr0.
have hUnit : (mk2_6_6_test_norm i q (0 : DT) <= 1)%E.
  rewrite /mk2_6_6_test_norm hzero.
  have hm := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m)
    (U : set T).
  by rewrite (total_scalar_lp_norm_zero hm hq) lee_fin.
apply: ereal_sup_ubound.
by exists (0 : DT); last rewrite linear0.
Qed.

Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation H := (Hom X Y).
Local Notation NH := (inner_norm hH).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation length theta x :=
  (regularity_jet_length (derivative 1%N x (smooth_test_inclusion hE theta))).

(** The Hilbert length in Definition 6.6 equals the matrix gradient
    length at first order, by Federer's order-one jet identity. *)
Lemma mk2_6_6_test_gradient_length (theta : DT) x :
  U x -> length theta x = NH (grad theta x).
Proof.
move=> hx.
have hf : norm_class_all_orders GX GY U (tv theta) := smooth_test_value_smooth hE theta.
have hJ := @elliptic_jet_actual R m k U (tv theta) 1%N x hf hx.
have hSmooth := smooth_derivative_exact hD 1%N (smooth_test_inclusion hE theta) hx.
have e := norm_higher_differential_unique GX GY
  (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY) hSmooth hJ.
rewrite e.
exact: (@elliptic_first_jet_length_gradient R m k U (tv theta) hf x hx).
Qed.

(** The unit tests for the (-1,1) norm in Lemmas 6.11 and 6.14 have
    pointwise gradient length at most one. A strict violation would
    persist on an open ball of positive Lebesgue measure. *)
Theorem mk2_6_6_unit_test_gradient (theta : DT) :
  (mk2_6_6_test_norm 0 +oo theta <= 1)%E ->
  forall x, U x -> NH (grad theta x) <= 1.
Proof.
move=> hUnit x hx.
pose F (y : T) : R := length theta y.
have hm := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T).
have hDomain : measure_almost_everywhere mu (partial_function_domain (total_scalar_function F)).
  by rewrite /total_scalar_function partial_function_total_domain; exact: measure_almost_everywhere_true hm.
have hAlmost := @measure_essential_norm_almost_bound R T R mu hm (fun y : R => `|y|)
  (total_scalar_function F) hDomain.
have hGood : measure_almost_everywhere mu [set y : T | `|F y| <= 1].
  apply: (measure_almost_everywhere_mono hm _ hAlmost)=> y [r [hr hNorm]].
  have e : F y = r := hr.
  change (is_true ((`|r|)%:E <= mk2_6_6_test_norm 0 +oo theta)%E) in hNorm.
  have h := le_trans hNorm hUnit.
  by move: h; rewrite -e lee_fin.
rewrite leNgt; apply/negP=> hBig.
have hf : norm_class_all_orders GX GY U (tv theta) := smooth_test_value_smooth hE theta.
have hCont := elliptic_gradient_hilbert_continuous (hf 1%N).
have [[d [hd hIn]] hNear] := hCont x hx.
have he : 0 < NH (grad theta x) - 1 by rewrite subr_gt0.
have [r [hr hGrad]] := hNear _ he.
pose B := @metric_open_ball R T x (Num.min d r).
have hSub : B `<=` (U : set T) `&` (~` [set y : T | `|F y| <= 1]).
  move=> y hy.
  have hDist : NX (y - x) < Num.min d r.
    change (is_true (NX (x-y) < Num.min d r)) in hy.
    by rewrite -opprB inner_normN.
  have /andP [hDistD hDistR] : (NX (y-x) < d) && (NX (y-x) < r).
    by move: hDist; rewrite lt_min.
  have e : x + (y - x) = y by rewrite addrCA subrr addr0.
  have hyU : U y by rewrite -e; exact: hIn hDistD.
  split=> //.
  have hPoint : U (x + (y-x)) by rewrite e.
  have hsmall := hGrad (y-x) hPoint hDistR.
  rewrite e in hsmall.
  have hNorm := @real_norm_change_bound R H NH (inner_norm_real_norm hH)
    (grad theta y) (grad theta x).
  have hStrict := le_lt_trans hNorm hsmall.
  move: hStrict; rewrite ltr_norml; move/andP=> [hLower _].
  change (~ (`|F y| <= 1)); rewrite /F (mk2_6_6_test_gradient_length theta hyU)
    (ger0_norm (inner_norm_nonnegative hH _)).
  move=> hLe.
  have hGreater : 1 < NH (grad theta y) by move: hLower; rewrite opprB ltrD2r.
  by move: (lt_le_trans hGreater hLe); rewrite ltxx.
have hPos : (0 < Leb B)%E.
  apply: (@euclidean_open_positive_mass R m B x).
    exact: metric_open_ball_open.
  change (is_true (NX (x-x) < Num.min d r)).
  rewrite subrr inner_norm0.
  by rewrite lt_min hd hr.
have hLe := measure_mono (@euclidean_lebesgue_is_measure R m) hSub.
change (is_true (Leb B <= mu (~` [set y : T | (`|F y| <= 1)%R]))%E) in hLe.
rewrite /measure_almost_everywhere in hGood.
rewrite hGood in hLe.
by move: (lt_le_trans hPos hLe); rewrite ltxx.
Qed.

(** On the original domain the length of a smooth test's gradient is
    continuous. Its values outside the domain are immaterial to the
    restricted Lebesgue measure. *)
Lemma mk2_6_6_test_gradient_measurable (theta : DT) :
  is_measure_measurable_function mu (total_scalar_function (fun x : T => length theta x)).
Proof.
pose hS := @scalar_inner_productP R.
pose F (x : T) : R := length theta x.
have hf : norm_class_all_orders GX GY U (tv theta) := smooth_test_value_smooth hE theta.
have hGrad := elliptic_gradient_hilbert_continuous (hf 1%N).
have hF : norm_class_zero NX (inner_norm hS) U F.
  move=> a ha; have [hi hn] := hGrad a ha.
  split=> // e he; have [d [hd hb]] := hn e he.
  exists d; split=> // u hu hd'.
  rewrite scalar_inner_normE /F (mk2_6_6_test_gradient_length theta hu)
    (mk2_6_6_test_gradient_length theta ha).
  apply: le_lt_trans (real_norm_change_bound (inner_norm_real_norm hH) _ _) _.
  exact: hb hu hd'.
have hMu := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T).
have h := @elliptic_restricted_continuous_field_measurable R m R^o _ hS U U F (fun x hx => hx) hF.
pose j (x : inner_metric_space hS) := (x : real_norm_metric_space (scalar_absolute_value_norm R)).
have hj : continuous j.
  apply: (@inner_to_given_norm_continuous R R^o _ hS _ (scalar_absolute_value_norm R) 1).
    exact: ler01.
  by move=> x; rewrite scalar_inner_normE mul1r.
exact: (@measurable_total_borel_postcomposition R T (inner_metric_space hS)
  (real_norm_metric_space (scalar_absolute_value_norm R)) mu hMu F j h
  (continuous_borel_function hj)).
Qed.

(** Homogeneity of the test norm permits normalisation in the energy
    test. This also applies to tests of zero seminorm. *)
Lemma mk2_6_6_test_gradient_norm_scale (q : \bar R) (a : R) (theta : DT) :
  (1 <= q)%E ->
  mk2_6_6_test_norm 0 q (a *: theta) =
    (`|a|%:E * mk2_6_6_test_norm 0 q theta)%E.
Proof.
move=> hq.
have hMu := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T).
rewrite /mk2_6_6_test_norm.
have hScale : (fun x : T => length (a *: theta) x) =
    (fun x : T => `|a| * length theta x).
  apply: funext=> x; rewrite /regularity_jet_length /sobolev_hilbert_differential_length !linearZ.
  have e : (\sum_(s : {ffun 'I_1 -> 'I_m})
      (inner_norm hY
        (@ContinuousMultilinear.evaluation R 1 X Y NX NY GX GY
          [ffun j => @coordinate_basis R m (s j)]
          (a *: derivative 1%N x (smooth_test_inclusion hE theta)))) ^+ 2) =
      a ^+ 2 * \sum_(s : {ffun 'I_1 -> 'I_m})
      (inner_norm hY
        (@ContinuousMultilinear.evaluation R 1 X Y NX NY GX GY
          [ffun j => @coordinate_basis R m (s j)]
          (derivative 1%N x (smooth_test_inclusion hE theta)))) ^+ 2.
    rewrite mulr_sumr; apply: eq_bigr=> s _.
    by rewrite linearZ inner_normZ exprMn -normrX (ger0_norm (sqr_ge0 a)).
  by rewrite e mulrCA sqrtrM ?sqr_ge0 // sqrtr_sqr.
rewrite hScale (@total_scalar_lp_norm_scale R T mu hMu q `|a| _
  hq (mk2_6_6_test_gradient_measurable theta)) normr_id.
by [].
Qed.

(** Scaling the test in Definition 6.6 gives the bound on its
    distribution evaluation used in Lemma 6.16. *)
Theorem mk2_6_16_distribution_test_bound (q : \bar R) (S : DD) (theta : DT) (b d : R) :
  (1 <= q)%E -> 0 <= d -> mk2_6_6_test_norm 0 q theta = d%:E ->
  (mk2_6_6_negative_norm 0 q S <= b%:E)%E ->
  `|value S theta| <= b * d.
Proof.
move=> hq hd hD hNeg.
have hB : 0 <= b.
  by rewrite -lee_fin; exact: le_trans (@mk2_6_6_negative_norm_nonnegative 0 q S hq) hNeg.
have hBound := (mk2_6_6_negative_norm_le 0 q S b).1 hNeg.
have hScaled t : 0 < t -> `|value S theta| <= b * (d+t).
  move=> ht.
  have hdt : 0 < d+t := ltr_wpDl hd ht.
  have hPos : 0 < (d+t)^-1 by rewrite invr_gt0.
  have hUnit : (mk2_6_6_test_norm 0 q ((d+t)^-1 *: theta) <= 1)%E.
    rewrite mk2_6_6_test_gradient_norm_scale // hD -EFinM lee_fin (ger0_norm (ltW hPos)).
    have hLe : d <= d+t by rewrite lerDl ltW.
    have hi := @ler_wpM2l R (d+t)^-1 (ltW hPos) d (d+t) hLe.
    by rewrite mulVf ?gt_eqF in hi.
  have h := hBound _ hUnit.
  rewrite linearZ /= normrM (ger0_norm (ltW hPos)) mulrC in h.
  by move: h; rewrite ler_pdivrMr.
apply/ler_addgt0Pr=> e he.
pose t := e / (b+1).
have hb1 : 0 < b+1 by exact: ltr_wpDl hB ltr01.
have ht : 0 < t by rewrite /t divr_gt0.
apply: le_trans (hScaled t ht) _.
rewrite mulrDr lerD2l.
have hbLe : b <= b+1 by rewrite lerDl ler01.
have h := @ler_wpM2r R t (ltW ht) b (b+1) hbLe.
have heq : (b+1)*t = e by rewrite /t mulrCA mulfV ?mulr1 ?gt_eqF.
by rewrite heq in h.
Qed.
(** The test norm in 6.16 is the Lebesgue norm of its actual gradient
    length. The two representatives agree throughout the open domain. *)
Lemma mk2_6_16_test_l2_norm (theta : DT) :
  total_scalar_lp mu (2:R)%:E (fun x : T => NH (grad theta x)) ->
  mk2_6_6_test_norm 0 (2:R)%:E theta =
    (finite_total_scalar_lp_norm mu (2:R)%:E (fun x : T => NH (grad theta x)))%:E.
Proof.
move=> hg.
pose F := fun x : T => length theta x.
pose G := fun x : T => NH (grad theta x).
have hM := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T).
have hEq : measure_almost_equal mu (total_scalar_function F) (total_scalar_function G).
  apply/(restricted_almost_everywhere_iff Leb (U : set T)).
  apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R m) _
    (measure_almost_everywhere_true (@euclidean_lebesgue_is_measure R m)))=> x _ hx.
  exists (G x); split; last by [].
  change (F x = G x).
  exact (@mk2_6_6_test_gradient_length theta x hx).
rewrite (@finite_total_scalar_lp_norm_exact R T mu hM _ G hg).
change (measure_lp_norm mu (fun x : R => `|x|) 2 (total_scalar_function F) =
  measure_lp_norm mu (fun x : R => `|x|) 2 (total_scalar_function G)).
have h2 : (1 <= 2 :> R) by rewrite ler1n.
exact: (@measure_lp_norm_almost_equal R T R^o (fun x : R => `|x|)
  (scalar_absolute_value_norm R) mu hM 2 _ _ h2 (mk2_6_6_test_gradient_measurable theta)
  hg.2.1 hEq).
Qed.
End NegativeNorms.
