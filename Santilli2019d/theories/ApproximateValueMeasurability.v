(** Santilli (2019), first paragraph of the proof of 2.11, p. 1021.
    Convert the Euclidean density in Definition 2.3 to Federer's
    centred relation. At a point with a Taylor polynomial, the
    complement of each neighbourhood preimage has density zero.
    The criterion of 2.9.11 then applies to those preimages, as in
    the measurability direction of 2.9.13. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities Hom
  HilbertFormCompactness FiniteCoordinates MetricClosedBalls EuclideanClosedBallVolume EuclideanLebesgueDimensions
  EuclideanNoncenteredVitali
  CenteredBallRelations EuclideanApproximateContext CenteredZeroDensityCriterion DensityMeasurableSets
  EuclideanZeroDensitySmallMass
  MeasureDensityPoints MeasureSetDensity MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP MetricDensities MetricDensityZero MetricDensityZeroUnions
  RealPower RealPowerNaturalHausdorff PolynomialFunctions PolynomialRepresentations FiniteInnerPolynomialSmoothness
  NormClassOneUP NormClassHigherUP NormOpenDomainLaws ContinuousMultilinearUP ContinuousMultilinearSealed.
From Santilli2019d Require Import ApproximateFunctionDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateValueMeasurability.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (inner_metric_space (IP l)).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation K a r := (@metric_closed_ball R X a r).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation V := (@centered_closed_ball_relation R X).
Local Notation Z i := (@ContinuousMultilinear.space R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E F (N m) (N l) (hN m) (hN l)).

Lemma santilli_2_11_centered_zero_density (S : set X) (a : X) :
  @santilli_2_3_density_zero R m S a -> partial_function_graph (measure_set_density L V S) a 0%E.
Proof.
move=> zero; apply: (@centered_small_mass_zero_density R X L S a LM).
- move=> x r r0; split; first exact: euclidean_closed_ball_positive.
  by rewrite euclidean_closed_ball_normalized_volume ?ltW // fin_numE.
- move=> e e0.
  have measure_S := measure_restrict_is_measure LM S.
  have upper := (@metric_density_graph R X m (measure_restrict L S) a 0%E).1 zero.
  have half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
  have [d [d0 estimate]] := (@metric_upper_density_zero_iff_small R X m (measure_restrict L S) a measure_S).1
    upper.1 _ half0.
  exists d; split=> // r r0 rd.
  have bound := estimate r (andb_true_intro (conj r0 rd)).
  have vol0 := @metric_ball_density_denominator_positive R m r r0.
  rewrite /metric_ball_density /measure_restrict inver (gt_eqF vol0) lee_pdivrMr // in bound.
  rewrite euclidean_closed_ball_normalized_volume ?ltW //.
  have half_e : e/2 < e by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  apply: le_lt_trans bound _.
  by rewrite -!EFinM lte_fin ltr_pM2r.
Qed.

Lemma santilli_2_11_metric_zero_density (S : set X) (a : X) :
  partial_function_graph (measure_set_density L V S) a 0%E -> @santilli_2_3_density_zero R m S a.
Proof.
move=> zero.
have measure_S := measure_restrict_is_measure LM S.
apply: (@metric_density_zero_iff_upper_zero R X m (measure_restrict L S) a measure_S).2.
apply: (@metric_upper_density_zero_iff_small R X m (measure_restrict L S) a measure_S).2=> e e0.
have [s [s0 bound]] := euclidean_zero_density_small_mass zero e0.
exists s; split=> // r /andP[r0 rs].
have volume0 := @metric_ball_density_denominator_positive R m r r0.
rewrite /metric_ball_density /measure_restrict inver (gt_eqF volume0) lee_pdivrMr //.
have small := bound _ r0 rs.
by rewrite euclidean_closed_ball_normalized_volume ?ltW // in small; exact: ltW small.
Qed.

Lemma santilli_2_11_measurable_density_points (A : set X) :
  measure_measurable L A ->
  measure_almost_everywhere_on L A [set a | @santilli_2_3_density_zero R m (~` A) a].
Proof.
move=> measurable_A.
have measured := (federer_2_9_11 A (@euclidean_approximate_context R m)).2.2.2.2.1 measurable_A.
apply: (measure_null_subset LM _ measured)=> a [Aa failed]; split=> // dA.
exact: failed (santilli_2_11_metric_zero_density dA).
Qed.

Theorem santilli_2_11_value_measurable (A : set X) (f : X -> Y) (k : nat) :
  measure_almost_everywhere_on L A
    [set a | @santilli_2_3_approximately_differentiable R m l A f a k 1] ->
  measure_measurable L A /\
    is_measure_measurable_function (measure_restrict L A) (partial_function_total f).
Proof.
move=> approximate.
have context := @euclidean_approximate_context R m.
have A_meas : measure_measurable L A.
  apply: (federer_2_9_11 A context).2.2.2.2.2.
  apply: (measure_null_subset LM _ approximate)=> a [Aa not_dense].
  split; first exact: Aa.
  move=> at_a; exact: not_dense (santilli_2_11_centered_zero_density at_a.2.2.2.1).
split=> //; constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true (measure_restrict_is_measure LM A).
move=> W open_W; rewrite partial_function_total_preimage.
pose S := [set x : X | A x /\ W (f x)].
suffices S_meas : measure_measurable L S.
  move=> T; rewrite /measure_restrict (S_meas (A `&` T)).
  have part : (A `&` T) `&` S = A `&` (T `&` (f @^-1` W)).
    apply/seteqP; split.
    - by move=> x [[Ax Tx] [_ Wx]]; split=> //; split.
    - by move=> x [Ax [Tx Wx]]; split; split.
  have rest : (A `&` T) `\` S = A `&` (T `\` (f @^-1` W)).
    apply/seteqP; split.
    - move=> x [[Ax Tx] outside]; split=> //; split=> // Wx.
      by apply: outside; split.
    - move=> x [Ax [Tx outside]]; split; first by split.
      by move=> [_ Wx]; exact: outside Wx.
  by rewrite part rest.
apply: (federer_2_9_11 S context).2.2.2.2.2.
apply: (measure_null_subset LM _ approximate)=> a [[Aa Wa] not_dense].
split; first exact: Aa.
move=> at_a.
have [density_A [P [degree_P [P_at [_ linear_error]]]]] := at_a.2.2.2.
apply: not_dense; apply: santilli_2_11_centered_zero_density.
have near_W : nbhs (f a) W.
  by move: open_W; rewrite openE=> open_at; exact: open_at (f a) Wa.
have [e e0 contained] := (metricType_numDomainType.nbhs_mdistP (f a) W).1 near_W.
have half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have [b remainder] := linear_error ltr01.
pose bad := (A `\` [set a]) `&` [set y : X | b < N l (f y-P y)/real_power (N m (y-a)) (k%:R+1)].
have union_zero := @metric_restricted_density_zero_union R X m L (~` A) bad a LM density_A remainder.
apply: (@metric_restricted_density_zero_local_mono R X m L (~` S) ((~` A) `|` bad) a LM _ union_zero).
have smooth := @finite_inner_polynomial_smooth R E F _ (IP m) (N l) (hN l) m
  (@coordinate_basis R m) (@coordinate_basisP R m) (fun i => Z i) (fun i => ev i) (fun i => ZN i)
  (fun i => ContinuousMultilinear.laws i (hN m) (hN l)) setT (fun x _ => norm_full_domain_interior (N m) x) P.
have [rho [rho0 continuous_P]] := ((smooth 0%N).1 a Logic.I).2 (e/2) half0.
pose c := Num.max 1 b.
have c0 : 0 < c by rewrite /c lt_max ltr01.
pose radius := Num.min rho (Num.min 1 ((e/2)/c)).
have radius0 : 0 < radius by rewrite /radius !lt_min rho0 ltr01 divr_gt0 ?half0 ?c0.
exists radius; split=> // y closer outside.
case: (pselect (A y))=> Ay; last by left.
right; apply: contrapT=> outside_bad; apply: outside; split=> //.
case: (eqVneq y a)=> [-> // | different].
have close : N m (y-a) < radius by move: closer; rewrite metric_sym inner_metric_distanceE.
have radius_rho : radius <= rho by rewrite /radius ge_min lexx.
have close_rho : N m (y-a) < rho := lt_le_trans close radius_rho.
have close_one : N m (y-a) <= 1.
  by apply: le_trans (ltW close) _; rewrite /radius !ge_min lexx !orbT.
have close_c : N m (y-a) < (e/2)/c.
  by apply: lt_le_trans close _; rewrite /radius !ge_min lexx !orbT.
have increment0 : 0 < N m (y-a) by rewrite inner_norm_gt0 subr_eq0.
have power_E : (k%:R+1:R) = k.+1%:R by rewrite -addn1 natrD.
have power_small : (N m (y-a))^+k.+1 <= N m (y-a).
  rewrite exprS -[leRHS]mulr1.
  exact: (@ler_wpM2l R _ (ltW increment0) _ _ (exprn_ile1 k (ltW increment0) close_one)).
have quotient_le : N l (f y-P y)/(N m (y-a))^+k.+1 <= c.
  rewrite leNgt; apply/negP=> above; apply: outside_bad; split; first by split=> //; exact/eqP.
  rewrite /mkset power_E real_power_natural_exponent ?ltW //.
  have b_c : b <= c by rewrite /c le_max lexx orbT.
  exact: le_lt_trans b_c above.
have difference : N l (f y-P y) <= e/2.
  have power0 : 0 < (N m (y-a))^+k.+1 := exprn_gt0 _ increment0.
  have estimate := quotient_le; rewrite ler_pdivrMr // in estimate.
  apply: le_trans estimate _.
  apply: le_trans (@ler_wpM2l R _ (ltW c0) _ _ power_small) _.
  have lower := @ler_wpM2l R c (ltW c0) _ _ (ltW close_c).
  by move: lower; rewrite [c*((e/2)/c)]mulrC divfK ?gt_eqF.
have P_near := continuous_P (y-a) Logic.I close_rho.
have at_y : a+(y-a) = y by rewrite addrC subrK.
rewrite at_y (P_at Aa) in P_near.
apply: contained.
change (is_true (mdist (f a) (f y) < e)).
rewrite metric_sym inner_metric_distanceE.
have split_value : f y-f a = (f y-P y)+(P y-f a) by rewrite addrA subrK.
rewrite split_value; apply: le_lt_trans (inner_norm_triangle (IP l) _ _) _.
by rewrite [ltRHS](splitr e); exact: ler_ltD difference P_near.
Qed.

End ApproximateValueMeasurability.
