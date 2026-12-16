(** Santilli (2019), proof of Theorem 2.11(3), p. 1022.
    Apply the linear-remainder case of Isakov (1987), Theorem 2,
    and Federer 3.1.15 on bounded subsets with errors tending to zero.
    The approximating functions are defined on the whole space. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanClosedBallCompact
  HilbertFormCompactness MetricClosedBalls RegularMeasureRestriction RadonMeasureUP RadonBorelRegularity
  MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic MetricDensityZeroUnions
  SymmetricMultiIndices ContinuousMultilinearSealed ContinuousMultilinearUP NormClassHigherUP.
From Isakov1987 Require Import ApproximateJet ApproximateLipschitzJet LinearRemainderApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountableSmoothAgreement.
Variables (R : realType) (m l k : nat).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R l)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Z i := (@ContinuousMultilinear.space R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E F (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E F (N m) (N l) (hN m) (hN l)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation LR := (@euclidean_lebesgue_radon R m).
Local Notation zero := (symmetric_multi_zero m).
Local Notation index := (symmetric_multi_index m).
Variables (A : set X) (f : index -> X -> Y).
Local Notation approximate D := (@isakov_1987_approximate_linear_remainder_jet R m l k D f).

Lemma santilli_linear_jet_on_measurable_subset (D : set X) :
  D `<=` A -> approximate A -> approximate D.
Proof.
move=> D_A [coefficients remainder]; split.
- move=> i degree_i; have h := coefficients i degree_i.
  have equal : measure_restrict L D = measure_restrict (measure_restrict L A) D.
    apply: funext=> S; rewrite /measure_restrict setIA (setIidr D_A).
    by [].
  rewrite equal; constructor.
  + rewrite partial_function_total_domain; exact: measure_almost_everywhere_true (measure_restrict_is_measure
      (measure_restrict_is_measure LM A) D).
  + move=> U open_U; apply: measure_restrict_measurable.
    exact: (measurable_function_open_preimage h open_U).
- apply: (measure_null_subset LM _ remainder)=> x [Dx failed]; split; first exact: D_A x Dx.
  move=> [b [b0 zero_A]]; apply: failed; exists b; split=> //.
  apply: (metric_restricted_density_zero_subset LM _ zero_A).
  by move=> y [[Dy different] quotient]; split; first by split=> //; exact: D_A y Dy.
Qed.

Theorem santilli_2_11_countable_smooth_agreement :
  measure_measurable L A -> approximate A ->
  exists g : nat -> E -> F,
    (forall j, norm_class_higher (N m) (N l) (fun i => ev i) (fun i => ZN i) setT (g j) k.+1) /\
    L (A `\` (\bigcup_j [set x : X | g j x = f zero x])) = 0%E.
Proof.
move=> measured_A approximate_A.
pose radius j : R := j.+1%:R.
pose B j := metric_closed_ball (0 : X) (radius j).
pose D j := A `&` B j.
have Dj_A j : D j `<=` A by move=> x [].
have Dj_B j : D j `<=` B j by move=> x [].
have compact_B j : compact (B j) := @euclidean_closed_metric_ball_compact R m 0 (radius j).
have measurable_D j : measure_measurable L (D j).
  exact: (measure_measurable_intersection LM measured_A (radon_compact_measurable LM LR (compact_B j))).
have finite_D j : (L (D j) < +oo)%E.
  exact: le_lt_trans (measure_mono LM (Dj_B j)) (radon_compact_finite LR (compact_B j)).
have approximation j := @isakov_1987_linear_remainder_value_approximation R m l k (D j) f (radius j)^-1
  (measurable_D j) (finite_D j) (santilli_linear_jet_on_measurable_subset (Dj_A j) approximate_A)
  (ltac:(by rewrite invr_gt0 /radius ltr0n)).
have [g selected] := choice approximation.
exists g; split; first by move=> j; exact: (selected j).1.
pose U := \bigcup_j [set x : X | g j x = f zero x].
pose uncovered := A `\` U.
have null_D j : L (uncovered `&` B j) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative LM) andbT.
  apply/lee_addgt0Pr=> epsilon epsilon0; rewrite add0e.
  pose j' := maxn j (Num.bound epsilon^-1).
  have radius_order : radius j <= radius j' by rewrite /radius ler_nat ltnS leq_maxl.
  have inverse0 : 0 < epsilon^-1 by rewrite invr_gt0.
  have radius_large : epsilon^-1 < radius j'.
    apply: lt_le_trans (archi_boundP (ltW inverse0)) _; rewrite /radius ler_nat.
    exact: leq_trans (leq_maxr _ _) (leqnSn _).
  have small : (radius j')^-1 < epsilon.
    have radius0 : 0 < radius j' by rewrite /radius ltr0n.
    by rewrite -[epsilon]invrK (@ltf_pV2 R _ _ radius0 inverse0).
  have cover : uncovered `&` B j `<=` D j' `\` [set x : X | f zero x = g j' x].
    move=> x [[Ax outside] near]; split.
    + by split=> //; exact: le_trans near radius_order.
    + by move=> fixed; apply: outside; exists j'=> //; rewrite fixed.
  apply: le_trans (measure_mono LM cover) _.
  apply: le_trans (ltW (selected j').2) _.
  by rewrite lee_fin; exact: ltW small.
have exhausts : uncovered = \bigcup_(j in [set: nat]) (uncovered `&` B j).
  apply/seteqP; split=> x; last by move=> [j _ [Ux _]].
  move=> Ux; pose j := Num.bound (mdist (0 : X) x).
  exists j=> //; split=> //.
  apply: ltW; apply: lt_le_trans (archi_boundP (mdist_ge0 (0 : X) x)) _.
  by rewrite /radius ler_nat leqnSn.
change (L uncovered = 0%E).
by rewrite exhausts; apply: (measure_null_countable_union LM (countableP _))=> j _; exact: null_D.
Qed.

End CountableSmoothAgreement.
