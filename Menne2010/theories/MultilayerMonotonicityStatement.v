(** Menne (2010), Lemma 3.6, pp. 380–381. Multilayer monotonicity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP MetricDensities MeasureSupport
  EuclideanBallVolume NonnegativeSum MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerMonotonicityStatement.
Variable R : realType.
Local Notation E n m := (R_n R (n + m)).
Local Notation P n m := (@euclidean_inner_productP R (n + m)).
Local Notation X n m := (inner_metric_space (P n m)).
Local Notation G n m := (projection_grassmann R (n + m) n).
Local Notation L n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation N n m := (inner_norm (P n m)).
Local Notation omega n := (euclidean_unit_ball_volume R n).

(** Source for [menne_3_6_statement]: Menne (2010), Lemma 3.6
    (multilayer monotonicity), pp. 380–381. An integral varifold in
    the union of the open balls of radius r satisfies the lower mass
    bound on the smaller unions when its lower densities on the
    transverse centre set have the required sum and the two
    smallness estimates hold at the centres in its support. *)
Definition menne_3_6_statement : Prop :=
  forall (m n Q : nat) (delta s : R),
    (0 < m)%N -> (0 < n)%N -> (0 < Q)%N -> 0 < delta <= 1 -> 0 <= s < 1 ->
    exists epsilon : R, 0 < epsilon /\
    forall (Xs : set (X n m)) (T : G n m) (r : R)
      (V : set (L n m (menne_ball_union Xs r)) -> \bar R),
      let W := menne_ball_union Xs r in
      let mu := local_varifold_weight V in
      let variation := @allard_local_total_first_variation R (n + m) n W V in
      let tilt := menne_local_tilt T V in
      let Tm := (set_val T : Hom (E n m) (E n m)) in
      0 < r ->
      (forall x y, Xs x -> Xs y -> N n m (Tm (y-x)) <= s*N n m (y-x)) ->
      is_local_integral_varifold V -> menne_locally_bounded_variation V ->
      (((Q%:R-1+delta)%:E <= nonnegative_sum Xs (lower_metric_density n mu))%E) ->
      (forall x rho, Xs x -> measure_support mu x -> 0 < rho < r ->
        menne_good_ball mu variation tilt epsilon x rho) ->
      forall rho, 0 < rho <= r ->
        ((((Q%:R-delta)*omega n*rho^+n)%:E) <= mu (menne_ball_union Xs rho))%E.

End MultilayerMonotonicityStatement.
