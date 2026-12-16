(** Menne (2010), Lemma 3.2, p. 379. Suppose m, n ∈ N, 0 < δ < 1,
    0 ≤ s < 1 and 0 ≤ M < ∞. Then there exists a positive, finite number
    ε with the following property. If a ∈ R^{n+m}, 0 < r < ∞,
    T ∈ G(n+m, n), 0 ≤ d < ∞, 0 < t < ∞, ζ ∈ R^{n+m},

        max{d, r} ≤ M t,  ζ ∈ B̄_d(0) ∩ T,  d + t ≤ r,

    μ is an integral n varifold in B_r(a) with locally bounded first
    variation,

        ‖δμ‖(B_r(a)) ≤ ε μ(B_r(a))^{1−1/n},  μ(B_r(a)) ≤ M ω_n r^n,
        ∫_{B_r(a)} |T_ξ μ − T| dμ(ξ) ≤ ε μ(B_r(a)),
        μ(B̄_ρ(a)) ≥ δ ω_n ρ^n  for 0 < ρ < r,

    then μ({x ∈ B_t(a + ζ) : |T(x − a)| > s |x − a|}) ≥ (1 − δ) ω_n t^n.

    The varifold μ in B_r(a) is represented as in MultilayerStatements.v:
    a varifold V in the open ball W ([is_local_integral_varifold]), its
    weight [local_varifold_weight], its total first variation
    [allard_local_total_first_variation], and the tilt measure
    [menne_local_tilt], which writes ∫ |T_ξ μ − T| dμ(ξ) as the
    corresponding integral over the Grassmann bundle. The set of the
    conclusion is [menne_cone_part T s a (a + ζ) t]. The symbol N of Menne
    denotes the positive integers. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricClosedBalls CoveringFamilyUP MeasurePushforward EuclideanBallVolume
  ExtendedPositivePower MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConeLowerBoundStatement.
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

(** Source for [menne_3_2_statement]: Menne (2010), Lemma 3.2, p. 379.
    Exact statement, for varifolds in the open ball B_r(a). *)
Definition menne_3_2_statement : Prop :=
  forall (m n : nat) (delta s M : R),
    (0 < m)%N -> (0 < n)%N -> 0 < delta < 1 -> 0 <= s < 1 -> 0 <= M ->
  exists epsilon : R, 0 < epsilon /\
  forall (a : X n m) (r : R) (T : G n m) (d t : R) (zeta : E n m)
      (V : set (L n m (metric_open_ball a r)) -> \bar R),
    let W := metric_open_ball a r in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n W V in
    let tilt := menne_local_tilt T V in
    0 < r -> 0 <= d -> 0 < t -> Num.max d r <= M * t ->
    N n m zeta <= d -> (set_val T : Hom (E n m) (E n m)) zeta = zeta -> d + t <= r ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    (variation W <= epsilon%:E * extended_positive_power (mu W) (1 - n%:R^-1))%E ->
    (mu W <= (M * omega n * r ^+ n)%:E)%E ->
    (tilt W <= epsilon%:E * mu W)%E ->
    (forall rho, 0 < rho < r ->
      ((delta * omega n * rho ^+ n)%:E <= mu (metric_closed_ball a rho))%E) ->
    (((1 - delta) * omega n * t ^+ n)%:E <=
      mu (menne_cone_part T s a (a + zeta)%R t))%E.

End ConeLowerBoundStatement.
