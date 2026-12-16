(** Kolasiński, Lemma 9.6. The good points of a finite compact cut
    are the integer-density stratum points and tangent Lebesgue
    points used in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls MetricDensities PositiveRadiusLimits MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP RadonBorelRegularity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds.
From MK2 Require Import Section8TiltMeasures DecayDensityStratumPoints DecayTangentLebesguePoints DecayTangentQuadraticTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodPointsOnFiniteCut.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@metric_closed_ball R X).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation stratum Q := ([set x : X | partial_function_graph (metric_density m mu) x (Q%:R:R)%:E]).

Theorem mk2_9_6_good_points_on_finite_cut :
  (m <= n)%N -> is_rectifiable_varifold V -> (mu setT < +oo)%E ->
  measure_almost_everywhere mu [set a | exists Q : nat, (0 < Q)%N /\ stratum Q a] ->
  measure_almost_everywhere mu [set a | exists (Q : nat) (T : G),
    (0 < Q)%N /\ stratum Q a /\ partial_function_graph (@approximate_tangent_plane R n m mu) a T /\
    positive_radius_upper_limit (fun s => (mk2_squared_tilt T V (B a s)/(s^+m)%:E)%E) = 0%E /\
    forall e : R, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> (mu (B a s `\` stratum Q) <= (e*s^+m)%:E)%E].
Proof.
move=> dim rect finite_mu density.
have [is_mu radon_mu] := allard_3_1 rect.1.
have regular := radon_borel_regular is_mu radon_mu.
have strata := @mk2_9_6_density_stratum_points R n m mu is_mu regular finite_mu density.
have [t [borel_t [push_t tangent]]] := @mk2_9_6_finite_tangent_lebesgue_points R n m V dim rect finite_mu.
apply: (@measure_almost_everywhere_mono R X mu is_mu _ _ _
  (measure_almost_everywhere_and is_mu strata tangent))=> a [[Q [Q0 [density_a [stratum_a _]]]] [tan_a leb_a]].
exists Q, (t a); split=> //; split=> //; split=> //.
split.
- exact: (@mk2_9_6_finite_quadratic_tilt_at_lebesgue_point R n m V t a Q rect.1 finite_mu borel_t push_t density_a leb_a).
move=> e e0.
have [d [d0 bound]] := @mk2_9_6_density_stratum_small R n m mu a Q e is_mu finite_mu e0 density_a stratum_a.
by exists d; split=> // s hs; exact: ltW (bound s hs).
Qed.

End DecayGoodPointsOnFiniteCut.
