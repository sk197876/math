(** Allard (1972), proof of 6.3, pp. 457–458.
    The strict bad-ball loci are open. Within the thin
    part of the small comparison ball, remove these loci
    and a Borel null hull of the noninteger-density points.
    Besicovitch's estimate bounds the discarded mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls MeasureDerivationContext MeasureUP MeasureBasic MeasureSplit
  MeasureAlmostUP BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic
  MetricDensities PartialFunctionUP.
From Allard Require Import AllardCompactnessBadBalls AllardCompactnessBadLocus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessGoodCentres.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation ball := (@metric_closed_ball R X).

Theorem allard_6_3_good_centres :
  exists N : nat, (0 < N)%N /\
  forall (mu eta tau : set X -> \bar R) (S D : set X) (r gamma : R),
    is_derivation_measure mu -> is_measure eta -> is_measure tau ->
    (forall x t, measure_measurable eta (ball x t)) ->
    (forall x t, measure_measurable tau (ball x t)) ->
    borel_set S -> 0 < r -> 0 < gamma ->
    (forall x t, S x -> 0 < t -> t < r -> ball x t `<=` D) ->
    measure_almost_everywhere mu [set x | exists q : nat,
      (0 < q)%N /\ partial_function_graph (metric_density k mu) x (q%:R)%:E] ->
    exists (A : set X) (theta : X -> nat),
      [ /\ borel_set A, A `<=` S,
        (forall x, A x -> (0 < theta x)%N /\
          partial_function_graph (metric_density k mu) x ((theta x)%:R)%:E),
        (forall x t, A x -> 0 < t -> t < r ->
          (eta (ball x t) <= gamma%:E * mu (ball x t))%E /\
          (tau (ball x t) <= gamma%:E * mu (ball x t))%E) &
        (mu (S `\` A) <= (N%:R/gamma)%:E * eta D + (N%:R/gamma)%:E * tau D)%E ].
Proof.
have [N [N0 cover]] := @allard_6_3_bad_ball_bound R n.
exists N; split=> // mu eta tau S D r gamma derivation_mu measure_eta measure_tau
  meas_eta meas_tau borel_S r0 gamma0 contains density_ae.
have measure_mu := derivation_measure_law derivation_mu.
pose good := [set x : X | exists q : nat,
  (0 < q)%N /\ partial_function_graph (metric_density k mu) x (q%:R)%:E].
have [Z [covers_Z [borel_Z null_Z]]] :=
  borel_regular_cover (derivation_measure_borel_regular derivation_mu) (~` good).
rewrite (density_ae : mu (~` good) = 0%E) in null_Z.
pose bad (rho : set X -> \bar R) := [set x | exists t, 0 < t < r /\
  (gamma%:E * mu (ball x t) < rho (ball x t))%E].
have open_bad (rho : set X -> \bar R) : is_measure rho -> open (bad rho).
  by move=> measure_rho; exact: (@allard_6_3_bad_ball_locus_open R X mu rho gamma r
    derivation_mu measure_rho gamma0).
pose A := S `\` (Z `|` bad eta `|` bad tau).
have chooses x : exists q : nat, A x -> (0 < q)%N /\
    partial_function_graph (metric_density k mu) x (q%:R)%:E.
  case: (pselect (A x))=> [[Sx excludes]|not_in_A].
  - have good_x : good x.
      apply: contrapT=> failure; apply: excludes; left; left; exact: (covers_Z _ failure).
    by have [q hq] := good_x; exists q.
  - by exists 0%N=> Ax; exfalso; exact: not_in_A Ax.
have [theta density] := choice chooses.
exists A, theta; split.
- apply: borel_set_difference borel_S _.
  apply: (borel_family_binary_union (borel_sets_family X)); last exact: open_borel_set (open_bad _ measure_tau).
  exact: (borel_family_binary_union (borel_sets_family X) borel_Z (open_borel_set (open_bad _ measure_eta))).
- by move=> x [].
- exact: density.
- move=> x t [_ excludes] t0 tr; split; rewrite leNgt; apply/negP=> fails; apply: excludes.
  + by left; right; exists t; rewrite t0 tr.
  + by right; exists t; rewrite t0 tr.
have bad_bound (rho : set X -> \bar R) : is_measure rho ->
    (forall x t, measure_measurable rho (ball x t)) ->
    (mu (S `&` bad rho) <= (N%:R/gamma)%:E * rho D)%E.
  move=> measure_rho meas_rho.
  apply: (cover mu rho (S `&` bad rho) D r gamma measure_mu measure_rho meas_rho r0 gamma0).
  move=> x [Sx [t [/andP [t0 tr] ht]]]; exists t.
  by rewrite t0 tr; split=> //; split; first exact: contains.
have discarded : S `\` A `<=` Z `|` ((S `&` bad eta) `|` (S `&` bad tau)).
  move=> x [Sx not_A]; case: (pselect (Z x))=> [Zx|not_Z]; first by left.
  right; case: (pselect (bad eta x))=> [eta_x|not_eta]; first by left.
  right; split=> //; apply: contrapT=> not_tau; apply: not_A; split=> //.
  by move=> [[Zx|eta_x]|tau_x]; [exact: not_Z Zx | exact: not_eta eta_x | exact: not_tau tau_x].
have lost := measure_binary_cover measure_mu discarded.
rewrite -null_Z add0e in lost.
apply: le_trans lost _.
apply: le_trans (measure_binary_cover measure_mu (@subset_refl _ _)) _.
exact: leeD (bad_bound eta measure_eta meas_eta) (bad_bound tau measure_tau meas_tau).
Qed.

End CompactnessGoodCentres.
