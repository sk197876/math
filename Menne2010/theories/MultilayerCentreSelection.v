(** Menne (2010), proof of Lemma 3.6, p. 381. Remove zero
    densities outside the support and choose a finite subsum
    exceeding the lower comparison. Use the bound from 3.4 to
    retain at most Q centres. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import MetricClosedBalls MetricDensities MeasureUP MeasureBasic MeasureSupport MeasureSupportUP
  MeasureAlmostBasic EuclideanBallVolume
  PositiveRadiusLimits PositiveRadiusLimitBounds PositiveRadiusLimitCongruence PositiveRadiusEventualCongruence
  NonnegativeSum NonnegativeSumSupport NonnegativeSumRestriction.
From Menne2010 Require Import MultilayerDensitySelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerCentreSelection.
Variables (R : realType) (X : metricType R) (n : nat).
Variables (mu : set X -> \bar R) (S : set X).
Local Notation density := (lower_metric_density n mu).

Lemma menne_lower_density_outside_support (x : X) :
  is_measure mu -> ~ measure_support mu x -> density x = 0%E.
Proof.
move=> measure_mu absent.
have [G [open_G [near null_G]]] : exists G : set X, open G /\ G x /\ mu G = 0%E.
  apply: contrapT=> no_null; apply: absent.
  apply: (measure_support_neighborhood_law (measure_support_specification mu) x).2=> G open_G Gx null_G.
  by apply: no_null; exists G; split=> //; split.
have [d d0 ball] := (metricType_numDomainType.nbhs_mdistP x G).1 (open_nbhs_nbhs (conj open_G near)).
have zero t : 0 < t < d -> metric_ball_density n mu x t = 0%E.
  move=> /andP[_ td].
  have inside : metric_closed_ball x t `<=` G.
    by move=> y close; apply: ball; exact: le_lt_trans close td.
  by rewrite /metric_ball_density (@measure_null_subset R X mu measure_mu _ _ inside null_G) mul0e.
have [_ lower_eq] := @positive_radius_limits_eventual_congr R (metric_ball_density n mu x) (fun _ => 0%E) d d0 zero.
rewrite /lower_metric_density lower_eq.
exact: (@positive_radius_limits_constant R 0%E).2.
Qed.

Theorem menne_3_6_select_bounded_centres (Q : nat) (c h : R) :
  is_measure mu -> 0 <= c -> c < h*Q%:R ->
  (forall x, S x -> measure_support mu x -> (h%:E <= density x)%E) ->
  (c%:E < nonnegative_sum S density)%E ->
  exists F : {fset X}, exists b : F -> R,
    [ /\ (forall x, x \in F -> S x /\ measure_support mu x), (#|` F | <= Q)%N,
      (forall i, ((b i)%:E <= density (val i))%E) & c < \sum_(i : F) b i ].
Proof.
move=> measure_mu c0 enough lower total.
pose P := measure_support mu.
have nonnegative x : (0 <= density x)%E.
  rewrite /lower_metric_density; apply: positive_radius_lower_nonnegative=> t t0.
  have denom := @metric_ball_density_denominator_positive R n t t0.
  rewrite /metric_ball_density inver (gt_eqF denom); apply: mule_ge0.
  - exact: (@measure_nonnegative R X mu measure_mu).
  - by rewrite lee_fin invr_ge0 (ltW denom).
have zero : nonnegative_sum (S `\` P) density = 0%E.
  by apply: nonnegative_sum_zero=> x [_ no_support]; exact: menne_lower_density_outside_support measure_mu no_support.
rewrite (@nonnegative_sum_split R X S P density (fun x _ => nonnegative x)) zero adde0 in total.
have [G [g [G_S [g_bound sum_large]]]] := @menne_3_6_select_finite_lower_densities R X (S `&` P) density c
  c0 (fun x _ => nonnegative x) total.
pose b (x : X) := if insub x is Some i then Num.max h (g i) else h.
have bounded x : x \in G -> ((b x)%:E <= density x)%E.
  move=> Gx; pose i : G := Sub x Gx.
  have [Sx Px] := G_S x Gx.
  have equal : val i = x by [].
  have in_range : insub x = Some i by rewrite -equal valK.
  by rewrite /b in_range EFin_max ge_max (lower x Sx Px) -equal (g_bound i).2.
have large_G : c < \sum_(x <- G) b x.
  rewrite big_seq_fsetE; apply: lt_le_trans sum_large _.
  apply: ler_sum=> i _.
  by rewrite /b valK le_max lexx orbT.
have lower_G x : x \in G -> h <= b x.
  by move=> Gx; rewrite /b; case: insub=> [i|]; rewrite ?le_max lexx.
have [F [F_G [number large_F]]] := @menne_3_6_reduce_number_of_centres R X G b Q h c lower_G enough large_G.
have subset_G : {subset F <= G} := elimT (@fsubsetP X F G) F_G.
exists F, (fun i => b (val i)); split=> //.
- by move=> x Fx; exact: (G_S x (subset_G x Fx)).
- by move=> i; exact: (bounded _ (subset_G _ (valP i))).
- by move: large_F; rewrite big_seq_fsetE.
Qed.

End MultilayerCentreSelection.
