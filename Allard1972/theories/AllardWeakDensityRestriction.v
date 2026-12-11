(** Allard (1972), proof of 5.4, p. 450. Apply 2.7(2)
    to the weights restricted to the density strata.
    Weak convergence on the open domain and 5.1(3)
    then give the lower density bound almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype sequences lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP MetricSubsetBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  MetricDensities RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalWeightRegularity
  AllardRadonMeasures AllardMeasuresUP AllardWeakTopology AllardBesicovitchMeasures
  AllardLocalWeightWeakBounds AllardWeakDensityCentres AllardWeakDensityRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDensityRestriction.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B := (@metric_closed_ball R X).
Variables (U W : set X) (d : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight V := (@local_varifold_weight R n k U V).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Variable G : nat -> set X.
Local Notation mu := (weight V).
Local Notation mu_ := (fun i => weight (V_ i)).
Local Notation eta_ := (fun i => variation (V_ i)).
Local Notation good_weight i := (measure_restrict (mu_ i) (G i)).
Local Notation local_variation i := (measure_restrict (eta_ i) W).

Theorem allard_5_4_of_restricted_weak_limit :
  open U -> open W -> W `<=` U -> 0 < d ->
  (forall i, allard_local_varifold (V_ i)) -> allard_local_varifold V ->
  (forall i C, compact C -> C `<=` U -> (eta_ i C < +oo)%E) ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  is_allard_radon_measure (measure_restrict mu W) ->
  (forall i, is_allard_radon_measure (good_weight i)) ->
  (forall i, is_allard_borel_regular_measure (local_variation i)) ->
  (forall O : set X, open O -> O `<=` W -> forall c : R,
    (c%:E < measure_restrict mu W O)%E ->
    \forall i \near \oo, (c%:E < good_weight i O)%E) ->
  (limn_einf (fun i => eta_ i W) < +oo)%E ->
  (forall i y, G i y -> (d%:E <= lower_metric_density k (mu_ i) y)%E) ->
  measure_almost_everywhere_on mu W [set a | (d%:E <= lower_metric_density k mu a)%E].
Proof.
move=> open_U open_W W_U d0 is_V_ is_V finite_V_ weakV
  radon_W radon_good borel_variation restricted_weak var_bound good_density.
have measure_V := allard_local_weight_is_measure is_V.
have measure_V_ i := allard_local_weight_is_measure (is_V_ i).
have var_E : (fun i => local_variation i W) = (fun i => eta_ i W).
  by apply: funext=> i; rewrite /measure_restrict setIid.
have var_bound_W : (limn_einf (fun i => local_variation i W) < +oo)%E by rewrite var_E.
have almost := @allard_2_7_2_of_open_bounds R n W (measure_restrict mu W) (fun i => good_weight i)
  (fun i => local_variation i) open_W radon_W radon_good borel_variation restricted_weak var_bound_W.
rewrite /measure_restrict setIA setIid in almost.
have [_ weak_upper] :=
  @allard_local_weight_weak_bounds R n k U V_ V open_U is_V_ is_V weakV.
apply: (measure_null_subset measure_V _ almost)=> a [Wa fail]; split=> //.
move=> [p p0 centres]; apply: fail.
have [e e0 contained] := (metricType_numDomainType.nbhs_mdistP a W).1
  (open_nbhs_nbhs (conj open_W Wa)).
pose D := e/4.
have D0 : 0 < D by rewrite /D divr_gt0 ?ltr0n.
have in_W : B a (2*D) `<=` W.
  move=> x hx; apply: contained; apply: le_lt_trans hx _.
  have e2 : 2*D = e/2 by rewrite /D; field.
  by rewrite e2 ltr_pdivrMr ?ltr0n // -[e in ltLHS]mulr1 ltr_pM2l ?ltr1n.
have inside_D : B a D `<=` U.
  move=> x hx; apply: W_U; apply: in_W.
  have le_D : D <= 2*D by lra.
  exact: le_trans hx le_D.
have finite_D : (mu (B a D) < +oo)%E.
  have compact_D := @euclidean_closed_metric_ball_compact R n a D.
  have [ _ radon_cut] := allard_3_1 (allard_local_base_cut_varifold is_V compact_D inside_D).
  have h := radon_compact_finite radon_cut compact_D.
  by rewrite allard_local_base_cut_weight setIid in h.
apply: (@allard_5_4_density_from_close_points R n k U V_ mu a D p%:R d
  open_U is_V_ finite_V_ measure_V D0 (ler0n R p) d0 finite_D).
- move=> r /andP [_ rD].
  apply: weak_upper; first exact: euclidean_closed_metric_ball_compact.
  move=> x hx; exact: inside_D x (le_trans hx (ltW rD)).
- move=> N threshold threshold0.
  have [i [y [Ni [near_y [ball_W [Gy ratio_y]]]]]] :=
    @allard_5_4_centres_from_support R n W mu_ eta_ G a D p
      measure_V_ D0 in_W centres N threshold threshold0.
  by exists i, y; split=> //; split=> //; split;
    [exact: subset_trans ball_W W_U | split; first exact: good_density i y Gy].
Qed.

End WeakDensityRestriction.
