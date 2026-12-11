(** Allard (1972), proof of 6.3, pp. 457–458. The good
    part of each projection fibre satisfies the hypotheses
    of 6.2 with the transverse constant one. The total
    density of the fibre is then at most nu minus one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  Hom CoveringFamilyUP MetricClosedBalls MetricSubsetBackground MetricDensities PartialFunctionUP
  MeasureUP MeasureBasic EuclideanBallVolume NonnegativeSum ExtendedRealBounds MetricDiameter IsotropyGroupTopology.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardOrthogonalComplement AllardFiniteSetGeometry AllardDensitySum AllardCompactnessFibreCount AllardLocalWeightRegularity
  AllardSplittingDensity AllardSplittingLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessFibreGeometry.
Variables (R : realType) (n k nu : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable W : set X.
Variable V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R.
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation Tp := (orthogonal_projector_perp P).
Local Notation mu := (varifold_weight (@allard_local_to_ambient R n k W V)).
Local Notation variation := (@allard_local_total_first_variation R n k W V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variables (A : set X) (theta : X -> nat) (d lambda gamma r : R).
Local Notation B := (metric_closed_ball (0:X) ((lambda-1)*r)).
Local Notation D := (metric_closed_ball (0:X) (lambda*r)).
Local Notation fibre z := (A `&` [set x | P x = z]).

Theorem allard_6_3_good_projection_fibre (z : X) :
  0 < d -> 1 < lambda -> 0 < gamma -> 0 < r -> lambda^+k.+2*d < (nu%:R : R) ->
  open W -> allard_local_varifold V ->
  (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
  D `<=` W -> A `<=` B ->
  (mu D <= (d*lambda^+k.+1*alpha*r^+k)%:E)%E ->
  (forall x, A x -> 2*N (Tp x) < gamma*r) ->
  (forall x, A x -> (0 < theta x)%N /\ partial_function_graph (metric_density k mu) x ((theta x)%:R : R)%:E) ->
  (forall x t, A x -> 0 < t -> t < r ->
    (r%:E * variation (metric_closed_ball x t) <= gamma%:E * mu (metric_closed_ball x t))%E) ->
  (forall x t, A x -> 0 < t -> t < r ->
    (@allard_tilt_integral R n k W V T (metric_closed_ball x t) <= gamma%:E * mu (metric_closed_ball x t))%E) ->
  @allard_6_2_property R n k lambda 1 nu gamma ->
  finite_set (fibre z) /\ (#|` fset_set (fibre z)| < nu)%N /\
  (nonnegative_sum (fibre z) (fun x => ((theta x)%:R : R)%:E) <= (nu.-1%:R : R)%:E)%E.
Proof.
move=> d0 lambda1 gamma0 r0 strict open_W is_V finite_V D_W A_B mass thin theta_nat small_var small_tilt property.
have measure_mu := allard_local_weight_is_measure is_V.
have alpha0 := (euclidean_unit_ball_volumeE R k).2.
have lambda0 := lt_trans ltr01 lambda1.
have rpow0 : 0 < r^+k by rewrite exprn_gt0.
apply: (@allard_6_3_fibre_count R X nu (fibre z) theta).
  by move=> x [Ax _]; exact: (theta_nat x Ax).1.
move=> Y Y_fibre card_Y.
have in_A x : x \in Y -> A x by move=> hx; exact: (Y_fibre x hx).1.
have same_perp y q : y \in Y -> q \in Y -> Tp (y-q) = y-q.
  move=> hy hq; have Ey := (Y_fibre y hy).2; have Eq := (Y_fibre q hq).2.
  by rewrite orthogonal_projector_perpE linearB /= Ey Eq subrr subr0.
have diameter_pair y q : y \in Y -> q \in Y -> mdist y q <= gamma*r.
  move=> hy hq.
  have pair := @inner_norm_triangle R E (@euclidean_inner_product R n) IP (Tp y) (-Tp q).
  have diff : Tp y - Tp q = y-q.
    by rewrite -[Tp y - Tp q]linearB; exact: same_perp hy hq.
  rewrite diff inner_normN in pair.
  have dy := thin y (in_A y hy); have dq := thin q (in_A q hq).
  rewrite inner_metric_distanceE; lra.
have diameter : allard_finite_diameter Y <= gamma*r.
  case: (eqVneq Y fset0)=> [equals|not_empty].
  - rewrite equals /allard_finite_diameter.
    have -> : [set` (fset0 : {fset X})] = set0 by apply/seteqP; split=> x.
    by rewrite extended_metric_diameter_empty fine0 mulr_ge0 ?ltW.
  - have [_ _ _ attained] := allard_finite_diameter_spec Y.
    have [y [q [hy hq ->]]] := attained not_empty.
    exact: diameter_pair y q hy hq.
have neighbourhood : allard_finite_neighbourhood Y r `<=` D.
  move=> x [y hy yx].
  have yB : mdist (0 : X) y <= (lambda-1)*r := A_B y (in_A y hy).
  have xy : mdist y x <= r := yx.
  have compare := le_trans (metric_triangle (0 : X) y x) (lerD yB xy).
  change (is_true (mdist (0 : X) x <= lambda*r)); lra.
have [f [f_density bound]] := property W V T Y r open_W is_V finite_V r0
  (subset_trans neighbourhood D_W) card_Y diameter
  (fun y q hy hq => ltac:(by rewrite same_perp // mul1r))
  (fun x t hx t0 tr => small_var x t (in_A x hx) t0 tr)
  (fun x t hx t0 tr => small_tilt x t (in_A x hx) t0 tr).
have agrees x : x \in Y -> f x = (theta x)%:R.
  move=> hx; apply: EFin_inj.
  exact: (partial_function_single_valued (f_density x hx) (theta_nat x (in_A x hx)).2).
have sumE : \sum_(x <- Y) f x = ((\sum_(x <- Y) theta x)%N)%:R.
  rewrite natr_sum !big_seq; exact: eq_bigr agrees.
have mass_le := le_trans (measure_mono measure_mu neighbourhood) mass.
have scale0 : (0 <= (lambda / r^+k)%:E)%E by rewrite lee_fin divr_ge0 ?ltW.
have h := le_trans bound (lee_wpmul2l scale0 mass_le).
rewrite sumE -EFinM lee_fin in h.
have normalize : (lambda/r^+k)*(d*lambda^+k.+1*alpha*r^+k) = alpha*(lambda^+k.+2*d).
  have -> : (lambda/r^+k)*(d*lambda^+k.+1*alpha*r^+k) =
      (r^+k*(r^+k)^-1)*(lambda*(d*lambda^+k.+1*alpha)) by ring.
  by rewrite mulfV ?gt_eqF // mul1r [lambda^+k.+2]exprS; ring.
rewrite normalize ler_pM2l // in h.
by rewrite -(ltr_nat R); exact: le_lt_trans h strict.
Qed.

End CompactnessFibreGeometry.
