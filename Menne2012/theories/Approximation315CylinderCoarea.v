(** Menne (2010), proof of Lemma 3.15(3), p. 393.
    Apply the Jacobian comparison and weighted coarea to the
    cylinder, bad set, and full and short fibres of the lemma. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm Hom EuclideanProjectionMetric EuclideanProjectionSpace
  EuclideanRectangularAdjoint MetricSubsetBackground MetricClosedBalls
  MetricDensities EuclideanLebesgueDimensions MeasureUP MeasureBasic NonnegativeSum
  TopologicalBorel BorelFamilyBasic CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalFirstVariation.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry
  Approximation315Borel Approximation315Function Approximation315Null
  Approximation315CoareaCompact Approximation315CoareaEstimate Approximation315GoodJacobian
  Approximation315FullHeightCoarea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CylinderCoarea.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation norm := (inner_norm IP).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation GA := (projection_grassmann R (n+m) n).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Variables (T : GA) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Variables (a : X) (r : R) (h : \bar R).
Local Notation Tm := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2*r)).
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n+m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Variables (Q : nat) (epsilon1 epsilon : R).
Local Notation c := (1-n%:R*epsilon^+2).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation Z := (@menne_3_15_Z R n m pi U V A Q a r).
Local Notation pm := (fun x : X => (pi x : Y0)).
Local Notation base := (metric_closed_ball (pi a : Y0) r).

Section CoareaBounds.
Variable s : R.
Hypotheses (n0 : (0 < n)%N) (Q0 : (0 < Q)%N) (r0 : 0 < r)
  (epsilon_range : 0 < epsilon1 <= epsilon) (c0 : 0 < c)
  (integral_V : is_local_integral_varifold V) (bounded_V : menne_locally_bounded_variation V)
  (finite_U : (mu U < +oo)%E) (s0 : 0 <= s)
  (counting : forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 -> norm (Tm (x2-x1)) <= s*norm (x2-x1)) ->
    (nonnegative_sum Xs (upper_metric_density n mu) <= (Q%:R)%:E)%E).

Local Lemma cylinder_and_full_coarea :
  (forall W : set Y0,
    (c%:E * mu (C `&` (pm @^-1` W)) <=
      mu (B `&` (pm @^-1` W)) + (Q%:R)%:E * L (Y `&` W) + (Q.-1%:R)%:E * L (Z `&` W))%E) /\
  (forall W : set Y0, W `<=` Y -> (c%:E * mu (A `&` (pm @^-1` W)) <= (Q%:R)%:E * L W)%E).
Proof.
have [e10 e1e] := andP epsilon_range.
have open_U := @menne_ball_union_open R n m C (2*r).
have borel_C := @menne_cylinder_borel R n m T pi sigma a r h projections.
have borel_B := @menne_3_15_bad_set_borel R n m T pi sigma a r h projections r0
  V epsilon1 integral_V bounded_V finite_U n0 e10.
have B_C : B `<=` C by move=> x [].
have C_U : C `<=` U.
  move=> x Cx; exists x=> //.
  by rewrite /metric_open_ball /= mdistxx mulr_gt0.
have A_U : A `<=` U by move=> x [Cx _]; exact: C_U x Cx.
have projected x : C x -> base (pm x).
  move=> Cx; change (mdist (pi a : Y0) (pi x) <= r).
  rewrite metric_sym inner_metric_distanceE -[pi x-pi a]linearB.
  exact: ((@menne_cylinder_projections R n m T pi sigma projections a x r h).1 Cx).1.
have borel_A := borel_set_difference borel_C borel_B.
have [meas_Y meas_Z] := @menne_3_15_YZ_measurable R n m T pi sigma projections U V A Q a r
  Q0 open_U integral_V finite_U borel_A.
have null_N := @menne_3_15_N_null R n m T pi sigma projections U V A Q s a r
  open_U integral_V A_U s0 counting.
have [p_orth T_eq] := menne_projection_orthogonal projections.
pose p : orthogonal_projection_metric_space R (n+m) n := exist _ pi (mem_set p_orth).
have P_eq : hom_of_linear (euclidean_projection_linear p) = pi := hom_of_asK pi.
have T_p : hom_comp (euclidean_rectangular_adjoint (hom_of_linear (euclidean_projection_linear p)))
    (hom_of_linear (euclidean_projection_linear p)) = Tm by rewrite P_eq.
have c_range : 0 < c <= 1 by rewrite c0 lerBlDr lerDl mulr_ge0 ?ler0n ?sqr_ge0.
have lower E : borel_set E -> E `<=` A ->
    (c%:E * mu E <= @menne_3_15_local_jacobian_measure R (n+m) n p U V E)%E.
  exact: (@menne_3_15_good_set_jacobian_lower R n m T a r h V epsilon1 p T_p epsilon E
    r0 (ltW e10) e1e c0 integral_V).
split.
- move=> W.
  exact: (@menne_3_15_coarea_estimate R n m p U V C B Q a r c open_U integral_V
    finite_U Q0 (ltW r0) c_range borel_C borel_B B_C C_U projected meas_Y meas_Z null_N lower W).
- move=> W W_Y.
  have coarea := @menne_3_15_good_coarea_bound R n m p U V A Q a r c open_U integral_V
    finite_U Q0 (ltW r0) c_range borel_A A_U (fun x Ax => projected x Ax.1) meas_Y meas_Z null_N lower W.
  have zero_short : Z `&` W = set0.
    apply/seteqP; split=> x; last by [].
    move=> [Zx Wx]; exfalso.
    have disjoint := @menne_3_15_YZ_disjoint R n m pi U V A Q a r.
    by have bad : (Y `&` Z) x := conj (W_Y x Wx) Zx; move: bad; rewrite disjoint.
  have measure_L := @euclidean_lebesgue_is_measure R n.
  by move: coarea; rewrite (setIidr W_Y) zero_short (measure_empty measure_L) mule0 adde0.
Qed.

(** Menne (2010), proof of 3.15(6), p. 396, inequality (I).
    The weighted coarea estimate on the good region has only
    the full-fibre term when the projection is restricted to Y. *)
Theorem menne_3_15_full_fibre_coarea_bound (W : set Y0) :
  W `<=` Y -> (c%:E * mu (A `&` (pm @^-1` W)) <= (Q%:R)%:E * L W)%E.
Proof. exact: cylinder_and_full_coarea.2 W. Qed.

End CoareaBounds.

(** Menne (2010), proof of Lemma 3.15(3), p. 393.
    The coarea estimate holds for every subset of the base space. *)
Theorem menne_3_15_cylinder_coarea_bound (s : R) :
  (0 < n)%N -> (0 < Q)%N -> 0 < r -> 0 < epsilon1 <= epsilon -> 0 < c ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V -> (mu U < +oo)%E ->
  0 <= s ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 -> norm (Tm (x2-x1)) <= s*norm (x2-x1)) ->
    (nonnegative_sum Xs (upper_metric_density n mu) <= (Q%:R)%:E)%E) ->
  forall W : set Y0,
    (c%:E * mu (C `&` (pm @^-1` W)) <=
      mu (B `&` (pm @^-1` W)) + (Q%:R)%:E * L (Y `&` W) + (Q.-1%:R)%:E * L (Z `&` W))%E.
Proof.
move=> n0 Q0 r0 epsilon_range c0 integral_V bounded_V finite_U s0 counting.
exact: (@cylinder_and_full_coarea s n0 Q0 r0 epsilon_range c0 integral_V bounded_V finite_U s0 counting).1.
Qed.

End CylinderCoarea.
