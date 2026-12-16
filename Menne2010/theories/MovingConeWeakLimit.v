(** Menne (2010), proof of 3.2, p. 380.
    Given the normalised weak limit with the plane
    description of 3.1, the open-cone upper bounds
    and closed-ball lower bounds contradict one another. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  Hom EuclideanHomOperator HomSpaceTopology EuclideanAdditiveGroup
  EuclideanBallVolume EuclideanClosedBallCompact HausdorffMeasure MeasureUP RadonMeasureUP MeasureSupport
  CompactSupportFunctionUP RealMetricBackground MetricClosedBalls NormMetricScaleContinuity CountableOrderIntervals.
From Allard Require Import AllardGrassmann AllardWeakTopology.
From Menne2010 Require Import MovingOpenMass MovingBallContainment CentralPlaneConeContradiction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MovingConeWeakLimit.
Variables (R : realType) (k n : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm P).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Variable s : R.
Local Notation L := (set_val T : Hom E E).
Local Notation cone := [set x : X | s*N x < N (L x)].
Local Notation moving_ball z t := [set x : X | mdist z x < t].
Local Notation U z t := (moving_ball z t `&` cone).
Local Notation central_plane := [set x : X | L x = x /\ mdist (0 : X) x < 1].

Local Lemma open_cone : open cone.
Proof.
have cont_L : continuous (L : X -> X).
  apply: (@metric_fixed_lipschitz_continuous R X X L (euclidean_operator_norm L)
    (@hom_operator_norm_nonnegative R E E _ _ P P n _ (@coordinate_basisP R n) L))=> x y.
  rewrite !inner_metric_distanceE.
  change (N (hom_as_linear L x-hom_as_linear L y) <= euclidean_operator_norm L*N (x-y)).
  rewrite -linearB.
  exact: (@hom_operator_norm_bound R E E _ _ P P n _ (@coordinate_basisP R n) L (x-y)).
have cont_N : continuous (fun x : X => (N x : R^o)) := @norm_continuous R X.
have cont_NL : continuous (fun x : X => (N (L x) : R^o)).
  by move=> x; exact: continuous_comp (cont_L x) (cont_N (L x)).
have cont_sN : continuous (fun x : X => (s*N x : R^o)).
  pose S := real_line_metric R.
  have cont_scale : continuous (fun t : S => (s*t : S)).
    apply: (@metric_fixed_lipschitz_continuous R S S _ `|s| (normr_ge0 s))=> a b.
    by rewrite !real_line_metric_distanceE -mulrBr normrM.
  move=> x; exact: (@continuous_comp X S S (fun y : X => N y) (fun t : S => s*t)
    x (cont_N x) (cont_scale (N x))).
pose f x := N (L x)-s*N x.
have cont_f : continuous (f : X -> R^o).
  by move=> x; exact: (@cvgB R [the pseudoMetricNormedZmodType R of R^o] X
    (nbhs x) (nbhs_filter x) _ _ _ _ (cont_NL x) (cont_sN x)).
have -> : cone = f @^-1` [set t : R^o | 0 < t].
  by apply/seteqP; split=> x; rewrite /f /= subr_gt0.
have open_ray : @open R^o [set t : R^o | 0 < t] := @open_gt R 0.
exact: (@continuousP X R^o f).1 cont_f _ open_ray.
Qed.

Theorem menne_moving_cone_weak_limit_contradiction
    (mu_j : nat -> set X -> \bar R) (mu : set X -> \bar R)
    (z_j : nat -> X) (r_j : nat -> R) (z : X) (r delta : R) :
  (0 < k)%N -> s < 1 -> (0 < delta < 1) ->
  (forall j, is_measure (mu_j j) /\ is_radon_measure (mu_j j)) ->
  is_measure mu -> is_radon_measure mu ->
  (forall f : X -> R, compactly_supported_continuous_functions f ->
    (fun j => radon_value (mu_j j) f) @ \oo --> radon_value mu f) ->
  z_j @ \oo --> z -> (fun j => (r_j j : R^o)) @ \oo --> r ->
  L z = z -> 0 < r -> mdist (0 : X) z + r <= 1 ->
  (\forall j \near \oo, (mu_j j (U (z_j j) (r_j j)) <= ((1-delta)*omega*(r_j j)^+k)%:E)%E) ->
  (forall rho : R, 0 < rho -> rho < 1 ->
    \forall j \near \oo, ((delta*omega*rho^+k)%:E <= mu_j j (@metric_closed_ball R X (0%R : X) rho))%E) ->
  (measure_support mu (0 : X) -> exists q : nat, (0 < q)%N /\
    forall A : set X, A `<=` central_plane -> mu A = ((q%:R)%:E * H A)%E) -> False.
Proof.
move=> positive_k s_lt /andP [positive_delta delta_lt] measure_j measure_mu radon_mu
  convergence convergence_z convergence_r fixed_z positive_r ball_inside bound_open bound_closed plane_description.
have open_U z0 r0 : open (U z0 r0).
  apply: openI open_cone.
  have -> : moving_ball z0 r0 = ball z0 r0 by apply/seteqP; split=> x; rewrite ballEmdist.
  exact: ball_open.
have containment K : compact K -> K `<=` U z r -> \forall j \near \oo, K `<=` U (z_j j) (r_j j).
  exact: (@menne_moving_ball_compact_containment R X z_j z r_j r cone K convergence_z convergence_r).
have bound_limit : (fun j => (((1-delta)*omega*(r_j j)^+k) : R^o)) @ \oo --> (1-delta)*omega*r^+k.
  have continuous_power j : continuous (fun t : R^o => (t^+j : R^o)).
    elim: j=> [|j ih] x.
    - have -> : (fun t : R^o => (t^+0 : R^o)) = (fun _ => (1 : R^o)).
        by apply: funext=> t; rewrite expr0.
      exact: cvg_cst.
    - have eq_fun : (fun t : R^o => (t^+j.+1 : R^o)) = (fun t : R^o => (t*t^+j : R^o)).
        by apply: funext=> t; rewrite exprS.
      rewrite eq_fun; exact: (@continuousM R R^o id (fun t : R^o => t^+j) x cvg_id (ih x)).
  have continuous_bound : continuous (fun t : R^o => ((1-delta)*omega*t^+k : R^o)).
    move=> x.
    exact: (@continuousM R R^o (fun _ => (1-delta)*omega) (fun t : R^o => t^+k)
      x (cvg_cst _) (continuous_power k x)).
  exact: (@continuous_cvg nat R^o R^o \oo _ (fun j => (r_j j : R^o))
    (fun t : R^o => ((1-delta)*omega*t^+k : R^o)) r (continuous_bound r) convergence_r).
have open_limit := @menne_moving_open_mass_bound R X mu_j mu (fun j => U (z_j j) (r_j j))
  (U z r) (fun j => (1-delta)*omega*(r_j j)^+k) ((1-delta)*omega*r^+k)
  (@euclidean_locally_compact R n) measure_j measure_mu radon_mu convergence bound_limit
  (open_U z r) (fun j => open_U (z_j j) (r_j j)) containment bound_open.
have closed_limit rho : 0 < rho -> rho < 1 ->
    ((delta*omega*rho^+k)%:E <= mu (@metric_closed_ball R X (0%R : X) rho))%E.
  move=> positive_rho rho_lt.
  exact: (@menne_compact_mass_lower_limit R X mu_j mu (@metric_closed_ball R X (0 : X) rho)
    (delta*omega*rho^+k) (@euclidean_locally_compact R n) measure_j measure_mu radon_mu convergence
    (@euclidean_closed_metric_ball_compact R n 0 rho) (bound_closed rho positive_rho rho_lt)).
exact: (@menne_central_plane_cone_contradiction R k n mu T z r s delta positive_k measure_mu
  fixed_z positive_r ball_inside s_lt positive_delta closed_limit plane_description open_limit).
Qed.

End MovingConeWeakLimit.
