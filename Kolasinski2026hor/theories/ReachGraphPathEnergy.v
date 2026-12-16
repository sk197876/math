(** MK2, Corollary 3.17, equation (reach:energy).
    Match the graph-coordinate energy with the ambient
    path energy, using the actual chain rule almost
    everywhere on the parameter interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP RealMetricBackground CurveVariationUP LipschitzUP
  NormedCurveDerivativeUP LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction RestrictedAlmostEverywhere MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP SummableRealArithmetic.
From MK2 Require Import ReachCompactPaths ReachGraphCharts ReachGraphMetric
  ReachGraphVelocityVariation ReachPathVelocity ReachPathSpeed ReachPathEnergy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphPathEnergy.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation GE := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation U := (real_line_metric R).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation B := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu B).
Local Notation hn := (measure_restrict_is_measure hmu B).
Local Notation Integral F z := (is_measure_integral nu (real_total_integrand F) z%:E).

Lemma mk2_graph_coordinate_energy (A : set V) (f : V -> W)
    (D : V -> Hom V W) (u v : U -> V) (vel : U -> GE) e :
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  measure_almost_everywhere mu
    [set t | has_normed_curve_derivative NX (fun x=>Iota f (u x)) t (vel t)] ->
  measure_almost_everywhere_on mu B
    [set t | A (u t) /\ has_normed_curve_derivative NV u t (v t)] ->
  Integral (fun t=>(NX (vel t))^+2) e ->
  Integral (fun t=>IP (v t) (G (D (u t)) (v t))/2) (e/2).
Proof.
move=> hD hDer hVelo hE.
have hE2 := real_total_integral_scale hn (2:R)^-1 hE.
rewrite [(2:R)^-1*e]mulrC in hE2.
apply: (measure_integral_almost_equal hn hE2).
have hDer' := almost_everywhere_for_restricted_measure hmu B hDer.
have hVel : measure_almost_everywhere nu
    [set t | A (u t) /\ has_normed_curve_derivative NV u t (v t)] := hVelo.
have hBoth := measure_almost_everywhere_and hn hDer' hVel.
apply: (measure_almost_everywhere_mono hn _ hBoth)=> t [ht [hu hv]].
have hDiff : has_norm_differential NV NW A f (u t+0*:(0:V)) (D (u t)).
  by rewrite scale0r addr0; exact: hD.
have hGt := @mk2_graph_path_variation_derivative R m q A f u (fun _=>0) 0 t
  (v t) 0 (D (u t)) hv (@constant_normed_curve_derivative R V NV (inner_norm_real_norm hV) 0 t)
  hDiff.
have hEq : (fun x:R=>Iota f (u x+0*:(0:V)))=(fun x:R=>Iota f (u x)).
  by apply: funext=> x; rewrite scale0r addr0.
rewrite hEq scale0r addr0 in hGt.
have he : vel t=Diota (D (u t)) (v t).
  exact (@punctured_norm_limit_unique R (R_n R (m+q)) NX (inner_norm_real_norm hX)
    (fun s=>s^-1 *: (Iota f (u (t+s))-Iota f (u t))) (vel t)
    (Diota (D (u t)) (v t)) ht hGt).
exists (IP (v t) (G (D (u t)) (v t))/2)%:E; split; apply/real_total_integrand_graph.
- by rewrite he mk2_graph_speed_squared [(_^-1*_)%R]mulrC.
- by [].
Qed.

Lemma mk2_graph_energy_competitor (A : set V) (f : V -> W)
    (D : V -> Hom V W) (u v : U -> V) L :
  let beta (t : U) : E := Iota f (u t) in
  @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of E] setT beta L ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  measure_almost_everywhere_on mu B
    [set t | A (u t) /\ has_normed_curve_derivative NV u t (v t)] ->
  exists J : R,
    Integral (fun t=>IP (v t) (G (D (u t)) (v t))/2) J /\
    (fine (curve_variation beta 0 1))^+2/2 <= J.
Proof.
move=> beta hLip hD hVelo.
have [vel [hMeas hAE]] := mk2_lipschitz_path_velocity hLip.
have hDer : measure_almost_everywhere mu
    [set t | has_normed_curve_derivative NX beta t (vel t)].
  by apply: (measure_almost_everywhere_mono hmu _ hAE)=> t [ht _].
have [e hE] := mk2_lipschitz_path_energy_exists hLip hMeas.1 hDer.
have hBound := mk2_path_energy_at_least_length_squared hLip hMeas.1 hDer hE.
have hi : 0<=(2:R)^-1 by rewrite invr_ge0 ler0n.
exists (e/2); split.
- exact: mk2_graph_coordinate_energy hD hDer hVelo hE.
- change ((fine (curve_variation beta 0 1))^+2*(2:R)^-1<=e*(2:R)^-1).
  exact (ler_wpM2r hi hBound).
Qed.

Lemma mk2_graph_energy_minimiser (A : set V) (f : V -> W)
    (D : V -> Hom V W) (u v : U -> V) (d : R) :
  let beta (t : U) : E := Iota f (u t) in
  @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of E] setT beta d ->
  fine (curve_variation beta 0 1)=d ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  measure_almost_everywhere_on mu B
    [set t | A (u t) /\ has_normed_curve_derivative NV u t (v t)] ->
  Integral (fun t=>IP (v t) (G (D (u t)) (v t))/2) (d^+2/2).
Proof.
move=> beta hLip hLen hD hVelo.
have [vel [_ hAE]] := mk2_lipschitz_path_velocity hLip.
have hDer : measure_almost_everywhere mu
    [set t | has_normed_curve_derivative NX beta t (vel t)].
  by apply: (measure_almost_everywhere_mono hmu _ hAE)=> t [ht _].
have hSpeed := mk2_minimising_path_constant_speed hLip hLen.
have hConst : Integral (fun t=>(NX (vel t))^+2) (d^+2).
  apply: mk2_constant_path_energy.
  apply/(measure_almost_everywhere_on_implication _ _ _).
  have hSpeed' := (measure_almost_everywhere_on_implication _ _ _).1 hSpeed.
  have hBoth := measure_almost_everywhere_and hmu hDer hSpeed'.
  apply: (measure_almost_everywhere_mono hmu _ hBoth)=> t [ht hSpeedT] hT.
  have [w [hw hn]] := hSpeedT hT.
  have he : vel t=w.
    exact (@punctured_norm_limit_unique R (R_n R (m+q)) NX (inner_norm_real_norm hX)
      (fun s=>s^-1 *: (beta (t+s)-beta t)) (vel t) w ht hw).
  by change (NX (vel t)=d); rewrite he.
exact: (@mk2_graph_coordinate_energy A f D u v vel (d^+2) hD hDer hVelo hConst).
Qed.
End ReachGraphPathEnergy.
