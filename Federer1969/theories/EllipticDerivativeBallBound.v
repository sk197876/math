(** Federer (1969), 5.2.2, p. 533, with Federer's erratum.
    On closed balls inside the original open set, the
    common square-norm and Hölder bounds give a common
    pointwise bound for the derivative fields. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology lra.
From Federer Require Import InnerProductUP InnerNorm InnerMetric InnerNormedTopology
  InnerNormInequalities EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  CoveringFamilyUP MetricClosedBalls MeasureRestriction MeasurableFunctionUP PartialFunctionBasic
  EllipticL2 EllipticL2SquaredIntegral EllipticHolderSquareBound HolderConstant
  RealPower RealPowerNaturalHausdorff ExtendedPositivePower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_derivative_ball_bound]: supporting
    the derivative compactness claim in Federer 5.2.2, p. 533.
    Use positive Lebesgue mass of an open ball and the
    corrected bound gamma squared for each square integral. *)
Theorem elliptic_derivative_ball_bound (R : realType) (m : nat)
    (V : lmodType R) (P : V -> V -> R) (hP : is_inner_product P)
    (U : set (inner_metric_space (@euclidean_inner_productP R m)))
    (f : nat -> inner_metric_space (@euclidean_inner_productP R m) -> inner_metric_space hP)
    (b : inner_metric_space (@euclidean_inner_productP R m))
    (r delta beta gamma : R) :
  0 < r -> 0 < delta -> 0 <= gamma -> metric_closed_ball b r `<=` U ->
  (forall i, is_holder_bound U (f i) delta beta) ->
  (forall i, is_measure_measurable_function
    (measure_restrict (@euclidean_lebesgue_measure R m) U) (partial_function_total (f i))) ->
  (forall i, (elliptic_l2_norm (measure_restrict (@euclidean_lebesgue_measure R m) U)
    (partial_function_total (f i)) <= gamma%:E)%E) ->
  exists M, 0 <= M /\ forall i x, metric_closed_ball b r x -> inner_norm hP (f i x) <= M.
Proof.
move=> hr hd hg hBall hHolder hMeas hL2.
pose X := inner_metric_space (@euclidean_inner_productP R m).
pose mu := @euclidean_lebesgue_measure R m.
pose nu := measure_restrict mu U.
have hnu := measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) U.
pose B := metric_open_ball b r.
have hBU : B `<=` U by move=> x hx; apply: hBall; exact: ltW hx.
have hb : U b by apply: hBall; rewrite /metric_closed_ball /= mdistxx ltW.
pose a := euclidean_unit_ball_volume R m*r^+m.
have ha : 0 < a := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m hr).
have hVol : nu B = a%:E.
  have hEq : U `&` B = B by apply/seteqP; split=> x; [by move=> []|by move=> hx; split; [exact: hBU|]].
  rewrite /nu /measure_restrict hEq.
  have hBallE : B = [set x : X | `|x-b| < r].
    apply/seteqP; split=> x; by rewrite /B /metric_open_ball /= metric_sym
      inner_metric_distanceE inner_norm_topologyE.
  rewrite hBallE; exact: euclidean_ball_measure hr.
pose d := gamma^+2/a+1.
have hda : 0 <= gamma^+2/a by rewrite divr_ge0 ?sqr_ge0 // ltW.
have hOne : 1 <= d by rewrite /d lerDr.
have hdPos : 0 < d := lt_le_trans ltr01 hOne.
have hStrict : gamma^+2 < d^+2*a.
  have hSq : d <= d^+2 := ler_eXnr (ltn0Sn 1) hOne.
  have ha0 : 0 <= a := ltW ha.
  have hBase : gamma^+2 = (gamma^+2/a)*a by rewrite divfK ?gt_eqF.
  rewrite {1}hBase.
  apply: lt_le_trans _ (ler_wpM2r ha0 hSq).
  by rewrite (ltr_pM2r ha) /d ltrDl ltr01.
have hBeta := (hHolder 0%N).1.
pose cap := beta*real_power r delta.
have hCap : 0 <= cap := mulr_ge0 hBeta (real_power_nonnegative _ _).
exists (d+cap+cap); split.
  exact: (addr_ge0 (addr_ge0 (ltW hdPos) hCap) hCap).
move=> i x hx.
have hi := @elliptic_total_l2_squared_integral R [the choiceType of X] nu V P hP
  (f i) hnu (hMeas i).
have hNi := elliptic_l2_norm_nonnegative hnu (hMeas i).
have hPower := @extended_positive_power_monotone R
  (elliptic_l2_norm nu (partial_function_total (f i))) gamma%:E 2%R
  hNi (hL2 i) (ltr0n R 2).
have hGammaPower : extended_positive_power gamma%:E 2%R = (gamma^+2)%:E.
  by rewrite /extended_positive_power (real_power_natural_exponent 2%N hg).
rewrite hGammaPower in hPower.
have hAbove : (extended_positive_power (elliptic_l2_norm nu (partial_function_total (f i))) 2%R
    < (d^+2)%:E * nu B)%E.
  apply: le_lt_trans hPower _.
  by rewrite hVol -EFinM lte_fin.
have hCentre := @elliptic_holder_pointwise_square_bound R
  (inner_metric_space (@euclidean_inner_productP R m)) V P hP nu hnu U B
  (f i) b delta beta r d _ hb hBU hd (ltW hr) hdPos
  (fun y hy => ltW hy) (hHolder i) hi hAbove.
have hDiff := (hHolder i).2 x b (hBall x hx) hb.
rewrite inner_metric_distanceE (metric_sym x b) in hDiff.
have hDist : inner_norm hP (f i x-f i b) <= cap.
  apply: (le_trans hDiff).
  exact: (ler_wpM2l hBeta (@real_power_monotone R (mdist b x) r delta
    (mdist_ge0 b x) hx hd)).
have hTriangle := inner_norm_triangle hP (f i x-f i b) (f i b).
rewrite subrK in hTriangle.
apply: (le_trans hTriangle).
rewrite [d+cap+cap]addrC.
exact: (lerD hDist (ltW hCentre)).
Qed.
