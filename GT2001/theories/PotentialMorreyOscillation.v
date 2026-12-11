(** Gilbarg and Trudinger (2001), Theorem 7.17, pp. 163–164.
    Apply (7.34) to (7.41) and compare the two points to the same mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerNorm InnerMetric RealPower ConjugateExponents
  MeasureUP MeasureRestriction MeasureSubsetIntegral SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialHolder PotentialMorreyScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyOscillation.
Variables (R : realType) (n : nat) (p r : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable A : set T.
Local Notation mu := (measure_restrict Leb A).
Local Notation hm := (measure_restrict_is_measure hLeb A).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation v := (omega * r^+n).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R + (1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation scale := (real_power r gamma).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Local Notation C := ((2:R)^+n / (n%:R*omega)).
Variables (u f : T -> R) (uA : R).
Local Notation K x y := (real_power (N (y-x)) (1-n%:R)).
Local Notation len := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation V x b := (is_measure_subset_integral Leb A
  (real_total_integrand (fun y : T => f y * K x y)) b%:E).

Theorem gt_7_17_ball_oscillation_of_mean_potential :
  (0 < n)%N -> n%:R < p -> 0 < r ->
  measure_measurable Leb A -> Leb A = v%:E ->
  total_scalar_lp mu p%:E f ->
  (forall x b, A x -> V x b -> `|u x-uA| <= ((2*r)^+n/(n%:R*v)) * `|b|) ->
  forall x y, A x -> A y -> `|u x-u y| <= (2*C*factor) * scale * len.
Proof.
move=> hn hp hr hA hVol hf hCompare.
have hn0 : (0 : R) < n%:R by rewrite ltr0n.
have hp1 : (1 : R) < p.
  apply: le_lt_trans _ hp; by rewrite ler1n.
have homega := (euclidean_unit_ball_volumeE R n).2.
have hv : 0 < v by rewrite mulr_gt0 // exprn_gt0.
have [hq [_ [_ hExp]]] := @gt_7_17_kernel_exponent R n p hn hp.
have hRecip := finite_conjugate_exponent_reciprocals hp1.
have hfE := @finite_total_scalar_lp_norm_exact R T mu hm p%:E f hf.
have hC : 0 <= C by rewrite divr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n ?ltW.
have hCancel : (2*r)^+n / (n%:R*v) = C.
  rewrite exprMn [n%:R * (omega * r^+n)]mulrA.
  have hrn : r^+n != 0 by rewrite gt_eqF ?exprn_gt0.
  have hvn : n%:R * omega != 0 by rewrite gt_eqF ?mulr_gt0.
  rewrite invfM.
  have hEq : (2:R)^+n * r^+n * ((n%:R * omega)^-1 * (r^+n)^-1) =
      (2:R)^+n * (n%:R * omega)^-1 * (r^+n * (r^+n)^-1) by ring.
  by rewrite hEq divff // mulr1.
have hMean x : A x -> `|u x-uA| <= C * (len * (factor * scale)).
  move=> hx.
  have [b [hb hUpper]] := @gt_7_12_order_one_pointwise R n p q v A x f hn
    (ltW hq) hRecip hExp hv hA hVol hf.
  have hBound := hCompare x b hx hb.
  rewrite hCancel in hBound.
  rewrite (@gt_7_17_ball_kernel_scale R n p r hn hp hr) -hfE -EFinM lee_fin in hUpper.
  exact: (le_trans hBound (@ler_wpM2l R C hC _ _ hUpper)).
move=> x y hx hy.
have hSplit : u x-u y = (u x-uA)+(uA-u y) by ring.
rewrite hSplit; apply: le_trans (ler_normD _ _) _.
have hSym : `|uA-u y| = `|u y-uA| by rewrite -[uA-u y]opprB normrN.
rewrite hSym.
apply: le_trans (lerD (hMean x hx) (hMean y hy)) _.
have hEq : C * (len * (factor * scale)) + C * (len * (factor * scale)) =
    (2*C*factor) * scale * len by ring.
by rewrite hEq.
Qed.
End MorreyOscillation.
