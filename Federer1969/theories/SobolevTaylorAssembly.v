(** Federer (1969), 5.2.4, pp. 537–538, combination of the
    pointwise Taylor bound and the integrated term estimates. *)
From mathcomp Require Import all_boot all_order all_algebra reals
  constructive_ereal classical_sets.
From Federer Require Import EuclideanBallVolume
  MeasureUP MeasureAlmostUP MeasureIntegralUP SummableRealFunctionUP
  SobolevTaylorConstants SobolevTaylorAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_taylor_assemble_integral_bounds]: the last
    arithmetic step in the proof of Federer 5.2.4, pp. 537–538.
    The actual integral of each polynomial majorant and of the
    remainder controls the central norm through its pointwise
    Taylor inequality. The conclusion has the printed common
    coefficient (2N), with (N=k+1). *)
Lemma sobolev_taylor_assemble_integral_bounds (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) m k
    (r v c : R) (L : nat -> R) (C : 'I_k.+1 -> R)
    (P : 'I_k.+1 -> X -> R) (rem : X -> R) :
  let M := euclidean_unit_ball_volume R m * r^+m in
  0 < r -> (m < k.+1 + k.+1)%N -> (forall i, 0 <= L i) ->
  mu setT = M%:E ->
  (forall i, is_measure_integral mu (real_total_integrand (P i)) (C i)%:E) ->
  is_measure_integral mu (real_total_integrand rem) c%:E ->
  measure_almost_everywhere mu [set x | v <= (\sum_(i < k.+1) P i x) + rem x] ->
  (forall i : 'I_k.+1,
    C i <= (Num.sqrt M * (r^+i / Num.sqrt ((i`!)%:R : R))) * L i) ->
  c <= (k.+1%:R / (k.+1%:R - m%:R / 2)) *
      ((Num.sqrt M * (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R))) * L k.+1) ->
  v <= \sum_(i < k.+2) (2 * k.+1%:R) * sobolev_taylor_coefficient m i r * L i.
Proof.
move=> M hr hm2 hL hMass hP hRem hPoint hTerm hTail.
have hIntegral := @sobolev_integrate_taylor_majorants R X mu hm k.+1
  M v c C P rem hMass hP hRem hPoint.
have hTermSum :
    (\sum_(i < k.+1) C i) <=
    \sum_(i < k.+1) (Num.sqrt M * (r^+i / Num.sqrt ((i`!)%:R : R))) * L i.
  by apply: ler_sum=> i _; exact: hTerm.
have hBound := le_trans hIntegral (lerD hTermSum hTail).
exact: (@sobolev_taylor_bound_from_integrated_estimates R m k r v L hr hm2 hL hBound).
Qed.
