(** Federer (1969), 4.5.15, p. 511. A continuous representative
    of the original height is its midpoint F from 4.5.9, p. 482,
    at every point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground CenteredBallRelations EuclideanLebesgueDimensions EuclideanClosedBallVolume
  EuclideanNoncenteredVitali EuclideanApproximateRealOrder EuclideanApproximateContext
  CenteredNullSetDensity LocalZeroDensity MeasureSetDensity MeasureApproximateLimitUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialFunctionPostcomposition
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MetricClosedBalls
  RealPower HolderPowerCutoff ExtendedRealPartial ExtendedRealOrderTopology
  SubgraphCurrentHead SlicePropertiesFlatSummable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyRepresentative.
Variables (R : realType) (n : nat).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space ip).
Local Notation N := (inner_norm ip).
Local Notation L := (real_line_metric R).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation balls := (@centered_closed_ball_relation R [the metricType R of X]).

(** Source for [subgraph_morrey_holder_continuous]: continuity
    of the representative with the global modulus of Federer
    4.5.15, p. 511. *)
Lemma subgraph_morrey_holder_continuous (F : X -> R) (C d : R) :
  0 <= C -> 0 < d ->
  (forall x y, `|F x-F y| <= C*real_power (N (x-y)) d) ->
  continuous (F : X -> L).
Proof.
move=> hC hd hF x U hU.
have [e he hBall] := proj1 (metricType_numDomainType.nbhs_mdistP (F x : L) U) hU.
have hC1 : 0 < 1+C by rewrite ltr_pwDl.
have hTwo : (0 < 2%:R :> R) by exact: ltr0n.
have [r [hr hPower]] := holder_positive_power_cutoff hC1 hd (divr_gt0 he hTwo).
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
exists r=> // y hy; apply: hBall.
change (is_true (`|F x-F y| < e)).
have hxy : N (x-y) < r := hy.
have h0 := inner_norm_nonnegative ip (x-y).
have hLe : C <= 1+C by rewrite lerDr ler01.
have hScale := ler_wpM2r (real_power_nonnegative (N (x-y)) d) hLe.
have heHalf : e/2 < e by rewrite ltr_pdivrMr // -{1}(mulr1 e) ltr_pM2l // ltr1n.
exact: (le_lt_trans (le_trans (le_trans (hF x y) hScale) (hPower _ h0 (ltW hxy))) heHalf).
Qed.

(** Source for [subgraph_morrey_midpoint_of_continuous]:
    the midpoint of the two approximate limits defining F
    in Federer 4.5.9, p. 482. Use the neighborhood criterion
    of 2.9.12, pp. 158–159, and the local zero-density
    comparison in 2.9.13, p. 159. *)
Theorem subgraph_morrey_midpoint_of_continuous (f F : X -> R) :
  continuous (F : X -> L) ->
  measure_almost_everywhere mu [set x : X | f x = F x] ->
  forall x : X, partial_function_graph (subgraph_current_mean f) x (F x)%:E.
Proof.
move=> hC hA x.
pose A := [set z : X | f z=F z].
pose f0 := partial_function_total (fun z : X => (f z : L)).
have hNull : partial_function_graph (measure_set_density mu balls (~` A)) x 0%E.
  apply: (@centered_null_set_density_zero R X mu (~` A) x hm _ hA).
  move=> y r hr; split; first exact: euclidean_closed_ball_positive.
  by rewrite euclidean_closed_ball_normalized_volume ?ltW // fin_numE.
have hLim : is_measure_approximate_limit mu balls f0 x (F x : L).
  move=> W hW.
  pose U : set X := ((F : X -> L) @^-1` W)°.
  have hUx : U x := nbhs_singleton (nbhs_interior (hC x W hW)).
  apply: (@local_zero_density_mono R X mu balls (~` partial_function_preimage f0 W)
    (~` A) U x (euclidean_approximate_context R n) (open_interior _) hUx _ hNull).
  move=> z hz hzBad hzEq.
  have hVal : W (F z) := nbhs_singleton hz.
  apply: hzBad.
  by rewrite /f0 partial_function_total_preimage /= (hzEq : f z = F z).
have [hUpper hLower] := (@euclidean_approximate_real_order_iff R n f0 x (F x)).1 hLim.
have eF : partial_function_postcompose f0
    (fun z : L => (z%:E : extended_real_line R)) = subgraph_current_function f.
  exact: slice_total_postcompose.
rewrite eF in hUpper hLower.
change (subgraph_current_mean_graph f x (F x)%:E).
exists ((F x+F x)%:E); split.
- by rewrite /subgraph_current_lower /subgraph_current_upper hLower hUpper.
- rewrite -EFinM; congr (_%:E).
  have hTwo : (2%:R : R) != 0 by rewrite pnatr_eq0.
  have -> : F x+F x = F x*2 by ring.
  by rewrite -mulrA mulfV // mulr1.
Qed.
End SubgraphMorreyRepresentative.
