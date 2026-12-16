(** Menne (2012), Lemma 7.8, p. 42.
    Each compact class-one field belongs to the approximation class
    used for the zero-trace adjoint and its gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormClassOneUP NormRegularity
  NormCompactFunctionBound NormClassZeroTotalMeasurable NormLocalLipschitzScalarProduct
  EuclideanLebesgueDimensions EuclideanNormClosedBalls EuclideanDistributionMeasureContext
  EuclideanLocalLipschitzCompactSupport MetricClosedBalls
  MeasureUP MeasurableFunctionUP PartialFunctionBasic TopologicalBorel.
From Menne2012 Require Import AdjointContractionLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothFieldApproximation.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NX := (inner_norm hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation TV := (real_norm_metric_space GV).

Theorem menne_adjoint_compact_class_one_field
    (a : X) (r : R) (f : X -> V) :
  0 < r ->
  norm_class_one NX NV setT f ->
  (forall z, r < NX (z-a) -> f z = 0) ->
  @menne_adjoint_compact_lipschitz_field R m V NV GV a f.
Proof.
move=> hr hF hOff.
pose K := [set x : T | NX (x-a) <= r].
have hK : compact K.
  rewrite /K -(@euclidean_norm_closed_ballE R m (a : T) r).
  exact: euclidean_norm_closed_ball_compact.
have hKoff x : ~K x -> f x=0.
  move=> hx; apply: hOff.
  by rewrite ltNge; apply/negP.
have hLocal := @norm_class_one_locally_metric_lipschitz R X V NX NV GX GV setT f hF.
have [L [hL hLip]] := @euclidean_local_lipschitz_compact_support_global R m V NV GV
  f K hK hKoff hLocal.
have hCont := norm_class_continuous ((@norm_class_firstP R X V NX NV GX GV setT f).2 hF).
have [M [hM hB]] := @norm_class_zero_compact_bounded R X V NX NV GX GV setT K f
  hK (fun _ _ => I) hCont.
have hBound x : NV (f x) <= M.
  case: (pselect (K x))=> hx; first exact: hB hx.
  by rewrite (hKoff x hx) (real_seminorm_zero GV.1) ltW.
have hopen U : @open T U -> measure_measurable Leb U.
  by move=> h; exact: (@euclidean_distribution_measure_borel R m U (open_borel_set h)).
have hMeas := @norm_class_zero_total_measurable R X V NX NV GX GV Leb hLeb hopen f hCont.
split=> //.
exists r,L,M; repeat split=> //; exact: ltW.
Qed.
End SmoothFieldApproximation.
