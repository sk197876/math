(** Federer (1969), 4.5.9, p. 488. Choose a sequence of positive
    smoothing radii tending to zero, with the actual smooth densities
    for the corresponding regularised currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormRegularity
  NormLocalLipschitzScalarProduct RealMetricBackground ScalarSignBorel
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  LipschitzUP MetricLocalLipschitzContinuity CurrentSpaces
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation RadonBorelRegularity
  ContinuousRealIntegrandMeasurable
  MeasurableFunctionUP SummableRealFunctionUP NormalTopCoefficient
  SubgraphCurrentStatement SubgraphSmoothingFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [subgraph_smoothing_scale]: the positive radii that
    run to zero in the regularisation of Federer 4.5.9, p. 488.
    A concrete choice for the sequence proof. *)
Definition subgraph_smoothing_scale (R : realType) (i : nat) : R :=
  (i.+2%:R)^-1.

(** Source for [subgraph_smoothing_scale_positive]: the scales used
    in Federer 4.5.9, p. 488, are strictly positive. *)
Lemma subgraph_smoothing_scale_positive (R : realType) i :
  0 < @subgraph_smoothing_scale R i.
Proof. by rewrite /subgraph_smoothing_scale invr_gt0 ltr0n. Qed.

(** Source for [subgraph_smoothing_scale_unit_bound]: the scales can
    be taken uniformly below one in the compact local estimate for
    Federer 4.5.9, p. 488. *)
Lemma subgraph_smoothing_scale_unit_bound (R : realType) i :
  @subgraph_smoothing_scale R i < 1.
Proof.
have hi : (0 : R) < i.+2%:R by rewrite ltr0n.
rewrite /subgraph_smoothing_scale (invf_lt1 hi).
by change ((1%:R : R) < i.+2%:R); rewrite ltr_nat.
Qed.

(** Source for [subgraph_smoothing_scale_limit]: the chosen scales
    satisfy the positive-side convergence used in Federer 4.5.9, p. 488,
    by the Archimedean property. *)
Lemma subgraph_smoothing_scale_limit (R : realType) (r : R) : 0 < r ->
  exists N : nat, forall i, (N <= i)%N -> @subgraph_smoothing_scale R i < r.
Proof.
move=> hr.
have hr0 : 0 <= r^-1 by rewrite invr_ge0 ltW.
exists (Num.bound (r^-1)); move=> i hi.
have h : r^-1 < i.+2%:R.
  apply: lt_le_trans (archi_boundP hr0) _.
  by rewrite ler_nat; exact: leq_trans hi (leq_trans (leqnSn _) (leqnSn _)).
by rewrite /subgraph_smoothing_scale invf_plt ?posrE ?ltr0n.
Qed.

Section SubgraphSmoothingSequence.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).
Local Notation res := (@subgraph_current_restriction R h2 n).

(** Source for [subgraph_smoothing_sequence_exists]: choose the
    smooth scalar densities of the regularisation in Federer 4.5.9,
    p. 488. Their ordinary local Lipschitzness lets us use the graph
    variation estimates of pp. 486–487 along the same sequence. *)
Lemma subgraph_smoothing_sequence_exists (f : Z -> R) (T : C) :
  res T f -> exists u : nat -> Z -> R, forall i,
  [ /\ res (smooth T (e i)) (u i),
    @is_locally_metric_lipschitz R EZ (real_norm_metric_space hNA) setT (u i) &
    is_measure_measurable_function Leb (real_total_integrand (u i))].
Proof.
move=> hRes.
have hU i := @subgraph_smoothing_function_exists R h2 n T f (e i)
  (@subgraph_smoothing_scale_positive R i) hRes.
exists (fun i => proj1_sig (cid (hU i))) => i.
have [hSmooth hTest _] := proj2_sig (cid (hU i)).
pose ui := proj1_sig (cid (hU i)).
have hL := @norm_class_one_locally_metric_lipschitz R Z R^o NZ
  (fun t : R^o => `|t|) hNZ hNA setT ui
  ((norm_class_firstP hNZ hNA setT ui).1 (hSmooth 1%N)).
split => //.
have hC := metric_local_lipschitz_continuous_whole hL.
have hReal : continuous (ui : EZ -> real_line_metric R).
  move=> x; exact: (continuous_comp (hC x)
    (@scalar_norm_real_identity_continuous R (ui x))).
have hm := euclidean_lebesgue_is_measure R n.
have hR := euclidean_radon_norm_presentation hm
  (@euclidean_lebesgue_radon R n).
exact: (@continuous_real_integrand_measurable R EZ Leb ui hm
  (@radon_borel_regular R EZ Leb hm hR) hReal).
Qed.

End SubgraphSmoothingSequence.
