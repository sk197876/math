(** Menne (2010), proof of Theorem 2.5(2), p. 376.
    Apply Federer 3.1.7 on the measurable coincidence set.
    The common approximate differential there transfers to each
    of the two domains and is unique by Federer 3.1.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes LipschitzUP LipschitzBasic KirszbraunTheorem
  MetricProductBackground NormMetricScaleContinuity ContinuousEqualizerClosed
  TopologicalBorel MeasureUP MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP ApproximateDifferential ApproximateDifferentialExtension
  ApproximateDifferentialUP ApproximateDifferentialUniqueness
  LipschitzRestrictionDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoincidentSheetDifferentials.
Variables (R : realType) (n m : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n.+1)].
Local Notation Y := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R n.+1).
Variables (A B : set X) (f g : X -> Y).
Local Notation E := [set x : X | A x /\ B x /\ f x = g x].

Theorem menne_coincident_sheet_differentials :
  measure_measurable mu A -> measure_measurable mu B ->
  is_metric_lipschitz A f -> is_metric_lipschitz B g ->
  measure_almost_everywhere_on mu E
    [set a | forall L M : Hom (R_n R n.+1) (R_n R m),
      has_approximate_differential NY A f a L ->
      has_approximate_differential NY B g a M -> L = M].
Proof.
move=> measurable_A measurable_B lip_f lip_g.
have [F [lip_F [agreement_f _]]] := federer_2_10_43 lip_f.
have [G [lip_G [agreement_g _]]] := federer_2_10_43 lip_g.
have continuous_global (h : X -> Y) : is_metric_lipschitz setT h -> continuous h.
  move=> [K [_ [nonnegative_K bound_h]]].
  by apply: (metric_fixed_lipschitz_continuous nonnegative_K)=> x y;
    exact: (bound_h x y I I).
have closed_E : closed [set x : X | F x = G x].
  refine (@continuous_equalizer_closed X Y F G (@metric_hausdorff R Y)
    (@continuous_global F lip_F) (@continuous_global G lip_G)).
have eq_E : E = A `&` B `&` [set x | F x = G x].
  apply/seteqP; split=> x /=.
  - by move=> [hx [hy he]]; split; [split | rewrite agreement_f // agreement_g].
  - by move=> [[hx hy] he]; split=> //; split=> //;
      rewrite -agreement_f // -agreement_g.
have hmu := euclidean_lebesgue_is_measure R n.+1.
have measurable_E : measure_measurable mu E.
  rewrite eq_E; apply: (@measure_measurable_intersection R X mu hmu).
  - exact: (@measure_measurable_intersection R X mu hmu A B
      measurable_A measurable_B).
  - exact: (@euclidean_borel_measurable R n.+1 _ (closed_borel_set closed_E)).
have sub_A : E `<=` A by move=> x [hx _].
have sub_B : E `<=` B by move=> x [_ [hx _]].
have lip_E : is_metric_lipschitz E f.
  have [K [positive_K bound_f]] := lip_f.
  exists K; split=> //; exact: (metric_lipschitz_bound_restrict sub_A bound_f).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono hmu _
  ((measure_almost_everywhere_on_implication _ _ _).1
    (federer_3_1_7 measurable_E lip_E))).
move=> a good ha L M diff_L diff_M.
have [N [diff_N _]] := good ha.
have diff_E := (approximate_differential_graph hNY E f a N).1 diff_N.
have diff_A := approximate_differential_enlarge_domain sub_A
  (fun _ _ => erefl) diff_E.
have diff_B := approximate_differential_enlarge_domain sub_B
  (fun x (hx : E x) => hx.2.2) diff_E.
by rewrite (approximate_differential_unique hNY diff_L diff_A)
  (approximate_differential_unique hNY diff_M diff_B).
Qed.

End CoincidentSheetDifferentials.
