(** Gilbarg and Trudinger (2001), §7.5 and (7.44).
    Control of the gradient lengths under componentwise Lp approximation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueHaar
  InnerNorm InnerNormedTopology InnerMetric InnerNormDifferential HilbertFormCompactness
  RealNormUP NormMetric NormMetricContinuity EuclideanDistributionMeasureContext
  ScalarNormExtendedEmbedding RealMetricBackground BorelFunctionBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableEuclideanCoordinates MeasurableFunctionUP
  MeasurablePostcomposition MeasurableGraphEquivalence TotalScalarMeasurability
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarLpNormLaws FunctionLatticeSeminormUP LinfinitySequenceEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientLength.
Variables (R : realType) (X : choiceType) (n : nat).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation Y := (R_n R n).
Local Notation hY := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hY).
Local Notation len := (inner_norm hY).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation hL := (@finite_total_scalar_lp_norm_laws R X mu hm p%:E).
Local Notation Meas f := (@is_measure_measurable_function R X
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu
  (total_scalar_function f)).

Local Lemma gradient_length_measurable (f : X -> Y) :
  (forall i : 'I_n, Meas (fun x => f x i)) -> Meas (fun x => len (f x)).
Proof.
move=> hf.
pose F := partial_function_total (f : X -> T).
have hDom : measure_almost_everywhere mu (partial_function_domain F).
  by rewrite /F partial_function_total_domain; exact: measure_almost_everywhere_true hm.
have hF := (@measurable_euclidean_coordinate_criterion R X n mu F hm hDom).2.
have hCoord i : is_measure_measurable_function mu
    (partial_function_postcompose F (fun y : T => (y i : real_line_metric R))).
  have h := @total_scalar_real_measurable R X mu hm (fun x => f x i) (hf i).
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  change ((f x i = z) <-> exists y : T, f x = y /\ y i = z).
  split; first by move=> hz; exists (f x : T).
  by move=> [y [<- hz]].
have hLen : continuous (fun y : T => (len y : real_line_metric R)).
  move=> y.
  have h1 := @euclidean_distribution_inner_to_norm R n y.
  have h2 := @real_norm_metric_norm_continuous R Y len (inner_norm_real_norm hY) y.
  exact: (continuous_comp h1 h2).
apply: (@real_total_scalar_measurable R X mu hm).
have h := measurable_function_borel_postcomposition hm (hF hCoord)
  (continuous_borel_function hLen).
apply: (measurable_function_graph_equivalent _ h)=> x z.
change ((exists y : T, f x = y /\ len y = z) <-> len (f x) = z).
split; first by move=> [y [<- hz]].
by move=> hz; exists (f x : T).
Qed.

Local Lemma coordinate_absolute_sum_lp (g : 'I_n -> X -> R) :
  (forall i, L (g i)) ->
  L (fun x => \sum_i `|g i x|) /\ N (fun x => \sum_i `|g i x|) <= \sum_i N (g i).
Proof.
move=> hg.
have hpE : (1 <= p%:E)%E by rewrite lee_fin.
have hAbs i : L (fun x => `|g i x|) := @total_scalar_lp_absolute R X mu hm p%:E _ (hg i).
have hAbsE i : N (fun x => `|g i x|) = N (g i).
  have hLe := @finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ (hAbs i) (hg i).
  have hGe := @finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ (hg i) (hAbs i).
  have hE x : `|(`|g i x|)| = `|g i x|.
    by rewrite (ger0_norm (normr_ge0 (g i x))).
  apply/eqP; rewrite eq_le; apply/andP; split.
  - by apply: hLe=> x; rewrite hE.
  by apply: hGe=> x; rewrite hE.
have hList (s : seq 'I_n) :
    L (fun x => \sum_(i <- s) `|g i x|) /\
    N (fun x => \sum_(i <- s) `|g i x|) <= \sum_(i <- s) N (g i).
  elim: s=> [|i s [hs hsB]].
  - have h0 := @total_scalar_lp_zero R X mu hm p%:E hpE.
    have he : (fun x : X => \sum_(j <- [::]) `|g j x|) = (fun _ => 0)
      by apply: funext=> x; rewrite big_nil.
    rewrite he big_nil; split=> //.
    by rewrite /finite_total_scalar_lp_norm
      (@total_scalar_lp_norm_zero R X mu hm p%:E hpE).
  have he : (fun x => \sum_(j <- i :: s) `|g j x|) =
      (fun x => `|g i x| + \sum_(j <- s) `|g j x|).
    by apply: funext=> x; rewrite big_cons.
  rewrite he big_cons; split.
  - exact: (@total_scalar_lp_add R X mu hm p%:E _ _ (hAbs i) hs).
  apply: le_trans (function_seminorm_triangle hL (hAbs i) hs) _.
  by rewrite hAbsE lerD2l.
exact: (hList (index_enum 'I_n)).
Qed.

Lemma gt_sobolev_gradient_length_lp (f : X -> Y) :
  (forall i : 'I_n, L (fun x => f x i)) -> L (fun x => len (f x)).
Proof.
move=> hf.
have [hSum _] := coordinate_absolute_sum_lp hf.
apply: (@total_scalar_lp_domination R X mu hm p%:E _ _ hSum).
  exact: gradient_length_measurable (fun i => (hf i).2.1).
move=> x.
rewrite !ger0_norm ?inner_norm_nonnegative ?sumr_ge0 ?normr_ge0 //.
rewrite -(@inner_norm_topologyE R Y _ hY (f x : T)).
exact: euclidean_norm_coordinate_sum.
Qed.

Theorem gt_sobolev_gradient_length_difference (f g : X -> Y) :
  (forall i : 'I_n, L (fun x => f x i)) ->
  (forall i : 'I_n, L (fun x => g x i)) ->
  N (fun x => len (f x) - len (g x)) <=
  \sum_(i : 'I_n) N (fun x => f x i - g x i).
Proof.
move=> hf hg.
have hDiff i := @total_scalar_lp_subtract R X mu hm p%:E _ _ (hf i) (hg i).
have [hSum hBound] := coordinate_absolute_sum_lp hDiff.
have hLen := @total_scalar_lp_subtract R X mu hm p%:E _ _
  (gt_sobolev_gradient_length_lp hf) (gt_sobolev_gradient_length_lp hg).
apply: le_trans _ hBound.
apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hLen hSum)=> x.
rewrite [leRHS]ger0_norm ?sumr_ge0 ?normr_ge0 //.
apply: le_trans (inner_norm_reverse_triangle hY (f x) (g x)) _.
have h := @euclidean_norm_coordinate_sum R n (f x - g x).
rewrite inner_norm_topologyE in h.
apply: le_trans h _.
by apply: ler_sum=> i _; rewrite !ffunE.
Qed.
End GradientLength.
