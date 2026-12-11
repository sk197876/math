(** Gilbarg and Trudinger (2001), Lemma 7.2, pp. 148–149.
    The Euclidean contraction applies to the actual convolution
    of a Lebesgue-measurable representative. Replacing the input
    by a Borel representative preserves every signed section. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric RealMetricBackground
  LocalUniquenessExample VectorDaniellHypotheses
  BorelFunctionUP BorelFunctionBasic LusinBorelVersion
  EuclideanLebesgueDimensions EuclideanLebesgueHaar
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureLpAlmostEquality
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  PartialFunctionUP PartialFunctionBasic PartialNormPower MeasureLpPowerIntegral
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality
  RealPower SummableRealFunctionUP.
From GT2001 Require Import MollificationLebesgueContraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ActualContraction.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem gt_7_15_euclidean_convolution_lp (p C : R) (phi : E -> M) (f g : T -> M) :
  1 < p -> continuous phi -> (forall z, 0 <= phi z <= C) ->
  Int (fun z : T => phi z) 1 ->
  total_scalar_lp Leb p%:E f -> is_borel_function g ->
  (forall x, Int (fun y : T => phi (x-y)*f y) (g x)) ->
  total_scalar_lp Leb p%:E g /\
  finite_total_scalar_lp_norm Leb p%:E g <= finite_total_scalar_lp_norm Leb p%:E f.
Proof.
move=> hp hPhi hPhiB hPhiI hf hg hConv.
have [D [hD hDense]] := @scalar_norm_separable R.
have [F [hFB hEq]] := @lusin_borel_version_metric R T S Leb hm
  (@euclidean_lebesgue_borel_regular R n) D (total_scalar_function f) 0
  hD hDense hf.2.1 (@euclidean_lebesgue_countably_measurable R n).
have hF := @measure_lp_function_almost_equal R T R^o NS GS Leb hm p
  (total_scalar_function f) (total_scalar_function F)
  ((@total_scalar_lp_finite_equivalence R T Leb hm p f).1 hf) hEq.
have hLF := (@total_scalar_lp_finite_equivalence R T Leb hm p F).2 hF.
have hFEq : measure_almost_everywhere Leb [set x : T | f x=F x].
  apply: (@measure_almost_everywhere_mono R T Leb hm _ _ _ hEq)=> x [z [hfz hFz]].
  exact: eq_trans hfz (esym hFz).
have hB : is_borel_function (fun x : T => (F x : M)).
  exact: borel_function_composition hFB (continuous_borel_function (@scalar_norm_to_line_continuous R)).
pose a := finite_total_scalar_lp_norm Leb p%:E F.
have hN := @finite_total_scalar_lp_norm_exact R T Leb hm p%:E F hLF.
have hI := @measure_power_integral_from_finite_lp_norm R T R^o NS GS Leb hm p a
  (total_scalar_function F) (ltW hp) hF.2.1.1 (esym hN).
have hFI : Int (fun x : T => real_power `|F x| p) (real_power a p).
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> [u [hu hz]]; have e : F x=u := hu; by rewrite e.
  by move=> hz; exists (F x).
have hConvF x : Int (fun y : T => phi (x-y)*F y) (g x).
  apply: (@measure_integral_almost_equal R T Leb hm _ _ _ (hConv x)).
  apply: (@measure_almost_everywhere_mono R T Leb hm _ _ _ hFEq)=> y hy.
  exists (phi (x-y)*f y)%:E; rewrite !real_total_integrand_graph.
  split; first by [].
  have e : f y=F y := hy.
  by rewrite e.
have [hG [_ hGnorm]] := @gt_7_15_euclidean_convolution_contraction R n p (real_power a p) C
  phi F g hp (real_power_nonnegative _ _) hPhi hPhiB hPhiI hB hg hFI hConvF.
split=> //.
have he := @total_scalar_lp_norm_almost_equal R T Leb hm p%:E f F hf hLF hFEq.
by rewrite /finite_total_scalar_lp_norm he.
Qed.
End ActualContraction.
