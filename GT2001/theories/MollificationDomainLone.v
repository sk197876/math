(** Gilbarg and Trudinger (2001), Lemma 7.2, p. 149, for p = 1.
    Regularise the zero extension and identify each value with
    the integral over the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormRegularity EuclideanLebesgueDimensions
  SmoothingKernelUP SmoothingDilationUP SmoothingConvolutionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpAlmostEquality TotalScalarLpFiniteSeminorm
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction
  MeasureSubsetIntegral RealSubsetIntegralGraph SummableRealFunctionUP
  ScalarVectorIntegralIdentification TotalScalarCutoff.
From GT2001 Require Import MollificationLoneRegularisation MollificationLpRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DomainLone.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R n).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation L mu := (total_scalar_lp mu (1:R)%:E).
Local Notation N mu := (finite_total_scalar_lp_norm mu (1:R)%:E).
Variables (phi : X -> R) (psi : R -> X -> R).
Hypotheses (kernel : is_smoothing_kernel phi) (dilation : is_smoothing_dilation phi psi).
Variables (U : set T) (f : X -> R).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation F := (total_scalar_cutoff U f).

Theorem gt_7_2_domain_mollification_lone_converges :
  measure_measurable Leb U -> L mu f ->
  exists g : R -> X -> R,
    (forall h, 0 < h -> norm_class_all_orders (inner_norm_real_norm IP) GS setT (g h) /\
      L Leb (g h) /\ N Leb (g h) <= N mu f /\
      forall x, is_measure_subset_integral Leb U
        (real_total_integrand (fun y : T => f y*psi h (x-y))) (g h x)%:E) /\
    forall epsilon, 0 < epsilon -> exists delta, 0 < delta /\
      forall h, 0 < h -> h < delta ->
        L mu (g h) /\ N mu (fun x => g h x-f x) < epsilon.
Proof.
move=> measured_U Lf.
have [LF NF] := @gt_7_2_zero_extension_lp_isometry R T Leb measure_Leb 1 (lexx 1) U measured_U f Lf.
have regularisation h : exists g : X -> R, 0 < h ->
    is_smoothing_convolution GS (psi h) F g /\
    norm_class_all_orders (inner_norm_real_norm IP) GS setT g /\ L Leb g /\ N Leb g <= N Leb F.
  case: (pselect (0<h))=> h0; last by exists (fun _ => 0); move=> /h0.
  have [g hg] := @gt_7_13_smooth_lone_regularisation R n phi psi kernel dilation F h h0 LF.
  by exists g.
have [g hg] := choice regularisation.
exists g; split.
- move=> h h0; have [convolution [smooth [Lg bound]]] := hg h h0.
  rewrite NF in bound; split=> //; split=> //; split=> // x.
  have integral := @scalar_vector_integral_identification R T Leb _ _ (convolution x).
  apply: (@real_subset_integral_total R T Leb U
    (fun y : T => f y*psi h (x-y)) (fun y : T => psi h (x-y)*F y)
    (g h x)%:E _ _).2 integral.
  + by move=> y Uy; rewrite total_scalar_cutoff_on // mulrC.
  by move=> y Uy; rewrite total_scalar_cutoff_off // mulr0.
move=> epsilon epsilon0.
have [delta [delta0 convergence]] := @gt_7_2_mollification_lone_converges R n phi psi kernel dilation
  F g LF (fun h h0 => (hg h h0).1) epsilon epsilon0.
exists delta; split=> // h h0 hd.
have [Lg close] := convergence h h0 hd.
have [Lgu _] := @gt_7_2_restriction_lp_bound R T Leb measure_Leb 1 (lexx 1) U measured_U (g h) Lg.
split=> //.
pose e x := g h x-F x.
pose d x := g h x-f x.
have Le := @total_scalar_lp_subtract R T Leb measure_Leb (1:R)%:E (g h) F Lg LF.
have [Leu bound] := @gt_7_2_restriction_lp_bound R T Leb measure_Leb 1 (lexx 1) U measured_U e Le.
have Ld := @total_scalar_lp_subtract R T mu measure_mu (1:R)%:E (g h) f Lgu Lf.
have equal : measure_almost_everywhere mu [set x : T | e x=d x].
  apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb measure_Leb U))=> x Ux.
  change (g h x-F x=g h x-f x).
  by rewrite (total_scalar_cutoff_on f Ux).
rewrite /finite_total_scalar_lp_norm -(@total_scalar_lp_norm_almost_equal R T mu measure_mu (1:R)%:E
  e d Leu Ld equal).
exact: le_lt_trans bound close.
Qed.

End DomainLone.
