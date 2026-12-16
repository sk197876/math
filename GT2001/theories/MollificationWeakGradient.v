(** Gilbarg and Trudinger (2001), Lemma 7.3, p. 150.
    Identify the gradient of the whole-space regularisation
    with convolution of the weak derivatives where the kernel
    is supported inside the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormClassOneUP NormDifferentialUP NormDifferentialLocal
  EuclideanLebesgueDimensions FiniteCoordinates Hom
  SmoothingKernelSealed SmoothingDilationSealed
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative LocalMollification SobolevTraceGradientApproximation
  MollificationFirstPartial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MollificationWeakGradient.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Local Notation e := (@coordinate_basis R n).
Variable U : set (real_norm_metric_space GX).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX U x.
Variables (h : R) (u g : X -> R) (w : 'I_n -> X -> R) (D : X -> Hom X R^o).
Local Notation V := (@gt_7_3_interior_domain R n U h).
Local Notation convolution f x value := (is_measure_subset_integral Leb (U : set T)
  (real_total_integrand (fun y : T => f y*psi h (x-y))) value%:E).

Theorem gt_7_3_mollification_weak_gradient :
  0 < h -> is_norm_class_one_field NX NS setT g D ->
  (forall x, convolution u x (g x)) ->
  (forall j, @has_weak_derivative R n U interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  forall x, V x -> forall j, convolution (w j) x (D x (e j)).
Proof.
move=> h0 smooth regularisation weak x Vx j.
have [f [p [_ data]]] := @gt_7_3_mollification R n U interior_U h 1%N
  (gt_one_coordinate_multiindex j) u (w j) h0 (weak j).
have agree y : V y -> g y=f y.
  move=> Vy; exact: EFin_inj (measure_integral_unique (regularisation y) (data y Vy).1).
have direct := @norm_class_one_differential R X R^o NX NS setT g D smooth x I.
have local_domain y : V y -> norm_domain_interior NX V y.
  move=> [a [ha included]].
  exists (a-h); split; first by rewrite subr_gt0.
  move=> z hz; exists (a-NX z); split; first by rewrite ltrBrDl addrC -ltrBrDl.
  move=> b hb; apply: included.
  have identity : b-y = (b-(y+z))+z by rewrite opprD -addrA subrK.
  rewrite identity; apply: le_trans (inner_norm_triangle IP _ _) _.
  by rewrite -lerBrDr.
have restricted := @norm_differential_restrict R X R^o NX NS setT V g x (D x)
  (fun _ _ => I) (local_domain x Vx) direct.
have derived := @norm_differential_domain_agreement R X R^o NX NS GX V g f x (D x) agree restricted.
have [_ [integral partial]] := data x Vx.
have value := @gt_7_3_first_partial_differential R n V f j x (p x) (D x) derived partial.
by rewrite value.
Qed.

End MollificationWeakGradient.
