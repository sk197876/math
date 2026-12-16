(** Menne (2012), proof of Lemma 6.1 for 1 < zeta < m.
    The same smooth majorant of the weak derivative also obeys
    the L^zeta convolution contraction. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormRegularity NormClassOneUP NormDifferentialUP
  SmoothingKernelSealed SmoothingDilationSealed SmoothingConvolutionUP
  RealMetricBackground Hom MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff RealSubsetIntegralGraph
  ScalarVectorIntegralIdentification SummableRealFunctionUP.
From GT2001 Require Import MollificationLpConvergence MollificationLpRestriction WeakDerivative
  SobolevTraceGradientApproximation LocalMollification.
From Menne2012 Require Import InterpolationWeakRegularisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakLpRegularisation.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation hPhi := (@SmoothingKernel.laws R m).
Local Notation hPsi := (@SmoothingDilation.laws R m phi).
Variables (U : set (real_norm_metric_space GX)) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX U x.
Local Notation V h := (@gt_7_3_interior_domain R m U h).
Local Notation W x := ([ffun j : 'I_m => w j x] : X).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation L mu p := (total_scalar_lp mu p%:E).
Local Notation N mu p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation int f := (real_total_integrand f).

Theorem menne_6_1_lp_weak_regularisation (p : R) :
  1 < p -> measure_measurable Leb (U : set T) -> L mu 1 u -> L mu 1 f -> L mu p f ->
  (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m U interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  exists (g F : R -> X -> R),
    (forall h, 0 < h -> norm_class_all_orders GX GS setT (g h) /\
      norm_class_all_orders GX GS setT (F h) /\ L Leb 1 (F h) /\ L Leb p (F h) /\
      N Leb p (F h) <= N mu p f /\
      (exists M, forall x, 0 <= F h x <= M) /\
      exists D : X -> Hom X R^o, is_norm_class_one_field NX abs setT (g h) D /\
        forall x, V h x -> forall z, `|D x z| <= F h x*NX z) /\
    forall e, 0 < e -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      L mu 1 (g h) /\ N mu 1 (fun x => g h x-u x) < e.
Proof.
move=> p1 measured_U Lu Lf Lp f0 majorant weak.
have [g [F [regularisation convergence]]] :=
  @menne_6_1_lone_weak_regularisation_with_integral R m U u f w interior_U measured_U Lu Lf f0 majorant weak.
pose zero := total_scalar_cutoff (U : set T) f.
have [zero_lp zero_norm] := @gt_7_2_zero_extension_lp_isometry R T Leb LM p (ltW p1) (U : set T) measured_U f Lp.
have [b b_data] := @gt_7_13_smoothing_family_lp R m phi psi hPhi hPsi p p1 zero zero_lp.
exists g,F; split; last exact: convergence.
move=> h h0.
have [g_smooth [F_smooth [F1 [_ [F_value [F_bounds F_gradient]]]]]] := regularisation h h0.
have [convolution [b_lp b_norm]] := b_data h h0.
have equal : F h = b h.
  apply: funext=> x.
  have integral := @scalar_vector_integral_identification R T Leb _ _ (convolution x).
  have local : is_measure_subset_integral Leb (U : set T)
      (int (fun y : T => f y*psi h (x-y))) (b h x)%:E.
    apply: (@real_subset_integral_total R T Leb (U : set T) (fun y : T => f y*psi h (x-y))
      (fun y : T => psi h (x-y)*zero y) (b h x)%:E _ _).2 integral.
    - by move=> y Uy; rewrite /zero (total_scalar_cutoff_on _ Uy) mulrC.
    by move=> y Uy; rewrite /zero (total_scalar_cutoff_off _ Uy) mulr0.
  exact: EFin_inj (measure_integral_unique (F_value x) local).
have Fp : L Leb p (F h) by rewrite equal.
have F_norm : N Leb p (F h) <= N mu p f.
  by rewrite equal -zero_norm.
by split=> //; split=> //; split=> //; split=> //; split=> //; split.
Qed.

End InterpolationWeakLpRegularisation.
