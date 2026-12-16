(** Menne (2012), proof of Lemma 6.1. Smooth the scalar function
    and the nonnegative majorant of its weak gradient. On the
    interior domain the smoothed majorant bounds the ordinary
    differential and has the original L1 bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormRegularity NormClassOneUP NormDifferentialUP
  SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationSmooth SmoothingDilationNonzeroRadius CompactScalarKernelBound
  RealMetricBackground Hom MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureNonnegativeIntegral MeasureIntegralUniqueness MeasureIntegralComparison
  RealTotalCharacteristicBounds TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarPairing
  SummableRealFunctionUP SummableRealArithmetic.
From GT2001 Require Import MollificationDomainLone MollificationWeakGradient WeakDerivative
  SobolevTraceGradientApproximation LocalMollification.
From Menne2012 Require Import InterpolationSmoothedGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakRegularisation.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation hPhi := (@SmoothingKernel.laws R m).
Local Notation hPsi := (@SmoothingDilation.laws R m phi).
Variables (U : set (real_norm_metric_space GX)) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX U x.
Local Notation V h := (@gt_7_3_interior_domain R m U h).
Local Notation W x := ([ffun j : 'I_m => w j x] : X).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb (U : set T)).
Local Notation L mu := (total_scalar_lp mu (1:R)%:E).
Local Notation N mu := (finite_total_scalar_lp_norm mu (1:R)%:E).

Theorem menne_6_1_lone_weak_regularisation_with_integral :
  measure_measurable Leb (U : set T) -> L mu u -> L mu f ->
  (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m U interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  exists (g F : R -> X -> R),
    (forall h, 0 < h -> norm_class_all_orders GX GS setT (g h) /\
      norm_class_all_orders GX GS setT (F h) /\ L Leb (F h) /\ N Leb (F h) <= N mu f /\
      (forall x, is_measure_subset_integral Leb (U : set T)
        (real_total_integrand (fun y : T => f y*psi h (x-y))) (F h x)%:E) /\
      (exists M, forall x, 0 <= F h x <= M) /\
      exists D : X -> Hom X R^o, is_norm_class_one_field NX abs setT (g h) D /\
        forall x, V h x -> forall z, `|D x z| <= F h x*NX z) /\
    forall e, 0 < e -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      L mu (g h) /\ N mu (fun x => g h x-u x) < e.
Proof.
move=> measured_U Lu Lf f0 majorant weak.
have [g [g_data convergence]] := @gt_7_2_domain_mollification_lone_converges R m phi psi hPhi hPsi
  (U : set T) u measured_U Lu.
have [F [F_data _]] := @gt_7_2_domain_mollification_lone_converges R m phi psi hPhi hPsi
  (U : set T) f measured_U Lf.
exists g,F; split; last exact convergence.
move=> h h0.
have [g_smooth [_ [_ g_int]]] := g_data h h0.
have [F_smooth [LF [F_norm F_int]]] := F_data h h0.
split=> //; split=> //; split=> //; split=> //; split=> //.
have kernel0 := @smoothing_dilation_nonnegative R m phi hPhi psi hPsi h h0.
split.
- have smooth := @smoothing_dilation_smooth R m phi hPhi psi hPsi h h0.
  have support := @smoothing_dilation_zero_beyond_radius R m phi psi hPhi hPsi h h0.
  have [C [C0 cap]] := @compact_scalar_kernel_bound_exists R m (psi h) h
    (norm_class_continuous (smooth 0%N)) support.
  have J := @total_scalar_lone_absolute_integral R T mu measure_mu f Lf.
  have equal : (fun x : T => `|f x|) = f by apply: funext=> x; rewrite ger0_norm.
  rewrite equal in J.
  have J_C := @real_total_integral_scale R T mu measure_mu _ _ C J.
  exists (C*N mu f)=> x.
  have integral := (@restricted_integral_zero_extension_iff R T Leb measure_Leb (U : set T) _ _ measured_U).2 (F_int x).
  have pos := @real_total_nonnegative_almost R T mu measure_mu (fun y => f y*psi h (x-y))
    (fun y => mulr_ge0 (f0 y) (kernel0 (x-y))).
  have [I positive] := @nonnegative_measurable_function_integral R T mu measure_mu _ integral.1 pos.
  rewrite (measure_integral_unique I integral) lee_fin in positive.
  apply/andP; split=> //; rewrite -lee_fin.
  apply: (@measure_integral_monotone R T mu measure_mu _ _ _ _ integral J_C).
  apply: (@real_total_pointwise_order_almost R T mu measure_mu)=> y.
  rewrite mulrC; apply: (@ler_wpM2r R _ (f0 y)).
  exact: le_trans (ler_norm _) (cap (x-y)).
have [D derivative] := (@norm_class_firstP R X R^o NX abs GX GS setT (g h)).1 (g_smooth 1%N).
exists D; split=> // x Vx z.
have coordinate := @gt_7_3_mollification_weak_gradient R m U interior_U h u (g h) w D
  h0 derivative g_int weak x Vx.
exact: (@menne_6_1_smoothed_gradient_bound R m (U : set T) (fun y => psi h (x-y)) f w
  (D x) (F h x) measured_U (fun y _ => kernel0 (x-y)) majorant (F_int x) coordinate z).
Qed.

Theorem menne_6_1_lone_weak_regularisation :
  measure_measurable Leb (U : set T) -> L mu u -> L mu f ->
  (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m U interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  exists (g F : R -> X -> R),
    (forall h, 0 < h -> norm_class_all_orders GX GS setT (g h) /\
      norm_class_all_orders GX GS setT (F h) /\ L Leb (F h) /\ N Leb (F h) <= N mu f /\
      (exists M, forall x, 0 <= F h x <= M) /\
      exists D : X -> Hom X R^o, is_norm_class_one_field NX abs setT (g h) D /\
        forall x, V h x -> forall z, `|D x z| <= F h x*NX z) /\
    forall e, 0 < e -> exists delta, 0 < delta /\ forall h, 0 < h -> h < delta ->
      L mu (g h) /\ N mu (fun x => g h x-u x) < e.
Proof.
move=> measured_U Lu Lf f0 majorant weak.
have [g [F [regularisation convergence]]] :=
  menne_6_1_lone_weak_regularisation_with_integral measured_U Lu Lf f0 majorant weak.
exists g,F; split; last exact: convergence.
move=> h h0.
have [gs [Fs [FL [Fn [_ tail]]]]] := regularisation h h0.
by split=> //; split=> //; split=> //; split.
Qed.

End InterpolationWeakRegularisation.
