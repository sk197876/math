(** Grafakos (2014), Definition 2.2.8 and Proposition 2.2.11(1).
    Integration of the bounded Fourier kernels against summable fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormClassOneUP NormClassZeroTopology GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  RealMetricBackground ScalarNormExtendedEmbedding
  RealTotalMeasurabilityProjection MeasurableRealEmbedding MeasurableFunctionUP
  MeasurableGraphEquivalence TotalScalarMeasurability ContinuousDerivativeMeasurable
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness VectorDaniellPairingMeasurability
  SummableRealFunctionUP SummableRealArithmetic RealIntegralFunctional RealIntegralFunctionalUP
  TotalScalarLpUP TotalScalarPairingValue CircularTrigonometryUP CircularTrigonometrySealed
  RealTrigonometryUP.
From Grafakos2014 Require Import FourierPhase FourierDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierSummability.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation cos := (@grafakos_fourier_cos R m).
Local Notation sin := (@grafakos_fourier_sin R m).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation IntAbs f a := (Int (fun x => `|f x|) a).
Local Notation pair := (@total_scalar_pairing R X mu).

Local Lemma phase_continuous (g : X -> R^o) :
  norm_class_zero NX NS setT g ->
  continuous (g : T -> real_line_metric R).
Proof.
move=> hg x.
have h1 := @euclidean_distribution_inner_to_norm R m x.
have h2 := @norm_class_zero_continuous_at R X R^o NX NS GX GS setT g x hg Logic.I.
have h3 := @scalar_norm_real_identity_continuous R (g x).
exact: (continuous_comp h1 (continuous_comp h2 h3)).
Qed.

Local Lemma bounded_kernel_integral (g f : X -> R^o) a :
  continuous (g : T -> real_line_metric R) ->
  (forall x, `|g x| <= 1) ->
  summable_real_functions mu f -> IntAbs f a ->
  Int (fun x => g x * f x) (pair g f) /\ `|pair g f| <= a.
Proof.
move=> hg hBound [b hb] ha.
have hGreal := @continuous_map_measure_measurable R T (real_line_metric R) mu g hm
  (@euclidean_lebesgue_borel_regular R m) hg.
have hFreal := @real_total_measurability_projection R X mu hm f hb.1.
have hMultiply : continuous (fun p : real_line_metric R * real_line_metric R =>
  (p.1 * p.2 : real_line_metric R)).
  move=> p; apply: cvgM; [exact: cvg_fst|exact: cvg_snd].
have hMeas := @total_scalar_continuous_binary_operation R X mu hm g f
  _ hMultiply
  (real_total_scalar_measurable hm hGreal) (real_total_scalar_measurable hm hFreal).
have hE := @measurable_total_real_embedding R X mu hm (fun x => g x * f x)
  (total_scalar_real_measurable hm hMeas).
have hM : is_measure_measurable_function mu (real_total_integrand (fun x => g x * f x)).
  apply: (@measurable_function_graph_equivalent R X _ mu _ _ _ hE)=> x z.
  by rewrite real_total_integrand_graph.
have hDom x : `|g x * f x| <= `|f x|.
  rewrite normrM -{2}(mul1r `|f x|).
  exact: (@ler_wpM2r R _ (normr_ge0 (f x)) _ _ (hBound x)).
have [c [hc hBc]] := @real_total_dominated_integral R X mu hm _ _ a hM ha hDom.
by rewrite (total_scalar_pairing_value_of_integral hc).
Qed.

Theorem grafakos_fourier_lone_integrable (f : X -> R^o) a :
  summable_real_functions mu f ->
  IntAbs f a ->
  forall xi,
    let z := @grafakos_fourier_real_function R m f xi in
    Int (fun x => cos xi x * f x) z.1 /\
    Int (fun x => sin xi x * f x) (-z.2) /\
    `|z.1| <= a /\ `|z.2| <= a.
Proof.
move=> hf ha xi.
pose hTrig := circular_trig_basic (@CircularTrigonometry.laws R).
have [hc hBc] := @bounded_kernel_integral (cos xi) f a
  (phase_continuous (norm_class_one_zero (@grafakos_fourier_cos_class_one R m xi)))
  (fun x => real_cosine_bound hTrig (grafakos_fourier_angle xi x)) hf ha.
have [hs hBs] := @bounded_kernel_integral (sin xi) f a
  (phase_continuous (norm_class_one_zero (@grafakos_fourier_sin_class_one R m xi)))
  (fun x => real_sine_bound hTrig (grafakos_fourier_angle xi x)) hf ha.
rewrite /grafakos_fourier_real_function /= opprK normrN.
exact: (conj hc (conj hs (conj hBc hBs))).
Qed.

Theorem grafakos_2_2_11_lone_bound (f : X -> R^o) a :
  summable_real_functions mu f -> IntAbs f a ->
  forall xi,
    let z := @grafakos_fourier_real_function R m f xi in
    Num.sqrt (z.1^+2 + z.2^+2) <= a.
Proof.
move=> hf ha xi.
pose z := @grafakos_fourier_real_function R m f xi.
pose r := Num.sqrt (z.1^+2 + z.2^+2).
have [hCos [hSin [hBc _]]] := grafakos_fourier_lone_integrable hf ha xi.
have ha0 := le_trans (normr_ge0 z.1) hBc.
have hSquare : r^+2 = z.1^+2 + z.2^+2.
  by rewrite /r sqr_sqrtr // addr_ge0 ?sqr_ge0.
change (r <= a).
case: (eqVneq r 0)=> [->//|hr].
have hr0 : 0 < r by rewrite lt_neqAle eq_sym hr sqrtr_ge0.
pose u := z.1/r.
pose v := z.2/r.
have hUnit : u^+2 + v^+2 = 1.
  rewrite /u /v !exprMn -mulrDl -hSquare -exprMn divff ?gt_eqF //.
  by rewrite expr1n.
pose g x := u * cos xi x - v * sin xi x.
have hCC := phase_continuous (norm_class_one_zero (@grafakos_fourier_cos_class_one R m xi)).
have hCS := phase_continuous (norm_class_one_zero (@grafakos_fourier_sin_class_one R m xi)).
have hG : continuous (g : T -> real_line_metric R).
  move=> x; change ((fun y : T => (g y : R^o)) @ x --> (g x : R^o)).
  apply: (@continuousB R R^o T (fun y => u * cos xi y) (fun y => v * sin xi y) x).
  - apply: (@continuousM R T (fun _ => u) (cos xi) x); first exact: cst_continuous.
    exact: hCC x.
  - apply: (@continuousM R T (fun _ => v) (sin xi) x); first exact: cst_continuous.
    exact: hCS x.
have hG1 x : `|g x| <= 1.
  have hC := circular_trig_unit (@CircularTrigonometry.laws R) (grafakos_fourier_angle xi x).
  change ((cos xi x)^+2 + (sin xi x)^+2 = 1) in hC.
  have hId : (g x)^+2 + (u * sin xi x + v * cos xi x)^+2 =
      (u^+2 + v^+2) * ((cos xi x)^+2 + (sin xi x)^+2).
    by rewrite /g; ring.
  rewrite hUnit hC mulr1 in hId.
  rewrite -(ler_sqr (normr_ge0 _) ler01) -normrX ger0_norm ?sqr_ge0 // expr1n -hId lerDl.
  exact: sqr_ge0.
have [hI hBound] := @bounded_kernel_integral g f a hG hG1 hf ha.
have hCSum := @real_total_integral_add R X mu hm _ _ _ _
  (@real_total_integral_scale R X mu hm _ _ u hCos)
  (@real_total_integral_scale R X mu hm _ _ (- v) hSin).
have hEq : (fun x => u * (cos xi x * f x) + - v * (sin xi x * f x)) =
    (fun x => g x * f x).
  by apply: funext=> x; rewrite /g; ring.
rewrite hEq in hCSum.
have hPair := EFin_inj (measure_integral_unique hI hCSum).
have hR : u * z.1 + - v * - z.2 = r.
  have he : u * z.1 + - v * - z.2 = (z.1^+2 + z.2^+2) / r.
    by rewrite /u /v; ring.
  by rewrite he -hSquare expr2 -mulrA divff ?gt_eqF // mulr1.
rewrite hPair hR (ger0_norm (ltW hr0)) in hBound.
exact hBound.
Qed.
End FourierSummability.
