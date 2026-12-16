(** Menne (2012), Lemma 7.8, p. 42.
    Convolution of the contracted adjoint produces a test in the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormRegularity
  EuclideanOwnNormCompleteness EuclideanOwnNormSeparable
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData SmoothCompactSet
  MeasureUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  RealSubsetIntegralGraph RestrictedIntegralIdentity SummableSubsetRestriction
  LocallyIntegrableVectorFieldUP SmoothingConvolutionUP
  CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness EllipticSystemForms.
From Menne2012 Require Import AdjointContraction AdjointSmoothingBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContractionLocalIntegrability.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation TV := (real_norm_metric_space GV).
Lemma menne_adjoint_lone_locally_integrable (u : X -> V) (b : R) :
  is_measure_measurable_function Leb (partial_function_total (u : X -> TV)) ->
  Int (fun x => NV (u x)) b ->
  is_locally_integrable_vector_field GX GV Leb u.
Proof.
move=> hu hb; constructor=> // K.
pose E := (smooth_compact_carrier K : set T).
have hE := @euclidean_smooth_compact_lebesgue_measurable R m setT K.
have [c hc] := @summable_measurable_zero_extension R X Leb hLeb E
  (real_total_integrand (fun x => NV (u x))) hE (ex_intro _ b hb).
exists c.
apply: (measure_integral_graph_equivalent _ hc).
apply: real_subset_total_graph.
- by move=> x hx; case: pselect.
by move=> x hx; case: pselect.
Qed.

Variables (a : X) (s : R) (u : X -> V).
Local Notation pull := (@menne_adjoint_contraction_source R m a s).
Local Notation uc := (fun x => u (pull x)).

Lemma menne_adjoint_contraction_locally_integrable (b : R) :
  0 < s ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TV)) ->
  Int (fun x => NV (u x)) b ->
  is_locally_integrable_vector_field GX GV Leb uc.
Proof.
move=> hs hu hb.
have hMeas := @menne_adjoint_contraction_measurable R m a s [the topologicalType of TV] u hs hu.
have hInt := @menne_adjoint_contraction_integral R m a s (fun x => NV (u x)) b hs hb.
exact: (menne_adjoint_lone_locally_integrable hMeas hInt).
Qed.

End ContractionLocalIntegrability.

Section ContractionSmoothing.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation TY := (real_norm_metric_space GY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (a : X) (s r eps : R).
Variable u : X -> Y.
Local Notation U := ([set x : X | NX (x-a) < r]).
Local Notation uc := (@menne_adjoint_contracted_field R m k a s u).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem menne_7_8_smoothed_contraction_exists (w : X -> R) (b : R) :
  0 < s -> s*r + eps < r ->
  (forall x, r < NX (x-a) -> u x = 0) ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TY)) ->
  Int (fun x => NY (u x)) b ->
  norm_class_all_orders GX GS setT w ->
  (forall x, eps < NX x -> w x = 0) ->
  exists theta : X -> Y,
    is_smoothing_convolution GY w uc theta /\ is_elliptic_system_test U theta.
Proof.
move=> hs hRad hUoff hu hb hSmooth hWoff.
have hField := @menne_adjoint_contraction_locally_integrable R m Y NY GY a s u b hs hu hb.
have hYComplete := @euclidean_own_norm_complete R k.
have hYSep := @euclidean_own_norm_separable R k.
have [theta hConv] := @compact_smooth_convolution_exists R m Y NY GY hYComplete hYSep
  uc hField w hSmooth eps hWoff.
have hThetaSmooth := @compact_smooth_convolution_smooth R m Y NY GY hYComplete hYSep
  uc hField w eps theta hSmooth hWoff hConv.
exists theta; split=> //.
apply: (@menne_7_8_smoothing_is_test R m k a (s*r) r eps w uc theta)
  => // z hz.
apply: (@menne_7_8_contracted_field_support R m k a s r u hs hUoff).
by rewrite ltNge; apply/negP=> h; apply: hz.
Qed.
End ContractionSmoothing.
