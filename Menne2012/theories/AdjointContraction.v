(** Menne (2012), Lemma 7.8, p. 42.
    Contract the support before smoothing the adjoint test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm EuclideanLebesgueDimensions EuclideanAdditiveGroup EuclideanLebesgueTranslation EuclideanDilationPushforward
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurePushforward MeasureIntegralUP
  MeasureBijectionCoordinateTransport MeasureScaleIntegral MeasureIntegralGraphEquivalence
  InjectivePushforwardIntegral PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  SummableRealFunctionUP MeasurableFunctionUP MeasurableGraphEquivalence
  PushforwardMeasurabilityTransfer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointContraction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (s : R).

Definition menne_adjoint_contraction_source (x : X) : X := a + s^-1 *: (x-a).

Definition menne_adjoint_contraction_target (x : X) : X := a + s *: (x-a).

Lemma menne_adjoint_contraction_sourceK :
  0 < s -> cancel menne_adjoint_contraction_source menne_adjoint_contraction_target.
Proof.
move=> hs x.
rewrite /menne_adjoint_contraction_target /menne_adjoint_contraction_source.
have he : a+s^-1 *: (x-a)-a = s^-1 *: (x-a) by rewrite (addrC a _) addrK.
by rewrite he scalerA mulfV ?gt_eqF // scale1r addrC subrK.
Qed.

Definition menne_adjoint_contracted_field (u : X -> Y) (x : X) : Y :=
  u (menne_adjoint_contraction_source x).

Definition menne_adjoint_contracted_gradient (Du : X -> H) (x : X) : H :=
  s^-1 *: Du (menne_adjoint_contraction_source x).

Lemma menne_adjoint_contraction_pushforward :
  0 < s ->
  measure_pushforward menne_adjoint_contraction_source Leb = measure_scale (s^+m) Leb.
Proof.
move=> hs.
pose tr0 := @euclidean_translation R m (-a).
pose tr1 := @euclidean_translation R m a.
pose d (x : X) := s^-1 *: x.
have hTr0 := @euclidean_lebesgue_translation_pushforward R m (-a).
have hTr1 := @euclidean_lebesgue_translation_pushforward R m a.
have hD := @euclidean_inverse_dilation_pushforward R m s hs.
have hEq : menne_adjoint_contraction_source = (fun x => tr1 (d (tr0 x))).
  apply: funext=> x.
  change (a+s^-1 *: (x-a) = a+s^-1 *: (-a+x)).
  by rewrite [(-a)+x]addrC.
have hScale : measure_pushforward tr1 (measure_scale (s^+m) Leb) =
    measure_scale (s^+m) (measure_pushforward tr1 Leb).
  by apply: funext=> E.
change (measure_pushforward tr0 Leb = Leb) in hTr0.
change (measure_pushforward tr1 Leb = Leb) in hTr1.
change (measure_pushforward d Leb = measure_scale (s^+m) Leb) in hD.
by rewrite hEq
  -(@measure_pushforward_composition R X X X Leb tr0 (fun x => tr1 (d x)))
  -(@measure_pushforward_composition R X X X (measure_pushforward tr0 Leb) d tr1)
  hTr0 hD hScale hTr1.
Qed.

Lemma menne_adjoint_contraction_measurable (V : topologicalType) (f : X -> V) :
  0 < s ->
  is_measure_measurable_function Leb (partial_function_total f) ->
  is_measure_measurable_function Leb
    (partial_function_total (fun x => f (menne_adjoint_contraction_source x))).
Proof.
move=> hs hf.
have hInj := can_inj (menne_adjoint_contraction_sourceK hs).
have hScale := @measure_scale_measurable_function R X Leb hLeb (s^+m) V _ hf.
rewrite -(menne_adjoint_contraction_pushforward hs) in hScale.
have hPull := measurable_function_pushforward_precompose hInj hScale.
apply: (measurable_function_graph_equivalent _ hPull)=> x z.
by change (f (menne_adjoint_contraction_source x) = z <->
  f (menne_adjoint_contraction_source x) = z).
Qed.

Theorem menne_adjoint_contraction_integral (g : X -> R) (b : R) :
  0 < s ->
  is_measure_integral Leb (real_total_integrand g) b%:E ->
  is_measure_integral Leb (real_total_integrand (fun x => g (menne_adjoint_contraction_source x)))
    (s^+m * b)%:E.
Proof.
move=> hs hg.
have hInj := can_inj (menne_adjoint_contraction_sourceK hs).
have hsM : 0 < s^+m := exprn_gt0 m hs.
have h := @measure_scale_integral R X Leb hLeb (s^+m) hsM _ _ hg.
rewrite -EFinM -(menne_adjoint_contraction_pushforward hs) in h.
have h' := (@injective_pushforward_integral_iff R X X Leb hLeb
  menne_adjoint_contraction_source (real_total_integrand g) hInj _).2 h.
apply: (measure_integral_graph_equivalent _ h')=> x z.
change (partial_function_graph (real_total_integrand g) (menne_adjoint_contraction_source x) z <->
  partial_function_graph (real_total_integrand (fun y => g (menne_adjoint_contraction_source y))) x z).
by rewrite !real_total_integrand_graph.
Qed.

Theorem menne_7_8_contracted_field_support (r : R) (u : X -> Y) :
  0 < s ->
  (forall x, r < NX (x-a) -> u x = 0) ->
  forall x, s*r < NX (x-a) -> menne_adjoint_contracted_field u x = 0.
Proof.
move=> hs hOff x hx.
have hInv : 0 < s^-1 by rewrite invr_gt0.
rewrite /menne_adjoint_contracted_field.
apply: hOff.
rewrite /menne_adjoint_contraction_source (addrC a _) addrK
  inner_normZ (ger0_norm (ltW hInv)).
by rewrite mulrC ltr_pdivlMr // mulrC.
Qed.

Theorem menne_7_8_contracted_gradient_almost_bound (Du : X -> H) (M : R) :
  0 < s ->
  measure_almost_everywhere Leb [set x | NH (Du x) <= M] ->
  measure_almost_everywhere Leb
    [set x | NH (menne_adjoint_contracted_gradient Du x) <= s^-1*M].
Proof.
move=> hs hBound.
have hInv : 0 < s^-1 by rewrite invr_gt0.
have hPush : measure_almost_everywhere (measure_pushforward menne_adjoint_contraction_source Leb)
    [set x | NH (Du x) <= M].
  rewrite (menne_adjoint_contraction_pushforward hs).
  exact: (@measure_scale_almost_everywhere R X Leb (s^+m) _ hBound).
have hA : measure_almost_everywhere Leb [set x | NH (Du (menne_adjoint_contraction_source x)) <= M].
  exact hPush.
apply: (measure_almost_everywhere_mono hLeb _ hA)=> x hx.
change (NH (s^-1 *: Du (menne_adjoint_contraction_source x)) <= s^-1*M).
rewrite inner_normZ (ger0_norm (ltW hInv)).
exact: (@ler_wpM2l R s^-1 (ltW hInv) _ _ hx).
Qed.
End AdjointContraction.
