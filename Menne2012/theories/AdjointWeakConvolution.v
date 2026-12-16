(** Menne (2012), Lemma 7.8, p. 42.
    Mollification commutes with the zero-extended weak gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanOwnNormCompleteness EuclideanOwnNormSeparable
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialDirectional NormRegularity NormedCurveDerivativeUP
  NormFiniteLinearBound FiniteCoordinates HomSpaceNormTopology CurrentMapDifferential
  ContinuousRealFunctional EuclideanLebesgueDimensions FiniteNormEquivalence
  MeasureUP MeasureVectorIntegralUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  WeakDerivativeFieldVectorIntegral LocallyIntegrableVectorFieldUP
  SmoothingConvolutionUP CompactScalarKernelDirectional CompactSmoothConvolutionExistence
  CompactSmoothConvolutionDirectional CompactSmoothConvolutionSmoothness.
From Menne2012 Require Import AdjointAffineTests AdjointContractionGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakConvolution.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem menne_7_8_weak_convolution_gradient
    (u g : X -> Y) (Du G : X -> H) (w : X -> R^o) (r : R) :
  is_locally_integrable_vector_field GX GY Leb u ->
  menne_adjoint_has_weak_gradient u Du ->
  norm_class_all_orders GX GS setT w ->
  (forall z, r < NX z -> w z = 0) ->
  is_smoothing_convolution GY w u g ->
  is_smoothing_convolution GH w Du G ->
  @current_map_differential R m k setT g = G.
Proof.
move=> hu hWeak hw hOff hg hG.
have hComplete := @euclidean_own_norm_complete R k.
have hSep := @euclidean_own_norm_separable R k.
have hSmooth := @compact_smooth_convolution_smooth R m Y NY GY
  hComplete hSep u hu w r g hw hOff hg.
apply: funext=> x; apply: hom_ext=> v.
have [dw [D [hDw [hDOff [hD hEval]]]]] :=
  @compact_scalar_kernel_directional_exists R m w r v hw hOff.
have [q hQ] := @compact_smooth_convolution_exists R m Y NY GY
  hComplete hSep u hu dw hDw r hDOff.
have hQlimit := @compact_smooth_convolution_directional_derivative R m Y NY GY
  u g q w dw r hu hw hOff hDOff hg hQ v D hD hEval x.
have hActual := @current_map_differential_actual R m k setT g hSmooth x I.
have hGlimit := @norm_differential_directional_limit R X Y NX NY GX GY setT g x _ hActual v.
rewrite (punctured_norm_limit_unique GY hGlimit hQlimit).
apply: (@continuous_real_functionals_separate R Y NY GY)=> alpha hAlpha.
pose phi z := w (x-z).
have ePhi : phi = (fun z => w ((-1)*:z+x)).
  by apply: funext=> z; rewrite /phi scaleN1r addrC.
have hPhi : menne_adjoint_scalar_test phi.
  have hK : compact ([set z : T | NX (z-0) <= r]).
    exact: (@finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
      (@coordinate_basisP R m) NX GX 0 r).
  have hKoff z : ~ (NX (z-0) <= r) -> w z = 0.
    move=> hz; apply: hOff.
    by rewrite ltNge; apply/negP=> h; apply: hz; rewrite subr0.
  have hN1 : (-1 : R) != 0 by rewrite oppr_eq0 oner_eq0.
  rewrite ePhi; split.
  - exact: (@menne_adjoint_affine_test_smooth R m w (-1) x hw).
  exact: (@menne_adjoint_affine_test_support R m w (-1) x _ hN1 hK hKoff).
have eD z : menne_adjoint_test_differential phi z v = -dw (x-z).
  have hD' : has_norm_differential NX NR setT w ((-1)*:z+x) (D (x-z)).
    by rewrite scaleN1r addrC; exact: hD.
  have h := @menne_adjoint_affine_test_differential R m w (-1) x z _ hD'.
  rewrite ePhi (menne_adjoint_test_differential_unique h) hom_scaleE.
  change ((-1 : R)*D (x-z) v = -dw (x-z)).
  by rewrite mulN1r hEval.
have [d [hd hgd]] := hWeak phi hPhi v alpha hAlpha.
have hQeval : Int (fun z => dw (x-z) * alpha (u z)) (alpha (q x)).
  apply: (measure_integral_graph_equivalent _ ((hQ x).2 alpha hAlpha))=> z t.
  by rewrite total_functional_evaluation_graph real_total_integrand_graph linearZ.
have hQneg := @real_total_integral_scale R X Leb hLeb _ _ (-1) hQeval.
have hTest : Int (fun z => menne_adjoint_test_differential phi z v * alpha (u z))
    (-alpha (q x)).
  rewrite -mulN1r.
  apply: (measure_integral_graph_equivalent _ hQneg)=> z t.
  by rewrite !real_total_integrand_graph eD mulN1r mulNr.
have eValue := EFin_inj (measure_integral_unique hd hTest).
rewrite eValue opprK in hgd.
have hEvalLinear : linear (fun L : H => alpha (L v)).
  by move=> c L M; rewrite hom_addE hom_scaleE linearP.
pose beta := hom_as_linear (@HomMap R H R^o (fun L => alpha (L v))
  (introT (asboolP _) hEvalLinear)).
have [i [b hb]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m)
  (@coordinate_basisP R m) k (@coordinate_basis R k) (@coordinate_basisP R k).
have [C [hC hBound]] := @norm_finite_linear_bounded R H R^o NH NR GH GS
  i b hb (hom_of_linear beta).
have hBeta : is_continuous_real_functional GH beta :=
  @bounded_real_functional_continuous R H NH GH beta C hC hBound.
have hGeval : Int (fun z => phi z * alpha (Du z v)) (alpha (G x v)).
  apply: (measure_integral_graph_equivalent _ ((hG x).2 beta hBeta))=> z t.
  rewrite total_functional_evaluation_graph real_total_integrand_graph.
  change ((alpha ((w (x-z) *: Du z) v))%:E = t <-> (phi z * alpha (Du z v))%:E = t).
  by rewrite hom_scaleE linearZ.
exact: (EFin_inj (measure_integral_unique hgd hGeval)).
Qed.
End WeakConvolution.
