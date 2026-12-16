(** Calderón–Zygmund (1952), Chapter I. Young's inequality in
    the square integral estimate for the trace. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import StieltjesDistributionFunction BorelFunctionUP BorelFiniteRealProduct.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial ScalarConvolution ConvolutionFubini
  YoungBound.
From Federer Require Import MeasureIntegralUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section YoungConvolution.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation line := (real_line_metric R).
Local Notation borel f := (@is_borel_function X [the topologicalType of line] f).
Local Notation apply_k k f g := (forall x : V, int (fun y => k (x-y)*f y) (g x)).
Variables (f k q g : V -> R) (a b r s : R).

(** Source for [cz_convolution_square_integral]: blueprint
    eq:weak:L2. Smoothness and support give the existence of
    the integral independently of its eventual upper bound. *)
Lemma cz_convolution_square_integral :
  int f b -> cz_supported s f -> smooth k -> cz_supported r k ->
  apply_k k f g -> exists u, int (fun x => (g x)^+2) u.
Proof.
move=> fi ofr sk ok gi.
have lf := cz_scalar_field fi.
have [G cg] := cz_convolution_exists lf sk ok.
have eq : G = g.
  apply: funext=> x.
  by have e := measure_integral_unique (cz_convolution_integral cg x) (gi x); injection e.
have sg := cz_convolution_smooth lf sk ok cg.
have og : cz_supported (r+s) G := cz_convolution_supported ok ofr cg.
have cls := @norm_class_scalar_product R V R^o N abs hN hR (fun _ => True) G G 0%N
  (sg 0%N) (sg 0%N).
have off : cz_supported (r+s) (fun x => G x * G x).
  by move=> x far; rewrite (og _ far) mul0r.
have [u ui] := cz_compact_integral (norm_class_continuous cls) off.
have sq : (fun x => (g x)^+2) = (fun x => G x*G x).
  by apply: funext=> x; rewrite eq expr2.
by exists u; rewrite sq.
Qed.

(** Source for [cz_young_convolution]: blueprint eq:weak:L2.
    Majorise the signed kernel by a positive smooth kernel q.
    The square of the integral of q is the operator bound
    for the square integrals. *)
Theorem cz_young_convolution (d : R) :
  borel f -> int f b -> cz_supported s f -> int (fun x => (f x)^+2) d ->
  smooth k -> cz_supported r k -> smooth q -> cz_supported r q ->
  (forall z, `|k z| <= q z) -> int q a -> 0 < a ->
  apply_k k f g -> exists u, int (fun x => (g x)^+2) u /\ u <= a^+2*d.
Proof.
move=> bf fi ofr di sk ok sq oq dom qi ap gi.
have [u ui] := cz_convolution_square_integral fi ofr sk ok gi.
have [H ch] := cz_convolution_exists (cz_scalar_field di) sq oq.
have hi := cz_convolution_integral ch.
have bs : borel (fun x => (f x)^+2).
  have eq : (fun x => (f x)^+2) = (fun x => f x*f x) by apply: funext=> x; rewrite expr2.
  rewrite eq; exact (borel_finite_real_product bf bf).
have nn z := le_trans (normr_ge0 _) (dom z).
have mass := cz_convolution_mass (norm_class_continuous (sq 0%N)) bs nn
  (fun x => sqr_ge0 (f x)) qi di hi.
have up := @real_total_integral_scale R X vol mv _ _ a mass.
exists u; split=> //; rewrite expr2 -mulrA.
apply: (real_total_integral_le mv ui up)=> x.
exact (@cz_young_value R m f (fun y => k (x-y)) (fun y => q (x-y))
  a (g x) (H x) ap (fun y => dom (x-y)) (cz_reflected_integral qi x) (gi x) (hi x)).
Qed.

End YoungConvolution.
