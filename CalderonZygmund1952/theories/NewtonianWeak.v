(** OpenAI Lemma 2.4. The regularised Newtonian kernels
    satisfy the weak type estimate with a common constant. *)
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
From Federer Require Import NormHigherCurveDerivativeUP
  ContinuousMultilinearSealed ScalarSmoothSequenceUP ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth.
From Federer Require Import NormDifferentialLinear NormDifferentialArithmetic
  ProductInnerDifferential InnerProductUP LaplacianRadialProfile LaplacianRadialPower
  RealPower RealPowerDifferential RealPowerSuccessor RealPowerLogarithm.
From Federer Require Import NormDifferentialLocal.
From CalderonZygmund1952 Require Import ProfileCutoff CompactPartial RadialDenominator
  NewtonianDifferential NewtonianTrace ExteriorKernel NewtonianExterior
  CellIntegrals GradientTrace NewtonianMass GradientWeak RegularisedWeak.
From Federer Require Import NormRegularityFiniteSum.
From Federer Require Import RealPowerContinuity RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NewtonianWeak.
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

(** Source for [cz_newtonian_weak]: OpenAI Lemma 2.4 and
    Calderón–Zygmund (1952), Chapter I, blueprint thm:weak.
    The estimate holds for every ordered pair of coordinates,
    every scale up to one and every finite Borel measure. *)
Theorem cz_newtonian_weak :
  (0 < m)%N ->
  exists (d : R -> R) (a W : R),
    [ /\ cz_newtonian_field (@cz_newtonian R m) (@cz_hessian R m d) (cz_trace_density d) a,
      0 <= W & forall i j : 'I_m,
forall (mu : set X -> \bar R) (K E : set X) (U : X -> R) (h t M L : R),
    is_measure mu -> (forall A, borel_set A -> measure_measurable mu A) ->
    compact K -> (mu setT <= M%:E)%E ->
    (forall z x, K z -> E x -> mdist z x <= L) ->
    0 < t -> 0 < h -> h <= 1 ->
    (forall x, E x -> is_measure_integral mu (real_total_integrand
      (fun y => cz_kernel_difference_at (cz_hessian d i j) h (x-y)*chi K y)) (U x)%:E) ->
    (vol [set x | E x /\ (t < `|U x|)%R] <= (W*M/t)%:E)%E ].
Proof.
move=> mp.
have [d [a nf]] := cz_newtonian_field_exists R mp.
have [C good] := choice (fun ij : 'I_m * 'I_m => cz_gradient_weak nf ij.1 ij.2 mp).
have cn ij := (good ij).1.
exists d, a, (\sum_ij C ij); split=> //.
- by apply: sumr_ge0=> ij _; exact: cn.
move=> i j mu K E U h t M L mm bm ck mass diam tp hp h1 ui.
have mn : 0 <= M by move: (le_trans (measure_nonnegative mm setT) mass); rewrite lee_fin.
have cc : C (i,j) <= \sum_ij C ij.
  rewrite (bigD1 (i,j)) //= lerDl.
  by apply: sumr_ge0=> ij _; exact: cn.
apply: (le_trans ((good (i,j)).2 mu K E U h t M L mm bm ck mass diam tp hp h1 ui)).
by rewrite lee_fin; apply: ler_wpM2r; [rewrite invr_ge0 ltW|exact (ler_wpM2r mn cc)].
Qed.

End NewtonianWeak.
