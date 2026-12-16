(** OpenAI (2026), Lemma 2.4. Uniform approximation by radial
    step functions with positive radii at most two. *)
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
From Federer Require Import CompactNearbyUniformContinuity EuclideanCoordinateMetric.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial.
From OpenAI2026aer Require Import RadialSteps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialApproximation.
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
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Local Notation ball r := [set x : V | N (x-0) <= r].
Local Notation cpt r := (@finite_norm_closed_ball_compact R V m e
  (@coordinate_basisP R m) N hN 0 r).

(** Source for [aer_radius_mesh]: blueprint lt:potential.
    Choose a uniform partition of the interval from zero to
    two, with mesh below the modulus of continuity. *)
Lemma aer_radius_mesh (d : R) :
  0 < d -> exists (n : nat) (r : R), [ /\ 0 < r, r < d & n%:R * r = 2 ].
Proof.
move=> dp.
have pos : 0 < 2/d by rewrite divr_gt0 // ltr0n.
pose n := Num.Def.archi_bound (2/d).
have high : 2/d < n%:R := archi_boundP (ltW pos).
have np := lt_trans pos high.
exists n, (2/n%:R); split.
- by rewrite divr_gt0 // ltr0n.
- by rewrite ltr_pdivrMr // mulrC -ltr_pdivrMr.
by rewrite mulrC divfK ?(gt_eqF np).
Qed.

(** Source for [aer_radial_profile]: blueprint lt:potential.
    A function of the Euclidean radius has the same value at
    every point of the corresponding sphere. *)
Definition aer_radial_profile (f : V -> R) :=
  forall x y, N x = N y -> f x = f y.

(** Source for [aer_radial_approximation]: blueprint lt:potential.
    Evaluate the profile on a fixed ray. Uniform continuity
    controls the error on each annulus. At radius two the
    final value is zero. *)
Theorem aer_radial_approximation (f : V -> R) (t : R) :
  (0 < m)%N -> cont f -> cz_supported 1 f -> aer_radial_profile f -> 0 < t ->
  exists (n : nat) (r c : 'I_n -> R),
    (forall i, 0 < r i <= 2) /\
    forall x, `|f x - \sum_i c i * chi (B 0 (r i)) x| <= t.
Proof.
move=> mp cf off radial tp.
have [d [dp near]] := @norm_class_zero_compact_uniform_nearby R V R^o N abs hN hR
  (fun _ => True) (ball 2) f (cpt 2) (fun _ _ => I) cf t tp.
have [n [h [hp hd eq]]] := aer_radius_mesh dp.
pose w := e (@Ordinal m 0 mp).
have unit : N w = 1 := euclidean_coordinate_unit_norm R _.
pose p z := f (z *: w).
have scale (z : R) : 0 <= z -> N (z *: w) = z.
  by move=> zn; rewrite inner_normZ unit mulr1 ger0_norm.
have endp : p (n%:R * h) = 0.
  by apply: off; rewrite eq scale ?ler0n //; lra.
pose q (i : nat) := i%:R * h.
exists n, (fun i => q i.+1), (fun i => p (q i)-p (q i.+1)); split.
- move=> i; apply/andP; split.
  + by rewrite /q mulr_gt0 // ltr0n.
  by rewrite -eq /q ler_pM2r // ler_nat; exact: ltn_ord.
move=> x; have nn := inner_norm_nonnegative hB x.
case: (leP (N x) (q n))=> inside.
- have approx z : 0 <= z -> z <= N x -> N x <= z+h -> `|f x-p z| <= t.
    move=> zn low high.
    have two : N x <= 2 by rewrite -eq.
    have mem : ball 2 (z *: w) by rewrite /= subr0 scale //; exact (le_trans low two).
    have small : N (N x *: w - z *: w) < d.
      by rewrite -scalerBl scale ?subr_ge0 //; lra.
    rewrite (radial x _ (esym (scale _ nn))).
    exact (ltW (near _ _ mem I small)).
  have err := @aer_steps_error R m f p h n t x hp approx inside.
  by rewrite endp addr0 in err.
have far : 1 < N x by move: inside; rewrite /q eq; lra.
have zero := @aer_steps_off R m p h n hp x inside.
by rewrite (off _ far) zero subrr normr0 ltW.
Qed.

End RadialApproximation.
