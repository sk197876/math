(** Calderón–Zygmund (1952), Chapter I. The simple functions
    entering the square integral estimate. *)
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
From Federer Require Import CharacteristicBorel EllipticFrozenProductMeasurable
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallInput.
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
Variables (I : finType) (a : I -> X) (r c : I -> R).
Local Notation Q i := (B (a i) (r i)).
Local Notation f := (fun x => \sum_i c i * chi (Q i) x).

(** Source for [cz_ball_input_borel]: blueprint eq:split:h
    and eq:weak:L2. Ball boundaries need no exceptional set. *)
Lemma cz_ball_input_borel : borel f.
Proof.
apply: (@elliptic_borel_finite_scalar_sum R X I (fun i x => c i * chi (Q i) x))=> i.
apply: borel_finite_real_product.
- apply: continuous_borel_function=> x.
  exact (@cvg_cst [the topologicalType of line] (c i) X (nbhs x) _).
exact ((@borel_iff_characteristic_borel R X (Q i)).1
  (closed_borel_set (@metric_closed_ball_closed R X _ _))).
Qed.

(** Source for [cz_ball_input_integral]: blueprint eq:split:hL1.
    The formula also holds when balls overlap. *)
Lemma cz_ball_input_integral :
  (forall i, 0 < r i) ->
  int f (\sum_i c i*(omega*(r i)^+m)).
Proof.
move=> rp.
apply: (@cz_sum_integral R X vol mv I (fun i x => c i*chi (Q i) x) _)=> i.
have mi := borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m)
  (closed_borel_set (@metric_closed_ball_closed R X (a i) (r i))).
exact (cz_constant_integral mv _ mi (euclidean_closed_ball_normalized_volume _ (ltW (rp i)))).
Qed.

(** Source for [cz_ball_input_supported]: blueprint eq:weak:support.
    Use the sum of the radii and the distances of the centres
    from zero, which also accommodates the empty family. *)
Lemma cz_ball_input_supported :
  (forall i, 0 < r i) ->
  cz_supported (\sum_i (N (a i)+r i)) f.
Proof.
move=> rp x far; rewrite /= big1 // => i _.
have off : ~ Q i x.
  move=> hx; have tri := inner_norm_triangle hB (a i) (x-a i).
  rewrite addrC subrK in tri.
  have md : N (x-a i) <= r i by move: hx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
  have step := le_trans tri (lerD (lexx _) md).
  move: far; rewrite (bigD1 i) //= ltNge; apply/negP/negPn.
  apply: (le_trans step); rewrite lerDl; apply: sumr_ge0=> j _.
  exact (addr_ge0 (inner_norm_nonnegative hB _) (ltW (rp j))).
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) off) mulr0.
Qed.

End BallInput.
