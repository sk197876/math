(** OpenAI (2026), Lemma 2.4. Superlevel estimates for
    finite sums on the ball of radius two. *)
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
From Federer Require Import MeasureSplit FiniteCoverMeasureBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialWeakSum.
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
Local Notation U := [set x : V | N x < 2].
Local Notation lev f t := [set x : X | (N x < 2)%R /\ (t < `|f x|)%R].

(** Source for [aer_weak_estimate]: blueprint eq:lt:weak-one.
    Use outer measure for the superlevel sets. *)
Definition aer_weak_estimate (f : V -> R) (c : R) :=
  forall t : R, 0 < t -> (vol (lev f t) <= (c/t)%:E)%E.

(** Source for [aer_weak_increase]: blueprint eq:lt:weak-one.
    Enlarge the constant in an estimate. *)
Lemma aer_weak_increase (f : V -> R) (b c : R) :
  aer_weak_estimate f b -> b <= c -> aer_weak_estimate f c.
Proof.
move=> wf le t tp; apply: (le_trans (wf t tp)).
by rewrite lee_fin ler_pM2r ?invr_gt0.
Qed.

(** Source for [aer_weak_pair]: blueprint eq:lt:new-potential-bounds.
    Separate the two terms at half the given level. *)
Lemma aer_weak_pair (f g u : V -> R) (b c : R) :
  aer_weak_estimate f b -> aer_weak_estimate g c ->
  (forall x, N x < 2 -> `|u x| <= `|f x| + `|g x|) ->
  aer_weak_estimate u (2 * (b+c)).
Proof.
move=> wf wg dom t tp; have hp : 0 < t/2 by lra.
have cov : lev u t `<=` lev f (t/2) `|` lev g (t/2).
  move=> x [near high].
  case: (ltP (t/2) `|f x|)=> h; first by left.
  right; split=> //.
  by move: (dom x near) high h; lra.
apply: (le_trans (measure_binary_cover mv cov)).
apply: (le_trans (leeD (wf _ hp) (wg _ hp))); rewrite -EFinD.
have eq : b/(t/2) + c/(t/2) = 2*(b+c)/t by field; rewrite (gt_eqF tp).
by rewrite eq.
Qed.

(** Source for [aer_weak_sum]: blueprint eq:lt:new-potential-bounds.
    For a sum of m terms use the level t/m for each summand. *)
Lemma aer_weak_sum (f : 'I_m -> V -> R) (c : 'I_m -> R) :
  (0 < m)%N -> (forall i, aer_weak_estimate (f i) (c i)) ->
  aer_weak_estimate (fun x => \sum_i f i x) (m%:R * \sum_i c i).
Proof.
move=> mp wf t tp.
have mp' : (0 : R) < m%:R by rewrite ltr0n.
pose s := t/m%:R.
have sp : 0 < s by rewrite /s divr_gt0.
pose A i := lev (f i) s.
have cov : lev (fun x => \sum_i f i x) t `<=` \bigcup_i A i.
  move=> x [near high]; apply: contrapT=> out.
  have le i : `|f i x| <= s.
    rewrite leNgt; apply/negP=> gt; apply: out; by exists i.
  have eq : \sum_(i < m) s = t by rewrite sumr_const card_ord -mulr_natl mulrC /s divfK ?(gt_eqF mp').
  move: high; rewrite ltNge; apply/negP; rewrite negbK.
  apply: (le_trans (ler_norm_sum _ _ _)); rewrite -eq.
  by apply: ler_sum=> i _; exact: le.
apply: (le_trans (measure_finite_indexed_cover mv cov)).
have eq : m%:R * (\sum_i c i) / t = \sum_i c i / s.
  rewrite mulr_sumr mulr_suml; apply: eq_bigr=> i _.
  by rewrite /s; field; rewrite (gt_eqF tp) (gt_eqF mp').
rewrite eq -sumEFin.
by apply: lee_sum=> i _; exact: wf _ _ sp.
Qed.

End PotentialWeakSum.
