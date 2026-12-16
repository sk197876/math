(** OpenAI (2026), Lemma 2.5. Compare the intermediate
    reference volume with Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP SummableRealFunctionUP
  CompactSupportFunctionUP RadonMeasureUP RadonCompactScalarIntegral.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialGradient PotentialWeakSum CountMeasure CountAction CountPotential
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea ScalarTests CountBall.
From Federer Require Import RealTotalCharacteristicBounds CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureCharacteristicIntegral EuclideanClosedBallCompact
  RadonBorelRegularity BorelRegularMeasureUP BorelFamilyBasic.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarVolume.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation bv := (euclidean_lebesgue_borel_regular R m).
Local Notation W := (omega * (2:R)^+m).
Local Notation U b := [set x : X | N x < b].
Local Notation inner := (U (2:R)%R).
Local Notation outer := (U (4:R)%R).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation laws := (@CharacteristicFunction.laws R X).
Variable a : V -> R.
Variable mu : set X -> \bar R.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu)
  (reference : aer_scalar_reference a mu).

(** Source for [aer_scalar_ball_open]: blueprint lt:scalar. *)
Lemma aer_scalar_ball_open (s : R) : open (U s).
Proof.
have eq : U s = [set x : X | mdist (0 : X) x < s].
  by apply: funext=> x; rewrite /= metric_sym inner_metric_distanceE subr0.
by rewrite eq; exact: metric_open_ball_open.
Qed.

(** Source for [aer_scalar_ball_inclusion]: blueprint lt:scalar. *)
Lemma aer_scalar_ball_inclusion : inner `<=` outer.
Proof. by move=> x nx; apply: (lt_trans nx); rewrite ltr_nat. Qed.

(** Source for [aer_scalar_subset_volume]: blueprint eq:st:scaled-volume.
    Use compact finiteness of the reference measure on the
    closure of the intermediate ball. *)
Lemma aer_scalar_subset_volume (Z : set X) :
  borel_set Z -> Z `<=` inner ->
  exists w : R, mu Z = w%:E /\ int (fun x => chi Z x * a x) w.
Proof.
move=> bz sub.
have mz := borel_regular_borel_measurable mm (radon_borel_regular mm rm) bz.
have inside : Z `<=` @metric_closed_ball R X 0 2.
  move=> x zx; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
  exact (ltW (sub x zx)).
have finite : mu Z \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mm _)).
  exact (le_lt_trans (measure_mono mm inside)
    (radon_compact_finite rm (@euclidean_closed_metric_ball_compact R m 0 2))).
have eq := esym (fineK finite).
exists (fine (mu Z)); split=> //.
apply: (@reference (chi Z) _).
- move=> x out; apply: (characteristic_off_set (laws _))=> zx.
  exact (out (aer_scalar_ball_inclusion (sub x zx))).
rewrite -eq; exact (@measure_characteristic_integral R X mu mm Z _ (laws Z) mz).
Qed.

(** Source for [aer_scalar_lower_volume]: blueprint lt:scalar.
    A lower bound on the density fixes the threshold uniformly
    in the reference volume. *)
Lemma aer_scalar_lower_volume (L : R) :
  0 < L -> (forall x, inner x -> L <= a x) ->
  exists w : R, mu inner = w%:E /\ L*W <= w.
Proof.
move=> lp low.
have bi := open_borel_set (@aer_scalar_ball_open 2).
have mi := borel_regular_borel_measurable mv bv bi.
have [w [eq wi]] := aer_scalar_subset_volume bi (@subset_refl X inner).
exists w; split=> //; rewrite -lee_fin EFinM -(aer_intermediate_volume R m).
apply: (real_total_integral_level_lower_bound mv mi lp wi).
- move=> x; case: (pselect (inner x))=> ux.
  + by rewrite (characteristic_on_set (laws _) ux) mul1r; exact (le_trans (ltW lp) (low x ux)).
  by rewrite (characteristic_off_set (laws _) ux) mul0r.
by move=> x ux; rewrite (characteristic_on_set (laws _) ux) mul1r; exact (low x ux).
Qed.
(** Source for [aer_scalar_upper_volume]: blueprint lt:scalar.
    Intersect a Borel hull with the intermediate ball before
    applying the upper bound on the density. *)
Lemma aer_scalar_upper_volume (A : R) :
  0 < A -> (forall x, inner x -> a x <= A) ->
  forall (Z : set X) (p : R), Z `<=` inner ->
    (vol Z <= p%:E)%E -> (mu Z <= (A * p)%:E)%E.
Proof.
move=> ap high Z p sub bd.
have [Y [zy [by' same]]] := borel_regular_cover bv Z.
pose B := Y `&` inner.
have bi := open_borel_set (@aer_scalar_ball_open 2).
have bb := borel_family_binary_intersection (borel_sets_family X) by' bi.
have zb : Z `<=` B by move=> x zx; split; [exact (zy x zx)|exact (sub x zx)].
have bu : B `<=` inner := @subIsetr X Y inner.
have mb := borel_regular_borel_measurable mv bv bb.
have [w [eq wi]] := aer_scalar_subset_volume bb bu.
have vb : (vol B <= p%:E)%E.
  by apply: (le_trans (measure_mono mv (@subIsetl X Y inner))); rewrite -same.
apply: (le_trans (measure_mono mm zb)); rewrite eq EFinM.
have an : (0 <= A%:E)%E by rewrite lee_fin ltW.
apply: (le_trans _ (lee_wpmul2l an vb)).
apply: (real_total_integral_supported_upper_bound mv mb ap wi).
- by move=> x bx; rewrite (characteristic_on_set (laws _) bx) mul1r; exact (high x (bu x bx)).
by move=> x bx; rewrite (characteristic_off_set (laws _) bx) mul0r.
Qed.
End ScalarVolume.
