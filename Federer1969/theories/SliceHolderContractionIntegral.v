(** Federer (1969), 4.3.10, p. 447: use 4.3.2(1)
    on the difference of the two contractions and
    take the original flat dual supremum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentPointEvaluation CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic ExtendedSupremumUP
  FlatCurrentsUP LipschitzUP EuclideanLebesgueDimensions MetricClosedBalls
  CharacteristicFunctionUP ClosedCharacteristicBaire RealMetricBackground
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  ExtendedRealOrderTopology PartialExtendedOrderLoci SummableRealFunctionUP SummableRealArithmetic
  MapSliceBallForm MapSliceDefinition MapSliceImage MapSliceCurrent SlicePropertiesIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderBallCharacteristic.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).

(** Source for [slice_holder_ball_characteristic]: the scalar
    characteristic of the closed ball in Federer 4.3.10, p. 447. *)
Definition slice_holder_ball_characteristic (y : Y) (r : R) (z : YT) : R :=
  if pselect (B y r z) then 1 else 0.

(** Source for [slice_holder_ball_characteristic_baire]: Federer
    2.2.15, pp. 70–71, applied to the closed ball in 4.3.10, p. 447. *)
Lemma slice_holder_ball_characteristic_baire y r :
  @is_slice_bounded_baire_function R n (slice_holder_ball_characteristic y r).
Proof.
have hChi : is_characteristic_function (B y r) (slice_holder_ball_characteristic y r).
  by constructor=> z hz; rewrite /slice_holder_ball_characteristic; case: pselect.
split.
- exact: (@closed_characteristic_baire R [the metricType R of YT] (B y r)
    (slice_holder_ball_characteristic y r) (@metric_closed_ball_closed R YT y r) hChi).
- exists 1; split; first exact: ler01.
  by move=> z; rewrite /slice_holder_ball_characteristic; case: pselect=> hz;
    rewrite ?normr1 ?normr0 ?ler01 ?lexx.
Qed.

(** Source for [slice_holder_ball_characteristic_volume]: the
    continuous volume form multiplied by a ball characteristic,
    as in Federer 4.3.1, p. 437. *)
Lemma slice_holder_ball_characteristic_volume (h2 : (1+1:R)!=0) y r :
  @slice_scalar_volume_form R h2 n (slice_holder_ball_characteristic y r) =
    @map_slice_ball_form R h2 n y r.
Proof.
apply: funext=> z; rewrite /slice_scalar_volume_form /slice_holder_ball_characteristic /map_slice_ball_form.
by case: pselect=> hz; rewrite ?scale1r ?scale0r.
Qed.
End SliceHolderBallCharacteristic.

Section SliceHolderContractionIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variables f g : X -> Y.
Hypotheses (hf : @is_locally_metric_lipschitz R XT YT U f)
  (hg : @is_locally_metric_lipschitz R XT YT U g).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation val := (@current_value R h2 N U hU k).
Local Notation FK := (@current_flat_norm R h2 N k U hU K).
Local Notation Slice f hf T hT := (@map_slice R h2 N n k U hU f hf T hT).
Local Notation contract f hf T hT := (@map_slice_form_contraction R h2 N n k U hU f hf T hT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation ball y r := (@map_slice_ball_form R h2 n y r).

(** Source for [slice_holder_contraction_difference_flat_bound]:
    the first inequality in the proof of Federer 4.3.10, p. 447,
    from 4.3.2(1), pp. 438–439, and the flat dual bound of
    4.1.12, p. 367. Both maps use the same test and target ball. *)
Lemma slice_holder_contraction_difference_flat_bound (T : C (k+n)) (hT : Flat (k+n) T)
    (y : Y) (r : R) I :
  is_measure_subset_integral Leb (B y r)
    (partial_function_total (fun z : YT => FK (Slice g hg T hT z - Slice f hf T hT z))) I ->
  (FK (contract g hg T hT (ball y r) - contract f hf T hT (ball y r)) <= I)%E.
Proof.
move=> hI.
pose Phi := @slice_holder_ball_characteristic R n y r.
have hPhi := @slice_holder_ball_characteristic_baire R n y r.
have hPhiForm := @slice_holder_ball_characteristic_volume R n h2 y r.
pose S := contract g hg T hT (ball y r) - contract f hf T hT (ball y r).
rewrite /current_flat_norm.
apply: (extended_supremum_least (@CurrentFlatDualSeminorm.laws R h2 N k U hU K (val S))).
move=> s [psi [hPsi <-]].
have hF := @federer_4_3_2_1 R h2 N n k U hU f hf T hT Phi psi hPhi.
have hG := @federer_4_3_2_1 R h2 N n k U hU g hg T hT Phi psi hPhi.
rewrite hPhiForm in hF hG.
have hDiff := real_total_integral_subtract hLeb hG hF.
have hValue : val S psi = val (contract g hg T hT (ball y r)) psi -
    val (contract f hf T hT (ball y r)) psi.
  by rewrite /S -!current_point_evaluation_values linearB.
rewrite hValue.
apply: (measure_integral_monotone hLeb hDiff hI).
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> z _.
pose D := Slice g hg T hT z - Slice f hf T hT z.
have hD : val D psi = val (Slice g hg T hT z) psi - val (Slice f hf T hT z) psi.
  by rewrite /D -!current_point_evaluation_values linearB.
case: (pselect (B y r z))=> hz.
- have hOn : Phi z = 1.
    rewrite /Phi /slice_holder_ball_characteristic.
    by case: (pselect (B y r z))=> // h; exfalso; exact: (h hz).
  exists (val D psi)%:E, (FK D); split.
  + apply/real_total_integrand_graph.
    by rewrite hOn !mul1r hD.
  + split; first by apply/partial_function_zero_extension_on.
    exact: (@current_flat_dual_unit_upper R h2 N k U hU K (val D) psi hPsi).
- have hOff : Phi z = 0.
    rewrite /Phi /slice_holder_ball_characteristic.
    by case: (pselect (B y r z))=> // h; exfalso; exact: (hz h).
  exists 0%E, 0%E; split.
    apply/real_total_integrand_graph.
    by rewrite hOff !mul0r subrr.
  split; last exact: lexx.
  by apply/partial_function_zero_extension_off.
Qed.
End SliceHolderContractionIntegral.
