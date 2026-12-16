(** MK2, Corollary 4.8. The height and weighted tilt fields
    are continuous on the open tube domain. Their zero extensions
    are measurable for a measure that measures Borel sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormMetricContinuity NormMetricSubtractContinuity NormClassZeroTopology NormRegularity
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomInner MetricSubsetBackground
  NormMetricScaleContinuity RealMetricBackground MeasureUP MeasurableFunctionUP PartialFunctionUP
  TopologicalBorel TotalScalarLpUP TotalScalarMeasurability ScalarNormExtendedEmbedding.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldMaps
  AllardFiniteTangentProjector.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestClass HeightNearestTangentClass HeightTube HeightOpenBorelFields.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTiltFieldMeasurability.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation NR := (@scalar_absolute_value_norm R).
Local Notation HE := (inner_metric_space (hom_inner_productP hP hP bP)).
Local Notation E := (real_norm_metric_space NX).
Local Notation EM := (inner_metric_space hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation O := (real_norm_metric_space hON).
Local Notation GB := (grassmann_bundle R n m).
Local Notation U := (@mk2_height_tube R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation alpha := (@mk2_height_normal_displacement R n).

Definition mk2_height_distance_field (M G : set X) (x : X) : R :=
  if `[<G x>] then N (alpha M x) else 0.

Definition mk2_height_tilt_field (M G : set X) (phi : X -> R) (z : GB) : R :=
  if `[<G z.1>] then `|phi z.1|*ON ((set_val z.2 : H)-tau M (npp M z.1)) else 0.

Lemma mk2_height_distance_bundle_measurable (V : set GB -> \bar R) (M G : set X) :
  is_measure V -> (forall B, borel_set B -> measure_measurable V B) ->
  @mk2_4_1_height_setup R n m M -> open (G : set EM) -> G `<=` U M ->
  is_measure_measurable_function V (total_scalar_function (fun z=>mk2_height_distance_field M G z.1)).
Proof.
move=> hV hB hM hG hGU.
have hBO : open [set z : GB | G z.1].
  exact: (@open_comp GB EM (fun z=>z.1) G (fun z _=>@grassmann_bundle_point_continuous R n m z) hG).
apply: (@real_total_scalar_measurable R GB V hV).
apply: (@mk2_height_open_zero_extension_measurable R GB (real_line_metric R)
  V [set z | G z.1] (fun z=>(N (alpha M z.1) : real_line_metric R)) 0 hV hB hBO)=> z hz.
have hAlpha := (@mk2_height_nearest_class_one R n m M hM).2.
have hA := @norm_class_zero_continuous_at R X X N N NX NX (U M) (alpha M) z.1
  (norm_class_continuous hAlpha) (hGU z.1 hz).
have hId : continuous (fun y : EM => (y : E)).
  apply: (@metric_fixed_lipschitz_continuous R EM E _ 1 ler01)=> u v.
  by change (N (u-v)<=1*N (u-v)); rewrite mul1r.
have hPi : continuous (fun z : GB => (z.1 : E)).
  exact: continuous_function_composition (@grassmann_bundle_point_continuous R n m) hId.
have hN := @real_norm_metric_norm_continuous R X N NX (alpha M z.1 : E).
move=> W hW; exact: (hPi z _ (hA _ (hN _ hW))).
Qed.

Lemma mk2_height_tilt_field_measurable (V : set GB -> \bar R) (M G : set X) (phi : X -> R) :
  is_measure V -> (forall B, borel_set B -> measure_measurable V B) ->
  @mk2_4_1_height_setup R n m M -> open (G : set EM) -> G `<=` U M ->
  norm_class NX NR G phi 1%N ->
  is_measure_measurable_function V (total_scalar_function (mk2_height_tilt_field M G phi)).
Proof.
move=> hV hB hM hG hGU hPhi.
have hBOpen : open [set z : GB | G z.1].
  exact: (@open_comp GB EM (fun z=>z.1) G (fun z _=>@grassmann_bundle_point_continuous R n m z) hG).
apply: (@real_total_scalar_measurable R GB V hV).
apply: (@mk2_height_open_zero_extension_measurable R GB (real_line_metric R) V
  [set z | G z.1] (fun z=>(`|phi z.1|*ON ((set_val z.2 : H)-tau M (npp M z.1)) : real_line_metric R))
  0 hV hB hBOpen)=> z hz.
have hId : continuous (fun y : EM => (y : E)).
  apply: (@metric_fixed_lipschitz_continuous R EM E _ 1 ler01)=> u v.
  by change (N (u-v)<=1*N (u-v)); rewrite mul1r.
have hPi : continuous (fun z : GB => (z.1 : E)).
  exact: continuous_function_composition (@grassmann_bundle_point_continuous R n m) hId.
have hIdH : continuous (fun y : HE => (y : O)).
  apply: (@metric_fixed_lipschitz_continuous R HE O _ 1 ler01)=> u v.
  change (ON (u-v)<=1*hom_norm hP hP bP (u-v)); rewrite mul1r.
  exact: (hom_operator_norm_comparison hP hP bP (u-v)).1.
have hPlaneH : continuous (fun z : GB => (set_val z.2 : HE)).
  apply: (continuous_function_composition (@grassmann_bundle_plane_continuous R n m)).
  exact: metric_subset_inclusion_continuous.
have hPlane : continuous (fun z : GB => (set_val z.2 : O)).
  exact: (continuous_function_composition hPlaneH hIdH).
have hT := @mk2_height_nearest_tangent_class_one R n m M hM.
have hTC := @norm_class_zero_continuous_at R X H N ON NX hON (U M)
  (fun x=>tau M (npp M x)) z.1 (norm_class_continuous hT) (hGU z.1 hz).
have hTest : (fun w : GB=>(tau M (npp M w.1) : O)) @ z --> (tau M (npp M z.1) : O).
  move=> W hW; exact (hPi z _ (hTC W hW)).
pose pair (w : GB) : O * O := (set_val w.2, tau M (npp M w.1)).
have hSub : pair @ z --> pair z.
  move=> W [[C D] [hC hD] hCD].
  have hb := @filterI GB (nbhs z) (nbhs_filter z) _ _ (hPlane z C hC) (hTest D hD).
  apply: (@filterS GB (nbhs z) (nbhs_filter z) _ _ _ hb).
  by move=> w [hw1 hw2]; exact: (hCD (pair w) (conj hw1 hw2)).
pose sub (q : O * O) : O := q.1-q.2.
pose diff (w : GB) : O := sub (pair w).
have hNorm : (fun w : GB=>(ON (diff w) : real_line_metric R)) @ z --> (ON (diff z) : real_line_metric R).
  move=> W hW.
  have hPre := @real_norm_metric_norm_continuous R H ON hON (diff z) W hW.
  have hC : sub @ pair z --> sub (pair z) :=
    @real_norm_metric_subtract_continuous R H ON hON (pair z).
  exact (hSub (fun q => W (ON (sub q))) (hC _ hPre)).
have hPC := @norm_class_zero_continuous_at R X R^o N (fun t : R^o=>`|t|) NX NR G phi z.1
  (norm_class_continuous hPhi) hz.
have hAbs : (fun w : GB=>(`|phi w.1| : real_line_metric R)) @ z --> (`|phi z.1| : real_line_metric R).
  have hN := @real_norm_metric_norm_continuous R R^o (fun t : R^o=>`|t|) NR (phi z.1).
  move=> W hW; exact: (hPi z _ (hPC _ (hN _ hW))).
exact: cvgM hAbs hNorm.
Qed.
End HeightTiltFieldMeasurability.
