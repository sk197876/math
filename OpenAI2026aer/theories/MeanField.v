(** OpenAI (2026), §2, blueprint lt:new-projection-field.
    Mean curvature and its derivative as traces. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneNormalization NormOperatorNormUP ContinuousOperatorUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm
  NormSecondDifferenceUP NormSecondDifferenceEstimate NormSecondDifferenceSymmetry
  NormDifferentialBilinearProduct.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator FiniteCoordinates TangentConeUP
  NormalConeUP NormFiniteLinearBound PartialFunctionUP NormClassOneUP NormRegularityFiniteSum
  NormRegularityOperations EuclideanSubmanifoldUP CriticalManifoldClassLaws
  CriticalRelativeDifferentialLaws RelativeClassUP HomSpaceTopology.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteMeanCurvature
  AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import ProjectionDerivativePairing SecondFundamentalFormProjector SecondFormNorm.
From MK2 Require Import HeightNearestSecondOperator HeightCurvatureSecondForm
  HeightProjectorPairings HeightCurvatureBound.
From OpenAI2026aer Require Import TangentRegularity OperatorCalculus.
From Federer Require Import GrassmannSubspaces GrassmannHomogeneousSpace.

From Federer Require Import NormDifferentialLocal NormDifferentialDirectional.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import TangentTensor TensorDerivative.

From Federer Require Import OrthonormalFamilies LinearBasis NormDifferentialFiniteCalculus
  NormDifferentialLocal NormDifferentialDirectional.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From OpenAI2026aer Require Import ShapeTrace TiltDeterminant.
From OpenAI2026aer Require Import Codazzi TensorTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanField.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Variable S : set E.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).
Local Notation isForm y b := (@is_local_second_fundamental_form R n S y b).
Local Notation opH := (@aer_endomorphism_norm R n).
Local Notation opJ := (@mk2_height_second_operator_normP R n).

Variable Xi : E -> J.
Hypotheses (mn : (m <= n)%N) (surface : @is_euclidean_submanifold R n m 2 S)
  (tensor : @aer_reference_tensor R n m S Xi).

(** Source for [aer_mean_field]: blueprint lt:new-projection-field,
    eq:lt:pf:mean. Trace the extended tensor in the fixed ambient
    basis. *)
Definition aer_mean_field (y : E) := aer_tensor_trace (Xi y).

(** Source for [aer_mean_field_value]: blueprint lt:new-projection-field,
    eq:lt:pf:mean. The ambient trace agrees with Allard's mean
    curvature. *)
Theorem aer_mean_field_value y :
  S y -> @allard_is_finite_mean_curvature R n m S y (aer_mean_field y).
Proof.
move=> sy.
have [e [orth frame fixed _ _]] := @aer_tangent_frame R n m S y surface sy.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [_ _ vanish] := @aer_tensor_algebra R n m S surface Xi tensor y sy.
have tr := @aer_tensor_trace_tangent R n m (aer_tangent_plane surface sy) (Xi y) e
  mn orth frame (fun z hz => vanish z z hz).
have eqn : aer_mean_field y = \sum_i b (e i) (e i).
  rewrite /aer_mean_field tr.
  by apply: eq_bigr=> i _; rewrite (@tensor y sy b form) fixed.
rewrite eqn; exact: (@allard_finite_mean_curvature_frame R n m S y b e surface sy form orth frame).
Qed.

(** Source for [aer_mean_field_class]: blueprint lt:new-projection-field,
    item:lt:pf:class. The fixed trace is a bounded linear map. *)
Theorem aer_mean_field_class j :
  @is_euclidean_submanifold R n m j.+2 S ->
  @norm_class_relative R E E N N GN GN S S aer_mean_field j.
Proof.
move=> high y sy.
have [W [F [wy [cf agree]]]] := @aer_tensor_class R n m S surface Xi tensor j high y sy.
exists W,(fun x => @aer_trace_map R n (F x)); split=> //; split.
- exact (@norm_class_postcompose_linear R E J E N OJ N GN GJ GN W F
    (@aer_trace_map R n) j (@aer_trace_map_bound R n) cf).
by move=> x sx wx; split=> //; rewrite /aer_mean_field (agree _ sx wx).2.
Qed.

Variables (U : set E) (G : E -> J) (y : E) (L : Hom E J).
Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (sy : S y) (extends : forall x, S x -> U x -> Xi x = G x)
  (differential : has_norm_differential N OJ U G y L).

(** Source for [aer_mean_field_derivative]: blueprint lt:new-projection-field,
    item:lt:pf:h. The trace over a normal completion vanishes even
    after differentiating in any tangent direction. *)
Theorem aer_mean_field_derivative (W : set E) (h : E -> E) (D : H) (u : E)
    (e : 'I_m -> E) :
  (forall x, S x -> W x -> aer_mean_field x = h x) ->
  has_norm_differential N N W h y D -> Tan y u ->
  orthonormal_family B e -> tau y = frame_projector hB e ->
  D u = \sum_i L u (e i) (e i).
Proof.
move=> exth dh tu orth frame.
have d := @norm_differential_postcompose R E J E N OJ N GN U G y L
  (@aer_trace_map R n) differential (@aer_trace_map_bound R n).
have eqn := @aer_relative_derivatives_agree R n S E N GN aer_mean_field W U h _
  y D _ sy exth (fun x sx ux => congr1 (@aer_trace_map R n) (@extends x sx ux)) dh d u tu.
rewrite eqn hom_compE.
apply: (@aer_tensor_trace_tangent R n m (aer_tangent_plane surface sy)
  (L u) e mn orth frame)=> z hz.
have [W' [P [D' [Q [_ _ _ rule]]]]] := @aer_tensor_second_expansion R n m S Xi y
  high tensor sy U G L extends differential.
change (tau y z = 0) in hz.
by rewrite (rule _ tu) hz (lin0 (hom_linear _)) (lin0 (hom_linear D')) hom_zeroE add0r.
Qed.
End MeanField.
