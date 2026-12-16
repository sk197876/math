(** OpenAI (2026), §2, blueprint st:curved.
    The differential relative to the reference surface, extended
    by zero on its normal space. *)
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

From mathcomp Require Import topology normedtype.
From Federer Require Import InnerMetric InnerNormedTopology NormClassZeroTopology
  RealMetricBackground HomInner FiniteNormEquivalence NormMetric HomInnerCoordinates.
From Allard Require Import AllardProjectionContinuity.
From OpenAI2026aer Require Import TubeTilt BorelJacobian.
Import numFieldTopology.Exports numFieldNormedType.Exports.
From OpenAI2026aer Require Import MeanField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RelativeDerivative.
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
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB basis)).
Local Notation line := (real_line_metric R).
Variable h : E -> E.
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (ch : @norm_class_relative R E E N N GN GN S S h 1%N).

(** Source for [aer_tangential_derivative]: blueprint st:curved,
    eq:st:lambda. Precompose the relative differential by the
    tangent projector. *)
Definition aer_tangential_derivative (D : E -> H) :=
  forall (W : set E) (g : E -> E) y L,
    S y -> (forall x, S x -> W x -> h x = g x) ->
    has_norm_differential N N W g y L ->
    D y = hom_comp L (tau y).

(** Source for [aer_tangential_derivative_exists]: blueprint st:curved,
    eq:st:lambda. The operator agrees with the differential of each
    extension on the tangent space by Federer (1969), 3.1.22, p. 236. *)
Theorem aer_tangential_derivative_exists : exists D, aer_tangential_derivative D.
Proof.
have each y : exists A : H, forall (W : set E) (g : E -> E) L,
    S y -> (forall x, S x -> W x -> h x = g x) ->
    has_norm_differential N N W g y L -> A = hom_comp L (tau y).
  case: (pselect (S y))=> sy; last by exists 0=> W g L s; exfalso; exact: sy s.
  have [U [f [uy [cf agree]]]] := @ch y sy.
  have [d smooth] := (@norm_class_firstP R E E N N GN GN U f).1 cf.
  have df := norm_class_one_differential smooth uy.
  exists (hom_comp (d y) (tau y))=> W g L _ ext dg.
  apply: hom_ext=> v; rewrite !hom_compE.
  exact (@aer_relative_derivatives_agree R n S E N GN h U W f g y (d y) L sy
    (fun x sx ux => (agree x sx ux).2) ext df dg (tau y v)
      (@aer_tangent_range R n m S surface y v sy)).
have [D value] := choice each.
by exists D=> W g y; exact: (value y W g).
Qed.

(** Source for [aer_class_one_open]: Federer (1969), 3.1.1,
    p. 210. Transfer the domain to the inner metric. *)
Lemma aer_class_one_open (W : set E) (g : E -> E) (D : E -> H) :
  is_norm_class_one_field N N W g D -> @open X W.
Proof.
move=> smooth; rewrite openE=> x wx.
apply: (@inner_real_norm_same_nbhs R E _ hB x W).2.
have op := @norm_class_zero_domain_open R E E N N GN W g (norm_class_one_zero smooth).
exact: (open_nbhs_nbhs (conj op wx)).
Qed.

Variable Y : topologicalType.
Variable p : Y -> X.
Hypotheses (cp : continuous p) (inside : forall z, S (p z)).

(** Source for [aer_field_along]: blueprint st:curved, eq:st:lambda.
    A field of class one relative to S is continuous along p. *)
Lemma aer_field_along : continuous (fun z => (h (p z) : X)).
Proof.
move=> z A ha.
have [W [g [wz [cg agree]]]] := @ch (p z) (inside z).
have [D smooth] := (@norm_class_firstP R E E N N GN GN W g).1 cg.
have op := aer_class_one_open smooth.
have nearW : nbhs z (p @^-1` W) := @cp z W (open_nbhs_nbhs (conj op wz)).
rewrite (agree _ (inside z) wz).2 in ha.
have nearG : nbhs z [set q | A (g (p q))] :=
  @cp z _ (@aer_class_one_continuous_at R n W g D smooth (p z) wz A ha).
apply: (filterS _ (filterI nearW nearG))=> q [wq gq].
change (A (h (p q))); by rewrite (agree _ (inside q) wq).2.
Qed.
Variable D : E -> H.
Hypothesis dh : aer_tangential_derivative D.

(** Source for [aer_tangential_derivative_along]: blueprint
    st:curved, eq:st:lambda. In each neighbourhood compose the
    continuous differential of an extension with the projector. *)
Theorem aer_tangential_derivative_along :
  continuous (fun z => (D (p z) : HN)).
Proof.
have ct := @aer_tangent_continuous R n m S Y p surface cp inside.
have comp : continuous (fun q : HN * HN => (hom_comp q.1 q.2 : HN)).
  apply: (@hom_comp_continuous_param R _ E E E B B B hB hB hB n iota basis n iota basis
    (@fst HN HN) (@snd HN HN)); move=> q; [exact: cvg_fst | exact: cvg_snd].
move=> z A ha.
have [W [g [wz [cg agree]]]] := @ch (p z) (inside z).
have [L smooth] := (@norm_class_firstP R E E N N GN GN W g).1 cg.
have op := aer_class_one_open smooth.
have nearW : nbhs z (p @^-1` W) := @cp z W (open_nbhs_nbhs (conj op wz)).
have value q (wq : W (p q)) : D (p q) = hom_comp (L (p q)) (tau (p q)).
  exact (@dh W g (p q) _ (inside q) (fun x sx wx => (agree x sx wx).2)
    (norm_class_one_differential smooth wq)).
have dl := @aer_differential_continuous_at R n W g L smooth op (p z) wz.
have cl := @continuous_comp Y X HN p (fun x => (L x : HN)) z (@cp z) dl.
have pair : {for z, continuous (fun q => ((L (p q) : HN), (tau (p q) : HN)))}.
  exact: cvg_pair cl (ct z).
have result := @continuous_comp Y [the topologicalType of (HN * HN)%type] HN
  (fun q => ((L (p q) : HN),(tau (p q) : HN))) (fun q => (hom_comp q.1 q.2 : HN))
  z pair (comp _).
rewrite (value z wz) in ha.
have nearG : nbhs z [set q | A (hom_comp (L (p q)) (tau (p q)))] := result A ha.
apply: (filterS _ (filterI nearW nearG))=> q [wq gq].
change (A (D (p q))); by rewrite (value q wq).
Qed.

(** Source for [aer_normal_derivative]: blueprint st:curved,
    eq:st:lambda. Project the value of the tangential derivative
    to the normal space. *)
Definition aer_normal_derivative (y : E) := D y - hom_comp (tau y) (D y).

(** Source for [aer_normal_derivative_along]: blueprint st:curved,
    eq:st:lambda. *)
Theorem aer_normal_derivative_along :
  continuous (fun z => (aer_normal_derivative (p z) : HN)).
Proof.
have ct := @aer_tangent_continuous R n m S Y p surface cp inside.
have cd := aer_tangential_derivative_along.
exact: (inner_metric_continuousB cd (hom_comp_continuous_param ct cd)).
Qed.
End RelativeDerivative.
