(** OpenAI (2026), §2, blueprint lt:new-projection-field.
    Differentiate the tensor of the second fundamental form. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal ereal lra ring.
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
From OpenAI2026aer Require Import TangentTensor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TensorDerivative.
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
Local Notation evalH := (@aer_apply_differential R E E N N GN GN ON GO opH E N GN).
Local Notation evalJ := (@aer_apply_differential R E H N ON GN GO OJ GJ opJ E N GN).
Local Notation fixH := (@aer_fixed_differential R E E N N GN GN ON GO opH E N GN).
Local Notation fixJ := (@aer_fixed_differential R E H N ON GN GO OJ GJ opJ E N GN).

(** Source for [aer_relative_derivatives_agree]: Federer (1969),
    3.1.22, p. 236, used in blueprint lt:new-codazzi.
    The two extensions need only agree on S. *)
Lemma aer_relative_derivatives_agree (Y : lmodType R) (NY : Y -> R)
    (gy : is_real_norm NY) (f : E -> Y)
    (U W : set E) (g h : E -> Y) (y : E) (D L : Hom E Y) :
  S y -> (forall x, S x -> U x -> f x = g x) ->
  (forall x, S x -> W x -> f x = h x) ->
  has_norm_differential N NY U g y D -> has_norm_differential N NY W h y L ->
  forall u, Tan y u -> D u = L u.
Proof.
move=> sy fg fh dg dh u tu.
have [a [da ra]] := @critical_relative_differential_from_extension R E Y N NY GN gy
  U S g f y D sy fg dg.
have [b [db rb]] := @critical_relative_differential_from_extension R E Y N NY GN gy
  W S h f y L sy fh dh.
have ab := partial_function_single_valued da db.
rewrite ab in ra.
exact ((ra u _).1 ((rb u (L u)).2 (conj tu erefl))).2.
Qed.

Variables (W : set E) (P : E -> H) (D : E -> J) (y : E).
Variables (Q : Hom E J) (L : Hom E J).
Hypotheses (proj : has_norm_differential N ON W P y (D y))
  (second : has_norm_differential N OJ W D y Q)
  (tensor : has_norm_differential N OJ W
    (fun x => aer_tensor_extension (P x) (D x)) y L).

(** Source for [aer_tensor_derivative_rule]: blueprint
    lt:new-projection-field, item:lt:pf:h. Differentiate
    D P(x)(P(x)v)(P(x)w) term by term. *)
Theorem aer_tensor_derivative_rule u v w :
  L u v w = (Q u (P y v) + D y (D y u v)) (P y w) +
    D y (P y v) (D y u w).
Proof.
have [V [dv ev]] := @fixH W P y (D y) v proj.
have [T [dt et]] := @fixH W P y (D y) w proj.
have [M [dm em]] := @evalJ W D _ y Q V second dv.
have [G [dg eg]] := @evalH W _ _ y M T dm dt.
have [A [da ea]] := @fixJ W _ y L v tensor.
have [C [dc ec]] := @fixH W _ y A w da.
have dg' := @norm_differential_domain_agreement R E E N N GN W _
  (fun x => aer_tensor_extension (P x) (D x) v w) y G
  (fun x _ => esym (aer_tensor_extensionE (P x) (D x) v w)) dg.
have same := norm_differential_unique GN GN dc dg'.
by rewrite -ea -ec same eg em ev et.
Qed.
End TensorDerivative.
