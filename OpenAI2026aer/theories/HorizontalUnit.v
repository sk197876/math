(** OpenAI (2026), Lemma 2.9. Construction of the
    horizontal chart on the scaled parameter domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff GaussianHorizontal.

From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From OpenAI2026aer Require Import ParametricField TangentTensor TubeTilt.

From Federer Require Import EuclideanRectangularAdjoint NormRegularityLinearMaps.
From MK2 Require Import HeightProjectorPairings HeightCurvatureSecondForm.
From OpenAI2026aer Require Import GaussianCoordinates HorizontalAssembly HorizontalLift HorizontalProximity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalUnit.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Local Notation BT := (@euclidean_inner_product R m).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation adj := (@euclidean_rectangular_adjoint R m n).

(** Source for [aer_horizontal_unit]: blueprint st:scaling
    and lt:gaussian. The constant for orthonormalisation
    depends only on the two dimensions. The differential
    and its derivative are estimated before changing frame. *)
Theorem aer_horizontal_unit :
  exists C1 : R, 1 <= C1 /\
  forall (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
    (C : V -> Hom V T) (M : T -> J) (l d : R) (Z : J),
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  @is_euclidean_submanifold R n m 2 S ->
  open W -> compact K -> K `<=` A -> norm_class GT GJ A M 1%N ->
  (forall z, W z -> has_norm_differential N NT W phi z (C z)) ->
  (forall y, A y -> has_norm_differential NT N A psi y (M y)) ->
  0 < l -> 0 <= d -> (forall v w, B (Z v) (Z w) = BT v w) ->
  (forall y, K y -> forall v, l*NT v <= 2*N (M y v)) ->
  (forall y, K y -> forall v, N (M y v) <= 2 * l*NT v) ->
  (forall y, K y -> forall v, N (M y v-l *: Z v) <= d * l * NT v) ->
  (forall y, K y -> forall B0, has_norm_differential NT OJ A M y B0 ->
    forall v w, N (B0 v w) <= d * l * NT v * NT w) ->
  exists E : T -> J, aer_gaussian_chart S W A K phi psi C M E
    (fun x => adj (E x)) l (C1*d).
Proof.
have [C1 [c1 near]] := @aer_horizontal_proximity R m n.
exists C1; split=> //.
move=> S W A K phi psi C M l d Z chart surface ow ck ka reg dc dm lp dn
  iso lower upper close second.
pose L x := l^-1 *: M x.
have smooth : norm_class GT GJ A L 1%N := norm_class_scale l^-1 reg.
have range0 := @aer_horizontal_scale_range R m n S W A phi psi C M l chart dc dm lp.
have inj x (ax : A x) : injective (L x) := (range0 x ax).1.
have [E [cl laws]] := @aer_horizontal_assembly R m n A L smooth inj.
have pay := ler_peMl dn c1.
exists E; constructor=> //.
- exact (le_trans dn pay).
- move=> y ky.
  have ay := ka y ky.
  have [_ orth range1] := laws y ay.
  apply: (@aer_horizontal_lift R m n S W A phi psi C M chart surface dc dm y (E y)
    ay orth).
  exact (fun z => iff_trans (range1 z) ((range0 y ay).2 z)).
- move=> y ky v.
  have [gram _ _] := laws y (ka _ ky).
  have eqn w : l *: L y w = M y w.
    by rewrite /L (linZ (hom_eval_linear _)) scalerA mulfV ?gt_eqF // scale1r.
  have small w : N (L y w-Z w) <= d*NT w.
    rewrite -(ler_pM2l lp) -(ger0_norm (ltW lp)) -inner_normZ scalerBr eqn
      (ger0_norm (ltW lp)).
    by rewrite mulrA [l*d]mulrC; exact (close y ky w).
  have le := ler_wpM2l (ltW lp) (near (L y) (E y) Z d dn iso gram small v).
  rewrite -eqn -scalerBr inner_normZ (ger0_norm (ltW lp)).
  by rewrite [C1*d* l]mulrC -mulrA; exact le.
move=> y ky B0 dy v w.
have a := ler_wpM2r (ltW lp) pay.
have b := ler_wpM2r (inner_norm_nonnegative hA v) a.
exact (le_trans (second y ky B0 dy v w) (ler_wpM2r (inner_norm_nonnegative hA w) b)).
Qed.
End HorizontalUnit.
