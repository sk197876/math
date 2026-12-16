(** OpenAI (2026), Lemma 2.9 and Proposition 4.3.
    The metric error on an inherited chart. *)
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

From Federer Require Import NormClassOneLaws NormRegularityOperations
  NormDifferentialLocal CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact
  NormAffineDilationDifferentials.
From OpenAI2026aer Require Import BaseDilation DilationJacobian SeparationDilation
  HorizontalUnit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalScaling.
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
Local Notation J := (Hom T V).

Local Notation BT := (@euclidean_inner_product R m).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation adj := (@euclidean_rectangular_adjoint R m n).

Local Notation cb := (@metric_closed_ball R Y).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R m n)).
Local Notation unit := (cb 0 4).

(** Source for [aer_horizontal_polarisation]: blueprint
    eq:st:centre. Polarise the equality of norms. *)
Lemma aer_horizontal_polarisation (I : J) :
  (forall v, N (I v) = NT v) -> forall v w, B (I v) (I w) = BT v w.
Proof.
move=> iso v w.
have diag z : B (I z) (I z) = BT z z
  by rewrite -(inner_norm_sqr hB) -(inner_norm_sqr hA) iso.
have sum := diag (v+w).
rewrite (linD (hom_linear _)) (bilDl (inner_bilinear hB)) !(bilDr (inner_bilinear hB))
  (bilDl (inner_bilinear hA)) !(bilDr (inner_bilinear hA))
  (inner_symmetric hB (I w) (I v)) (inner_symmetric hA w v) !diag in sum.
by lra.
Qed.

Section Outer.
Variables (y : Y) (l : R).
Local Notation F := (aer_base_dilation y l).
Local Notation F1 := (aer_base_inverse y l).

(** Source for [aer_horizontal_outer]: blueprint st:scaling.
    The closed ball of radius four maps onto the
    fourfold enlargement of the working ball. *)
Lemma aer_horizontal_outer : 0 < l -> F @` unit = cb y (4 * l).
Proof.
move=> lp; rewrite (@aer_separation_dilation_closed R m y l lp 0 4).
by rewrite /aer_base_dilation scaler0 add0r mulrC.
Qed.
End Outer.

(** Source for [aer_horizontal_scaling]: blueprint
    eq:st:chart-bound, st:scaling and lt:gaussian.
    The second derivative gains the square of l.
    The angle with the initial isometry involves
    the original radius p. *)
Theorem aer_horizontal_scaling :
  exists C1 : R, 1 <= C1 /\
  forall (S W : set X) (A : set Y) (phi : V -> T) (psi : T -> V)
    (C : V -> Hom V T) (M : T -> J) (y : Y) (l k p : R) (I : J) (Z : set Y),
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  @is_euclidean_submanifold R n m 2 S ->
  open W -> norm_class GT GJ A M 1%N ->
  (forall z, W z -> has_norm_differential N NT W phi z (C z)) ->
  (forall z, A z -> has_norm_differential NT N A psi z (M z)) ->
  0 < l -> l <= p -> 0 <= k -> compact Z -> aer_base_dilation y l @` Z `<=` A ->
  (forall v, N (I v) = NT v) ->
  (forall z, (aer_base_dilation y l @` Z) z -> forall v, NT v/2 <= N (M z v) /\ N (M z v) <= 2*NT v) ->
  (forall z, (aer_base_dilation y l @` Z) z -> forall v, N (M z v-I v) <= k*(4* p)*NT v) ->
  (forall z D, has_norm_differential NT OJ A M z D ->
    forall v, OJ (D v) <= k*NT v) ->
  let F := aer_base_dilation y l in let G := aer_base_inverse y l in
  exists E : T -> J, aer_gaussian_chart S W (F @^-1` A) Z
    (G \o phi) (psi \o F) (fun u => l^-1 *: C u) (fun z => l *: M (F z)) E
    (fun z => adj (E z)) l (C1*(k*(4* p))).
Proof.
have [C1 [c1 law]] := @aer_horizontal_unit R m n.
exists C1; split=> //.
move=> S W A phi psi C M y l k p I Z chart surface ow reg dc dm lp pl kn compact0 room iso
  metric close slope F G.
have ln := ltW lp.
have pn := le_trans ln pl.
have dn := mulr_ge0 kn (mulr_ge0 (ler0n R 4) pn).
have sub z (uz : Z z) : (F @` Z) (F z) by exists z.
have face : Z `<=` F @^-1` A by move=> z uz; exact (room _ (sub _ uz)).
have sys := aer_base_coordinate_system y lp chart.
have cw z (wz : W z) := aer_base_inverse_differential GT GN y l (@dc z wz).
have fw z (az : (F @^-1` A) z) := aer_base_preimage_differential GT GN (@dm (F z) az).
have eqn := ger0_norm ln.
apply: (law _ _ _ _ _ _ _ _ _ _ _ sys surface ow compact0 face
  (aer_dilation_derivative_class y l reg) cw fw lp dn (aer_horizontal_polarisation iso)).
- move=> z uz v; have lo := (metric _ (sub _ uz) v).1.
  rewrite hom_scaleE inner_normZ eqn mulrCA (ler_pM2l lp); by lra.
- move=> z uz v; rewrite hom_scaleE inner_normZ eqn -mulrA mulrCA (ler_pM2l lp).
  exact (metric _ (sub _ uz) v).2.
- move=> z uz v; rewrite hom_scaleE -scalerBr inner_normZ eqn
    [k*_* l]mulrC -mulrA (ler_pM2l lp).
  exact (close _ (sub _ uz) v).
move=> z uz D dz v w.
have [B0 cb0] := (@norm_class_firstP R T J NT OJ GT GJ A M).1 reg.
have d0 := norm_class_one_differential cb0 (face _ uz).
have d1 := @aer_dilation_second_differential R m n y l A M z _ d0.
rewrite (norm_differential_unique GT GJ dz d1) !hom_scaleE !inner_normZ eqn.
have size : l <= 4* p by lra.
have small : N (B0 (F z) v w) <= k*NT v*NT w :=
  le_trans (norm_operator_bound (op _) w) (ler_wpM2r (inner_norm_nonnegative hA w)
    (slope _ _ d0 v)).
rewrite [k*_* l]mulrC -!mulrA (ler_pM2l lp).
apply: (le_trans (ler_wpM2l ln small)).
rewrite -!mulrA [l*_]mulrCA [4*(_*_)]mulrA.
exact (ler_wpM2l kn (ler_wpM2r (mulr_ge0 (inner_norm_nonnegative hA v)
  (inner_norm_nonnegative hA w)) size)).
Qed.
End HorizontalScaling.
