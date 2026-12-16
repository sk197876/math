(** OpenAI (2026), Lemma 2.9. Horizontal lifts
    obtained from the differential in unit coordinates. *)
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

From Federer Require Import AdjointLaws EuclideanRectangularAdjoint NormRegularityLinearMaps.
From MK2 Require Import HeightProjectorPairings HeightCurvatureSecondForm.
From OpenAI2026aer Require Import GaussianCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalLift.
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
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M : T -> J) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).


Local Notation BT := (@euclidean_inner_product R m).
Local Notation adj := (@euclidean_rectangular_adjoint R m n).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (surface : @is_euclidean_submanifold R n m 2 S)
  (dc : forall z, W z -> has_norm_differential N NT W phi z (C z))
  (dm : forall y, A y -> has_norm_differential NT N A psi y (M y)).

(** Source for [aer_horizontal_lift]: blueprint lt:gaussian.
    The adjoint of the orthonormal lift vanishes on the
    normal space and is the inverse on the tangent space. *)
Theorem aer_horizontal_lift (y : Y) (E : J) :
  A y -> (forall v w, B (E v) (E w) = BT v w) ->
  (forall z, (exists v, E v = z) <-> (exists v, M y v = z)) ->
  forall Q : G, P Q = tau (psi y) -> aer_horizontal_frame Q E (adj E).
Proof.
move=> ay iso image Q eqn.
have sy := (norm_coordinate_backward_membership chart ay).1.
have [_ _ span] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm y ay.
have fixed v : P Q (E v) = E v.
  rewrite eqn; apply: (height_projector_fixed surface sy).
  rewrite span; have [u hit] := (image (E v)).1 (ex_intro _ v erefl).
  by exists u.
constructor; first exact iso.
- move=> v; apply: (inner_vectors_ext hA)=> u.
  by rewrite euclidean_rectangular_adjoint_pairing iso.
move=> z.
have proj := aer_tangent_range surface z sy.
rewrite span -eqn in proj.
have [v _ ev] := proj.
have [w ew] := (image (P Q z)).2 (ex_intro _ v ev).
have hit : adj E z = w.
  apply: (inner_vectors_ext hA)=> u.
  by rewrite euclidean_rectangular_adjoint_pairing -iso ew
    -(orthogonal_projector_symmetric (projection_grassmannP Q)) fixed.
by rewrite hit ew.
Qed.

Local Notation L y := (l^-1 *: M y).
Hypothesis lp : 0 < l.

(** Source for [aer_horizontal_scale_range]: blueprint st:scaling.
    Dividing the differential by the scale preserves
    its range and its injectivity. *)
Lemma aer_horizontal_scale_range y :
  A y -> injective (L y) /\
    forall z, (exists v, L y v = z) <-> (exists v, M y v = z).
Proof.
move=> ay.
have [inverse _ _] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm y ay.
have eval v : L y v = l^-1 *: M y v by rewrite (linZ (hom_eval_linear _)).
split.
- move=> v w; rewrite !eval=> eqn; apply: (can_inj inverse).
  have := congr1 (fun z => l *: z) eqn.
  by rewrite !scalerA mulfV ?gt_eqF // !scale1r.
move=> z; split.
- move=> [v <-]; exists (l^-1 *: v).
  by rewrite eval (linZ (hom_linear _)).
move=> [v <-]; exists (l *: v).
by rewrite eval (linZ (hom_linear _)) scalerA mulVf ?gt_eqF // scale1r.
Qed.
End HorizontalLift.
