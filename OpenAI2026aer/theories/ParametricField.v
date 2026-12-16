(** OpenAI (2026), Lemmas 2.9 and 2.10. A tangent field with
    prescribed components on the full parameter domain. *)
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
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From Federer Require Import ProductInnerDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ParametricField.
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
Variables (S W : set X) (A : set Y) (phi : V -> T) (psi : T -> V).
Hypothesis chart : is_norm_coordinate_system GN GT S W A phi psi 2%N.
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R m n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Variables (C : V -> Hom V T) (M : T -> J).
Hypotheses (cm : norm_class GT GJ A M 1%N)
  (dc : forall z, W z -> has_norm_differential N NT W phi z (C z))
  (dm : forall y, A y -> has_norm_differential NT N A psi y (M y)).
Variables (K : set Y) (a : T -> T).
Local Notation patch := (psi @` K).
Hypotheses (ow : open W) (ck : compact K) (ka : K `<=` A)
  (ca : norm_class GT GT setT a 1%N)
  (off : forall y, ~ K y -> a y = 0).

(** Source for [aer_parametric_field]: blueprint lt:gaussian.
    Extend the field from the chart, keeping the values at all
    points of the chart on the reference manifold. *)
Theorem aer_parametric_field :
  exists (g : V -> V) (D : V -> H),
    [ /\ is_norm_class_one_field N N setT g D,
      forall z, S z -> ~ patch z -> g z = 0,
      forall z, S z -> Tan z (g z) &
      forall y, A y -> g (psi y) = M y (a y) ].
Proof.
pose b z := M (phi z) (a (phi z)).
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have into z (wz : W z) := norm_coordinate_forward_range chart wz.
have dM := @norm_class_compose_on R V T J N NT OJ GN GT GJ W A
  phi M 1 into cf cm.
have da := @norm_class_compose_on R V T T N NT NT GN GT GT W setT
  phi a 1 (fun _ _ => I) cf ca.
have cb := @aer_class_apply R T V NT N GT GN OJ GJ op V N GN W _ _ _ dM da.
have [L dl] := (@norm_class_firstP R V V N N GN GN W b).1 cb.
have cp := aer_chart_compact_image chart ck ka.
have pw : patch `<=` W.
  by move=> _ [y ky <-]; exact (norm_coordinate_backward_membership chart (@ka y ky)).2.
have outside z (sz : S z) (wz : W z) (nz : ~ patch z) : b z = 0.
  have nk : ~ K (phi z).
    by move=> kz; apply: nz; exists (phi z)=> //; exact (norm_coordinate_base_inverse chart sz wz).
  by rewrite /b (off nk) (lin0 (hom_linear _)).
have [g [D [field agree zero]]] := aer_field_localisation ow cp pw dl outside.
have rep y (ay : A y) : g (psi y) = M y (a y).
  case: (pselect (patch (psi y)))=> my.
  - by rewrite (agree _ my).1 /b (norm_coordinate_cancel chart ay).
  have nk : ~ K y by move=> ky; apply: my; exists y.
  by rewrite (zero _ (norm_coordinate_backward_membership chart ay).1 my)
    (off nk) (lin0 (hom_linear _)).
exists g,D; split=> // z sz.
case: (pselect (patch z))=> pz.
- move: pz=> [y ky <-]; have ay := @ka _ ky.
  have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm y ay.
  rewrite (rep _ ay) image; by exists (a y).
rewrite (zero _ sz pz).
move=> eps ep; exists z, 1; split=> //; split; first exact: ltr01.
by rewrite subrr scale1r subr0 inner_norm0.
Qed.
(** Source for [aer_parametric_field_derivative]: blueprint lt:gaussian.
    Differentiate along the parametrisation. The formula only
    involves values of the extended field on the surface. *)
Theorem aer_parametric_field_derivative (g : V -> V) (y : Y)
    (D : H) (L : Hom T T) (B0 : Hom T J) :
  (forall z, A z -> g (psi z) = M z (a z)) -> A y ->
  has_norm_differential N N setT g (psi y) D ->
  has_norm_differential NT NT setT a y L ->
  has_norm_differential NT OJ A M y B0 ->
  forall v, D (M y v) = B0 v (a y) + M y (L v).
Proof.
move=> rep ay dg da dM v.
have interior := (norm_class_continuous cm ay).1.
have da' := @norm_differential_restrict R T T NT NT setT A a y L
  (fun _ _ => I) interior da.
have dg' := @norm_differential_compose_on R T V V NT N N GT GN GN A setT
  psi g y _ _ (fun _ _ => I) (dm ay) dg.
have [Z [dz rule]] := @aer_apply_differential R T V NT N GT GN OJ GJ op
  T NT GT A M a y _ _ dM da'.
have same := norm_differential_domain_agreement GT rep dg'.
by rewrite -rule -(hom_compE D (M y)) (norm_differential_unique GT GN same dz).
Qed.
End ParametricField.
