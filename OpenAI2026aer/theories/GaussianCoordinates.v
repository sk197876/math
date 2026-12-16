(** OpenAI (2026), Lemmas 2.9 and 2.10. The coordinate
    hypotheses on the support of the Gaussian tests. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianCoordinates.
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
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).

(** Source for [aer_gaussian_chart]: blueprint st:scaling and
    lt:gaussian. The map psi is the parametrisation after the
    change of scale. Its differential M and the horizontal frame E
    are compared on the compact set K containing the cut-off.
    One can take d equal to four times the product of the chart
    bound and l, and zero on an isometric affine chart. *)
Record aer_gaussian_chart : Prop := {
  aer_gaussian_coordinates : is_norm_coordinate_system GN GT S W A phi psi 2%N;
  aer_gaussian_neighbourhood : open W;
  aer_gaussian_compact : compact K;
  aer_gaussian_domain : K `<=` A;
  aer_gaussian_regular : norm_class GT GJ A M 1%N;
  aer_gaussian_frame_class : norm_class GT GJ A E 1%N;
  aer_gaussian_inverse : forall z, W z -> has_norm_differential N NT W phi z (C z);
  aer_gaussian_map : forall y, A y -> has_norm_differential NT N A psi y (M y);
  aer_gaussian_scale : 0 < l;
  aer_gaussian_deviation : 0 <= d;
  aer_gaussian_frame : forall y, K y -> forall Q : G, P Q = tau (psi y) ->
    aer_horizontal_frame Q (E y) (F y);
  aer_gaussian_lower : forall y, K y -> forall v, l*NT v <= 2*N (M y v);
  aer_gaussian_upper : forall y, K y -> forall v, N (M y v) <= 2 * l*NT v;
  aer_gaussian_centred : forall y, K y -> forall v,
    N (M y v - l *: E y v) <= d * l * NT v;
  aer_gaussian_second : forall y, K y -> forall B0,
    has_norm_differential NT OJ A M y B0 -> forall v w,
    N (B0 v w) <= d * l * NT v * NT w
}.

Hypothesis geo : aer_gaussian_chart.
Local Notation chart := (aer_gaussian_coordinates geo).

(** Source for [aer_gaussian_patch]: blueprint lt:new-chart-tail.
    The support of the field lies in a compact subset of S. *)
Lemma aer_gaussian_patch : compact (patch : set X) /\ patch `<=` S.
Proof.
split; first exact (aer_chart_compact_image chart (aer_gaussian_compact geo)
  (aer_gaussian_domain geo)).
move=> _ [y ky <-].
exact (norm_coordinate_backward_membership chart (aer_gaussian_domain geo ky)).1.
Qed.

(** Source for [aer_gaussian_metric]: blueprint lt:gaussian.
    The chart differential maps onto the tangent plane by
    Federer (1969), 3.1.22, p. 236. *)
Lemma aer_gaussian_metric (surface : @is_euclidean_submanifold R n m 2 S)
    (y : Y) (Q : G) :
  K y -> P Q = tau (psi y) -> aer_horizontal_chart Q (E y) l d (M y).
Proof.
move=> ky eqn; constructor.
- exact (aer_gaussian_scale geo).
- exact (aer_gaussian_deviation geo).
- exact (aer_gaussian_lower geo ky).
- exact (aer_gaussian_upper geo ky).
- exact (aer_gaussian_centred geo ky).
move=> w.
have ay := aer_gaussian_domain geo ky.
have sy := (norm_coordinate_backward_membership chart ay).1.
have tan := aer_tangent_range surface w sy.
have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M
  (aer_gaussian_inverse geo) (aer_gaussian_map geo) y ay.
rewrite image in tan; have [v _ eq] := tan.
by exists v; rewrite eqn.
Qed.
Variable surface : @is_euclidean_submanifold R n m 2 S.
Variables (x : Y) (s : R) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W0 := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Local Notation err y := (6*d*W0 y + 4*tail y).
Local Notation H0 := (@aer_horizontal_test R n m S).
Local Notation test := (@aer_tilt_test R n m S).

(** Source for [aer_lifted_gaussian]: blueprint lt:gaussian.
    The two comparison errors vanish on the working set when
    the chart is isometric and affine. *)
Record aer_lifted_gaussian (g : V -> V) (D : V -> H) : Prop := {
  aer_gaussian_field_class : is_norm_class_one_field N N setT g D;
  aer_gaussian_field_off : forall z, S z -> ~ patch z -> g z = 0;
  aer_gaussian_tangent : forall z, S z -> Tan z (g z);
  aer_gaussian_components : forall y, A y -> g (psi y) = M y (field y);
  aer_gaussian_field_estimates : forall y, K y ->
    [ /\ N (g (psi y)) <= 2 * l*W0 y,
      ON (H0 D (psi y)) <= W0 y + err y,
      `|IP (D (psi y)) (tau (psi y)) + rate y| <= n%:R * err y &
      forall Q : G, P Q = tau (psi y) -> forall B0 : G,
        `|test D (psi y) B0 -
          gg y * (aer_tilt Q B0 - aer_radial_defect B0 (E y (u y)))| <=
            err y * aer_tilt Q B0 ]
}.

(** Source for [aer_lifted_gaussian_exists]: blueprint lt:gaussian,
    construction of the physical field and its first derivative. *)
Theorem aer_lifted_gaussian_exists :
  exists g D, aer_lifted_gaussian g D.
Proof.
have ca := aer_cutoff_field_class s cut.
have outside y (ny : ~ K y) : field y = 0.
  by rewrite /aer_cutoff_field (aer_cutoff_outside cut ny).1 scale0r.
have [g [D [dg off tang rep]]] := aer_parametric_field chart
  (aer_gaussian_regular geo) (aer_gaussian_inverse geo) (aer_gaussian_map geo)
  (aer_gaussian_neighbourhood geo) (aer_gaussian_compact geo) (aer_gaussian_domain geo)
  ca outside.
exists g,D; constructor=> // y ky.
have ay := aer_gaussian_domain geo ky.
have sy := (norm_coordinate_backward_membership chart ay).1.
have [L dl] := (@norm_class_firstP R T T NT NT GT GT setT _).1 ca.
have [B0 dM] := (@norm_class_firstP R T J NT OJ GT GJ A _).1 (aer_gaussian_regular geo).
have da := norm_class_one_differential dl (a:=y) I.
have dmy := norm_class_one_differential dM ay.
have rule := aer_parametric_field_derivative (aer_gaussian_regular geo)
  (aer_gaussian_map geo) rep ay (norm_class_one_differential dg I) da dmy.
have block (Q : G) (eq : P Q = tau (psi y)) :=
  aer_gaussian_horizontal (aer_gaussian_frame geo ky eq)
    (aer_gaussian_metric surface ky eq) sp s1 cut da (aer_gaussian_second geo ky dmy) rule.
destruct (block (aer_tangent_plane surface sy) (aer_tangent_planeE surface sy))
  as [len op div unused].
rewrite (rep y ay).
split=> //.
move=> Q eq B1; destruct (block Q eq) as [_ _ _ stress].
rewrite /aer_tilt_test /aer_horizontal_test -eq.
exact (stress B1).
Qed.
End GaussianCoordinates.
