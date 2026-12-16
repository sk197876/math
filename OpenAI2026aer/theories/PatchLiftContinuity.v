(** OpenAI (2026), Lemma 2.9. Continuity of the local test
    on the bundle, with the tangent plane retained. *)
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

From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

From OpenAI2026aer Require Import ParametricDivergence RadiusSquare GaussianField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PatchLiftContinuity.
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
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V).
Hypothesis chart : is_norm_coordinate_system GN GT S W A phi psi 2%N.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation patch := (psi @` K).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Hypotheses (ck : compact K) (ka : K `<=` A).
Local Notation back := (aer_chart_lift phi psi K).
Variables (Z : topologicalType) (p : Z -> X).
Hypotheses (cp : continuous p) (into : forall z, S (p z)).

(** Source for [aer_patch_lift_on]: blueprint eq:st:coordinates.
    The lift agrees with composition on the chart, including
    points away from the support of the multiplier. *)
Lemma aer_patch_lift_on (f : Y -> R) :
  (forall y, ~ K y -> f y = 0) ->
  forall z, S z -> W z -> back f z = f (phi z).
Proof.
move=> off z sz wz.
case: (pselect (patch z))=> pz; first exact (aer_chart_lift_on _ _ pz).
have nk : ~ K (phi z).
  by move=> ky; apply: pz; exists (phi z)=> //; exact (norm_coordinate_base_inverse chart sz wz).
by rewrite (aer_chart_lift_off _ _ pz) (off _ nk).
Qed.

(** Source for [aer_patch_lift_continuous]: blueprint lt:new-chart-tail.
    Continuity is asserted along the base map. *)
Theorem aer_patch_lift_continuous (f : Y -> R) :
  continuous (f : Y -> line) -> (forall y, ~ K y -> f y = 0) ->
  continuous (fun z => (back f (p z) : line)).
Proof.
move=> cf off z U hu.
case: (pselect (patch (p z)))=> pz.
- have wz : W (p z).
    by move: pz=> [y ky <-]; exact (norm_coordinate_backward_membership chart (@ka _ ky)).2.
  have cw := norm_class_continuous (norm_coordinate_class_forward chart).
  have near : nbhs (p z) W.
    have [r [rp ball]] := (cw (p z) wz).1.
    apply: (proj2 (metricType_numDomainType.nbhs_mdistP (p z) _)).
    exists r=> // v zv; rewrite -[v](subrK (p z)) addrC; apply: ball.
    by move: zv; rewrite /= inner_metric_distanceE -opprB inner_normN.
  rewrite (aer_chart_lift_on _ _ pz) in hu.
  have hh := @aer_euclidean_class_continuous R n m W phi (p z) cw wz _
    (cf (phi (p z)) U hu).
  have hi : nbhs (p z) (phi @^-1` (f @^-1` U)) := hh.
  have hi' : nbhs z (p @^-1` (W `&` (phi @^-1` (f @^-1` U)))) :=
    @cp z _ (@filterI _ _ (nbhs_filter _) _ _ near hi).
  change (nbhs z [set t | U (back f (p t))]).
  apply: (filterS _ hi')=> t [wt ht].
  change (U (back f (p t))).
  by rewrite (aer_patch_lift_on off (into t) wt).
have cl := compact_closed (@metric_hausdorff R X) (aer_chart_compact_image chart ck ka).
have near := open_nbhs_nbhs (conj (closed_openC cl) pz).
have nz : nbhs z (p @^-1` (~` patch)) := @cp z _ near.
change (nbhs z [set t | U (back f (p t))]).
apply: (filterS _ nz)=> t nt.
change (U (back f (p t))).
rewrite (aer_chart_lift_off _ _ nt) -(aer_chart_lift_off phi f pz).
exact (nbhs_singleton hu).
Qed.
Variables (E : T -> J) (x : Y) (s : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R m n)).
Local Notation u := (aer_gaussian_direction x s).

(** Source for [aer_chart_direction_extension]: blueprint lt:gaussian.
    The frame vector E u has a continuous extension from the
    compact patch. It occurs multiplied by the localised kernel. *)
Theorem aer_chart_direction_extension :
  open W -> norm_class GT GJ A E 1%N ->
  exists v : X -> X, continuous v /\ forall y, K y -> v (psi y) = E y (u y).
Proof.
move=> ow ce.
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have into' z (wz : W z) := norm_coordinate_forward_range chart wz.
have cu : norm_class GT GT setT u 1%N :=
  norm_class_scale s^-1 ((aer_displacement_smooth x).1 1%N).
have de := @norm_class_compose_on R V T J N NT OJ GN GT GJ W A
  phi E 1 into' cf ce.
have du := @norm_class_compose_on R V T T N NT NT GN GT GT W setT
  phi u 1 (fun _ _ => I) cf cu.
have cb := @aer_class_apply R T V NT N GT GN OJ GJ op V N GN W _ _ _ de du.
have [L dl] := (@norm_class_firstP R V V N N GN GN W _).1 cb.
have cc := aer_chart_compact_image chart ck ka.
have pw : patch `<=` W.
  by move=> _ [y ky <-]; exact (norm_coordinate_backward_membership chart (@ka y ky)).2.
have [v [D [dv agree _]]] := @aer_field_localisation R n W patch set0 _ L
  ow cc pw dl (ltac:(by move=> z [])).
exists v; split.
- move=> z; exact (@aer_euclidean_class_continuous R n n setT v z
    (norm_class_continuous ((@norm_class_firstP R V V N N GN GN setT v).2
      (ex_intro _ _ dv))) I).
move=> y ky; have py : patch (psi y) by exists y.
by rewrite (agree _ py).1 (norm_coordinate_cancel chart (@ka y ky)).
Qed.
End PatchLiftContinuity.
