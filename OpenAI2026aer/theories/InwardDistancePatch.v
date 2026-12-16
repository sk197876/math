(** OpenAI (2026), Lemma 8.1. Restriction to a smaller graph patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

From Federer Require Import TangentIsometryPartialJacobian OrthogonalMaps InnerNormDifferential.
From OpenAI2026aer Require Import InwardChartRadius BaseDistance.

From MK2 Require Import HeightProjectorPairings.
From OpenAI2026aer Require Import NearestTube.
From Federer Require Import NormOpenPreimage NormLinearDomainLaws NormClassZeroTopology
  InnerNormTopologyAdapters InnerConvex MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InwardDistance InwardCorrection ChartRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDistancePatch.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (D Q : set X) (T : set Y).
Hypotheses (od : open D) (zero : D 0) (dq : D `<=` Q) (cq : compact Q)
  (qa : Q `<=` A) (img : psi @` D = T).
Local Notation W0 := (W `&` (phi @^-1` D)).
Local Notation rho := (fun y => N (phi y)).
Local Notation s := (fun y => (rho y)^+2).
Local Notation Tan := (norm_tangent_cone NV T).


(** Source for [aer_inward_geodesic_patch]: blueprint ce:center and
    in:collar. The parameter domain of the smaller patch need
    not be a geodesic ball. *)
Lemma aer_inward_geodesic_patch :
  [ /\ open W0, T = S `&` W0, T `<=` W0 &
    is_norm_coordinate_system GV GN T W0 D phi psi 2%N ].
Proof.
have da := subset_trans dq qa.
have oo := (inner_norm_openP hA D).1 od.
have f := norm_coordinate_class_forward chart.
have ow := @norm_class_zero_open_preimage R V E NV N GV GN W D phi
  (norm_class_continuous f) oo.
have same : T = S `&` W0.
  rewrite -img; apply/seteqP; split.
  - move=> _ [x dx <-].
    have [sy wy] := norm_coordinate_backward_membership chart (da _ dx).
    by split=> //; split=> //; rewrite /preimage /= (norm_coordinate_cancel chart (da _ dx)).
  move=> y [sy [wy dy]]; exists (phi y)=> //.
  exact (norm_coordinate_base_inverse chart sy wy).
have tw : T `<=` W0 by rewrite same; exact: subIsetr.
split=> //.
constructor.
- apply: (@norm_class_open_restriction R V E NV N GV GN W W0 phi 2 (@subIsetl _ _ _) _ f).
  move=> y wy; exact ((norm_domain_interior_neighbourhood GV W0 y).2 (ow y wy)).
- apply: (@norm_class_open_restriction R E V N NV GN GV A D psi 2 da _
    (norm_coordinate_class_backward chart)).
  move=> x dx; exact ((norm_domain_interior_neighbourhood GN D x).2 (oo x dx)).
- by move=> y [_ dy].
- rewrite img; apply/seteqP; split; first by move=> y ty; split=> //; exact: tw.
  exact: subIsetl.
move=> x dx; exact (norm_coordinate_cancel chart (da _ dx)).
Qed.

(** Source for [aer_inward_geodesic_compact]: blueprint in:collar.
    A closed coordinate ball in the smaller patch contains
    all the smaller distance balls. *)
Lemma aer_inward_geodesic_compact :
  exists (K : set Y) e, [ /\ compact K, K `<=` T, 0 < e &
    T `&` [set y | s y < e^+2] `<=` K ].
Proof.
have [_ _ tw ch] := aer_inward_geodesic_patch.
have [e [range sub]] := aer_inward_patch_radius ch zero.
have ep := (andP range).1.
exists (psi @` (@metric_closed_ball R X 0 e)), e; split=> //.
- exact (aer_chart_compact_image ch (@euclidean_closed_metric_ball_compact R m 0 e) sub).
- by move=> _ [x cx <-]; exact (norm_coordinate_backward_membership ch (sub _ cx)).1.
move=> y [ty small]; exists (phi y).
- exact ((@aer_inward_closed R m e (phi y) ep).2 (ltW small)).
exact (norm_coordinate_base_inverse ch ty (tw y ty)).
Qed.

Variable M : E -> H.
Hypotheses (dm : forall x, A x -> has_norm_differential N NV A psi x (M x))
  (cm : norm_class GN GO A M 1%N).
Local Notation g := (fun y => M (phi y) (phi y)).

(** Source for [aer_inward_geodesic_extension]: blueprint
    eq:in:radialfield. Extend the radial vector field before
    shrinking the chart. The cutoff is identically one on the
    image of the compact parameter set. *)
Theorem aer_inward_geodesic_extension :
  exists (Z : V -> V) (DZ : V -> Hom V V),
    [ /\ is_norm_class_one_field NV NV setT Z DZ,
      forall y, T y -> Tan y (Z y) & forall y, T y -> Z y = g y ].
Proof.
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have into y (wy : W y) := norm_coordinate_forward_range chart wy.
have cfM := @norm_class_compose_on R V E H NV N ON GV GN GO W A phi M 1 into cf cm.
have cg := @aer_class_apply R E V N NV GN GV ON GO (op m n) V NV GV W _ _ _ cfM cf.
have [F dF] := (@norm_class_firstP R V V NV NV GV GV W g).1 cg.
have ow : open W.
  apply/(inner_norm_openP hB W).
  rewrite openE=> y wy; apply/(norm_domain_interior_neighbourhood GV _ y).
  exact (norm_class_continuous cf wy).1.
have kw : psi @` Q `<=` W.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).2.
have ck := aer_chart_compact_image chart cq qa.
have [Z [DZ [field agree _]]] := @aer_field_localisation R n W (psi @` Q) set0 g F
  ow ck kw dF (fun _ z => False_rect _ z).
have eval y (ty : T y) : Z y = g y.
  apply: (agree y _).1.
  by rewrite -img in ty; have [x dx <-] := ty; exists x=> //; exact: dq.
exists Z, DZ; split=> // y ty; rewrite (eval y ty).
have [_ _ tw ch] := aer_inward_geodesic_patch.
have [C [M0 [_ _ dc dm0]]] := aer_chart_derivatives ch.
have wy := tw _ ty.
have dy := norm_coordinate_forward_range ch wy.
have [_ _ image] := @aer_chart_tangent R m n T W0 D phi psi ch C M0 dc dm0 _ dy.
rewrite (norm_coordinate_base_inverse ch ty wy) in image.
have old := @dm _ (@qa _ (@dq _ dy)).
have d := norm_differential_restrict (subset_trans dq qa)
  (norm_differential_interior (dm0 _ dy)) old.
rewrite image; exists (phi y)=> //.
by rewrite (norm_differential_unique GN GV (dm0 _ dy) d).
Qed.
End InwardDistancePatch.
