(** OpenAI (2026), Proposition 7.3. Nearest points to a graph with a quadratic remainder *)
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

From Federer Require Import NormedCurveDerivativeUP NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormBoundedBilinearUP InnerCauchy.
From OpenAI2026aer Require Import InwardIsometry.
From Federer Require Import OrthogonalInjectionSpaces.
From OpenAI2026aer Require Import InwardSecondOrder.
From Federer Require Import CriticalManifoldClassLaws RelativeClassUP.
From OpenAI2026aer Require Import TangentRegularity VariationContinuity
  InwardAcceleration InwardGauss InwardSecondProjection.
From Federer Require Import ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousMultilinearBilinearLift
  NormRegularityDerivativeField.
From Federer Require Import NormDifferentialConvexBound NormedPrimitiveCell
  NormOpenDomainLaws NormDifferentialChain NormHigherCurveDerivativeUP.
From Federer Require Import NormDiffeomorphismUP NormDiffeomorphismSourceRestriction.
From Federer Require Import NormDifferentialSubtraction InnerClosedBallConvex
  LipschitzUP NormOpenDomainLaws EuclideanOwnNormCompleteness.
From OpenAI2026aer Require Import InwardGaugeLipschitz.
From Federer Require Import WhitneyNearestCenters InnerNearestUP NormalConeUP
  MetricLipschitzCompactImage.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity NearestPointNormal.
From OpenAI2026aer Require Import ContactNearest.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedNearestPoint.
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
Local Notation H1 := (Hom V V).
Local Notation OV := (@euclidean_operator_norm R n n).
Local Notation G1 := (@euclidean_operator_norm_is_norm R n n).
Local Notation B0 := (@euclidean_inner_product R m).




Variables (psi : E -> V) (M : E -> H) (r L : R).
Local Notation cb := (@metric_closed_ball R X 0 r).
Local Notation ob := (@metric_open_ball R X 0 r).
Local Notation S := (psi @` ob : set Y).
Local Notation C := (@closure Y S).
Local Notation p := (@federer1959_nearest_point R n C).
Local Notation nearest := (@is_inner_nearest R V B hB).
Hypotheses (rp : 0 < r) (lp : 0 < L)
  (lip : @is_metric_lipschitz_bound R X Y cb psi 2)
  (rev : forall a b, cb a -> cb b -> N (a-b) <= NV (psi a-psi b))
  (tan : forall a, ob a -> forall v, norm_tangent_cone NV S (psi a) (M a v))
  (rem : forall a b, cb a -> cb b ->
    NV (psi b-psi a-M a (b-a)) <= L*N (b-a)^+2).


(** Source for [aer_glued_projection_domain]: blueprint ce:center,
    eq:ce:geometry. The first strict inequality puts every
    minimiser inside the graph and the second controls the
    product of the height and the quadratic remainder constant. *)
Definition aer_glued_projection_domain :=
  [set x : Y | exists u, ob u /\ N u+2*NV (x-psi u) < r /\ L*NV (x-psi u) < 1/16].
Local Notation U := aer_glued_projection_domain.

(** Source for [aer_glued_nearest_parameter]: blueprint ce:center,
    eq:ce:geometry. The closed parameter ball has compact image.
    Its boundary is too far away to contain a minimiser. *)
Lemma aer_glued_nearest_parameter x y :
  U x -> nearest x C y -> exists a, [ /\ ob a, psi a = y & L*NV (x-y) <= 1/16 ].
Proof.
move=> [u [ou [near low]]] close.
have ku : cb u := ltW ou.
have compact0 := @metric_lipschitz_compact_image R X Y cb psi
  (@euclidean_closed_metric_ball_compact R m 0 r)
  (ex_intro _ 2 (conj (ltac:(by rewrite ltr0n) : 0 < (2:R)) lip)).
have closed0 := compact_closed (@metric_hausdorff R Y) compact0.
have sub : C `<=` (psi @` cb).
  rewrite ((@closure_id Y _).1 closed0); apply: closureS.
  by move=> _ [a oa <-]; exists a; first exact (ltW oa).
have [a ca ey] := sub y (inner_nearest_member_law close).
have point : C (psi u) by apply: subset_closure; exists u.
have dist := inner_nearest_minimal_law close point.
exists a; split=> //; last exact (le_trans (ler_wpM2l (ltW lp) dist) (ltW low)).
have gap := @rev _ _ ca ku.
have tri := inner_norm_triangle hB (y-x) (x-psi u).
rewrite addrA subrK -[NV (y-x)]inner_normN opprB in tri.
rewrite ey in gap.
have norm0 := inner_norm_triangle hA (a-u) u; rewrite subrK in norm0.
rewrite /metric_open_ball /= (metric_sym (0:X)) inner_metric_distanceE subr0.
apply: le_lt_trans _ near.
apply: le_trans norm0 _.
rewrite [N u+_]addrC.
apply: lerD; last exact: le_refl.
apply: le_trans (le_trans gap tri) _.
by rewrite mulrC mulr_natr mulr2n; exact (lerD dist (le_refl _)).
Qed.

(** Source for [aer_glued_nearest_pair]: blueprint ce:center
    and ce:failed. The chord estimate applies on the whole
    parameter ball. In particular it compares minimisers at
    two points of a tube without assuming the tube is convex. *)
Lemma aer_glued_nearest_pair x y a b :
  U x -> U y -> nearest x C a -> nearest y C b -> NV (a-b) <= 64*NV (x-y).
Proof.
move=> ux uy hx hy.
have [s [os es thin]] := aer_glued_nearest_parameter ux hx.
have [t [ot et _]] := aer_glued_nearest_parameter uy hy.
have cs : cb s := ltW os.
have ct : cb t := ltW ot.
have tau : B (x-a) (M s (t-s)) <= 0.
  have near : nearest x S a.
    split; first by exists s.
    move=> z sz; exact (inner_nearest_minimal_law hx (subset_closure sz)).
  apply: (federer1959_nearest_point_normal near).
  by rewrite -es; exact (@tan s os _).
have le := lip.2 _ _ ct cs.
rewrite !inner_metric_distanceE et es in le.
have ge := @rev _ _ ct cs; rewrite et es in ge.
have lower : N (t-s)/2 <= NV (b-a).
  by have := inner_norm_nonnegative hA (t-s); lra.
have err := @rem _ _ cs ct; rewrite et es expr2 mulrA in err.
have bound := @aer_contact_nearest_position R n x y a b (M s (t-s)) (N (t-s)) L
  (inner_norm_nonnegative hA _) thin lower le tau err
  (inner_nearest_minimal_law hy (inner_nearest_member_law hx)).
by rewrite -inner_normN opprB; lra.
Qed.

(** Source for [aer_glued_nearest]: blueprint ce:center,
    eq:ce:geometry. Uniqueness follows by applying the chord
    bound at two copies of the same point. *)
Theorem aer_glued_nearest :
  [ /\ U `<=` federer1959_unp C, (forall x, U x -> S (p x)) &
    @is_metric_lipschitz_bound R Y Y U p 64 ].
Proof.
have member : C (psi 0).
  apply: subset_closure; exists 0=> //; by rewrite /metric_open_ball /= mdistxx.
have unp : U `<=` federer1959_unp C.
  move=> x ux.
  have [a ha] := @whitney_nearest_point_exists R n C (@closed_closure Y S)
    (ex_intro _ (psi 0) member) x.
  exists a; split=> // b hb.
  have le := aer_glued_nearest_pair ux ux hb ha.
  rewrite subrr inner_norm0 mulr0 in le.
  by apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hB) eq_le inner_norm_nonnegative andbT.
split=> //.
- move=> x ux.
  have [a [oa ea _]] := aer_glued_nearest_parameter ux
    (federer1959_nearest_point_specification (unp _ ux)).1.
  by exists a.
split; first by rewrite ler0n.
move=> x y ux uy; rewrite !inner_metric_distanceE.
exact (aer_glued_nearest_pair ux uy (federer1959_nearest_point_specification (unp _ ux)).1
  (federer1959_nearest_point_specification (unp _ uy)).1).
Qed.
End GluedNearestPoint.
