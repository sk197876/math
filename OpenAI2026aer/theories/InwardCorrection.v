(** OpenAI (2026), Lemma 8.1. The thin correction field in a normal coordinate chart. *)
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
  FieldLocalisation CoordinateGradient TangentTensor InwardCompactBounds InwardChartTrace InwardChartBounds
  InwardPoint InwardChartRadius InwardMultiplier InwardGradient InwardRank InwardDecomposition
  InwardCollarDepth InwardCutoffProfile MeanCutoff RadialKernel RadialWeights
  ScalarHorizontal BaseDistance VariationContinuity ChartLocal InwardChartPatch.
From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP.
From Federer Require Import HomOperatorNorm HomNormBound.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext EuclideanClosedSupportTubeNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCorrection.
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
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho)
  (centre : A 0) (ow : open W).
Local Notation closed r := (@metric_closed_ball R X 0 r).
Local Notation ball r := [set x : E | N x^+2 < r^+2].
Local Notation Tan y := (norm_tangent_cone NV S y).


(** Source for [aer_inward_closed]: blueprint in:collar.
    The coordinate ball is also described by the square of
    the norm. *)
Lemma aer_inward_closed (r : R) x :
  0 < r -> (closed r x <-> N x^+2 <= r^+2).
Proof.
move=> rp.
by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0
  (ler_sqr (inner_norm_nonnegative hA _) (ltW rp)).
Qed.

(** Source for [aer_inward_patch_radius]: blueprint in:collar.
    Fix the compact chart patch before selecting the radii of
    the two collars. *)
Lemma aer_inward_patch_radius :
  exists t : R, 0 < t <= 1 /\ closed t `<=` A.
Proof.
have [r [rp inner]] := (norm_class_continuous (norm_coordinate_class_backward chart) centre).1.
pose t := Num.min 1 (r/2).
have t0 : 0 < t by rewrite /t lt_min ltr01 /=; lra.
have t1 : t <= 1 by rewrite /t ge_min lexx.
have tr : t <= r/2 by rewrite /t ge_min lexx orbT.
exists t; split; first by rewrite t0 t1.
move=> x kx.
rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0 in kx.
have nx : N x < r by lra.
by have ax := inner _ nx; rewrite add0r in ax.
Qed.

(** Source for [aer_inward_patch_outside]: blueprint eq:in:thinmass.
    On the surface the complement of the compact chart ball
    carries zero weight. *)
Lemma aer_inward_patch_outside (r : R) :
  0 < r -> (forall y, S y -> ~ W y -> r^+2 <= s y) ->
  forall y, S y -> ~ (psi @` closed r) y -> r^+2 <= s y.
Proof.
move=> rp far y sy out.
case: (pselect (W y))=> wy; last exact (far _ sy wy).
have ax := norm_coordinate_forward_range chart wy.
have inv := norm_coordinate_base_inverse chart sy wy.
have sq := aer_inward_chart_square chart dist normal ax.
rewrite inv in sq.
rewrite sq leNgt; apply/negP=> low; apply: out.
exists (phi y)=> //; exact ((@aer_inward_closed r _ rp).2 (ltW low)).
Qed.

Variables (f df : R -> R) (M0 : R).
Hypothesis profile : aer_inward_profile f df M0.
Variables (p : nat).
Hypotheses (mp : (0 < m)%N) (p3 : (3 <= p)%N).

(** Source for [aer_inward_correction]: blueprint eq:in:radialfield
    and eq:in:thinmass. Construct the compactly supported tangent
    field for every unit multiplier on a sufficiently small chart
    ball. Both the radius threshold and the bound are independent
    of the multiplier and the widths of the collars. *)
Theorem aer_inward_correction :
  exists t H0 : R, [ /\ 0 < t <= 1, 1 <= H0 &
    forall (r h : R) (a : V -> R),
      0 < r <= t -> 0 < h -> 8*h <= 1 ->
      (forall y, S y -> ~ W y -> r^+2 <= s y) ->
      aer_inward_unit r (fun x => a (psi x)) ->
      exists (Z : V -> V) (D : V -> Hom V V),
        [ /\ is_norm_class_one_field NV NV setT Z D,
          forall y, S y -> Tan y (Z y),
          forall y, S y -> r^+2 <= s y -> Z y = 0 &
          forall y, S y -> @aer_inward_at R m n S s rho u p r h f a Z D H0 y ] ].
Proof.
have [t [range ka]] := aer_inward_patch_radius.
have [tp t1] := andP range.
have ck := @euclidean_closed_metric_ball_compact R m 0 t.
have [C [M [_ cm dc dm]]] := aer_chart_derivatives chart.
have [c [L [J0 bounds]]] := @aer_inward_chart_uniform R m n S W A phi psi chart
  C M cm dc dm (closed t) ck ka.
have c1 := aer_inward_chart_constant bounds.
have [d [dp solve]] := @aer_inward_weighted_solution R m f df M0 profile p c mp p3 c1.
have cn := le_trans ler01 c1.
have pp := leq_trans (erefl true : (1 <= 3)%N) p3.
exists t,(aer_inward_bound c d); split=> //.
- exact (aer_inward_bound_size cn (ltW dp)).1.
move=> r h a /andP[rp rt] hp small far unit.
have r1 := le_trans rt t1.
have sub : closed r `<=` closed t.
  move=> x kx; apply: (@aer_inward_closed t x tp).2.
  exact (le_trans ((@aer_inward_closed r x rp).1 kx)
    (lerXn2r 2 (ltW rp) (ltW tp) rt)).
have closedA := subset_trans sub ka.
have into : ball r `<=` closed t.
  by move=> x bx; apply: sub; apply: (@aer_inward_closed r x rp).2; exact: ltW.
have volume x (bx : ball r x) : `|J (M x)| <= c /\ forall v, `|J0 x v| <= c*N v.
  by have [val _ der] := aer_inward_chart_volume_bounds bounds (into x bx).
have [F [P sol]] := solve r h A _ _ J0 rp r1 hp small (subset_trans into ka)
  (aer_inward_chart_density bounds) volume unit.
have off x (_ : A x) (nx : ~ closed r x) : F x = 0.
  have high : r^+2 <= N x^+2.
    rewrite leNgt; apply/negP=> le; apply: nx.
    exact ((@aer_inward_closed r x rp).2 (ltW le)).
  exact (aer_inward_solution_off sol high).1.
have cb := @euclidean_closed_metric_ball_compact R m 0 r.
have [Z [D [dz zero tang rep trace]]] := @aer_inward_chart_extension R m n S W A phi psi
  chart C M cm dc dm F P (aer_inward_solution_field sol) (closed r) L surface ow
  cb closedA off (aer_inward_chart_vector_field bounds).
have patch := aer_chart_compact_image chart cb closedA.
exists Z,D; split=> //.
- move=> y sy high.
  case: (pselect ((psi @` closed r) y))=> ky; last exact (zero y sy ky).
  rewrite (rep _ ky).1.
  move: ky high=> [x kx <-].
  have ax := closedA x kx.
  rewrite (aer_inward_chart_square chart dist normal ax) (norm_coordinate_cancel chart ax)=> high.
  by rewrite (aer_inward_solution_off sol high).1 scale0r.
move=> y sy.
case: (pselect ((psi @` closed r) y))=> ky; last first.
  have high := aer_inward_patch_outside rp far sy ky.
  apply: (@aer_inward_at_off R m n S s rho u p r h f a Z D
    (aer_inward_bound c d) y pp rp high (zero y sy ky)).
  + exact (@aer_base_derivative_off R m n S (psi @` closed r) Z D surface patch dz zero y sy ky).
  exact (@aer_base_divergence_off R m n S (psi @` closed r) Z D surface patch dz zero y ky).
have pair := rep _ ky.
move: ky pair=> [x kx <-].
rewrite (norm_coordinate_cancel chart (closedA _ kx))=> -[val der].
exact (@aer_inward_chart_estimate R m n S W A phi psi chart C M dc dm U s rho u dist
  normal surface (closed t) c L J0 ka bounds f df M0 profile p r h d a pp rp hp small dp
  unit F P sol Z D x (sub _ kx) ((@aer_inward_closed r x rp).1 kx) val der (trace _ kx)).
Qed.
End InwardCorrection.
