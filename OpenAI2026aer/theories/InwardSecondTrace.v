(** OpenAI (2026), Lemma 8.1. The normalised divergence error. *)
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
From Federer Require Import NormDifferentialFiniteCalculus NormRegularityLinearMaps
  HomOperatorNorm HomNormBound HomSpaceTopology.
From OpenAI2026aer Require Import InwardSecondHorizontal InwardMultiplier
  LiftBlocks HorizontalContraction HeightVectorBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSecondTrace.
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
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi 2%N)
  (zero : A 0) (high : @is_euclidean_submanifold R n m 3 S)
  (reg : norm_class GN GV A psi 4%N).
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variables (Z : V -> V) (DZ : V -> H1).
Hypotheses (field : is_norm_class_one_field NV NV setT Z DZ)
  (rad : forall y, S y -> W y -> Z y = rho y *: u y).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation G := (@aer_horizontal_test R n m S DZ).
Local Notation surface := (@critical_submanifold_lower_class R n m 3 2 S isT high).
Local Notation Q := (fun x => tau (psi x)).
Local Notation err := (fun x => G (psi x)-Q x).
Local Notation quad := (@aer_inward_quadratic R E H1 N OV).
Local Notation basis := (@coordinate_basisP R n).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation IP := (hom_inner hB hB basis).
Local Notation div := (fun x => IP (DZ (psi x)) (Q x)-m%:R).
Local Notation ball r := [set x : E | N x^+2 < r^+2].


(** Source for [aer_inward_second_trace]: blueprint in:collar.
    The trace of the horizontal error is the intrinsic
    divergence of the radial field minus the dimension. *)
Lemma aer_inward_second_trace x : A x -> tr (err x) = div x.
Proof.
move=> ax.
have [sy _] := norm_coordinate_backward_membership chart ax.
pose T := aer_tangent_plane surface sy.
have [idemp sym size] := projection_grassmannP T.
have eqn : (set_val T : H1) = Q x := aer_tangent_planeE _ _.
by rewrite /aer_horizontal_test -eqn linearB (aer_tangent_block_trace T) size.
Qed.

(** Source for [aer_inward_second_size]: blueprint eq:in:horizontalidentity
    and in:collar. The same constant controls the operator norm
    and the normalised trace. *)
Theorem aer_inward_second_size :
  exists d K, 0 < d /\ 1 <= K /\ forall r, 0 < r <= d ->
    aer_inward_unit r (fun x => div x/(K*r^+2)) /\
    forall x, N x < r -> A x /\
      OV (G (psi x)) <= K /\ OV (err x) <= K*r^+2.
Proof.
have [D [F [origin da [L [b [P [lp /andP[bp b1] df cap]]]] same]]] :=
  @aer_inward_second_horizontal R m n S W A phi psi chart zero high reg U s rho u
    dist normal Z DZ field rad.
pose K := 1+L+n%:R*L.
have ln := le_trans ler01 lp.
have nn := ler0n R n.
have pos := mulr_ge0 nn ln.
have kp : 1 <= K by rewrite /K; lra.
have lk : 1+L <= K by rewrite /K; lra.
have l0 : L <= K by rewrite /K; lra.
have nk : n%:R*L <= K by rewrite /K; lra.
exists b,K; split=> //; split=> // r /andP[rp rb].
have rn := ltW rp.
have rr := exprn_ge0 2 rn.
have use := cap r (introT andP (conj rp rb)).
split; last first.
- move=> x nx.
  have [dx val _] := use x nx.
  have ax := da _ dx.
  rewrite (same x dx) in val.
  split=> //; split; last exact (le_trans val (ler_wpM2r rr l0)).
  have [sy _] := norm_coordinate_backward_membership chart ax.
  have one : OV (Q x) <= 1.
    apply: (norm_operator_least (op n n _) ler01)=> v; rewrite mul1r.
    by rewrite -(@aer_tangent_planeE R n m S _ surface sy); exact: aer_projected_length.
  have small : r^+2 <= 1 := exprn_ile1 2 rn (le_trans rb b1).
  have inc := le_trans val (ler_piMr ln small).
  exact (le_trans (hom_operator_norm_sub_bound hB hB basis (Q x) (G (psi x)))
    (le_trans (lerD one inc) lk)).
pose t : Hom H1 R^o := hom_of_linear tr.
have bound : norm_bounded_linear OV abs t.
  exists n%:R; split=> //; move=> y; exact (aer_ambient_trace_bound y).
have id x (dx : D x) : t (F x) = div x.
  by rewrite /t hom_of_linearE (same _ dx) (aer_inward_second_trace (da _ dx)).
have cf := (@norm_class_firstP R E H1 N OV GN G1 D F).2 (ex_intro _ _ df).
have c1 := @norm_class_postcompose_linear R E H1 R^o N OV abs GN G1 GA D F t 1 bound cf.
have c2 := @norm_class_domain_agreement R E R^o N abs GN GA D _ div 1 id c1.
have low x (bx : ball r x) : N x < r.
  by rewrite ltNge -(ler_sqr rn (inner_norm_nonnegative hA _)) -ltNge.
have sub : ball r `<=` D by move=> x bx; have [dx _ _] := use x (low _ bx).
have int := @aer_inward_domain R m r rp.
have smooth := norm_class_open_restriction sub int c2.
have ct : is_norm_class_one_field N abs (ball r) div (fun x => hom_comp t (P x)).
  apply: (@norm_class_one_actual_field R E R^o N abs GN GA _ _ _
    ((@norm_class_firstP R E R^o N abs GN GA _ _).1 smooth)).
  move=> x bx.
  have dt := @norm_differential_postcompose R E H1 R^o N OV abs GN D F x (P x) t
    (norm_class_one_differential df (sub _ bx)) bound.
  exact (norm_differential_restrict sub (int _ bx)
    (@norm_differential_domain_agreement R E R^o N abs GN D _ div x _ id dt)).
apply: (aer_inward_unit_scale (mulr_gt0 (lt_le_trans ltr01 kp) (exprn_gt0 2 rp)) ct).
move=> x bx.
have [dx val der] := use x (low _ bx).
split.
- rewrite -(id _ dx) /t hom_of_linearE.
  apply: (le_trans (aer_ambient_trace_bound _)).
  by apply: (le_trans (ler_wpM2l nn val)); rewrite mulrA; exact (ler_wpM2r rr nk).
move=> v; rewrite hom_compE /t hom_of_linearE.
apply: (le_trans (aer_ambient_trace_bound _)).
apply: (le_trans (ler_wpM2l nn (der v))).
rewrite expr2 !mulrA mulfK ?gt_eqF //.
exact (ler_wpM2r (inner_norm_nonnegative hA v) (ler_wpM2r rn nk)).
Qed.

(** Source for [aer_inward_horizontal_estimates]: blueprint in:collar
    and eq:in:horizontalidentity. Return to the base point in
    the manifold by the inverse chart. *)
Theorem aer_inward_horizontal_estimates :
  exists d K, 0 < d /\ 1 <= K /\ forall r, 0 < r <= d ->
    aer_inward_unit r (fun x => div x/(K*r^+2)) /\
    forall y, S y -> W y -> s y < r^+2 ->
      OV (G y) <= K /\ OV (G y-tau y) <= K*r^+2.
Proof.
have [d [K [dp [kp bound]]]] := aer_inward_second_size.
exists d,K; split=> //; split=> // r range.
have [norm grad] := bound r range.
split=> // y sy wy small.
have ax := norm_coordinate_forward_range chart wy.
have eqn := norm_coordinate_base_inverse chart sy wy.
have low : N (phi y) < r.
  rewrite ltNge -(ler_sqr (ltW (andP range).1) (inner_norm_nonnegative hA _))
    -ltNge -(aer_inward_chart_square chart dist normal ax) eqn.
  exact small.
by move: (grad _ low).2; rewrite eqn.
Qed.
End InwardSecondTrace.
