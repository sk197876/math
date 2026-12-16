(** OpenAI (2026), Proposition 7.3. Reduction of regularity to the estimates for the comparison graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric MetricClosedBalls MetricSubsetBackground MetricDensities
  EuclideanBallVolume MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalIntegralDensity AllardLocalFirstVariation AllardCompactnessStatement AllardRectifiableVarifolds.
From Menne2010 Require Import ApproximationStatement.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import TypicalPoints InitialCylinder LocalMassControl.

From Menne2012 Require Import ProjectionPairGeometry.
From OpenAI2026aer Require Import TypicalCylinder InitialInfluence InwardFailedEntries.
From Federer Require Import HilbertFormCompactness InnerConvex HomInner FiniteCoordinates
  NormDifferentialUP NormRegularity EuclideanRectangularAdjoint
  EuclideanSubmanifoldUP CriticalManifoldClassLaws.
From OpenAI2026aer Require Import GluedInitial GluedGraphCoordinates GluedGraphTangent
  TangentTensor MeanField RelativeDerivative FailureTent InwardSignedCentre.
From OpenAI2026aer Require Import RegularityStatement.
From OpenAI2026aer Require Import GluedOutput GluedEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedPoint.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation initial := (@aer_initial_chart R m l U V).
Local Notation stratum := (@aer_density_stratum R n m U V).
Local Notation regular := (@OpenAI2026aer.RegularityStatement.aer_regular_points R n m U V).
Local Notation typical := (@aer_typical_point R n m U V).
Local Notation J0 := ((2+(m+3))%N%:R:R).
Local Notation kappa := (1/(8*(2*J0+4))).
Hypotheses (mp : (0 < m)%N) (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E).


(** Source for [aer_glued_point]: blueprint ce:new-typical,
    ce:fit, ce:failed, ce:center, ce:weights and in:finish.
    The order of the signed estimate may depend on the
    multiplicity. Fix the charge before the initial scale. *)
Theorem aer_glued_point (a : X n) :
  typical a ->
  (forall (Q : nat) (T : G) p q,
    U a -> stratum Q a -> partial_function_graph (@approximate_tangent_plane R n m mu) a T ->
    mk2_8_2_projections T p q -> initial a Q T p q ->
    exists h : nat, [ /\ (4 <= h)%N,
      (forall k, 0 < k -> exists C t,
        @aer_inward_signed_centre R n m h Q k kappa C t) &
      @aer_glued_construction R m l T p q a U V Q h ]) ->
  regular a.
Proof.
move=> good build.
have [ua [Q [T [p [q [density [tangent0 [frame init]]]]]]]] :=
  @aer_glued_initial_data R m l U V ou integral stationary a good.
have [h [hp signed [eps [c [u [ep cp up construct]]]]]] :=
  build _ _ _ _ ua density tangent0 frame init.
have two : 1 < (2:R) by rewrite ltr1n.
have [d [dp pick]] := @aer_glued_small_scale R m l U V ou integral stationary
  a Q T p q eps 2 c init ep two cp.
pose r := Num.min u (Num.min d 1).
have rp : 0 < r by rewrite /r !lt_min up dp ltr01.
have [ru rd r1] : [ /\ 0 < r <= u, 0 < r <= d & r <= 1 ].
  by split; rewrite ?rp /= /r !ge_min !lexx ?orbT.
have [first cone limits] := pick _ rd.
have [j [a0 [b0 [M [F [order [small bp Mp] contained pairs compare]]]]]] :=
  construct _ ru first.
have bound y ell (fail : F (y,ell)) : ell <= 1.
  apply: le_trans _ (le_trans (contained _ _ fail) r1).
  by rewrite lerDr (inner_norm_nonnegative (IP m) _).
have influence := limits _ _ _ _ _ Mp small contained pairs.
have [A [f [C [Cp [oa convex zero] [cf value df] [e [positive high]] bend]]]] :=
  compare influence.
pose horizontal := fun x : X n => (p (x-a) : X m).
pose g := @aer_glued_graph R m l p q a f.
pose S : set (X n) := g @` A.
pose bad := @aer_cylinder R m l a p q r `\` stratum Q.
have kp : (1 <= h.+2)%N by [].
have chart := @aer_glued_graph_chart R m l T p q a frame f A h.+2 oa cf.
have manifold := @aer_glued_graph_manifold R m l T p q a frame f A h.+2 oa cf kp convex.
have [base diff iso tangent] := @aer_glued_origin_tangent R m l T p q a frame f A h.+2
  oa convex zero kp cf value df.
have low := @critical_submanifold_lower_class R n m h.+2 2 S (leq0n h) manifold.
have three : (3 <= h.+2)%N := leq_trans (isT : (1 <= 4)%N) hp.
have smooth := @critical_submanifold_lower_class R n m h.+2 3 S three manifold.
have [Xi tensor] := @aer_reference_tensor_exists R n m S low.
have ch := @aer_mean_field_class R n m S Xi low tensor 1 smooth.
have [D der] := @aer_tangential_derivative_exists R n m S (aer_mean_field Xi) low ch.
have proj := @aer_glued_base R m l U V a Q T p q init.
have dim : (0 < m <= n)%N by rewrite mp leq_addr.
rewrite -[a]base.
apply: (@aer_glued_estimate R n m horizontal g Q j h 4 Xi D F bad 2 C
  a0 b0 c M T U S (horizontal @^-1` A) A (euclidean_rectangular_adjoint p) V
  dim init.1 ou _ integral stationary _ (fun x y => (proj x y).1)
  (fun x y => (proj x y).2) influence two bound Mp small bp cp pairs _ order Cp
  chart zero manifold diff iso _ tensor der _ (bend _ _ tensor der) hp isT signed).
- by rewrite /g base.
- by rewrite /g base.
- by rewrite /g base.
- by rewrite /g base.
exists e; split=> //.
rewrite /g base=> x near sx.
by rewrite (@aer_glued_graph_vertical R m l T p q a frame f x); exact (high _ near sx).
Qed.
End GluedPoint.
