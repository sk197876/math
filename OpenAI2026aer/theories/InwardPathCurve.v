(** OpenAI (2026), Proposition 7.4. The geodesic equation in the original coordinates *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import CompleteMetricUP MetricCauchyImages.
From OpenAI2026aer Require Import InwardPath.
From Federer Require Import NormBoundedBilinearUP BoundedBilinearContinuity
  ContinuousOperatorUP NormOperatorNormUP.
From Federer Require Import NormHigherCurveDerivativeUP
  NormDifferentialLocal NormDifferentialLinear NormOpenDomainLaws
  NormDifferentialConvexBound NormedPrimitiveCell NormDifferentialArithmetic
  NormDifferentialSubtraction.
From OpenAI2026aer Require Import InwardPathLinear.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerNorm MetricSubsetCorestriction ProductInnerDifferential.
From OpenAI2026aer Require Import InwardPathDerivative InwardPathTime.
From OpenAI2026aer Require Import InwardPathIntegral.
From Federer Require Import NormDiffeomorphismUP.
From OpenAI2026aer Require Import InwardPathDilation.
From OpenAI2026aer Require Import InwardPathScaling.
From Federer Require Import TensorUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathCurve.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation gett := (fun t : T => (set_val t:R)).
Local Notation t0 := (@aer_inward_initial R).
Local Notation t1 := (@aer_inward_final R).
Local Notation coef := (@scalar_coefficient_linear_map R X).
Local Notation diff := (@has_norm_differential R R^o X abs NX setT).
Local Notation primitive := (@aer_inward_path_integral R X NX gx).
Local Notation const := (@aer_inward_path_inclusion R X NX gx).
Variables (Y Z : lmodType R) (A : set X) (j : nat) (h : X -> Z) (B : Z -> X -> Y)
  (D : Y -> X -> X) (H : Hom P P) (K : P -> P) (r : R) (g : P -> P).
Local Notation ball := [set u | N u < r].
Local Notation Q := (fun u => u + H (K u)).
Local Notation value u t := (D (B (h (ev (H u%R) t)) (ev u%R t)) (ev u%R t)).
Local Notation vel v := (g (const v)).
Local Notation pos v := (H (vel v)).
Local Notation E v := (ev (pos v) t1).
Hypotheses (bb : bilinear B) (bd : bilinear D)
  (integral : forall u, primitive u (H u))
  (law : forall u, ball u -> forall t, A (ev (H u) t) /\ ev (K u) t = value u t)
  (inv : is_norm_diffeomorphism G G ball (Q @` ball) Q g j).


(** Source for [aer_inward_geodesic_curve]: blueprint ce:weights.
    The two functions are differentiable at every point of the
    closed interval. We take their differentials in the ambient
    real line, including at the endpoints. *)
Definition aer_inward_geodesic_curve (e : X -> X) (v : X) :=
  exists x u : R -> X, u 0 = v /\ forall t : R, 0 <= t <= 1 ->
    [ /\ x t = e (t *: v), A (x t), diff x t (coef (u t)) &
      diff u t (coef (- D (B (h (x t)) (u t)) (u t))) ].

(** Source for [aer_inward_geodesic_velocity]: blueprint ce:weights.
    Differentiate the integral equation with respect to time. *)
Lemma aer_inward_geodesic_velocity v :
  (Q @` ball) (const v) ->
  ev (vel v) t0 = v /\
    @aer_inward_path_derivative R X NX gx (vel v) (0 - K (vel v)).
Proof.
move=> inside.
have eqn : const v - H (K (vel v)) = vel v.
  have value0 : vel v + H (K (vel v)) = const v := norm_diffeomorphism_right_inverse inv inside.
  by rewrite -{1}value0 addrK.
have dc : @aer_inward_path_derivative R X NX gx (const v) 0.
  exists (fun _ => v)=> t; split=> //.
  have nil : coef 0 = 0 by apply: hom_ext=> x; rewrite hom_zeroE; change (x *: (0:X) = 0); rewrite scaler0.
  rewrite aer_inward_path_zero nil.
  exact (norm_differential_constant GA gx v (norm_full_domain_interior abs _)).
split.
- by rewrite -[vel v in LHS]eqn aer_inward_path_sub (integral _).1 subr0.
by have := aer_inward_path_derivative_sub dc (integral (K (vel v))).2; rewrite eqn.
Qed.

(** Source for [aer_inward_geodesic_equation]: blueprint ce:weights.
    Use the restriction identity to write the position as
    a function of the rescaled initial velocity. *)
Theorem aer_inward_geodesic_equation v :
  (Q @` ball) (const v) -> aer_inward_geodesic_curve (fun w => E w) v.
Proof.
move=> inside.
have [v0 [u du]] := aer_inward_geodesic_velocity inside.
have [x dx] := (integral (vel v)).2.
have small := norm_diffeomorphism_inverse_maps inv inside.
exists x,u; split; first exact (eq_trans (du t0).1 v0).
move=> t unit; pose s := @aer_inward_time R t unit.
have [xt xp] := dx s.
have [ut up] := du s.
have [ax value0] := @law _ small s.
have hit := @aer_inward_position_scaling R X NX gx Y Z A j h B D H K r g
  bb bd integral law inv s v inside.
change (x t = ev (pos v) s) in xt.
change (u t = ev (vel v) s) in ut.
split.
- exact (eq_trans xt (esym hit)).
- by rewrite xt.
- by rewrite ut.
by rewrite xt ut; rewrite aer_inward_path_sub aer_inward_path_zero sub0r value0 in up.
Qed.
End InwardPathCurve.
