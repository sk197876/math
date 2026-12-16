(** OpenAI (2026), Proposition 7.4. Restriction of a geodesic to a shorter time interval *)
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
From Federer Require Import TensorUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathScaling.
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
Variable s : T.
Local Notation dil := (@aer_inward_path_dilate R X NX gx s).
Local Notation mul := (@aer_inward_time_product R s).
Local Notation c := (gett s).
Local Notation S u := (c *: dil u).


(** Source for [aer_inward_velocity_quadratic]: blueprint ce:weights.
    The position acquires no factor under the change of time.
    The acceleration acquires the square of the factor for
    the velocity. *)
Lemma aer_inward_velocity_quadratic u :
  ball u -> K (S u) = c *: S (K u).
Proof.
move=> ru.
have small : ball (S u) := le_lt_trans (aer_inward_path_dilate_bound s u) ru.
apply: aer_inward_path_ext=> t.
rewrite (@law _ small t).2 (@aer_inward_path_dilate_integral R X NX gx s H integral u).
rewrite !aer_inward_path_scale !aer_inward_path_dilateE (@law _ ru (mul t)).2.
by rewrite (linZ (bb.2 _)) (linZ (bd.1 _)) (linZ (bd.2 _)).
Qed.

(** Source for [aer_inward_velocity_change]: blueprint ce:weights. *)
Lemma aer_inward_velocity_change u : ball u -> Q (S u) = S (Q u).
Proof.
move=> ru.
change (S u + H (K (S u)) = S (Q u)).
rewrite (aer_inward_velocity_quadratic ru) (linZ (hom_linear H))
  (@aer_inward_path_dilate_integral R X NX gx s H integral (K u)).
apply: aer_inward_path_ext=> t.
by rewrite aer_inward_path_add !aer_inward_path_scale !aer_inward_path_dilateE
  aer_inward_path_add scalerDr.
Qed.

(** Source for [aer_inward_velocity_scaling]: blueprint ce:weights.
    The rescaled curve lies in the same ball of velocities.
    Uniqueness there identifies it with the curve for the
    rescaled initial velocity. *)
Theorem aer_inward_velocity_scaling v :
  (Q @` ball) (const v) -> vel (c *: v) = S (vel v).
Proof.
move=> inside.
have ru := norm_diffeomorphism_inverse_maps inv inside.
have small : ball (S (vel v)) := le_lt_trans (aer_inward_path_dilate_bound s _) ru.
have eqn := norm_diffeomorphism_left_inverse inv small.
rewrite (aer_inward_velocity_change ru) (norm_diffeomorphism_right_inverse inv inside)
  in eqn.
have same : S (const v) = const (c *: v).
  by apply: aer_inward_path_ext=> t; rewrite aer_inward_path_scale aer_inward_path_dilateE.
by rewrite same in eqn.
Qed.

(** Source for [aer_inward_position_scaling]: blueprint ce:weights.
    The endpoint for initial velocity sv is the position at
    time s for initial velocity v. *)
Theorem aer_inward_position_scaling v :
  (Q @` ball) (const v) -> E (c *: v) = ev (pos v) s.
Proof.
move=> inside.
by rewrite (aer_inward_velocity_scaling inside)
  (@aer_inward_path_dilate_integral R X NX gx s H integral (vel v))
  aer_inward_path_dilateE aer_inward_time_product_one.
Qed.
End InwardPathScaling.
