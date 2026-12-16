(** OpenAI (2026), Proposition 7.4. The integral equation for the velocity *)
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
From Federer Require Import NormClassOneUP NormRegularity NormRegularityOperations
  NormDiffeomorphismUP.
From OpenAI2026aer Require Import InwardPathLinear InwardPathComplete
  InwardPathRange InwardPathClass InwardQuadraticMap.
From Federer Require Import TensorUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathEquation.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Variables (Y Z : lmodType R) (NY : Y -> R) (NZ : Z -> R)
  (gy : is_real_norm NY) (gz : is_real_norm NZ).
Variables (A : set X) (j : nat) (h : X -> Z) (B : Z -> X -> Y) (D : Y -> X -> X)
  (H : Hom P P).
Hypotheses (jp : (0 < j)%N) (origin : A 0) (ch : norm_class gx gz A h j)
  (bb : norm_bounded_bilinear NZ NX NY B) (bd : norm_bounded_bilinear NY NX NX D)
  (bh : norm_bounded_linear N N H).
Local Notation L := (aer_inward_path gz).
Local Notation W := (aer_inward_path gy).
Local Notation NL := (@aer_inward_path_norm R Z NZ gz).
Local Notation NW := (@aer_inward_path_norm R Y NY gy).
Local Notation gl := (aer_inward_path_normed gz).
Local Notation gw := (aer_inward_path_normed gy).
Local Notation U := (@aer_inward_path_domain R X NX gx A).
Local Notation ball r := [set u | N u < r].
Local Notation Q K := (fun u => u + H (K u)).
Local Notation Id := (hom_of_linear (linear_id P)).
Local Notation value u t := (D (B (h (ev (H u%R) t)) (ev u%R t)) (ev u%R t)).


(** Source for [aer_inward_path_equation]: blueprint ce:weights.
    The position is the primitive of the velocity. Apply the
    inverse theorem in the space of continuous velocities. *)
Theorem aer_inward_path_equation :
  is_complete_metric_space (real_norm_metric_space gx) ->
  exists (K : P -> P) (r : R) g, [ /\ 0 < r,
    (forall u, ball r u -> forall t, A (ev (H u) t) /\ ev (K u) t = value u t),
    g 0 = 0, is_norm_diffeomorphism G G (ball r) (Q K @` ball r) (Q K) g j &
    has_norm_differential N N (Q K @` ball r) g 0 Id ].
Proof.
move=> full.
have [F [cf vf]] := @aer_inward_path_lift R X NX gx A Z NZ gz h j ch.
have inside u (_ : @setT P u) : norm_domain_interior N setT u by exists 1; split=> //.
have ci := @norm_class_linear R P P N N G G setT H j inside bh.
pose A0 := [set u : P | setT u /\ U (H u)].
have zero : A0 0.
  split=> // t; by rewrite (lin0 (hom_linear H)) aer_inward_path_zero.
pose F0 := fun u => F (H u).
have cf0 : norm_class G gl A0 F0 j := norm_class_composition ci cf.
pose B0 := @aer_inward_path_product R Z NZ gz X Y NX NY gx gy B bb.
pose D0 := @aer_inward_path_product R Y NY gy X X NX NX gx gx D bd.
have cb := @aer_inward_path_bilinear R Z NZ gz X Y NX NY gx gy B bb.
have cd := @aer_inward_path_bilinear R Y NY gy X X NX NX gx gx D bd.
have complete := @aer_inward_path_complete R X NX gx full.
have [r [g [rp room g0 inv dg]]] :=
  @aer_inward_quadratic_inverse R P L W N NL NW G gl gw A0 j F0 B0 D0 H
    jp zero cf0 cb cd bh complete.
exists (fun u => D0 (B0 (F0 u) u) u), r, g; split=> //.
move=> u small t; have [_ path] := room _ small.
split; first exact (path t).
by rewrite /D0 /B0 /F0 !aer_inward_path_productE vf.
Qed.
End InwardPathEquation.
