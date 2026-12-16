(** OpenAI (2026), Proposition 7.4. Composition with a map on an open set. *)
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
From Federer Require Import NormClassOneUP NormRegularity NormClassZeroTopology
  CompactNormDomainRadius CompactNearbyUniformContinuity NormFirstTaylorCompactRemainder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathRange.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Variable A : set X.
Local Notation TX := (real_norm_metric_space gx).


(** Source for [aer_inward_path_domain]: blueprint ce:weights.
    The whole image of a path must lie in the parameter domain. *)
Definition aer_inward_path_domain : set P := [set u | forall t, A (ev u t)].
Local Notation U := aer_inward_path_domain.

(** Source for [aer_inward_path_compact]: blueprint ce:weights. *)
Lemma aer_inward_path_compact (u : P) :
  compact [set x : TX | range (ev u) x].
Proof.
exact (continuous_compact (continuous_subspaceT (@aer_inward_path_continuous R X NX gx u))
  (@aer_inward_time_compact R)).
Qed.

(** Source for [aer_inward_path_open]: blueprint ce:weights.
    A compact path in an open set has a positive distance
    from the boundary. *)
Lemma aer_inward_path_open :
  (forall x, A x -> norm_domain_interior NX A x) ->
  forall u, U u -> norm_domain_interior N U u.
Proof.
move=> inside u uu.
have inc : range (ev u) `<=` A by move=> _ [t _ <-]; exact (uu t).
have [d [dp near]] := @norm_compact_uniform_domain_radius R X NX gx A (range (ev u))
  (@aer_inward_path_compact u) (fun x hx => inside x (inc _ hx)).
exists d; split=> // h nh t; rewrite aer_inward_path_add.
apply: (near _ _ _ (le_lt_trans (aer_inward_path_bound h t) nh)).
by exists t.
Qed.

Variables (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY).
Local Notation Q := (aer_inward_path gy).
Local Notation M := (@aer_inward_path_norm R Y NY gy).
Local Notation H := (aer_inward_path_normed gy).
Local Notation ey := (@aer_inward_path_at R Y NY gy).
Local Notation TY := (real_norm_metric_space gy).
Variable f : X -> Y.

(** Source for [aer_inward_path_substitution]: blueprint ce:weights.
    Compose paths in the domain with the given function. *)
Lemma aer_inward_path_substitution :
  norm_class_zero NX NY A f ->
  exists F : P -> Q, forall u, U u -> forall t, ey (F u) t = f (ev u t).
Proof.
move=> cf.
have choose u : exists w : Q, U u -> forall t, ey w t = f (ev u t).
  case: (pselect (U u))=> uu; last by exists 0=> /uu.
  have cont : continuous (fun t => (f (ev u t) : TY)).
    move=> t; exact (continuous_comp (@aer_inward_path_continuous R X NX gx u t)
      (@norm_class_zero_continuous_at R X Y NX NY gx gy A f _ cf (uu t))).
  by exists (@aer_inward_path_of R Y NY gy _ cont).
by have [F all] := choice choose; exists F.
Qed.

Variable F : P -> Q.
Hypothesis same : forall u, U u -> forall t, ey (F u) t = f (ev u t).

(** Source for [aer_inward_path_substitution_continuous]: blueprint
    ce:weights. Use a uniform modulus near the compact image of
    the fixed path. *)
Lemma aer_inward_path_substitution_continuous :
  norm_class_zero NX NY A f -> norm_class_zero N M U F.
Proof.
move=> cf u uu; split.
- exact (aer_inward_path_open (fun x ax => (cf x ax).1) uu).
move=> e ep.
have half : 0 < e/2 by rewrite divr_gt0.
have inc : range (ev u) `<=` A by move=> _ [t _ <-]; exact (uu t).
have [d [dp near]] := @norm_class_zero_compact_uniform_nearby R X Y NX NY gx gy
  A (range (ev u)) f (@aer_inward_path_compact u) inc cf _ half.
exists d; split=> // h uh nh.
apply: (le_lt_trans _ (ltac:(by lra) : is_true (e/2 < e))).
apply: aer_inward_path_least=> t; rewrite aer_inward_path_sub (@same _ uh) (@same _ uu).
apply: ltW; apply: (near _ _ _ (uh t)); first by exists t.
rewrite aer_inward_path_add addrAC subrr add0r.
exact (le_lt_trans (aer_inward_path_bound h t) nh).
Qed.

(** Source for [aer_inward_path_substitution_derivative]: blueprint
    ce:weights. Federer's uniform Taylor estimate on the image
    of the path gives a differential in the uniform norm. *)
Theorem aer_inward_path_substitution_derivative (u : P) (D : Hom P Q)
    (L : X -> Hom X Y) :
  norm_class gx gy A f 1%N -> U u -> norm_bounded_linear N M D ->
  (forall x, A x -> has_norm_differential NX NY A f x (L x)) ->
  (forall h t, ey (D h) t = L (ev u t) (ev h t)) ->
  has_norm_differential N M U F u D.
Proof.
move=> cf uu bound df eval.
constructor=> //.
- exact (aer_inward_path_substitution_continuous (norm_class_continuous cf) uu).1.
move=> e ep.
have inc : range (ev u) `<=` A by move=> _ [t _ <-]; exact (uu t).
have [d [dp rem]] := @norm_first_taylor_compact_remainder R X Y NX NY gx gy A
  (range (ev u)) f cf (@aer_inward_path_compact u) inc e ep.
exists d; split=> // h uh nh.
apply: aer_inward_path_least=> t.
rewrite !aer_inward_path_sub (@same _ uh) (@same _ uu) aer_inward_path_add eval.
have ht := aer_inward_path_bound h t.
have member : range (ev u) (ev u t) by exists t.
exact (le_trans (rem _ _ member (le_lt_trans ht nh) _ (df _ (uu t)))
  (ler_wpM2l (ltW ep) ht)).
Qed.
End InwardPathRange.
