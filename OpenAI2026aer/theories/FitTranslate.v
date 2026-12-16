(** OpenAI (2026), Lemma 7.1. Returning the jet estimates to the physical chart *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormAffineDomainDifferentials.
From OpenAI2026aer Require Import GluedJet BaseDilation FailureJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitTranslate.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).


Variables (A : set X) (f : X -> Y) (k : nat) (r C c : R).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).


(** Source for [aer_fit_translate]: blueprint eq:ce:overlap.
    Translation preserves all the jet bounds, including the
    estimate on the value. *)
Lemma aer_fit_translate (B : set X) (g : X -> Y) (r0 C0 : R) y :
  jet B g k r0 C0 ->
  jet [set x | B (x-y)] (fun x => g (x-y)) k r0 C0.
Proof.
move=> [cf bd].

pose T := aer_base_dilation (-y) 1.
have same : (fun x : X => x-y) = T by apply: funext=> x; rewrite /T /aer_base_dilation scale1r.
have ob x (ax : B x) : norm_domain_interior NX B x :=
  (@norm_class_continuous R X Y NX NY gx gy B g k cf x ax).1.
suff h : jet (T @^-1` B) (fun x => g (T x)) k r0 C0 by rewrite -same in h.
split; first exact (@aer_base_preimage_class R X Y NX NY gx gy (-y) 1 B g k cf).
move=> i ik x hx z dz.
have [D [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law B g k cf.
have di := @norm_higher_differential_affine_precomposition R X Y NX NY gx gy
  Z ev ZN law B ob g 1 (-y) i (D i) (df i ik) x hx.
rewrite expr1n scale1r in di.
rewrite (norm_higher_differential_unique gx gy law dz di).
exact (bd _ ik _ hx _ (df i ik _ hx)).
Qed.

(** Source for [aer_fit_increment_jet]: blueprint ce:fit.
    An increment on the unit chart is multiplied by its
    length scale before being added to the physical graph. *)
Theorem aer_fit_increment_jet y (U : set X) :
  0 < c -> jet A f k r C ->
  (forall z, U z -> A (c^-1 *: (z-y))) ->
  (forall z, U z -> norm_domain_interior NX U z) ->
  jet U (fun z => c *: f (c^-1 *: (z-y))) k (c*r) (c*C).
Proof.
move=> cp bound cover inside.
have scaled := @aer_failure_jet R X Y NX NY gx gy A f k r C c cp bound.
have translated := @aer_fit_translate
  [set z | A (c^-1 *: z)] (fun z => c *: f (c^-1 *: z)) (c*r) (c*C) y scaled.
exact (aer_glued_jet_restrict translated cover inside).
Qed.
End FitTranslate.
