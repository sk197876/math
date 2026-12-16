(** OpenAI (2026), Lemma 7.2. Dilation of the derivative bounds. *)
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
From OpenAI2026aer Require Import GluedJet BaseDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureJet.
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
Local Notation F := (aer_base_dilation (0 : X) c^-1).
Local Notation B := (F @^-1` A).

(** Source for [aer_failure_jet]: blueprint
    eq:ce:physicalparameters. Differentiate on the
    inverse image of the given domain. The derivative
    of order i acquires the factor c to the power 1-i. *)
Theorem aer_failure_jet : 0 < c ->
    jet A f k r C ->
    jet [set z | A (c^-1 *: z)] (fun z => c *: f (c^-1 *: z)) k (c* r) (c* C).
Proof.
move=> cp [cf bd].
have eqn : (fun z : X => c^-1 *: z) = F.
  by apply: funext=> z; rewrite /aer_base_dilation addr0.
have ob x (ax : A x) : norm_domain_interior NX A x :=
  (@norm_class_continuous R X Y NX NY gx gy A f k cf x ax).1.
suff h : jet B (fun z => c *: f (F z)) k (c* r) (c* C).
  by rewrite -eqn in h.
have cf0 := @aer_base_preimage_class R X Y NX NY gx gy 0 c^-1 A f k cf.
split; first exact (norm_class_scale c cf0).
move=> i ik x hx z dz.
have [D [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
have di := @norm_higher_differential_affine_precomposition R X Y NX NY gx gy
  Z ev ZN law A ob f c^-1 0 i (D i) (df i ik).
have dd := @norm_higher_differential_field_scale R X Y NX NY gx gy Z ev ZN law
  B i (fun z => f (F z)) (fun z => (c^-1)^+i *: D i (F z)) c di x hx.
have ip : 0 < (c^-1)^+i by rewrite exprn_gt0 // invr_gt0.
have est := bd i ik _ hx _ (df i ik (F x) hx).
rewrite (norm_higher_differential_unique gx gy law dz dd)
  !(real_seminorm_scale (gb i).1) (gtr0_norm cp) (gtr0_norm ip).
apply: (le_trans (ler_wpM2l (ltW cp) (ler_wpM2l (ltW ip) est))).
by rewrite exprMn exprVn invfM le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FailureJet.
