(** OpenAI (2026), Lemma 7.2. The vertical lift of the derivatives *)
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

From Federer Require Import NormOperatorNormUP.
From OpenAI2026aer Require Import OperatorCalculus GluedJet.
From Federer Require Import NormDifferentialArithmetic NormDifferentialSubtraction.
From OpenAI2026aer Require Import GluedJetEvaluation GluedProduct GluedJetPair
  FailureScale.
From Federer Require Import NormHigherDifferentialPostcompose ContinuousMultilinearPostcompose
  NormRegularityLinearMaps.
From OpenAI2026aer Require Import InwardAffine InwardHigher.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailurePostJet.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).


Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).

Variables (V : lmodType R) (NV : V -> R) (gv : is_real_norm NV) (F : Hom Y V).
Local Notation W := (fun j => @ContinuousMultilinear.space R j X V NX NV gx gv).
Local Notation ew := (fun j => @ContinuousMultilinear.evaluation R j X V NX NV gx gv).
Local Notation WN := (fun j => @ContinuousMultilinear.norm R j X V NX NV gx gv).
Local Notation law0 := (fun j => @ContinuousMultilinear.laws R j X V NX NV gx gv).

(** Source for [aer_failure_post_jet]: blueprint ce:failed,
    eq:ce:physicalparameters. A linear isometry on the target
    preserves the bounds on all higher differentials. *)
Lemma aer_failure_post_jet (A : set X) (f : X -> Y) k C :
    (forall v, NV (F v) = NY v) -> jet A f k 1 C ->
    @aer_glued_jet R X V NX NV gx gv A (fun x => F (f x)) k 1 C.
Proof.
move=> iso [cf bd].
have bf : norm_bounded_linear NY NV F.
  exists 1; split; first exact ler01.
  by move=> v; rewrite iso mul1r.
have [K [same bound]] := continuous_multilinear_postcompose_family_exists law law0 bf.
split; first exact (@norm_class_postcompose_linear R X Y V NX NY NV gx gy gv A f F k bf cf).
move=> i ik x ax d hd.
have [D [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
have post := norm_higher_differential_field_postcompose gx gy gv law law0
  same bound (df i ik) ax.
rewrite (norm_higher_differential_unique gx gv law0 hd post).
apply: le_trans _ (bd _ ik _ ax _ (df i ik x ax)).
have orig := continuous_multilinear_norm_laws (law i) (D i x).
apply: (multilinear_operator_least (continuous_multilinear_norm_laws (law0 i) _)).
- exact (multilinear_operator_nonnegative orig).
by move=> u; rewrite same iso; exact (multilinear_operator_bound orig _).
Qed.
End FailurePostJet.
