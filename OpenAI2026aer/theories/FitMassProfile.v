(** OpenAI (2026), Lemma 7.1. First order bounds on the horizontal mass tests *)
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
From OpenAI2026aer Require Import OperatorCalculus GluedJet GluedJetEvaluation FitLayer FitLayerTaylor FitLayerSupport.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric
  FiniteCoordinates GrassmannAbbreviations HilbertFormCompactness.
From Federer Require Import InnerConvex InnerNormDifferential NormConvexHullDiameter
  NormDifferentialSubtraction NormDifferentialConvexBound.
From OpenAI2026aer Require Import FitPatchData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassProfile.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation gn := (inner_norm_real_norm ip).
Local Notation basis := (@coordinate_basis R m).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j E R^o NO abs gn ga).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j E R^o NO abs gn ga).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j E R^o NO abs gn ga).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j E R^o NO abs gn ga).
Local Notation HD := (@has_norm_higher_differential R E R^o NO Z ev ZN).
Local Notation jet := (@aer_glued_jet R E R^o NO abs gn ga).
Local Notation tuple := (@aer_fit_pure_tuple R E).
Local Notation empty := [ffun _ : 'I_0 => (0:E)].
Local Notation field := (E -> R).
Local Notation deriv := (E -> Hom E R^o).
Local Notation test := (@aer_fit_test R m).
Local Notation cls := (@is_norm_class_one_field R E R^o NO abs setT).


(** Source for [aer_fit_mass_profile]: blueprint ce:fit.
    Only first derivatives are used in comparing the mass
    at consecutive scales. *)
Record aer_fit_mass_profile (r : R) (f : field) (L : deriv) : Prop := {
  aer_fit_mass_class : cls f L;
  aer_fit_mass_size : forall x, `|f x| <= 1;
  aer_fit_mass_gradient : forall x h, `|L x h| <= NO h;
  aer_fit_mass_support : forall x, r < NO x -> f x = 0 /\ L x = 0
}.

(** Source for [aer_fit_mass_profile_test]: blueprint eq:ce:moment.
    A unit test gives a field of derivatives with the
    required operator bound. Its derivative vanishes on
    the open complement of the support ball. *)
Theorem aer_fit_mass_profile_test (f : field) (r : R) :
  jet setT f 1%N 1 1 -> (forall x, r <= NO x -> f x = 0) ->
  exists L, aer_fit_mass_profile r f L.
Proof.
move=> reg off.
have [L dl] := (@norm_class_firstP R E R^o NO abs gn ga setT f).1 reg.1.
have [F [raw _]] := @norm_class_higher_fields R E R^o NO abs gn ga
  Z ev ZN law setT f 1%N reg.1.
have df i (ik : (i <= 1)%N) z : HD setT f i z (F i z) := raw _ ik z I.
exists L; constructor=> //.
- move=> x; exact (aer_glued_jet_value reg I).
- move=> x h.
  have [D [dz eqn]] := @aer_fit_layer_derivative R E R^o NO abs gn ga
    f 1%N F df 0%N empty x isT.
  have same : (fun y => ev 0%N empty (F 0%N y)) = f
    by apply: funext=> y; exact (df _ (leq0n _) y).2.
  rewrite same in dz.
  have uniq := norm_differential_unique gn ga dz (@norm_class_one_differential
    R E R^o NO abs setT f L dl x I).
  have le := @aer_fit_layer_bound R E R^o NO abs gn ga f 1%N 1 F reg df 1%N
    (@multilinear_successor_arguments E 0%N empty h) x isT.
  rewrite -uniq eqn.
  by rewrite aer_glued_arguments_product big_ord0 !mul1r in le.
pose B := [set x : E | r < NO x].
have inside x (bx : B x) : norm_domain_interior NO B x.
  exists (NO x-r); split; first by rewrite subr_gt0.
  move=> h small; rewrite /B /=.
  have le := inner_norm_reverse_triangle ip (x+h) x.
  rewrite addrAC subrr add0r ler_norml in le.
  have [left _] := andP le; by lra.
have nil z (bz : B z) := off z (ltW bz).
move=> x bx; split; first exact (nil x bx).
have local := norm_differential_restrict (fun _ _ => I) (inside x bx)
  (norm_class_one_differential dl I).
have zero := @norm_differential_domain_agreement R E R^o NO abs gn B f (fun _ => 0) x (L x) nil local.
exact (norm_differential_unique gn ga zero (norm_differential_constant gn ga 0 (inside x bx))).
Qed.
End FitMassProfile.
