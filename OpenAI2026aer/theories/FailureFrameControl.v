(** OpenAI (2026), Lemma 7.2. Bounds on the initial frame in the new coordinates *)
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
  FailureScale FailureSlope.
From Federer Require Import NormHigherDifferentialPostcompose ContinuousMultilinearPostcompose
  NormRegularityLinearMaps.
From OpenAI2026aer Require Import InwardAffine InwardHigher.
From Federer Require Import LinearBasis NormDifferentialConvexBound InnerConvex
  NormOpenDomainLaws NormClassZeroComposition.
From OpenAI2026aer Require Import GluedOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureFrameControl.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).

Variables (V : lmodType R) (NV : V -> R) (gv : is_real_norm NV).
Variables (d : nat) (e : 'I_d -> Y) (he : is_basis e) (F : Y -> V).
Local Notation ON := (@aer_glued_operator_norm R Y V NY NV gy gv d e he).
Local Notation op := (@aer_glued_operator_laws R Y V NY NV gy gv d e he).
Local Notation slope := (@aer_failure_slope R X Y NX NY gx gy).
Local Notation frame := (@aer_failure_frame_bound R X V NX NV gx gv).

(** Source for [aer_failure_frame_control]: blueprint ce:failed,
    eq:st:gauge-bound. Fix the neighbourhood on the space of
    slopes before choosing the graph. The derivative of the
    composite is estimated by changing one factor at a time. *)
Theorem aer_failure_frame_control :
    norm_class gy gv setT F 2%N ->
    exists r k, [ /\ 0 < r, 1 <= k &
      forall (A : set X) L M, A 0 -> slope A L M r ->
        exists D, frame A (fun x => F (L x)) D k ].
Proof.
move=> cf.
have [D [C [r [cp rp diff high close]]]] :=
  @aer_glued_operator_control R Y V NY NV gy gv d e he F 0 cf.
pose k := 1+C+C.
have kp : 1 <= k by rewrite /k; lra.
have ck : C <= k by rewrite /k; lra.
have cn := ltW cp.
exists r,k; split=> // A L M base [cl dl size norm].
have small x (ax : A x) : NY (L x-0) < r by rewrite subr0; exact (size _ ax).
have cap x (ax : A x) v : NV (D (L x) v) <= C* NY v.
  exact (le_trans (norm_operator_bound (op _) _)
    (ler_wpM2r (real_seminorm_nonnegative gy.1 _) (high _ (small _ ax)))).
exists (fun x => hom_comp (D (L x)) (M x)).
have inside x (ax : A x) := (norm_class_continuous cl ax).1.
split.
- exact (norm_class_open_restriction (fun x ax => conj ax I) inside (norm_class_composition cl cf)).
- move=> x ax.
  have der := norm_differential_chain gx gy gv (dl _ ax) (diff _).
  exact (norm_differential_restrict (fun x ax => conj ax I) (inside _ ax) der).
- move=> x ax u; rewrite hom_compE.
  have [_ le _] := norm _ ax.
  exact (le_trans (cap _ ax _) (ler_pM cn (real_seminorm_nonnegative gy.1 _) ck (le u))).
move=> x ax.
have [le bound cost] := norm _ ax.
have [first second] := close _ _ (small _ ax) (small _ base).
have h := le_trans second (ler_wpM2l cn le).
split.
- exact (le_trans first (ler_pM cn (real_seminorm_nonnegative gy.1 _) ck le)).
move=> u; rewrite !hom_compE.
have a := norm_operator_bound (op (D (L x)-D (L 0))) (M x u).
rewrite (linB (hom_eval_linear _)) in a.
have h0 := real_seminorm_nonnegative gx.1 x.
have h1 := real_seminorm_nonnegative gx.1 u.
have first0 := le_trans (le_trans a (ler_wpM2r (real_seminorm_nonnegative gy.1 _) h))
  (ler_wpM2l (mulr_ge0 cn h0) (bound _)).
have second0 := le_trans (cap _ base _) (ler_wpM2l cn (cost u)).
rewrite (linB (hom_linear _)) mulrA in second0.
have h2 := real_seminorm_triangle gv.1 (D (L x) (M x u)-D (L 0) (M x u))
    (D (L 0) (M x u)-D (L 0) (M 0 u)).
rewrite addrA subrK in h2.
apply: le_trans (le_trans h2 (lerD first0 second0)) _.
by rewrite /k !mulrDl; have := mulr_ge0 h0 h1; rewrite mul1r; lra.
Qed.
End FailureFrameControl.
