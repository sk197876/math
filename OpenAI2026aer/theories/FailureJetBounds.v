(** OpenAI (2026), Lemma 7.2. Uniform derivative bounds in the dilated cylinder. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureJetBounds.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation H := (Hom X Y).
Local Notation J := (Hom X H).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).
Variables (ON : H -> R) (OJ : J -> R).
Hypotheses (go : is_real_norm ON) (gj : is_real_norm OJ)
  (op : forall L, is_norm_operator_norm NX NY L (ON L))
  (oj : forall L, is_norm_operator_norm NX ON L (OJ L)).
Local Notation P := [the lmodType R of (H* J)%type].
Local Notation N := (@aer_glued_product_norm R H J ON OJ).
Local Notation GN := (@aer_glued_product_metric R H J ON OJ go gj).
Local Notation T := (Hom X J).



Variables (A : set X) (f : X -> Y) (k : nat) (s C : R).

(** Source for [aer_failure_unit_jet]: blueprint eq:ce:physicalparameters.
    With the prescribed choice of s every derivative
    through order k is bounded by C s in the new units. *)
Lemma aer_failure_unit_jet :
    0 < s <= 1 -> 0 <= C ->
    jet A f k s (C* s^+k* s) -> jet A f k 1 (C* s).
Proof.
move=> /andP[sp s1] cp [cf bd].
split=> // i ik x ax d dx.
have low : 0 <= s <= 1 by rewrite (ltW sp) s1.
apply: le_trans (bd _ ik _ ax _ dx) _.
rewrite expr1n divr1 ler_pdivrMr ?exprn_gt0 // mulrAC.
by apply: (ler_wpM2l (mulr_ge0 cp (ltW sp))); exact (aer_failure_powers low ik).
Qed.

(** Source for [aer_failure_jet_bounds]: blueprint eq:ce:physicalparameters.
    The norms for the second and third derivatives are
    the iterated operator norms. *)
Theorem aer_failure_jet_bounds L M D :
    (3 <= k)%N -> 0 <= C -> jet A f k 1 C ->
    @aer_glued_fields R X Y NX NY gx ON OJ go gj A f L M D ->
    forall x, A x ->
    [ /\ ON (L x) <= C, OJ (M x) <= C, N (L x,M x) <= 2* C &
      forall v, N (product_pair_hom (M x) (D x) v) <= 2* C* NX v ].
Proof.
move=> k3 cn jf [_ _ dl dm dd] x ax.
have [first second third] := @aer_glued_jet_evaluation R X Y NX NY gx gy ON OJ go gj
  op oj A f k 1 C L M x _ k3 ltr01 cn jf dl dm ax (dd _ ax).
rewrite ?expr1n !divr1 in first second third.
split=> //.
- change (is_true (ON (L x)+OJ (M x) <= 2* C)).
  by rewrite mulr_natl mulr2n; exact (lerD first second).
move=> v; rewrite product_pair_homE.
change (is_true (ON (M x v)+OJ (D x v) <= 2* C* NX v)).
have le := le_trans (norm_operator_bound (oj (M x)) v)
  (ler_wpM2r (real_seminorm_nonnegative gx.1 _) second).
by rewrite -mulrA mulr_natl mulr2n; exact (lerD le (third v)).
Qed.
End FailureJetBounds.
