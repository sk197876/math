(** OpenAI (2026), Proposition 7.3. The first three multilinear estimates in operator norm *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedJetEvaluation.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).
Local Notation H := (Hom X Y).
Local Notation J := (Hom X H).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).
Variables (ON : H -> R) (OJ : J -> R).
Hypotheses (go : is_real_norm ON) (gj : is_real_norm OJ)
  (op : forall L, is_norm_operator_norm NX NY L (ON L))
  (oj : forall L, is_norm_operator_norm NX ON L (OJ L)).
Variables (A : set X) (f : X -> Y) (k : nat) (r C : R).
Variables (L : X -> H) (M : X -> J).
Local Notation arg a u v := (@multilinear_successor_arguments X a u v).
Local Notation empty := [ffun _ : 'I_0 => (0:X)].


(** Source for [aer_glued_evaluation_differential]: blueprint
    ce:center, eq:ce:geometry. Evaluation on fixed vectors commutes
    with differentiation. Append the new direction on the right. *)
Lemma aer_glued_evaluation_differential i (D : X -> Z i) (E : Z i.+1) (a : X)
    (u : {ffun 'I_i -> X}) :
  (forall z, A z -> HD A f i z (D z)) -> HD A f i.+1 a E ->
  exists G : H,
    has_norm_differential NX NY A (fun z => ev i u (D z)) a G /\
    forall v, G v = ev i.+1 (arg i u v) E.
Proof.
move=> di de.
have [F [df eqn]] := norm_higher_differential_field_step_elim gx di de.
exists (hom_comp (ev i u) F); split.
- exact (norm_differential_postcompose gx df
    (continuous_multilinear_evaluation_bounded gx (law i) u)).
by move=> v; rewrite hom_compE eqn.
Qed.

(** Source for [aer_glued_arguments_product]: blueprint ce:center,
    eq:ce:geometry. The product of the lengths gains the norm of
    the appended direction. *)
Lemma aer_glued_arguments_product i (u : {ffun 'I_i -> X}) v :
  (\prod_(t<i.+1) NX (arg i u v t)) = (\prod_(t<i) NX (u t))*NX v.
Proof.
by rewrite /multilinear_successor_arguments multilinear_arguments_cast_product
  multilinear_arguments_product big_ord1 ffunE.
Qed.

(** Source for [aer_glued_jet_evaluation]: blueprint ce:center,
    eq:ce:geometry. Identify each ordinary operator field with
    evaluation of the corresponding higher differential. Take the
    least homogeneous bound in the first two variables. *)
Theorem aer_glued_jet_evaluation (a : X) (D : Hom X J) :
  (3 <= k)%N -> 0 < r -> 0 <= C -> jet A f k r C ->
  (forall z, A z -> has_norm_differential NX NY A f z (L z)) ->
  (forall z, A z -> has_norm_differential NX ON A L z (M z)) ->
  A a -> has_norm_differential NX OJ A M a D ->
  [ /\ ON (L a) <= C/r, OJ (M a) <= C/r^+2 &
    forall v, OJ (D v) <= C/r^+3*NX v ].
Proof.
move=> k3 rp cp [cf bd] dl dm aa dd.
have [F [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
have k2 := leq_trans (leqnSn 2) k3.
have k1 := leq_trans (leqnSn 1) k2.
have one z (az : A z) u : L z u = ev 1%N (arg 0%N empty u) (F 1%N z).
  have [G [dg val]] := @aer_glued_evaluation_differential 0%N (F 0%N)
    (F 1%N z) z empty (df _ (leq0n _)) (df _ k1 _ az).
  have same := norm_differential_unique gx gy
    (norm_differential_domain_agreement gx (fun x ax => (df _ (leq0n _) x ax).2) dg)
    (dl _ az).
  by rewrite -same val.
have two z (az : A z) v u :
    M z v u = ev 2%N (arg 1%N (arg 0%N empty u) v) (F 2%N z).
  have [G [dg val]] := @aer_glued_evaluation_differential 1%N (F 1%N)
    (F 2%N z) z (arg 0%N empty u) (df _ k1) (df _ k2 _ az).
  have [G0 [dg0 val0]] := @aer_fixed_differential R X Y NX NY gx gy ON go op
    X NX gx A L z (M z) u (dm _ az).
  have same := norm_differential_unique gx gy
    (norm_differential_domain_agreement gx (fun x ax => one x ax u) dg0) dg.
  by rewrite -val0 same val.
have three w v u : D w v u =
    ev 3%N (arg 2%N (arg 1%N (arg 0%N empty u) v) w) (F 3%N a).
  have [G [dg val]] := @aer_glued_evaluation_differential 2%N (F 2%N)
    (F 3%N a) a (arg 1%N (arg 0%N empty u) v) (df _ k2) (df _ k3 _ aa).
  have [G1 [dg1 val1]] := @aer_fixed_differential R X H NX ON gx go OJ gj oj
    X NX gx A M a D v dd.
  have [G0 [dg0 val0]] := @aer_fixed_differential R X Y NX NY gx gy ON go op
    X NX gx A _ a G1 u dg1.
  have same := norm_differential_unique gx gy
    (norm_differential_domain_agreement gx (fun x ax => two x ax v u) dg0) dg.
  by rewrite -val1 -val0 same val.
have val i (ik : (i <= k)%N) u :
    NY (ev i u (F i a)) <= C/r^+i * (\prod_(t<i) NX (u t)).
  have nz : 0 <= \prod_(t<i) NX (u t)
    by apply: prodr_ge0=> t _; exact (real_seminorm_nonnegative gx.1 _).
  exact (le_trans (multilinear_operator_bound
    (continuous_multilinear_norm_laws (law i) _) u)
    (ler_wpM2r nz (bd _ ik _ aa _ (df _ ik _ aa)))).
have nonneg := real_seminorm_nonnegative gx.1.
have price i : 0 <= C/r^+i by rewrite divr_ge0 // exprn_ge0 ?ltW.
split.
- apply: (norm_operator_least (op _) (divr_ge0 cp (ltW rp))).
  move=> u; rewrite one //.
  by have := val _ k1 (arg 0%N empty u);
    rewrite aer_glued_arguments_product big_ord0 mul1r expr1.
- apply: (norm_operator_least (oj _) (price 2))=> v.
  apply: (norm_operator_least (op _) (mulr_ge0 (price 2) (nonneg v)))=> u.
  rewrite two //.
  by have := val _ k2 (arg 1%N (arg 0%N empty u) v);
    rewrite !aer_glued_arguments_product big_ord0 mul1r [NX u*_]mulrC mulrA.
move=> w; apply: (norm_operator_least (oj _) (mulr_ge0 (price 3) (nonneg w)))=> v.
apply: (norm_operator_least (op _)
  (mulr_ge0 (mulr_ge0 (price 3) (nonneg w)) (nonneg v)))=> u.
rewrite three.
have bd3 := val _ k3 (arg 2%N (arg 1%N (arg 0%N empty u) v) w).
rewrite !aer_glued_arguments_product big_ord0 mul1r in bd3.
apply: le_trans bd3 _.
have eqn : C/r^+3*(NX u*NX v*NX w) = C/r^+3*NX w*NX v*NX u by ring.
by rewrite eqn.
Qed.
End GluedJetEvaluation.
