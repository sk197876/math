(** OpenAI (2026), Proposition 7.3. Finite sums and products at a fixed scale *)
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

From Federer Require Import NormRegularityBilinear ScalarVectorLeibnizBound.
From OpenAI2026aer Require Import GluedJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedJetSum.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation fields := (@norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).
Variables (A : set X) (k : nat) (r : R).
Local Notation jet f M := (@aer_glued_jet R X Y NX NY gx gy A f k r M).


(** Source for [aer_glued_jet_zero]: blueprint ce:center.
    The zero contribution may occur when no cell is active. *)
Lemma aer_glued_jet_zero :
  (forall x, A x -> norm_domain_interior NX A x) -> jet (fun _ => 0) 0.
Proof.
move=> inside; split; first exact (norm_class_constant gx gy 0 k inside).
move=> i _ x ax z dz.
have nil : ev 0%N [ffun _ => (0:X)] 0 = 0 by rewrite (lin0 (hom_linear _)).
have hd := @norm_higher_differential_constant R X Y NX NY gx gy Z ev ZN law
  A inside 0 0 nil i x ax.
have same j : @constant_higher_form R Z 0 j = 0 by case: j.
rewrite same in hd.
by rewrite (norm_higher_differential_unique gx gy law dz hd)
  (real_seminorm_zero (gb i).1) mul0r.
Qed.

(** Source for [aer_glued_jet_sum]: blueprint ce:center.
    The constant grows by at most the number of summands. *)
Theorem aer_glued_jet_sum (I : eqType) (F : I -> X -> Y) C (s : seq I) :
  (forall x, A x -> norm_domain_interior NX A x) ->
  (forall i, i \in s -> jet (F i) C) ->
  jet (fun x => \sum_(i <- s) F i x) ((size s)%:R*C).
Proof.
move=> inside; elim: s=> [|i s ih] terms.
- have same : (fun x => \sum_(j <- [::]) F j x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  by rewrite same /= mul0r; exact (aer_glued_jet_zero inside).
have same : (fun x => \sum_(j <- i::s) F j x) = (fun x => F i x + \sum_(j <- s) F j x).
  by apply: funext=> x; rewrite big_cons.
rewrite same /= -addn1 natrD mulrDl mul1r [(_%:R*C+_)]addrC.
apply: aer_glued_jet_add; first by apply: terms; rewrite in_cons eqxx.
by apply: ih=> j hj; apply: terms; rewrite in_cons hj orbT.
Qed.

Local Notation abs := (fun t : R^o => `|t|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation W := (fun j => @ContinuousMultilinear.space R j X R^o NX abs gx ga).
Local Notation ew := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX abs gx ga).
Local Notation WN := (fun j => @ContinuousMultilinear.norm R j X R^o NX abs gx ga).
Local Notation laws := (fun j => @ContinuousMultilinear.laws R j X R^o NX abs gx ga).
Local Notation scalar u M := (@aer_glued_jet R X R^o NX abs gx ga A u k r M).
Variables (C D : R).

(** Source for [aer_glued_jet_binomial]: blueprint ce:center,
    the estimate of the differentiated product in the gluing
    identity. The powers of the radius add to the total order. *)
Lemma aer_glued_jet_binomial i :
  0 < r -> 0 <= C -> 0 <= D -> (i <= k)%N ->
  \sum_(j < i.+1) ('C(i,j))%:R * ((C/r^+(i-j)%N)*(D/r^+j)) <=
    2^+k*(C*D)/r^+i.
Proof.
move=> rp cp dp ik.
have eqn : \sum_(j < i.+1) ('C(i,j))%:R * ((C/r^+(i-j)%N)*(D/r^+j)) =
    (1+1)^+i*(C*D/r^+i).
  rewrite exprDn mulr_suml; apply: eq_bigr=> j _.
  rewrite !expr1n mul1r -mulr_natr mul1r.
  have ji : (j <= i)%N := ltn_ord j.
  by rewrite mulrACA -invfM -exprD (subnK ji).
rewrite eqn -[in leRHS]mulrA.
apply: (ler_wpM2r (divr_ge0 (mulr_ge0 cp dp) (exprn_ge0 i (ltW rp)))).
rewrite -[k](subnK ik) exprD.
by apply: ler_peMl; rewrite ?exprn_ge0 ?exprn_ege1 ?ler1n.
Qed.

(** Source for [aer_glued_jet_product]: blueprint ce:center.
    Apply the Leibniz estimate of Federer (1969), 3.1.11,
    to each scalar weight and the corresponding difference. *)
Theorem aer_glued_jet_product (u : X -> R) (f : X -> Y) :
  0 < r -> 0 <= C -> 0 <= D -> scalar u C -> jet f D ->
  jet (fun x => u x *: f x) (2^+k*(C*D)).
Proof.
move=> rp cp dp [cu bu] [cf bf].
split; first exact (norm_class_scalar_product cu cf).
move=> i ik x ax z dz.
have [U [du _]] := @norm_class_higher_fields R X R^o NX abs gx ga W ew WN laws A u k cu.
have [F [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
apply: le_trans _ (aer_glued_jet_binomial rp cp dp ik).
exact (@norm_scalar_vector_higher_differential_bound R X Y NX NY gx gy Z ev ZN law
  W ew WN laws A u f k x (fun j => U j x) (fun j => F j x)
  (fun j => C/r^+j) (fun j => D/r^+j) i z ax cu cf
  (fun j jk => du j jk x ax) (fun j jk => df j jk x ax)
  (fun j jk => bu j jk x ax _ (du j jk x ax))
  (fun j jk => bf j jk x ax _ (df j jk x ax)) ik dz).
Qed.
End GluedJetSum.
