(** Menne (2013), Lemma 3.21, p. 742. Taylor's inequality controls
    each derivative of the remainder by the oscillation of the top
    derivative and the corresponding power of the distance. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import Hom TensorUP RealNormUP NormDifferentialUP
  NormClassOneUP NormHigherDifferentialUP NormHigherDifferentialUnique
  ContinuousMultilinearUP ContinuousMultilinearZero ContinuousMultilinearNorm
  NormTaylorRemainderBound NormJetUP PolynomialFunctions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Oscillation.
Variable R : realType.
Variables X Y : lmodType R.
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variable Z : nat -> lmodType R.
Variable ev : forall j, {ffun 'I_j -> X} -> Hom (Z j) Y.
Variable ZN : forall j, Z j -> R.
Hypothesis hZ : forall j, is_continuous_multilinear_space NX NY (@ev j) (@ZN j).
Variable f : X -> Y.
Variable D : forall j, X -> Z j.
Hypothesis hD : forall j x, has_norm_higher_differential NX ev ZN setT f j x (D j x).
Hypothesis hC : forall j, norm_class_zero NX (@ZN j) setT (D j).

(** Source for [menne_taylor_jet_oscillation_bound]: Menne (2013),
    Lemma 3.21, by the Taylor formula cited there. The bound also
    holds when the Taylor polynomial has degree zero. *)
Lemma menne_taylor_jet_oscillation_bound a v s q (Q : PolynomialFunction X Y) :
  is_norm_jet_polynomial NX ev ZN setT f q a Q ->
  (forall t : R, 0 <= t <= 1 -> @ZN q (D q (a+t*:v)-D q a) <= s) ->
  NY (f (a+v)-Q (a+v)) <= s * (NX v)^+q / (q`!)%:R.
Proof.
move=> hQ hOsc.
have [E [hE hEval]] := norm_jet_polynomial_expansion hQ.
have hValue : Q (a+v) = norm_taylor_value ev D a v q.
  rewrite hEval [a+v-a]addrAC subrr add0r /norm_taylor_value.
  apply: eq_bigr=> i _.
  have hi : (i<=q)%N by rewrite -ltnS; exact: ltn_ord.
  by rewrite (norm_higher_differential_unique hNX hNY hZ (hE i hi) (hD i a)).
rewrite hValue.
clear hQ hE hEval hValue E.
case: q hOsc=> [|q] hOsc.
- rewrite /norm_taylor_value big_ord1 /= invr1 scale1r expr0 !mulr1.
  have h0 y : @ev 0%N [ffun _ : 'I_0 => v] (D 0%N y) = f y.
    have he : [ffun _ : 'I_0 => v] = [ffun _ : 'I_0 => (0:X)]
      := zero_arity_arguments_unique _ _.
    by rewrite he; exact: (hD 0%N y).2.
  have h01 : (0 : R) <= 1 := ler01.
  have h11 : (1 : R) <= 1 := lexx _.
  have h := hOsc 1 (introT andP (conj h01 h11)).
  rewrite scale1r (continuous_multilinear_zero_norm hNY (hZ 0%N)) in h.
  rewrite linearB /= in h.
  have he : [ffun _ : 'I_0 => (0:X)] = [ffun _ : 'I_0 => v]
    := zero_arity_arguments_unique _ _.
  by rewrite he !h0 in h; rewrite h0.
exact: (@norm_taylor_remainder_oscillation_bound R X Y NX NY hNX hNY
  Z ev ZN hZ setT f D a v q s (fun j _ x _ => hD j x) (hC q.+1)
  (fun t _ => I) hOsc).
Qed.
End Oscillation.
