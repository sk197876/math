(** Menne (2013), Lemma 3.21, p. 742. The highest differential of
    the Taylor polynomial is the original highest differential at
    the centre. This is the degree-zero case of differentiating a jet. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import Hom TensorUP RealNormUP NormDifferentialUP
  NormHigherDifferentialUP NormHigherDifferentialUnique
  ContinuousMultilinearUP ContinuousMultilinearZero ContinuousMultilinearNorm
  ContinuousMultilinearSealed NormJetUP NormJetDifferentiation
  NormTaylorRemainderBound PolynomialFunctions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConstantTop.
Variable R : realType.
Variable H : lmodType R.
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).

(** Source for [menne_taylor_polynomial_top]: Menne (2013), Lemma 3.21.
    The k-th derivative of P is D^k Psi(a) everywhere. *)
Lemma menne_taylor_polynomial_top f k a (D : H -> Z k) (P : PolynomialFunction H R^o) :
  (forall x, has_norm_higher_differential N ev ZN setT f k x (D x)) ->
  is_norm_jet_polynomial N ev ZN setT f k a P ->
  forall x, has_norm_higher_differential N ev ZN setT P k x (D a).
Proof.
move=> hD hP x.
have hRep y z : has_norm_higher_differential N ev ZN setT f k y z -> D y=z.
  exact: (norm_higher_differential_unique hN hNS hZ (hD y)).
pose hNk := continuous_multilinear_norm_is_norm hNS (hZ k).
pose W j := @ContinuousMultilinear.space R j H (Z k) N (ZN k) hN hNk.
pose ew j := @ContinuousMultilinear.evaluation R j H (Z k) N (ZN k) hN hNk.
pose WN j := @ContinuousMultilinear.norm R j H (Z k) N (ZN k) hN hNk.
pose hW j := @ContinuousMultilinear.laws R j H (Z k) N (ZN k) hN hNk.
have hP' : is_norm_jet_polynomial N ev ZN setT f (k+0)%N a P by rewrite addn0.
have [Q [hQ hJet]] := @norm_jet_differentiation R k 0 H R^o N NS hN hNS
  Z ev ZN hZ W ew WN hW setT f a P D hP' hRep.
have [E [hE hEval]] := norm_jet_polynomial_expansion hJet.
have hEq : Q x = D a.
  rewrite hEval /norm_taylor_value big_ord1 /= invr1 scale1r.
  rewrite (zero_arity_arguments_unique [ffun _ : 'I_0 => x-a]
    [ffun _ : 'I_0 => (0:H)]).
  have h0 := hE 0%N (leqnn 0).
  exact: h0.2.
by rewrite -hEq; exact: hQ.
Qed.
End ConstantTop.
