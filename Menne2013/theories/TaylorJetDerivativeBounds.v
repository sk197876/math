(** Menne (2013), Lemma 3.21, p. 742. Differentiate the
    Taylor polynomial first, and estimate the resulting remainder
    in the actual operator norm on continuous multilinear maps. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import Hom TensorUP RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormClassHigherUP NormClassHigherFields
  NormHigherDifferentialUP NormHigherDifferentialUnique NormHigherDifferentialGrouping
  NormClassHigherDerivative NormClassZeroPostcompose NormLinearIsometryInverse
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearSealed
  ContinuousMultilinearGroupingFamily NormJetUP NormJetDifferentiation PolynomialFunctions.
From Menne2013 Require Import TaylorJetOscillation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DerivativeBound.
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
Variables (f : H -> R) (D : forall j, H -> Z j).
Hypotheses (hD : forall j x, has_norm_higher_differential N ev ZN setT f j x (D j x))
  (hC : forall j, norm_class_zero N (ZN j) setT (D j)).
Variable p : nat.
Local Notation hNp :=
  (continuous_multilinear_norm_is_norm hNS (hZ p)).
Local Notation W :=
  (fun j => @ContinuousMultilinear.space R j H (Z p) N (ZN p) hN hNp).
Local Notation ew :=
  (fun j => @ContinuousMultilinear.evaluation R j H (Z p) N (ZN p) hN hNp).
Local Notation WN :=
  (fun j => @ContinuousMultilinear.norm R j H (Z p) N (ZN p) hN hNp).
Local Notation hW :=
  (fun j => @ContinuousMultilinear.laws R j H (Z p) N (ZN p) hN hNp).

(** Source for [menne_taylor_derivative_oscillation_bound]: Menne
    (2013), Lemma 3.21, p. 742, for the p-th derivative of Psi-P.
    Grouping the p slots is an isometry, so it leaves the oscillation
    of the top derivative unchanged. *)
Theorem menne_taylor_derivative_oscillation_bound a q (P : PolynomialFunction H R^o) :
  is_norm_jet_polynomial N ev ZN setT f (p+q)%N a P ->
  exists G : H -> Z p,
    (forall x, has_norm_higher_differential N ev ZN setT P p x (G x)) /\
    forall v s,
      (forall t : R, 0 <= t <= 1 ->
        ZN (p+q)%N (D (p+q)%N (a+t*:v)-D (p+q)%N a) <= s) ->
      ZN p (D p (a+v)-G (a+v)) <= s * (N v)^+q / (q`!)%:R.
Proof.
move=> hP.
have hRep x z : has_norm_higher_differential N ev ZN setT f p x z -> D p x=z.
  exact: (norm_higher_differential_unique hN hNS hZ (hD p x)).
have [Q [hQ hQjet]] := @norm_jet_differentiation R p q H R^o N NS hN hNS
  Z ev ZN hZ W ew WN hW setT f a P (D p) hP hRep.
pose Dom := [set x | exists z, has_norm_higher_differential N ev ZN setT f p x z].
have hDom : Dom = setT.
  apply/seteqP; split=> x _; first exact I.
  by exists (D p x).
change (is_norm_jet_polynomial N ew WN Dom (D p) q a Q) in hQjet.
rewrite hDom in hQjet.
exists Q; split; first exact: hQ.
have [J [K [hJ [hJN [hJK hKJ]]]]] :=
  @continuous_multilinear_grouping_family_exists R p H R^o N NS hN hNS Z ev ZN hZ W ew WN hW.
pose E j x := J j (D (p+j)%N x).
have hE j x : has_norm_higher_differential N ew WN setT (D p) j x (E j x).
  have h := @norm_higher_differential_grouping R H R^o N NS hN
    Z ev ZN hZ p W ew WN J K hJ hJN hJK hKJ setT f (D p) hRep j x (E j x).
  change (has_norm_higher_differential N ew WN Dom (D p) j x (E j x) <->
    exists z : Z (p+j)%N,
      has_norm_higher_differential N ev ZN setT f (p+j)%N x z /\ E j x = J j z) in h.
  rewrite hDom in h.
  apply: h.2; by exists (D (p+j)%N x); split; first exact: hD.
have hEc j : norm_class_zero N (WN j) setT (E j).
  exact: (@norm_class_zero_postcompose R H (Z (p+j)%N) (W j) N
    (ZN (p+j)%N) (WN j) (continuous_multilinear_norm_is_norm hNS (hZ (p+j)%N))
    setT (D (p+j)%N) (J j) (hC (p+j)%N)
    (@norm_linear_isometry_bounded R (Z (p+j)%N) (W j) (ZN (p+j)%N) (WN j) (J j) (hJN j))).
move=> v s hOsc.
apply: (@menne_taylor_jet_oscillation_bound R H (Z p) N (ZN p) hN hNp
  W ew WN hW (D p) E hE hEc a v s q Q hQjet)=> t ht.
by rewrite /E -linearB hJN; exact: hOsc.
Qed.
End DerivativeBound.
