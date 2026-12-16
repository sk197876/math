(** Kolasiński, Lemma 10.16(a). The Taylor polynomial of the
    translated and dilated function has the rescaled jets and
    the stated order of remainder on the unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealNormUP Hom ContinuousMultilinearUP ContinuousMultilinearNorm
  NormDifferentialUP NormHigherDifferentialUP NormClassOneUP NormClassOneLaws NormClassZeroComposition
  NormClassZeroArithmetic NormClassHigherRestriction NormAffineDomainDifferentials NormAffineDilationDifferentials
  PolynomialFunctions PolynomialRepresentations.
From MK2 Require Import ComparisonTaylorPolynomialBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonTaylorRescale.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variables (Z : nat -> lmodType R) (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y) (ZN : forall i, Z i -> R).
Arguments ZN i _ : clear implicits.
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variables (A : set X) (f : X -> Y) (D : forall i, X -> Z i) (k : nat) (B h : R) (a : X).
Local Notation source y := (h *: y+a).
Local Notation HD V g i y z := (has_norm_higher_differential NX ev ZN V g i y z).

Theorem mk2_10_16_taylor_polynomial_rescale :
  0 < h -> 0 <= B -> (forall x, A x -> norm_domain_interior NX A x) ->
  (forall y, NX y <= 1 -> A (source y) /\ ZN k.+1 (D k.+1 (source y)) <= B) ->
  (forall i, (i <= k.+1)%N -> forall y, A y -> HD A f i y (D i y)) ->
  norm_class_zero NX (ZN k.+1) A (D k.+1) ->
  exists P : PolynomialFunction X Y,
    (polynomial_degree P <= k)%N /\
    (forall i, (i <= k)%N -> HD setT P i 0 (h^+i *: D i a)) /\
    forall y, NX y <= 1 -> NY (f (source y)-P y) <= 3*(h^+k.+1*B).
Proof.
move=> h0 B0 interior on_ball regular continuous_top.
pose A' := (fun y => A (source y)).
pose D' i y := h^+i *: D i (source y).
have regular' i : (i <= k.+1)%N -> forall y, A' y -> HD A' (fun t => f (source t)) i y (D' i y).
  move=> hi.
  exact: (@norm_higher_differential_affine_precomposition R X Y NX NY hNX hNY Z ev ZN hZ A interior f h a i
    (D i) (regular i hi)).
have affine_class := norm_everywhere_differentiable_class_zero hNX
  (fun y (_ : True) => norm_affine_dilation_differential hNX h a y).
have interior' y : A' y -> norm_domain_interior NX A' y.
  exact: (@norm_affine_preimage_interior R X NX hNX A interior h a y).
have composed : norm_class_zero NX (ZN k.+1) A' (fun y => D k.+1 (source y)).
  exact: (norm_class_zero_open_restriction (fun y (hy : A' y) => conj I hy) interior'
    (norm_class_zero_composition affine_class continuous_top)).
have norm_top := continuous_multilinear_norm_is_norm hNY (hZ k.+1).
have continuous' : norm_class_zero NX (ZN k.+1) A' (D' k.+1).
  exact: (norm_class_zero_scale norm_top (h^+k.+1) composed).
have hpow0 : 0 <= h^+k.+1 := exprn_ge0 _ (ltW h0).
have fits y : NX y <= 1 -> A' y /\ ZN k.+1 (D' k.+1 y) <= h^+k.+1*B.
  move=> Hy; have [Ay upper] := on_ball y Hy.
  split; first exact Ay.
  rewrite /D' (real_seminorm_scale norm_top.1) (ger0_norm hpow0).
  exact: (@ler_wpM2l R (h^+k.+1) hpow0 _ _ upper).
have [P [degree [jets remainder]]] := @mk2_10_16_taylor_polynomial_unit_ball R X Y NX NY hNX hNY Z ev ZN hZ
  A' (fun t => f (source t)) D' k (h^+k.+1*B) (mulr_ge0 hpow0 B0) fits regular' continuous'.
exists P; split; first exact degree.
split; last exact remainder.
move=> i hi; have at_zero := jets i hi.
by rewrite /D' scaler0 add0r in at_zero.
Qed.

End ComparisonTaylorRescale.
