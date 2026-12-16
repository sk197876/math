(** OpenAI (2026), Lemma 7.1. Inverting a second-order perturbation of the Laplacian *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitEllipticMap.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation cst := (@aer_fit_constant R m).
Local Notation lap := (@aer_fit_laplacian R m).
Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation G := (@aer_fit_second_order R m J I source p q c).
Variables (b : coeff) (B eps : R).
Local Notation H := ((1+m%:R)^+2*(1+B)+1).
Local Notation price := (#|I|%:R*eps).
Hypotheses (unit : b 0 = 1) (small : H*price <= 1/2).

(** Source for [aer_fit_elliptic]: blueprint eq:ce:inverse.
    Use the Laplacian with its usual differential sign. The
    coefficient system contains only the perturbation. *)
Definition aer_fit_elliptic (a : field) : field :=
  fun j k => lap (a j) k+G a j k.
Local Notation P := aer_fit_elliptic.

(** Source for [aer_fit_elliptic_on_torus]: blueprint eq:ce:inverse.
    An auxiliary term proportional to the prescribed bump
    restores the mean. It vanishes on the working ball. *)
Theorem aer_fit_elliptic_on_torus t f M :
  W t b B -> (forall j r, W `|t| (c j r) eps) ->
  0 <= M -> S t f M ->
  exists a, S (t+2) a (2*(H*M)) /\
    forall j k, P a j k = f j k-a j 0*b k.
Proof.
move=> bb cc mp fc.
have init := @aer_fit_second_zero R m J I source p q c t eps cc.
have lip := @aer_fit_second_lipschitz R m J I source p q c t eps cc.
have [a [ac eqn]] := @aer_fit_neumann R m J t b B unit bb G price f
  init small lip M mp fc.
exists a; split=> // j k.
by rewrite /P -(eqn j k) /aer_fit_augmented [lap _ _+_+_]addrAC addrK.
Qed.

(** Source for [aer_fit_one_gain]: blueprint eq:ce:inverse.
    A single coefficient estimate applies to the two consecutive
    lines of the regularity scale used in a gain of one order. *)
Theorem aer_fit_one_gain s a A D :
  W (s-1) b B -> (forall j r, W `|s-2| (c j r) eps) ->
  (forall j r, W `|s-1| (c j r) eps) ->
  0 <= A -> 0 <= D -> S s a A -> S (s-1) (P a) D ->
  S (s+1) a (2*(H*(D+A*B))).
Proof.
move=> bb c0 c1 ap dp ac eqn.
have same : s-2+1 = s-1 by rewrite -addrA.
have cc j r : W `|s-2+1| (c j r) eps by rewrite same; exact (c1 _ _).
have bc : W (s-2+1) b B by rewrite same.
have init := @aer_fit_second_zero R m J I source p q c (s-2) eps c0.
have low := @aer_fit_second_lipschitz R m J I source p q c (s-2) eps c0.
have high := @aer_fit_second_lipschitz R m J I source p q c (s-2+1) eps cc.
exact (@aer_fit_elliptic_step R m J (s-2) b B G price unit bc init small
  low high s a A D (esym (subrK _ _)) ap dp ac eqn).
Qed.
End FitEllipticMap.
