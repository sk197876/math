(** OpenAI (2026), Lemma 7.1. The product rule for the moment system *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative FitProductValues FitMomentOperator FitFluxValues FitDensityRule
  FitIteration FitResolvent FitJacobi FitJacobiValue.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitJacobiProduct.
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
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation M := (m%:R:R).
Variable t : int.
Hypothesis tp : 0 <= t.
Variable G : base.
Local Notation flux := (@aer_fit_moment_flux R m G).
Variable B : R.
Hypothesis gb : forall i j, W (t+2) (G i j) B.
Local Notation d0 u i j := (d j (mul (G i j) u)).
Local Notation e0 u i j := (d i (d0 u i j)).
Hypothesis symmetric : forall i j, G i j = G j i.
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation Y := (#|J|%:R:R).
Local Notation sub a b := (fun k => a k-b k).
Local Notation cst := (@aer_fit_constant R m).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation L0 := (@aer_fit_density_laplacian R m G).
Variable Z : J -> J -> 'I_m -> coeff.
Local Notation P0 := (@aer_fit_jacobi R m J G D Z).
Variables H K : R.
Hypotheses (db : forall i j, W (t+2) (D i j) H)
  (zb : forall r h i, W t (Z r h i) K).
Local Notation cost A := (M*(M*(B*A))+Y*(M*(K*(M*(B*A))))).
Local Notation drift a r h i := (mul (Z r h i) (flux (a h) i)).
Local Notation times a b := (fun j => mul a (b j)).


(** Source for [aer_fit_displacement_value]: blueprint ce:fit.
    This is the operator acting on the vertical displacement,
    after the projected density has been removed. *)
Definition aer_fit_displacement_value (b : field) r x :=
  (\sum_(i<m) \sum_(j<m) V (G i j) x*V (d i (d j (b r))) x)+
  (\sum_h \sum_(i<m) V (Z r h i) x*
      (\sum_(j<m) V (G i j) x*V (d j (b h)) x)).
Local Notation Q := aer_fit_displacement_value.

(** Source for [aer_fit_density_remainder]: blueprint ce:fit.
    Only the density flux and its divergence occur in the
    remainder. Both have estimates in negative orders. *)
Definition aer_fit_density_remainder (a : coeff) (b : field) r x :=
  V (L0 a) x*V (b r) x+
    2*(\sum_(i<m) V (flux a i) x*V (d i (b r)) x)+
    (\sum_h \sum_(i<m) V (Z r h i) x*(V (flux a i) x*V (b h) x)).
Local Notation rem := aer_fit_density_remainder.

(** Source for [aer_fit_jacobi_product]: blueprint ce:fit.
    Separate the displacement operator from the products
    with the density flux. *)
Theorem aer_fit_jacobi_product a b A D0 r x :
  W (t+2) a A -> S (t+2) b D0 ->
  V (P0 (times a b) r) x = V a x*Q b r x+rem a b r x.
Proof.
move=> ac bc.
have high : 0 <= t+2 by rewrite addr_ge0.
have full j := aer_fit_multiply_smooth high ac (bc j).
have value := (@aer_fit_jacobi_value R m t tp G B gb J Z H K db zb
  (times a b) (A*D0) r x full).2.
have one :=
  @aer_fit_density_rule R m t tp G B gb symmetric a (b r) A D0 x ac (bc r).
have two :
    (\sum_h \sum_(i<m) V (Z r h i) x*V (flux (mul a (b h)) i) x) =
    (\sum_h \sum_(i<m) V (Z r h i) x*(V (flux a i) x*V (b h) x))+
    V a x*(\sum_h \sum_(i<m) V (Z r h i) x*
      (\sum_(j<m) V (G i j) x*V (d j (b h)) x)).
  rewrite [in RHS]mulr_sumr -big_split /=.
  apply: eq_bigr=> h _; rewrite [in RHS]mulr_sumr -big_split /=.
  apply: eq_bigr=> i _; rewrite (aer_fit_flux_product tp gb _ _ ac (bc h)).
  by ring.
rewrite value one two /Q /rem.
by ring.
Qed.
End FitJacobiProduct.
