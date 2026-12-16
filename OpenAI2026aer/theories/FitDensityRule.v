(** OpenAI (2026), Lemma 7.1. Double divergence of a smooth density times a function *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative FitProductValues FitMomentOperator FitFluxValues.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDensityRule.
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


(** Source for [aer_fit_density_laplacian]: blueprint ce:fit.
    Apply the second divergence to the density flux. *)
Definition aer_fit_density_laplacian (a : coeff) (k : L) :=
  \sum_(i<m) d i (flux a i) k.
Local Notation L0 := aer_fit_density_laplacian.

(** Source for [aer_fit_density_bound]: blueprint ce:fit.
    Summation over the two free indices costs one dimension
    factor for each of the divergences. *)
Lemma aer_fit_density_bound a A :
  W (t+2) a A -> W t (L0 a) (M*(M*(B*A))).
Proof.
move=> ac.
have full i := aer_fit_differentiation_bound i (aer_fit_flux_bound tp gb i ac).
have bd := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun i => d i (flux a i)) _ full.
by rewrite card_ord in bd.
Qed.

(** Source for [aer_fit_density_value]: blueprint ce:fit.
    Express the second divergence by double contraction. *)
Lemma aer_fit_density_value a A x :
  W (t+2) a A ->
  V (L0 a) x = \sum_(i<m) \sum_(j<m) V (e0 a i j) x.
Proof.
move=> ac.
have full i := aer_fit_differentiation_bound i (aer_fit_flux_bound tp gb i ac).
rewrite /L0 (@aer_fit_uniform_value_sum R m t tp [the finType of 'I_m]
  (fun i => d i (flux a i)) _ x full).
by apply: eq_bigr=> i _; exact (aer_fit_flux_derivative tp gb i x ac).
Qed.

(** Source for [aer_fit_density_mixed]: blueprint ce:fit.
    Sum first over the index differentiated on the density.
    The two mixed terms agree by symmetry. *)
Lemma aer_fit_density_mixed a A b x :
  W (t+2) a A ->
  (\sum_(i<m) \sum_(j<m) V (d0 a i j) x*V (d i b) x) =
    \sum_(i<m) V (flux a i) x*V (d i b) x.
Proof.
move=> ac; apply: eq_bigr=> i _.
by rewrite (aer_fit_flux_value tp gb i x ac) mulr_suml.
Qed.

(** Source for [aer_fit_density_rule]: blueprint ce:fit.
    The product formula separates the principal term and
    the two terms containing derivatives of the projected
    density. *)
Theorem aer_fit_density_rule a b A D x :
  W (t+2) a A -> W (t+2) b D ->
  V (L0 (mul a b)) x =
    V (L0 a) x*V b x+
    2*(\sum_(i<m) V (flux a i) x*V (d i b) x)+
    V a x*(\sum_(i<m) \sum_(j<m) V (G i j) x*V (d i (d j b)) x).
Proof.
move=> ac bc.
have high : 0 <= t+2 by rewrite addr_ge0.
have eqn :
    (\sum_(i<m) \sum_(j<m) V (d i (mul (G i j) a)) x*V (d j b) x) =
      \sum_(i<m) V (flux a i) x*V (d i b) x.
  rewrite exchange_big -(aer_fit_density_mixed b x ac).
  by apply: eq_bigr=> i _; apply: eq_bigr=> j _; rewrite (symmetric j i).
have expand i :
    (\sum_(j<m) V (e0 (mul a b) i j) x) =
      (\sum_(j<m) V (e0 a i j) x)*V b x+
      (\sum_(j<m) V (d0 a i j) x*V (d i b) x)+
      ((\sum_(j<m) V (d i (mul (G i j) a)) x*V (d j b) x)+
       V a x*(\sum_(j<m) V (G i j) x*V (d i (d j b)) x)).
  rewrite !mulr_suml !mulr_sumr -!big_split /=.
  apply: eq_bigr=> j _.
  by rewrite (aer_fit_flux_product_pair tp gb i j x ac bc); ring.
rewrite (aer_fit_density_value x (aer_fit_multiply_smooth high ac bc)).
under eq_bigr do rewrite expand.
rewrite !big_split /= -mulr_suml -mulr_sumr eqn
  (aer_fit_density_mixed b x ac) (aer_fit_density_value x ac).
by ring.
Qed.
End FitDensityRule.
