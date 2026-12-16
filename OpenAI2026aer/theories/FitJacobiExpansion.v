(** OpenAI (2026), Lemma 7.1. Double divergence of the projected moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitSecondOrder FitEllipticMap FitJacobi.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitJacobiExpansion.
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
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation part := (@aer_fit_partial R m).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation pair := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((pair * (bool*bool)) + ((J * pair) * bool))%type]).
Variables (G D : base) (Z : drift).
Local Notation op0 := (@aer_fit_jacobi R m J G D Z).
Local Notation div0 := (@aer_fit_jacobi_divergence R m J G D Z).
Variables (t : int) (a : field) (A B H K : R).
Hypotheses (ab : S (t+2) a A)
  (gb : forall i j, W (`|t|+1) (G i j) B)
  (db : forall i j, W (`|t|+2) (D i j) H)
  (zb : forall r h i, W `|t| (Z r h i) K).


(** Source for [aer_fit_drift_product]: blueprint ce:fit.
    Apply the product rule before multiplying by the drift.
    Associativity holds in the prescribed negative order. *)
Lemma aer_fit_drift_product r h i j k :
  mul (Z r h i) (d j (mul (G i j) (a h))) k =
    mul (mul (Z r h i) (d j (G i j))) (a h) k+
    mul (mul (Z r h i) (G i j)) (d j (a h)) k.
Proof.
have eqn : t+2 = t+1+1 by rewrite -addrA.
have ac := ab h; rewrite eqn in ac.
have a1 := @aer_fit_partial_bound R m (t+1) None _ _ ac.
have a0 := @aer_fit_partial_bound R m t None _ _ a1.
have da := @aer_fit_differentiation_bound R m t j _ _ a1.
have g0 := @aer_fit_partial_bound R m `|t| None _ _ (gb i j).
have dg := @aer_fit_differentiation_bound R m `|t| j _ _ (gb i j).
have z := zb r h i.
rewrite (aer_fit_multiply_leibniz j (gb i j) a1).
rewrite (aer_fit_multiply_add z (aer_fit_multiply_bound dg a0)
  (aer_fit_multiply_bound g0 da)).
by rewrite (aer_fit_multiply_associative z dg a0)
  (aer_fit_multiply_associative z g0 da).
Qed.

(** Source for [aer_fit_pair_sum]: blueprint ce:fit.
    Separate the two factors of a finite label set. *)
Lemma aer_fit_pair_sum (I H0 : finType) (f : I*H0 -> C) :
  (\sum_p f p) = \sum_i \sum_h f (i,h).
Proof. by rewrite pair_bigA; apply: eq_bigr=> -[i h] _. Qed.

(** Source for [aer_fit_jacobi_expansion]: blueprint ce:fit.
    Sum the four second order terms and the two terms
    containing the drift. *)
Theorem aer_fit_jacobi_expansion : op0 a = div0 a.
Proof.
apply: funext=> r; apply: funext=> k.
rewrite /op0 /aer_fit_elliptic /aer_fit_second_order /div0 big_sumType /=.
congr (_+(_+_)).
- rewrite aer_fit_pair_sum.
  rewrite [in RHS]pair_bigA.
  apply: eq_bigr=> -[i j] _ /=.
  rewrite aer_fit_pair_sum big_bool !big_bool /=.
  by rewrite (aer_fit_multiply_second i j (db i j) (ab r)).
rewrite aer_fit_pair_sum aer_fit_pair_sum; apply: eq_bigr=> h _.
rewrite [in RHS]pair_bigA; apply: eq_bigr=> -[i j] _ /=.
by rewrite big_bool /= aer_fit_drift_product.
Qed.
End FitJacobiExpansion.
