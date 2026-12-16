(** OpenAI (2026), Lemma 7.1. Differentiating a power of a cut-off *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGradientPower.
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
Local Notation cut z n a := (iter n (mul z) a).


(** Source for [aer_fit_cut_order]: blueprint ce:fit.
    Each cut-off costs at most its multiplier norm. *)
Lemma aer_fit_cut_order t b a K A n :
  W `|t| b K -> W t a A -> W t (cut b n a) (K^+n*A).
Proof.
move=> bc ac; elim: n=> [|n ih].
- by rewrite expr0 mul1r.
rewrite exprS -mulrA; exact (aer_fit_multiply_bound bc ih).
Qed.

(** Source for [aer_fit_cut_smooth]: blueprint ce:fit.
    Retain the full order when the cut-off has the same
    nonnegative order as the input. *)
Lemma aer_fit_cut_smooth t b a K A n :
  0 <= t -> W t b K -> W t a A -> W t (cut b n a) (K^+n*A).
Proof.
move=> tp bc ac; apply: aer_fit_cut_order=> //.
by rewrite ger0_norm.
Qed.

Variables (T : int) (a b : coeff) (A K : R).
Hypotheses (tp : 0 <= T) (ac : W (T+1) a A) (bc : W (T+1) b K).

(** Source for [aer_fit_cut_derivative]: blueprint ce:fit.
    One derivative on any of the cut-offs contributes
    the same term. *)
Theorem aer_fit_cut_derivative n i :
  d i (cut b n.+1 a) =
  (fun k => (n.+1%:R:C)*mul (d i b) (cut b n a) k+cut b n.+1 (d i a) k).
Proof.
have pos : 0 <= T+1 by rewrite addr_ge0.
have low : T <= T+1 by rewrite lerDl ler01.
have b0 : W `|T| b K by rewrite ger0_norm //; exact (aer_fit_wiener_order low (le_refl _) bc).
have b1 : W (`|T|+1) b K by rewrite ger0_norm.
have db := aer_fit_differentiation_bound i bc.
have db0 : W `|T| (d i b) K by rewrite ger0_norm.
have da := aer_fit_differentiation_bound i ac.
have full r := aer_fit_cut_smooth r pos bc ac.
have ca r := aer_fit_wiener_order low (le_refl _) (full r).
elim: n=> [|n ih].
- rewrite (aer_fit_multiply_leibniz i b1 ac).
  by apply: funext=> k; rewrite mul1r.
have left := aer_fit_multiply_bound db0 (ca n).
have right := aer_fit_cut_order n.+1 b0 da.
have scale := aer_fit_wiener_scale (n.+1%:R:C) left.
rewrite (aer_fit_multiply_leibniz i b1 (full n.+1)) ih.
rewrite (aer_fit_multiply_add b0 scale right)
  (aer_fit_multiply_scale _ b0 left)
  (aer_fit_multiply_interchange b0 db0 (ca n)).
apply: funext=> k.
change (mul (d i b) (cut b n.+1 a) k+
  (n.+1%:R*mul (d i b) (cut b n.+1 a) k+cut b n.+2 (d i a) k) =
  n.+2%:R*mul (d i b) (cut b n.+1 a) k+cut b n.+2 (d i a) k).
have succ : (n.+2%:R:C) = n.+1%:R+1 by rewrite -addn1 natrD.
by rewrite succ; ring.
Qed.
End FitGradientPower.
