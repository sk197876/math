(** OpenAI (2026), Lemma 7.1. Successive multiplications of a distribution *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAssociative.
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
Local Notation prod := (fun x y : C => x*y).
Local Notation mul := (@aer_fit_multiply R m).
Variables (t : int) (a b c : coeff) (A B D : R).
Hypotheses (ac : W `|t| a A) (bc : W `|t| b B) (cc : W t c D).
Variable k : L.
Local Notation term p := (a p.1*b p.2*c (k-(p.1+p.2))).

(** Source for [aer_fit_triple_term]: blueprint eq:ce:inverse.
    Reserve the weight of the output frequency before summing
    the two smooth factors. *)
Lemma aer_fit_triple_term (i j : L) :
  w t k*N (a i*b j*c (k-(i+j))) <=
    (w `|t| i*N (a i))*(w `|t| j*N (b j))*D.
Proof.
pose l := k-(i+j).
have first := @aer_fit_weight_product R m t i (j+l).
have second := @aer_fit_weight_product R m t j l.
have eqn : i+(j+l) = k by rewrite /l addrA addrC subrK.
rewrite eqn in first.
have rate : w t k <= w `|t| i*w `|t| j*w t l.
  rewrite -mulrA; exact (le_trans first (ler_wpM2l (ltW (wp _ _)) second)).
have bound : w t l*N (c l) <= D
  by have := cc [fset l]; rewrite big_seq_fset1.
rewrite !complex_modulus_mul.
apply: le_trans (ler_wpM2r (mulr_ge0 (mulr_ge0 (complex_modulus_ge0 _)
  (complex_modulus_ge0 _)) (complex_modulus_ge0 _)) rate) _.
have perm : w `|t| i*w `|t| j*w t l*(N (a i)*N (b j)*N (c l)) =
    (w `|t| i*N (a i))*(w `|t| j*N (b j))*(w t l*N (c l)) by ring.
rewrite perm; apply: ler_wpM2l _ bound.
by rewrite !mulr_ge0 ?complex_modulus_ge0 ?ltW ?wp.
Qed.

(** Source for [aer_fit_triple_sum]: blueprint eq:ce:inverse.
    The double series for the coefficient converges absolutely. *)
Lemma aer_fit_triple_sum :
  exists z, sum (fun p : L*L => term p) z.
Proof.
have pos := aer_fit_wiener_nonnegative ac.
have dp := aer_fit_wiener_nonnegative cc.
apply: (@aer_fit_absolute_sum_exists R _ CR N gn complete _ (A*B*D/w t k)).
apply: (@aer_fit_rectangle_bound R _ _ _ _ _ _).
- move=> p; exact: complex_modulus_ge0.
move=> U V; rewrite ler_pdivlMr ?wp // mulrC mulr_sumr.
pose v j := w `|t| j*N (b j).
have vn : 0 <= \sum_(j <- V) v j.
  by apply: sumr_ge0=> j _; exact (mulr_ge0 (ltW (wp _ _)) (complex_modulus_ge0 _)).
have big := ler_wpM2r dp (le_trans (ler_wpM2r vn (ac U)) (ler_wpM2l pos (bc V))).
apply: le_trans _ big.
rewrite !mulr_suml; apply: ler_sum=> i _ /=.
rewrite /v !mulr_sumr mulr_suml; apply: ler_sum=> j _ /=.
exact (aer_fit_triple_term i j).
Qed.

(** Source for [aer_fit_multiply_associative]: blueprint eq:ce:inverse.
    Sum first over the second input frequency, then over pairs
    with a fixed sum. Both orders give the same coefficient. *)
Theorem aer_fit_multiply_associative :
  mul a (mul b c) k = mul (mul a b) c k.
Proof.
have [z total] := aer_fit_triple_sum.
have one i : sum (fun j => a i*b j*c (k-(i+j))) (a i*mul b c (k-i)).
  have same : (fun j => a i*b j*c (k-(i+j))) =
      (fun j => a i*(b j*c (k-i-j))).
    by apply: funext=> j; rewrite opprD addrA mulrA.
  rewrite same; exact (aer_fit_sum_left (a i) (aer_fit_multiply_sum (k-i) bc cc)).
have left := @aer_fit_sum_rows R _ CR N _ gn _ _ z total one.
have left0 := aer_fit_multiply_sum k ac (aer_fit_multiply_bound bc cc).
have equ := aer_fit_sum_unique gn left0 left.
pose h (p : L*L) := (p.2,p.1-p.2).
pose r (p : L*L) := (p.1+p.2,p.1).
have hr : cancel h r by move=> [i j]; rewrite /h /r /= addrC subrK.
have rh : cancel r h by move=> [i j]; rewrite /h /r /= [i+j]addrC addrK.
have change0 := @aer_fit_sum_permutation R _ CR N _ h r _ z hr rh total.
have two p : sum (fun i => term (h (p,i))) (mul a b p*c (k-p)).
  have same : (fun i => term (h (p,i))) =
      (fun i => a i*b (p-i)*c (k-p)).
    by apply: funext=> i; rewrite /h /= [i+(p-i)]addrC subrK.
  have first := @aer_fit_multiply_sum R m `|t| a b A B p.
  rewrite ger0_norm ?normr_ge0 // in first.
  rewrite same; exact (aer_fit_sum_right _ (first ac bc)).
have right := @aer_fit_sum_rows R _ CR N _ gn _ _ z change0 two.
have low := aer_fit_multiply_smooth (normr_ge0 t) ac bc.
have right0 := aer_fit_multiply_sum k low cc.
exact (eq_trans equ (aer_fit_sum_unique gn right right0)).
Qed.
End FitAssociative.
