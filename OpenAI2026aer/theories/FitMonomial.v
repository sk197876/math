(** OpenAI (2026), Lemma 7.1. Constants and multiplication by a character *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitResolvent.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMonomial.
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
Local Notation cst := (@aer_fit_constant R m).

(** Source for [aer_fit_sum_single]: blueprint eq:ce:inverse.
    A family supported at one index sums to the corresponding term. *)
Lemma aer_fit_sum_single (f : coeff) i :
  (forall j, j != i -> f j = 0) -> sum f (f i).
Proof.
move=> off e ep; exists [fset (i:L)]; move=> A sub.
have hit := fsubsetP sub i (fset11 i).
rewrite (big_fsetD1 _ hit) /= big1_fset.
- by rewrite addr0 subrr (real_seminorm_zero gn.1).
by move=> k; rewrite !inE=> /andP[ne _] _; exact (off _ ne).
Qed.

(** Source for [aer_fit_value_constant]: blueprint eq:ce:inverse.
    The zero character is identically one. *)
Lemma aer_fit_value_constant z x : V (cst z) x = z.
Proof.
have one := aer_fit_function_sum x (le_refl 0) (@aer_fit_constant_bound R m z 0).
have two : sum (fun j => cst z j*P j x) (cst z 0*P 0 x).
  apply: aer_fit_sum_single=> j ne; by rewrite /cst (negbTE ne) mul0r.
have val := aer_fit_sum_unique gn one two.
rewrite val /cst eqxx /P big1 ?aer_fit_phase_zero ?mulr1 //.
by move=> i _; rewrite ffunE mul0r.
Qed.

(** Source for [aer_fit_modulate]: blueprint eq:ce:inverse.
    Multiplication by a character shifts all frequencies by
    the same lattice vector. *)
Definition aer_fit_modulate (k : L) (a : coeff) (j : L) := a (j-k).
Local Notation modulate := aer_fit_modulate.

(** Source for [aer_fit_modulate_bound]: blueprint eq:ce:inverse.
    The cost of the shift is the weight of the added frequency. *)
Theorem aer_fit_modulate_bound t a A k :
  W t a A -> W t (modulate k a) (w `|t| k*A).
Proof.
move=> ac B.
have cap := ac ((fun j => j-k) @` B).
rewrite big_imfset in cap; last by move=> i j _ _; exact: addIr.
apply: le_trans _ (ler_wpM2l (ltW (wp _ _)) cap).
rewrite mulr_sumr; apply: ler_sum=> j _ /=.
rewrite mulrA; apply: ler_wpM2r; first exact: complex_modulus_ge0.
by have := @aer_fit_weight_product R m t k (j-k); rewrite addrC subrK.
Qed.

(** Source for [aer_fit_modulate_value]: blueprint eq:ce:inverse.
    The shifted series is the product with the given character. *)
Theorem aer_fit_modulate_value t a A k x :
  0 <= t -> W t a A -> V (modulate k a) x = V a x*P k x.
Proof.
move=> tp ac.
pose h (j : L) := j+k.
pose g (j : L) := j-k.
have hg : cancel h g by move=> j; rewrite /h /g addrK.
have gh : cancel g h by move=> j; rewrite /h /g subrK.
have one := @aer_fit_sum_permutation R _ CR N _ h g _ _ hg gh
  (aer_fit_function_sum x tp (aer_fit_modulate_bound k ac)).
have two := aer_fit_sum_right (P k x) (aer_fit_function_sum x tp ac).
have same : (fun j => modulate k a (h j)*P (h j) x) =
    (fun j => a j*P j x*P k x).
  by apply: funext=> j; rewrite /modulate /h addrK aer_fit_character_frequency mulrA.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.
End FitMonomial.
