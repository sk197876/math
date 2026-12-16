(** OpenAI (2026), Lemma 7.1. The directional derivative of a Fourier series *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIncrement.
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
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation phase := (@aer_fit_phase R).
Local Notation freq k h := (\sum_(i<m) nu k i*(h : E) i).

(** Source for [aer_fit_sum_ordinal]: blueprint eq:ce:inverse.
    Exchange a finite coordinate sum with an unrestricted sum. *)
Lemma aer_fit_sum_ordinal (n : nat) (f : 'I_n -> coeff) (v : 'I_n -> C) :
  (forall i, sum (f i) (v i)) ->
  sum (fun k => \sum_(i<n) f i k) (\sum_(i<n) v i).
Proof.
elim: n f v=> [|n ih] f v full.
- move=> e ep; exists fset0=> A _.
  rewrite big_ord0 [X in N (X-_)]big1 ?subrr ?(real_seminorm_zero gn.1) //.
  by move=> i _; rewrite big_ord0.
pose g (i : 'I_n) := f (widen_ord (leqnSn n) i).
pose u (i : 'I_n) := v (widen_ord (leqnSn n) i).
have same : (fun k => \sum_(i<n.+1) f i k) =
    (fun k => (\sum_(i<n) g i k)+f ord_max k).
  by apply: funext=> k; rewrite big_ord_recr.
rewrite same big_ord_recr.
exact (aer_fit_sum_add gn (ih g u (fun i => full _)) (full _)).
Qed.

(** Source for [aer_fit_frequency_linear]: blueprint eq:ce:inverse.
    Bound the frequency applied to an increment by the frequency
    weight times the Euclidean norm of the increment. *)
Lemma aer_fit_frequency_linear k h : `|freq k h| <= F k*NO h.
Proof.
rewrite /F mulrDl; apply: ler_wpDl; first by rewrite mul1r; exact: inner_norm_nonnegative.
rewrite mulr_suml; apply: le_trans (ler_norm_sum _ _ _) _.
apply: ler_sum=> i _; rewrite normrM.
exact (ler_wpM2l (normr_ge0 _) (@euclidean_coordinate_norm_bound R m i h)).
Qed.

(** Source for [aer_fit_direction]: blueprint eq:ce:inverse.
    Evaluate the first derivative in the direction h. *)
Definition aer_fit_direction (a : coeff) (x h : E) :=
  \sum_(i<m) emb (h i)*V (d i a) x.

(** Source for [aer_fit_direction_sum]: blueprint eq:ce:inverse.
    The directional derivative has the usual multiplier. *)
Lemma aer_fit_direction_sum a A x h :
  W 1 a A ->
  sum (fun k => a k*P k x*(emb (freq k h)*ii)) (aer_fit_direction a x h).
Proof.
move=> ac.
have col i := @aer_fit_differentiation_bound R m 0 i a A ac.
pose u (i : 'I_m) k := emb (h i)*(d i a k*P k x).
have full := @aer_fit_sum_ordinal m u (fun i => emb (h i)*V (d i a) x)
  (fun i => aer_fit_sum_left (emb (h i)) (aer_fit_function_sum x (le_refl 0) (col i))).
have eqn : (fun k => a k*P k x*(emb (freq k h)*ii)) =
    (fun k => \sum_(i<m) u i k).
  apply: funext=> k; rewrite rmorph_sum mulr_suml mulr_sumr.
  apply: eq_bigr=> i _; rewrite /u /d rmorphM; ring.
by rewrite eqn.
Qed.

(** Source for [aer_fit_remainder_bound]: blueprint eq:ce:inverse.
    A second-order absolute bound controls the remainder after
    the linear part, uniformly in the base point. *)
Theorem aer_fit_remainder_bound a A x h :
  W 2 a A ->
  N (V a (x+h)-V a x-aer_fit_direction a x h) <= 4*NO h^+2*A.
Proof.
move=> ac.
have tp : (0:int) <= 2 by [].
have one : (1:int) <= 2 by [].
have full := aer_fit_sum_subtract gn
  (aer_fit_sum_subtract gn (aer_fit_function_sum (x+h) tp ac)
    (aer_fit_function_sum x tp ac))
  (aer_fit_direction_sum x h (aer_fit_wiener_order one (le_refl _) ac)).
apply: (aer_fit_sum_bound gn full)=> B.
have pos := mulr_ge0 (ler0n R 4) (sqr_ge0 (NO h)).
apply: le_trans _ (ler_wpM2l pos (ac B)).
apply: le_trans (aer_fit_norm_finite_sum gn _ _) _.
rewrite mulr_sumr; apply: ler_sum=> k _.
have eqn : a k*P k (x+h)-a k*P k x-a k*P k x*(emb (freq k h)*ii) =
    a k*P k x*(phase (freq k h)-1-emb (freq k h)*ii).
  rewrite aer_fit_character_translation.
  change (a k*(P k x*P k h)-a k*P k x-a k*P k x*(emb (freq k h)*ii) =
    a k*P k x*(P k h-1-emb (freq k h)*ii)).
  ring.
rewrite eqn !complex_modulus_mul aer_fit_character_modulus mulr1.
have nn := aer_fit_frequency_linear k h.
have sq := lerXn2r 2 (normr_ge0 _) (le_trans (normr_ge0 _) nn) nn.
apply: le_trans (ler_wpM2l (complex_modulus_ge0 _)
  (le_trans (aer_fit_phase_remainder _) (ler_wpM2l (ler0n R 4) sq))) _.
change (is_true (N (a k)*(4*(F k*NO h)^+2) <= 4*NO h^+2*(F k^+2*N (a k)))).
have same : N (a k)*(4*(F k*NO h)^+2) = 4*NO h^+2*(F k^+2*N (a k)) by ring.
by rewrite same.
Qed.
End FitIncrement.
