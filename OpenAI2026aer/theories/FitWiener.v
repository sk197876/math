(** OpenAI (2026), Lemma 7.1. A bound for the weighted absolute sum of coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitWiener.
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


(** Source for [aer_fit_wiener]: blueprint eq:ce:inverse.
    At order t bound every finite sum of absolute coefficients
    times the t-th power of the frequency weight. *)
Definition aer_fit_wiener (t : int) (a : coeff) (M : R) :=
  forall A : {fset L}, (\sum_(k <- A) w t k*N (a k)) <= M.
Local Notation W := aer_fit_wiener.

(** Source for [aer_fit_wiener_nonnegative]: blueprint
    eq:ce:inverse. Use the empty set of frequencies. *)
Lemma aer_fit_wiener_nonnegative t a M : W t a M -> 0 <= M.
Proof. by move=> bd; have := bd fset0; rewrite big_seq_fset0. Qed.

(** Source for [aer_fit_wiener_coefficient]: blueprint
    eq:ce:inverse. Each coefficient satisfies its own bound. *)
Lemma aer_fit_wiener_coefficient t a M k : W t a M -> N (a k) <= M/w t k.
Proof.
move=> bd; rewrite ler_pdivlMr ?aer_fit_weight_positive // mulrC.
by have := bd [fset k]; rewrite big_seq_fset1.
Qed.

(** Source for [aer_fit_wiener_order]: blueprint eq:ce:inverse.
    Weaken either the order or the numerical bound. *)
Lemma aer_fit_wiener_order t u a M D :
  u <= t -> M <= D -> W t a M -> W u a D.
Proof.
move=> ut md bd A; apply: le_trans _ (le_trans (bd A) md).
apply: ler_sum=> k _.
exact (ler_wpM2r (complex_modulus_ge0 _) (@aer_fit_weight_order R m u t k ut)).
Qed.

(** Source for [aer_fit_wiener_add]: blueprint eq:ce:inverse.
    The triangle inequality holds at each order. *)
Lemma aer_fit_wiener_add t a b M D :
  W t a M -> W t b D -> W t (fun k => a k+b k) (M+D).
Proof.
move=> ba bb A; apply: le_trans _ (lerD (ba A) (bb A)).
rewrite -big_split /=; apply: ler_sum=> k _.
rewrite -mulrDr.
exact (ler_wpM2l (ltW (wp _ _)) (real_seminorm_triangle gn.1 _ _)).
Qed.

(** Source for [aer_fit_wiener_negate]: blueprint eq:ce:inverse.
    Negation preserves each bound. *)
Lemma aer_fit_wiener_negate t a M :
  W t a M -> W t (fun k => - a k) M.
Proof.
move=> ba A; apply: le_trans _ (ba A); apply: ler_sum=> k _.
by rewrite (real_seminorm_negate gn.1 (a k)).
Qed.

(** Source for [aer_fit_wiener_subtract]: blueprint eq:ce:inverse.
    This is the estimate used on differences of iterates. *)
Lemma aer_fit_wiener_subtract t a b M D :
  W t a M -> W t b D -> W t (fun k => a k-b k) (M+D).
Proof.
move=> ba bb; exact (aer_fit_wiener_add ba (aer_fit_wiener_negate bb)).
Qed.

(** Source for [aer_fit_wiener_scale]: blueprint eq:ce:inverse.
    Scaling costs the absolute value of the scalar. *)
Lemma aer_fit_wiener_scale t a M (z : C) :
  W t a M -> W t (fun k => z*a k) (N z*M).
Proof.
move=> ba A; apply: le_trans _ (ler_wpM2l (complex_modulus_ge0 _) (ba A)).
rewrite mulr_sumr; apply: ler_sum=> k _.
by rewrite complex_modulus_mul mulrCA.
Qed.

(** Source for [aer_fit_wiener_multiplier]: blueprint eq:ce:inverse.
    A diagonal multiplier satisfying the frequency estimate
    acts between the corresponding orders. *)
Theorem aer_fit_wiener_multiplier t u a b M D :
  0 <= D -> W t a M ->
  (forall k, w u k*N (b k) <= D*(w t k*N (a k))) ->
  W u b (D*M).
Proof.
move=> dp ba sym A; apply: le_trans _ (ler_wpM2l dp (ba A)).
by rewrite mulr_sumr; apply: ler_sum=> k _; exact (sym k).
Qed.

(** Source for [aer_fit_wiener_zero]: blueprint eq:ce:inverse.
    The zero function has bound zero at every order. *)
Lemma aer_fit_wiener_zero t : W t (fun _ => 0) 0.
Proof.
move=> A; under eq_bigr do rewrite (real_seminorm_zero gn.1) mulr0.
by rewrite big1.
Qed.
End FitWiener.
