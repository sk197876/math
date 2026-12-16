(** OpenAI (2026), Lemma 7.1. Summability of a frequency envelope *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitDegree FitReciprocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLattice.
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
Local Notation deg := (@aer_fit_degree m).
Local Notation Q := ((m+2)%:Z).


(** Source for [aer_fit_lattice]: blueprint eq:ce:inverse.
    Group frequencies by their degree, count each group and
    sum the reciprocal-square majorant. *)
Theorem aer_fit_lattice (A : {fset L}) :
  (\sum_(k <- A) w (-Q) k) <= 2^+m*2.
Proof.
have pos : 0 <= (2:R)^+m by rewrite exprn_ge0 ?ler0n.
have bd := ler_wpM2l pos (@aer_fit_reciprocal R (deg @` A)).
rewrite (partition_big_imfset _ deg).
apply: le_trans _ bd.
rewrite mulr_sumr; apply: ler_sum=> s _.
rewrite big_fset_condE /= mulrA mulr1.
apply: aer_fit_degree_price=> k.
by rewrite inE=> /andP[_ /eqP].
Qed.

(** Source for [aer_fit_lattice_bound]: blueprint eq:ce:inverse.
    Testing a distribution on individual Fourier modes bounds
    its weighted absolute sum after losing m plus two orders. *)
Theorem aer_fit_lattice_bound (a : coeff) t M :
  0 <= M -> (forall k, N (a k) <= M*w t k) ->
  W (-Q-t) a ((2^+m*2)*M).
Proof.
move=> mp bd A; apply: le_trans _ (ler_wpM2r mp (aer_fit_lattice A)).
rewrite mulr_suml; apply: ler_sum=> k _.
apply: le_trans (ler_wpM2l (ltW (wp _ _)) (bd k)) _.
by rewrite [M*_]mulrC mulrA -aer_fit_weight_add subrK.
Qed.

(** Source for [aer_fit_lattice_decay]: blueprint eq:ce:inverse.
    A reciprocal power estimate for a cut-off function gives
    a positive-order absolute sum bound. *)
Theorem aer_fit_lattice_decay (a : coeff) t M :
  0 <= M -> (forall k, N (a k)*w (t+Q) k <= M) ->
  W t a ((2^+m*2)*M).
Proof.
move=> mp bd.
have same : t = -Q-(-(t+Q)) by rewrite opprK addrCA addNr addr0.
rewrite same; apply: aer_fit_lattice_bound mp _=> k.
rewrite /aer_fit_weight -invr_expz ler_pdivlMr //.
exact (wp _ _).
Qed.
End FitLattice.
