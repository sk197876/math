(** OpenAI (2026), Lemma 7.1. From pure direction estimates to a Wiener bound *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitDegree FitReciprocal.
From OpenAI2026aer Require Import FitLattice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPeak.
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


(** Source for [aer_fit_frequency_peak]: blueprint eq:ce:inverse.
    Include one among the candidates for the largest
    absolute coordinate so that the zero frequency is covered. *)
Lemma aer_fit_frequency_peak (k : L) :
  exists b, [ /\ 1 <= b, F k <= (m%:R+1)*b &
    b = 1 \/ exists i, b = `|nu k i| ].
Proof.
have pick (D : seq 'I_m) :
    exists b, [ /\ 1 <= b, (forall i, i \in D -> `|nu k i| <= b) &
      b = 1 \/ exists i, b = `|nu k i| ].
  elim: D=> [|i D [b [low all hit]]].
  - exists 1; split=> //; by left.
  case: (lerP `|nu k i| b)=> hi.
  - exists b; split=> // j; rewrite in_cons=> /orP[/eqP->|jd] //.
    exact (all _ jd).
  exists `|nu k i|; split.
  - exact (le_trans low (ltW hi)).
  - move=> j; rewrite in_cons=> /orP[/eqP->|jd] //.
    exact (le_trans (all _ jd) (ltW hi)).
  by right; exists i.
have [b [low all hit]] := pick (enum 'I_m).
exists b; split=> //.
have le : (\sum_(i<m) `|nu k i|) <= \sum_(i<m) b.
  by apply: ler_sum=> i _; apply: all; rewrite mem_enum.
rewrite sumr_const card_ord -[b *+ m]mulr_natr mulrC in le.
rewrite /F mulrDl mul1r addrC; exact (lerD le low).
Qed.

(** Source for [aer_fit_decay_coordinate]: blueprint eq:ce:inverse.
    Differentiation in the largest coordinate gives decay
    of order [d] in the full frequency. *)
Lemma aer_fit_decay_coordinate d (k : L) c M :
  N c <= M -> (forall i, `|nu k i|^+d*N c <= M) ->
  N c <= ((m%:R+1)^+d*M)*w (-d%:Z) k.
Proof.
move=> bd high.
have [b [low size hit]] := aer_fit_frequency_peak k.
have cap : b^+d*N c <= M.
  by case: hit=> [->|[i ->]]; [rewrite expr1n mul1r|exact: high].
have pos := @aer_fit_frequency_positive R m k.
have pp0 : 0 <= (m%:R+1:R) by rewrite addr_ge0 ?ler0n.
have power := lerXn2r d (ltW pos) (le_trans (ltW pos) size) size.
rewrite /w -invr_expz ler_pdivlMr ?exprn_gt0 // mulrC.
apply: le_trans (ler_wpM2r (complex_modulus_ge0 _) power) _.
rewrite exprMn -mulrA.
exact (ler_wpM2l (exprn_ge0 _ pp0) cap).
Qed.

(** Source for [aer_fit_decay_bound]: blueprint eq:ce:inverse.
    Lose [m+2] derivatives in passing from individual
    coefficient bounds to an absolute sum. *)
Theorem aer_fit_decay_bound d a M :
  0 <= M -> (forall k, N (a k) <= M) ->
  (forall k i, `|nu k i|^+d*N (a k) <= M) ->
  W (-Q+d%:Z) a ((2^+m*2)*((m%:R+1)^+d*M)).
Proof.
move=> mp bd cap.
rewrite -[d%:Z]opprK.
apply: aer_fit_lattice_bound.
- by rewrite mulr_ge0 // exprn_ge0 ?addr_ge0 ?ler0n.
move=> k; exact (aer_fit_decay_coordinate (bd k) (cap k)).
Qed.
End FitPeak.
