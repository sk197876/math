(** OpenAI (2026), Corollary 2.8. The comparison proportion
    for two nested balls with comparable radii. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From OpenAI2026aer Require Import CountThreshold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationOverlap.
Variables (R : realType) (m : nat) (h H : R).
Local Notation factor := (H*(1+2^+m)).

(** Source for [aer_dilation_fraction]: blueprint eq:lt:polynomial-dilation.
    Choose a single exceptional proportion for all comparable radii. *)
Lemma aer_dilation_fraction :
  0 < h -> exists delta : R, 0 < delta /\ factor * delta < h.
Proof.
move=> hp.
have [delta [dp small]] := aer_count_threshold factor hp.
by exists delta; split=> //; exact (small _ (ltW dp) (lexx _)).
Qed.

Variables (X : choiceType) (mu : set X -> \bar R) (A B : set X).
Variables (delta r t : R).

(** Source for [aer_dilation_overlap]: blueprint eq:lt:polynomial-dilation.
    The two exceptional sets together occupy strictly less
    than the measure of the smaller ball. *)
Lemma aer_dilation_overlap :
  0 <= H -> 0 < delta -> factor * delta < h ->
  0 < r -> 0 < t -> t <= 2*r -> A `<=` B ->
  ((h*r^+m)%:E <= mu A <= (H*r^+m)%:E)%E ->
  (mu B <= (H*t^+m)%:E)%E ->
  (delta%:E * mu A + delta%:E * mu B < mu (A `&` B))%E.
Proof.
move=> hn dp small rp tp comp sub /andP[lo hi] big.
have eq : A `&` B = A by apply/seteqP; split; [exact: subIsetl|move=> x ax; split=> //; exact (sub _ ax)].
have dn : (0 <= delta%:E)%E by rewrite lee_fin ltW.
have cmp := ler_wpM2l hn (lerXn2r m (ltW tp) (ltW (mulr_gt0 (ltr0n R 2) rp)) comp).
have high : (mu B <= (H*((2*r)^+m))%:E)%E by apply: (le_trans big); rewrite lee_fin.
rewrite eq.
apply: (le_lt_trans (leeD (lee_wpmul2l dn hi) (lee_wpmul2l dn high))).
apply: (lt_le_trans _ lo).
rewrite -!EFinM -EFinD lte_fin exprMn.
have smaller : factor * delta * r^+m < h*r^+m by rewrite (ltr_pM2r (exprn_gt0 m rp)).
apply: (le_lt_trans _ smaller).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End DilationOverlap.
