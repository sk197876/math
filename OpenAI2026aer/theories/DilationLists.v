(** OpenAI (2026), Corollary 2.8. The list chosen on the
    first patch compared with every list on a larger patch. *)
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

From OpenAI2026aer Require Import CountThreshold DilationOverlap DilationMatching DilationWidth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationLists.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Variables (p : X -> X) (D : X -> Hom E E).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.

Variable nu : set X -> \bar R.
Hypothesis mm : is_measure nu.
Local Notation maj := (aer_majority_configuration V p D g nu).
Variables (D0 J d s C t0 delta h H : R) (patch : R -> set X).
Local Notation err := (aer_dilation_error D0 J d).
Local Notation e := (aer_dilation_width D0 J d s C).
Local Notation admissible t := (1 <= t <= t0).
Local Notation cfg := (fun t u => maj (patch t) u (e t) delta).
Hypotheses (Dn : 0 <= D0) (jn : 0 <= J) (dn : 0 <= d)
  (sp : 0 < s) (cp : 0 < C) (hn : 0 <= H) (dp : 0 < delta)
  (small : H*(1+2^+m)*delta < h)
  (vol : forall t, admissible t ->
    ((h*(t*s)^+m)%:E <= nu (patch t) <= (H*(t*s)^+m)%:E)%E)
  (inc : forall t w, t <= w -> patch t `<=` patch w).

(** Source for [aer_dilation_pair]: blueprint eq:lt:polynomial-dilation.
    Compare the two entire lists on a common fibre. *)
Lemma aer_dilation_pair t w :
  admissible t -> admissible w -> t <= w -> w <= 2*t ->
  forall u v : listQ, cfg t u -> cfg w v -> aer_matches u v (e t + e w).
Proof.
move=> ht hw tw le u v cu cv.
have tp := lt_le_trans ltr01 (andP ht).1.
have wp := lt_le_trans tp tw.
have cmp : w*s <= 2*(t*s) by rewrite mulrA (ler_pM2r sp).
have more := aer_dilation_overlap hn dp small (mulr_gt0 tp sp)
  (mulr_gt0 wp sp) cmp (@inc _ _ tw) (@vol _ ht) (andP (@vol _ hw)).2.
exact (aer_configuration_overlap mm cu cv more).
Qed.

(** Source for [aer_dilation_lists]: blueprint eq:lt:polynomial-dilation.
    Match the configuration at the original scale simultaneously
    with all the admissible dilations. *)
Theorem aer_dilation_lists (u : listQ) :
  (forall t, admissible t -> exists v : listQ, cfg t v) -> cfg 1 u ->
  forall t, admissible t -> forall v : listQ, cfg t v -> aer_matches u v (4*e t).
Proof.
move=> reach root t ht v hv.
have pos w (hw : admissible w) := le_trans ler01 (andP hw).1.
have nonneg w (hw : admissible w) := aer_dilation_width_nonnegative D0 J d sp cp (pos w hw).
have asc w (hw : admissible w) := aer_dilation_width_order Dn jn dn sp cp ler01 (andP hw).1.
have half w (hw : admissible w) (_ : 2 < w) :=
  aer_dilation_width_half Dn jn dn sp cp (pos w hw).
exact (aer_dilation_matching reach nonneg asc half aer_dilation_pair root ht hv).
Qed.
End DilationLists.
