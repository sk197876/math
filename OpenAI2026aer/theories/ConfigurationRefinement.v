(** OpenAI (2026), Lemma 2.7. Retain the configuration
    selected with the fixed internal exceptional proportion. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationRefinement.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation d := (@upper_metric_density R X m mu).
Local Notation W := (@aer_counted_points R n m U V D).
Local Notation fibre y := ([set x | p x = y] `&` W).
Local Notation count := (@aer_density_count R n m U V p D).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation h a := (fun i => g (a i)).

Variable nu : set X -> \bar R.
Hypothesis mm : is_measure nu.
Local Notation good := (aer_matching_fibre V p D g).
Local Notation maj := (aer_majority_configuration V p D g nu).

(** Source for [aer_majority_transport]: blueprint lt:config,
    selection at the root. Transfer the matching bound to a
    smaller ball or to a different list. *)
Lemma aer_majority_transport (A B : set X) (u v : listQ) (e f t r s : R) :
  B `<=` A -> maj A u e r -> aer_matches u v f -> e+f <= t ->
  (r%:E * nu A <= s%:E * nu B)%E -> maj B v t s.
Proof.
move=> sub first near ef hs.
apply: (le_trans _ (le_trans first hs)).
apply: (measure_mono mm)=> y [by' bad]; split; first exact (sub _ by').
move=> [eq [a [ea close]]]; apply: bad; split=> //.
exists a; split=> //; exact (aer_matches_mono (aer_matches_comp close near) ef).
Qed.

(** Source for [aer_configuration_refine]: blueprint lt:config,
    selection at the root. A second selection need only
    improve the exceptional proportion. *)
Lemma aer_configuration_refine (A : set X) (u v : listQ) (e f r s a : R) :
  nu A = a%:E -> 0 < a -> r+s < 1 ->
  maj A u e r -> maj A v f s -> maj A u (e+2*f) s.
Proof.
move=> eq ap small first second.
have more : (r%:E * nu A + s%:E * nu A < nu (A `&` A))%E.
  rewrite setIid eq -!EFinM -EFinD lte_fin -mulrDl.
  by rewrite -[ltRHS]mul1r ltr_pM2r.
have pair := aer_configuration_overlap mm first second more.
apply: (aer_majority_transport (@subset_refl X A) second (aer_matches_sym pair))=> //.
by rewrite addrCA mulr_natl mulr2n.
Qed.
End ConfigurationRefinement.
