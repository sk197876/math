(** OpenAI (2026), Lemma 2.7. State matching and the
    exceptional set directly on the reference surface. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationFibre.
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

(** Source for [aer_matching_fibre]: blueprint lt:config,
    majority assertion. The entries are the points of the
    positive Jacobian fibre repeated with their densities. *)
Definition aer_matching_fibre (u : listQ) (e : R) (y : X) :=
  count y = (q%:R)%:E /\ exists a : 'I_q -> X,
    aer_fibre_entries (fibre y) d a /\ aer_matches (h a) u e.

(** Source for [aer_matching_enumeration]: blueprint lt:config.
    Any enumeration of the fibre gives the same matching bound. *)
Lemma aer_matching_enumeration (u : listQ) (e : R) y (a : 'I_q -> X) :
  aer_matching_fibre u e y -> aer_fibre_entries (fibre y) d a ->
  aer_matches (h a) u e.
Proof.
move=> [_ [b [eb close]]] ea.
have le := aer_matches_comp (aer_fibre_permutation g ea eb) close.
by rewrite add0r in le.
Qed.

Variable nu : set X -> \bar R.
Local Notation err A u e := (A `&` ~` (aer_matching_fibre u e)).

(** Source for [aer_majority_configuration]: blueprint lt:config,
    majority assertion. Volume is measured on the surface. *)
Definition aer_majority_configuration (A : set X) (u : listQ) (e delta : R) :=
  (nu (err A u e) <= delta%:E * nu A)%E.

(** Source for [aer_configuration_overlap]: blueprint lt:config,
    overlapping balls. The fibre witnessing the overlap may
    have been ordered differently for the two configurations. *)
Theorem aer_configuration_overlap (A B : set X) (u v : listQ) (e f r s : R) :
  is_measure nu -> aer_majority_configuration A u e r ->
  aer_majority_configuration B v f s ->
  (r%:E * nu A + s%:E * nu B < nu (A `&` B))%E -> aer_matches u v (e+f).
Proof.
move=> mm first second more; apply: contrapT=> no.
have sub : A `&` B `<=` err A u e `|` err B v f.
  move=> y [ay by']; case: (pselect (aer_matching_fibre u e y))=> ok.
  - right; split=> // other; apply: no.
    have [_ [a [ea one]]] := ok.
    exact (aer_matches_comp (aer_matches_sym one) (aer_matching_enumeration other ea)).
  by left; split.
have low := le_trans (measure_binary_cover mm sub) (leeD first second).
by move: more; rewrite ltNge low.
Qed.
End ConfigurationFibre.
