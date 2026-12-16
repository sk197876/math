(** OpenAI (2026), Lemma 7.2. Two entries of a fibre with a fixed count. *)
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

From Federer Require Import PartialFunctionUP TwoTermSumBound InnerNormInequalities.
From OpenAI2026aer Require Import ConfigurationFibre MatchedEntry TypicalPoints.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitFibre.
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


Local Notation IP := (@euclidean_inner_productP R j).
Local Notation NZ := (inner_norm IP).
Local Notation N := (inner_norm hB).
Local Notation hit := (aer_matching_fibre V p D g).
Local Notation full := (@aer_density_stratum R n m U V q).

(** Source for [aer_failure_split_defect]: blueprint ce:failed.
    Two distinct points in a fibre of total count q
    must each have density strictly smaller than q. *)
Lemma aer_failure_split_defect (x y z : X) :
    count z = (q%:R)%:E -> fibre z x -> fibre z y -> x != y -> ~ full x.
Proof.
move=> total ax ay xy density.
have low := @nonnegative_sum_two_term_bound R X (fibre z) d x y ax ay xy.
have eqn : d x = (q%:R)%:E := ((metric_density_graph _ _ _ _).1 density).1.
have [r [rp high]] := aer_counted_value ay.2.
rewrite /aer_density_count in total.
have positive : (0:R) < r%:R by rewrite ltr0n.
rewrite eqn high total -EFinD lee_fin in low.
by move: low; rewrite -[q%:R in leRHS]addr0 lerD2l leNgt positive.
Qed.

(** Source for [aer_failure_split_copy]: blueprint ce:failed
    and lt:config. A matching provides an actual point of
    the fibre close to each prescribed entry. *)
Lemma aer_failure_split_copy (u : listQ) e z :
    hit u e z -> forall i, exists x, fibre z x /\ NZ (u i-g x) <= e.
Proof.
move=> [_ [a [entries close]]] i.
have [P bound] := aer_matches_sym close.
by exists (a (P i)); split; [exact (aer_entry_in entries _) | exact (bound i)].
Qed.

(** Source for [aer_failure_split_twins]: blueprint ce:failed
    and eq:ce:charge. On a common fibre the distance in
    the height coordinates does not exceed the distance
    of the two points. *)
Theorem aer_failure_split_twins (u : listQ) e z a :
    hit u e z -> 0 < a ->
    (forall x y, fibre z x -> fibre z y -> NZ (g x-g y) <= N (x-y)) ->
    (exists i j, e+a+e <= NZ (u i-u j)) ->
    exists x y, [ /\ fibre z x, fibre z y, ~ full x, ~ full y & a <= N (x-y) ].
Proof.
move=> yes ap contract [i [j0 large]].
have [x [cx nx]] := aer_failure_split_copy yes i.
have [y [cy ny]] := aer_failure_split_copy yes j0.
have one := inner_norm_triangle IP (u i-g x) (g x-g y).
have two := inner_norm_triangle IP (u i-g y) (g y-u j0).
rewrite addrA subrK in one.
rewrite addrA subrK -[g y-u j0]opprB inner_normN in two.
have low : a <= N (x-y).
  have le := contract x y cx cy; lra.
have xy : x != y.
  by apply/eqP=> eqn; rewrite eqn subrr inner_norm0 in low;
     have := lt_le_trans ap low; rewrite ltxx.
exists x,y; split=> //.
- exact (aer_failure_split_defect yes.1 cx cy xy).
by apply: (aer_failure_split_defect yes.1 cy cx); rewrite eq_sym.
Qed.
End FailureSplitFibre.
