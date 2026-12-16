(** OpenAI (2026), Lemma 2.7. Enumerate the fibres of
    Lemma 2.3(3) with their integer densities. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityEntries.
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

(** Source for [aer_density_weighted_count]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Take the weight on the
    spatial domain of the varifold. *)
Definition aer_density_weighted_count (w : X -> R) (y : X) :=
  aer_weighted_count (fibre y) d w.

(** Source for [aer_density_entries]: blueprint lt:config.
    For each fibre of the prescribed count, each point is
    repeated with its density. The choice off this set is free. *)
Theorem aer_density_entries (Q : nat) :
  exists a : X -> 'I_Q -> X, forall y, count y = (Q%:R)%:E ->
    aer_fibre_entries (fibre y) d (a y).
Proof.
suff pick y : exists a : 'I_Q -> X, count y = (Q%:R)%:E ->
    aer_fibre_entries (fibre y) d a.
  by have [a ok] := choice pick; exists a.
case: (pselect (count y = (Q%:R)%:E))=> eq; last by exists (fun _ => 0).
have vals x : fibre y x -> exists q : nat, (0 < q)%N /\ d x = (q%:R)%:E.
  by move=> [_ wx]; exact (aer_counted_value wx).
have [a all] := aer_fibre_entries_exist vals eq.
by exists a.
Qed.

(** Source for [aer_density_entries_bound]: blueprint lt:config.
    The scalar count dominates the count for a test bounded
    above by one. *)
Lemma aer_density_entries_bound (w : X -> R) y :
  (forall x, w x <= 1) ->
  (0 <= aer_density_weighted_count w y <= count y)%E.
Proof.
move=> bd; apply: aer_weighted_count_bound=> // x [_ wx].
have [q [qp eq]] := aer_counted_value wx.
by rewrite eq lee_fin ler0n.
Qed.
End DensityEntries.
