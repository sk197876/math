(** Allard (1972), Lemma 6.3, pp. 456–458.
    A positive plane multiplicity in a weak limit of
    integral varifolds is an integer if the variations
    vanish on a neighbourhood of the origin. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableSeries
  AllardWeakTopology AllardFirstVariationFunctional AllardLocalVarifolds AllardLocalFirstVariation
  AllardWholeSpaceVarifold AllardCompactnessIntegerNeighbourhood.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessInteger.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L := (@metric_subset R GB (pi @^-1` [set: X])).
Local Notation inc := (set_val : L -> GB).
Local Notation local := (@allard_whole_space_varifold R n k).
Local Notation eta := (@allard_local_total_first_variation R n k setT).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Variables (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R) (d : R) (W : set X).

Theorem allard_6_3 :
  (0 < k <= n)%N -> 0 < d -> open W -> W (0:X) ->
  (forall i, is_integral_varifold (V_ i)) -> is_varifold V ->
  (forall A, V A = (d%:E * @set_varifold R n k F A)%E) ->
  (V_ : nat -> allard_weak_space R GB) @ \oo --> (V : allard_weak_space R GB) ->
  limn_esup (fun i => total_first_variation (V_ i) W) = 0%E ->
  exists q : nat, d = (q%:R : R) /\ (0 < q)%N.
Proof.
move=> dim d0 open_W origin_W integral_V_ is_V plane weak variation_limit.
have weak_local := @allard_whole_space_varifold_weak R n k V_ V
  (fun i => (integral_V_ i).1) is_V weak.
have local_plane A : local V A = (d%:E * @set_varifold R n k F (inc @` A))%E.
  by rewrite allard_whole_space_varifold_value plane.
have local_variation : limn_esup (fun i => eta (local (V_ i)) W) = 0%E.
  have -> : (fun i => eta (local (V_ i)) W) = (fun i => total_first_variation (V_ i) W).
    by apply: funext=> i; exact: allard_whole_space_variation_open (integral_V_ i).1 open_W.
  exact: variation_limit.
exact: (@allard_6_3_neighbourhood R n k T setT W d (fun i => local (V_ i)) (local V)
  dim d0 openT open_W (@subsetT X W) origin_W
  (fun i => allard_whole_space_varifold_integral (integral_V_ i))
  (allard_whole_space_varifold_radon is_V) local_plane weak_local local_variation).
Qed.

End CompactnessInteger.
