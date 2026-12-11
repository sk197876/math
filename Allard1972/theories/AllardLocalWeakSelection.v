(** Allard (1972), 2.6(2)(a), p. 425, and the weak
    metrisability used in 6.4, p. 459. On the bundle over
    an open domain, any sequence of varifolds with uniformly
    bounded total mass has a weakly convergent subsequence.
    This is the Radon measure selection used in the proof
    of Allard's 8.4 and Menne's 2009, 2.6. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions cardinality reals constructive_ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability MeasureUP CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardRadonMeasures
  AllardWeakTopology AllardWeakMetric AllardLocalVarifoldSimilarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalWeakSelection.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V_ : nat -> set L -> \bar R.

Theorem allard_local_varifold_weak_selection (M : R) :
  open U -> 0 <= M -> (forall i, allard_local_varifold (V_ i)) ->
  (forall i, (V_ i setT <= M%:E)%E) ->
  exists (phi : nat -> nat) (V : set L -> \bar R),
    [/\ forall i, (phi i < phi i.+1)%N, allard_local_varifold V, (V setT <= M%:E)%E &
      ((fun i => V_ (phi i)) : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L)].
Proof.
move=> open_U M0 is_V_ bounded.
have locally_compact := @allard_local_bundle_locally_compact R n k U open_U.
have [Q [count_Q dense_Q]] :=
  @metric_subset_separable R GB (pi @^-1` U) (@grassmann_bundle_separable R n k).
have [l [D [d [DK Dl l01 approx Dd]]]] :=
  @new_countable_dense_enumeration R L Q count_Q dense_Q locally_compact.
pose F := [set [set: L]].
pose B (_ : set L) := M.
pose MS := [set V : set L -> \bar R | is_allard_radon_measure V /\
  forall O, F O -> (V O <= (B O)%:E)%E].
have open_F O : F O -> open O by move=> ->; exact: openT.
have cover_F : [set: L] `<=` \bigcup_(O in F) O by move=> x _; exists setT.
have B0 O : F O -> 0 <= B O by [].
have member i : MS (V_ i).
  have [measure_V radon_V] := is_V_ i; split.
  - exact: allard_2_6_2_federer_to_allard measure_V radon_V.
  - by move=> O ->; exact: bounded i.
have [_ _ _ subsequence] := @new_weak_metric R L Q count_Q dense_Q locally_compact
  l D d DK Dl l01 approx Dd F B MS open_F cover_F B0 erefl.
have [phi [V [increasing [radon_V mass_V] weak]]] := subsequence V_ member.
exists phi, V; split=> //.
- exact: (@allard_2_6_2_allard_to_federer R L Q V count_Q dense_Q locally_compact radon_V).
- exact: mass_V setT erefl.
Qed.

End LocalWeakSelection.
