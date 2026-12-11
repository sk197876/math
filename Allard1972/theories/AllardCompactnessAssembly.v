(** Allard (1972), proof of 6.4, pp. 458–459.
    The local mass bounds give the compact envelope.
    The variation bound passes to the weak limit by
    4.11, and the proof of integral weak closure is
    the remaining input. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  cardinality reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures AllardWeakTopology
  AllardLocalVarifolds AllardLocalVarifoldSimilarity AllardLocalFirstVariation
  AllardCompactnessStatement AllardWeakSequentialClosure AllardCompactnessLocalOpenBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessAssembly.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation bounded U G M := (@allard_6_4_set R n k U G M).

Theorem allard_6_4_of_integral_weak_closure :
  (forall (U : set X) (G : nat -> set X) (M : nat -> R),
    open U -> (forall i, open (G i)) -> (forall i, G i `<=` U) -> U = \bigcup_i G i ->
    (forall i, 0 <= M i) ->
    forall (V_ : nat -> allard_weak_space R (L U)) (V : allard_weak_space R (L U)),
      (forall j, bounded U G M (V_ j)) -> allard_local_varifold V -> V_ @ \oo --> V ->
      is_local_integral_varifold V) -> @allard_6_4_statement R n k.
Proof.
move=> integral_closed U G M open_U open_G sub_G cover_G M0.
pose inc := (set_val : L U -> GB).
pose pre A := inc @^-1` (pi @^-1` A).
have locally_compact := @allard_local_bundle_locally_compact R n k U open_U.
have [D [countable_D dense_D]] := @metric_subset_separable R GB (pi @^-1` U)
  (@grassmann_bundle_separable R n k).
pose GL := [set W : set (L U) | exists i, W = pre (G i)].
pose B (W : set (L U)) : R :=
  match pselect (exists i, W = pre (G i)) with
  | left h => M (projT1 (cid h))
  | right _ => 0
  end.
have open_GL W : GL W -> open W.
  move=> [i ->]; apply: ((continuousP inc).1 (@metric_subset_inclusion_continuous R GB (pi @^-1` U))).
  exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) _ (open_G i)).
have cover_GL : [set: L U] `<=` \bigcup_(W in GL) W.
  have covered (x : X) : U x -> (\bigcup_i G i) x by rewrite -cover_G.
  move=> z _; have [i _ Gi] := covered _ (set_valP z).
  by exists (pre (G i)); [exists i|].
have nonnegative_B W : GL W -> 0 <= B W.
  by move=> _; rewrite /B; case: pselect=> [h|_] //; exact: M0.
pose envelope := [set V : allard_weak_space R (L U) | is_allard_radon_measure V /\
  forall W, GL W -> (V W <= (B W)%:E)%E].
have inside : bounded U G M `<=` envelope.
  move=> V [[[measure_V radon_V] _] limits]; split.
  - exact: allard_2_6_2_federer_to_allard measure_V radon_V.
  - move=> W [i ->]; rewrite /B; case: pselect=> [h|]; last by case; exists i.
    case: (cid h)=> j /= ->.
    have he := measure_nonnegative (allard_local_total_first_variation_is_measure (conj measure_V radon_V)) (G j).
    apply: le_trans _ (limits j).
    by rewrite -[V _ in leLHS]adde0; apply: leeD (lexx _) he.
apply: (@allard_6_4_compact_of_sequential_closure R (L U) D GL B (bounded U G M)
  countable_D dense_D locally_compact open_GL cover_GL nonnegative_B inside).
move=> V_ V members [radon_V _] weak.
have is_V := @allard_2_6_2_allard_to_federer R (L U) D V countable_D dense_D locally_compact radon_V.
have is_V_ j := (members j).1.1.
split; first exact: integral_closed U G M open_U open_G sub_G cover_G M0 V_ V members is_V weak.
move=> i; apply: (@allard_6_4_local_open_bound R n k U V_ V (G i) (M i) open_U (open_G i) is_V_ is_V).
- exact: (allard_2_6_2_b V_ V).1 weak.
- by move=> j; exact: (members j).2 i.
Qed.

End CompactnessAssembly.
