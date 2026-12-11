(** Allard (1972), 2.6(2)(c), p. 425, as used in the
    open-domain form of the proof of 6.4. The inclusion
    of the smaller open bundle preserves open sets and
    compact sets, and restriction has the same values
    on their images. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype sequences subtype_topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability SubtypeCompactHausdorff IsotropyGroupTopology MeasurePushforward.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures AllardWeakTopology
  AllardWeakConvergence AllardLocalVarifolds AllardLocalVarifoldSimilarity AllardLocalVarifoldOpenRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.

Section OpenRestrictionWeak.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B U := (@metric_subset R GB (pi @^-1` U)).
Variables U W : set X.
Local Notation L := (B U).
Local Notation L' := (B W).
Local Notation inc := (set_val : L -> GB).
Local Notation inc' := (set_val : L' -> GB).
Local Notation restrict := (@allard_local_open_restrict R n k U W).

Theorem allard_open_restriction_weak (V_ : nat -> set L -> \bar R) (V : set L -> \bar R) :
  open U -> open W -> W `<=` U -> (forall j, allard_local_varifold (V_ j)) ->
  allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (fun j => (restrict (V_ j) : allard_weak_space R L')) @ \oo -->
    (restrict V : allard_weak_space R L').
Proof.
move=> open_U open_W W_U is_V_ is_V weak.
have radon P (M : set (B P) -> \bar R) : allard_local_varifold M -> is_allard_radon_measure M.
  by move=> [measure_M radon_M]; exact: allard_2_6_2_federer_to_allard measure_M radon_M.
have is_restrict M : allard_local_varifold M -> allard_local_varifold (restrict M).
  exact: (@allard_local_open_restrict_varifold R n k U W W_U open_W _).
have [D [countable_D dense_D]] := @metric_subset_separable R GB (pi @^-1` U)
  (@grassmann_bundle_separable R n k).
have [F [countable_F dense_F]] := @metric_subset_separable R GB (pi @^-1` W)
  (@grassmann_bundle_separable R n k).
have local_U := @allard_local_bundle_locally_compact R n k U open_U.
have local_W := @allard_local_bundle_locally_compact R n k W open_W.
have [lower upper] := (allard_2_6_2_c countable_D dense_D local_U
  (fun i => radon U _ (is_V_ i)) (radon U V is_V)).1 weak.
apply: (allard_2_6_2_c countable_F dense_F local_W
  (fun i => radon W _ (is_restrict _ (is_V_ i))) (radon W _ (is_restrict _ is_V))).2.
split.
- move=> G open_G.
  have open_base : open (pi @^-1` W).
    exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) W open_W).
  have open_image : open (inc' @` G) := metric_subset_open_image open_base open_G.
  have open_pre : open (inc @^-1` (inc' @` G)).
    exact: ((continuousP inc).1 (@metric_subset_inclusion_continuous R GB (pi @^-1` U)) _ open_image).
  exact: lower _ open_pre.
- move=> C compact_C.
  have compact_image : compact (inc' @` C).
    apply: continuous_compact compact_C.
    exact: continuous_subspaceT (@metric_subset_inclusion_continuous R GB (pi @^-1` W)).
  have compact_pre : compact (inc @^-1` (inc' @` C)).
    apply: (@set_type_compact_preimage GB (pi @^-1` U) _ compact_image)=> z [w _ <-].
    exact: W_U _ (set_valP w).
  exact: upper _ compact_pre.
Qed.

End OpenRestrictionWeak.
