(** MK2, proof of Lemma 9.13. The comparison graph over
    the bounded open base is Hausdorff measurable and
    rectifiable, so its multiplicity-one varifold is defined. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP LipschitzUP NormMetricScaleContinuity EuclideanLipschitzRectifiableImage
  RectifiableSetUP RectifiableFiniteHausdorffMass MeasureRectifiableSubset
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP TopologicalBorel BorelRegularMeasureUP.
From Allard Require Import AllardRectifiableVarifolds AllardLocalVarifoldOpenRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section DecayComparisonRectifiability.
Variables (R : realType) (k n : nat).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation H := (@hausdorff_measure R (X n) k).

Theorem mk2_9_13_comparison_graph_rectifiable (A : set (X k)) (w : X k -> X n) :
  open A -> metric_set_bounded A -> is_metric_lipschitz setT w ->
  let M := w @` A in
  [ /\ measure_measurable H M, is_measure_m_rectifiable H k M &
    @is_locally_rectifiable_set R n k M ].
Proof.
move=> open_A bounded_A lipschitz M.
have [c [positive [nonnegative bound]]] := lipschitz.
have continuous_w : continuous w.
  exact: (@metric_fixed_lipschitz_continuous R (X k) (X n) w c nonnegative
    (fun x y => bound x y I I)).
have lip_A : is_metric_lipschitz A w.
  exists c; split; first exact: positive.
  split; first exact: nonnegative.
  by move=> x y _ _; exact: bound x y I I.
have m_rect := euclidean_lipschitz_bounded_image_rectifiable bounded_A lip_A.
have rectifiable := rectifiable_hausdorff_measure_rectifiable m_rect.
have [K [O [compact_K open_O _ cover]]] := @open_set_compact_exhaustion R k A open_A.
have cover_A : A = \bigcup_j K j.
  apply/seteqP; split.
  - move=> x Ax; have [j _ Ox] := cover x Ax.
    by exists j; last exact: (open_O j).2 x Ox.
  - by move=> x [j _ Kx]; exact: (compact_K j).2 x Kx.
have cover_M : M = \bigcup_j (w @` K j).
  apply/seteqP; split.
  - move=> _ [x Ax <-]; rewrite cover_A in Ax; have [j _ Kx] := Ax.
    by exists j; last exists x.
  - move=> z [j _ [x Kx <-]].
    by exists x; first exact: (compact_K j).2 x Kx.
have borel : borel_set M.
  rewrite cover_M.
  apply: borel_set_countable_union; first exact: countableP.
  move=> j _; apply: closed_borel_set.
  exact: (compact_closed (@metric_hausdorff R (X n))
    (continuous_compact (continuous_subspaceT continuous_w) (compact_K j).1)).
have measurable : measure_measurable H M.
  exact: (@borel_regular_borel_measurable R (X n) H
    (@hausdorff_measure_is_measure R (X n) k) (@hausdorff_measure_borel_regular R (X n) k) M borel).
split; [exact: measurable | exact: rectifiable |].
split; first exact: measurable.
move=> K0 _.
change (is_measure_m_rectifiable H k (M `&` K0)).
exact: (@measure_rectifiable_subset R (X n) H k M (M `&` K0) (fun _ hz => hz.1) rectifiable).
Qed.

End DecayComparisonRectifiability.
