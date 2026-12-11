(** Federer (1969), 4.2.13, p. 410, as used modulo nu in 4.2.26,
    p. 431. At a positive weight cutoff, the compact projection-null
    image is approached by compact images of shrinking source sets. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import CompactNestedProjectionImage
  MeasureUP MeasureBasic MeasureContinuityAbove ExtendedRealOrderLimit
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  IsotropyGroupTopology
  TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_deformation_integral_geometric_tube_images]:
    the null image at a fixed positive cutoff in Federer 4.2.13,
    p. 410, with continuity from above of 2.1.3(5), p. 55. This gives
    small Hausdorff mass for compact approaching images when the
    ambient mapping is continuous on the source cutoff domain. *)
Lemma nu_deformation_integral_geometric_tube_images (R : realType)
    (X : topologicalType) (Y : metricType R) (m : nat)
    (C : nat -> set X) (f : X -> Y) :
  (forall n, compact (C n)) -> (forall n, closed (C n)) ->
  (forall n k, (n <= k)%N -> C k `<=` C n) -> continuous f ->
  (@hausdorff_measure R Y m (f @` C 0%N) < +oo)%E ->
  @hausdorff_measure R Y m (f @` (\bigcap_n C n)) = 0%E ->
  extended_decreases_to
    (fun n => @hausdorff_measure R Y m (f @` C n)) 0%E.
Proof.
move=> hC hClosed hDec hf hFin hNull.
pose H := @hausdorff_measure R Y m.
have hm := @hausdorff_measure_is_measure R Y m.
have hFm n : measure_measurable H (f @` C n).
  apply: (borel_regular_borel_measurable hm
    (@hausdorff_measure_borel_regular R Y m)).
  apply: closed_borel_set; apply: compact_closed (@metric_hausdorff R Y) _.
  exact: (@continuous_compact X Y f (C n)
    (@continuous_subspaceT X Y (C n) f hf) (hC n)).
have hFd n k : (n <= k)%N -> f @` C k `<=` f @` C n.
  by move=> hnk y [x hx <-]; exists x=> //; exact: hDec n k hnk x hx.
have hLim := measure_continuity_above hm hFm hFd hFin.
rewrite -(compact_nested_continuous_image_intersection
  (hC 0%N) hClosed hDec hf) in hLim.
by rewrite hNull in hLim.
Qed.
