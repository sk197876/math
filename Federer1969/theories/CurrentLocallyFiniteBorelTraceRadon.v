(** Federer (1969), 4.1.31(1), p. 389:
    the original local Hausdorff finiteness
    makes the carrier measure Radon on U.
    This supporting general measure adapter
    reuses the original compact/open exhaustion
    and relative Borel laws of 4.1.1,
    2.2.3 and 2.2.5. It requires
    finiteness only on compact subsets of U. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct MetricSubsetBackground CurrentDomain CurrentDomainGeometry
  SmoothDomainCompactOpenCover IsotropyGroupTopology MeasureUP MeasureBasic
  BorelRegularMeasureUP RadonMeasureUP OpenSubspaceMeasure
  SubspaceBorelRegularMeasure CountableLocalFiniteMetricRadon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_locally_finite_borel_trace_radon]:
    the Radon base needed for the
    orientation current in 4.1.31(1),
    p. 389. No finite total mass,
    finiteness near the boundary of U,
    or properness of its inclusion is
    assumed. Empty U is included. *)
Theorem current_locally_finite_borel_trace_radon (R : realType) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (gamma : set (R_n R n) -> \bar R) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  is_measure gamma -> @is_borel_regular_measure R XT gamma ->
  (forall K : set XT, compact K -> K `<=` U -> (gamma K < +oo)%E) ->
  @is_radon_measure R (current_domain R n U)
    (@open_subspace_measure R XT U gamma).
Proof.
move=> XT hGamma hRegular hFinite.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose UT := current_domain R n U.
pose tau := @open_subspace_measure R XT U gamma.
have hTau : is_measure tau := @subspace_image_measure_laws R XT U gamma hGamma.
have hTauRegular : @is_borel_regular_measure R UT tau :=
  @subspace_borel_regular_measure R XT U gamma hGamma hRegular.
have hCompactFinite (K : set UT) : compact K -> (tau K < +oo)%E.
  move=> hK.
  have hImage : @compact XT (set_val @` K).
    exact: continuous_compact
      (continuous_subspaceT (@set_type_val_continuous XT U)) hK.
  apply: (hFinite (set_val @` K) hImage) => x [b hB <-].
  exact: set_valP.
have [C [W [hC [hW [hWC [hCover hWCover]]]]]] :=
  @smooth_domain_compact_open_cover R X NX hNX n
    (@coordinate_basis R n) (@coordinate_basisP R n) U hU.
have hOpenFinite j : open (W j) /\ (tau (W j) < +oo)%E.
  split; first exact: hW.
  have hBound := measure_mono hTau (hWC j).
  exact: le_lt_trans hBound (hCompactFinite _ (hC j)).
exact: (@countable_locally_finite_metric_radon R (metric_subset (U : set XT)) tau C W
  hTau hTauRegular (@current_domain_locally_compact R n U hU)
  hCompactFinite hC hCover hOpenFinite hWCover).
Qed.
