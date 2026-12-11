(** Federer (1969), 4.1.28(4)–(5), p. 385:
    the finite Hausdorff carrier measure can be
    viewed on the original open current domain.
    Reuse relative Borel regularity from 2.2.3,
    pp. 61–62, and the compact exhaustion
    of 4.1.1, p. 344. The ambient
    inclusion need not be a proper map. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP MetricSubsetBackground
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct CurrentDomain CurrentDomainGeometry SmoothDomainCompactOpenCover
  MeasureUP MeasureBasic BorelRegularMeasureUP RadonMeasureUP
  OpenSubspaceMeasure SubspaceBorelRegularMeasure CountableLocalFiniteMetricRadon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_finite_borel_trace_radon]: the
    Radon measure required by the original
    density representation in 4.1.28, p. 385,
    through 2.2.5, pp. 62–63. The
    actual trace measure is unchanged; empty
    domains and dimension zero are included. *)
Theorem current_finite_borel_trace_radon (R : realType) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (gamma : set (R_n R n) -> \bar R) :
  is_measure gamma ->
  @is_borel_regular_measure R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) gamma ->
  (gamma setT < +oo)%E ->
  @is_radon_measure R (current_domain R n U)
    (@open_subspace_measure R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
      U gamma).
Proof.
move=> hGamma hRegular hFinite.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose UT := current_domain R n U.
pose tau := @open_subspace_measure R XT U gamma.
have hTau : is_measure tau := @subspace_image_measure_laws R XT U gamma hGamma.
have hTauRegular : @is_borel_regular_measure R UT tau :=
  @subspace_borel_regular_measure R XT U gamma hGamma hRegular.
have hSubsetFinite (A : set UT) : (tau A < +oo)%E.
  have hBound : (tau A <= gamma setT)%E.
    change (gamma (set_val @` A) <= gamma setT)%E.
    exact: (@measure_mono R X gamma hGamma (set_val @` A) setT (subsetT _)).
  exact: le_lt_trans hBound hFinite.
have [C [W [hC [hW [hWC [hCover hWCover]]]]]] :=
  @smooth_domain_compact_open_cover R X NX hNX n
    (@coordinate_basis R n) (@coordinate_basisP R n) U hU.
exact: (@countable_locally_finite_metric_radon R (metric_subset (U : set XT)) tau C W
  hTau hTauRegular (@current_domain_locally_compact R n U hU)
  (fun A _ => hSubsetFinite A) hC hCover
  (fun j => conj (hW j) (hSubsetFinite (W j))) hWCover).
Qed.
