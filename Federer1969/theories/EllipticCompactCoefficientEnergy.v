(** Federer (1969), 5.2.3, pp. 534–536: the energy of
    continuous fields has its original finite value whenever
    one factor is supported in a compact subset of U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormClassOneUP NormDifferentialUP
  NormRegularity NormRegularityLocal NormRegularityOperations NormBoundedLinearTopology
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  EuclideanHomInnerCharts EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  SmoothCompactSet NormCompactScalarSummability SymmetricForms SymmetricOperatorNorm
  RealSubsetIntegralGraph TotalScalarCutoff EllipticSystemForms EllipticCoefficientContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCoefficientEnergy.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable K : smooth_compact_set GX U.
Variable A : X -> S_m H R^o 2.
Variables f g : X -> H.

(** Source for [elliptic_compact_coefficient_energy_exists]:
    the energy existence in Federer 5.2.3, p. 534, for the
    compactly supported gradient tests used on pp. 535–536. *)
Theorem elliptic_compact_coefficient_energy_exists (M : R) :
  0 <= M ->
  (forall x, U x ->
    (symmetric_operator_norm GH.1 NR (A x) <= M%:E)%E) ->
  is_elliptic_coefficient_continuous NX GH U A ->
  norm_class_zero NX N U f -> norm_class_zero NX N U g ->
  (forall x, U x -> ~ smooth_compact_carrier K x -> g x = 0) ->
  exists b, is_elliptic_energy U A f g b.
Proof.
move=> hM hBound hA hf hg hOff.
pose B x := elliptic_form_value (A x) (f x) (g x).
pose E := total_scalar_cutoff U B.
have hE := @elliptic_coefficient_energy_continuous R X H NX N GH U A M f g
  hM hBound hA hf hg.
have hE0 x : ~ smooth_compact_carrier K x -> E x = 0.
  move=> hx; case: (pselect (U x))=> hy.
  - rewrite /E (total_scalar_cutoff_on B hy) /B (hOff x hy hx).
    by rewrite (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
  by rewrite /E (total_scalar_cutoff_off B hy).
have hClosed : @closed NT (smooth_compact_carrier K) :=
  compact_closed (@metric_hausdorff R NT) (smooth_compact_is_compact K).
have hWhole : norm_class GX GR setT E 0%N.
  apply: norm_class_local_representatives=> x _.
  case: (pselect (U x))=> hx.
  - exists U,B; split; first exact: hx.
    split; first by [].
    split; first exact: (@norm_class_zeroP R X R^o NX NR GX GR U B).2 hE.
    move=> y hy; by rewrite /E (total_scalar_cutoff_on B hy).
  - pose W := (~` smooth_compact_carrier K)%classic.
    have hW : @open NT W := closed_openC hClosed.
    have hNear y (hy : W y) : norm_domain_interior NX W y :=
      (norm_domain_interior_neighbourhood GX W y).2 (open_nbhs_nbhs (conj hW hy)).
    exists W, (fun _ => (0 : R^o)); split.
    + move=> hxK; exact: hx (smooth_compact_in_domain K x hxK).
    split; first by [].
    split; first exact: norm_class_constant hNear.
    by move=> y hy; rewrite hE0.
pose C := @Build_smooth_compact_set R X NX GX setT
  (smooth_compact_carrier K) (fun _ _=>Logic.I) (smooth_compact_is_compact K).
have [b hb] := @norm_compact_scalar_summable R X NX GX mu
  (euclidean_lebesgue_is_measure R m)
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  C E (norm_class_continuous hWhole) hE0.
exists b.
exact: (@real_subset_integral_total R T mu U B E b%:E
  (fun x hx => total_scalar_cutoff_on B hx)
  (fun x hx => total_scalar_cutoff_off B hx)).2 hb.
Qed.
End CompactCoefficientEnergy.
