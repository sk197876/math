(** Federer (1969), 4.1.29, p. 386: the actual compact-subset
    example distinguishes the original fixed-K rectifiable class
    from globally rectifiable currents supported in K. The positive
    empty-interior compact witness is reused from 2.9.18; no omitted
    2.8.8--9 construction is resumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed EuclideanLebesgueDimensions EuclideanCharacteristicCurrent
  MeasureUP IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  RectifiableEveryInteriorIndex SingleChartEveryInteriorIndex
  EuclideanCompactLebesgueData CompactCharacteristicSingleChart
  RectifiableDisconnectedZero PositiveEmptyInteriorCompactLine.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactSubsetExample.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Local Notation X := (R_n R 1%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Current := (@current_space R h2 1%N Full hFull 1%N).
Local Notation Rect := (@is_rectifiable_current R h2 1%N Full hFull 1%N).
Local Notation Fixed := (@is_rectifiable_current_supported_in R h2 1%N 1%N Full hFull).
Local Notation M := (@CurrentMass.value R h2 1%N 1%N Full hFull).

(** Source for [compact_empty_interior_same_index_obstruction]:
    for the original compact K with empty interior and positive
    length, its actual characteristic current is globally rectifiable,
    nonzero and supported in K, whereas R_(1,K) consists only of zero,
    Federer 4.1.29, p. 386. The global membership follows from the
    literal identity chart and the preceding 4.1.28 interior-index laws;
    it does not assert membership in the original same-index class. *)
Theorem compact_empty_interior_same_index_obstruction
    (K : smooth_compact_set hNX Full)
    (hK : measure_measurable (@euclidean_lebesgue_measure R 1%N)
      (smooth_compact_carrier K))
    (hInterior : @interior XT (smooth_compact_carrier K) = set0)
    (hPositive : (0 < @euclidean_lebesgue_measure R 1%N
      (smooth_compact_carrier K))%E) :
  let T := @euclidean_characteristic_current R h2 1%N
    (smooth_compact_carrier K) hK in
  (forall S : Current, Fixed K S <-> S = 0) /\
  Rect T /\
  @current_support R h2 1%N Full hFull 1%N T `<=` smooth_compact_carrier K /\
  M T = @euclidean_lebesgue_measure R 1%N (smooth_compact_carrier K) /\
  T <> 0 /\ ~Fixed K T.
Proof.
pose T := @euclidean_characteristic_current R h2 1%N
  (smooth_compact_carrier K) hK.
have hFixed : forall S : Current, Fixed K S <-> S = 0.
  exact: (@rectifiable_line_empty_interior_zero R h2 Full hFull K hInterior).
have hCompact := @compact_characteristic_current_compact_support R h2 1%N K hK.
have hChart := @compact_characteristic_current_single_chart R h2 1%N K hK.
have hRect : Rect T.
  apply: (@rectifiable_every_interior_index R h2 1%N 1%N Full hFull T hCompact).
  exact: (@single_chart_every_interior_index_rectifiable R h2 1%N 1%N
    Full hFull T hChart).
have hNonzero : T <> 0.
  exact: (@compact_characteristic_current_nonzero R h2 1%N K hK hPositive).
split; first exact: hFixed.
split; first exact: hRect.
split; first exact: (@compact_characteristic_current_support_bound R h2 1%N K hK).
split; first exact: (@compact_characteristic_current_exact_mass R h2 1%N K hK).
split; first exact: hNonzero.
move=> hSame; exact: (hNonzero ((hFixed T).1 hSame)).
Qed.

(** Source for [compact_empty_interior_rectifiable_example]:
    an actual K and its literal E^1 restricted current realize
    the compact-subset example of 4.1.29, p. 386. Positive
    length and empty interior are supplied by the existing earlier
    compact-set witness, rather than additional caller assumptions. *)
Theorem compact_empty_interior_rectifiable_example :
  exists K : smooth_compact_set hNX Full,
  exists hK : measure_measurable (@euclidean_lebesgue_measure R 1%N)
      (smooth_compact_carrier K),
  let T := @euclidean_characteristic_current R h2 1%N
    (smooth_compact_carrier K) hK in
  @interior XT (smooth_compact_carrier K) = set0 /\
  (0 < M T)%E /\
  (forall S : Current, Fixed K S <-> S = 0) /\
  Rect T /\
  @current_support R h2 1%N Full hFull 1%N T `<=` smooth_compact_carrier K /\
  T <> 0 /\ ~Fixed K T.
Proof.
have [K [hPositive hInterior]] :=
  @positive_empty_interior_euclidean_compact_exists R.
pose hK := @euclidean_smooth_compact_lebesgue_measurable R 1%N Full K.
have [hFixed [hRect [hSupport [hMass [hNonzero hNotFixed]]]]] :=
  @compact_empty_interior_same_index_obstruction K hK hInterior hPositive.
exists K, hK; split; first exact: hInterior.
split; first by rewrite hMass.
split; first exact: hFixed.
split; first exact: hRect.
split; first exact: hSupport.
split; first exact: hNonzero.
exact: hNotFixed.
Qed.
End CompactSubsetExample.
