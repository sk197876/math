(** Federer (1969), 4.1.28, pp. 385--386:
    source properties of a characteristic
    chart hold at every source point
    of almost every target fibre.
    Reuse the null-image consequence of
    2.10.11, p. 176, and the
    original Hausdorff--Lebesgue identification. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  LipschitzUP HausdorffMeasure EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  NullLipschitzArea MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [lipschitz_lebesgue_good_fibres]:
    the almost-everywhere integer coefficient of
    the original source field can be
    used on every member of the
    original fibre in 4.1.28,
    pp. 385--386. No measurability of
    the exceptional truth set is assumed. *)
Theorem lipschitz_lebesgue_good_fibres (R : realType) m n
    (f : R_n R m -> R_n R n) (P : set (R_n R m)) :
  @is_metric_lipschitz R (inner_metric_space (@euclidean_inner_productP R m))
    (inner_metric_space (@euclidean_inner_productP R n)) setT f ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R m) P ->
  measure_almost_everywhere (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    [set y | forall x, f x = y -> P x].
Proof.
move=> [L [hL hBound]] hP.
have hSource : @hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R m)) m (~` P) = 0.
  rewrite (euclidean_hausdorff_spherical_lebesgue (~` P)).1.
  exact hP.
have hImage := null_hausdorff_lipschitz_image hBound hSource.
pose H := @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose Bad := f @` (~` P).
have hAway : measure_almost_everywhere H (~` Bad).
  rewrite /measure_almost_everywhere setCK; exact hImage.
apply: (@measure_almost_everywhere_mono R (R_n R n) H
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
  _ _ _ hAway) => y hY x hXY.
apply: contrapT => hNotP.
apply: hY; exists x; first exact hNotP.
exact hXY.
Qed.
