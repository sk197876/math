(** Federer (1969), 4.2.26, p. 431. A common cubical translation
    may be chosen at an almost-everywhere weak-convergence event
    while retaining the exact finite-family bounds of 4.2.7(2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MeasureUP MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP
  NonnegativeSum EuclideanLebesgueDimensions CubicalRetractionSymmetry
  NuDeformationTranslationIntegral NuDeformationTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationWeightedConvergenceCommon.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation W := (@nu_deformation_weighted_integral R n).

(** Source for [nu_deformation_good_translation_on_event]: the
    choice of a in Federer 4.2.9, p. 406, and its modulo-nu
    extension 4.2.26, p. 431. Include the exceptional set of
    the convergence event in the prescribed Lebesgue-null set. *)
Lemma nu_deformation_good_translation_on_event k (rho : 'I_k -> set E -> \bar R)
    (degrees : 'I_k -> nat) (d : nat -> nat)
    (errors : nat -> nat -> set E -> \bar R) (N P : set E) :
  (forall i, (degrees i <= n)%N) ->
  (forall i, is_measure (rho i) /\ is_radon_measure (rho i) /\
    (rho i setT < +oo)%E) ->
  @nu_deformation_error_series R n d errors -> Leb N = 0%E ->
  measure_almost_everywhere_on Leb A P ->
  exists a, ~ N a /\ A a /\ P a /\
    (forall i, (W (rho i) (degrees i) a <=
        (k * 'C(n, degrees i))%:R%:E * rho i setT)%E /\
      (W (rho i) (degrees i) a < +oo)%E) /\
    (forall j, (nonnegative_sum (@setT nat)
      (fun i => W (errors j i) (d j) a) < +oo)%E).
Proof.
move=> hd hRadon hErrors hNull hEvent.
have hCombined : Leb (N `|` (A `\` P)) = 0%E.
  exact: (@measure_null_union R E Leb (@euclidean_lebesgue_is_measure R n)
    N (A `\` P) hNull hEvent).
have [a [hAvoid [ha [hBounds hSeries]]]] :=
  @nu_deformation_good_translation R n k rho degrees d errors _
    hd hRadon hErrors hCombined.
exists a; split; first by move=> hNa; apply: hAvoid; left.
split=> //; split; last by split.
apply: contrapT => hn; apply: hAvoid; right.
exact: conj ha hn.
Qed.
End NuDeformationWeightedConvergenceCommon.
