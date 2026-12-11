(** Federer (1969), 4.2.19, pp. 415–416, used for
    (4.2.20)^nu on p. 432. A compact portion of a
    rectifiable lift retains its mass away from the
    null support of the lower-dimensional boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentMassSealed
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentCompactOpenAmbientVariation
  IntegralCurrentClassesUP IntegralCurrentInclusions
  AdmissibleDeformationRectifiableRestriction IntegralCurrentUnionInclusions
  CurrentFiniteMassRepresentation
  NormalTopCoefficient NuRepresentativePlaneRestriction FlatChainsModNuSlice
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureFiniteClosure
  MeasureAlmostBasic FatouNullRestriction RadonMeasureUP RadonBorelRegularity
  RadonCompactApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationCompactCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hFull := (@normal_top_base_interior R n).
Local Notation Full := (@setT X).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation Var S hS := (@CurrentOpenAmbientVariation.value R h2 n m Full
  hFull S hS).

(** Source for [nu_approximation_compact_cut]: the retained
    compact part in the straightening proof of Federer 4.2.19,
    p. 416, with modular support supplied via the original lift. *)
Theorem nu_approximation_compact_cut (S : C) (hS : Rep S) (B : set XT) e :
  Rect S -> compact B -> Var S hS B = 0%E -> 0 < e ->
  exists (Y : set XT) (U : C), compact Y /\ Y `<=` spt S /\
    (Y `&` B) = set0 /\ Rect U /\ spt U `<=` Y /\ (M (S - U) < e%:E)%E.
Proof.
move=> hR hB hZero he.
pose p := Var S hS.
have hComp := rectifiable_current_compact_support hR.
have hm := @current_open_ambient_variation_measure R h2 n m Full hFull S hS.
have hRad := @current_compact_open_ambient_variation_radon R h2 n m Full
  hFull S hS hComp.
pose A := spt S `\` B.
have hAm : measure_measurable p A := measure_measurable_difference hm
  (radon_compact_measurable hm hRad hComp) (radon_compact_measurable hm hRad
  hB).
have hAF : (p A < +oo)%E.
  apply: le_lt_trans (measure_mono hm (subsetT A)) _.
  rewrite /p current_open_ambient_variation_total.
  exact: (rectifiable_current_is_flat_finite_mass hR).2.
have [Y [hY [hYA hRem]]] := @radon_compact_approximation R XT p hm hRad
  A e hAm hAF he.
have hYClosed := compact_closed (@metric_hausdorff R XT) hY.
pose U := @nu_closed_restriction R h2 n m S hS Y hYClosed.
have hRU := @nu_closed_restriction_rectifiable R h2 n m S hS Y hYClosed hR.
have hDiff := @nu_flat_global_rect_sub R h2 n Full hFull m S U hR hRU.
have hD := @current_finite_mass_representation R h2 n m Full hFull
  (S - U) (rectifiable_current_is_flat_finite_mass hDiff).2.
exists Y, U; split=> //; split; first by move=> x hx; exact: (hYA x hx).1.
split.
  apply/seteqP; split=> // x [hXY hXB].
  exact: (hYA x hXY).2 hXB.
split=> //; split; first exact: nu_closed_restriction_support.
rewrite -(@current_open_ambient_variation_total R h2 n m Full hFull (S - U) hD).
rewrite (@nu_closed_restriction_remainder_variation R h2 n m S hS Y hYClosed hD)
  /measure_restrict setIT.
change (p (~` Y) < e%:E)%E.
have hA0 : p (~` A) = 0%E.
  have hC := @current_open_ambient_variation_carried R h2 n m Full hFull S hS.
  rewrite /A setDE setCI setCK.
  exact: (@measure_null_union R XT p hm (~` spt S) B hC hZero).
rewrite -(@measure_conull_intersection_value R XT p hm A (~` Y) hA0)
  setIC -setDE.
exact hRem.
Qed.
End NuApproximationCompactCut.
