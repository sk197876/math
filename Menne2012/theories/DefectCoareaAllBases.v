(** Menne (2012), proof of 5.7(7), p. 31.
    Given the geometric fibre bounds, the cylinder
    estimate holds on every subset of the base. Use
    coarea on Borel sets and the equal-mass Borel hulls
    of the three measures on the right. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness NormMetric Hom EuclideanProjectionMetric EuclideanProjectionSpace
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanHausdorffLebesgue
  EuclideanBoundedRectifiability HausdorffMeasure RectifiableSetUP RectifiableElementary
  CompactMetricBounded CompactSetDistanceProfile MetricBoundedClosureLaws CoveringFamilyUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic MeasureScaleIntegral
  MeasureRestriction MeasurePushforward RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic CharacteristicFunctionSealed CharacteristicFunctionUP
  MappingMultiplicity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries.
From Menne2012 Require Import FibreDensityMeasurability NaturalFibreMultiplicity ApproximationBadSet
  DefectProjectionJacobian DefectGoodRegionJacobian DefectCoareaForCylinder
  DefectCoareaBorelExtension DefectBaseMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectCoareaAllBases.
Variables (R : realType) (m n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R Y m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variable p : orthogonal_projection_metric_space R n m.
Local Notation pmap := (euclidean_projection_linear p).
Local Notation P := (hom_of_linear pmap).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation density := (@menne_natural_density_value R XN mu m).
Variables (variation : set X -> \bar R) (cylinder : set X) (r epsilon : R).
Local Notation Good := (menne_approximation_good_set mu variation
  (menne_defect_tilt_measure P V) m cylinder r epsilon).
Local Notation coefficient := (1-m%:R*epsilon^+2).

Theorem menne_defect_coarea_all_bases (Q : nat) (D B K : set X)
    (U full short : set Y) :
  (m <= n)%N -> is_integral_varifold V -> (0 < Q)%N ->
  0 < r -> 0 <= epsilon -> 0 < coefficient ->
  borel_set D -> borel_set B -> B `<=` D -> D `<=` K -> compact K ->
  (D `\` B) `<=` Good -> (pmap : X -> Y) @` D `<=` U -> compact U ->
  measure_measurable L full -> measure_measurable L short -> full `<=` U -> short `<=` U ->
  measure_almost_everywhere_on L U [set y |
    (@menne_natural_fibre_sum R X Y pmap (D `\` B) density y <=
      ((Q%:R : R) * (@CharacteristicFunction.value R Y full y) +
        ((Q%:R : R)-1) * (@CharacteristicFunction.value R Y short y))%:E)%E] ->
  forall W : set Y,
    (coefficient%:E * mu (D `&` (pmap @^-1` W)) <=
      mu (B `&` (pmap @^-1` W)) + (Q%:R)%:E * L (full `&` W) +
        (Q.-1%:R)%:E * L (short `&` W))%E.
Proof.
move=> dimension integral_V positive_Q positive_r nonnegative_e positive_c
  borel_D borel_B inside_B inside_K compact_K good_D inside_U compact_U
  measurable_full measurable_short full_U short_U upper_count.
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
have measure_L := euclidean_lebesgue_is_measure R m.
have eq_HL : H = L by apply: funext=> W; exact: (euclidean_hausdorff_spherical_lebesgue W).1.
have radon_L := euclidean_lebesgue_radon R m.
have U_finite := @radon_compact_finite R Y L radon_L U compact_U.
have U_borel : borel_set U := closed_borel_set (compact_closed (@metric_hausdorff R Y) compact_U).
have [measure_full regular_full] := menne_defect_base_restriction_regular measurable_full
  (le_lt_trans (measure_mono measure_L full_U) U_finite).
have [measure_short regular_short] := menne_defect_base_restriction_regular measurable_short
  (le_lt_trans (measure_mono measure_L short_U) U_finite).
have [measure_bad radon_bad] := menne_defect_bad_image_radon p integral_V.1 borel_B
  (fun x hx => inside_K x (inside_B x hx)) compact_K.
pose base_mass := measure_pushforward (pmap : X -> Y) (measure_restrict mu D).
pose scaled := measure_scale coefficient base_mass.
have measure_base := @measure_pushforward_is_measure R X Y pmap (measure_restrict mu D)
  (measure_restrict_is_measure measure_mu D).
have measure_scaled := @measure_scale_is_measure R Y base_mass coefficient measure_base positive_c.
apply: (@menne_defect_coarea_borel_extension R Y scaled
  (measure_pushforward (pmap : X -> Y) (measure_restrict mu B))
  (measure_restrict L full) (measure_restrict L short) Q measure_scaled measure_bad
  measure_full measure_short (radon_borel_regular measure_bad radon_bad) regular_full regular_short).
move=> W borel_W.
pose W0 := W `&` U.
have borel_W0 := borel_family_binary_intersection (borel_sets_family Y) borel_W U_borel.
have measurable_W0 : measure_measurable L W0.
  exact: (@borel_regular_borel_measurable R Y L measure_L (euclidean_lebesgue_borel_regular R m)
    W0 borel_W0).
have rectifiable_W0 : is_measure_m_rectifiable H m W0.
  have U_bounded : metric_set_bounded U.
    case: (pselect (U !=set0))=> nonempty_U.
    - pose T := (exist _ U (mem_set (conj compact_U nonempty_U)) : compact_metric_set Y).
      exact: compact_metric_diameter_finite T.
    - have -> : U = set0 by apply/seteqP; split=> // y hy; exfalso; apply: nonempty_U; exists y.
      exact: metric_bounded_empty.
  have W0_U : W0 `<=` U by move=> y hy; exact: hy.2.
  split; last by rewrite eq_HL; exact: le_lt_trans (measure_mono measure_L W0_U) U_finite.
  split; first exact: hausdorff_measure_is_measure.
  exists W0; split; last by rewrite /measure_almost_included setDv measure_empty //; exact: hausdorff_measure_is_measure.
  exact: rectifiable_countably_rectifiable (euclidean_bounded_identity_rectifiable (metric_bounded_subset W0_U U_bounded)).
pose F := full `&` W0.
pose S := short `&` W0.
have measurable_F : measure_measurable L F := measure_measurable_intersection measure_L measurable_full measurable_W0.
have measurable_S : measure_measurable L S := measure_measurable_intersection measure_L measurable_short measurable_W0.
have eqF : F = full `&` W.
  apply/seteqP; split=> y.
  - by move=> [hy [hw _]].
  - move=> [hy hw]; split; first exact: hy.
    exact: conj hw (full_U y hy).
have eqS : S = short `&` W.
  apply/seteqP; split=> y.
  - by move=> [hy [hw _]].
  - move=> [hy hw]; split; first exact: hy.
    exact: conj hw (short_U y hy).
have pulled (A : set X) : A `<=` D ->
    A `&` ((pmap : X -> Y) @^-1` W0) = A `&` ((pmap : X -> Y) @^-1` W).
  move=> AD; apply/seteqP; split=> x.
  - by move=> [hx [hw _]]; split.
  - move=> [hx hw]; split; first exact: hx.
    by split; first exact: hw; apply: inside_U; exists x; [exact: AD x hx |].
have finite_F : H F \is a fin_num.
  rewrite eq_HL (ge0_fin_numE (measure_nonnegative measure_L F)); apply: le_lt_trans _ U_finite.
  by apply: (@measure_mono R Y L measure_L F U)=> y [hy _]; exact: full_U y hy.
have finite_S : H S \is a fin_num.
  rewrite eq_HL (ge0_fin_numE (measure_nonnegative measure_L S)); apply: le_lt_trans _ U_finite.
  by apply: (@measure_mono R Y L measure_L S U)=> y [hy _]; exact: short_U y hy.
have count_in_W0 : measure_almost_everywhere_on H W0 [set y |
    (@menne_natural_fibre_sum R X Y pmap ((D `\` B) `&` (pmap @^-1` W0)) density y <=
      ((Q%:R : R) * (@CharacteristicFunction.value R Y F y) +
        ((Q%:R : R)-1) * (@CharacteristicFunction.value R Y S y))%:E)%E].
  rewrite eq_HL; apply: (measure_null_subset measure_L _ upper_count)=> y [[hyW hyU] violates].
  split; first exact: hyU.
  move=> bound; apply: violates.
  have hy : W0 y by split.
  have eq_fibre : mapping_fibre pmap ((D `\` B) `&` (pmap @^-1` W0)) y = mapping_fibre pmap (D `\` B) y.
    apply/seteqP; split=> x; first by move=> [[hx _] hxy]; split.
    move=> [hx hxy]; split; last exact: hxy.
    split; first exact: hx.
    by change (W0 (pmap x)); rewrite hxy.
  have eq_character (A : set Y) : @CharacteristicFunction.value R Y (A `&` W0) y =
      @CharacteristicFunction.value R Y A y.
    case: (pselect (A y))=> hA.
    - by rewrite (characteristic_on_set (@CharacteristicFunction.laws R Y (A `&` W0)) (conj hA hy))
        (characteristic_on_set (@CharacteristicFunction.laws R Y A) hA).
    - have outside : ~ (A `&` W0) y by move=> [h _].
      by rewrite (characteristic_off_set (@CharacteristicFunction.laws R Y (A `&` W0)) outside)
        (characteristic_off_set (@CharacteristicFunction.laws R Y A) hA).
  have eq_count : @menne_natural_fibre_sum R X Y pmap ((D `\` B) `&` (pmap @^-1` W0)) density y =
      @menne_natural_fibre_sum R X Y pmap (D `\` B) density y.
    by rewrite /menne_natural_fibre_sum eq_fibre.
  change ((@menne_natural_fibre_sum R X Y pmap ((D `\` B) `&` (pmap @^-1` W0)) density y <=
    ((Q%:R : R) * (@CharacteristicFunction.value R Y F y) +
      ((Q%:R : R)-1) * (@CharacteristicFunction.value R Y S y))%:E)%E).
  rewrite eq_count /F /S !eq_character.
  exact: bound.
have measurable_H0 : measure_measurable H W0 by rewrite eq_HL.
have meas_HF : measure_measurable H F by rewrite eq_HL.
have meas_HS : measure_measurable H S by rewrite eq_HL.
have h := @menne_defect_coarea_for_cylinder R m n p V variation cylinder r epsilon
  Q D B K W0 F S (fine (H F)) (fine (H S)) dimension integral_V positive_Q
  positive_r nonnegative_e positive_c borel_D borel_B inside_B inside_K compact_K
  good_D borel_W0 rectifiable_W0 measurable_H0 meas_HF meas_HS
  (esym (fineK finite_F)) (esym (fineK finite_S)) count_in_W0.
pose remainder := ((Q%:R : R) * fine (H F) + ((Q%:R : R)-1) * fine (H S))%:E.
have transport (A C : set X) :
    A = D `&` ((pmap : X -> Y) @^-1` W) -> C = B `&` ((pmap : X -> Y) @^-1` W) ->
    (coefficient%:E * mu A <= mu C + remainder)%E ->
    (coefficient%:E * mu (D `&` ((pmap : X -> Y) @^-1` W)) <=
      mu (B `&` ((pmap : X -> Y) @^-1` W)) + remainder)%E.
  by move=> -> ->.
have subset_D : D `<=` D := fun x hx => hx.
have hW := transport _ _ (@pulled D subset_D) (@pulled B inside_B) h.
have predE : (Q%:R : R)-1 = Q.-1%:R by rewrite -subn1 natrB.
rewrite /scaled /measure_scale /base_mass /measure_pushforward /measure_restrict.
move: hW; rewrite /remainder predE (EFinD (Q%:R*fine (H F)) (Q.-1%:R*fine (H S)))
  (EFinM Q%:R (fine (H F))) (EFinM Q.-1%:R (fine (H S))) (fineK finite_F) (fineK finite_S)
  eq_HL eqF eqS.
by rewrite addeA.
Qed.

End DefectCoareaAllBases.
