(** Allard (1972), end of the proof of 6.3, p. 458.
    The weighted image of the good restriction has mass
    at most the fibre bound times the Hausdorff measure
    of the target disk. A null exceptional set in the
    source density formula has null Lipschitz image. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanLinearJacobian NormDifferentialUP LipschitzUP ExtendedRealOrderTopology
  HausdorffMeasure HausdorffLipschitzImages RectifiableSetUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureDensity CharacteristicFunctionUP MeasureExtendedCharacteristicIntegral
  PartialFunctionUP PartialFunctionBasic NonnegativeSum NonnegativeSumRestriction NonnegativeSumSupport
  SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardRectifiableSum AllardLinearImageMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessProjectionMass.
Variables (R : realType) (k n m : nat).
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation HX := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Variables (V : set GB -> \bar R) (L : Hom (R_n R n) (R_n R m)).
Variables (A : set X) (D : set Y) (E : nat -> set X) (c : nat -> R).
Variable weight : X -> \bar R.
Local Notation v i := (@set_varifold R n k (E i)).
Local Notation J := (fun z : GB => euclidean_linear_jacobian k (hom_comp L (set_val z.2))).
Local Notation theta := (@rectifiable_sum_density R n c E).
Local Notation fibre y := [set x : X | L x = y].
Local Notation mass := (measure_with_density V (real_total_integrand J) setT).

Theorem allard_6_3_image_mass_bound (b : R) :
  (k <= n)%N -> is_varifold V -> (forall i, 0 < c i) ->
  (forall i, is_measure_m_rectifiable HX k (E i) /\ measure_measurable HX (E i)) ->
  (forall B, V B = nonnegative_sum [set: nat] (fun i => (c i)%:E * v i B)%E) ->
  norm_bounded_linear (inner_norm (IP n)) (inner_norm (IP m)) L ->
  is_metric_lipschitz setT (L : X -> Y) ->
  (forall i, E i `<=` A) -> (forall x, A x -> D (L x)) -> measure_measurable HY D ->
  measure_almost_everywhere_on HX A [set x | theta x = weight x] ->
  0 <= b -> (forall y, (nonnegative_sum (A `&` fibre y) weight <= b%:E)%E) ->
  (mass <= b%:E * HY D)%E.
Proof.
move=> dimension is_V positive_c carrier series bounded_L lipschitz_L E_A image_D
  measurable_D agrees b0 fibre_bound.
have measure_Y := @hausdorff_measure_is_measure R Y k.
have integral := @allard_3_5_3_linear_image_mass R k n m V L E c dimension is_V
  positive_c carrier series bounded_L lipschitz_L.
pose Z := A `\` [set x | theta x = weight x].
have null : HX Z = 0%E := agrees.
have null_image : HY ((L : X -> Y) @` Z) = 0%E.
  have [M [_ linear_bound]] := lipschitz_L.
  have estimate := @hausdorff_lipschitz_image_bound R X Y L M k linear_bound Z.
  apply/le_anti/andP; split; last exact: measure_nonnegative.
  by move: estimate; rewrite null mule0.
pose s (y : Y) : R := if `[< D y >] then 1 else 0.
have characteristic : is_characteristic_function D s.
  split=> y hy; first by rewrite /s (asboolT hy).
  by rewrite /s (asboolF hy).
have upper := @measure_nonnegative_extended_characteristic_integral R Y HY measure_Y D s b%:E
  characteristic measurable_D (ltac:(by rewrite lee_fin)).
apply: (measure_integral_monotone measure_Y integral upper).
apply: (measure_null_subset measure_Y _ null_image)=> y failure.
apply: contrapT=> outside; apply: failure.
exists (nonnegative_sum (fibre y) theta), (b%:E*(s y)%:E)%E; split; first by [].
split; first by [].
have theta_off x : ~ A x -> theta x = 0%E.
  move=> not_A; apply: nonnegative_sum_zero=> i _.
  have outside_E : ~ E i x by move=> Ex; exact: not_A (E_A i x Ex).
  by rewrite (asboolF outside_E).
have restrict_fibre : nonnegative_sum (fibre y) theta = nonnegative_sum (A `&` fibre y) weight.
  rewrite setIC -nonnegative_sum_restrict.
  apply: nonnegative_sum_ext=> x Lx; case: (pselect (A x))=> Ax.
  - rewrite (mem_set Ax); apply: contrapT=> disagree; apply: outside.
    by exists x; [split | exact: Lx].
  - have h : x \notin A by apply/negP=> /set_mem hx; exact: Ax hx.
    by rewrite (negbTE h) theta_off.
case: (pselect (D y))=> Dy.
- by rewrite /s (asboolT Dy) mule1 restrict_fibre; exact: fibre_bound.
- rewrite /s (asboolF Dy) mule0 restrict_fibre.
  have -> : A `&` fibre y = set0.
    apply/seteqP; split=> x // [Ax Lx]; apply: Dy.
    by rewrite -Lx; exact: image_D.
  by rewrite nonnegative_sum_empty.
Qed.

End CompactnessProjectionMass.
