(** Federer (1969), 4.1.31(1), p. 389:
    cut the original orientation to a compact
    neighbourhood before applying the integer-density
    characterization in 4.1.28, pp. 385–386.
    The subset tangent theorem from 3.2.19
    identifies the actual approximate tangent.
    Neither global finite mass nor closedness
    of the submanifold is required. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorNorm
  AssociatedSubspace CurrentCoefficientNorms SmoothCompactSet
  EuclideanSubmanifoldUP SubmanifoldBorel SubmanifoldCountablyRectifiable
  SubmanifoldSubsetApproximateTangent SubmanifoldOrientationUP
  SubmanifoldOrientationBasic SubmanifoldOrientationExtension
  HausdorffMeasure HausdorffClosedCoverAgreement TopologicalBorel
  BorelRegularMeasureUP RectifiableSetUP MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableTotalCutoff
  PartialFunctionBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureCharacteristicIntegral SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentRectifiableFieldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OrientationCompactField.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].

(** Source for [submanifold_orientation_compact_field]: the
    local integer simple tangent density in
    4.1.31(1), p. 389. Its nonzero
    locus is exactly B intersect K,
    including when a neighbourhood also contains
    points outside B where B accumulates. *)
Theorem submanifold_orientation_compact_field
    (zeta : BT -> real_norm_metric_space hVN)
    (K : smooth_compact_set hNX U) :
  @is_euclidean_submanifold R n m 1 B ->
  @is_submanifold_orienting_field R h2 n m B zeta ->
  (H (B `&` smooth_compact_carrier K) < +oo)%E ->
  exists xi : X -> V,
    @is_current_rectifiable_field R h2 n m U K xi /\
    (forall b : BT, smooth_compact_carrier K (set_val b) ->
      xi (set_val b) = zeta b) /\
    (forall x, ~(B `&` smooth_compact_carrier K) x -> xi x = 0) /\
    measure_almost_everywhere_on H (current_rectifiable_field_locus xi)
      [set x | exists q : nat, exterior_norm (euclidean_two_nonzero R)
        (@euclidean_inner_productP R n) (xi x) = q%:R].
Proof.
move=> hB hZeta hFinite.
have hH := @hausdorff_measure_is_measure R IT m.
have hBR := @hausdorff_measure_borel_regular R IT m.
have hBBorel : @borel_set IT B := @euclidean_submanifold_borel R n m 1 B hB.
have hKBorel : @borel_set IT (smooth_compact_carrier K).
  apply: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) _).2.
  exact: closed_borel_set
    (compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact K)).
have hKMeas := borel_regular_borel_measurable hH hBR hKBorel.
pose A := B `&` smooth_compact_carrier K.
have hAMeas : measure_measurable H A :=
  measure_measurable_intersection hH
    (borel_regular_borel_measurable hH hBR hBBorel) hKMeas.
have hRectA : @is_measure_m_rectifiable R IT H m A.
  split; last exact: hFinite.
  split; first exact: hH.
  exists B; split; first exact: submanifold_countably_rectifiable (leqnn 1) hB.
  apply: (measure_null_subset hH _ (measure_empty hH))=> x [[hBX _] hNot].
  exact: False_ind _ (hNot hBX).
have [g [hOn [hOff [hGMeas hUnit]]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B zeta hB hZeta.
pose xi := fun x => if pselect (smooth_compact_carrier K x) then g x else 0.
have hXiOn b : smooth_compact_carrier K (set_val b) -> xi (set_val b) = zeta b.
  move=> hK; rewrite /xi; case: pselect=> [hInside|hOutside]; first exact: hOn b.
  exact: False_ind _ (hOutside hK).
have hXiOff x : ~A x -> xi x = 0.
  move=> hNot; rewrite /xi; case: pselect=> hK; last reflexivity.
  apply: hOff=> hBX; exact: hNot (conj hBX hK).
have hLocus : current_rectifiable_field_locus xi = A.
  apply/seteqP; split=> x hX.
  - apply: contrapT=> hNot.
    change (is_true (xi x != 0)) in hX.
    exact: (negP hX) (introT eqP (hXiOff x hNot)).
  - pose b : BT := exist _ x (mem_set hX.1).
    change (is_true (xi (set_val b) != 0)).
    rewrite (hXiOn b hX.2).
    exact: submanifold_orienting_value_nonzero hZeta b.
have hXiMeas := @measurable_total_cutoff R X (real_norm_metric_space hVN)
  H hH (smooth_compact_carrier K) (fun x => (g x : real_norm_metric_space hVN))
  0 hKMeas hGMeas.
have hNorm : (fun x => VN (xi x)) = @CharacteristicFunction.value R X A.
  apply: funext=> x; case: (pselect (A x))=> hX.
  - pose b : BT := exist _ x (mem_set hX.1).
    rewrite (characteristic_on_set (@CharacteristicFunction.laws R X A) hX).
    rewrite (hXiOn b hX.2) -(hOn b); exact: hUnit b.
  - rewrite (hXiOff x hX) (real_seminorm_zero hVN.1).
    symmetry; exact (@characteristic_off_set R X A
      (@CharacteristicFunction.value R X A) (@CharacteristicFunction.laws R X A) x hX).
have hFiniteNumber : H A \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hH A)); exact: hFinite.
pose c := fine (H A).
have hIntegral : is_measure_integral H (real_total_integrand (fun x => VN (xi x))) c%:E.
  rewrite hNorm /c (fineK hFiniteNumber).
  exact (@measure_characteristic_integral R X H hH A
    (@CharacteristicFunction.value R X A) (@CharacteristicFunction.laws R X A) hAMeas).
have hTangent := @submanifold_subset_approximate_tangent_almost R n m 1 B A
  (leqnn 1) hB (fun x hx => hx.1) hRectA hAMeas.
have hField : @is_current_rectifiable_field R h2 n m U K xi.
  constructor.
  - exact: hXiMeas.
  - by exists c.
  - move=> x hK.
    exact (@hXiOff x (fun hAX : A x => hK hAX.2)).
  - by rewrite hLocus.
  - rewrite hLocus.
    apply: (measure_null_subset hH _ hTangent)=> x [hAX hNot].
    split; first exact: hAX.
    move=> hTan; apply: hNot.
    pose b : BT := exist _ x (mem_set hAX.1).
    have hValue : xi x = zeta b := hXiOn b hAX.2.
    split.
    + change (simple (xi x)); rewrite hValue.
      exact (submanifold_orienting_simple hZeta b).
    + exact (eq_trans (eq_trans hTan (submanifold_orienting_tangent hZeta b))
        (congr1 (fun w : V => [set v | FedererSimple.T w v]) (esym hValue))).
have hInteger : measure_almost_everywhere_on H (current_rectifiable_field_locus xi)
    [set x | exists q : nat, exterior_norm (euclidean_two_nonzero R)
      (@euclidean_inner_productP R n) (xi x) = q%:R].
  apply: (measure_null_subset hH _ (measure_empty hH))=> x [hX hNot].
  apply: hNot; exists 1%N.
  have hAX : A x by rewrite -hLocus.
  pose b : BT := exist _ x (mem_set hAX.1).
  have hValue : xi x = zeta b := hXiOn b hAX.2.
  rewrite hValue.
  have hProof : h2 = euclidean_two_nonzero R := Prop_irrelevance _ _.
  rewrite -hProof; exact: submanifold_orienting_unit hZeta b.
exists xi; split; first exact: hField.
split; first exact: hXiOn.
by split.
Qed.
End OrientationCompactField.
