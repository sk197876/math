(** Federer (1969), 4.2.25(g), p. 423. In dimension zero an integral
    top current is an integer multiple of the only point current.
    Indecomposability reduces the coefficient to zero or a unit
    sign. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal finmap ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates AlternatingForms AlternatingZero CurrentSpaces
  CurrentDirac CurrentEvaluation
  CurrentPointEvaluation CurrentTestValueLaws CurrentMassSealed CurrentMassBasic
  NormalCurrentsUP
  CurrentFiniteMassHomogeneity DiracCurrentBounds SmoothCompactSet
  IntegralCurrentClassesUP IntegralCurrentInclusions RectifiableZeroPolyhedral
  FiniteIntegerPointActionUP IntegralPolyhedralZeroPointAction
  IntegralPolyhedralZeroLipschitzImage VitaliNonmeasurableSet TopologicalGroupUP
  EuclideanLebesgueDimensions MeasureUP MeasureSplit
  OpenEuclideanCharacteristicCurrent CurrentOpenRestrictionIdentity
  UnsignedZeroChartPositive CharacteristicFunctionUP
  CharacteristicFunctionSealed
  IndecomposableCurrentStatement IndecomposableTopSign.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IndecomposableZeroTop.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X := (R_n R 0).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 0)).
Local Notation hFull := (fun (x : X) (_ : True) =>
  norm_full_domain_interior NX x).
Local Notation C := (@current_space R h2 0 setT hFull 0).
Local Notation cv := (@current_value R h2 0 setT hFull 0).
Local Notation tv := (@current_test_value R h2 0 setT hFull 0).
Local Notation delta := (@dirac_current R h2 0 setT hFull 0).
Local Notation intg := (@is_integral_current R h2 0 setT hFull 0).
Local Notation indecomp := (@is_indecomposable_current R h2 0 0).
Local Notation pointmass := (@CurrentMass.value R h2 0 0 setT hFull).
Local Notation Leb := (@euclidean_lebesgue_measure R 0).
Local Notation char A hA :=
  (@open_euclidean_characteristic_current R h2 0 setT hFull A hA).

(** Source for [indecomposable_zero_top_density]: the dimension-zero
    case of Federer 4.2.25(g), p. 423, uses the integer point action
    of 4.1.24, p. 381. A scalar test taking one at the only point
    determines the integer coefficient. *)
Local Lemma indecomposable_zero_top_density (T : C) : intg T ->
  exists r : R, @real_integers R r /\ T = r *: delta.
Proof.
move=> [K hI].
have hRect := integral_current_is_rectifiable_supported hI.
have hPoly := (@rectifiable_zero_polyhedral_iff R h2 0 setT hFull K T).1 hRect.
have [H [_ hAction]] := @integral_polyhedral_zero_finite_integer_point_action
  R h2 0 setT hFull K T hPoly.
have [gamma hGamma] := @dirac_current_unit_test R h2 0 setT hFull 0 I.
have hOne : zero_form_value (tv gamma 0) = 1.
  by move: hGamma; rewrite dirac_current_evaluation.
exists (cv T gamma); split.
  apply: (finite_integer_point_action_integrality (phi:=gamma) hAction).
  move=> x _; rewrite (@coordinate_zero R x) hOne.
  by exists 1%Z; rewrite mulr1z.
apply: (@current_values_extensional R h2 0 0 setT hFull) => phi.
pose c := zero_form_value (tv phi 0).
have e := finite_integer_point_action_locality (phi:=phi)
  (psi:=c *: gamma) hAction.
rewrite e; last first.
  move=> x _; rewrite (@coordinate_zero R x) current_test_scale_value.
  rewrite /zero_form_value form_scaleE.
  move: hOne; rewrite /zero_form_value => ->.
  change (c = c * 1); by rewrite mulr1.
have hEval : cv T (c *: gamma) = c * cv T gamma.
  change ((hom_as_linear (cv T)) (c *: gamma) =
    c * (hom_as_linear (cv T)) gamma).
  by rewrite linearZ.
rewrite hEval current_value_scale dirac_current_evaluation.
exact: mulrC.
Qed.

(** Source for [indecomposable_zero_unit_point]: the single unit point
    is an integral current by the polyhedral inclusion of 4.1.24,
    p. 381. Its evaluation is nonzero and its mass is finite. *)
Local Lemma indecomposable_zero_unit_point :
  [ /\ intg delta, delta <> 0 & (pointmass delta < +oo)%E].
Proof.
split.
- pose K := @smooth_compact_singleton R X NX hNX setT 0 I.
  exists K; apply: integral_polyhedral_current_integral_supported.
  exact: (@integral_polyhedral_dirac_in_index R h2 0 setT hFull K 0 erefl).
- have [gamma hGamma] := @dirac_current_unit_test R h2 0 setT hFull 0 I.
  pose ev := @current_point_evaluation R h2 0 0 setT hFull gamma.
  change (ev delta = 1) in hGamma.
  move=> e; rewrite e linear0 in hGamma.
  by move: (@oner_neq0 R); rewrite -hGamma eqxx.
- exact: (@dirac_current_finite_mass R h2 0 setT hFull 0 I).2.
Qed.

(** Source for [indecomposable_zero_top_positive]: the point current
    is a nonzero integral part of every positive integer multiple
    of it, in the sense of 4.2.25, p. 420. By indecomposability the
    multiple is then one. *)
Local Lemma indecomposable_zero_top_positive (r : R) :
  @real_integers R r -> 0 <= r -> indecomp (r *: delta) -> r = 0 \/ r = 1.
Proof.
move=> hInt h0 hInd.
case: (eqVneq r 0) => [-> | hNZ]; first by left.
have h1 : 1 <= r.
  rewrite leNgt; apply/negP=> hlt.
  have hAbs : `|r| < 1 by rewrite ger0_norm.
  by move: hNZ; rewrite (real_integers_small hInt hAbs) eqxx.
have [hD hD0 hFin] := indecomposable_zero_unit_point.
have hScale c := @current_finite_mass_homogeneous R h2 0 0 setT hFull
  delta c hFin.
have [b [_ hB]] := current_finite_mass_value hFin.
have eS : r *: delta - delta = (r - 1) *: delta.
  by rewrite scalerBl scale1r.
have hPos : 0 <= r - 1 by rewrite subr_ge0.
have eN : @current_normal_mass R h2 0 setT hFull 0 (r *: delta) =
    (@current_normal_mass R h2 0 setT hFull 0 delta +
      @current_normal_mass R h2 0 setT hFull 0 (r *: delta - delta))%E.
  change (pointmass (r *: delta) =
    (pointmass delta + pointmass (r *: delta - delta))%E).
  rewrite eS !hScale !hB (ger0_norm h0) (ger0_norm hPos) -!EFinM -EFinD.
  congr (_%:E); ring.
have e := indecomposable_nonzero_part_eq hInd hD hD0 eN.
have [gamma hGamma] := @dirac_current_unit_test R h2 0 setT hFull 0 I.
right; have ev := congr1 (fun P => cv P gamma) e.
by rewrite current_value_scale hGamma mulr1 in ev.
Qed.

(** Source for [indecomposable_zero_top_characteristic]: identify the
    characteristic current on the full zero-dimensional domain with
    the original point current, as used in Federer 4.2.25(g), p. 423. *)
Local Lemma indecomposable_zero_top_characteristic (A : set X)
    (hA : measure_measurable Leb A) :
  char A hA = (@CharacteristicFunction.value R X A 0) *: delta.
Proof.
rewrite /open_euclidean_characteristic_current
  current_open_restriction_identity.
exact: euclidean_zero_characteristic_point.
Qed.

(** Source for [federer_4_2_25_g_zero]: the zero-dimensional case of
    Federer 4.2.25(g), p. 423. The fixed orientation of E^0 leaves a
    choice of sign. The zero current is represented by the empty set. *)
Theorem federer_4_2_25_g_zero (T : C) : indecomp T ->
  exists (a : R) (A : set X) (hA : measure_measurable Leb A),
    (a = 1 \/ a = -1) /\ T = a *: char A hA.
Proof.
move=> hInd.
have [r [hr e]] := indecomposable_zero_top_density hInd.1.
move: hInd; rewrite e => hInd.
pose hAll := measure_measurable_whole (euclidean_lebesgue_is_measure R 0).
have eAll : char setT hAll = delta.
  rewrite indecomposable_zero_top_characteristic.
  by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X setT)
    (x:=0) I) scale1r.
case: (leP 0 r) => hSign.
  have [-> | ->] := indecomposable_zero_top_positive hr hSign hInd.
  - pose hEmpty := measure_measurable_empty (euclidean_lebesgue_is_measure R 0).
    exists 1, set0, hEmpty; split; first by left.
    rewrite indecomposable_zero_top_characteristic.
    by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X set0)
      (x:=0) (fun h => h)) !scale0r scale1r.
  - by exists 1, setT, hAll; rewrite eAll; split; [left | ].
have hNeg : indecomp ((- r) *: delta).
  rewrite scaleNr; exact: indecomposable_current_opposite hInd.
have hrNeg := TopologicalGroupUP.subgroup_inv (@real_integers_subgroup R) hr.
have hNonneg : 0 <= - r by rewrite oppr_ge0; exact: ltW hSign.
have [hr0 | hr1] := indecomposable_zero_top_positive hrNeg hNonneg hNeg.
  by move: hSign; rewrite -(opprK r) hr0 oppr0 ltxx.
have eNeg : r = -1 by rewrite -(opprK r) hr1.
exists (-1), setT, hAll; split; first by right.
by rewrite eNeg eAll.
Qed.

End IndecomposableZeroTop.
