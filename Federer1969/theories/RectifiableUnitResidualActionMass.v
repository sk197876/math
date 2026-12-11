(** Federer (1969), 4.1.28, p. 386. Compute the residual directly
    from the two original test actions, so the mass identity applies
    to the actual difference of the signed chart pushforwards. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps
  ExteriorGrading ExteriorNorm AssociatedSubspace CurrentCoefficientNorms CurrentDomain
  CurrentSpaces CurrentMassSealed CurrentSimpleVectorEuclideanNorm
  CurrentOpenTotalDensityArithmetic CurrentTotalDensityCarrierAction CurrentCarriedLoneTraceMass
  RectifiableCarrierPartialDensityVariation MeasurableRectifiableCarrierRadon
  EuclideanRadonNormPresentation MeasureUP MeasureSplit MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasureRestrictionSupport RectifiableSetUP HausdorffMeasure
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureFiniteClosure
  VectorLoneCharacteristicPiece MeasureLpMembershipUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionUP PartialFunctionSourcePostcomposition MeasureIntegralUP
  MeasureCharacteristicIntegral MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  SummableRealFunctionUP RadonBorelRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnitResidual.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation act := (@current_open_total_density_action R h2 n m U hU H).
Local Notation Cur := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variables (B E : set X) (xi : X -> V).
Hypothesis hB : measure_measurable H B.
Hypothesis hRect : @is_measure_m_rectifiable R IT H m B.
Hypothesis hBU : B `<=` U.
Hypothesis hLp : is_measure_lp_function H 1%R
  (partial_function_total (fun x => (xi x : real_norm_metric_space hVN))).
Hypothesis hOff : forall x, ~ B x -> xi x = 0.
Hypothesis hUnit : measure_almost_everywhere_on H B
  [set x | simple (xi x) /\ EN (xi x) = 1].
Hypothesis hE : measure_measurable H E.
Local Notation chi A := (@CharacteristicFunction.value R X A).

(** Source for [rectifiable_unit_residual_action_mass]: if Q has
    precisely the clipped Hausdorff action on the chart image E,
    the current T − Q has mass H^m(B ∖ E), as asserted in
    4.1.28, p. 386. The argument allows any measurable E. *)
Theorem rectifiable_unit_residual_action_mass (T Q : Cur) :
  act xi T -> act (fun x => chi E x *: xi x) Q ->
  M (T - Q) = H (B `\` E).
Proof.
move=> hT hQ.
have hH := @hausdorff_measure_is_measure R IT m.
pose S := B `\` E.
pose w := fun x => chi S x *: xi x.
have hSM := measure_measurable_difference hH hB hE.
have hSB : S `<=` B by move=> x [hx _].
have hOffS x : ~ S x -> w x = 0.
  move=> hx; by rewrite /w (characteristic_off_set (@CharacteristicFunction.laws R X S) hx) scale0r.
have hFull : (fun x => xi x - chi E x *: xi x) = w.
  apply: funext => x; rewrite /w; case: (pselect (E x)) => hx.
  - have hs : ~ S x by move=> [_ hn]; exact: hn hx.
    by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X E) hx)
      (characteristic_off_set (@CharacteristicFunction.laws R X S) hs) scale1r subrr scale0r.
  - rewrite (characteristic_off_set (@CharacteristicFunction.laws R X E) hx) scale0r subr0.
    case: (pselect (B x)) => hb.
    + by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X S) (conj hb hx)) scale1r.
    + by rewrite (@hOff x hb) scaler0.
have hDifference := @current_open_total_density_difference R h2 n m U hU H hH
  xi (fun x => chi E x *: xi x) T Q hT hQ.
rewrite hFull in hDifference.
have hWLp := @vector_lone_characteristic_piece R X V VN hVN H hH
  S (chi S) xi (@CharacteristicFunction.laws R X S) hSM hLp.
have hAway : measure_almost_everywhere H [set x | ~ S x -> w x = 0].
  apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_true hH)).
  by move=> x _; exact: hOffS x.
have [hRestricted hAction] := @current_total_density_carrier_action R h2 n m H hH
  S hSM w U hU (T - Q) hWLp hAway hDifference.
have hSRect : @is_measure_m_rectifiable R IT H m S.
  split; last exact: le_lt_trans (@measure_mono R X H hH S B hSB) hRect.2.
  have [hMeasure [W [hW hBW]]] := hRect.1.
  split; first exact: hMeasure.
  exists W; split; first exact: hW.
  apply: (measure_null_subset hH _ hBW) => x [hx hn]; by split; first exact: hSB x hx.
have hSU : S `<=` U := fun x hx => @hBU x (@hSB x hx).
pose gamma := measure_restrict H S.
have hG := measure_restrict_is_measure hH S.
have hFinite : (gamma setT < +oo)%E by rewrite /gamma /measure_restrict setIT; exact: hSRect.2.
have hRegular := @radon_borel_regular R (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) gamma hG (@euclidean_radon_norm_presentation R n gamma hG
  (@measurable_rectifiable_carrier_radon R n m S hSM hSRect)).
have hCarried : gamma (~` U) = 0%E.
  exact (@measure_restrict_outside_null R _ _ hH S (~` U)
    (fun x hOutside hInside => hOutside (@hSU x hInside))).
have [g [hGExt [hGLp [_ [hRep _]]]]] :=
  @rectifiable_carrier_partial_density_variation R h2 n m U hU S hSM hSRect hSU
    (partial_function_total (fun x => (w x : real_norm_metric_space hVN)))
    (T - Q) hRestricted hAction.
have hMass := @current_carried_lone_trace_mass R h2 n m U hU gamma hG hRegular
  hFinite hCarried g hGLp (T - Q) hRep.
have hUnitS : measure_almost_everywhere gamma [set x | simple (xi x) /\ EN (xi x) = 1].
  apply: (measure_null_subset hH _ hUnit) => x [hx hn]; by split; first exact: hSB x hx.
have hInside : measure_almost_everywhere gamma S := @measure_restrict_outside_null R X H hH S (~` S) (fun x hx => hx).
have hEqual : measure_almost_equal gamma (real_total_integrand (fun x => VN (g x)))
    (real_total_integrand (fun _ : X => (1:R))).
  apply: (measure_almost_everywhere_mono hG _ (measure_almost_everywhere_and hG hInside hUnitS))
    => x [hx [hs hu]].
  have hg : g x = w x := hGExt x (w x) (erefl (w x)).
  exists (1:R)%:E; split; rewrite real_total_integrand_graph //.
  by rewrite hg /w (characteristic_on_set (@CharacteristicFunction.laws R X S) hx)
    scale1r (@current_simple_vector_euclidean_norm R h2 n m (xi x) (fun _ => hs))
    (bool_irrelevance h2 (euclidean_two_nonzero R)) hu.
have hOne : is_characteristic_function (setT : set X) (fun _ => (1:R)).
  constructor; first by [].
  by move=> x hn; case: (hn Logic.I).
have hOneInt := @measure_characteristic_integral R X gamma hG setT
  (fun _ => (1:R)) hOne (measure_measurable_whole hG).
have he := measure_integral_unique (measure_integral_almost_equal hG hMass hEqual) hOneInt.
by rewrite /gamma /measure_restrict setIT in he.
Qed.
End UnitResidual.
