(** Federer (1969), 4.1.31(2), p. 390:
    two full Hausdorff densities of one
    finite local current have equal scalar
    mass on their common finite rectifiable
    carrier. The carrier is an auxiliary
    local construction; no finiteness of an
    original manifold component is required. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingPairing CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentMassSealed CurrentRectifiableSourceUP CurrentOpenTotalDensityArithmetic
  CurrentTotalDensityCarrierAction CurrentCarriedLoneTraceRepresentation
  CurrentRepresentedNormDensityUniqueness MeasurableRectifiableCarrierRadon
  EuclideanRadonNormPresentation HausdorffMeasure HausdorffClosedCoverAgreement
  RectifiableSetUP RadonMeasureUP RadonBorelRegularity MeasureUP MeasureBasic
  MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  OpenSubspaceMeasure PartialFunctionUP PartialFunctionBasic PartialFunctionSourcePostcomposition
  MeasureLpMembershipUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteCarrierNormUniqueness.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable A : set X.
Hypothesis hA : measure_measurable H A.
Hypothesis hRect : @is_measure_m_rectifiable R IT H m A.
Hypothesis hAU : A `<=` U.
Variables g h : X->V.
Variable T : @current_space R h2 n U hU m.

(** Source for [current_finite_carrier_norm_almost_unique]:
    exact original variation identifies the two
    scalar mass densities on an auxiliary
    finite local carrier, supporting the integer
    coefficient postscript of 4.1.31(2), p. 390.
    The original all-test actions are the
    only current-representation inputs. *)
Theorem current_finite_carrier_norm_almost_unique :
  is_measure_lp_function H 1%R
    (partial_function_total (fun x=>(g x:real_norm_metric_space hVN))) ->
  is_measure_lp_function H 1%R
    (partial_function_total (fun x=>(h x:real_norm_metric_space hVN))) ->
  measure_almost_everywhere H [set x|~A x->g x=0] ->
  measure_almost_everywhere H [set x|~A x->h x=0] ->
  @is_current_rectifiable_source R h2 n m U hU g T ->
  @is_current_rectifiable_source R h2 n m U hU h T ->
  (@CurrentMass.value R h2 n m U hU T< +oo)%E ->
  measure_almost_everywhere_on H A [set x|VN (g x)=VN (h x)].
Proof.
move=> hGLp hHLp hGOff hHOff hGAction hHAction hMass.
have hH := @hausdorff_measure_is_measure R IT m.
pose gamma := measure_restrict H A.
have hGamma : is_measure gamma := measure_restrict_is_measure hH A.
have hRadon := @measurable_rectifiable_carrier_radon R n m A hA hRect.
have hNormRadon := @euclidean_radon_norm_presentation R n gamma hGamma hRadon.
have hRegular := @radon_borel_regular R XT gamma hGamma hNormRadon.
have hFinite : (gamma setT< +oo)%E.
  by rewrite /gamma /measure_restrict setIT; exact: hRect.2.
have hCarried : gamma (~` U)=0%E.
  exact (@measure_restrict_outside_null R _ _ hH A (~` U)
    (fun x hOutside hInside => hOutside (@hAU x hInside))).
have [hGRestricted hGIntegral] := @current_total_density_carrier_action
  R h2 n m H hH A hA g U hU T hGLp hGOff hGAction.
have [hHRestricted hHIntegral] := @current_total_density_carrier_action
  R h2 n m H hH A hA h U hU T hHLp hHOff hHAction.
have hGTotal phi : is_measure_integral gamma
    (real_total_integrand (fun x=>pairing (g x)
      (@current_test_value R h2 n U hU m phi x)))
    (@current_value R h2 n U hU m T phi)%:E.
  apply: (measure_integral_graph_equivalent _ (hGIntegral phi))=>x a.
  rewrite partial_function_source_postcompose_graph real_total_integrand_graph.
  split; first by move=>[v [<- hValue]].
  move=>hValue;exists (g x);by split.
have hHTotal phi : is_measure_integral gamma
    (real_total_integrand (fun x=>pairing (h x)
      (@current_test_value R h2 n U hU m phi x)))
    (@current_value R h2 n U hU m T phi)%:E.
  apply: (measure_integral_graph_equivalent _ (hHIntegral phi))=>x a.
  rewrite partial_function_source_postcompose_graph real_total_integrand_graph.
  split; first by move=>[v [<- hValue]].
  move=>hValue;exists (h x);by split.
have hRepG := @current_carried_lone_trace_representation R h2 n m U hU
  gamma hGamma hRegular hFinite hCarried g hGRestricted T hGTotal.
have hRepH := @current_carried_lone_trace_representation R h2 n m U hU
  gamma hGamma hRegular hFinite hCarried h hHRestricted T hHTotal.
have hAlmost := @current_represented_norm_density_almost_unique R h2 n m U hU
  (@open_subspace_measure R XT U gamma)
  (fun x:current_domain R n U=>g (set_val x))
  (fun x:current_domain R n U=>h (set_val x)) T hRepG hRepH hMass.
change (H (A `&` (set_val @` (~` [set x:current_domain R n U|
  VN (g (set_val x))=VN (h (set_val x))])))=0%E) in hAlmost.
apply: (measure_null_subset hH _ hAlmost)=>x [hAx hNot].
split; first exact: hAx.
pose u : current_domain R n U := exist _ x (mem_set (@hAU x hAx)).
exists u; last reflexivity.
exact: hNot.
Qed.
End FiniteCarrierNormUniqueness.
