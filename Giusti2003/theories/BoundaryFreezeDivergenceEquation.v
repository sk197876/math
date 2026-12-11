(** Giusti (2003), section 10.3, equations (10.40) and (10.42).
    Freeze at the value at the centre. Add its difference from the
    original coefficient to the tested divergence load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates EuclideanCoordinateTopology Hom
  HomCompositionDeterminant FiniteNormMetricPolish InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealMetricBackground SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticEnergyComparison EllipticIntegrationByParts EllipticL2 EllipticL2Domination EllipticL2SquaredIntegral EllipticSymbolOperator Bilinear
  TotalScalarMeasurability RealTotalMeasurabilityProjection MeasurableGraphEquivalence PartialNormPower RealPowerNaturalHausdorff RealPower
  ExtendedPositivePower
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableTotalBasic RealNormUP NormMetric
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff
  NormOpenDomainLaws NormDifferentialUP NormRegularity CurrentMapDifferential EllipticTestExtension
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar BorelFunctionUP BorelFunctionBasic
  MeasureIntegralAlmostEquality LatticeL1ApproximationLaws.
From Giusti2003 Require Import BoundaryCoefficientMeasurability DirichletFieldMeasurability BoundaryEnergyPassage.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundarySupportedCoefficientPair BoundarySmoothTestMoments BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryDirichletZeroExtension
  BoundaryInhomogeneousGradientEstimates BoundaryTraceDifferenceMoment.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFreezeDivergenceEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Form := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation G := (inner_norm_real_norm hH).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation E := (inner_metric_space hX).
Local Notation T := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation a := (@elliptic_form_value R H).
Local Notation op := (symmetric_operator_norm G.1 (fun z : R^o => Num.norm z)).

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NY := (inner_norm hY).
Local Notation YT := (inner_metric_space hY).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f v := (is_measure_integral (mu W) (real_total_integrand f) v%:E).
Local Notation M W f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation sq f := (fun x => (N (f x))^+2).
Local Notation MH W f v := (M W f /\ I W (sq f) v).
Local Notation D f := (@current_map_differential R m k setT f).
Variables (A : X -> Form) (A0 : Form).
Hypothesis hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)).
Local Notation delta := (fun x => A0-A x).
Local Notation flux F := (fun x => @giusti_10_42_divergence_flux R m k (delta x) (F x)).
Local Notation load f g phi := (fun x => dot (f x) (D phi x)+dotY (g x) (phi x)).
Local Notation pair A F phi := (fun x => a (A x) (F x) (D phi x)).

Lemma giusti_10_42_frozen_difference_borel p q :
  is_borel_function (fun x : E => (a (delta x) p q : RT)).
Proof.
have hC : continuous (fun p0 : RT => (a A0 p q-p0 : RT)).
  change (continuous (fun p0 : R^o => (a A0 p q-p0 : R^o))).
  move=> z0; apply: cvgB; [exact: cvg_cst | exact: cvg_id].
have h := borel_function_composition (hB p q) (continuous_borel_function hC).
have e0 : (fun x : E => (a (delta x) p q : RT)) =
    fun x => (a A0 p q-a (A x) p q : RT).
  by apply: funext=> x; rewrite elliptic_form_value_sub.
by rewrite e0.
Qed.

Theorem giusti_10_42_frozen_divergence_equation r omega (F f : X -> H) (g : X -> Y) b :
  0 < r -> 0 <= omega ->
  (forall x, Q r x -> (op (delta x) <= omega%:E)%E) ->
  MH half F b ->
  (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
    I half (pair A F phi) s /\ I half (load f g phi) s) ->
  forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
    I half (pair (fun _ => A0) F phi) s /\ I half (load (fun x => f x+flux F x) g phi) s.
Proof.
move=> hr hOm hOsc [hF hI] hEq phi hPhi.
have hQ := @giusti_10_20_full_cube_half R n r hr.
have hUH : Q r `<=` half by rewrite -hQ=> x [hx _].
have hV := @giusti_8_5_flat_half_space_interior R n.
have hT := @giusti_10_32_test_in_larger_domain R m k (Q r) half hUH hV phi hPhi.
have [_ [b0 [hM0 hB0]]] := @giusti_10_3_smooth_test_quadratic_moments R m k half phi hT.
have hBound x : D phi x <> 0 -> (op (delta x) <= omega%:E)%E.
  move=> hNe; apply: hOsc.
  case: (pselect (Q r x))=> // hOut.
  by exfalso; exact: hNe ((@elliptic_test_restricted_gradient R m k (Q r) phi hPhi).2 x hOut).
have [d0 [hDel _]] := @giusti_10_1_supported_coefficient_pair_integral R m k half delta
  giusti_10_42_frozen_difference_borel F (D phi) omega b b0 hOm hBound hF hM0 hI hB0.
have [s [hs hData]] := hEq phi hPhi.
exists (s+d0); split.
- have h := @real_total_integral_add R E (mu half) (hm half) _ _ _ _ hs hDel.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph elliptic_form_value_sub addrC subrK.
have h := @real_total_integral_add R E (mu half) (hm half) _ _ _ _ hData hDel.
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite !real_total_integrand_graph (bilDl (inner_bilinear hH))
  giusti_10_42_divergence_flux_pairing addrAC.
Qed.
End BoundaryFreezeDivergenceEquation.
