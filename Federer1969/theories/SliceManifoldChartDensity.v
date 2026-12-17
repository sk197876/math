(** Federer (1969), 4.3.13, p. 451: push a compact top-degree
    coordinate density to the manifold and identify its scalar
    coefficient against the chosen orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialEnlarge NormClassOneUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  ExteriorGrading ExteriorMaps ExteriorMapNormContinuity FiniteExteriorPowers ExteriorDeterminant
  ExteriorNorm InnerUnitNormalization
  AlternatingPairing PairingLinear EuclideanTopScalarCoordinate EuclideanCoordinateForms
  CurrentCoefficientNorms CurrentSpaces CurrentDensityAction CompactSummableMultivectors
  CompactSummableMultivectorAmbient CompactSummableMultivectorDensity CurrentLipschitzLebesgueActionDensity
  CurrentFlatLipschitzPushforwardSealed LipschitzUP LipschitzBasic
  EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity EuclideanLinearJacobian EuclideanCartesianLinear
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed CurrentAreaNormalisedImageLaws
  CurrentAreaFibreDensitySealed CurrentAreaFibreDensityMeasurable CurrentAreaFibreDensitySummable
  CurrentAreaFibreSingleSupport CurrentAreaFibreOutsideSupport CurrentLipschitzHausdorffAction
  MapSliceBallForm HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionUP PartialFunctionExtensionSealed SliceManifoldCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldChartDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables D n : nat.
Local Notation X := (R_n R D).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R D)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R D)).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation VX := (exterior_power X n).
Local Notation VY := (exterior_power Y n).
Local Notation M := (@current_vector_mass R h2 D n).
Local Notation hM := (@current_vector_mass_real_norm R h2 D n).
Local Notation H := (@hausdorff_measure R XI n).
Local Notation hH := (@hausdorff_measure_is_measure R XI n).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable P : BT -> real_norm_metric_space hM.
Variable chart : @slice_manifold_chart R h2 D n B P.
Local Notation T := (slice_manifold_chart_neighbourhood chart).
Local Notation V := (slice_manifold_chart_parameter chart).
Local Notation phi := (slice_manifold_chart_forward chart).
Local Notation psi := (slice_manifold_chart_backward chart).
Local Notation Dpsi := (slice_manifold_chart_differential chart).
Local Notation s := (slice_manifold_chart_sign chart).
Local Notation hLip := (slice_manifold_chart_backward_lipschitz chart).
Local Notation Top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation scalar := (@euclidean_top_scalar_coordinate R h2 n).
Variable xi : @compact_summable_multivector_space R h2 n n FullY hFullY.
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n FullY hFullY xi).
Local Notation u := (@CurrentAreaNormalisedImage.value R n D psi raw).
Local Notation eta := (@CurrentAreaFibreDensity.value R h2 Y D n psi u).
Local Notation Q := (@compact_summable_multivector_current R h2 n n FullY hFullY xi).
Local Notation hQ := (@current_lipschitz_lebesgue_action_density_flat R h2 n n FullY hFullY xi).
Local Notation hLocal := (@metric_lipschitz_is_local R YT XT FullY psi hLip).
Local Notation imageQ := (@CurrentFlatLipschitzPushforward.value R h2 n D n FullY FullX
  hFullY hFullX psi (fun _ _ => Logic.I) hLocal Q hQ).
Hypothesis hOff : forall a, ~ V a -> raw a = 0.

(** Source for [slice_manifold_chart_top_pairing]: the coefficient
    of the unit coordinate volume form from Federer 4.3.1, p. 437,
    is the top exterior coordinate of 1.3.4, p. 15, using the dual
    coordinate products in 4.1.6, pp. 351–352. *)
Lemma slice_manifold_chart_top_pairing (a : VY) :
  pairing a (map_slice_volume_form h2 n) = scalar a.
Proof.
have hVolume : pairing Top (map_slice_volume_form h2 n) = 1.
  have h := @euclidean_coordinate_products_dual R h2 n n (Lambda_top n) (Lambda_top n).
  by rewrite eqxx in h.
rewrite {1}(@euclidean_top_scalar_reconstruction R h2 n a) -pairing_leftE linearZ pairing_leftE hVolume.
exact: mulr1.
Qed.

(** Source for [slice_manifold_chart_fibre_value]: the full-fibre
    formula of Federer 4.1.25, p. 383, on the injective chart of
    4.3.13, p. 452. Undefined summands retain their original domain.
    The nonzero contribution uses the normalised differential of
    3.2.25, p. 261. *)
Local Lemma slice_manifold_chart_fibre_value a (ha : V a) v :
  partial_function_graph eta (psi a) v ->
  v = (scalar (raw a) : R) *: euclidean_differential_orientation (Dpsi a).
Proof.
move=> hEta.
have hLocalD := @norm_class_one_differential R Y X NY NX V psi Dpsi
  (slice_manifold_chart_backward_field chart) a ha.
have hDerivative := @norm_differential_enlarge R Y X NY NX V FullY psi a (Dpsi a)
  (fun _ _ => Logic.I) hLocalD.
have hJac := (euclidean_linear_jacobian_top_positive (Dpsi a)).2
  (slice_manifold_chart_differential_injective chart ha).
have hJac0 : euclidean_linear_jacobian n (Dpsi a) != 0 := lt0r_neq0 hJac.
have hCoeff : current_area_normalised_image_coefficient raw a (Dpsi a) =
    (scalar (raw a) : R) *: euclidean_differential_orientation (Dpsi a).
  rewrite /current_area_normalised_image_coefficient {1}(@euclidean_top_scalar_reconstruction R h2 n (raw a)).
  rewrite linearZ exterior_power_map_e_lambda /euclidean_differential_orientation /inner_unit_normalization.
  by rewrite euclidean_linear_jacobian_top_word !scalerA mulrC.
have hTerm : partial_function_graph u a
    ((scalar (raw a) : R) *: euclidean_differential_orientation (Dpsi a)).
  rewrite -hCoeff.
  exact: (@current_area_normalised_image_at_differential R n D psi raw a (Dpsi a) hDerivative hJac0).
have hRest b w : psi b = psi a -> b != a -> partial_function_graph u b w -> w = 0.
  move=> hb hDifferent hValue.
  have hbV : ~ V b.
    move=> hbV.
    have hEqual := congr1 phi hb.
    rewrite (slice_manifold_chart_cancel chart hbV) (slice_manifold_chart_cancel chart ha) in hEqual.
    by rewrite hEqual eqxx in hDifferent.
  have [L [_ [_ hFormula]]] := (@CurrentAreaNormalisedImage.laws R n D psi raw b w).1 hValue.
  by rewrite -hFormula /current_area_normalised_image_coefficient (@hOff b hbV) linear0 scaler0.
exact: (@current_area_fibre_sum_single_support R h2 Y D n psi u (psi a) v a _
  ((@CurrentAreaFibreDensity.laws R h2 Y D n psi u (psi a) v).1 hEta) (erefl _) hTerm hRest).
Qed.

(** Source for [slice_manifold_chart_density]: Federer 4.1.25,
    p. 383, supplies the actual Hausdorff density for one chart in
    4.3.13, pp. 451–452. On that chart its scalar coefficient is the
    signed original top coordinate, and outside its image it vanishes. *)
Theorem slice_manifold_chart_density :
  exists w : X -> VX,
    [/\ @is_current_density_action R h2 D n H w imageQ,
      is_measure_measurable_function H
        (partial_function_total (fun y : XI => (w y : real_norm_metric_space hM))),
      is_measure_summable H (real_total_integrand (fun y => M (w y))) &
      measure_almost_everywhere H [set y |
        (~ (B `&` T) y -> w y = 0) /\
        (forall b : BT, set_val b = y -> T y -> w y = (s * scalar (raw (phi y))) *: P b)]].
Proof.
pose w := @PartialFunctionExtension.value X VX eta 0%R.
have hw := @PartialFunctionExtension.laws X VX eta 0%R.
have hAction := @current_lipschitz_hausdorff_action R h2 n D xi psi hLip w hw.
have hMeas := @current_area_fibre_representative_measurable R h2 n D xi psi hLip w hw.
have hDomain := measurable_function_domain (@current_area_fibre_density_measurable R h2 n D xi psi hLip).
have hSum : is_measure_summable H (real_total_integrand (fun y => M (w y))).
  have [L [hL hBound]] := hLip.
  have [a [ha _]] := @current_area_fibre_representative_norm_integral R h2 n D xi psi hLip w L hw hL hBound.
  by exists a.
have hSquare : s * s = 1.
  by case: (slice_manifold_chart_sign_unit chart)=> ->; rewrite ?mul1r // mulN1r opprK.
exists w; split=> //.
apply: (measure_almost_everywhere_mono hH _ hDomain)=> y [v hv].
have hwv : w y = v := hw y v hv.
split.
- move=> hy; rewrite hwv.
  have hOutside : ~ (psi @` V) y by rewrite (slice_manifold_chart_backward_image chart).
  exact: (@current_area_fibre_outside_support R h2 n D psi raw V y v hOff hOutside
    ((@CurrentAreaFibreDensity.laws R h2 Y D n psi u y v).1 hv)).
- move=> b hby hy.
  have hIn : (psi @` V) y.
    rewrite (slice_manifold_chart_backward_image chart); split=> //.
    by rewrite -hby; exact: set_valP b.
  have [a ha hya] := hIn.
  have hPhi : phi y = a by rewrite -hya (slice_manifold_chart_cancel chart ha).
  have hValue := @slice_manifold_chart_fibre_value a ha v (ltac:(by rewrite hya)).
  have hOrientation := slice_manifold_chart_orientation chart ha b (etrans hby (esym hya)).
  rewrite hwv hValue hPhi hOrientation.
  rewrite (scalerA (s * scalar (raw a)) s).
  by rewrite mulrAC hSquare mul1r.
Qed.
End SliceManifoldChartDensity.
