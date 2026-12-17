(** Federer (1969), 4.5.15, p. 511. The regularisation
    of the preceding Sobolev estimate retains the compact
    support and bounds the derivative power integral by
    that of the weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormClassOneUP NormClassZeroTopology GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerNorm InnerMetric FiniteCoordinates ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  CurrentSpaces CurrentCoefficientNorms CurrentBoundary CurrentOpenDensityActionUP
  CurrentDualNorm RealFunctionalNormUP SmoothCompactSet
  EuclideanLebesgueDimensions EuclideanNormClosedBalls EuclideanClosedSupportTubeNorm
  ProjectedThickeningBounds MetricClosedBalls
  EuclideanDistributionMeasureContext EuclideanRadonNormPresentation EuclideanLebesgueCompactInner
  SmoothingDilationSealed SmoothingDilationNonzeroRadius
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralComparison MeasureIntegralUniqueness MeasureIntegralAbsolute MeasureAbsoluteSummability
  MeasureNonnegativeLowerIntegral
  PartialAbsolutePartsGraph PartialExtendedOrderLoci RealTotalCharacteristicBounds
  RealPower MeasureIntegralGraphEquivalence MeasurableFunctionUP MeasurableGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic LatticeL1ApproximationLaws
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialNormPower MeasurableNormPower ContinuousDerivativeMeasurable RadonBorelRegularity
  CountablyMeasurableProduct ProductMeasure
  NormalTopCoefficient SubgraphCurrentStatement SubgraphSmoothingEvenKernel
  SubgraphSmoothingFunction SubgraphSmoothingSequence SubgraphSmoothingVolumeLimit
  SubgraphMorreyRegularizationBoundary SubgraphMorreyRegularizationKernel
  SubgraphMorreyRegularizationScalarKernel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyRegularization.
Variables (R : realType) (h2 : (1+1:R)!=0) (j : nat).
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space ip).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hB := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n Full hB n).
Local Notation bd := (@current_boundary R h2 n j Full hB).
Local Notation V := (exterior_power X j).
Local Notation A := (A_m X R^o j).
Local Notation VN := (@current_vector_mass R h2 n j).
Local Notation AN := (@current_form_comass R h2 n j).
Local Notation res := (@subgraph_current_restriction R h2 n).
Local Notation Te := (@subgraph_smoothed_current R h2 n).
Local Notation phi := (@subgraph_smoothing_even_kernel R n).
Local Notation hPhi := (@subgraph_smoothing_even_kernel_laws R n).
Local Notation family := (@SmoothingDilation.value R n phi).
Local Notation hDilation := (@SmoothingDilation.laws R n phi).
Local Notation partials L := ([ffun i => L (@coordinate_basis R n i)] : X).

(** Source for [subgraph_morrey_regularized_norm_bound]:
    the triangle inequality for the integral of a
    multivector, Federer 2.4.12, p. 88, with the
    mass/comass duality of 4.1.7, p. 357. The
    comparison uses the exact kernel test action
    from 4.1.2, p. 347. *)
Local Lemma subgraph_morrey_regularized_norm_bound (w : X -> V) (b : V) (k : X -> R) (u : R) :
  (forall y, 0 <= k y) ->
  is_measure_integral Leb (real_total_integrand (fun y => k y*VN (w y))) u%:E ->
  (forall theta : A, is_measure_integral Leb
    (real_total_integrand (fun y => k y*pairing (w y) theta)) (pairing b theta)%:E) ->
  VN b <= u.
Proof.
move=> hk hU hAction.
have hPos := @real_total_nonnegative_almost R XI Leb hm _
  (fun y => mulr_ge0 (hk y) (real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n j).1 (w y))).
have hu := @measure_lower_integral_nonnegative R XI Leb hm _ hPos.
have eU := measure_lower_integral_unique (measure_lower_integral_specification Leb _) hU.2.2.
rewrite eU lee_fin in hu.
apply: (real_functional_norm_least (@current_mass_pairing_norm R h2 n j b) hu)=> theta.
rewrite pairing_rightE.
have [s [hS hNorm]] := @measure_integral_absolute_bound R XI Leb hm _ _ (hAction theta).
have hS' := @real_total_integral_scale R XI Leb hm (fun y => k y*VN (w y)) u (AN theta) hU.
have hBound : (s <= (AN theta * u)%:E)%E.
  apply: (@measure_integral_monotone R XI Leb hm _ _ _ _ hS hS').
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> y _.
  exists (`|k y*pairing (w y) theta|)%:E,(AN theta*(k y*VN (w y)))%:E.
  split.
    exists (k y*pairing (w y) theta)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin normrM (ger0_norm (hk y)) mulrCA [AN theta*VN (w y)]mulrC.
  apply: (ler_wpM2l (hk y)).
  have h := real_functional_norm_bound (@current_mass_pairing_norm R h2 n j (w y)) theta.
  by rewrite pairing_rightE in h.
rewrite mulrC -lee_fin -abse_EFin.
exact: (le_trans hNorm hBound).
Qed.

(** Source for [subgraph_morrey_compact_regularization]:
    the regularisation step in Federer 4.5.15,
    pp. 510–511. Compactness follows from the kernel
    support of 4.1.2, p. 346. The derivative estimate
    uses boundary commutation in 4.1.18, p. 375,
    Hölder in 2.4.14, p. 88, and Fubini in 2.6.2(4),
    pp. 115–117. The f and boundary coefficients have
    the original weak current actions. *)
Theorem subgraph_morrey_compact_regularization
    (K : smooth_compact_set hN Full) (T : C) (f : X -> R) (w : X -> V) (p D : R) :
  1 <= p ->
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  res T f ->
  @is_open_current_density_action R h2 n j Full hB Leb w (bd T) ->
  is_measure_summable Leb (real_total_integrand (fun x => VN (w x))) ->
  is_measure_integral Leb (real_total_integrand (fun x => real_power (VN (w x)) p)) D%:E ->
  exists K' : smooth_compact_set hN Full,
    forall e : R, 0 < e -> e <= 1 ->
    exists (u : X -> R) (L : X -> Hom X R^o) (J : R),
      norm_class_all_orders hN hS Full u /\
      is_norm_class_one_field N (fun t : R^o => `|t|) Full u L /\
      (forall x, ~ smooth_compact_carrier K' x -> u x = 0) /\
      res (Te T e) u /\
      is_measure_integral Leb (real_total_integrand (fun x => real_power (N (partials (L x))) p)) J%:E /\
      0 <= J <= D.
Proof.
move=> hp hKoff hT hBdry hW hD.
pose a x := VN (w x).
have ha x : 0 <= a x := real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n j).1 (w x).
have hKc : @compact XI (smooth_compact_carrier K) :=
  (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R n) ip _).2
    (smooth_compact_is_compact K).
have [r [hr hRad]] := @euclidean_compact_inner_norm_bound R n _ hKc.
pose K' := @Build_smooth_compact_set R X N hN Full
  (@metric_closed_ball R XT 0 (r+1)) (fun _ _ => Logic.I)
  (@euclidean_norm_closed_ball_compact R n 0 (r+1)).
exists K'=> e he hr1.
pose k := family e.
have [u [L [b [hSmooth [hDiff [hRes [hU [hKernel [hBc hMass]]]]]]]]] :=
  @subgraph_morrey_regularized_boundary R h2 j e he T f w hT hBdry.
have hSupport x : ~ smooth_compact_carrier K' x -> u x = 0.
  move=> hx.
  have hX : r+1<N x.
    case: (leP (N x) (r+1))=> // hLe.
    exfalso; apply: hx.
    by rewrite /K' /= euclidean_norm_closed_ballE /= subr0.
  have eF : (fun y => k (x-y)*f y) = (fun _ : X => 0).
    apply: funext=> y; case: (pselect (smooth_compact_carrier K y))=> hy.
    - have hTri := real_seminorm_triangle hN.1 (x-y) y.
      rewrite subrK in hTri.
      have hR := hRad y hy.
      have hNex : e < N (x-y) by lra.
      by rewrite /k (@smoothing_dilation_zero_beyond_radius R n phi family hPhi hDilation e he _ hNex) mul0r.
    - by rewrite (@hKoff y hy) mulr0.
  have h := hU x.
  change (is_measure_integral Leb (real_total_integrand (fun y => k (x-y) * f y)) (u x)%:E) in h.
  rewrite eF in h.
  exact: (EFin_inj (measure_integral_unique h (real_total_zero_integral hm))).
have [Q [_ hQ]] := @subgraph_morrey_regularization_kernel_bound R n e he.
have hCount := @product_whole_countably_measurable R XT XT Leb Leb hm hm
  (@euclidean_lebesgue_countably_measurable R n) (@euclidean_lebesgue_countably_measurable R n).
have hJoint := @subgraph_morrey_regularization_joint_measurable R n e he _ hD.1.
have [U [V' [hRows hGlobal]]] := @subgraph_morrey_scalar_kernel_contracts R XT Leb hm
  (fun xy => k (xy.1-xy.2)) Q p D a hp (fun xy => hQ _) ha
  (@subgraph_morrey_regularization_kernel_row R n e he)
  (@subgraph_morrey_regularization_kernel_column R n e he) hW hD hCount hJoint.
have hLe x : real_power (VN (b x)) p <= V' x.
  have hM := @subgraph_morrey_regularized_norm_bound w (b x) (fun y => k (x-y)) (U x)
    (fun y => (andP (hQ _)).1) (hRows x).1 (hKernel x).
  have hp0 : 0 < p := lt_le_trans ltr01 hp.
  exact: (le_trans (real_power_monotone
    (real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n j).1 (b x))
    hM hp0) (hRows x).2.2).
have hG : is_measure_measurable_function Leb
    (real_total_integrand (fun x => real_power (N (partials (L x))) p)).
  pose hVN := @current_vector_mass_real_norm R h2 n j.
  pose W := real_norm_metric_space hVN.
  have hBCont : continuous (fun x : XT => (b x : W)).
    move=> x; exact: (@norm_class_zero_continuous_at R X V N VN hN hVN Full b x hBc Logic.I).
  have hLebRad := euclidean_radon_norm_presentation hm (@euclidean_lebesgue_radon R n).
  have hBM := @continuous_map_measure_measurable R XT W Leb b hm
    (@radon_borel_regular R XT Leb hm hLebRad) hBCont.
  have hPow := @measurable_norm_positive_power R XT V VN hVN Leb hm p
    (partial_function_total b) (lt_le_trans ltr01 hp) hBM.
  apply: (@measurable_function_graph_equivalent R XT (extended_real_line R) Leb _ _ _ hPow)=> x z.
  rewrite real_total_integrand_graph -hMass.
  split.
  - move=> [y [hy hz]]; have eY : b x = y := hy.
    by rewrite -eY in hz.
  - by move=> hz; exists (b x).
pose F x := real_power (N (partials (L x))) p.
have hDom : measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand F)) (real_total_integrand V')).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  exists (F x)%:E,(V' x)%:E; split.
    exists (F x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin (ger0_norm (real_power_nonnegative _ _)).
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin /F -hMass; exact: hLe x.
have [J hJ] := (@measure_dominated_summable R XT Leb hm _ _ hG
  (ex_intro _ D hGlobal) hDom).1.
have hJ0 := @measure_lower_integral_nonnegative R XT Leb hm _
  (@real_total_nonnegative_almost R XT Leb hm F (fun x => real_power_nonnegative _ _)).
have eJ := measure_lower_integral_unique (measure_lower_integral_specification Leb _) hJ.2.2.
rewrite eJ lee_fin in hJ0.
have hJD : J <= D.
  rewrite -lee_fin.
  apply: (@measure_integral_monotone R XT Leb hm _ _ _ _ hJ hGlobal).
  apply: (@measure_almost_everywhere_mono R XT Leb hm _ _ _
    (measure_almost_everywhere_true hm))=> x _.
  exists (F x)%:E,(V' x)%:E; split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin /F -hMass; exact: hLe x.
by exists u,L,J; split=> //; split=> //; split=> //; split=> //; split=> //; apply/andP.
Qed.
End SubgraphMorreyRegularization.
