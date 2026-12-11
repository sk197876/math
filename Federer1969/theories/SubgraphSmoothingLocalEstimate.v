(** Federer (1969), 4.5.9, p. 488. The local smoothing estimate uses
    the test homotopy of 4.1.18 on a closed Euclidean support tube. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Bilinear Hom TensorUP RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockCoordinates
  EuclideanAdditiveGroup EuclideanClosedSupportTube VectorSetSum
  ExteriorGrading ExteriorPowers ExteriorMaps ExteriorMapScaling
  ExteriorHomogeneousProducts AlternatingForms AlternatingPairing
  CurrentSpaces CurrentEqualDomainSmooth SmoothTestSpaces
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTransgressionSealed
  CurrentHomotopyTransgressionVelocity CurrentTranslationHomotopy
  CurrentTranslationDifferentials CurrentTranslations
  CurrentSmoothingFormHomotopyUP CurrentSmoothingFormHomotopySealed
  CurrentSmoothingTestHomotopySealed SmoothingKernelUP SmoothingDilationUP
  SmoothingReflectedWeight EuclideanLebesgueDimensions RealMetricBackground
  LebesgueScalarMeasure MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralAgreement
  RealSubsetIntegralGraph LatticeL1ApproximationLaws
  CurrentCoefficientNorms CurrentDualNorm CurrentCovectorDual PairingLinear
  RealFunctionalNormUP CurrentExteriorProductMass
  CurrentExteriorOperatorMassBound MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueBoxes FiniteSubsetRealAlmostBounds SummableRealArithmetic
  RealTotalCharacteristicBounds MeasureIntegralComparison
  CurrentAboveDimension CurrentSmoothingTestHomotopy CurrentSmoothingOperators
  CurrentBoundary CurrentTestExteriorDerivative
  CurrentAmbientVariation CurrentDomain CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP
  MultivectorDualSealed NormMetric EuclideanClosedSupportTubeNorm
  SmoothCompactSet RadonBorelRegularity MeasureUP MeasurePushforward
  EuclideanFullDomainMeasure EuclideanFullDomainCompactFunctions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingLocalEstimate.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation E d := (@current_smooth_space R h2 n Full hFull d).
Local Notation DT d := (@current_test_space R h2 n Full hFull d).
Local Notation tv d := (@current_test_value R h2 n Full hFull d).
Local Notation ev d := (@current_smooth_value R h2 n Full hFull d).
Local Notation Inc d := (smooth_test_inclusion
  (@current_smooth_space_laws R h2 n Full hFull d)).
Local Notation V := (exterior_power X m).
Local Notation wedge z eta := (exterior_product
  (exterior_first_inclusion X z) eta).
Local Notation tau z := (@euclidean_translation R n z%R).
Local Notation H z := (@current_translation_homotopy R n z).
Local Notation hH z := (@current_translation_homotopy_laws R n z).
Local Notation hSrc z := (@current_homotopy_source_open R n n
  (fun _ => True) Full Full (fun x : X => x) (tau z) (H z) (hH z).1).
Local Notation hTgt z := (@current_homotopy_target_open R n n
  (fun _ => True) Full Full (fun x : X => x) (tau z) (H z) (hH z).1).
Local Notation omegaZ z omega := (@current_smooth_equal_domain R h2 n
  (1 + m)%N Full Full hFull (hTgt z) (erefl _) omega).
Local Notation transg z := (@CurrentHomotopyTransgression.value R h2 n n m
  (fun _ => True) Full Full (fun x : X => x) (tau z) (H z) (hH z)).
Local Notation transgValue z omega x := (@current_smooth_value R h2 n
  Full (hSrc z) m (transg z (omegaZ z omega)) x).
Local Notation LX := (@euclidean_lebesgue_measure R n).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation I := (`[0, 1] : set (real_line_metric R)).

(** Source for [subgraph_translation_transgression_integral]: the
    fixed-translation specialization of the time integrand of Federer
    4.1.9, p. 363, used in the kernel average of 4.1.18, p. 375.
    The spatial differential is the identity and the time velocity
    is the translation vector. Supporting lemma. *)
Lemma subgraph_translation_transgression_integral (omega : E (1 + m)%N)
    (x z : X) (eta : V) :
  is_measure_subset_integral L I
    (real_total_integrand (fun t =>
      pairing (wedge z eta) (ev (1 + m)%N omega (x + t *: z))))
    (pairing eta (transgValue z omega x))%:E.
Proof.
have hOriginal := @current_homotopy_transgression_velocity_integral
  R h2 n n m (fun _ => True) Full Full (fun y : X => y)
  (tau z) (H z) (hH z) (omegaZ z omega) x Logic.I eta.
apply: (@real_subset_integral_agreement R (real_line_metric R) L I
  _ _ _ _ hOriginal) => t ht.
rewrite current_translation_velocity current_translation_slice_differential.
have hPower : exterior_power_map
    (hom_as_linear (hom_of_linear (@linear_id R X))) m eta = eta.
  have hId : hom_as_linear (hom_of_linear (@linear_id R X)) =1 linear_id X.
    by move=> y.
  rewrite (@exterior_power_map_ext R X X _ (linear_id X) hId m eta).
  exact: exterior_power_map_identity.
have hPath : H z (euclidean_block_join (euclidean_one_embed t, x)) =
    x + t *: z.
  rewrite current_translation_homotopy_coordinates.
  change ((@euclidean_block_split R 1%N n
    (euclidean_block_join (euclidean_one_embed t, x))).2 +
    @euclidean_one_project R ((@euclidean_block_split R 1%N n
      (euclidean_block_join (euclidean_one_embed t, x))).1) *: z =
    x + t *: z).
  by rewrite euclidean_block_joinK euclidean_one_embedK.
by rewrite hPower hPath current_smooth_equal_domain_values.
Qed.

Variables (phi : X -> R) (family : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi)
  (hFamily : is_smoothing_dilation phi family).
Variable e : R.
Hypothesis he : 0 < e.
Local Notation Htest := (@CurrentSmoothingTestHomotopy.value R h2 n m
  phi family hPhi hFamily e he).
Local Notation w := (@smoothing_reflected_weight R n family e).

(** Source for [subgraph_smoothing_test_homotopy_integral]: the actual
    compact-test operator inherits the literal scalar kernel average of
    Federer 4.1.18, p. 375, used in the local estimate of 4.5.9, p. 488.
    Supporting lemma. *)
Lemma subgraph_smoothing_test_homotopy_integral
    (omega : DT (1 + m)%N) (x : X) (eta : V) :
  is_measure_integral LX
    (real_total_integrand (fun z =>
      w z * pairing eta (transgValue z (Inc (1 + m)%N omega) x)))
    (pairing eta (tv m (Htest omega) x))%:E.
Proof.
change (is_measure_integral LX
  (real_total_integrand (fun z =>
    w z * pairing eta (transgValue z (Inc (1 + m)%N omega) x)))
  (pairing eta (ev m (Inc m (Htest omega)) x))%:E).
rewrite (@CurrentSmoothingTestHomotopy.laws R h2 n m
  phi family hPhi hFamily e he omega).
exact: (@CurrentSmoothingFormHomotopy.laws R h2 n m
  phi family hPhi hFamily e he (Inc (1 + m)%N omega) x eta).
Qed.

(** Source for [subgraph_smoothing_test_homotopy_zero_off_tube]: the
    exact support localization used in the local smoothing estimate of
    Federer 4.5.9, p. 488. A translation path of length at most e through
    a point outside the closed e-neighborhood cannot enter the original
    test carrier. Supporting lemma. *)
Lemma subgraph_smoothing_test_homotopy_zero_off_tube
    (K : set X) (omega : DT (1 + m)%N) :
  (forall y, ~ K y -> tv (1 + m)%N omega y = 0) ->
  forall x, ~ euclidean_closed_support_tube K e x ->
    tv m (Htest omega) x = 0.
Proof.
move=> hOmega x hx; apply: pairing_ext => eta.
rewrite (bil0r (@pairing_bilinear R X R^o m)).
have hAverage := subgraph_smoothing_test_homotopy_integral omega x eta.
have hZero z : w z * pairing eta (transgValue z (Inc (1 + m)%N omega) x)
    = 0.
  case: (leP (NX z) e) => hz.
  - have hPath t : I t -> ~ K (x + t *: z).
      move=> ht hy; apply: hx.
      have /andP [ht0 ht1] : (0 <= t) && (t <= 1)
        by move: ht; rewrite /= in_itv.
      have hNorm : NX ((- t) *: z) <= e.
        rewrite (real_seminorm_scale hNX.1) normrN (ger0_norm ht0).
        have hMul := @ler_wpM2r R (NX z)
          (real_seminorm_nonnegative hNX.1 z) t 1 ht1.
        rewrite mul1r in hMul.
        exact: le_trans hMul hz.
      have hTube := @vector_set_sum_contains X K [set v | NX v <= e]
        (x + t *: z) ((- t) *: z) hy hNorm.
      by move: hTube; rewrite scaleNr addrK.
    have hTime := subgraph_translation_transgression_integral
      (Inc (1 + m)%N omega) x z eta.
    have hConst := @real_total_zero_integral R (real_line_metric R) L
      (@lebesgue_scalar_is_measure R).
    have hTimeZero := (@real_subset_integral_total R (real_line_metric R)
      L I (fun _ => 0) (fun _ => 0) (0 : R)%:E
      (fun _ _ => erefl) (fun _ _ => erefl)).2 hConst.
    have hVanished : is_measure_subset_integral L I
        (real_total_integrand (fun t => pairing (wedge z eta)
          (ev (1 + m)%N (Inc (1 + m)%N omega) (x + t *: z)))) (0 : R)%:E.
      apply: (@real_subset_integral_agreement R (real_line_metric R)
        L I _ _ _ _ hTimeZero) => t ht.
      change (0 = pairing (wedge z eta) (tv (1 + m)%N omega (x + t *: z))).
      by rewrite (hOmega _ (hPath t ht))
        (bil0r (@pairing_bilinear R X R^o (1 + m)%N)).
    by rewrite (EFin_inj (measure_integral_unique hTime hVanished)) mulr0.
  - by rewrite (@smoothing_reflected_weight_off R n phi family
      hPhi hFamily e he z hz) mul0r.
have eZero : (fun z => w z * pairing eta
    (transgValue z (Inc (1 + m)%N omega) x)) = fun _ => 0 := funext hZero.
rewrite eZero in hAverage.
exact: (EFin_inj (measure_integral_unique hAverage
  (@real_total_zero_integral R X LX (euclidean_lebesgue_is_measure R n)))).
Qed.

Local Notation cm d := (@current_form_comass R h2 n d).
Local Notation hCM d := (@current_form_comass_real_norm R h2 n d).
Local Notation vm d := (@current_vector_mass R h2 n d).
Local Notation hVM d := (@current_vector_mass_real_norm R h2 n d).

(** Source for [subgraph_smoothing_test_homotopy_comass_bound]: the
    compact-local estimate of Federer 4.5.9, p. 488, needs the exact
    comass factor e. Bound the fixed-z time trace by the mass of
    z wedge eta and average with the nonnegative unit-mass kernel
    from 4.1.2, pp. 346–347. Supporting lemma. *)
Lemma subgraph_smoothing_test_homotopy_comass_bound
    (omega : DT (1 + m)%N) (b : R) :
  0 <= b -> (forall y, cm (1 + m)%N (tv (1 + m)%N omega y) <= b) ->
  forall x, cm m (tv m (Htest omega) x) <= e * b.
Proof.
move=> hb hOmega x.
apply: (real_functional_norm_least
  (@current_comass_mass_dual_norm R h2 n m (tv m (Htest omega) x))
  (mulr_ge0 (ltW he) hb)) => eta.
rewrite pairing_leftE.
pose a z := pairing eta (transgValue z (Inc (1 + m)%N omega) x).
pose c := (e * b) * vm m eta.
have hEta := real_seminorm_nonnegative (hVM m).1 eta.
have hAverage := subgraph_smoothing_test_homotopy_integral omega x eta.
have hWeight := @smoothing_reflected_weight_nonnegative R n phi family
  hPhi hFamily e he.
have hWeighted z : `|w z * a z| <= c * w z.
  case: (leP (NX z) e) => hz.
  - pose d := NX z * vm m eta.
    pose p t := pairing (wedge z eta) (tv (1 + m)%N omega (x + t *: z)).
    have hWedge : vm (1 + m)%N (wedge z eta) <= d.
      have h := @current_exterior_product_mass_bound R h2 n 1%N m
        (exterior_first_inclusion X z) eta.
      by rewrite current_first_vector_mass in h.
    have hD : 0 <= d :=
      mulr_ge0 (real_seminorm_nonnegative hNX.1 z) hEta.
    have hPoint t : `|p t| <= d * b.
      pose v := tv (1 + m)%N omega (x + t *: z).
      have hPair := real_functional_norm_bound
        (@current_mass_pairing_norm R h2 n (1 + m)%N (wedge z eta)) v.
      rewrite pairing_rightE in hPair.
      have hNN := real_seminorm_nonnegative (hCM (1 + m)%N).1 v.
      have hA := @ler_wpM2r R _ hNN _ _ hWedge.
      have hB := @ler_wpM2l R d hD _ b (hOmega (x + t *: z)).
      exact: le_trans hPair (le_trans hA hB).
    have hA := subgraph_translation_transgression_integral
      (Inc (1 + m)%N omega) x z eta.
    have hL := @lebesgue_scalar_is_measure R.
    have hBounds : measure_almost_everywhere_on L I
        [set t | -(d * b) <= p t <= d * b].
      apply: (measure_almost_everywhere_on_implication _ _ _).2.
      apply: (measure_almost_everywhere_mono hL _
        (measure_almost_everywhere_true hL)) => t _ _.
      by rewrite /= -ler_norml; exact: hPoint.
    have hI : L I = (1 : R)%:E.
      by rewrite lebesgue_scalar_segment ?subr0 ?ler01.
    have hB := @finite_subset_real_almost_constant_bounds R
      (real_line_metric R) L hL I p 1 (a z) (-(d * b)) (d * b)
      (@lebesgue_scalar_segment_measurable R 0 1) hI hBounds hA.
    have hAz : `|a z| <= d * b by rewrite ler_norml; move: hB; rewrite !mulr1.
    have hDC : d * b <= c.
      rewrite /d /c -!mulrA (mulrC (vm m eta) b).
      exact: (@ler_wpM2r R _ (mulr_ge0 hb hEta) _ _ hz).
    rewrite normrM (ger0_norm (hWeight z)) (mulrC (w z)).
    exact: (@ler_wpM2r R _ (hWeight z) _ _ (le_trans hAz hDC)).
  - rewrite (@smoothing_reflected_weight_off R n phi family
      hPhi hFamily e he z hz).
    by rewrite mul0r mulr0 normr0.
have hLX := euclidean_lebesgue_is_measure R n.
have hUnit := @smoothing_reflected_weight_integral_one R n phi family
  hPhi hFamily e he.
have hLo := @real_total_integral_scale R X LX hLX w 1 (- c) hUnit.
have hHi := @real_total_integral_scale R X LX hLX w 1 c hUnit.
rewrite mulr1 in hLo.
rewrite mulr1 in hHi.
have hLower := @measure_integral_monotone R X LX hLX _ _ _ _ hLo hAverage.
have hUpper := @measure_integral_monotone R X LX hLX _ _ _ _ hAverage hHi.
rewrite ler_norml; apply/andP; split.
- rewrite -lee_fin; apply: hLower.
  apply: (@real_total_pointwise_order_almost R X LX hLX) => z.
  by have := hWeighted z; rewrite ler_norml -mulNr => /andP [].
- rewrite -lee_fin; apply: hUpper.
  apply: (@real_total_pointwise_order_almost R X LX hLX) => z.
  by have := hWeighted z; rewrite ler_norml => /andP [].
Qed.

Hypothesis hTop : n = m.+1.
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation cv d := (@current_value R h2 n Full hFull d).
Local Notation bdx := (@current_boundary R h2 n m Full hFull).
Local Notation Smooth := (@current_smoothing R h2 n m.+1
  phi family hPhi hFamily).

(** Source for [subgraph_smoothing_top_test_action]: the positive
    top-degree smoothing formula of Federer 4.1.18, p. 374, used in
    4.5.9, p. 488, written on the actual test homotopy. The exterior
    derivative of the top test belongs to the zero space above dimension.
    Supporting lemma. *)
Lemma subgraph_smoothing_top_test_action (T : C m.+1) (omega : DT m.+1) :
  cv m.+1 (Smooth T e) omega - cv m.+1 T omega =
    cv m (bdx T) (Htest omega).
Proof.
rewrite (@current_smoothing_action R h2 n m.+1 phi family
  hPhi hFamily T e he omega) -(Bilinear.linB (hom_linear (cv m.+1 T))).
rewrite (@current_smoothing_test_homotopy_positive R h2 n
  phi family hPhi hFamily e he m omega).
have hAbove : (n < m.+2)%N by rewrite hTop ltnSn.
rewrite (@current_test_above_dimension R h2 n m.+2 hAbove Full hFull
  (@current_test_exterior_derivative R h2 n m.+1 Full hFull omega)).
rewrite (Bilinear.lin0 (hom_linear
  (@CurrentSmoothingTestHomotopy.value R h2 n m.+1
    phi family hPhi hFamily e he))) add0r.
by rewrite current_boundary_evaluation.
Qed.

Local Notation XT := (real_norm_metric_space hNX).
Local Notation FT := (current_domain R n Full).
Local Notation Pt := (@euclidean_full_domain_point R n).

(** Source for [subgraph_smoothing_top_test_local_estimate]: Federer
    4.5.9, p. 488, in the gauge formulation. A top-degree test of
    comass at most one and support in K gives an absolute error at most
    e times the mass of the boundary on the closed e-neighborhood of K.
    Direct formalisation on compact test carriers. *)
Theorem subgraph_smoothing_top_test_local_estimate
    (T : C m.+1) (hB : @is_integration_representable_current R h2 n m
      Full hFull (bdx T)) (K : smooth_compact_set hNX Full) (omega : DT m.+1) :
  (forall y, ~ smooth_compact_carrier K y -> tv m.+1 omega y = 0) ->
  (forall y, cm m.+1 (tv m.+1 omega y) <= 1) ->
  (`|cv m.+1 (Smooth T e) omega - cv m.+1 T omega|%:E <= e%:E *
    @current_ambient_variation R h2 n m (bdx T) hB
      (euclidean_closed_support_tube (smooth_compact_carrier K) e))%E.
Proof.
move=> hOmega hNorm.
rewrite subgraph_smoothing_top_test_action.
pose beta := Htest omega.
pose tube := euclidean_closed_support_tube (smooth_compact_carrier K) e.
pose Q := (@set_val XT Full) @^-1` tube.
pose mu := @NormalisedCurrent.measure R h2 n m Full hFull (bdx T) hB.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n m Full hFull (bdx T) hB.
have hNR := @NormalisedCurrent.laws R h2 n m Full hFull (bdx T) hB.
have hRep := normalised_distribution_representation_laws hNR.
have hm := distribution_representation_measure hRep.
have hRadon := distribution_representation_radon hRep.
have hTube : compact (tube : set XT).
  exact: (@euclidean_closed_support_tube_norm_compact R n
    (smooth_compact_carrier K) e (smooth_compact_is_compact K)).
have eQ : Q = Pt @` (tube : set XT).
  apply/seteqP; split=> x.
  - move=> hx; exists (set_val x); first exact: hx.
    apply: val_inj; reflexivity.
  by move=> [y hy <-].
have hQ : measure_measurable mu Q.
  apply: (radon_compact_measurable hm hRadon).
  rewrite eQ; exact: continuous_compact
    (continuous_subspaceT (@euclidean_full_domain_point_continuous R n))
    hTube.
pose q (x : FT) := @MultivectorDual.evaluation R X m (xi x)
  (tv m beta (set_val x)).
pose b := cv m (bdx T) beta.
have hInt : is_measure_integral mu (real_total_integrand q) b%:E.
  exact: (distribution_representation_action hRep beta).
have hOff x : ~ Q x -> q x = 0.
  move=> hx; rewrite /q
    (subgraph_smoothing_test_homotopy_zero_off_tube (x := set_val x) hOmega hx).
  exact: Bilinear.lin0 (hom_linear (@MultivectorDual.evaluation R X m (xi x))).
have hCap x : `|q x| <= e.
  rewrite /q MultivectorDual.laws.
  have hPair := real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n m (xi x)) (tv m beta (set_val x)).
  rewrite pairing_rightE in hPair.
  have hNN := real_seminorm_nonnegative (hCM m).1 (tv m beta (set_val x)).
  have hUnit := normalised_distribution_density_unit_bound hNR x.
  apply: (le_trans hPair); apply: (le_trans (ler_wpM2r hNN hUnit)).
  rewrite mul1r.
  have hComass := subgraph_smoothing_test_homotopy_comass_bound
    ler01 hNorm (set_val x).
  by rewrite mulr1 in hComass.
change ((`|b|)%:E <= e%:E * mu Q)%E.
case: (lerP 0 b) => hb.
- rewrite (ger0_norm hb).
  apply: (@real_total_integral_supported_upper_bound R FT mu hm Q q
    b%:E e hQ he hInt) => x.
  + move=> _; exact: le_trans (ler_norm _) (hCap x).
  exact: hOff.
- rewrite (ltr0_norm hb).
  have hNeg := @real_total_integral_scale R FT mu hm q b (-1) hInt.
  have eNeg : (fun x => -1 * q x) = fun x => - q x.
    apply: funext=> x; exact: mulN1r.
  rewrite eNeg mulN1r in hNeg.
  apply: (@real_total_integral_supported_upper_bound R FT mu hm Q
    (fun x => - q x) (-b)%:E e hQ he hNeg) => x.
  + move=> _; have h := ler_norm (- q x).
    rewrite normrN in h; exact: le_trans h (hCap x).
  by move=> hx; rewrite hOff // oppr0.
Qed.

End SubgraphSmoothingLocalEstimate.
