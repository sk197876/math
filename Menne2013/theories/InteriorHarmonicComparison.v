(** Menne (2013), third reduction in the proof of Theorem 3.4.
    Subtract the near-identity Dirichlet correction for the
    frozen Laplace equation and realise the homogeneous remainder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  FiniteNormMetricPolish CoveringFamilyUP EllipticInwardBalls ClassOneWeakHarmonic ConstantEllipticHarmonic
  CurrentMapDifferential SymmetricForms EllipticSystemForms Bilinear
  EllipticL2 MeasurableNormedFunctionUP MeasurableNormSuperlevels MeasurableNormPower PartialNormPower
  RealPowerNaturalHausdorff BorelFunctionBasic NormMetricScaleContinuity MeasurableTotalBasic
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureAlmostUP RestrictedIntegralIdentity MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice VectorDaniellPairingMeasurability.
From Giusti2003 Require Import InteriorHomogeneousRepresentative BoundaryWeakComparisonSubtraction
  BoundaryMeasurableScalarProduct.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLonePassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHarmonicComparison.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation E := (real_norm_metric_space hN).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : T) (r : R).
Hypothesis hr : 0 < r.
Local Notation B := (metric_open_ball a r).
Local Notation hB := (@elliptic_euclidean_ball_interior R m a r).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation M F := (is_measure_measurable_function mu (partial_function_total (F : T -> HT))).
Local Notation I F b := (is_measure_integral mu (real_total_integrand F) b%:E).
Local Notation Sq F := (fun x : T => (N (F x))^+2).
Local Notation L t F := (total_scalar_lp mu t%:E F).
Local Notation d phi := (@current_map_differential R m k B phi).

Variables (A0 : S_m H R^o 2).
Hypotheses (hA0 : forall v w, elliptic_form_value A0 v w=dot v w)
  (hStrong : @is_strongly_elliptic_form R m k A0).

Theorem menne_3_4_harmonic_difference_for_equal_loads (u v : X -> Y) (F G load : X -> H) b c :
  (forall j, L (2:R) (fun x => u x j) /\ L (2:R) (fun x => v x j)) ->
  (forall i j,
    has_weak_derivative hB (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j) /\
    has_weak_derivative hB (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => G x (ex i) j)) ->
  M F -> M G -> I (Sq F) b -> I (Sq G) c ->
  (forall phi, is_elliptic_system_test B phi ->
    exists l, I (fun x => dot (F x) (d phi x)) l /\ I (fun x => dot (load x) (d phi x)) l) ->
  (forall phi, is_elliptic_system_test B phi ->
    exists l, I (fun x => dot (G x) (d phi x)) l /\ I (fun x => dot (load x) (d phi x)) l) ->
  exists w : X -> Y, is_constant_elliptic_harmonic B A0 w /\
    measure_almost_everywhere mu [set x : T | u x-v x=w x /\ F x-G x=d w x].
Proof.
move=> huv hWeak hF hG hb hc huEq hvEq.
pose mass := @euclidean_unit_ball_volume R m * r^+m.
have hMass0 : 0 <= mass :=
  mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hMass : mu setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : B=[set x : T | `|x-a| < r] by
    apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
pose w x := u x-v x.
pose D x := F x-G x.
have hW j : L (1:R) (fun x => w x j).
  have e : (fun x => w x j) = (fun x => u x j-v x j) by apply: funext=> x; rewrite /w !ffunE.
  rewrite e; apply: (@gt_7_5_finite_mass_lone R T mu hm 2 (ltr1n R 2) mass _ hMass0 hMass).
  exact: (@total_scalar_lp_subtract R T mu hm (2:R)%:E _ _ (huv j).1 (huv j).2).
have hDW i j : has_weak_derivative hB (gt_one_coordinate_multiindex i) (fun x => w x j) (fun x => D x (ex i) j).
  have e : (fun x => w x j) = (fun x => u x j-v x j) by apply: funext=> x; rewrite /w !ffunE.
  have eD : (fun x => D x (ex i) j) = (fun x => F x (ex i) j-G x (ex i) j).
    by apply: funext=> x; rewrite /D -[-G x]scaleN1r hom_addE hom_scaleE scaleN1r !ffunE.
  rewrite e eD.
  exact: (@giusti_10_32_subtract_weak_derivatives R m B hB 1%N
    (gt_one_coordinate_multiindex i) _ _ _ _ (hWeak i j).1 (hWeak i j).2).
have hBase := @hom_rank_one_baseP R X Y m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H N hN _ _ hBase.
have hD : M D.
  have hCont : continuous (fun p : HT => ((-1)*:p : HT)).
    apply: (@metric_fixed_lipschitz_continuous R HT HT _ 1 ler01)=> p q.
    by rewrite !inner_metric_distanceE -scalerBr inner_normZ normrN normr1 !mul1r.
  have hNeg := @measurable_total_borel_postcomposition R T HT HT mu hm G _ hG (continuous_borel_function hCont).
  have e : D=(fun x => F x+(-1)*:G x) by apply: funext=> x; rewrite /D scaleN1r.
  rewrite e.
  exact: (@giusti_10_1_measurable_field_sum R T H dot hH mu hm hSep F _ hF hNeg).
have hPowM : is_measure_measurable_function mu (real_total_integrand (Sq D)).
  have hMeas := @elliptic_inner_norm_measurable R T mu H dot hH _ hm hD.
  have hPow := @measurable_norm_positive_power R T H N hN mu hm 2 (partial_function_total (D : T -> E))
    (ltr0n R 2) hMeas.
  apply: (measurable_function_graph_equivalent _ hPow)=> x y.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  have he := @real_power_natural_exponent R (N (D x)) 2%N (inner_norm_nonnegative hH (D x)).
  split.
  - move=> [z [hz hGraph]]; change (D x=z) in hz.
    by move: hGraph; rewrite -hz he.
  move=> hGraph; exists (D x : E); split; first by [].
  by rewrite he.
have hSum := @real_total_integral_add R T mu hm _ _ _ _ hb hc.
have hMajor := @real_total_integral_scale R T mu hm _ _ 2 hSum.
have hDom x : `|Sq D x| <= 2*(Sq F x+Sq G x).
  have hTri := real_seminorm_triangle hN.1 (F x) (-G x).
  rewrite (real_seminorm_negate hN.1) in hTri.
  have hN0 := inner_norm_nonnegative hH (D x).
  have hF0 := inner_norm_nonnegative hH (F x).
  have hG0 := inner_norm_nonnegative hH (G x).
  rewrite ger0_norm ?sqr_ge0 //.
  have hSq : (N (D x))^+2 <= (N (F x)+N (G x))^+2 by rewrite (ler_sqr hN0 (addr_ge0 hF0 hG0)).
  apply: le_trans hSq _.
  have h := sqr_ge0 (N (F x)-N (G x)).
  by lra.
have [e [he _]] := @real_total_dominated_integral R T mu hm _ _ _ hPowM hMajor hDom.
have hWeakD phi : is_elliptic_system_test B phi ->
    is_measure_subset_integral Leb B (real_total_integrand (fun x => elliptic_form_value A0 (D x) (d phi x))) 0%E.
  move=> hPhi.
  have [s [hs hS]] := huEq phi hPhi.
  have [t [ht hT]] := hvEq phi hPhi.
  have eST := EFin_inj (measure_integral_unique hS hT).
  have hR := @real_total_integral_subtract R T mu hm _ _ _ _ hs ht.
  rewrite eST subrr in hR.
  apply: (@restricted_integral_zero_extension_iff R T Leb hLeb B _ _
    (@elliptic_open_ball_measurable R m a r)).1.
  apply: (measure_integral_graph_equivalent _ hR)=> x z.
  by rewrite !real_total_integrand_graph /D hA0 (bilBl (inner_bilinear hH)).
have [h [hH [_ hAE]]] := @giusti_10_28_interior_homogeneous_representative R m k a r A0 w D e
  hr hStrong hW hDW hD he hWeakD.
by exists h; split.
Qed.
End InteriorHarmonicComparison.
