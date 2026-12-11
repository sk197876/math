(** Federer (1969), 5.2.5, p. 540. The exact
    factorial growth bound on a smaller ball verifies
    the criterion of 3.1.24 for analyticity at each point. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets
  constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanOwnNormCompleteness EuclideanStiefelInnerSplitting
  EuclideanLebesgueDimensions InnerMetric InnerNorm HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  NormDifferentialUP NormOpenDomainLaws
  SymmetricForms SymmetricFormInner SymmetricOperatorNorm NormRegularity NormRegularityOperations
  NormHigherDifferentialUP NormHigherDifferentialLocal NormHigherDifferentialUnique
  ContinuousMultilinearSealed NormAnalyticUP NormAnalyticEquivalences SobolevHilbertDifferential
  BorelRegularMeasureUP TopologicalBorel MeasureUP MeasureRestriction
  MeasureIntegralUniqueness RestrictedIntegralIdentity RealSubsetIntegralAgreement
  ExtendedPositivePower PartialFunctionBasic
  EllipticL2 EllipticL2SquaredIntegral EllipticLocalMeasurability
  EllipticSystemForms ConstantEllipticHarmonic EllipticJetFields EllipticJetBallNorm
  EllipticJetCompactNorm EllipticCentreEstimate HarmonicCentreEstimate
  HarmonicHolderEstimate HarmonicCoefficientGrowth HarmonicHilbertGrowthAnalytic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HarmonicDerivativeAnalytic.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Variables (U : set X) (A : S_m H R^o 2) (f : X -> Y).
Variables (c M : R).
Local Notation J i b s := (@elliptic_jet_ball_l2_norm R m k U f i b s).
Local Notation L i := (@elliptic_jet_ball_length R m k U f i).
Local Notation C := (Num.sqrt (M/c)).
Local Notation F b s := (elliptic_ball_l2_norm b s
  (partial_function_total (fun x : T => (f x : inner_metric_space hY)))).

(** Source for [elliptic_degree_zero_jet_length]: the order-zero
    derivative of 3.1.11, p. 219, is the original value of the
    function. The single empty word in the Hilbert length of
    1.10.6, p. 49, gives the same length. *)
Lemma elliptic_degree_zero_jet_length x :
  norm_class_all_orders GX GY U f -> U x -> L 0%N x = NY (f x).
Proof.
move=> hf hx.
pose z := @elliptic_jet R m k U f 0%N x.
have hValue := (@elliptic_jet_actual R m k U f 0%N x hf hx).2.
have hEval (s : {ffun 'I_0 -> 'I_m}) : ev 0%N [ffun j => e (s j)] z = f x.
  have hEmpty : [ffun j : 'I_0 => e (s j)] = [ffun j : 'I_0 => (0 : X)].
    apply/ffunP=> j.
    by move: (ltn_ord j); rewrite ltn0.
  rewrite hEmpty; exact hValue.
have hSum : (\sum_(s : {ffun 'I_0 -> 'I_m}) (NY (ev 0%N [ffun j => e (s j)] z))^+2) =
    \sum_(s : {ffun 'I_0 -> 'I_m}) (NY (f x))^+2.
  by apply: eq_bigr=> s _; rewrite hEval.
rewrite /elliptic_jet_ball_length /sobolev_hilbert_differential_length -/z
  fact0 invr1 mul1r hSum sumr_const card_ffun !card_ord expn0 mulr1n.
by rewrite sqrtr_sqr (ger0_norm (inner_norm_nonnegative hY (f x))).
Qed.

(** Source for [elliptic_degree_zero_jet_ball_norm]: Federer
    5.2.5, p. 540, writes the growth bound with the local
    norm of f. The order-zero differential has that same
    local norm by 5.2.1, p. 532. *)
Lemma elliptic_degree_zero_jet_ball_norm (b : T) (r : R) :
  norm_class_all_orders GX GY U f ->
  metric_open_ball b r `<=` [set x : T | U x] -> J 0%N b r = F b r.
Proof.
move=> hf hBU.
pose mu := @euclidean_lebesgue_measure R m.
pose hm := euclidean_lebesgue_is_measure R m.
pose B := metric_open_ball b r.
pose nu := measure_restrict mu B.
pose hn := measure_restrict_is_measure hm B.
have hB : measure_measurable mu B :=
  borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R m)
    (open_borel_set (metric_open_ball_open b r)).
have hMeas := @elliptic_restricted_continuous_field_measurable R m Y
  (@euclidean_inner_product R k) hY U B f hBU (norm_class_continuous (hf 0%N)).
have hF0 : (0 <= F b r)%E := elliptic_l2_norm_nonnegative hn hMeas.
have hIntegral := @elliptic_total_l2_squared_integral R T nu Y
  (@euclidean_inner_product R k) hY (fun x => (f x : inner_metric_space hY)) hn hMeas.
have hF := (@restricted_integral_zero_extension_iff R T mu hm B _ _ hB).1 hIntegral.
have [hJ0 hIntegral0] := @elliptic_jet_ball_subset_square_integral R m k U f hf 0%N b r hBU.
have hJ := @real_subset_integral_agreement R T mu B
  (fun x => (L 0%N x)^+2) (fun x => (NY (f x))^+2) _
  (fun x (hx : B x) => congr1 (fun a : R => a^+2)
    (@elliptic_degree_zero_jet_length x hf (hBU x hx))) hIntegral0.
have hEq := measure_integral_unique hJ hF.
have hTwo : (0 < (2 : R)) by rewrite ltr0n.
have hRoot := congr1 (fun a => extended_positive_power a (2%R^-1)%R) hEq.
by rewrite (extended_positive_power_root_cancel hJ0 hTwo)
  (extended_positive_power_root_cancel hF0 hTwo) in hRoot.
Qed.

(** Source for [harmonic_factorial_growth_bound]: the
    final displayed estimate of Federer 5.2.5, p. 540,
    on the smaller closed ball. The powers of 2e, the
    order factorial and the volume coefficient are exact. *)
Theorem harmonic_factorial_growth_bound (N q : nat) (b x : T) (r rho : R) :
  (m < N.+1+N.+1)%N -> 0 < r -> r < rho -> c <= M ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  metric_open_ball b rho `<=` [set y : T | U y] ->
  metric_closed_ball b r x ->
  ((Num.sqrt (q`!%:R) * L q x)%:E <=
    (harmonic_growth_prefactor m N.+1 C (rho-r) *
     (harmonic_growth_base C (rho-r))^+q * (q`!)%:R)%:E * F b rho)%E.
Proof.
move=> hN hr hrR hcM hM hStrong hf hBU hx.
rewrite -(@elliptic_degree_zero_jet_ball_norm b rho hf.1 hBU).
pose s := rho-r.
have hs : 0 < s by rewrite /s subr_gt0.
have hSub := @harmonic_inner_ball_inclusion R m b r rho x hx.
have hSmall y (hy : metric_open_ball x s y) : U y := hBU y (hSub y hy).
have hCentre := @harmonic_derivative_centre_bound R m k U A f c M x N 0%N q s
  hN (leq0n q) hs hcM hM hStrong hf hSmall.
rewrite subn0 fact0 sqrtr1 mul1e in hCentre.
have hJ := @elliptic_jet_ball_l2_norm_inclusion R m k U f hf.1 0%N x b s rho hSub hBU.
have hC0 : 0 <= C := sqrtr_ge0 _.
have hC := elliptic_sqrt_ratio_ge_one hStrong.1 hcM.
have hCoeff := @elliptic_centre_coefficient_positive R m N.+1 q C s
  (ltn0Sn N) (lt_le_trans ltr01 hC) hs.
have hGrowth := @harmonic_centre_coefficient_growth R m N.+1 q C s hC0 hs.
have [hJ0 _] := @elliptic_jet_ball_subset_square_integral R m k U f hf.1 0%N b rho hBU.
apply: le_trans hCentre _.
apply: le_trans (lee_wpmul2l (lee_tofin (ltW hCoeff)) hJ) _.
exact: (lee_wpmul2r hJ0 (lee_tofin hGrowth)).
Qed.

(** Source for [harmonic_solutions_analytic]: the final
    conclusion of Federer 5.2.5, p. 538, proved on p. 540.
    The finite local bound comes from an interior closed
    ball, so no global finiteness hypothesis is needed. *)
Theorem harmonic_solutions_analytic :
  c <= M ->
  (symmetric_operator_norm GH.1 (fun a : R^o => (`|a|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  @norm_analytic R X Y NX NY GX GY U f.
Proof.
move=> hcM hM hStrong hf a ha.
have hCont := norm_class_continuous (hf.1 0%N).
have [d [hd hClose]] := (@hCont a ha).1.
pose b := (a : T).
pose rho := d/2.
pose r := rho/2.
pose V := metric_open_ball b r.
pose s := rho-r.
have hR : 0 < rho by rewrite /rho divr_gt0 // ltr0n.
have hr : 0 < r by rewrite /r divr_gt0 // ltr0n.
have hrR : r < rho by rewrite /r; lra.
have hRd : rho < d by rewrite /rho; lra.
have hs : 0 < s by rewrite /s subr_gt0.
have hA : V a by rewrite /V /b /metric_open_ball /= mdistxx.
have hClosed : metric_closed_ball b rho `<=` [set y : T | U y].
  move=> y hy.
  change (is_true (mdist b y <= rho)) in hy.
  rewrite metric_sym inner_metric_distanceE in hy.
  have h := @hClose (y-a) (le_lt_trans hy hRd).
  by rewrite addrC subrK in h.
have hOpen : metric_open_ball b rho `<=` [set y : T | U y].
  move=> y hy; exact: hClosed y (ltW hy).
have hVU : V `<=` U by move=> y hy; exact: hOpen y (lt_trans hy hrR).
have hV x : V x -> norm_domain_interior NX V x.
  have hEq : V = [set x : X | NX (x-a) < r].
    apply: funext=> y; apply: propext.
    change ((mdist b y < r) <-> (NX (y-a) < r)).
    by rewrite metric_sym inner_metric_distanceE.
  rewrite hEq; exact: (@norm_open_ball_domain_interior R X NX GX a r x).
have hClass : norm_class_all_orders GX GY V f.
  move=> q; exact: (@norm_class_open_restriction R X Y NX NY GX GY U V f q hVU hV (hf.1 q)).
have [j hJ] := @elliptic_jet_ball_finite_inside R m k U f b rho 0%N hf.1 hClosed.
have [hj _] := @elliptic_jet_ball_finite_square_integral R m k U f hf.1 0%N b rho j hOpen hJ.
have hF : F b rho = j%:E.
  by rewrite -(@elliptic_degree_zero_jet_ball_norm b rho hf.1 hOpen).
have hN : (m < m.+1+m.+1)%N := leq_trans (leqnn m.+1) (leq_addr _ _).
pose P := harmonic_growth_prefactor m m.+1 C s.
pose G := harmonic_growth_base C s.
have [hP hG] := @harmonic_growth_coefficients_nonnegative R m m.+1 C s (sqrtr_ge0 _) hs.
have hBound q x (z : Z q) (phi : S_m X Y q) :
    (0<q)%N -> V x ->
    has_norm_higher_differential NX ev ZN V f q x z ->
    (forall t, phi t = ev q [ffun j => tnth t j] z) ->
    Num.sqrt (q`!%:R)*symmetric_form_norm hX hY (@coordinate_basisP R m) q phi <=
    (P*j)*G^+q*(q`!)%:R.
  move=> hq hx hz hPhi.
  have hU := hVU x hx.
  have hActual := @elliptic_jet_actual R m k U f q x hf.1 hU.
  have hRestrict := (@norm_higher_differential_open_restriction R X Y NX NY GX GY
    Z ev ZN hZ q U V f hVU hV x hx _).1 hActual.
  have hEq := norm_higher_differential_unique GX GY hZ hRestrict hz.
  have hLength : L q x = symmetric_form_norm hX hY (@coordinate_basisP R m) q phi.
    rewrite /elliptic_jet_ball_length hEq.
    exact: (@sobolev_hilbert_differential_lengthE R X Y (Z q) _ _ hX hY m q e
      (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m) (ev q) z phi hPhi).
  have hM' := @harmonic_factorial_growth_bound m q b x r rho hN hr hrR hcM hM hStrong hf hOpen (ltW hx).
  rewrite hLength hF -EFinM lee_fin in hM'.
  have hK : P*G^+q*(q`!)%:R*j = (P*j)*G^+q*(q`!)%:R by ring.
  by rewrite -hK.
have hT := @harmonic_hilbert_growth_analytic R X Y _ _ hX hY m e (@coordinate_basisP R m)
  V f (P*j) G a hA (mulr_ge0 hP hj) hG hClass hBound.
have hAnalytic := (proj1 (proj2 (@norm_analytic_equivalences R X Y NX NY GX GY
  (@euclidean_own_norm_complete R k) V f a))).2 hT.
have [W [u [haW [hWV [hWF hWB]]]]] := hAnalytic.
exists W,u; split=> //; split; first by move=> x hx; exact: hVU x (hWV x hx).
by split.
Qed.
End HarmonicDerivativeAnalytic.
