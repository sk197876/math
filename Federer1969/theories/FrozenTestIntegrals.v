(** Federer (1969), 5.2.14, p. 553: the integrals in the proof are
    taken over U(b,rho), U(b,R) or B(b,rho), but every integrand
    contains the derivative D theta of a test theta in
    D[U(b,rho), R^(n-m)]. Such an integral equals the integral over
    R^m of the corresponding integrand built with the derivative of
    the extension of theta by zero. Moreover the integral of
    <omega, D theta(x)> vanishes for each constant omega, by 4.1.1,
    p. 346. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  GrassmannAbbreviations FiniteCoordinates FieldCoordinateFunctional
  EuclideanInnerProduct EuclideanCoordinateMetric EuclideanHomInnerCharts
  HomInnerCoordinates EuclideanStiefelInnerSplitting
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus NormClassOneUP NormRegularity
  NormRegularityLinearMaps SmoothCompactSet CoveringFamilyUP
  MetricClosedBalls CurrentMapDifferential MeasureUP MeasureIntegralUP
  MeasureSubsetIntegral RealSubsetIntegralGraph SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  MeasureRestriction RestrictedIntegralIdentity EllipticL2
  EllipticPairingGraphs EllipticSystemForms EllipticTestExtension
  EllipticFiniteTestIntegrals CompactScalarDirectionalIntegralZero
  EllipticScalarGradient LatticeL1ApproximationLaws ClassOneWeakHarmonic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FrozenTestIntegrals.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).

(** Source for [elliptic_test_open_gradient]: Federer 3.1.1,
    p. 209, the differential of a test theta in D(V, R^(n-m)) at a
    point of an open set W containing V does not depend on W. *)
Lemma elliptic_test_open_gradient (V W : set X) (th : X -> Y) x :
  is_elliptic_system_test V th ->
  (forall y, W y -> norm_domain_interior NX W y) -> W x ->
  D W th x = D setT th x.
Proof.
move=> hTest hW hx.
have hFull := (elliptic_test_whole_extension hTest).1.
apply: current_map_differential_unique.
apply: (@norm_differential_restrict R X Y NX NY setT W th) => //.
- exact: hW.
- exact: (@current_map_differential_actual R m k setT th hFull x Logic.I).
Qed.

(** Source for [elliptic_test_total_integral]: Federer 2.4.10,
    p. 85, an integral over an open set W containing the support of
    the test theta, of an integrand vanishing with D theta, is the
    integral over R^m of the integrand built with D theta for the
    extension of theta by zero. *)
Lemma elliptic_test_total_integral (V W : set X) (th : X -> Y)
    (Phi : X -> H -> R) (a : \bar R) :
  is_elliptic_system_test V th -> V `<=` W ->
  (forall y, W y -> norm_domain_interior NX W y) ->
  (forall x, Phi x 0 = 0) ->
  (is_measure_subset_integral mu W
    (real_total_integrand (fun x => Phi x (D W th x))) a <->
   is_measure_integral mu
    (real_total_integrand (fun x => Phi x (D setT th x))) a).
Proof.
move=> hTest hVW hW hPhi.
apply: real_subset_integral_total=> x hx.
- by rewrite (elliptic_test_open_gradient hTest hW hx).
- rewrite ((elliptic_test_restricted_gradient hTest).2 x _) ?hPhi //.
  by move=> hV; exact: hx (hVW x hV).
Qed.

(** Source for [elliptic_ball_pairing_subset_integral]: Federer
    5.2.1, p. 532, the pairing (eta, G)_{b,r} is the integral of
    eta(x) . G(x) over U(b,r). *)
Lemma elliptic_ball_pairing_subset_integral (eta G : X -> H) (b : T)
    (r : R) (a : \bar R) :
  elliptic_ball_l2_pairing Q b r
    (partial_function_total (fun x : T => (eta x : TH)))
    (partial_function_total (fun x : T => (G x : TH))) a <->
  is_measure_subset_integral mu (metric_open_ball b r)
    (real_total_integrand (fun x => Q (eta x) (G x))) a.
Proof.
rewrite /elliptic_ball_l2_pairing.
rewrite (@elliptic_total_pairing_integral_iff R T H Q
  (measure_restrict mu (metric_open_ball b r)) eta G a).
exact: (restricted_integral_zero_extension_iff hm _ _
  (elliptic_open_ball_measurable b r)).
Qed.

(** Source for [elliptic_constant_divergence_zero]: Federer 4.1.1,
    p. 346, the integral of <omega, D theta(x)> over R^m vanishes for
    each omega in Hom(R^m, R^(n-m)) and each test theta. *)
Lemma elliptic_constant_divergence_zero (V : set X) (th : X -> Y)
    (w : H) :
  is_elliptic_system_test V th ->
  is_measure_integral mu
    (real_total_integrand (fun x => Q w (D setT th x))) 0%:E.
Proof.
move=> hTest.
have hFullT := elliptic_test_whole_extension hTest.
have [hFull [K [hK [_ hOff]]]] := hFullT.
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact (real_norm_metric_space GX) ((fun x : X => x) @` K))
  in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX setT K
  (fun _ _ => Logic.I) hKN.
pose P j := @field_coordinate_functional R k j.
have hTerm (i : 'I_m) (j : 'I_k) : is_measure_integral mu
    (real_total_integrand (fun x => D setT th x (e i) j)) 0%:E.
  have hCls := @norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS
    setT th (P j) 1%N (@elliptic_coordinate_bounded R k j) (hFull 1%N).
  have [G hG] := (@norm_class_firstP R X R^o NX NS GX GS setT _).1 hCls.
  have hZ x : ~ smooth_compact_carrier C x -> P j (th x) = 0.
    by move=> hx; rewrite hOff // linear0.
  have hZero := @compact_scalar_directional_integral_zero R X NX GX m
    e (@coordinate_basisP R m) mu hm
    (@euclidean_distribution_measure_borel R m)
    (@euclidean_distribution_measure_compact_finite R m)
    (@euclidean_distribution_measure_translation R m) C _ G (e i) hG hZ.
  suff -> : (fun x => D setT th x (e i) j) = (fun x => G x (e i)) by [].
  apply: funext=> x.
  have hGx := @norm_class_one_differential R X R^o NX NS setT _ G hG x
    Logic.I.
  have hTh := @current_map_differential_actual R m k setT th hFull x
    Logic.I.
  have hPx := norm_differential_postcompose GX hTh
    (@elliptic_coordinate_bounded R k j).
  by rewrite (norm_differential_unique GX GS hGx hPx) hom_compE.
have hSum : is_measure_integral mu (real_total_integrand
    (fun x => \sum_(i < m) \sum_(j < k) w (e i) j * D setT th x (e i) j))
    (\sum_(i < m) \sum_(j < k) w (e i) j * 0)%:E.
  apply: (elliptic_finite_test_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_integrals_sum hm)=> j.
  exact: (real_total_integral_scale hm (w (e i) j) (hTerm i j)).
rewrite big1 in hSum; last first.
  by move=> i _; apply: big1=> j _; rewrite mulr0.
suff -> : (fun x => Q w (D setT th x)) =
  (fun x => \sum_(i < m) \sum_(j < k) w (e i) j * D setT th x (e i) j)
  by [].
apply: funext=> x.
rewrite /euclidean_hom_inner_product.
rewrite (@hom_inner_orthonormal_sum R X Y _ _ hX hY m e
  (@coordinate_basisP R m) m e (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
by apply: eq_bigr=> i _.
Qed.
End FrozenTestIntegrals.
