(** MK2, Lemma 7.6. Choose the Borel gradient for Menne's
    weak Hessian estimate without changing the tested equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric InnerNormedTopology EuclideanLebesgueDimensions EuclideanBallVolume
  Hom HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates SphereIntegralParametric
  CoveringFamilyUP EllipticSystemForms CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP BorelFunctionUP
  TotalScalarLpUP MeasureLpAlmostEquality EllipticL2.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevLonePassage.
From Giusti2003 Require Import BoundaryWeakDerivativeAgreement.
From Menne2013 Require Import BallGradientBorelRepresentative.
From MK2 Require Import VectorSobolevTrace EllipticOperators DirichletSobolevCoordinateData DirichletSystemStationarity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletBorelHessianData.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (real_norm_metric_space GH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation I W f c := (is_measure_integral (mu W) (real_total_integrand f) c%:E).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation W12 a r := (@mk2_6_2_vector_w1p R m k (B a r) (hB a r) 2).
Local Notation dg a r := (@mk2_6_2_L_action R m k (B a r) (hB a r) (B a r)).

Theorem mk2_7_6_borel_menne_gradient_data (a : T) r (u : X -> Y) (F : X -> H)
    (DG : H -> Hom H R^o) :
  0 < r -> W12 a r u F -> dg a r DG F 0 ->
  exists (W : T -> E) b,
    is_borel_function W /\
    measure_almost_everywhere (mu (B a r)) [set x : T | F x=W x] /\
    (forall j, L (B a r) (2:R) (fun x => u x j)) /\
    (forall i j, L (B a r) (2:R) (fun x => W x (ex i) j) /\
      has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => W x (ex i) j)) /\
    I (B a r) (fun x => NH (W x)) b /\
    forall phi, is_elliptic_system_test (B a r) phi ->
      I (B a r) (fun x => DG (W x) (d (B a r) phi x)) 0.
Proof.
move=> hr hW12 hSta.
pose U := B a r.
have hUM := @gt_ball_lebesgue_measurable R m a r.
pose mass := @euclidean_unit_ball_volume R m*r^+m.
have hMass : mu U setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hM0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have [hu hF] := @mk2_7_6_vector_sobolev_coordinate_data R m k U (hB a r) hUM mass u F hM0 hMass hW12.
move: hW12=> [_ [hFM [_ [hFN _]]]].
have hFE := @elliptic_inner_norm_measurable R T (mu U) H dot hH _ (hm U) hFM.
have eB : U=metric_open_ball a r.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have hFBE : is_measure_measurable_function (mu (metric_open_ball a r)) (partial_function_total (F : T -> E)).
  by rewrite -eB.
have [W [hWB [hAE _]]] := @menne_3_6_ball_gradient_borel_version R m k a r hr F hFBE.
rewrite -eB in hAE.
have [b [hL1 _]] := @gt_7_5_finite_mass_lone_bound R T (mu U) (hm U) 2 (ltr1n R 2)
  mass (fun x => NH (F x)) hM0 hMass hFN.
have transfer f g v0 : measure_almost_everywhere (mu U) [set x : T | f x=g x] ->
    I U f v0 -> I U g v0.
  move=> h hI.
  apply: (@measure_integral_almost_equal R T (mu U) (hm U) _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ h)=> x hx.
  by exists (g x)%:E; rewrite !real_total_integrand_graph hx.
exists W,b; split; first exact hWB.
split; first exact hAE.
split; first exact hu.
split.
- move=> i j.
  have hC : measure_almost_everywhere (mu U) [set x : T | F x (ex i) j=W x (ex i) j].
    apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hAE)=> x hx.
    change (F x (ex i) j=W x (ex i) j).
    by change (F x=W x) in hx; rewrite hx.
  have hE : measure_almost_equal (mu U) (total_scalar_function (fun x => F x (ex i) j))
      (total_scalar_function (fun x => W x (ex i) j)).
    apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hC)=> x hx.
    by exists (W x (ex i) j); split.
  have hLp := (@total_scalar_lp_finite_equivalence R T (mu U) (hm U) 2 _).1 (hF i j).1.
  have hLp' := @measure_lp_function_almost_equal R T R^o NS GS (mu U) (hm U) 2 _ _ hLp hE.
  split; first exact: ((@total_scalar_lp_finite_equivalence R T (mu U) (hm U) 2 _).2 hLp').
  have hRefl : measure_almost_everywhere (mu U) [set x : T | u x j=u x j].
    apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _
      (measure_almost_everywhere_true (hm U))).
    by move=> x _.
  exact (@giusti_10_3_weak_derivative_almost_agreement R m U (hB a r) hUM 1%N
    (gt_one_coordinate_multiindex i) _ _ _ _ (hF i j).2 hRefl hC).
split.
- apply: (transfer (fun x => `|NH (F x)|) _ _ _ hL1).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hAE)=> x hx.
  change (`|NH (F x)|=NH (W x)).
  by change (F x=W x) in hx; rewrite hx (ger0_norm (inner_norm_nonnegative hH _)).
move=> phi hTest.
have hEq := @mk2_7_6_distribution_stationarity_system_test R m k U (hB a r) hUM DG F hSta phi hTest.
apply: (transfer _ _ _ _ hEq).
apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hAE)=> x hx.
change (DG (F x) (d U phi x)=DG (W x) (d U phi x)).
by change (F x=W x) in hx; rewrite hx.
Qed.
End DirichletBorelHessianData.
