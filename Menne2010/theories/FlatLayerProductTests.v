(** Menne (2010), proof of 3.1, p. 379.
    For the stationary varifold in a product
    neighbourhood, construct one transverse Radon
    measure that factors every smooth product test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric FiniteNormEquivalence
  Hom NormRegularity NormOpenDomainLaws NormDifferentialUP EuclideanClosedBallCompact MetricClosedBalls
  EuclideanDistributionMeasureContext Distributions SmoothTestEvaluation EllipticPositiveTest EllipticScalarGradient
  NormClassZeroTopology ScalarNormExtendedEmbedding
  CompactSupportFunctionUP RealMetricBackground EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureDensity MeasurePushforward
  MeasureIntegralUP RadonMeasureUP MeasureAlmostUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardFirstVariationFunctional.
From Menne2010 Require Import FlatLayerWeightedProjection FlatLayerSeparatedTests FlatLayerProjectedStationarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerProductTests.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (P n)).
Local Notation N d := (inner_norm (P d)).
Local Notation hN d := (inner_norm_real_norm (P d)).
Local Notation F d := (real_norm_metric_space (hN d)).
Local Notation S := (real_line_metric R).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation smooth d g := (norm_class_all_orders (hN d) hS setT g).
Local Notation GB := (grassmann_bundle R n k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R n k).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (G K : set X) (A : set (F k)) (B : set (F l)).
Hypotheses (is_V : is_varifold V) (open_G : open G) (stationary : is_stationary_in V G).
Hypothesis fixed_plane : measure_almost_everywhere_on V
  ((@grassmann_bundle_point R n k) @^-1` G) [set z | z.2 = T].
Hypotheses (compact_K : compact K) (K_G : K `<=` G).
Hypothesis covers_rectangle : (p @^-1` A) `&` (q @^-1` B) `<=` K.
Hypotheses (continuous_p : continuous (p : X -> F k)) (continuous_q : continuous (q : X -> F l)).
Hypothesis directions : forall i : 'I_k, exists v : E n,
  p v = @coordinate_basis R k i /\ q v = 0 /\ (set_val T : Hom (E n) (E n)) v = v.
Local Notation mu := (varifold_weight V).
Local Notation muK := (measure_restrict mu K).
Local Notation lambda := (@euclidean_lebesgue_measure R k).
Local Notation U := (@setT (E k)).
Local Notation hU := (fun x : E k => fun _ : True => norm_full_domain_interior (N k) x).

Theorem menne_stationary_flat_layer_product_tests (a : E k) (r : R) :
  open A -> connected A -> A a -> 0 < r ->
  [set x : F k | N k (x-a) <= r] `<=` A ->
  exists nu : set (F l) -> \bar R, [ /\ is_measure nu, is_radon_measure nu &
    forall (C : set (F k)) (D : set (F l)) (phi : F k -> R^o) (psi : F l -> R^o) (u : R),
      compact C -> C `<=` A -> smooth k phi -> compactly_supported_continuous_functions phi ->
      (forall x, ~ C x -> phi x = 0) ->
      compact D -> D `<=` B -> smooth l psi -> compactly_supported_continuous_functions psi ->
      (forall x, ~ D x -> psi x = 0) -> (forall x, 0 <= psi x) ->
      is_measure_integral lambda (real_total_integrand phi) u%:E ->
      is_measure_integral muK (real_total_integrand (fun x => phi (p x)*psi (q x)))
        (u*radon_value nu psi)%:E ].
Proof.
move=> open_A connected_A a_A r0 ball_A.
have [test [positive_test [off_test integral_test]]] :=
  @elliptic_positive_unit_test R k U hU a r r0 (subsetT _).
pose phi0 (x : F k) := @distribution_test_value R (E k) R^o (N k) NS (hN k) hS U hU test x.
pose K0 := [set x : F k | N k (x-a) <= r].
have K0_compact : compact K0.
  have original := @euclidean_closed_metric_ball_compact R k a r.
  have transported := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_inner_to_norm R k)) original.
  have same : (fun x : inner_metric_space (P k) => (x : F k)) @`
      (@metric_closed_ball R (inner_metric_space (P k)) a r) = K0.
    apply/seteqP; split=> x.
    - move=> [y hy <-]; change (N k (y-a) <= r).
      by move: hy; rewrite /metric_closed_ball /= inner_metric_distanceE -inner_normN opprB.
    - move=> hx; exists x=> //.
      by rewrite /metric_closed_ball /= inner_metric_distanceE -inner_normN opprB.
  by rewrite same in transported.
have K0_off x : ~ K0 x -> phi0 x = 0.
  move=> outside; apply: off_test.
  apply: ltW; rewrite ltNge; exact/negP.
have smooth0 : smooth k phi0 :=
  smooth_test_value_smooth (@distribution_smooth_laws R (E k) R^o (N k) NS (hN k) hS U hU) test.
have compact0 : compactly_supported_continuous_functions phi0.
  split.
  - move=> x.
    have h := @norm_class_zero_continuous_at R (E k) R^o (N k) NS (hN k) hS U phi0
      x (norm_class_continuous (smooth0 0%N)) Logic.I.
    exact: continuous_comp h (@scalar_norm_real_identity_continuous R (phi0 x)).
  - exact: (@real_function_compact_support_in_closed_set R (F k) phi0 K0 K0_compact
      (compact_closed (@metric_hausdorff R (F k)) K0_compact) K0_off).
have [hm hr] := allard_3_1 is_V.
have cont0 (x : X) : (fun y : X => (phi0 (p y) : S)) @ x --> (phi0 (p x) : S).
  exact: continuous_comp (@continuous_p x) (compact0.1 (p x)).
pose weight x := (phi0 (p x) : R).
pose nu := measure_pushforward (q : X -> F l) (measure_with_density muK (real_total_integrand weight)).
have local_yl : locally_compact (@setT (F l)) :=
  @finite_norm_locally_compact R (E l) l (@coordinate_basis R l) (@coordinate_basisP R l) (N l) (hN l).
have [measure_nu [radon_nu _]] := @menne_flat_layer_weighted_projection R n (F l)
  mu K q weight hm hr compact_K continuous_q cont0 local_yl (fun x => positive_test (p x)).
exists nu; split; [exact measure_nu | exact radon_nu |].
move=> C D phi psi u compact_C C_A hphi compact_phi off_C compact_D D_B hpsi compact_psi off_D psi0 integral_phi.
have vanish (J : set (F k)) (g : F k -> R^o) :
    compact J -> J `<=` A -> smooth k g -> (forall x, ~ J x -> g x = 0) ->
    forall i : 'I_k,
      is_measure_integral (measure_pushforward (p : X -> F k)
        (measure_with_density muK (real_total_integrand (fun x => psi (q x)))))
        (real_total_integrand (fun x => elliptic_scalar_gradient setT g x (@coordinate_basis R k i))) 0%E.
  move=> compact_J J_A smooth_g off_J i.
  have [v [pv [qv Tv]]] := directions i.
  rewrite -pv.
  exact: (@menne_flat_layer_projected_derivative R k l n V T p q G K A B is_V open_G stationary
    fixed_plane compact_K K_G covers_rectangle continuous_p continuous_q J D g psi v
    Tv qv compact_J J_A smooth_g off_J compact_D D_B hpsi off_D compact_psi psi0).
have [_ [_ factor]] := @menne_flat_layer_separated_tests R k l n mu K p q hm hr compact_K
  continuous_p continuous_q A a phi0 K0 psi open_A connected_A a_A K0_compact ball_A smooth0
  compact0 K0_off positive_test integral_test compact_psi psi0 vanish.
exact: (factor C phi u compact_C C_A hphi compact_phi off_C integral_phi).
Qed.

End FlatLayerProductTests.
