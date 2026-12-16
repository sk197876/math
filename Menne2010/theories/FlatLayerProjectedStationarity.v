(** Menne (2010), proof of 3.1, p. 379.
    Apply stationarity to the product tests in a
    coordinate rectangle. This gives the vanishing
    derivatives of the weighted tangential image. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric FiniteNormEquivalence
  Hom NormRegularity EllipticScalarGradient CompactSupportFunctionUP RealMetricBackground BorelFunctionBasic
  MeasureUP MeasureRestriction MeasureDensity MeasurePushforward MeasureIntegralUP MeasureIntegralUniqueness
  RadonMeasureUP RadonBorelRegularity MeasureAlmostUP SummableRealFunctionUP
  PartialFunctionUP PartialZeroExtension RestrictedIntegralIdentity MeasureIntegralGraphEquivalence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardFirstVariationFunctional.
From Menne2010 Require Import StationaryPlaneProductTests FlatLayerWeightedProjection FlatLayerTangentialDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerProjectedStationarity.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (P n)).
Local Notation F d := (real_norm_metric_space (inner_norm_real_norm (P d))).
Local Notation S := (real_line_metric R).
Local Notation smooth d g := (norm_class_all_orders (inner_norm_real_norm (P d))
  (@scalar_absolute_value_norm R) setT g).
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
Local Notation mu := (varifold_weight V).
Local Notation muK := (measure_restrict mu K).
Local Notation tangential psi := (measure_pushforward (p : X -> F k)
  (measure_with_density muK (real_total_integrand (fun x => psi (q x))))).

Theorem menne_flat_layer_projected_derivative (C : set (F k)) (D : set (F l))
    (phi : F k -> R^o) (psi : F l -> R^o) (v : E n) :
  (set_val T : Hom (E n) (E n)) v = v -> q v = 0 ->
  compact C -> C `<=` A -> smooth k phi -> (forall x, ~ C x -> phi x = 0) ->
  compact D -> D `<=` B -> smooth l psi -> (forall y, ~ D y -> psi y = 0) ->
  compactly_supported_continuous_functions psi -> (forall y, 0 <= psi y) ->
  is_measure_integral (tangential psi)
    (real_total_integrand (fun x => elliptic_scalar_gradient setT phi x (p v))) 0%E.
Proof.
move=> Tv qv compact_C C_A smooth_phi zero_phi compact_D D_B smooth_psi zero_psi compact_psi positive_psi.
have [dphi compact_dphi zero_dphi] :=
  @menne_flat_layer_tangential_derivative R k C phi (p v) compact_C smooth_phi zero_phi.
have [dpsi _ _] := @menne_flat_layer_tangential_derivative R l D psi 0 compact_D smooth_psi zero_psi.
have outside_rectangle (f : F k -> R^o) x :
    (forall y, ~ C y -> f y = 0) -> ~ K x -> f (p x)*psi (q x) = 0.
  move=> zero_f outside_K.
  case: (pselect (C (p x)))=> in_C; last by rewrite zero_f // mul0r.
  have outside_D : ~ D (q x).
    by move=> in_D; apply: outside_K; apply: covers_rectangle; split; [exact: C_A _ in_C | exact: D_B _ in_D].
  by rewrite (zero_psi (q x) outside_D) mulr0.
have original := @menne_stationary_plane_product_integral R k l n V T p q
  G K v phi psi (elliptic_scalar_gradient setT phi) (elliptic_scalar_gradient setT psi)
  is_V open_G stationary fixed_plane Tv qv compact_K K_G smooth_phi smooth_psi dphi dpsi
  (fun x => outside_rectangle phi x zero_phi).
pose d x := elliptic_scalar_gradient setT phi x (p v).
pose g (x : X) := d (p x)*psi (q x).
have continuous_d (x : X) : (fun y : X => (d (p y) : S)) @ x --> (d (p x) : S).
  exact: continuous_comp (@continuous_p x) (compact_dphi.1 (p x)).
have continuous_fibre (x : X) : (fun y : X => (psi (q y) : S)) @ x --> (psi (q x) : S).
  exact: continuous_comp (@continuous_q x) (compact_psi.1 (q x)).
have continuous_g : continuous (g : X -> S).
  by move=> x; exact: (@continuousM R X _ _ x (continuous_d x) (continuous_fibre x)).
have whole_zero := (@allard_3_1_weight_borel_integral R n k V g is_V
  (continuous_borel_function continuous_g) 0%E).2 original.
have [measure_mu radon_mu] := allard_3_1 is_V.
have measurable_K := radon_compact_measurable measure_mu radon_mu compact_K.
have restrict_zero : is_measure_integral muK (real_total_integrand g) 0%E.
  apply: (@restricted_integral_zero_extension_iff R X mu measure_mu K _ _ measurable_K).2.
  apply: (measure_integral_graph_equivalent _ whole_zero).
  move=> x z; rewrite real_total_integrand_graph partial_function_zero_extension_graph real_total_integrand_graph.
  change ((g x)%:E = z <-> (K x /\ (g x)%:E = z) \/ (~ K x /\ z = 0%E)).
  case: (pselect (K x))=> in_K.
  - split; first by move=> h; left; split.
    by move=> [[_ h] | [outside _]]; [exact: h | exact: False_ind _ (outside in_K)].
  - rewrite /g (outside_rectangle d x zero_dphi in_K).
    split; first by move=> <-; right; split.
    by move=> [[inside _] | [_ ->]]; [exact: False_ind _ (in_K inside) |].
have local_k : locally_compact (@setT (F k)) :=
  @finite_norm_locally_compact R (E k) k (@coordinate_basis R k) (@coordinate_basisP R k)
    (inner_norm (P k)) (inner_norm_real_norm (P k)).
have [measure_t [radon_t integral_t]] := @menne_flat_layer_weighted_projection R n (F k) mu K p
  (fun x => psi (q x)) measure_mu radon_mu compact_K continuous_p continuous_fibre local_k
  (fun x => positive_psi (q x)).
have value_zero := measure_integral_unique (integral_t d compact_dphi) restrict_zero.
have h := radon_value_integral measure_t radon_t compact_dphi.
by rewrite value_zero in h.
Qed.

End FlatLayerProjectedStationarity.
