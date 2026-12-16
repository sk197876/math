(** Menne (2010), 3.1, p. 379.
    For a product of scalar tests in the tangential
    and transverse coordinates, stationarity kills
    the tangential derivative while preserving the
    transverse factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness Hom EuclideanHomOperator
  HomSpaceTopology RealNormUP NormMetric NormMetricScaleContinuity NormDifferentialUP
  NormOpenDomainLaws NormDifferentialLinear ProductInnerDifferential NormDifferentialScalarProduct NormRegularity
  NormRegularityOperations NormRegularityBilinear NormClassOneDirectionalField SmoothCompactSet
  MeasureUP MeasureAlmostUP MeasureIntegralUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Menne2010 Require Import StationaryPlaneTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryPlaneProductTests.
Variables (R : realType) (k l n : nat).
Local Notation E := (R_n R n).
Local Notation F := (R_n R k).
Local Notation A := (R_n R l).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation NF := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NA := (inner_norm (@euclidean_inner_productP R l)).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hF := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation hA := (inner_norm_real_norm (@euclidean_inner_productP R l)).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation XN := (real_norm_metric_space hN).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R n k).
Variables (p : Hom E F) (q : Hom E A).

Theorem menne_stationary_plane_product_integral (G K : set X) v
    (phi : F -> R^o) (psi : A -> R^o) (Dphi : F -> Hom F R^o) (Dpsi : A -> Hom A R^o) :
  is_varifold V -> open G -> is_stationary_in V G ->
  measure_almost_everywhere_on V (pi @^-1` G) [set z | z.2 = T] ->
  (set_val T : Hom E E) v = v -> q v = 0 -> compact K -> K `<=` G ->
  norm_class_all_orders hF hAbs setT phi -> norm_class_all_orders hA hAbs setT psi ->
  (forall x, has_norm_differential NF abs setT phi x (Dphi x)) ->
  (forall y, has_norm_differential NA abs setT psi y (Dpsi y)) ->
  (forall x, ~ K x -> phi (p x) * psi (q x) = 0) ->
  is_measure_integral V (real_total_integrand
    (fun z : GB => Dphi (p z.1) (p v) * psi (q z.1))) 0%E.
Proof.
move=> is_V open_G stationary plane_ae fixed_v q_v_zero compact_K K_G
  smooth_phi smooth_psi differential_phi differential_psi off_K.
pose f x := (phi (p x)*psi (q x) : R^o).
pose Df x := scalar_vector_product_linear_term (phi (p x)) (psi (q x))
  (hom_comp (Dphi (p x)) p) (hom_comp (Dpsi (q x)) q).
have interior x : norm_domain_interior N setT x := norm_full_domain_interior N x.
have p_bounded : norm_bounded_linear N NF p.
  exists (euclidean_operator_norm p); split; first exact: hom_operator_norm_nonnegative.
  exact: hom_operator_norm_bound.
have q_bounded : norm_bounded_linear N NA q.
  exists (euclidean_operator_norm q); split; first exact: hom_operator_norm_nonnegative.
  exact: hom_operator_norm_bound.
have smooth_f : norm_class_all_orders hN hAbs setT f.
  move=> j.
  have class_p := @norm_class_linear R E F N NF hN hF setT p j (fun x _ => interior x) p_bounded.
  have class_q := @norm_class_linear R E A N NA hN hA setT q j (fun x _ => interior x) q_bounded.
  have class_phi := norm_class_compose_on (fun _ _ => Logic.I) class_p (smooth_phi j).
  have class_psi := norm_class_compose_on (fun _ _ => Logic.I) class_q (smooth_psi j).
  exact: (@norm_class_scalar_product R E R^o N abs hN hAbs setT _ _ j class_phi class_psi).
have differential_f x : has_norm_differential N abs setT f x (Df x).
  have dp := @norm_differential_linear R E F N NF hN hF setT x p (interior x) p_bounded.
  have dq := @norm_differential_linear R E A N NA hN hA setT x q (interior x) q_bounded.
  have dphi := @norm_differential_compose_on R E F R^o N NF abs hN hF hAbs
    setT setT p phi x p (Dphi (p x)) (fun _ _ => Logic.I) dp (differential_phi (p x)).
  have dpsi := @norm_differential_compose_on R E A R^o N NA abs hN hA hAbs
    setT setT q psi x q (Dpsi (q x)) (fun _ _ => Logic.I) dq (differential_psi (q x)).
  exact: (@norm_differential_scalar_product R E R^o N abs hN hAbs setT _ _ x _ _ dphi dpsi).
pose emb := fun x : X => (x : XN).
have cont_emb : continuous emb.
  apply: (@metric_fixed_lipschitz_continuous R X XN emb 1 ler01)=> u w.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
have compact_KN : @compact XN K.
  have -> : (K : set XN) = emb @` K.
    apply/seteqP; split=> x; first by move=> hx; exists x.
    by move=> [y hy <-].
  exact: continuous_compact (continuous_subspaceT cont_emb) compact_K.
pose K0 := @Build_smooth_compact_set R E N hN setT K (fun _ _ => Logic.I) compact_KN.
have outside_G x : ~ G x -> Df x = 0.
  move=> hx.
  apply: (@norm_differential_zero_off_compact R E R^o N abs hN hAbs K0 f Df off_K differential_f x).
  by move=> hxK; apply: hx; exact: K_G x hxK.
have integral := @menne_stationary_plane_directional_integral R k n V T G K v f Df
  is_V open_G stationary plane_ae fixed_v compact_K K_G smooth_f differential_f off_K outside_G.
have eq_integrands : (fun z : GB => Df z.1 v) = (fun z : GB => Dphi (p z.1) (p v)*psi (q z.1)).
  apply: funext=> z; rewrite /Df /scalar_vector_product_linear_term hom_addE hom_scaleE !hom_compE q_v_zero.
  have z0 : Dpsi (q z.1) 0 = 0 by change (hom_as_linear (Dpsi (q z.1)) 0 = 0); rewrite linear0.
  by rewrite z0 scaler0 addr0.
by rewrite eq_integrands in integral.
Qed.

End StationaryPlaneProductTests.
