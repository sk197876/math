(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    The actual averaged Hessian is smooth and satisfies the
    scale-weighted estimates for all its higher differentials. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  ScalarInnerProduct InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormRegularity
  NormDifferentialUP ProductInner CoveringFamilyUP ContinuousMultilinearSealed RegularityStatement
  HoOrderBound SymmetricForms EllipticSystemForms Hom MeasureIntegralUP MeasureRestriction MeasureSubsetIntegral RestrictedIntegralIdentity
  LebesgueScalarMeasure EuclideanLebesgueBoxes RealMetricBackground
  SummableRealFunctionUP RealPower.
From MK2 Require Import DecayMeanComparisonStationaryFamily DecayJetJointHessian DecayJetGradientOrder
  DecayJetSegmentSlotBounds DecayJetAveragedOrder DecayJetDifferentiatedAverage DecayJetCoefficientJetNorms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetAveragedHessianBounds.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation SP := (scalar_inner_productP R).
Local Notation P := [the lmodType R of (X * R^o)%type].
Local Notation GP := (inner_norm_real_norm (product_inner_productP IP SP)).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NH := (inner_norm HP).
Local Notation NS := (inner_norm SP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation GS := (inner_norm_real_norm SP).
Local Notation GSa := (@scalar_absolute_value_norm R).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Variables (dG : H -> Hom H R^o) (Hess : H -> A).
Local Notation gradient_segment F G x theta := (G x + theta *: (F x - G x)).
Local Notation coefficient B u v := (fun x : X => elliptic_form_value (B x) u v).
Local Notation J U B u v j := (@regularity_jet R m R^o _ SP U (coefficient B u v) j).

Theorem mk2_10_5_average_hessian_jet_bounds q (M : R) :
  0 <= M -> @mk2_9_23_comparison_integrand_differentials R k l dG Hess ->
  exists C : nat -> R, (forall j, 0 <= C j) /\
  forall (U K : set X) (F G : X -> H) (B : X -> A) (s delta : R),
    0 < s -> K `<=` U -> (forall x, U x -> norm_domain_interior NX U x) ->
    norm_class_all_orders GX GH U F -> norm_class_all_orders GX GH U G ->
    ho_order_bound HP U K s delta q.+1 F M -> ho_order_bound HP U K s delta q.+1 G M ->
    (forall x u v, U x -> is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
      (real_total_integrand (fun theta => elliptic_form_value (Hess (gradient_segment F G x theta)) u v))
      (elliptic_form_value (B x) u v)%:E) ->
    (forall u v, norm_class_all_orders GX GS U (coefficient B u v)) /\
    (forall j x u v, (j <= q)%N -> K x -> NH u <= 1 -> NH v <= 1 ->
      ZN j (J U B u v j x) <= C j/s^+j) /\
    forall j x y u v, (j <= q)%N -> K x -> K y -> NH u <= 1 -> NH v <= 1 ->
      ZN j (J U B u v j x - J U B u v j y) <=
        ((C j/s^+j)/real_power s delta)*real_power (mdist (x:T) (y:T)) delta.
Proof.
move=> M0 integrand.
have [D [D0 segment_bound]] := @mk2_10_5_hessian_segment_uniform_bound R k l dG Hess q M M0 integrand.
pose C j := (m^j)%N%:R * #|{: {ffun 'I_j -> 'I_m}}|%:R * (2*D).
exists C; split; first by move=> i; rewrite /C !mulr_ge0 ?ler0n.
move=> U K F G B s delta s0 in_U open_U smooth_F smooth_G bounds_F bounds_G averages.
pose p u v := fun z : P => elliptic_form_value (Hess (gradient_segment F G z.1 z.2)) u v.
have p_smooth u v : norm_class_all_orders GP GSa [set z : P | U z.1] (p u v).
  exact: (@mk2_10_5_joint_smooth_hessian_slot R k l U F G dG Hess u v smooth_F smooth_G integrand).
have p_averages u v x : U x -> is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
    (real_total_integrand (fun theta => p u v (x,theta))) (coefficient B u v x)%:E.
  exact: averages x u v.
have smooth u v : norm_class_all_orders GX GS U (coefficient B u v).
  have integrals x : U x -> is_measure_integral
      (measure_restrict (@lebesgue_scalar_measure R) `[0,1])
      (real_total_integrand (fun theta => p u v (x,theta))) (coefficient B u v x)%:E.
    move=> Ux.
    exact: ((@restricted_integral_zero_extension_iff R (real_line_metric R) (@lebesgue_scalar_measure R)
      (lebesgue_scalar_is_measure R) `[0,1] _ _ (@lebesgue_scalar_segment_measurable R 0 1)).2
      (p_averages u v x Ux)).
  have [r [_ [_ [classes _]]]] :=
    @mk2_10_5_differentiated_scalar_average R m U (p u v) (coefficient B u v)
      (p_smooth u v) integrals.
  exact classes.
have slot_bound u v : NH u <= 1 -> NH v <= 1 ->
    forall w : seq 'I_m, (size w <= q)%N ->
    ho_size_bound SP K s delta (regularity_partial SP U (coefficient B u v) w) (2*D/s^+size w).
  move=> u1 v1.
  have bounded (t : real_line_metric R) : (`[0,1]%classic : set (real_line_metric R)) t -> ho_order_bound SP U K s delta q (fun x => p u v (x,t)) D.
    rewrite /= in_itv /= => order.
    apply: (segment_bound U K s delta (fun x => gradient_segment F G x t) u v s0 in_U open_U u1 v1).
    exact: (@mk2_10_5_gradient_segment_order R m l U K s delta s0 in_U open_U F G q.+1 M t
      order bounds_F bounds_G).
  exact: (@mk2_10_5_averaged_order_bound R m U K s delta (p u v) (coefficient B u v) q D
    s0 D0 in_U (p_smooth u v) (p_averages u v) bounded).2.
have norms j u v : (j <= q)%N -> NH u <= 1 -> NH v <= 1 ->
    (forall x, K x -> ZN j (J U B u v j x) <= C j/s^+j) /\
    forall x y, K x -> K y -> ZN j (J U B u v j x - J U B u v j y) <=
      ((C j/s^+j)/real_power s delta)*real_power (mdist (x:T) (y:T)) delta.
  move=> jq u1 v1.
  have partials w : size w=j ->
      ho_size_bound SP K s delta (regularity_partial SP U (coefficient B u v) w) (2*D/s^+j).
    move=> wj; have wq : (size w <= q)%N by rewrite wj.
    by move: (@slot_bound u v u1 v1 w wq); rewrite wj.
  have B0 : 0 <= 2*D/s^+j := divr_ge0 (mulr_ge0 (ler0n R 2) D0) (exprn_ge0 j (ltW s0)).
  have raw := @mk2_10_5_averaged_slot_jet_norms R m U K s delta (coefficient B u v)
    j (2*D/s^+j) s0 B0 in_U (smooth u v j) partials.
  have normalise : (m^j)%N%:R * #|{: {ffun 'I_j -> 'I_m}}|%:R * (2*D/s^+j) = C j/s^+j.
    rewrite /C; ring.
  rewrite -normalise; exact raw.
split; first exact smooth.
split; first by move=> j x u v jq Kx u1 v1; exact: (@norms j u v jq u1 v1).1 x Kx.
move=> j x y u v jq Kx Ky u1 v1.
exact: (@norms j u v jq u1 v1).2 x y Kx Ky.
Qed.

End DecayJetAveragedHessianBounds.
