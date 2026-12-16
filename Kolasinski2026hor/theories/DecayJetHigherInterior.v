(** Kolasiński, Lemma 10.5, equation (diff-schauder).
    Apply the linear tower of Lemma 6.27, with zero source,
    on the concentric balls of radii s and s/2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  ScalarInnerProduct Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormRegularityOperations NormClassOneUP NormClassZeroTopology
  NormHigherDifferentialUP NormHigherDifferentialConstant NormHigherDifferentialUnique RegularityJetPartials
  ContinuousMultilinearSealed ContinuousMultilinearNorm
  CurrentMapDifferential RegularityStatement RegularityHolderCalculus CoveringFamilyUP MetricClosedBalls
  SymmetricForms EllipticSystemForms FrozenSystemStatements RegularityEquationRestrict
  HolderConstant HoStatement HoQualitative HoScaledNormLaws RealPower.
From MK2 Require Import LinearTowerFullData LegendreSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetHigherInterior.
Variables (R : realType) (m l : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation SP := (scalar_inner_productP R).
Local Notation T := (inner_metric_space IP).
Local Notation TH := (inner_metric_space HP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation NS := (inner_norm SP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation GS := (inner_norm_real_norm SP).
Local Notation V s := (@metric_open_ball R T (0%R:T) s).
Local Notation K s := (@metric_closed_ball R T (0%R:T) s).
Local Notation D U d := (@current_map_differential R m l U d).
Local Notation zero_source := (fun _ : X => (0:H)).
Local Notation Z i := (@ContinuousMultilinear.space R i X H NX NH GX GH).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i X H NX NH GX GH).
Local Notation ZN i := (@ContinuousMultilinear.norm R i X H NX NH GX GH).
Local Notation laws i := (@ContinuousMultilinear.laws R i X H NX NH GX GH).
Local Notation JH i := (real_norm_metric_space (continuous_multilinear_norm_is_norm GH (laws i))).
Local Notation JY i := (@ho_jet_metric R m l i).
Local Notation coefficient B u v := (fun x : X => (B x [tuple u; v] : R^o)).
Local Notation coefficient_jet U B u v i := (@regularity_jet R m R^o _ SP U (coefficient B u v) i).
Local Notation coef_len i := (@ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation y_len i := (@ContinuousMultilinear.norm R i X Y NX NY GX GY).
Local Notation zero_jet U i := (@regularity_jet R m H _ HP U zero_source i).
Local Notation solution_jet U d i := (@regularity_jet R m Y _ JP U d i).

Theorem mk2_10_5_homogeneous_higher_estimate :
  (0 < m)%N ->
  exists eps, 0 < eps /\
  forall q, (0 < q)%N ->
  exists Gamma, 0 < Gamma /\
  forall (U : set X) (B : X -> A) (d : X -> Y) (s h G : R) (a0 a1 : nat -> R),
    0 < s -> K s `<=` U ->
    (forall x, K s x -> mk2_6_19_W (1/4) 4 (B x)) ->
    elliptic_coefficient_holder_bound (K s) B (1/2) h ->
    real_power s (1/2)*h <= eps ->
    (forall x, U x -> is_strongly_elliptic_form (B x)) ->
    norm_class GX GY U d 2%N ->
    (forall u v, norm_class GX GS U (coefficient B u v) q) ->
    regularity_weak_equation U B zero_source d ->
    (forall i, 0 <= a0 i) -> (forall i, 0 <= a1 i) -> 0 <= G ->
    (forall i x u v, (i < q)%N -> K s x -> NH u <= 1 -> NH v <= 1 ->
      coef_len i (coefficient_jet U B u v i x) <= a0 i) ->
    (forall i x y u v, (i < q)%N -> K s x -> K s y -> NH u <= 1 -> NH v <= 1 ->
      coef_len i (coefficient_jet U B u v i x - coefficient_jet U B u v i y) <=
        a1 i*real_power (mdist x y) (1/2)) ->
    (@ho_scaled_norm R T TH NH (D U d) (K s) s (1/2) <= G%:E)%E ->
    let C := \sum_(i < q | (0 < i)%N) s^+(val i)*(a0 i+real_power s (1/2)*a1 i) in
    ((\sum_(i < q) (s^+(val i))%:E*
      @ho_scaled_norm R T (JY i.+1) (y_len i.+1) (solution_jet U d i.+1) (K (s/2)) s (1/2)) <=
      (Gamma*2^+q*(1+C)^+q*G)%:E)%E.
Proof.
move=> m0.
have c0 : (0:R)<1/4 by rewrite divr_gt0 ?ltr0n.
have cM : (1/4:R)<4 by rewrite ltr_pdivrMr ?ltr0n // -natrM ltr1n.
have half0 : (0:R)<1/2 by rewrite divr_gt0 ?ltr0n.
have half1 : (1/2:R)<1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have [eps [eps0 tower]] :=
  @mk2_6_27_linear_quantitative_full_data R m l (1/4) 4 (1/2) m0 c0 cM half0 half1.
exists eps; split=> // q q0.
have [Gamma [Gamma0 estimate]] := tower q q0.
exists Gamma; split=> // U B d s h G a0 a1 s0 k_in W holder small strong smooth coeff weak
  a00 a10 G0 bound difference first.
have midpoint0 : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
have midpoint_s : s/2 < s by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 s) ltr_pM2l ?ltr1n.
have interior x : U x -> norm_domain_interior NX U x.
  move=> Ux; exact: ((norm_class_continuous smooth) x Ux).1.
have ball_in : V s `<=` K s by move=> x near; exact: ltW near.
have ball_domain : V s `<=` U by move=> x near; exact: k_in x (ball_in x near).
have open_ball : @open (real_norm_metric_space GX) U.
  apply: norm_class_zero_domain_open.
  exact: norm_class_continuous smooth.
have d_holder : is_holder_jet_class JP U d 1%N (1/2).
  exact: (@regularity_holder_class_of_class R m Y _ JP U d 1%N (1/2) interior half0 (ltW half1) smooth).
have a_holder u v : is_holder_jet_class SP U (coefficient B u v) q.-1 (1/2).
  apply: (@regularity_holder_class_of_class R m R^o _ SP U (coefficient B u v) q.-1 (1/2)
    interior half0 (ltW half1)).
  by rewrite prednK.
have zero_sm i : norm_class GX GH U zero_source i := @norm_class_constant R X H NX NH GX GH U 0 i interior.
have zero_holder : is_holder_jet_class HP U zero_source q.-1 (1/2).
  exact: (@regularity_holder_class_of_class R m H _ HP U zero_source q.-1 (1/2)
    interior half0 (ltW half1) (zero_sm _)).
have zero_value i x : U x -> zero_jet U i x=0.
  move=> Ux.
  have zero_eval : ev 0%N [ffun _ => (0:X)] 0 = 0.
    by rewrite -hom_as_linearE linear0.
  have equal := @norm_higher_differential_constant R X H NX NH GX GH
    (fun p => Z p) (fun p => ev p) (fun p => ZN p) (fun p => laws p)
    U interior 0 0 zero_eval i x Ux.
  have same j : @constant_higher_form R (fun p => Z p) 0 j = 0 by case: j.
  rewrite same in equal.
  exact: (@norm_higher_differential_unique R X H NX NH GX GH
    (fun p => Z p) (fun p => ev p) (fun p => ZN p) (fun p => laws p)
    U zero_source i x _ _ (regularity_jet_actual (zero_sm i) Ux) equal).
have source_bound i : (@ho_scaled_norm R T (JH i) (ZN i) (zero_jet U i) (K s) s (1/2) <= 0%E)%E.
  have holder0 : (holder_constant (K s) (zero_jet U i : T -> JH i) (1/2) <= 0%E)%E.
    apply: holder_constant_least_finite; split; first exact: lexx.
    by move=> x y Kx Ky; rewrite !(zero_value i _ (k_in _ _)) // mdistxx mul0r.
  have value0 x : K s x -> ZN i (zero_jet U i x) <= 0.
    move=> Kx; rewrite (zero_value i x (k_in x Kx)).
    by rewrite (real_seminorm_zero (continuous_multilinear_norm_is_norm GH (laws i)).1).
  have h0 := @ho_scaled_norm_bound R T (JH i) (ZN i) (zero_jet U i) (K s) s (1/2) 0 0 value0 holder0.
  by rewrite mulr0 addr0 in h0.
have found := estimate U B d zero_source interior (0%R:T) (K s) (s/2) s h a0 a1
  (fun _ => 0) G midpoint0 midpoint_s ball_in k_in W holder small open_ball strong
  d_holder a_holder zero_holder weak a00 a10 (fun _ => lexx 0) G0 bound difference
  (fun i _ => source_bound i) first.
have ratio : s/(s-s/2) = 2.
  have ns : s != 0 by rewrite (gt_eqF s0).
  field; try exact ns.
  have same : s*2-s=s by ring.
  by rewrite same.
rewrite ratio in found.
have source_sum : \sum_(i < q) s ^+ (val i)*(0:R)=0.
  by apply: big1=> i _; rewrite mulr0.
by rewrite source_sum /= addr0 in found.
Qed.

End DecayJetHigherInterior.
