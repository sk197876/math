(** Kolasiński, Lemma 10.5, equation (jc:first).
    Apply Lemma 6.24 to the homogeneous difference equation
    with inner and outer radii s and 2s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormClassOneUP NormRegularity
  NormRegularityOperations CurrentMapDifferential CoveringFamilyUP MetricClosedBalls
  SymmetricForms EllipticL2 FrozenSystemStatements RegularityEquationRestrict
  HolderConstant HoStatement HoQualitative PartialFunctionBasic
  RealPower RealPowerContinuity.
From MK2 Require Import HigherOrderEstimates LegendreSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetFirstInterior.
Variables (R : realType) (m l : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation T := (inner_metric_space IP).
Local Notation TH := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation U s := (@metric_open_ball R T (0%R:T) s).
Local Notation K s := (@metric_closed_ball R T (0%R:T) s).
Local Notation D s d := (@current_map_differential R m l (U s) d).
Local Notation zero_source := (fun _ : X => (0:H)).
Local Notation exponent := (m%:R/2).

Theorem mk2_10_5_homogeneous_first_estimate :
  (0 < m)%N ->
  exists eps Gamma : R, 0 < eps /\ 0 < Gamma /\
  forall (B : X -> A) (d : X -> Y) (s h L : R),
    0 < s ->
    (forall x, K (2*s) x -> mk2_6_19_W (1/4) 4 (B x)) ->
    elliptic_coefficient_holder_bound (K (2*s)) B (1/2) h ->
    real_power (2*s) (1/2)*h <= eps ->
    norm_class GX GY (U (2*s)) d 1%N ->
    (holder_constant (U (2*s)) (D (2*s) d : T -> TH) (1/2) < +oo)%E ->
    regularity_weak_equation (U (2*s)) B zero_source d ->
    (elliptic_ball_l2_norm (0%R:T) (2*s)
      (partial_function_total (fun x : T => (D (2*s) d x : TH))) <= L%:E)%E ->
    (@ho_scaled_norm R T TH NH (D (2*s) d) (K s) s (1/2) <=
      (Gamma*real_power s (-exponent)*L)%:E)%E.
Proof.
move=> m0.
have c0 : (0:R)<1/4 by rewrite divr_gt0 ?ltr0n.
have cM : (1/4:R)<4 by rewrite ltr_pdivrMr ?ltr0n // -natrM ltr1n.
have d0 : (0:R)<1/2 by rewrite divr_gt0 ?ltr0n.
have d1 : (1/2:R)<1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have [eps [Gamma [eps0 [Gamma0 interior]]]] :=
  @mk2_6_24_interior_estimates R m l (1/4) 4 (1/2) m0 c0 cM d0 d1.
exists eps,Gamma; split=> //; split=> //.
move=> B d s h L s0 ellipticity bound small smooth holder equation norm_bound.
have s_two : s < 2*s by rewrite -{1}(mul1r s) ltr_pM2r ?ltr1n.
have h_zero : holder_constant (K (2*s)) (zero_source : T -> TH) (1/2) = 0%E.
  apply/eqP; rewrite eq_le holder_constant_nonnegative andbT.
  apply: holder_constant_least_finite.
  split; first exact: lexx.
  by move=> x y _ _; rewrite mdistxx mul0r.
have source_continuous : norm_class_zero (inner_norm IP) NH (U (2*s)) zero_source.
  apply/(norm_class_zeroP GX GH).
  apply: norm_class_constant=> x Ux.
  exact: (@ho_open_ball_interior R m (0%R:T) (2*s) x Ux).
have [estimate _] := interior B zero_source d (0%R:T) s (2*s) h s0 s_two
  ellipticity bound small smooth holder source_continuous equation.
have gap : 2*s-s=s by ring.
rewrite gap h_zero mule0 adde0 in estimate.
apply: le_trans estimate _.
rewrite -(@real_power_negative_exponent R s exponent s0) muleA -EFinM.
rewrite [((Gamma*real_power s (-exponent))*L)%:E]EFinM.
have nonnegative : (0 <= (Gamma*real_power s (-exponent))%:E)%E.
  rewrite lee_fin.
  exact (mulr_ge0 (ltW Gamma0) (real_power_nonnegative s (-exponent))).
exact: (lee_wpmul2l nonnegative norm_bound).
Qed.

End DecayJetFirstInterior.
