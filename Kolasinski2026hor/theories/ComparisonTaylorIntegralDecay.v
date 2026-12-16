(** Kolasiński, Lemma 10.16(a). In the integral alternative,
    choose the Taylor scale from the manuscript. The resulting
    differential bounds hold with one constant for all the
    orders through k+1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormHigherDifferentialUP NormClassOneUP ContinuousMultilinearSealed
  CoveringFamilyUP EuclideanLebesgueDimensions MeasureSubsetIntegral SummableRealFunctionUP
  RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From MK2 Require Import ComparisonTaylorIntegralEstimate ComparisonDyadicInterpolationScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonTaylorIntegralDecay.
Variables (R : realType) (m l k : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Z i := (@ContinuousMultilinear.space R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation B := (@metric_open_ball R (X m) 0 (1/2)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation HD f i x z := (has_norm_higher_differential (N m) (fun i => ev i) (fun i => ZN i) B f i x z).
Local Notation d := (m+k.+1)%N.
Local Notation b := (d+k)%N.

Theorem mk2_10_16_taylor_integral_decay :
  exists C : R, 0 <= C /\
  forall (f : X m -> X l) (D : forall i, X m -> Z i) (L M s : R) x j,
    0 < s <= 1 -> N m x <= 1/4 -> 0 <= M -> (j <= k.+1)%N ->
    is_measure_subset_integral Leb B (real_total_integrand (fun y => N l (f y))) L%:E ->
    L <= M*s^+(2*k.+1) ->
    (forall y, B y -> ZN b.+1 (D b.+1 y) <= M) ->
    (forall i, (i <= b.+1)%N -> forall y, B y -> HD f i y (D i y)) ->
    norm_class_zero (N m) (ZN b.+1) B (D b.+1) ->
    ZN j (D j x) <= C*M*s^+k.+1.
Proof.
have ord_bound j : (j <= k.+1)%N -> (j <= b)%N.
  move=> j_le; exact: (leq_trans j_le (leq_trans (leq_addl _ _) (leq_addr _ _))).
have each (j : 'I_k.+2) := @mk2_10_16_taylor_integral_derivative_bound R m l b j (ord_bound j (ltn_ord j)).
have [c hc] := choice each.
pose K := \sum_(j < k.+2) c j.
have K0 : 0 <= K by apply: sumr_ge0=> j _; exact: (hc j).1.
pose F := real_power (8:R) d%:R+1.
have F0 : 0 <= F := addr_ge0 (real_power_nonnegative _ _) ler01.
exists (K*F); split; first exact: mulr_ge0 K0 F0.
move=> f D L M s x j /[dup] s_range /andP[s0 _] x4 M0 j_le integral_L cap_L top regular continuous_top.
pose i := @Ordinal k.+2 j j_le.
have ci : c i <= K.
  rewrite /K (bigD1 i) //= lerDl.
  by apply: sumr_ge0=> p _; exact: (hc p).1.
have second : (d <= b.+1-j)%N.
  have rewrite_b : b.+1 = (d+k.+1)%N := esym (addnS d k).
  have jb1 : (j <= b.+1)%N := leq_trans (ord_bound j j_le) (leqnSn _).
  by rewrite leq_subRL // rewrite_b (addnC j d) leq_add2l.
have M_power : real_power s (2*k.+1%:R) = s^+(2*k.+1).
  by rewrite -natrM real_power_natural_exponent ?ltW.
pose h := real_power s (k.+1%:R / d%:R)/8.
have k0 : 0 < (k.+1%:R : R) by rewrite ltr0n.
have d0 : 0 < (d%:R : R) by rewrite ltr0n addnS.
have a_range : 0 <= ((m+j)%:R : R) <= d%:R by rewrite ler0n ler_nat leq_add2l.
have b_range : (d%:R : R) <= (b.+1-j)%:R by rewrite ler_nat.
have [h_range cap_h] := @mk2_10_13_comparison_interpolation_scale R d%:R k.+1%:R
  (m+j)%:R (b.+1-j)%:R s M k0 d0 a_range b_range s_range M0.
have h0 := (andP h_range).1.
have htop := (hc i).2 f D L M h x h_range x4 M0 integral_L top regular continuous_top.
change (is_true (ZN j (D j x) <= c i*((h^+(m+j))^-1*L+h^+(b.+1-j)*M))) in htop.
rewrite (@real_power_negative_exponent R h (m+j)%:R h0)
  !(@real_power_natural_exponent R h _ (ltW h0)) M_power
  (@real_power_natural_exponent R s k.+1 (ltW s0)) in cap_h.
have local : (h^+(m+j))^-1*L+h^+(b.+1-j)*M <= M*F*s^+k.+1.
  apply: le_trans _ cap_h; apply: lerD (lexx _).
  have factor : 0 <= (h^+(m+j))^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  exact: (@ler_wpM2l R (h^+(m+j))^-1 factor _ _ cap_L).
have D_cap := le_trans htop (@ler_wpM2l R (c i) (hc i).1 _ _ local).
have factor0 : 0 <= M*F*s^+k.+1 := mulr_ge0 (mulr_ge0 M0 F0) (exprn_ge0 _ (ltW s0)).
apply: le_trans D_cap _.
have e : K*(M*F*s^+k.+1) = K*F*M*s^+k.+1 by ring.
rewrite -e; exact: (@ler_wpM2r R _ factor0 _ _ ci).
Qed.

End ComparisonTaylorIntegralDecay.
