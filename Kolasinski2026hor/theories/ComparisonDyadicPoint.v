(** Kolasiński, Lemma 10.13(1), at the origin. From the dyadic
    square-height and derivative estimates construct the polynomial
    with zero first jet and the intrinsic approximate set model. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric EuclideanOwnNormCompleteness ContinuousMultilinearSealed ContinuousMultilinearBanach
  ContinuousMultilinearNorm
  NormRegularity NormClassOneUP NormDifferentialUP NormHigherDifferentialUP CoveringFamilyUP MetricClosedBalls HausdorffMeasure
  MeasureUP MeasureBasic
  MeasureSubsetIntegral SummableRealFunctionUP PolynomialFunctions PolynomialRepresentations.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting ComparisonDyadicJetPolynomial ComparisonDyadicRemainder ComparisonDyadicTaylor
  ComparisonDyadicHeight ComparisonDyadicCentreBridge ComparisonDyadicCentre ComparisonDyadicCylinderMass
  ComparisonDyadicPolynomialRegularity ComparisonDyadicPolynomialIntegral ComparisonDyadicGraphCoordinates ComparisonDyadicSetModel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicPoint.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation Z j := (@ContinuousMultilinear.space R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ j := (@ContinuousMultilinear.laws R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis dim : (m <= n)%N.
Variables (A : set (X n)) (v : nat -> E m -> E l) (r M B M_A : R).
Variable D : nat -> forall j, E m -> Z j.
Local Notation s b := (((2:R)^-1)^+b*r).
Local Notation U b := (@metric_open_ball R (X m) (0:X m) (2*s b)).
Local Notation cut t := (A `&` @metric_closed_ball R (X n) (0:X n) t).
Local Notation err g := (fun z : X n => N l (q z-g (p z))).
Local Notation exponent := (m+2*k.+1)%N.
Local Notation I t g w := (is_measure_subset_integral H (cut t) (real_total_integrand (fun z => (err g z)^+2)) w%:E).

Theorem mk2_10_13_comparison_dyadic_point_at_origin :
  (0 < k)%N -> 0 < r <= 1 -> 0 <= M -> 0 <= B -> 0 <= M_A ->
  mk2_8_2_projections T p q -> measure_measurable H A -> @santilli_3_8_cylinder_mass R n m T A ->
  (forall rho, 0 < rho <= r -> (H (cut rho) <= (M_A*rho^+m)%:E)%E) ->
  (forall b, exists w : R, I (s b) (v b) w /\ w <= M*(s b)^+exponent) ->
  (forall b j, (j <= k.+1)%N -> forall x, U b x ->
      has_norm_higher_differential (N m) (fun d => ev d) (fun d => ZN d) (U b) (v b) j x (D b j x)) ->
  (forall b, norm_class_zero (N m) (ZN k.+1) (U b) (D b k.+1)) ->
  (forall x, N m x <= r/4 -> ZN k.+1 (D 0%N k.+1 x) <= B) ->
  (forall b j, (j <= k.+1)%N -> forall x, N m x <= s b/4 ->
      (s b)^+j * ZN j (D b.+1 j x-D b j x) <= M*(s b)^+k.+2) ->
  exists (P : PolynomialFunction (E m) (E l)) C d,
    (polynomial_degree P <= k)%N /\ P 0 = 0 /\ has_norm_differential (N m) (N l) setT P 0 0 /\
    0 < C /\ 0 < d /\
    (forall rho, 0 < rho < d -> exists w : R, I rho P w /\ w <= C*rho^+exponent) /\
    (forall alpha, 0 < alpha < 1 -> exists F, @santilli_3_8_candidate R n m T dim A 0 k alpha F).
Proof.
move=> k0 /[dup] radius /andP[r0 r1] M0 B0 M_A0 frame measured_A cylinder mass height smooth continuous_top initial increment.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have half0 : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
have s0 b : 0 < s b := mulr_gt0 (exprn_gt0 b half0) r0.
have quarter (x : R) (x0 : 0 <= x) : x/4 <= x.
  rewrite ler_pdivrMr ?ltr0n //.
  have h := ler_wpM2l x0 (ltac:(by rewrite ler1n) : (1:R) <= 4).
  by rewrite mulr1 in h.
have domain b x : N m x <= s b/4 -> U b x.
  move=> hx; rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  apply: le_lt_trans hx _; have pos := s0 b; lra.
have centre b : U b (0:E m) := domain b 0 (ltac:(by rewrite inner_norm0 divr_ge0 ?ltW ?ler0n)).
have complete_Y := @euclidean_own_norm_complete R l.
have complete j (_ : (j <= k)%N) := @continuous_multilinear_complete_general R j (E m) (E l) (Z j)
  (N m) (N l) (hN m) (hN l) (ev j) (ZN j) (hZ j) complete_Y.
have [J [P [degree [eval jets]]]] := @mk2_10_13_comparison_polynomial_from_dyadic_derivatives R (E m) (E l)
  (N m) (N l) (hN m) (hN l) (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) k r M (fun b => U b) v
  (fun b j => D b j 0) r0 M0 complete
  (fun b j inside => smooth b j (leq_trans inside (leqnSn k)) 0 (centre b))
  (fun b j inside => increment b j (leq_trans inside (leqnSn k)) 0
    (ltac:(by rewrite inner_norm0 divr_ge0 ?ltW ?ler0n))).
have top_diff b x (near : N m x <= s b/4) : ZN k.+1 (D b.+1 k.+1 x-D b k.+1 x) <= M*s b.
  have compare := increment b k.+1 (leqnn _) x near.
  have step : M*(s b)^+k.+2 = (s b)^+k.+1*(M*s b) by rewrite exprSr; ring.
  by rewrite step (ler_pM2l (exprn_gt0 _ (s0 b))) in compare.
pose B' := B+2*M*r.
have B'_0 : 0 <= B' := addr_ge0 B0 (mulr_ge0 (mulr_ge0 (@ler0n R 2) M0) (ltW r0)).
have estimate_top := @mk2_10_13_comparison_dyadic_highest_bound R (E m) (Z k.+1)
  (N m) (ZN k.+1) (continuous_multilinear_norm_is_norm (hN l) (hZ k.+1)).1
  (fun b x => D b k.+1 x) r M B r0 M0 initial top_diff.
pose C1 := (3*B'+2*M*k.+1%:R)*8^+k.+1.
have C1_0 : 0 <= C1.
  apply: mulr_ge0; last exact: exprn_ge0 _ (@ler0n R 8).
  apply: addr_ge0; first exact: mulr_ge0 (@ler0n R 3) B'_0.
  exact: mulr_ge0 (mulr_ge0 (@ler0n R 2) M0) (@ler0n R k.+1).
have comparison rho (rho0 : 0 < rho) (little : rho <= r/4) :=
  @mk2_10_13_comparison_dyadic_taylor R (E m) (E l) (N m) (N l) (hN m) (hN l)
    (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) k r M B' (fun b => U b) v D J
    radius M0 B'_0 smooth continuous_top (fun b x near => conj (domain b x near) (estimate_top b x near)) jets rho rho0 little.
pose C2 := 2*M*8^+exponent+2*C1^+2*M_A.
pose C := C2+1.
have C2_0 : 0 <= C2.
  apply: addr_ge0.
  - exact: mulr_ge0 (mulr_ge0 (@ler0n R 2) M0) (exprn_ge0 _ (@ler0n R 8)).
  exact: mulr_ge0 (mulr_ge0 (@ler0n R 2) (sqr_ge0 C1)) M_A0.
have one_le_C : 1 <= C by have h := lerD C2_0 (lexx (1:R)); rewrite add0r in h.
have C0 : 0 < C := lt_le_trans ltr01 one_le_C.
pose d := r/4.
have d0 : 0 < d by rewrite /d divr_gt0 ?ltr0n.
have height_P rho : 0 < rho < d -> measure_measurable H (cut rho) /\ exists w : R,
    I rho P w /\ w <= C*rho^+exponent.
  move=> /andP[rho0 rhod].
  have rho_r : rho <= r := le_trans (ltW rhod) (quarter r (ltW r0)).
  have measure_bound := mass rho (andb_true_intro (conj rho0 rho_r)).
  have finite : (H (cut rho) < +oo)%E := le_lt_trans measure_bound (ltry _).
  have fin : H (cut rho) \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative measure_H _)).
  have mass_E : H (cut rho) = (fine (H (cut rho)))%:E by rewrite fineK.
  have volume : fine (H (cut rho)) <= M_A*rho^+m by move: measure_bound; rewrite mass_E lee_fin.
  have [measured [w I_w]] := @mk2_10_13_comparison_polynomial_height_integral R m l T p q A P rho
    frame (le_trans rho_r r1) measured_A finite.
  split; first exact measured.
  exists w; split; first exact I_w.
  have [b [/andP[lower upper] taylor]] := comparison rho rho0 (ltW rhod).
  have [u [I_u u_bound]] := height b.
  have smaller : cut rho `<=` cut (s b).
    move=> z [Az Bz]; split=> //.
    exact: le_trans Bz (le_trans upper (quarter _ (ltW (s0 b)))).
  have s_rho : s b <= 8*rho.
    have h : s b < rho*8 by move: lower; rewrite ltr_pdivrMr ?ltr0n.
    by rewrite (mulrC 8 rho); exact: ltW h.
  have heights z : cut rho z -> 0 <= err (v b) z /\ 0 <= err P z <= err (v b) z+C1*rho^+k.+1.
    move=> [_ Bz]; split; first exact: inner_norm_nonnegative.
    have Bp : N m (p z) <= rho.
      apply: le_trans (menne_projection_contract (mk2_8_2_projections_menne frame) z).1 _.
      by move: Bz; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
    have error := taylor (p z) Bp.
    rewrite -eval in error.
    rewrite inner_norm_nonnegative /=.
    have eq : q z-P (p z) = (q z-v b (p z))+(v b (p z)-P (p z)) by rewrite addrA subrK.
    rewrite {1}eq; exact: le_trans (inner_norm_triangle (IP l) _ _) (lerD (lexx _) error).
  have bound := @mk2_10_13_comparison_dyadic_height R (X n) H (cut (s b)) (cut rho) (err (v b)) (err P)
    m k (s b) rho M C1 M_A u w (fine (H (cut rho))) measure_H measured smaller mass_E rho0 (s0 b) s_rho
    M0 C1_0 M_A0 volume u_bound heights I_u I_w.
  apply: le_trans bound (ler_wpM2r (exprn_ge0 _ (ltW rho0)) _).
  by rewrite /C lerDl.
have [[DP differential] [L [L0 lip_P]]] := @mk2_10_13_comparison_polynomial_regularity R m l P.
have centre_height := @mk2_10_13_comparison_dyadic_centre_values R (X n) (E m) (E l)
  (N m) (N l) (hN m) (hN l) H m k p q P (fun rho => cut rho) C d L measure_H d0 C0 L0 lip_P height_P
  (@mk2_10_13_comparison_order_one_cylinder_mass R m l T p q A frame cylinder).
have [P0 DP0] := @mk2_10_13_comparison_dyadic_centre_vanishes R (E m) (E l) (N m) (N l) (hN m) (hN l)
  P DP k (1+L) k0 (addr_ge0 ler01 L0) differential centre_height.
rewrite DP0 in differential.
have [F [degree_F [F0 [DF [_ geometric]]]]] := @mk2_10_13_comparison_intrinsic_polynomial R m l T p q dim P frame P0 differential.
exists P, C, d; split; first exact degree.
split; first exact P0.
split; first exact differential.
split; first exact C0.
split; first exact d0.
split; first by move=> rho near; exact: (height_P rho near).2.
move=> alpha alpha_range; exists F.
exact: (@mk2_10_13_comparison_approximate_set_model R n m k T dim F A (err P) C d alpha
  alpha_range d0 (ltW C0) (leq_trans degree_F degree) F0 DF cylinder
  (fun z => inner_norm_nonnegative (IP l) _) (fun z _ => geometric z) height_P).
Qed.

End ComparisonDyadicPoint.
