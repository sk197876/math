(** Federer (1969), 5.2.6, pp. 540–541, as used in 5.2.14, p. 553:
    a map g of class 1 on the ball U(b,rho) with bounded differential
    which satisfies the homogeneous weak equation
    int <Dg(x) o Dtheta(x), A> dL^m x = 0 for all tests theta is an
    A harmonic function. The coordinates of g define distributions
    satisfying the hypotheses of 5.2.6, and the continuous densities
    furnished by 5.2.6 agree with the coordinates of g. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  FieldCoordinateFunctional FieldCoordinateExpansion EuclideanInnerProduct
  EuclideanRankOneInner EuclideanHomInnerCharts HomInnerCoordinates
  EuclideanCoordinateMetric EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormClassOneUP
  NormRegularity NormRegularityLinearMaps NormRegularityOperations
  NormRegularityBilinear NormRegularityFiniteSum CoveringFamilyUP
  MetricClosedBalls SymmetricForms CurrentMapDifferential SmoothCompactSet
  SmoothFunctionSupport SmoothTestSpaces SmoothTestEvaluation Distributions
  MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  RealSubsetIntegralGraph RealSubsetIntegralAgreement SummableRealFunctionUP
  SummableRealArithmetic EllipticSystemForms ConstantEllipticHarmonic
  EllipticCoordinateEnergy EllipticFiniteTestIntegrals EllipticScalarGradient
  EllipticScalarTestValues EllipticDistributionSystem
  EllipticDistributionLimitUP EllipticScalarDensityLimit
  EllipticScalarDistributionUnique EllipticDensityDifferentialAction
  EllipticGradientTestBound EllipticInwardBalls EllipticDistributionRegularity
  EllipticContinuousDensityDistribution EuclideanBallVolume
  InnerNormedTopology BorelRegularMeasureUP CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureFiniteCharacteristicIntegral
  LatticeL1ApproximationLaws EuclideanStiefelInnerSplitting.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_scaled_product_bound]: the elementary
    inequality 2 a b <= a^2/t + t b^2 for t > 0, optimised in t,
    which gives the Schwarz inequality used for the second display
    of Federer 5.2.6, p. 540. *)
Lemma elliptic_scaled_product_bound (R : realType) (G al be : R) :
  0 <= al -> 0 <= be ->
  (forall t, 0 < t -> 2 * G <= al / t + t * be) ->
  G <= Num.sqrt al * Num.sqrt be.
Proof.
move=> hal hbe hG.
have [hA0|hApos] := eqVneq al 0.
  rewrite hA0 sqrtr0 mul0r; apply/negPn/negP; rewrite -ltNge=> hGp.
  have ht : 0 < G / (be + 1) by rewrite divr_gt0 // ltr_wpDl.
  have h := hG _ ht; rewrite hA0 mul0r add0r in h.
  have hlt : G / (be + 1) * be < G.
    rewrite mulrAC ltr_pdivrMr ?ltr_wpDl //.
    by rewrite ltr_pM2l // ltrDl.
  lra.
have [hB0|hBpos] := eqVneq be 0.
  rewrite hB0 sqrtr0 mulr0; apply/negPn/negP; rewrite -ltNge=> hGp.
  have ht : 0 < (al + 1) / G by rewrite divr_gt0 // ltr_wpDl.
  have h := hG _ ht; rewrite hB0 mulr0 addr0 in h.
  have hlt : al / ((al + 1) / G) < G.
    rewrite invf_div mulrA ltr_pdivrMr ?ltr_wpDl //.
    by rewrite mulrC ltr_pM2l // ltrDl.
  lra.
have ha : 0 < al by rewrite lt_neqAle eq_sym hApos.
have hb : 0 < be by rewrite lt_neqAle eq_sym hBpos.
have hsa : 0 < Num.sqrt al by rewrite sqrtr_gt0.
have hsb : 0 < Num.sqrt be by rewrite sqrtr_gt0.
have ht : 0 < Num.sqrt al / Num.sqrt be by rewrite divr_gt0.
have h := hG _ ht.
have key (a0 b0 x y : R) : 0 < x -> 0 < y -> a0 = x ^+ 2 -> b0 = y ^+ 2 ->
    a0 / (x / y) + x / y * b0 = 2 * (x * y).
  move=> hx hy -> ->; field.
  by rewrite (gt_eqF hx) (gt_eqF hy).
have hE := key al be _ _ hsa hsb (esym (sqr_sqrtr (ltW ha)))
  (esym (sqr_sqrtr (ltW hb))).
rewrite hE in h.
by rewrite -(ler_pM2l (_ : 0 < 2 :> R)) ?ltr0n.
Qed.

(** Source for [elliptic_open_ball_measure]: the Lebesgue measure
    of the ball U(b,r) is alpha(m) r^m, Federer 2.7.16, p. 135, as
    used in 5.2.1, p. 532. *)
Lemma elliptic_open_ball_measure (R : realType) m
    (b : inner_metric_space (@euclidean_inner_productP R m)) (r : R) :
  0 < r -> @euclidean_lebesgue_measure R m (metric_open_ball b r) =
    (euclidean_unit_ball_volume R m * r ^+ m)%:E.
Proof.
move=> hr.
have hBall : metric_open_ball b r =
    [set x : inner_metric_space (@euclidean_inner_productP R m) |
      `|x - b| < r].
  apply/seteqP; split=> x;
  by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE
    inner_norm_topologyE.
by rewrite hBall; exact: euclidean_ball_measure.
Qed.

(** Source for [elliptic_open_ball_measurable]: open balls are
    Lebesgue measurable, Federer 2.2.3, p. 60, and 2.7.16(1),
    p. 135. *)
Lemma elliptic_open_ball_measurable (R : realType) m
    (b : inner_metric_space (@euclidean_inner_productP R m)) (r : R) :
  measure_measurable (@euclidean_lebesgue_measure R m)
    (metric_open_ball b r).
Proof.
apply: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)).
exact: metric_open_ball_open.
Qed.

Section ClassOneWeakHarmonic.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation B i j := (euclidean_rank_one_hom (e i) (v j)).
Variables (b : T) (rho : R).
Local Notation U := (metric_open_ball b rho).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation DP i := (@distribution_test_directional_derivative R X R^o
  NX NS GX GS U hU E ev hE D hD (e i)).
Local Notation Der i := (@distribution_directional_derivative R X R^o
  NX NS GX GS U hU E ev hE D hD (e i)).
Local Notation Dm := (@current_map_differential R m k U).
Local Notation P j := (@field_coordinate_functional R k j).

(** Source for [elliptic_coordinate_bounded]: the coordinate
    functions of R^(n-m) are bounded linear, Federer 1.7.1,
    p. 28. *)
Lemma elliptic_coordinate_bounded j : norm_bounded_linear NY NS (P j).
Proof.
exists 1; split; first exact: ler01.
move=> y; change (`|y j| <= 1 * NY y).
by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
Qed.

Variable g : X -> Y.
Hypothesis hg : norm_class GX GY U g 1%N.

(** Source for [elliptic_class_one_differential]: the
    differential of a map of class 1 at each point of its open
    domain, Federer 3.1.11, p. 220, with Dg as in 4.1.7, p. 359. *)
Lemma elliptic_class_one_differential x :
  U x -> has_norm_differential NX NY U g x (Dm g x).
Proof.
move=> hx.
have [L hL] := (@norm_class_firstP R X Y NX NY GX GY U g).1 hg.
have hActual := norm_class_one_differential hL hx.
by rewrite (current_map_differential_unique hActual).
Qed.

(** Source for [elliptic_class_one_coordinate]: the coordinates
    of a map of class 1 are of class 1, Federer 3.1.11, p. 220. *)
Lemma elliptic_class_one_coordinate j :
  norm_class GX GS U (fun x => g x j) 1%N.
Proof.
exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U
  g (P j) 1%N (elliptic_coordinate_bounded j) hg).
Qed.

(** Source for [elliptic_class_one_coordinate_gradient]: the
    partial derivatives of the coordinates are the entries of
    Dg, Federer 5.2.6, p. 541. *)
Lemma elliptic_class_one_coordinate_gradient x i j :
  U x -> elliptic_scalar_gradient U (fun y => g y j) x (e i) = Dm g x (e i) j.
Proof.
move=> hx.
have hEval := norm_differential_postcompose GX
  (elliptic_class_one_differential hx) (elliptic_coordinate_bounded j).
by rewrite (elliptic_scalar_gradient_correct hEval) hom_compE.
Qed.

(** Source for [elliptic_scalar_tests_vector_test]: the test
    theta in D[U, R^(n-m)] with coordinates theta_j, Federer
    5.2.6, p. 540; its partial derivatives are the derivatives
    of the scalar tests. *)
Lemma elliptic_scalar_tests_vector_test (th : 'I_k -> DT) :
  let Th := fun x => \sum_(j < k) tv (th j) x *: v j in
  is_elliptic_system_test U Th /\
  forall x i j, U x -> Dm Th x (e i) j = tv (DP i (th j)) x.
Proof.
move=> Th.
have hClass : norm_class_all_orders GX GY U Th.
  move=> q; apply: norm_class_finite_sum=> [x hx|j]; first exact: hU.
  apply: norm_class_scalar_product.
  - exact: (smooth_test_value_smooth hE (th j) q).
  - exact: (norm_class_constant GX GY (v j) q hU).
have hSupp j := smooth_test_support_bound hE (th j).
have [K hK] := choice hSupp.
pose C := \big[setU/set0]_(j <- index_enum 'I_k)
  smooth_compact_carrier (K j).
have hCU : C `<=` U.
  rewrite /C; elim/big_ind: _ => //.
  - by move=> A1 A2 h1 h2 x [hx|hx]; [exact: h1|exact: h2].
  - by move=> j _; exact: smooth_compact_in_domain.
have hCN : @compact XT C.
  apply: bigsetU_compact=> j _.
  have h := smooth_compact_is_compact (K j).
  by rewrite (_ : [set x : XT | _] = smooth_compact_carrier (K j)) in h.
have hCT : compact [set x : T | C x].
  have h := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hCN.
  rewrite image_id in h; exact: h.
have hOff j x : ~ C x -> tv (th j) x = 0.
  move=> hx.
  have hj : ~ smooth_compact_carrier (K j) x.
    move=> hKx; apply: hx; rewrite /C.
    rewrite (bigD1_seq j) ?mem_index_enum ?index_enum_uniq //=.
    by left.
  have h := (smooth_function_compact_support_iff hE (K j)
    (smooth_test_inclusion hE (th j))).1 (hK j) x hj.
  exact: h.
have hTest : is_elliptic_system_test U Th.
  split; first exact: hClass.
  exists C; split; first exact: hCT.
  split; first exact: hCU.
  move=> x hx; rewrite /Th; apply: big1=> j _.
  by rewrite hOff // scale0r.
split; first exact: hTest.
have [p [hp hpD]] := @elliptic_system_test_scalar_coordinates R m k U hU Th
  hTest.
have hpj j : p j = th j.
  apply: smooth_test_values_extensional=> x hx.
  change (tv (p j) x = tv (th j) x).
  rewrite hp // /Th.
  have hExp := field_coordinate_expansion [ffun l => tv (th l) x].
  transitivity ([ffun l => tv (th l) x] j); last by rewrite ffunE.
  rewrite -hExp; congr (_ j).
  by congr fun_of_fin; apply: eq_bigr=> l _; rewrite ffunE.
move=> x i j hx.
by rewrite -hpD // hpj.
Qed.

(** Source for [elliptic_weak_distributional_equation]: the
    distributions with densities the coordinates of g satisfy the
    equation of Federer 5.2.6, p. 540, first display, when g
    satisfies the homogeneous weak equation of 5.2.14, p. 553. *)
Lemma elliptic_weak_distributional_equation (A : S_m H R^o 2)
    (Dist : 'I_k -> DD) :
  (forall j, @is_elliptic_scalar_distribution_density R m U hU (Dist j)
    (fun x => g x j)) ->
  (forall th, is_elliptic_system_test U th ->
    is_elliptic_energy U (fun _ => A) (Dm g) (Dm th) 0) ->
  @is_elliptic_distributional_equation R m k U hU A Dist.
Proof.
move=> hDens hWeak th.
have [hTest hDer] := elliptic_scalar_tests_vector_test th.
set Th := fun x => _ in hTest hDer.
have hW := hWeak Th hTest.
pose coeff i j l q := elliptic_form_value A (B i j) (B l q).
pose summand i j l q x :=
  coeff i j l q * (Dm g x (e l) q * tv (DP i (th j)) x).
pose a i j l q := coeff i j l q * dv (Der l (Dist q)) (DP i (th j)).
have hTerm i j l q : is_measure_subset_integral mu U
    (real_total_integrand (summand i j l q)) (a i j l q)%:E.
  have hAct := @elliptic_density_directional_action R m U hU
    (fun x => g x q) (Dist q) (e l) (elliptic_class_one_coordinate q)
    (hDens q) (DP i (th j)).
  have hAgree : is_measure_subset_integral mu U
      (real_total_integrand (fun x => Dm g x (e l) q * tv (DP i (th j)) x))
      (dv (Der l (Dist q)) (DP i (th j)))%:E.
    apply: (@real_subset_integral_agreement R X mu U _ _ _ _ hAct)=> x hx.
    by rewrite elliptic_class_one_coordinate_gradient.
  exact: (elliptic_test_subset_integral_scale hm _ hAgree).
have hSum : is_measure_subset_integral mu U
    (real_total_integrand (fun x => \sum_(i < m) \sum_(j < k)
      \sum_(l < m) \sum_(q < k) summand i j l q x))
    (\sum_(i < m) \sum_(j < k) \sum_(l < m) \sum_(q < k) a i j l q)%:E.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> l.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> q.
  exact: hTerm.
have hEnergy : is_measure_subset_integral mu U
    (real_total_integrand (fun x => elliptic_form_value A (Dm g x) (Dm Th x)))
    (\sum_(i < m) \sum_(j < k) \sum_(l < m) \sum_(q < k) a i j l q)%:E.
  apply: (@real_subset_integral_agreement R X mu U _ _ _ _ hSum)=> x hx.
  rewrite (elliptic_form_symmetric_bilinear A).2.
  rewrite elliptic_coordinate_energy pair_bigA.
  apply: eq_bigr=> -[i j] _.
  rewrite pair_bigA.
  apply: eq_bigr=> -[l q] _.
  rewrite /summand /coeff -(hDer x i j hx).
  set u := Dm Th x (e i) j.
  set w := Dm g x (e l) q.
  set c := elliptic_form_value A (B i j) (B l q).
  by rewrite (mulrC (u * w) c) (mulrC u w).
have hEq := measure_integral_unique hW hEnergy.
by apply/esym/EFin_inj.
Qed.

(** Source for [elliptic_test_value_outside]: a test in D(U,R)
    vanishes outside U, Federer 4.1.1, p. 344. *)
Lemma elliptic_test_value_outside (p : DT) x : ~ U x -> tv p x = 0.
Proof.
move=> hx.
have [K hK] := smooth_test_support_bound hE p.
apply: ((smooth_function_compact_support_iff hE K
  (smooth_test_inclusion hE p)).1 hK x).
by move=> hKx; exact: hx (smooth_compact_in_domain K x hKx).
Qed.

(** Source for [elliptic_hom_norm_square]: the square of the
    norm of 1.7.9, p. 35, is the sum of the squares of the
    entries <e_i, L(e_j)>. *)
Lemma elliptic_hom_norm_square (L : H) :
  NH L ^+ 2 = \sum_(i < m) \sum_(j < k) L (e i) j ^+ 2.
Proof.
rewrite inner_norm_sqr /euclidean_hom_inner_product.
rewrite (@hom_inner_orthonormal_sum R X Y _ _ hX hY
  m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
by apply: eq_bigr=> i _; apply: eq_bigr=> j _; rewrite expr2.
Qed.

(** Source for [elliptic_bounded_gradient_distribution_bound]:
    the second display of Federer 5.2.6, p. 540, for the
    distributions given by the coordinates of g, when |Dg| is
    bounded by S on U. *)
Lemma elliptic_bounded_gradient_distribution_bound (Dist : 'I_k -> DD)
    (S : R) :
  0 < rho -> 0 <= S ->
  (forall j, @is_elliptic_scalar_distribution_density R m U hU (Dist j)
    (fun x => g x j)) ->
  (forall x, U x -> NH (Dm g x) <= S) ->
  @has_elliptic_distributional_gradient_bound R m k U hU Dist
    ((S + 1) * Num.sqrt (euclidean_unit_ball_volume R m * rho ^+ m)).
Proof.
move=> hr hS hDens hBound.
pose S1 := S + 1.
have hS1 : 0 < S1 by rewrite /S1 ltr_wpDl.
pose V := euclidean_unit_ball_volume R m * rho ^+ m.
have hV : 0 < V.
  exact: mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m hr).
split; first by rewrite mulr_ge0 // ?sqrtr_ge0 // ltW.
move=> w.
have hSq i j : exists a : R, is_measure_integral mu
    (real_total_integrand (fun x => tv (w i j) x ^+ 2)) a%:E.
  have [c hc] := @elliptic_density_pairing_finite R m U hU (tv (w i j))
    (smooth_test_value_smooth hE (w i j) 0%N) (w i j).
  exists c.
  suff -> : (fun x => tv (w i j) x ^+ 2) =
    (fun x => tv (w i j) x * tv (w i j) x) by exact: hc.
  by apply: funext=> x; rewrite expr2.
have hSq1 i : exists a : 'I_k -> R, forall j, is_measure_integral mu
    (real_total_integrand (fun x => tv (w i j) x ^+ 2)) (a j)%:E.
  by have [c hc] := choice (hSq i); exists c.
have [a ha] := choice hSq1.
pose W x := \sum_(i < m) \sum_(j < k) tv (w i j) x ^+ 2.
pose s := \sum_(i < m) \sum_(j < k) a i j.
have hW : is_measure_integral mu (real_total_integrand W) s%:E.
  apply: (elliptic_finite_test_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_integrals_sum hm)=> j.
  exact: ha.
have hW0 x : 0 <= W x.
  by apply: sumr_ge0=> i _; apply: sumr_ge0=> j _; exact: sqr_ge0.
have hs : 0 <= s.
  exact: (elliptic_total_integral_le hm (real_total_zero_integral hm) hW hW0).
have hWoff x : ~ U x -> W x = 0.
  move=> hx; apply: big1=> i _; apply: big1=> j _.
  by rewrite elliptic_test_value_outside // expr0n.
exists (Num.sqrt s); split; first exact: sqrtr_ge0.
split.
  rewrite sqr_sqrtr //.
  exact: ((@real_subset_integral_total R T mu U W W s%:E
    (fun _ _ => erefl _) hWoff).2 hW).
pose F x := \sum_(i < m) \sum_(j < k) Dm g x (e i) j * tv (w i j) x.
pose G := \sum_(i < m) \sum_(j < k) dv (Der i (Dist j)) (w i j).
have hFU : is_measure_subset_integral mu U (real_total_integrand F) G%:E.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  have hAct := @elliptic_density_directional_action R m U hU
    (fun x => g x j) (Dist j) (e i) (elliptic_class_one_coordinate j)
    (hDens j) (w i j).
  apply: (@real_subset_integral_agreement R X mu U _ _ _ _ hAct)=> x hx.
  by rewrite elliptic_class_one_coordinate_gradient.
have hFoff x : ~ U x -> F x = 0.
  move=> hx; apply: big1=> i _; apply: big1=> j _.
  by rewrite elliptic_test_value_outside // mulr0.
have hF := (@real_subset_integral_total R T mu U F F G%:E
  (fun _ _ => erefl _) hFoff).1 hFU.
have hF2 := real_total_integral_scale hm 2 hF.
have hChi := @CharacteristicFunction.laws R X U.
pose chi := @CharacteristicFunction.value R X U.
have hGt (t : R) : 0 < t -> 2 * G <= S1 ^+ 2 * V / t + t * s.
  move=> ht.
  have hc : 0 < S1 ^+ 2 / t by rewrite divr_gt0 // exprn_gt0.
  have hC := @measure_positive_characteristic_integral R X mu hm U chi
    (S1 ^+ 2 / t) hChi (elliptic_open_ball_measurable b rho) hc.
  rewrite elliptic_open_ball_measure // -EFinM in hC.
  have hTW := real_total_integral_scale hm t hW.
  have hSum := real_total_integral_add hm hC hTW.
  have hle := elliptic_total_integral_le hm hF2 hSum.
  have hEq : S1 ^+ 2 / t * V + t * s = S1 ^+ 2 * V / t + t * s.
    by rewrite mulrAC.
  rewrite -hEq; apply: hle=> x.
  case: (pselect (U x))=> hx; last first.
    rewrite hFoff // hWoff // /chi (characteristic_off_set hChi hx).
    by rewrite !mulr0 addr0.
  rewrite /chi (characteristic_on_set hChi hx) mulr1.
  have hN := elliptic_hom_norm_square (Dm g x).
  have hNS : NH (Dm g x) ^+ 2 <= S1 ^+ 2.
    have h0 := inner_norm_nonnegative hH (Dm g x).
    rewrite ler_sqr ?nnegrE ?h0 ?(ltW hS1) //.
    by apply: le_trans (hBound x hx) _; rewrite /S1 lerDl.
  have hTerm (u z : R) : 2 * (u * z) <= u ^+ 2 / t + t * z ^+ 2.
    have hId : u ^+ 2 / t + t * z ^+ 2 - 2 * (u * z) = (u - t * z) ^+ 2 / t.
      by field; rewrite gt_eqF.
    rewrite -subr_ge0 hId.
    by apply: divr_ge0; [exact: sqr_ge0|exact: ltW].
  have hPoint : 2 * F x <= NH (Dm g x) ^+ 2 / t + t * W x.
    rewrite hN /F /W mulr_sumr mulr_suml mulr_sumr -big_split /=.
    apply: ler_sum=> i _.
    rewrite mulr_sumr mulr_suml mulr_sumr -big_split /=.
    by apply: ler_sum=> j _; exact: hTerm.
  apply: le_trans hPoint _.
  by rewrite lerD2r ler_pM2r ?invr_gt0.
have hGb := elliptic_scaled_product_bound (mulr_ge0 (sqr_ge0 S1) (ltW hV)) hs
  (fun t ht => hGt t ht).
rewrite sqrtrM ?sqr_ge0 // sqrtr_sqr (ger0_norm (ltW hS1)) in hGb.
exact: hGb.
Qed.

(** Source for [elliptic_class_one_weak_harmonic]: Federer 5.2.14,
    p. 553, the inference from the homogeneous weak equation for the
    map g of class 1 to its A harmonicity, by 5.2.6, pp. 540–541. *)
Theorem elliptic_class_one_weak_harmonic (A : S_m H R^o 2) (S : R) :
  0 < rho -> is_strongly_elliptic_form A -> 0 <= S ->
  (forall x, U x -> NH (Dm g x) <= S) ->
  (forall th, is_elliptic_system_test U th ->
    is_elliptic_energy U (fun _ => A) (Dm g) (Dm th) 0) ->
  is_constant_elliptic_harmonic U A g.
Proof.
move=> hr hA hS hB hWeak.
have hDist j : exists T0 : DD,
    @is_elliptic_scalar_distribution_density R m U hU T0 (fun x => g x j).
  exact: (@elliptic_continuous_density_distribution R m U hU (fun x => g x j)
    (norm_class_lower (leq0n 1%N) (elliptic_class_one_coordinate j))).
have [Dist hDens] := choice hDist.
have hEq := elliptic_weak_distributional_equation hDens hWeak.
have hGrad := elliptic_bounded_gradient_distribution_bound hr hS hDens hB.
have [g' [hHarm [_ hDens']]] := @federer_5_2_6_strongly_elliptic R m k b rho
  A _ Dist hr hA hEq hGrad.
split; last exact: hWeak.
have hAgree x : U x -> g' x = g x.
  move=> hx; apply/ffunP=> j.
  have hc' := @norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U
    g' (P j) 0%N (elliptic_coordinate_bounded j) (hHarm.1 0%N).
  have hc := norm_class_lower (leq0n 1%N) (elliptic_class_one_coordinate j).
  exact: (@elliptic_continuous_scalar_distribution_unique R m U hU (Dist j)
    (fun y => g' y j) (fun y => g y j)
    (@elliptic_scalar_class_zero_continuous R m U _ (norm_class_continuous hc'))
    (@elliptic_scalar_class_zero_continuous R m U _ (norm_class_continuous hc))
    (hDens' j) (hDens j) x hx).
by move=> q; exact: (norm_class_domain_agreement hAgree (hHarm.1 q)).
Qed.
End ClassOneWeakHarmonic.
