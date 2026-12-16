(** Kolasiński, Lemma 10.16(a). Bound a differential at a point in
    the quarter ball by the L¹ norm on the half ball and the
    supremum norm of the top differential. Use the Taylor polynomial
    of the translated and dilated function on the unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  Hom SubspaceCarrier HilbertFormCompactness RealNormUP NormDifferentialUP NormOpenDomainLaws NormClassOneUP NormHigherDifferentialUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm PolynomialFunctions PolynomialRepresentations
  CoveringFamilyUP MetricClosedBalls EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanBallVolume RadonMeasureUP
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  RestrictedAlmostEverywhere RestrictedIntegralIdentity PartialFunctionBasic PartialExtendedOrderLoci ExtendedRealOrderTopology
  MeasureIntegralComparison MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm SummableRealFunctionUP SummableRealArithmetic.
From MK2 Require Import ComparisonAffineIntegral ComparisonPolynomialSpace ComparisonPolynomialIntegral
  ComparisonPolynomialJetBound ComparisonTaylorRescale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonTaylorIntegralEstimate.
Variables (R : realType) (m l b j : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Z i := (@ContinuousMultilinear.space R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ i := (@ContinuousMultilinear.laws R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation U := (@metric_open_ball R (X m) 0 1).
Local Notation B := (@metric_open_ball R (X m) 0 (1/2)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation alpha := (@euclidean_unit_ball_volume R m).
Local Notation HD V f i x z := (has_norm_higher_differential (N m) (fun i => ev i) (fun i => ZN i) V f i x z).

Theorem mk2_10_16_taylor_integral_derivative_bound :
  (j <= b)%N -> exists C : R, 0 <= C /\
  forall (f : X m -> X l) (D : forall i, X m -> Z i) (L M h : R) x,
    0 < h <= 1/8 -> N m x <= 1/4 -> 0 <= M ->
    is_measure_subset_integral Leb B (real_total_integrand (fun y => N l (f y))) L%:E ->
    (forall y, B y -> ZN b.+1 (D b.+1 y) <= M) ->
    (forall i, (i <= b.+1)%N -> forall y, B y -> HD B f i y (D i y)) ->
    norm_class_zero (N m) (ZN b.+1) B (D b.+1) ->
    ZN j (D j x) <= C*((h^+(m+j))^-1*L+h^+(b.+1-j)*M).
Proof.
move=> jb.
have [C [C0 bound_C]] := @mk2_10_16_polynomial_differential_lone_bound R m l b.+1 j.
pose A := Num.max 1 (3*alpha).
have A1 : 1 <= A by rewrite /A le_max lexx.
have A0 := le_trans ler01 A1.
exists (C*A); split; first exact: mulr_ge0 C0 A0.
move=> f D L M h x /andP[h0 h8] x4 M0 integral_L top regular continuous_top.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have measure_mu := measure_restrict_is_measure measure_Leb U.
have radon_Leb := @euclidean_lebesgue_radon R m.
have measured_U := @radon_open_measurable R (X m) Leb radon_Leb U (@metric_open_ball_open R (X m) 0 1).
have ball_norm r y : @metric_open_ball R (X m) 0 r y <-> N m y < r.
  by rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
have inside y : N m y <= 1 -> B (h*:y+x).
  move=> y1; apply/(ball_norm _ _).
  have bound := @real_seminorm_triangle R (E m) (N m) (hN m).1 (h*:y) x.
  rewrite (real_seminorm_scale (hN m).1) (gtr0_norm h0) in bound.
  have hy : h*N m y <= h by rewrite -[leRHS]mulr1; exact: (@ler_wpM2l R h (ltW h0)).
  apply: le_lt_trans bound _.
  move: (lerD hy x4)=> cap; apply: le_lt_trans cap _.
  apply: le_lt_trans (lerD h8 (lexx (1/4:R))) _; by lra.
have interior y : B y -> norm_domain_interior (N m) B y.
  move/(ball_norm _ _)=> Hy.
  have eq_B : B = [set z : X m | N m (z-0) < 1/2].
    apply/seteqP; split=> z.
    - by change (B z -> N m (z-0) < 1/2); rewrite subr0 ball_norm.
    by change (N m (z-0) < 1/2 -> B z); rewrite subr0 ball_norm.
  have near : N m (y-0) < 1/2 by rewrite subr0.
  rewrite eq_B.
  exact (@norm_open_ball_domain_interior R (E m) (N m) (hN m) 0 (1/2) y near).
have [P [degree_P [jets remainder]]] := @mk2_10_16_taylor_polynomial_rescale R (E m) (E l) (N m) (N l)
  (hN m) (hN l) (fun i => Z i) (fun i => ev i) (fun i => ZN i) (fun i => hZ i) B f D b M h x
  h0 M0 interior (fun y y1 => conj (inside y y1) (top _ (inside y y1))) regular continuous_top.
pose F y := N l (f (x+h*:y)).
have affine_inside y : U y -> B (x+h*:y).
  move=> Hy; rewrite addrC; exact: (inside y (ltW ((ball_norm _ _).1 Hy))).
have [a [int_a /andP[a0 cap_a]]] := @mk2_10_16_comparison_affine_lone R m U B x h (fun y => N l (f y)) L
  h0 measured_U affine_inside (fun y => @inner_norm_nonnegative R (E l) _ (IP l) (f y)) integral_L.
have int_F := (@restricted_integral_zero_extension_iff R (X m) Leb measure_Leb U _ _ measured_U).2 int_a.
have [p same_P] := @mk2_comparison_polynomial_lift R m l b.+1 P degree_P.
have [c int_p] := @mk2_10_16_comparison_polynomial_unit_ball_integrable R m l b.+1 p.
pose g y := N l (P y).
have int_g : is_measure_integral mu (real_total_integrand g) c%:E.
  have same y : @mk2_comparison_polynomial_eval R m l b.+1 y p = P y.
    change (polynomial_from_forms (subspace_val p) y = P y).
    by rewrite same_P.
  apply: (measure_integral_graph_equivalent _ int_p)=> y z.
  by rewrite !real_total_integrand_graph /g same.
have volume : mu setT = alpha%:E.
  rewrite /measure_restrict setIT.
  have same : U = [set y : X m | `|y| < 1].
    apply/seteqP; split=> y.
    - change (U y -> `|y| < 1); rewrite inner_norm_topologyE; exact: (ball_norm _ _).1.
    change (`|y| < 1 -> U y); rewrite inner_norm_topologyE; exact: (ball_norm _ _).2.
  by rewrite same (euclidean_unit_ball_volumeE R m).1.
pose error := 3*(h^+b.+1*M).
have int_constant := @finite_measure_constant_integral R (X m) mu measure_mu alpha error volume.
have int_error : is_measure_integral mu (real_total_integrand (fun _ => error)) (error*alpha)%:E.
  apply: (measure_integral_graph_equivalent _ int_constant)=> y z.
  by rewrite real_total_integrand_graph.
have int_majorant := @real_total_integral_add R (X m) mu measure_mu F (fun _ => error) a (error*alpha) int_F int_error.
have order : measure_almost_everywhere mu (partial_extended_le_locus (real_total_integrand g)
    (real_total_integrand (fun y => F y+error))).
  apply: (@restricted_almost_everywhere_iff R (X m) Leb U _).2.
  apply: (@measure_almost_everywhere_mono R (X m) Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  move=> y _ Hy; exists (g y)%:E,(F y+error)%:E.
  split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin /g /F (addrC x).
  have triangle := @real_seminorm_triangle R (E l) (N l) (hN l).1 (f (h*:y+x)) (P y-f (h*:y+x)).
  have sum : f (h*:y+x)+(P y-f (h*:y+x)) = P y by rewrite addrC subrK.
  have diff : N l (P y-f (h*:y+x)) = N l (f (h*:y+x)-P y) by rewrite -opprB inner_normN.
  rewrite sum diff in triangle.
  exact: le_trans triangle (lerD (lexx _) (remainder y (ltW ((ball_norm _ _).1 Hy)))).
have cap_c := @measure_integral_monotone R (X m) mu measure_mu _ _ _ _ int_g int_majorant order.
rewrite lee_fin in cap_c.
have subset_g := (@restricted_integral_zero_extension_iff R (X m) Leb measure_Leb U _ _ measured_U).1 int_g.
have scaled := bound_C P (h^+j *: D j x) c degree_P (jets j jb) subset_g.
have hj0 : 0 < h^+j := exprn_gt0 j h0.
rewrite (real_seminorm_scale (continuous_multilinear_norm_is_norm (hN l) (hZ j)).1) (gtr0_norm hj0) in scaled.
have Mterm0 : 0 <= h^+b.+1*M := mulr_ge0 (exprn_ge0 _ (ltW h0)) M0.
have Lterm0 : 0 <= (h^+m)^-1*L := le_trans a0 cap_a.
have cap_integral : c <= A*((h^+m)^-1*L+h^+b.+1*M).
  apply: le_trans cap_c _; rewrite mulrDr.
  apply: lerD.
  - apply: le_trans cap_a _.
    by rewrite -[leLHS]mul1r (ler_wpM2r Lterm0).
  have reorder : error*alpha = (3*alpha)*(h^+b.+1*M) by rewrite /error; ring.
  rewrite reorder.
  apply: (@ler_wpM2r R (h^+b.+1*M) Mterm0).
  by rewrite /A le_max lexx orbT.
have main := le_trans scaled (@ler_wpM2l R C C0 _ _ cap_integral).
rewrite mulrA in main.
rewrite -(ler_pM2l hj0).
have split_power : h^+b.+1 = h^+j * h^+(b.+1-j).
  by rewrite -exprD subnKC // ltnW.
have product : h^+j*(C*A*((h^+(m+j))^-1*L+h^+(b.+1-j)*M)) =
    C*A*((h^+m)^-1*L+h^+b.+1*M).
  rewrite exprD invfM split_power.
  have cancel : h^+j*(h^+j)^-1 = 1 by rewrite mulfV ?gt_eqF.
  have regroup : h^+j*(C*A*((h^+m)^-1*(h^+j)^-1*L+h^+(b.+1-j)*M)) =
      C*A*((h^+j*(h^+j)^-1)*(h^+m)^-1*L+h^+j*h^+(b.+1-j)*M) by ring.
  by rewrite regroup cancel mul1r.
by rewrite product.
Qed.

End ComparisonTaylorIntegralEstimate.
