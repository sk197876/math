(** Giusti (2003), Theorem 10.3, equations (10.11)–(10.12).
    Estimate the full weak Hessian on the cutoff plateau using the
    tangential estimate and the normal component of the equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  NormRegularity CurrentMapDifferential EuclideanRankOneInner EuclideanCoordinateMetric FieldCoordinateFunctional
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension EllipticL2 EllipticL2SquaredIntegral
  SymmetricForms SymmetricOperatorNorm RealMetricBackground BorelFunctionUP EuclideanAdditiveGroup.
From Federer Require Import TotalScalarLpUP EllipticLegendreSufficiency
  EllipticTestExtension NormRegularityOperations SummableRealArithmetic.
From Giusti2003 Require Import BoundaryChartZeroTraceTest.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryUniformVolumePatch BoundaryHessianTangentialVolume
  BoundarySquareRestriction BoundaryQuotientComponentBound.
From Giusti2003 Require Import BoundaryWeakGradientOnPatch BoundaryScalarProjectionMoment
  BoundaryVolumeEquationRestriction BoundaryHessianVolumeEstimate BoundaryNormalSecondEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLocalisedVolumeHessian.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space GY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Mf T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (Mf YT f /\ I (SqY f) a).
Local Notation MH f a := (Mf HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R n.+1 k setT f).
Hypotheses (hHalf : measure_measurable Leb half) (hSepY : is_separable_normed_space GY)
  (hSepH : is_separable_normed_space GH).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hInf : norm_class_all_orders GX GS half eta)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Variables (domain K : set E).
Hypotheses (hDomain : forall x, domain x -> norm_domain_interior NX domain x)
  (hK : compact K) (hKD : K `<=` domain)
  (hOff : forall x, ~ K x -> eta x = 0 /\ J x = 0).
Local Notation P := (half `&` domain).
Local Notation e := (@coordinate_basis R n.+1).
Variables (A : X -> S_m H R^o 2) (u g : X -> Y) (Du : X -> H).
Variables (M l : R).
Variable frozen : S_m H R^o 2.
Variable c : R.
Local Notation rank_one := (@euclidean_rank_one_hom R n.+1 k).
Local Notation alpha := (c/2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Hypotheses (hAB : forall p q, is_borel_function (fun x : E => (elliptic_form_value (A x) p q : RT)))
  (hM : 0 < M) (hA : forall x, (op (A x) <= M%:E)%E).
Hypotheses (hc : 0 < c) (hFrozen : (op frozen <= M%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value frozen (rank_one v w) (rank_one v w))
  (hLip : forall x y, domain x -> domain y -> (op (A y-A x)%R <= (l*NX (y-x))%:E)%E)
  (hOsc : forall x, domain x -> (op (frozen-A x)%R <= alpha%:E)%E).
Local Notation load f := (fun x => dotY (g x) (f x)).
Local Notation pair F := (fun x => elliptic_form_value (A x) (Du x) (F x)).
Hypothesis hWeak : forall theta, is_elliptic_system_test P theta ->
  exists s, I (load theta) s /\ I (pair (D theta)) s.

Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U) (hUP : U `<=` P)
  (hPlateau : forall x, U x -> eta x = 1).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : (measure_restrict Leb U) setT = mass%:E).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation gamma := (measure_restrict Leb U).
Local Notation hg0 := (measure_restrict_is_measure hLeb U).
Local Notation Int f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation Lp := (total_scalar_lp gamma (2:R)%:E).
Local Notation weak i := (@has_weak_derivative R n.+1 U hU 1%N (gt_one_coordinate_multiindex i)).
Hypothesis hAllRank : forall x, U x -> forall v w, c*(NX v)^+2*(NY w)^+2 <=
  elliptic_form_value (A x) (rank_one v w) (rank_one v w).
Local Notation T W := (fun i l x => [ffun j : 'I_k => W i l j x]).
Local Notation QT W := (@giusti_10_3_tangential_second_square R E n k (T W)).
Local Notation Dcount := (((n.+1*n.+1*k)%N)%:R : R).
Local Notation Wcount := (((n*k+n*n.+1*k)%N)%:R : R).

Theorem giusti_10_3_localised_volume_hessian (u_j : nat -> X -> Y)
    a b g0 (a_j b_j : nat -> R) :
  0 <= l ->
  (forall j, is_elliptic_system_test half (u_j j)) ->
  MY u a -> MH Du b -> MY g g0 ->
  (forall j, MY (fun x => u_j j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (u_j j) x-Du x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  let C1 := 2*((2*M+1)/alpha+1) in
  let C2 := 2*((alpha+1)/alpha^+2) in
  let t0 := (n*n.+1*k)%:R*((C1*L^+2+3*C2*(l^+2))*b+3*C2*g0) in
  exists W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R,
    (forall i l j, Lp (W i l j) /\ weak i (fun x => Du x (e l) j) (W i l j)) /\
    exists B, Int (fun x => QT W x+(NY ((T W) ord0 ord0 x))^+2) B /\
      B <= 2*t0+(c^-1)^+2*(3*(k%:R)^+2*(g0+(Dcount * l)^+2*b+(Wcount * M)^+2*(2*t0))).
Proof.
move=> hl huj hu hDu hg hUE hDE hLA hLB C1 C2 t0.
have hUH : U `<=` half.
  by move=> x hx; exact: (@hUP x hx).1.
have [step [hs hSteps]] := @giusti_10_3_uniform_volume_patch R n k hHalf hSepY hSepH eta J L
    hEta hInf hL hEtaB hJ domain K hDomain hK hKD hOff
    A u g Du M l frozen c hAB hM hA hc hFrozen hRank hLip hOsc hWeak
    u_j a b g0 a_j b_j hl huj hu hDu hg hUE hDE hLA hLB.
have nonneg (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot) (f : E -> V) s :
    I (fun x => (inner_norm hV (f x))^+2) s -> 0 <= s.
  move=> hs0.
  have h := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (inner_norm hV (f x))) hs0.
  by rewrite lee_fin in h.
have hb0 := nonneg H dotH hH Du b hDu.2.
have hgpos := nonneg Y dotY hY g g0 hg.2.
have hAlpha : 0 < alpha by rewrite divr_gt0 ?ltr0n.
have hC1 : 0 <= C1.
  exact: mulr_ge0 (ler0n R 2) (addr_ge0 (divr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 2) (ltW hM)) ler01)
      (ltW hAlpha)) ler01).
have hC2 : 0 <= C2.
  exact: mulr_ge0 (ler0n R 2) (divr_ge0 (addr_ge0 (ltW hAlpha) ler01) (sqr_ge0 _)).
pose B := (C1*L^+2+3*C2*(l^+2))*b+3*C2*g0.
have hB : 0 <= B.
  have h3 := mulr_ge0 (ler0n R 3) hC2.
  exact: addr_ge0 (mulr_ge0 (addr_ge0 (mulr_ge0 hC1 (sqr_ge0 L))
    (mulr_ge0 h3 (sqr_ge0 l))) hb0) (mulr_ge0 h3 hgpos).
have [V [hV [t [ht hT]]]] := @giusti_10_3_tangential_hessian_from_volume_bounds R n k U hU hUM hUH
  Du eta mass step b B hm0 hmE hs hB hDu.1 hDu.2 hPlateau hSteps.
have [hF [bf [hbf hfb]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb
  hLeb half U hUH hUM Du b hDu.1 hDu.2.
have [hgU [bg [hbg hgb]]] := @giusti_10_3_square_moment_restrict R E Y dotY hY Leb
  hLeb half U hUH hUM g g0 hg.1 hg.2.
have hbF := @total_integral_nonnegative R E gamma _ _ hg0 (fun x => sqr_ge0 (NH (Du x))) hbf.
have hbF0 : 0 <= bf by move: hbF; rewrite lee_fin.
have hFirst := @giusti_10_3_weak_gradient_on_patch R n k U hU hUM hUH
  u Du u_j mass a b a_j b_j hm0 hmE hu.1 hu.2 hDu.1 hDu.2 huj hUE hDE hLA hLB.
have hGL i j : Lp (fun x => Du x (e i) j) /\ weak i (fun x => u x j) (fun x => Du x (e i) j).
  split; last exact: hFirst i j.
  exact: (@giusti_10_3_square_moment_entry_bound R E n.+1 k gamma hg0 Du hF bf (Num.sqrt bf)
    i j (sqrtr_ge0 _) hbf ltac:(by rewrite sqr_sqrtr)).1.
have hData j : Lp (fun x => (-g x) j).
  pose f := @field_coordinate_functional R k j.
  pose f0 := (-f)%R.
  have hf y : `|f0 y| <= NY y.
    have eF : f0 y = -f y.
      have h : f y+f0 y = 0 by rewrite -hom_addE addrN hom_zeroE.
      by symmetry; exact: addr0_eq h.
    rewrite eF normrN.
    exact: (@euclidean_coordinate_norm_bound R k j y).
  have [d0 [_ [_ hP0]]] := @giusti_10_3_scalar_projection_square R E Y dotY hY gamma hg0 f0
    (hom_linear f0) hf g bg hgU hbg.
  have eF : (fun x => f0 (g x)) = fun x => (-g x) j.
    apply: funext=> x.
    have hh : f (g x)+f0 (g x) = 0 by rewrite -hom_addE addrN hom_zeroE.
    by rewrite -(addr0_eq hh) ffunE.
  by rewrite eF in hP0.
have hPopen x (hx : P x) : norm_domain_interior NX P x.
  have [d1 [h1 hHalfStep]] := @giusti_8_5_flat_half_space_interior R n x hx.1.
  have [d2 [h2 hDimStep]] := @hDomain x hx.2.
  exists (Order.min d1 d2); split; first by rewrite lt_min h1 h2.
  move=> y; rewrite lt_min=> /andP[hy1 hy2].
  exact: (conj (hHalfStep y hy1) (hDimStep y hy2)).
have hLift (f : X -> Y) (hf : is_elliptic_system_test U f) : is_elliptic_system_test P f.
  have hFull := (@elliptic_test_whole_extension R n.+1 k U f hf).1.
  split.
  - move=> j.
    exact: (@norm_class_open_restriction R X Y NX NY GX GY setT P f j
      (fun _ _ => Logic.I) hPopen (hFull j)).
  have [C [hC [hCU hOffC]]] := hf.2.
  by exists C; split=> //; split; first exact: subset_trans hCU hUP.
have hWeakU := @giusti_10_3_volume_equation_on_test_patch R n.+1 k half U hUH hUM A Du g
  (fun f hf => hWeak (@hLift f hf)).
have hStrong x (hx : U x) : is_strong_ellipticity_bound (A x) c.
  exact: elliptic_legendre_hadamard_sufficiency hc (@hAllRank x hx).
have hVar x y (hx : U x) (hy : U y) := @hLip y x (@hUP y hy).2 (@hUP x hx).2.
have ht' : Int (fun x => \sum_(s < n) \sum_(l < n.+1) \sum_(j < k) (V s l j x)^+2) t.
  have eT : (fun x => \sum_(s < n) \sum_(l < n.+1) \sum_(j < k) (V s l j x)^+2) =
      fun x => \sum_(ij : ('I_n * 'I_n.+1 * 'I_k)%type) (V ij.1.1 ij.1.2 ij.2 x)^+2.
    by apply: funext=> x; rewrite !pair_bigA.
  by rewrite eT.
have [W [hW [_ [_ [q [r [hq [hQ [hr hR]]]]]]]]] :=
  @giusti_10_3_boundary_volume_hessian_estimate R n k U hU hUM mass hm0 hmE A g u Du V
    c M l bg bf t hc (ltW hM) hl (fun x _ => hA x) hStrong hVar hAB hGL hV hData hWeakU hbg hbf ht'.
exists W; split=> //.
exists (q+r); split.
  exact: (@real_total_integral_add R E gamma hg0 (QT W)
    (fun x => (NY ((T W) ord0 ord0 x))^+2) q r hq hr).
have hqB := le_trans (andP hQ).2 (@ler_wpM2l R 2 (ler0n R 2) _ _ hT).
apply: lerD hqB _.
apply: le_trans (andP hR).2 _.
apply: (@ler_wpM2l R ((c^-1)^+2) (sqr_ge0 _)).
apply: (@ler_wpM2l R (3*(k%:R)^+2) (mulr_ge0 (ler0n R 3) (sqr_ge0 _))).
apply: lerD (lerD hgb (@ler_wpM2l R ((Dcount * l)^+2) (sqr_ge0 _) _ _ hfb)) _.
exact: (@ler_wpM2l R ((Wcount * M)^+2) (sqr_ge0 _) _ _ (@ler_wpM2l R 2 (ler0n R 2) _ _ hT)).
Qed.
End BoundaryLocalisedVolumeHessian.
