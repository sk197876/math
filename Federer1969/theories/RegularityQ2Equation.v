(** Federer (1969), 5.2.15, pp. 555–556, case q = 2: the difference
    quotient f_nu = nu [f(. + nu^-1 e_i) - f] satisfies on U(b, rho - d)
    the weak system with coefficients A_nu and source P_nu - Q_nu,

      B_nu(D f_nu, D theta) = (P_nu - Q_nu, D theta)
        for theta in D[U(b, rho - d), R^(n-m)].

    With t = nu^-1 and h = t e_i, the test theta_nu(x) =
    t^-1 [theta(x - h) - theta(x)] lies in D[U, R^(n-m)] and is
    supported by the closed ball B(b, rho - d + t), which lies in U
    since t < d. Equation (4) applied to theta_nu splits into two parts.
    The part containing theta_nu(x) equals - (P_nu, D theta) by the
    fundamental theorem along segments, 3.1.11, pp. 220–221, and the
    interchange of the integral with the average, 2.6.2, p. 114. The
    part containing D theta_nu(x) equals, by the translation invariance
    of L^m, 2.7.16, p. 135, the integral of
      t^-1 [<(0, 0, D theta(x)), DG(psi(x + h)) - DG(psi(x))>],
    which equals B_nu(D f_nu, D theta)(x) + Q_nu(x) . D theta(x) by
    3.1.11, p. 220, the symmetry of D^2 G, and the formula for D f_nu.
    The hypothesis t < d corresponds to nu > 1/d in Federer. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric InnerProductUP
  InnerNorm InnerMetric HilbertFormCompactness ProductInner
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanRankOneInner EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanCoordinateMetric
  FieldCoordinateFunctional MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph PartialFunctionUP NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormDifferentialArithmetic NormDifferentialLocal NormClassZeroArithmetic
  NormClassZeroScalarProduct NormClassZeroFiniteSum NormClassZeroComposition
  NormClassHigherDerivative NormDifferentialAffineLine
  NormBoundedLinearTopology CoveringFamilyUP MetricClosedBalls
  SubmanifoldCompactChartExistence SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticCoordinateEnergy FrozenCoefficientRemainder
  EllipticTestExtension EllipticTestGradient FrozenTestIntegrals
  EllipticInwardBalls EllipticLegendreFourierPairing CurrentMapDifferential
  RegularityStatement SegmentAverage SegmentAverageCalculus
  SegmentAverageFubiniTools SegmentAverageFubini RegularityByParts
  DifferenceQuotientBasics RegularityEquationRestrict RegularityQ2Data
  RegularityQ2Tools CoordinateProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityQ2EquationProof.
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
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation D := (@current_map_differential R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).

Variables (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y) (i : 'I_m)
  (b : T) (rho d t : R).
Hypothesis hG : norm_class GP GS V G 2.
Hypothesis hUi : forall y, U y -> norm_domain_interior NX U y.
Hypothesis hf : norm_class GX GY U f 1%N.
Hypothesis hEq : forall theta : X -> Y, is_elliptic_system_test U theta ->
  is_measure_subset_integral mu [set x : T | U x]
    (real_total_integrand (fun x : T =>
      regularity_first V G ((0, theta x), D U theta x)
        (regularity_lift U f x))) 0%:E.
Hypothesis hUV : forall x, U x -> V (regularity_lift U f x).
Hypothesis ht : 0 < t.
Hypothesis htd : t < d.
Hypothesis hball : Bo b rho `<=` U.
Hypothesis hseg : forall x, Bo b (rho - d) x -> forall s, 0 <= s <= 1 ->
  V (regularity_segment U f i t x s).

Local Notation psi := (regularity_lift U f).
Local Notation W0 := (Bo b (rho - d)).
Local Notation h := (t *: e i).
Local Notation C := (Bc b (rho - d + t)).
Local Notation ft := (difference_quotient f i t).
Local Notation first := (regularity_first V G).
Local Notation second := (regularity_second V G).
Local Notation A := (regularity_q2_coefficient V G U f i t).
Local Notation Pn := (regularity_q2_P V G U f i t).
Local Notation Qn := (regularity_q2_Q V G U f i t).

Local Lemma q2_pair_affine (a : R) (p q : P) :
  a *: p + q = ((a *: p.1.1 + q.1.1, a *: p.1.2 + q.1.2), a *: p.2 + q.2).
Proof. by case: p q=> [[? ?] ?] [[? ?] ?]. Qed.

Local Lemma q2_pair_add (p q : P) :
  p + q = ((p.1.1 + q.1.1, p.1.2 + q.1.2), p.2 + q.2).
Proof. by case: p q=> [[? ?] ?] [[? ?] ?]. Qed.

Local Lemma q2_pair_scale_sub (a : R) (p q : P) :
  a *: (p - q) =
    ((a *: (p.1.1 - q.1.1), a *: (p.1.2 - q.1.2)), a *: (p.2 - q.2)).
Proof. by case: p q=> [[? ?] ?] [[? ?] ?]. Qed.

Local Lemma q2_linear_coordinates (l : Y -> R^o) (y : Y) :
  linear l -> l y = \sum_(j < k) y j * l (ey j).
Proof.
move=> hl; rewrite {1}(legendre_coordinate_synthesis y) (linear_fun_sum hl).
by apply: eq_bigr=> j _; rewrite (linZ hl).
Qed.

Local Lemma q2_linear_hom (l : H -> R^o) (s : H) :
  linear l -> l s = \sum_(q : I) l (E q) * Q s (E q).
Proof.
move=> hl; rewrite {1}(regularity_hom_expansion s) (linear_fun_sum hl).
by apply: eq_bigr=> q _; rewrite (linZ hl) mulrC.
Qed.

Local Lemma q2_linear_comb (l : H -> R^o) (c : R) (u w : H) :
  linear l -> l (c *: (u - w)) = c * (l u - l w).
Proof.
move=> hl; rewrite (linZ hl) -[- w]scaleN1r (linD hl) (linZ hl).
by rewrite scaleN1r.
Qed.

Local Lemma q2_first_linear_Y z :
  linear (fun y : Y => (first ((0, y), 0) z : R^o)).
Proof.
move=> a u v; have hl := regularity_first_linear V G z a ((0, u), 0)
  ((0, v), 0).
by rewrite /= in hl; rewrite -hl q2_pair_affine /= !scaler0 !addr0.
Qed.

Local Lemma q2_first_linear_H z :
  linear (fun s : H => (first ((0, 0), s) z : R^o)).
Proof.
move=> a u v; have hl := regularity_first_linear V G z a ((0, 0), u)
  ((0, 0), v).
by rewrite /= in hl; rewrite -hl q2_pair_affine /= !scaler0 !addr0.
Qed.

Local Lemma q2_second_linear_Y w z :
  linear (fun y : Y => (second w ((0, y), 0) z : R^o)).
Proof.
move=> a u v; have hl := (regularity_second_bilinear V G z).2 w a
  ((0, u), 0) ((0, v), 0).
by rewrite /= in hl; rewrite -hl q2_pair_affine /= !scaler0 !addr0.
Qed.

Local Lemma q2_first0 z : first 0 z = 0.
Proof. exact: (lin0 (regularity_first_linear V G z)). Qed.

Local Lemma q2_first_split z y s :
  first ((0, y), s) z = first ((0, y), 0) z + first ((0, 0), s) z.
Proof.
have hl := regularity_first_linear V G z 1 ((0, y), 0) ((0, 0), s).
rewrite /= !scale1r in hl; rewrite -hl q2_pair_add /=.
by rewrite !addr0 add0r.
Qed.

Local Lemma q2_second_split w z y s :
  second w ((e i, y), s) z =
    second w ((e i, 0), 0) z + second w ((0, y), 0) z +
    second w ((0, 0), s) z.
Proof.
have [_ hr] := regularity_second_bilinear V G z.
have h1 := hr w 1 ((e i, 0), 0) ((0, y), 0).
have h2 := hr w 1 (((e i, 0), 0) + ((0, y), 0)) ((0, 0), s).
rewrite /= !scale1r in h1 h2; rewrite -h1 -h2 !q2_pair_add /=.
by rewrite !addr0 !add0r.
Qed.

Local Lemma q2_second_scale w z (c : R) v :
  second w (c *: v) z = c * second w v z.
Proof. exact: (linZ ((regularity_second_bilinear V G z).2 w) c v). Qed.

Local Lemma q2_class_zero_iff (Z : lmodType R) (NZ : Z -> R)
    (A1 A2 : X -> Prop) (g : X -> Z) :
  (forall x, A1 x <-> A2 x) ->
  norm_class_zero NX NZ A1 g -> norm_class_zero NX NZ A2 g.
Proof.
move=> hA; have -> : A2 = A1.
  by apply: funext=> x; apply: propext; split=> /hA.
by [].
Qed.

Local Lemma q2_class_zero_sub (Z : lmodType R) (NZ : Z -> R)
    (A1 A2 : X -> Prop) (g : X -> Z) :
  norm_class_zero NX NZ A1 g -> (forall x, A2 x -> A1 x) ->
  (forall y, A2 y -> norm_domain_interior NX A2 y) ->
  norm_class_zero NX NZ A2 g.
Proof.
move=> hg h21 h2 a ha; split; first exact: h2.
move=> e0 he0; have [d0 [hd0 hD]] := (hg a (h21 a ha)).2 e0 he0.
by exists d0; split=> // u hu; apply: hD; exact: h21.
Qed.

Local Lemma q2_first_class (w : P) :
  norm_class_zero NX NS U (fun x => (first w (psi x) : R^o)).
Proof.
have hc := norm_class_zero_composition (regularity_lift_class_zero hf)
  (regularity_first_class_zero w hG).
apply: (q2_class_zero_iff _ hc)=> x; split=> [[]//|hx].
by split=> //; exact: hUV.
Qed.

Local Lemma q2_basis_norm : NX (e i) = 1.
Proof.
apply: (inner_norm_value _ ler01); rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

Local Lemma q2_shift x s : W0 x -> 0 <= s <= 1 -> C (x + s *: h).
Proof.
move=> hx /andP [hs0 hs1].
change (is_true (NX (b - x) < rho - d)) in hx.
change (is_true (NX (b - (x + s *: h)) <= rho - d + t)).
have -> : b - (x + s *: h) = (b - x) + (- (s *: h)) by rewrite opprD addrA.
apply: le_trans (real_seminorm_triangle GX.1 _ _) _.
rewrite (real_seminorm_negate GX.1) !(real_seminorm_scale GX.1).
rewrite q2_basis_norm mulr1 !ger0_norm ?(ltW ht) //.
have : s * t <= t by apply: ler_piMl=> //; exact: ltW.
lra.
Qed.

Local Lemma q2_W0C : W0 `<=` C.
Proof.
move=> x hx; change (is_true (NX (b - x) < rho - d)) in hx.
change (is_true (NX (b - x) <= rho - d + t)).
apply: (le_trans (ltW hx)); rewrite lerDl; exact: ltW.
Qed.

Local Lemma q2_CU : C `<=` U.
Proof.
move=> x hx; apply: hball.
apply: (regularity_closed_ball_open_ball (r := rho - d + t)) => //.
by move: htd ht; lra.
Qed.

Local Lemma q2_CT : compact [set x : T | C x].
Proof. exact: (@euclidean_inner_closed_ball_compact R m b (rho - d + t)). Qed.

Local Lemma q2_CN : @compact NT C.
Proof. exact: regularity_closed_ball_compact. Qed.

Local Lemma q2_W0i y : W0 y -> norm_domain_interior NX W0 y.
Proof. exact: elliptic_euclidean_ball_interior. Qed.

Local Lemma q2_W0B : W0 `<=` Bo b rho.
Proof.
move=> x hx; change (is_true (NX (b - x) < rho - d)) in hx.
change (is_true (NX (b - x) < rho)); apply: (lt_le_trans hx).
by rewrite gerBl; exact: ltW (lt_trans ht htd).
Qed.

Local Lemma q2_fb : norm_class GX GY (Bo b rho) f 1%N.
Proof.
apply: (norm_class_one_open_subset hf hball)=> y hy.
exact: elliptic_euclidean_ball_interior.
Qed.

Local Lemma q2_Dft x : W0 x ->
  D W0 ft x = t^-1 *: (D U f (x + h) - D U f x).
Proof.
move=> hx; rewrite (difference_quotient_differential i ht (ltW htd) q2_fb hx).
have hxh : Bo b rho (x + h).
  exact: metric_open_ball_coordinate_shift (ltW ht) (ltW htd) hx.
rewrite !(current_map_differential_open_subset hf hball) //.
- exact: elliptic_euclidean_ball_interior (q2_W0B hx).
- exact: elliptic_euclidean_ball_interior.
Qed.

Local Lemma q2_psi_W0 : norm_class_zero NX NP W0 psi.
Proof.
apply: (q2_class_zero_sub (regularity_lift_class_zero hf)) => //.
- by move=> x hx; apply: q2_CU; exact: q2_W0C.
- exact: q2_W0i.
Qed.

Local Lemma q2_psih_W0 :
  norm_class_zero NX NP W0 (fun x => psi (x + h) - psi x).
Proof.
apply: (norm_class_zero_subtract GP _ q2_psi_W0).
apply: (q2_class_zero_sub (regularity_class_zero_translate (c := h)
  (regularity_lift_class_zero hf))).
- move=> x hx; apply: q2_CU.
  have := q2_shift (s := 1) hx; rewrite scale1r; apply.
  by rewrite ler01 lexx.
- exact: q2_W0i.
Qed.

Local Lemma q2_average_class (w1 w2 : P) :
  norm_class_zero NX NS W0 (fun x => (segment_average (fun r =>
    second w1 w2 (regularity_segment U f i t x r)) : R^o)).
Proof.
exact: (regularity_average_class_zero GP (regularity_second_class_zero w1 w2
  hG) q2_psi_W0 q2_psih_W0 hseg).
Qed.

Local Lemma q2_ft_coordinate (j : 'I_k) :
  norm_class_zero NX NS W0 (fun x => (ft x j : R^o)).
Proof.
have hb : norm_bounded_linear NY NS (@field_coordinate_functional R k j).
  exists 1; split; first exact: ler01.
  move=> y; change (`|y j| <= 1 * NY y); rewrite mul1r.
  exact: euclidean_coordinate_norm_bound.
have hft := difference_quotient_class_one i ht (ltW htd) q2_fb.
exact: (norm_class_continuous (@norm_class_postcompose_linear R X Y R^o NX
  NY NS GX GY GS W0 ft _ 1%N hb hft)).
Qed.

(** The coefficient of Q_nu(x) at E_q. *)
Local Definition q2_cQ (q : I) (x : X) : R :=
  segment_average (fun r => second ((0, 0), E q) ((e i, ft x), 0)
    (regularity_segment U f i t x r)).

Local Lemma q2_cQ_class (q : I) : norm_class_zero NX NS W0 (q2_cQ q).
Proof.
pose w := ((0, 0), E q) : P.
pose av (v : P) x := segment_average (fun r =>
  second w v (regularity_segment U f i t x r)).
have hc : norm_class_zero NX NS W0 (fun x => (av ((e i, 0), 0) x : R^o) +
    \sum_(j < k) ft x j *: (av ((0, ey j), 0) x : R^o)).
  apply: (norm_class_zero_add GS (q2_average_class _ _)).
  apply: (norm_class_zero_finite_sum GX GS q2_W0i)=> j.
  exact: (norm_class_zero_scalar_product GS (q2_ft_coordinate j)
    (q2_average_class _ _)).
apply: (norm_class_zero_domain_agreement _ hc)=> x hx.
have hreg v : segment_regular (fun r =>
    second w v (regularity_segment U f i t x r)).
  exact: regularity_second_segment_regular (hseg hx).
rewrite /q2_cQ (segment_average_ext (h := fun r =>
  second w ((e i, 0), 0) (regularity_segment U f i t x r) +
  \sum_(j < k) ft x j *
    second w ((0, ey j), 0) (regularity_segment U f i t x r))); last first.
  move=> r _; rewrite (q2_second_split w _ (ft x) 0) /=.
  have h0 : second w ((0, 0), 0) (regularity_segment U f i t x r) = 0.
    exact: (lin0 ((regularity_second_bilinear V G _).2 w)).
  rewrite h0 addr0; congr (_ + _).
  have := q2_linear_coordinates (ft x) (q2_second_linear_Y w
    (regularity_segment U f i t x r)).
  by rewrite /=.
rewrite segment_average_add //; last first.
  by apply: segment_regular_sum=> j; exact: segment_regular_scale.
rewrite segment_average_sum; last by move=> j; exact: segment_regular_scale.
congr (_ + _); apply: eq_bigr=> j _.
by rewrite segment_average_scale.
Qed.

Section Test.
Variables (th : X -> Y) (K : set X).
Hypotheses (hth : norm_class_all_orders GX GY W0 th)
  (hK : compact [set x : T | K x]) (hKW : K `<=` W0)
  (hOff : forall x, ~ K x -> th x = 0).

Let hT : is_elliptic_system_test W0 th.
Proof. by split=> //; exists K. Qed.

Local Notation Dt := (D setT th).

Let hthS : norm_class_all_orders GX GY setT th.
Proof. exact: (elliptic_test_whole_extension hT).1. Qed.

Let hth1 : norm_class GX GY setT th 1%N.
Proof. exact: hthS. Qed.

Let hDt0 x : ~ K x -> Dt x = 0.
Proof. by move=> hx; exact: (elliptic_test_gradient_support hK hOff hx). Qed.

Let hDtc : norm_class_zero NX NH setT Dt.
Proof. exact: elliptic_gradient_hilbert_continuous. Qed.

Let hKN : @compact NT K.
Proof.
have h0 := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact NT ((fun x : X => x) @` K)) in h0.
by rewrite image_id in h0.
Qed.

Let hKC x : K x -> C x.
Proof. by move=> hx; apply: q2_W0C; exact: hKW. Qed.

Let hKCs x s : K x -> 0 <= s <= 1 -> C (x + s *: h).
Proof. by move=> hx; apply: q2_shift; exact: hKW. Qed.

Let hKh x : K (x - h) -> C x.
Proof.
move=> hx; have := hKCs (s := 1) hx; rewrite scale1r subrK; apply.
by rewrite ler01 lexx.
Qed.

Local Definition q2_phi (q : I) (x : X) : R^o := Q (Dt x) (E q).

Let hphi q : norm_class_zero NX NS setT (q2_phi q).
Proof. exact: regularity_inner_class_zero. Qed.

Let hphi0 q x : ~ K x -> q2_phi q x = 0.
Proof. by move=> hx; rewrite /q2_phi hDt0 // (bil0l (inner_bilinear hH)). Qed.

Let hphi_reg q x : segment_regular (fun s => q2_phi q (x - s *: h)).
Proof.
have hl := @norm_class_zero_along_affine_line R X R^o NX NS GX setT
  (q2_phi q) x (- h) (hphi q).
exists (fun s => setT (x + s *: - h)); split=> //.
have -> : (fun s => q2_phi q (x - s *: h)) =
    (fun s => q2_phi q (x + s *: - h)).
  by apply: funext=> s; rewrite scalerN.
exact: hl.
Qed.

Let hphih q : norm_class_zero NX NS setT (fun x => q2_phi q (x - h)).
Proof.
apply: (q2_class_zero_iff _ (regularity_class_zero_translate (c := - h)
  (hphi q))).
by [].
Qed.

Let hphih0 q x : ~ C x -> q2_phi q (x - h) = 0.
Proof. by move=> hx; apply: hphi0=> hk; exact: hx (hKh hk). Qed.

Local Definition q2_ell (j : 'I_k) (x : X) : R^o :=
  first ((0, ey j), 0) (psi x).

Local Definition q2_nu (q : I) (x : X) : R^o := first ((0, 0), E q) (psi x).

Local Definition q2_m (s : H) (x : X) : R^o := first ((0, 0), s) (psi x).

Let hmE s x : q2_m s x = \sum_(q : I) q2_nu q x * Q s (E q).
Proof. by have := q2_linear_hom s (q2_first_linear_H (psi x)); rewrite /=. Qed.

Let hell_line j x : (forall s, 0 <= s <= 1 -> U (x + s *: h)) ->
  segment_regular (fun s => q2_ell j (x + s *: h)).
Proof.
move=> hl; exists (fun s => U (x + s *: h)); split=> //.
exact: (@norm_class_zero_along_affine_line R X R^o NX NS GX U (q2_ell j) x h
  (q2_first_class _)).
Qed.

(** theta_nu and its differential. *)
Local Definition q2_thn := difference_quotient_dir th (- e i) t.

Local Definition q2_Dn (x : X) : H := t^-1 *: (Dt (x - h) - Dt x).

Let hthnE x : q2_thn x = t^-1 *: (th (x - h) - th x).
Proof. by rewrite /q2_thn /difference_quotient_dir scalerN. Qed.

Let hDn x : D setT q2_thn x = q2_Dn x.
Proof.
apply: current_map_differential_unique.
have hd y : has_norm_differential NX NY setT th y (Dt y).
  exact: (norm_class_one_differential
    (current_map_differential_class_one_field hth1) (a := y) Logic.I).
have hint : norm_domain_interior NX setT x.
  by exists 1; split=> //; exact: ltr01.
have hq := difference_quotient_dir_differential GX GY (A := setT)
  (B := setT) (u := th) (v := - e i) (t := t) hint (fun _ _ => Logic.I)
  (fun _ _ => Logic.I) (hd _) (hd x).
by rewrite scalerN in hq.
Qed.

Let hthn_off x : ~ C x -> q2_thn x = 0 /\ q2_Dn x = 0.
Proof.
move=> hx; have hk : ~ K x by move=> hk; exact: hx (hKC hk).
have hkh : ~ K (x - h) by move=> hk2; exact: hx (hKh hk2).
rewrite hthnE /q2_Dn !hOff // !hDt0 //.
by rewrite !subrr !scaler0.
Qed.

Local Definition q2_identity : Hom X X.
Proof.
apply: (@HomMap R X X (fun x => x)).
by apply/asboolP=> a u v.
Defined.

Let hthn_test : is_elliptic_system_test U q2_thn.
Proof.
split.
  move=> q; apply: (norm_class_open_restriction (A := setT)
    (fun _ _ => Logic.I) hUi).
  have hint y : setT y -> norm_domain_interior NX setT y.
    by move=> _; exists 1; split=> //; exact: ltr01.
  have hs : norm_class GX GX setT (fun x => x + t *: - e i) q.
    apply: (norm_class_add (f := fun x => q2_identity x)
      (g := fun _ => t *: - e i)).
      apply: (norm_class_linear GX GX q hint).
      exists 1; split; first exact: ler01.
      by move=> v; rewrite mul1r.
    exact: (norm_class_constant GX GX (t *: - e i) q hint).
  have hc := norm_class_compose_on (fun _ _ => Logic.I) hs (hthS q).
  exact: (norm_class_scale t^-1 (norm_class_subtract hc (hthS q))).
exists C; split; first exact: q2_CT.
split; first exact: q2_CU.
by move=> x hx; exact: (hthn_off hx).1.
Qed.

Let hthn_coord x j :
  q2_thn x j = - segment_average (fun s => q2_phi (i, j) (x - s *: h)).
Proof.
rewrite hthnE !ffunE (regularity_coordinate_backward j x h hth1).
rewrite (segment_average_ext (h := fun s => t * q2_phi (i, j) (x - s *: h)));
  last first.
  move=> s _; rewrite /q2_phi elliptic_rank_one_pairing /= linearZ /=.
  by rewrite ffunE.
rewrite segment_average_scale // scalerN; congr (- _).
exact: (mulKf (lt0r_neq0 ht)).
Qed.

Let hequation : is_measure_integral mu (real_total_integrand
  (fun x => first ((0, q2_thn x), q2_Dn x) (psi x))) 0%:E.
Proof.
have hE := hEq hthn_test.
have hon x : [set x : T | U x] x ->
    first ((0, q2_thn x), q2_Dn x) (psi x) =
    first ((0, q2_thn x), D U q2_thn x) (psi x).
  move=> hx; rewrite (elliptic_test_open_gradient hthn_test hUi hx).
  by rewrite hDn.
have hoff x : ~ [set x : T | U x] x ->
    first ((0, q2_thn x), q2_Dn x) (psi x) = 0.
  move=> hx; have hC : ~ C x by move=> hc; exact: hx (q2_CU hc).
  by have [-> ->] := hthn_off hC; exact: q2_first0.
exact: ((real_subset_integral_total mu _ hon hoff).1 hE).
Qed.

Let hintegrand x :
  first ((0, q2_thn x), q2_Dn x) (psi x) =
    -1 * (\sum_(j < k) q2_ell j x *
      segment_average (fun s => q2_phi (i, j) (x - s *: h))) +
    t^-1 * (q2_m (Dt (x - h)) x - q2_m (Dt x) x).
Proof.
rewrite q2_first_split; congr (_ + _).
  have := q2_linear_coordinates (q2_thn x) (q2_first_linear_Y (psi x)).
  rewrite /= => ->; rewrite mulN1r -sumrN; apply: eq_bigr=> j _.
  by rewrite hthn_coord mulNr mulrC.
have := q2_linear_comb t^-1 (Dt (x - h)) (Dt x)
  (q2_first_linear_H (psi x)).
by rewrite /=.
Qed.

(** The integrals of Federer's computation. *)
Let hfub j : exists a : R,
  is_measure_integral mu (real_total_integrand (fun x =>
    q2_ell j x * segment_average (fun s => q2_phi (i, j) (x - s *: h))))
    a%:E /\
  is_measure_integral mu (real_total_integrand (fun x =>
    q2_phi (i, j) x * segment_average (fun s => q2_ell j (x + s *: h))))
    a%:E.
Proof.
exact: (segment_average_fubini hKN q2_CN q2_CU (hphi (i, j)) (hphi0 (i, j))
  (q2_first_class _) hKCs).
Qed.

Let hm1 q : exists a : R, is_measure_integral mu (real_total_integrand
  (fun x => q2_nu q x * q2_phi q (x - h))) a%:E.
Proof.
exact: (regularity_product_integral hUi q2_CT q2_CU (q2_first_class _)
  (hphih q) (hphih0 q)).
Qed.

Let hm0 q : exists a : R, is_measure_integral mu (real_total_integrand
  (fun x => q2_nu q x * q2_phi q x)) a%:E.
Proof.
apply: (regularity_product_integral hUi q2_CT q2_CU (q2_first_class _)
  (hphi q)).
by move=> x hx; apply: hphi0=> hk; exact: hx (hKC hk).
Qed.

Let hqQ q : exists a : R, is_measure_integral mu (real_total_integrand
  (fun x => q2_cQ q x * q2_phi q x)) a%:E.
Proof.
exact: (regularity_product_integral q2_W0i hK hKW (q2_cQ_class q) (hphi q)
  (hphi0 q)).
Qed.

Let hP_point x : Q (Pn x) (Dt x) =
  \sum_(j < k) q2_phi (i, j) x *
    segment_average (fun s => q2_ell j (x + s *: h)).
Proof.
have [hx|hx] := pselect (K x); last first.
  rewrite hDt0 // (bil0r (inner_bilinear hH)) big1 // => j _.
  by rewrite hphi0 // mul0r.
have hline s : 0 <= s <= 1 -> U (x + s *: h).
  by move=> hs; apply: q2_CU; exact: hKCs.
have hline' r : 0 <= r <= 1 -> U (x + (r * t) *: e i).
  by move=> hr; rewrite -scalerA; exact: hline.
rewrite (regularity_q2_PE hG (Dt x) hf hUV hline').
rewrite (segment_average_ext (h := fun s => \sum_(j < k)
  Dt x (e i) j * q2_ell j (x + s *: h))); last first.
  move=> s _; rewrite /q2_ell -scalerA.
  have := q2_linear_coordinates (Dt x (e i))
    (q2_first_linear_Y (psi (x + s *: h))).
  by rewrite /=.
rewrite segment_average_sum; last first.
  by move=> j; apply: segment_regular_scale; exact: hell_line.
apply: eq_bigr=> j _; rewrite segment_average_scale; last exact: hell_line.
by rewrite /q2_phi elliptic_rank_one_pairing.
Qed.

Let hQ_point x : Q (Qn x) (Dt x) = \sum_(q : I) q2_cQ q x * q2_phi q x.
Proof. exact: (regularity_hom_coefficientsE (fun q => q2_cQ q x) (Dt x)). Qed.

Let hA_point x :
  elliptic_form_value (A x) (D W0 ft x) (Dt x) =
    t^-1 * (q2_m (Dt x) (x + h) - q2_m (Dt x) x) - Q (Qn x) (Dt x).
Proof.
have [hx|hx] := pselect (K x); last first.
  rewrite hDt0 // (bil0r (inner_bilinear hH)) /q2_m.
  rewrite (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
  by rewrite !(q2_first0 (psi _)) subrr mulr0 subrr.
have hxW := hKW hx.
set s0 := Dt x.
pose w := ((0, 0), s0) : P.
pose v := psi (x + h) - psi x.
have hreg w1 w2 : segment_regular (fun r =>
    second w1 w2 (regularity_segment U f i t x r)).
  exact: regularity_second_segment_regular (hseg hxW).
have hdiff := segment_regularity_first_difference (a := psi x) (v := v) w hG
  (hseg hxW).
have hav : psi x + v = psi (x + h) by rewrite /v addrC subrK.
rewrite hav in hdiff.
have hv : t^-1 *: v = ((e i, ft x), D W0 ft x).
  rewrite /v q2_pair_scale_sub /= q2_Dft //.
  rewrite [x + h - x]addrC addKr scalerA mulVf ?scale1r //.
  exact: lt0r_neq0.
rewrite /q2_m; change (first w (psi (x + h)) - first w (psi x)) with
  (first w (psi (x + h)) - first w (psi x)).
rewrite hdiff -segment_average_scale //.
rewrite (segment_average_ext (h := fun r =>
  second w ((e i, ft x), 0) (regularity_segment U f i t x r) +
  second ((0, 0), D W0 ft x) w (regularity_segment U f i t x r)));
  last first.
  move=> r hr; rewrite -q2_second_scale hv q2_second_split.
  have h0 : second w ((0, ft x), 0) (regularity_segment U f i t x r) =
      second w ((e i, ft x), 0) (regularity_segment U f i t x r) -
      second w ((e i, 0), 0) (regularity_segment U f i t x r).
    rewrite (q2_second_split w _ (ft x) 0).
    have hz : second w ((0, 0), 0) (regularity_segment U f i t x r) = 0.
      exact: (lin0 ((regularity_second_bilinear V G _).2 w)).
    by rewrite hz addr0 addrC addKr.
  rewrite h0 [_ + (_ - _)]addrC subrK; congr (_ + _).
  rewrite /v; exact: (regularity_second_symmetric w ((0, 0), D W0 ft x) hG
    (hseg hxW hr)).
rewrite segment_average_add //.
rewrite -(regularity_q2_QE hG s0 (hseg hxW)).
rewrite /elliptic_form_value (regularity_q2_coefficientE hG _ _ (hseg hxW)).
by rewrite [RHS]addrC addKr.
Qed.

Lemma regularity_q2_equation_test :
  exists a : R,
    is_elliptic_energy W0 A (D W0 ft) (D W0 th) a /\
    is_measure_subset_integral mu W0
      (real_total_integrand (fun x => Q (Pn x - Qn x) (D W0 th x))) a%:E.
Proof.
have [aj haj] := choice hfub.
have [b1 hb1] := choice hm1.
have [b0 hb0] := choice hm0.
have [cQ hcQ] := choice hqQ.
(* The theta_nu part. *)
have hgam := real_total_integral_scale hm (-1)
  (regularity_integral_sum (index_enum 'I_k) (fun j => (haj j).1)).
(* The integrals of q2_m. *)
have hI1 : is_measure_integral mu (real_total_integrand
    (fun x => q2_m (Dt (x - h)) x)) (\sum_(q : I) b1 q)%:E.
  have hs := regularity_integral_sum (index_enum I) hb1.
  have -> : (fun x => q2_m (Dt (x - h)) x) =
      (fun x => \sum_(q <- index_enum I) q2_nu q x * q2_phi q (x - h)).
    by apply: funext=> x; rewrite hmE.
  exact: hs.
have hI0 : is_measure_integral mu (real_total_integrand
    (fun x => q2_m (Dt x) x)) (\sum_(q : I) b0 q)%:E.
  have hs := regularity_integral_sum (index_enum I) hb0.
  have -> : (fun x => q2_m (Dt x) x) =
      (fun x => \sum_(q <- index_enum I) q2_nu q x * q2_phi q x).
    by apply: funext=> x; rewrite hmE.
  exact: hs.
have hI1' : is_measure_integral mu (real_total_integrand
    (fun x => q2_m (Dt x) (x + h))) (\sum_(q : I) b1 q)%:E.
  have hs := segment_translation_integral h hI1.
  have -> : (fun x => q2_m (Dt x) (x + h)) =
      (fun y => q2_m (Dt (h + y - h)) (h + y)).
    by apply: funext=> y; rewrite [h + y]addrC addrK.
  exact: hs.
have hbeta := real_total_integral_scale hm t^-1
  (real_total_integral_subtract hm hI1 hI0).
have halpha := real_total_integral_scale hm t^-1
  (real_total_integral_subtract hm hI1' hI0).
(* Equation (4) for theta_nu. *)
have hsum := real_total_integral_add hm hgam hbeta.
have hEq0 := hequation.
have hfun : (fun x => first ((0, q2_thn x), q2_Dn x) (psi x)) =
    (fun x => -1 * (\sum_(j <- index_enum 'I_k) q2_ell j x *
      segment_average (fun s => q2_phi (i, j) (x - s *: h))) +
      t^-1 * (q2_m (Dt (x - h)) x - q2_m (Dt x) x)).
  by apply: funext=> x; rewrite hintegrand.
rewrite hfun in hEq0.
have hval := measure_integral_unique hEq0 hsum.
have hab : t^-1 * (\sum_(q : I) b1 q - \sum_(q : I) b0 q) =
    \sum_(j < k) aj j.
  move: hval=> /(congr1 fine) /= hval; lra.
(* The P_nu and Q_nu parts. *)
have hPint : is_measure_integral mu (real_total_integrand
    (fun x => Q (Pn x) (Dt x))) (\sum_(j < k) aj j)%:E.
  have hs := regularity_integral_sum (index_enum 'I_k) (fun j => (haj j).2).
  have -> : (fun x => Q (Pn x) (Dt x)) = (fun x =>
      \sum_(j <- index_enum 'I_k) q2_phi (i, j) x *
        segment_average (fun s => q2_ell j (x + s *: h))).
    by apply: funext=> x; rewrite hP_point.
  exact: hs.
have hQint : is_measure_integral mu (real_total_integrand
    (fun x => Q (Qn x) (Dt x))) (\sum_(q : I) cQ q)%:E.
  have hs := regularity_integral_sum (index_enum I) hcQ.
  have -> : (fun x => Q (Qn x) (Dt x)) = (fun x =>
      \sum_(q <- index_enum I) q2_cQ q x * q2_phi q x).
    by apply: funext=> x; rewrite hQ_point.
  exact: hs.
exists (\sum_(j < k) aj j - \sum_(q : I) cQ q); split.
  rewrite /is_elliptic_energy.
  apply/(real_subset_integral_total mu (g := fun x =>
    elliptic_form_value (A x) (D W0 ft x) (Dt x))).
  - move=> x hx; congr (elliptic_form_value _ _ _).
    by rewrite (elliptic_test_open_gradient hT q2_W0i hx).
  - move=> x hx; have hk : ~ K x by move=> hk; exact: hx (hKW hk).
    by rewrite hDt0 // (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
  have hE := real_total_integral_subtract hm halpha hQint.
  rewrite hab in hE.
  have -> : (fun x => elliptic_form_value (A x) (D W0 ft x) (Dt x)) =
      (fun x => t^-1 * (q2_m (Dt x) (x + h) - q2_m (Dt x) x) -
        Q (Qn x) (Dt x)).
    by apply: funext=> x; rewrite hA_point.
  exact: hE.
have hQ0 x : Q (Pn x - Qn x) 0 = 0 by exact: (bil0r (inner_bilinear hH)).
apply/(elliptic_test_total_integral (Phi := fun x v => Q (Pn x - Qn x) v)
  _ hT (fun _ hx => hx) q2_W0i hQ0).
have hE := real_total_integral_subtract hm hPint hQint.
have -> : (fun x => Q (Pn x - Qn x) (Dt x)) =
    (fun x => Q (Pn x) (Dt x) - Q (Qn x) (Dt x)).
  apply: funext=> x; rewrite (bilDl (inner_bilinear hH)).
  by rewrite -[- Qn x]scaleN1r (bilZl (inner_bilinear hH)) scaleN1r.
exact: hE.
Qed.
End Test.

Lemma regularity_q2_weak_equation_in :
  regularity_weak_equation W0 A (fun x => Pn x - Qn x) ft.
Proof.
move=> th [hth [K [hK [hKW hOff]]]].
exact: (regularity_q2_equation_test hth hK hKW hOff).
Qed.
End RegularityQ2EquationProof.

Section RegularityQ2Equation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation GP := (inner_norm_real_norm hP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation D := (@current_map_differential R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation Bo := (@metric_open_ball R T).

(** Source for [regularity_q2_difference_quotient_equation]: Federer
    5.2.15, pp. 555–556, case q = 2: for 0 < t < d < rho with
    U(b, rho) in U and the segments phi_nu([0, 1], x) in V for x in
    U(b, rho - d), the difference quotient f_nu = t^-1 [f(. + t e_i) - f]
    satisfies B_nu(D f_nu, D theta) = (P_nu - Q_nu, D theta) for theta in
    D[U(b, rho - d), R^(n-m)]. Federer takes nu > 1/d, that is t < d. *)
Theorem regularity_q2_difference_quotient_equation (V : set P)
    (G : P -> R^o) (U : set X) (f : X -> Y) (i : 'I_m) (b : T)
    (rho d t : R) :
  norm_class GP GS V G 2 -> @open NT U -> norm_class GX GY U f 1%N ->
  (forall theta : X -> Y, is_elliptic_system_test U theta ->
    is_measure_subset_integral mu [set x : T | U x]
      (real_total_integrand (fun x : T =>
        regularity_first V G ((0, theta x), D U theta x)
          (regularity_lift U f x))) 0%:E) ->
  (forall x, U x -> V (regularity_lift U f x)) ->
  0 < t -> t < d -> d < rho -> Bo b rho `<=` U ->
  (forall x, Bo b (rho - d) x -> forall s, 0 <= s <= 1 ->
    V (regularity_segment U f i t x s)) ->
  regularity_weak_equation (Bo b (rho - d))
    (regularity_q2_coefficient V G U f i t)
    (fun x => regularity_q2_P V G U f i t x - regularity_q2_Q V G U f i t x)
    (difference_quotient f i t).
Proof.
move=> hG hUo hf hEq hUV ht htd _ hball hseg.
have hUi y : U y -> norm_domain_interior NX U y.
  move=> hy; apply/(norm_domain_interior_neighbourhood GX U y).
  by rewrite openE in hUo; exact: hUo y hy.
exact: (regularity_q2_weak_equation_in hG hUi hf hEq hUV ht htd hball hseg).
Qed.
End RegularityQ2Equation.
