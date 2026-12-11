(** Federer (1969), 5.2.15, p. 558, the inductive step: the difference
    quotients of a solution of a linear system. Let A be a field of
    symmetric bilinear forms on Hom(R^m, R^(n-m)), Omega a field in
    Hom(R^m, R^(n-m)) and g a map of class 1 on U(b, rho) with

      int <D theta (.) D g, A> = int D theta . Omega
        for theta in D[U(b, rho), R^(n-m)].

    For 0 < t < d, h = t e_i and g_t = t^-1 [g(. + h) - g], put

      zeta_t(x) = t^-1 [Omega(x + h) - Omega(x)],
      sigma . eta_t(x) = t^-1 <D g(x + h) (.) sigma, A(x + h) - A(x)>.

    Then g_t satisfies on U(b, rho - d) the linear system with the same
    coefficients A and the source zeta_t - eta_t. This is Federer's
    passage from (8) for s to the system satisfied by
    nu [D_s f(. + nu^-1 e_i) - D_s f], with t = nu^-1, written for a
    general linear system as in the proof of the lemma lem:ho:tower of
    the quantitative draft MK2. The proof tests the equation with
    theta_t(x) = t^-1 [theta(x - h) - theta(x)], supported by the
    closed ball B(b, rho - d + t), and uses the translation invariance
    of L^m, 2.7.16, p. 135. The coefficients enter only through the
    continuity of the maps y |-> <tau (.) sigma, A(y)>. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear TensorUP RealNormUP NormMetric
  InnerProductUP InnerProductLaws InnerNorm InnerMetric
  HilbertFormCompactness ProductInner GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanCoordinateMetric MeasureUP
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph
  PartialFunctionUP NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps
  NormDifferentialArithmetic NormDifferentialLocal NormClassZeroArithmetic
  NormClassZeroScalarProduct NormClassZeroFiniteSum NormClassZeroBilinear
  NormBoundedBilinearUP InnerNormalizationSmooth NormClassHigherDerivative
  NormBoundedLinearTopology CoveringFamilyUP MetricClosedBalls
  SmoothCompactSet NormCompactScalarSummability SymmetricForms
  EllipticSystemForms EllipticSymbolOperator EllipticCoordinateEnergy
  EllipticTestExtension EllipticTestGradient FrozenTestIntegrals
  EllipticInwardBalls CurrentMapDifferential RegularityStatement
  SegmentAverageFubiniTools RegularityByParts DifferenceQuotientBasics
  RegularityEquationRestrict RegularityQ2Data RegularityQ2Tools
  RegularityOmega CoordinateProjection SubmanifoldCompactChartExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityLinearData.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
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
Local Notation efv := (@elliptic_form_value R H).

(** Source for [regularity_linear_zeta]: zeta_nu(x) =
    nu [Omega_s(x + nu^-1 e_i) - Omega_s(x)] in Federer 5.2.15,
    p. 558, with t = nu^-1. *)
Definition regularity_linear_zeta (Om : X -> H) (i : 'I_m) (t : R) :
    X -> H :=
  fun x => t^-1 *: (Om (x + t *: e i) - Om x).

(** Source for [regularity_linear_eta]: eta_nu(x) of Federer 5.2.15,
    p. 558: sigma . eta_nu(x) =
    nu <D g(x + nu^-1 e_i) (.) sigma, A(x + nu^-1 e_i) - A(x)>,
    represented through the inner product of 1.7.9, p. 35. *)
Definition regularity_linear_eta (A : X -> S_m H R^o 2) (W : set X)
    (g : X -> Y) (i : 'I_m) (t : R) : X -> H :=
  fun x => regularity_riesz (fun sigma =>
    t^-1 * (efv (A (x + t *: e i)) (D W g (x + t *: e i)) sigma -
      efv (A x) (D W g (x + t *: e i)) sigma)).

(** Source for [regularity_linear_form_linear]: Federer 5.2.3, p. 534,
    the integrand of B is linear in its second slot. *)
Lemma regularity_linear_form_linear (B : S_m H R^o 2) (u : H) :
  linear (fun w => (efv B u w : R^o)).
Proof. exact: (elliptic_form_symmetric_bilinear B).1.2 u. Qed.

(** Source for [regularity_linear_etaE]: the defining identity of
    eta_nu in Federer 5.2.15, p. 558, by 1.7.9, p. 35. *)
Lemma regularity_linear_etaE (A : X -> S_m H R^o 2) (W : set X)
    (g : X -> Y) (i : 'I_m) (t : R) (x : X) (sigma : H) :
  Q (regularity_linear_eta A W g i t x) sigma =
    t^-1 * (efv (A (x + t *: e i)) (D W g (x + t *: e i)) sigma -
      efv (A x) (D W g (x + t *: e i)) sigma).
Proof.
rewrite /regularity_linear_eta regularity_rieszE // => a s u.
have h1 := regularity_linear_form_linear (A (x + t *: e i))
  (D W g (x + t *: e i)) a s u.
have h2 := regularity_linear_form_linear (A x) (D W g (x + t *: e i)) a s u.
rewrite h1 h2 /GRing.scale /=.
by rewrite opprD addrACA -mulrBr mulrDr mulrCA.
Qed.

(** Source for [regularity_linear_hom_functional]: Federer 1.7.9,
    p. 35, a linear functional on Hom(R^m, R^(n-m)) in the coordinates
    of the orthonormal basis of rank-one maps. *)
Lemma regularity_linear_hom_functional (l : H -> R^o) (s : H) :
  linear l -> l s = \sum_(q : I) l (E q) * Q s (E q).
Proof.
move=> hl; rewrite {1}(regularity_hom_expansion s) (linear_fun_sum hl).
by apply: eq_bigr=> q _; rewrite (linZ hl) mulrC.
Qed.

(** Source for [regularity_linear_form_expand]: Federer 1.7.9, p. 35,
    and 5.2.3, p. 534, a bilinear form in the coordinates of the
    orthonormal basis. *)
Lemma regularity_linear_form_expand (B : S_m H R^o 2) (u v : H) :
  efv B u v = \sum_(p : I)
    (\sum_(q : I) efv B (E p) (E q) * Q v (E q)) * Q u (E p).
Proof.
have hl : linear (fun w => (efv B w v : R^o)).
  exact: (elliptic_form_symmetric_bilinear B).1.1 v.
rewrite (regularity_linear_hom_functional u hl); apply: eq_bigr=> p _.
congr (_ * _).
exact: (regularity_linear_hom_functional v
  (regularity_linear_form_linear B (E p))).
Qed.

(** Source for [regularity_linear_form_class_zero]: Federer 3.1.11,
    p. 220: x |-> <u(x) (.) v(x), A(x)> is continuous when u, v and
    the coefficients of A are continuous. *)
Lemma regularity_linear_form_class_zero (O : set X)
    (A : X -> S_m H R^o 2) (u v : X -> H) :
  (forall y, O y -> norm_domain_interior NX O y) ->
  (forall p q : I,
    norm_class_zero NX NS O (fun y => (efv (A y) (E p) (E q) : R^o))) ->
  norm_class_zero NX NH O u -> norm_class_zero NX NH O v ->
  norm_class_zero NX NS O (fun x => (efv (A x) (u x) (v x) : R^o)).
Proof.
move=> hO hA hu hv.
have hQ (w : X -> H) (q : I) : norm_class_zero NX NH O w ->
    norm_class_zero NX NS O (fun x => (Q (w x) (E q) : R^o)).
  exact: regularity_inner_class_zero.
apply: (norm_class_zero_domain_agreement (f := fun x => \sum_(p : I)
  (\sum_(q : I) efv (A x) (E p) (E q) * Q (v x) (E q)) *: (Q (u x) (E p)
  : R^o))).
  by move=> x _; rewrite regularity_linear_form_expand.
apply: (norm_class_zero_finite_sum GX GS hO)=> p.
apply: (norm_class_zero_scalar_product GS _ (hQ _ _ hu)).
apply: (norm_class_zero_finite_sum GX GS hO)=> q.
exact: (norm_class_zero_scalar_product GS (hA p q) (hQ _ _ hv)).
Qed.

(** Source for [regularity_linear_inner_class_zero]: Federer 1.7.1,
    p. 28, and 3.1.11, p. 220: x |-> u(x) . v(x) is continuous when u
    and v are continuous. *)
Lemma regularity_linear_inner_class_zero (O : set X) (u v : X -> H) :
  norm_class_zero NX NH O u -> norm_class_zero NX NH O v ->
  norm_class_zero NX NS O (fun x => (Q (u x) (v x) : R^o)).
Proof.
exact: (norm_class_zero_bilinear GH GH GS
  (inner_product_norm_bounded_bilinear hH)).
Qed.

(** Source for [regularity_linear_compact_integral]: Federer 2.4.10,
    p. 85, and 2.5.17, p. 111: a function continuous on the open set O
    and vanishing outside a compact subset of O is integrable. *)
Lemma regularity_linear_compact_integral (O C : set X) (F : X -> R^o) :
  (forall y, O y -> norm_domain_interior NX O y) ->
  compact [set x : T | C x] -> C `<=` O ->
  norm_class_zero NX NS O F -> (forall x, ~ C x -> F x = 0) ->
  exists a : R, is_measure_integral mu (real_total_integrand F) a%:E.
Proof.
move=> hO hC hCO hF hOff.
have hCN : @compact NT C.
  have h := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hC.
  change (@compact NT ((fun x : X => x) @` C)) in h.
  by rewrite image_id in h.
have hc := regularity_zero_extension_class hC hCO (j := 0)
  ((norm_class_zeroP _ _ _ _).2 hF) hOff.
apply: (@norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m)
  (@Build_smooth_compact_set R X NX GX setT C (fun _ _ => Logic.I) hCN)).
  exact: (norm_class_zeroP _ _ _ _).1 hc.
by move=> x hx; exact: hOff.
Qed.

(** Source for [regularity_linear_class_zero_sub]: Federer 3.1.11,
    p. 220, continuity on a set restricts to an open subset. *)
Lemma regularity_linear_class_zero_sub (Z : lmodType R) (NZ : Z -> R)
    (A1 A2 : X -> Prop) (g : X -> Z) :
  norm_class_zero NX NZ A1 g -> (forall x, A2 x -> A1 x) ->
  (forall y, A2 y -> norm_domain_interior NX A2 y) ->
  norm_class_zero NX NZ A2 g.
Proof.
move=> hg h21 h2 a ha; split; first exact: h2.
move=> e0 he0; have [d0 [hd0 hD]] := (hg a (h21 a ha)).2 e0 he0.
by exists d0; split=> // u hu; apply: hD; exact: h21.
Qed.
End RegularityLinearData.

Section RegularityLinearEquationProof.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation D := (@current_map_differential R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation efv := (@elliptic_form_value R H).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).

Variables (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y) (i : 'I_m)
  (b : T) (rho d t : R).
Hypothesis hA : forall tau sigma : H,
  norm_class_zero NX NS (Bo b rho) (fun y => (efv (A y) tau sigma : R^o)).
Hypothesis hOm : norm_class_zero NX NH (Bo b rho) Om.
Hypothesis hg : norm_class GX GY (Bo b rho) g 1%N.
Hypothesis hEq : regularity_weak_equation (Bo b rho) A Om g.
Hypothesis ht : 0 < t.
Hypothesis htd : t < d.

Local Notation W1 := (Bo b rho).
Local Notation W0 := (Bo b (rho - d)).
Local Notation h := (t *: e i).
Local Notation C := (Bc b (rho - d + t)).
Local Notation Dg := (D W1 g).
Local Notation gt := (difference_quotient g i t).
Local Notation zeta := (regularity_linear_zeta Om i t).
Local Notation eta := (regularity_linear_eta A W1 g i t).

Let basis_norm : NX (e i) = 1.
Proof.
apply: (inner_norm_value _ ler01); rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

Let hW1i y : W1 y -> norm_domain_interior NX W1 y.
Proof. exact: elliptic_euclidean_ball_interior. Qed.

Let hW0i y : W0 y -> norm_domain_interior NX W0 y.
Proof. exact: elliptic_euclidean_ball_interior. Qed.

Let shift x s : W0 x -> 0 <= s <= 1 -> C (x + s *: h).
Proof.
move=> hx /andP [hs0 hs1].
change (is_true (NX (b - x) < rho - d)) in hx.
change (is_true (NX (b - (x + s *: h)) <= rho - d + t)).
have -> : b - (x + s *: h) = (b - x) + (- (s *: h)) by rewrite opprD addrA.
apply: le_trans (real_seminorm_triangle GX.1 _ _) _.
rewrite (real_seminorm_negate GX.1) !(real_seminorm_scale GX.1).
rewrite basis_norm mulr1 !ger0_norm ?(ltW ht) //.
have : s * t <= t by apply: ler_piMl=> //; exact: ltW.
lra.
Qed.

Let W0C : W0 `<=` C.
Proof.
move=> x hx; change (is_true (NX (b - x) < rho - d)) in hx.
change (is_true (NX (b - x) <= rho - d + t)).
apply: (le_trans (ltW hx)); rewrite lerDl; exact: ltW.
Qed.

Let CW1 : C `<=` W1.
Proof.
apply: regularity_closed_ball_open_ball.
by move: htd ht; lra.
Qed.

Let CT : compact [set x : T | C x].
Proof. exact: (@euclidean_inner_closed_ball_compact R m b (rho - d + t)). Qed.

Let W0W1 x : W0 x -> W1 x.
Proof. by move=> hx; apply: CW1; exact: W0C. Qed.

Let W0h x : W0 x -> W1 (x + h).
Proof.
move=> hx; apply: CW1; have := shift (s := 1) hx; rewrite scale1r; apply.
by rewrite ler01 lexx.
Qed.

Let hDg : norm_class_zero NX NH W1 Dg.
Proof. exact: elliptic_gradient_hilbert_continuous. Qed.

Let hDgh : norm_class_zero NX NH W0 (fun x => Dg (x + h)).
Proof.
apply: (regularity_linear_class_zero_sub
  (regularity_class_zero_translate (c := h) hDg)) => //; exact: W0h.
Qed.

Let hA0 : forall p q : I,
  norm_class_zero NX NS W0 (fun y => (efv (A y) (E p) (E q) : R^o)).
Proof.
by move=> p q; apply: (regularity_linear_class_zero_sub (hA _ _)).
Qed.

Let hA1 : forall p q : I,
  norm_class_zero NX NS W1 (fun y => (efv (A y) (E p) (E q) : R^o)).
Proof. by move=> p q; exact: hA. Qed.

Let hAh : forall p q : I,
  norm_class_zero NX NS W0 (fun y => (efv (A (y + h)) (E p) (E q) : R^o)).
Proof.
move=> p q; apply: (regularity_linear_class_zero_sub
  (regularity_class_zero_translate (c := h) (hA (E p) (E q)))) => //.
Qed.

Let hOm0 : norm_class_zero NX NH W0 Om.
Proof. exact: (regularity_linear_class_zero_sub hOm). Qed.

Let hOmh : norm_class_zero NX NH W0 (fun x => Om (x + h)).
Proof.
apply: (regularity_linear_class_zero_sub
  (regularity_class_zero_translate (c := h) hOm)) => //; exact: W0h.
Qed.

Let hDgt x : W0 x -> D W0 gt x = t^-1 *: (Dg (x + h) - Dg x).
Proof.
by move=> hx; rewrite (difference_quotient_differential i ht (ltW htd) hg hx).
Qed.

Let efv0 (B : S_m H R^o 2) u : efv B u 0 = 0.
Proof. exact: (bil0r (elliptic_form_symmetric_bilinear B).1). Qed.

Let Q0 (u : H) : Q u 0 = 0.
Proof. exact: (bil0r (inner_bilinear hH)). Qed.

Let efv_comb (B : S_m H R^o 2) u (c : R) (v w : H) :
  efv B u (c *: (v - w)) = c * (efv B u v - efv B u w).
Proof.
have hl := regularity_linear_form_linear B u.
rewrite (linZ hl) -[- w]scaleN1r (linD hl) (linZ hl).
by rewrite /GRing.scale /= mulN1r.
Qed.

Let Q_comb (u : H) (c : R) (v w : H) :
  Q u (c *: (v - w)) = c * (Q u v - Q u w).
Proof.
rewrite (bilZr (inner_bilinear hH)) (bilDr (inner_bilinear hH)).
rewrite -[- w]scaleN1r (bilZr (inner_bilinear hH)).
by rewrite /GRing.scale /= mulN1r.
Qed.

Let Q_subl (u v w : H) : Q (u - v) w = Q u w - Q v w.
Proof.
rewrite (bilDl (inner_bilinear hH)) -[- v]scaleN1r.
rewrite (bilZl (inner_bilinear hH)).
by rewrite /GRing.scale /= mulN1r.
Qed.

Let efv_combl (B : S_m H R^o 2) u (c : R) (v w : H) :
  efv B (c *: (v - w)) u = c * (efv B v u - efv B w u).
Proof.
have hl : linear (fun z => (efv B z u : R^o)).
  exact: (elliptic_form_symmetric_bilinear B).1.1 u.
rewrite (linZ hl) -[- w]scaleN1r (linD hl) (linZ hl).
by rewrite /GRing.scale /= mulN1r.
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

Let hKC x : K x -> C x.
Proof. by move=> hx; apply: W0C; exact: hKW. Qed.

Let hKh x : K (x - h) -> C x.
Proof.
move=> hx; have := shift (s := 1) (hKW hx); rewrite scale1r subrK; apply.
by rewrite ler01 lexx.
Qed.

Let hDth0 x : ~ C x -> Dt (x - h) = 0.
Proof. by move=> hx; apply: hDt0=> hk; exact: hx (hKh hk). Qed.

Let hDth : norm_class_zero NX NH W1 (fun x => Dt (x - h)).
Proof.
apply: (regularity_linear_class_zero_sub
  (regularity_class_zero_translate (c := - h) hDtc)) => //.
Qed.

Let hDt1 : norm_class_zero NX NH W1 Dt.
Proof. exact: (regularity_linear_class_zero_sub hDtc). Qed.

Let hDtW0 : norm_class_zero NX NH W0 Dt.
Proof. exact: (regularity_linear_class_zero_sub hDtc). Qed.

(** theta_t and its differential. *)
Local Definition rlq_thn := difference_quotient_dir th (- e i) t.

Local Definition rlq_Dn (x : X) : H := t^-1 *: (Dt (x - h) - Dt x).

Let hthnE x : rlq_thn x = t^-1 *: (th (x - h) - th x).
Proof. by rewrite /rlq_thn /difference_quotient_dir scalerN. Qed.

Let hDn x : D setT rlq_thn x = rlq_Dn x.
Proof.
apply: current_map_differential_unique.
have hd y : has_norm_differential NX (inner_norm hY) setT th y (Dt y).
  exact: (norm_class_one_differential
    (current_map_differential_class_one_field hth1) (a := y) Logic.I).
have hint : norm_domain_interior NX setT x.
  by exists 1; split=> //; exact: ltr01.
have hq := difference_quotient_dir_differential GX GY (A := setT)
  (B := setT) (u := th) (v := - e i) (t := t) hint (fun _ _ => Logic.I)
  (fun _ _ => Logic.I) (hd _) (hd x).
by rewrite scalerN in hq.
Qed.

Let hthn_off x : ~ C x -> rlq_thn x = 0 /\ rlq_Dn x = 0.
Proof.
move=> hx; have hk : ~ K x by move=> hk; exact: hx (hKC hk).
have hkh : ~ K (x - h) by move=> hk2; exact: hx (hKh hk2).
rewrite hthnE /rlq_Dn !hOff // !hDt0 //.
by rewrite !subrr !scaler0.
Qed.

Local Definition rlq_identity : Hom X X.
Proof.
apply: (@HomMap R X X (fun x => x)).
by apply/asboolP=> a u v.
Defined.

Let hthn_test : is_elliptic_system_test W1 rlq_thn.
Proof.
split.
  move=> q; apply: (norm_class_open_restriction (A := setT)
    (fun _ _ => Logic.I) hW1i).
  have hint y : setT y -> norm_domain_interior NX setT y.
    by move=> _; exists 1; split=> //; exact: ltr01.
  have hs : norm_class GX GX setT (fun x => x + t *: - e i) q.
    apply: (norm_class_add (f := fun x => rlq_identity x)
      (g := fun _ => t *: - e i)).
      apply: (norm_class_linear GX GX q hint).
      exists 1; split; first exact: ler01.
      by move=> v; rewrite mul1r.
    exact: (norm_class_constant GX GX (t *: - e i) q hint).
  have hc := norm_class_compose_on (fun _ _ => Logic.I) hs (hthS q).
  exact: (norm_class_scale t^-1 (norm_class_subtract hc (hthS q))).
exists C; split; first exact: CT.
split; first exact: CW1.
by move=> x hx; exact: (hthn_off hx).1.
Qed.

(** The five integrals of the computation. *)
Local Definition rlq_Fa x : R^o := efv (A x) (Dg x) (Dt (x - h)).
Local Definition rlq_Fb x : R^o := efv (A x) (Dg x) (Dt x).
Local Definition rlq_Fc x : R^o := efv (A x) (Dg (x + h)) (Dt x).
Local Definition rlq_Oa x : R^o := Q (Om x) (Dt (x - h)).
Local Definition rlq_Ob x : R^o := Q (Om x) (Dt x).

Let hFa : exists a : R,
  is_measure_integral mu (real_total_integrand rlq_Fa) a%:E.
Proof.
apply: (regularity_linear_compact_integral hW1i CT CW1).
  exact: (regularity_linear_form_class_zero hW1i hA1 hDg hDth).
by move=> x hx; rewrite /rlq_Fa hDth0 // efv0.
Qed.

Let hFb : exists a : R,
  is_measure_integral mu (real_total_integrand rlq_Fb) a%:E.
Proof.
apply: (regularity_linear_compact_integral hW0i hK hKW).
  apply: (regularity_linear_form_class_zero hW0i hA0 _ hDtW0).
  exact: (regularity_linear_class_zero_sub hDg).
by move=> x hx; rewrite /rlq_Fb hDt0 // efv0.
Qed.

Let hFc : exists a : R,
  is_measure_integral mu (real_total_integrand rlq_Fc) a%:E.
Proof.
apply: (regularity_linear_compact_integral hW0i hK hKW).
  exact: (regularity_linear_form_class_zero hW0i hA0 hDgh hDtW0).
by move=> x hx; rewrite /rlq_Fc hDt0 // efv0.
Qed.

Let hOa : exists a : R,
  is_measure_integral mu (real_total_integrand rlq_Oa) a%:E.
Proof.
apply: (regularity_linear_compact_integral hW1i CT CW1).
  exact: (regularity_linear_inner_class_zero hOm hDth).
by move=> x hx; rewrite /rlq_Oa hDth0 // Q0.
Qed.

Let hOb : exists a : R,
  is_measure_integral mu (real_total_integrand rlq_Ob) a%:E.
Proof.
apply: (regularity_linear_compact_integral hW0i hK hKW).
  exact: (regularity_linear_inner_class_zero hOm0 hDtW0).
by move=> x hx; rewrite /rlq_Ob hDt0 // Q0.
Qed.

(** Source for [regularity_linear_equation_test]: Federer 5.2.15,
    p. 558, the system for the difference quotient tested with theta. *)
Lemma regularity_linear_equation_test :
  exists a : R,
    is_elliptic_energy W0 A (D W0 gt) (D W0 th) a /\
    is_measure_subset_integral mu W0
      (real_total_integrand (fun x => Q (zeta x - eta x) (D W0 th x)))
      a%:E.
Proof.
have [ja hja] := hFa.
have [jb hjb] := hFb.
have [jc hjc] := hFc.
have [oa hoa] := hOa.
have [ob hob] := hOb.
(* The equation tested with theta_t. *)
have [a [haE haO]] := hEq hthn_test.
have hon1 x : [set x : T | W1 x] x ->
    efv (A x) (Dg x) (rlq_Dn x) = efv (A x) (Dg x) (D W1 rlq_thn x).
  move=> hx; rewrite (elliptic_test_open_gradient hthn_test hW1i hx).
  by rewrite hDn.
have hoff1 x : ~ [set x : T | W1 x] x -> efv (A x) (Dg x) (rlq_Dn x) = 0.
  move=> hx; have hC : ~ C x by move=> hc; exact: hx (CW1 hc).
  by have [_ ->] := hthn_off hC; exact: efv0.
have haE' := (real_subset_integral_total mu _ hon1 hoff1).1 haE.
have hon2 x : [set x : T | W1 x] x ->
    Q (Om x) (rlq_Dn x) = Q (Om x) (D W1 rlq_thn x).
  move=> hx; rewrite (elliptic_test_open_gradient hthn_test hW1i hx).
  by rewrite hDn.
have hoff2 x : ~ [set x : T | W1 x] x -> Q (Om x) (rlq_Dn x) = 0.
  move=> hx; have hC : ~ C x by move=> hc; exact: hx (CW1 hc).
  by have [_ ->] := hthn_off hC; exact: Q0.
have haO' := (real_subset_integral_total mu _ hon2 hoff2).1 haO.
have hJ := real_total_integral_scale hm t^-1
  (real_total_integral_subtract hm hja hjb).
have hO := real_total_integral_scale hm t^-1
  (real_total_integral_subtract hm hoa hob).
have hEJ : (fun x => efv (A x) (Dg x) (rlq_Dn x)) =
    (fun x => t^-1 * (rlq_Fa x - rlq_Fb x)).
  by apply: funext=> x; rewrite /rlq_Dn efv_comb.
have hEO : (fun x => Q (Om x) (rlq_Dn x)) =
    (fun x => t^-1 * (rlq_Oa x - rlq_Ob x)).
  by apply: funext=> x; rewrite /rlq_Dn Q_comb.
rewrite hEJ in haE'; rewrite hEO in haO'.
have hval1 := measure_integral_unique haE' hJ.
have hval2 := measure_integral_unique haO' hO.
have hab : t^-1 * (ja - jb) = t^-1 * (oa - ob).
  by move: hval1 hval2=> [<-] [<-].
(* The translated integrals. *)
have hja' : is_measure_integral mu (real_total_integrand
    (fun x => efv (A (x + h)) (Dg (x + h)) (Dt x))) ja%:E.
  have hs := segment_translation_integral h hja.
  have -> : (fun x => efv (A (x + h)) (Dg (x + h)) (Dt x)) =
      (fun y => rlq_Fa (h + y)).
    by apply: funext=> y; rewrite /rlq_Fa [h + y]addrC addrK.
  exact: hs.
have hoa' : is_measure_integral mu (real_total_integrand
    (fun x => Q (Om (x + h)) (Dt x))) oa%:E.
  have hs := segment_translation_integral h hoa.
  have -> : (fun x => Q (Om (x + h)) (Dt x)) =
      (fun y => rlq_Oa (h + y)).
    by apply: funext=> y; rewrite /rlq_Oa [h + y]addrC addrK.
  exact: hs.
(* The parts with eta and zeta. *)
have hEta := real_total_integral_scale hm t^-1
  (real_total_integral_subtract hm hja' hjc).
have hZeta := real_total_integral_scale hm t^-1
  (real_total_integral_subtract hm hoa' hob).
have hEtaE : (fun x => t^-1 * (efv (A (x + h)) (Dg (x + h)) (Dt x) -
    rlq_Fc x)) = (fun x => Q (eta x) (Dt x)).
  by apply: funext=> x; rewrite regularity_linear_etaE.
have hZetaE : (fun x => t^-1 * (Q (Om (x + h)) (Dt x) - rlq_Ob x)) =
    (fun x => Q (zeta x) (Dt x)).
  apply: funext=> x; rewrite /regularity_linear_zeta.
  rewrite (bilZl (inner_bilinear hH)) Q_subl.
  by [].
rewrite hEtaE in hEta; rewrite hZetaE in hZeta.
have hS := real_total_integral_subtract hm hZeta hEta.
exists (t^-1 * (jc - jb)); split.
  rewrite /is_elliptic_energy.
  apply/(real_subset_integral_total mu (g := fun x =>
    t^-1 * (rlq_Fc x - rlq_Fb x))).
  - move=> x hx; rewrite (elliptic_test_open_gradient hT hW0i hx).
    by rewrite hDgt // efv_combl /rlq_Fc /rlq_Fb.
  - move=> x hx; have hk : ~ K x by move=> hk; exact: hx (hKW hk).
    by rewrite /rlq_Fc /rlq_Fb hDt0 // !efv0 subrr mulr0.
  exact: (real_total_integral_scale hm t^-1
    (real_total_integral_subtract hm hjc hjb)).
have hQ0 x : Q (zeta x - eta x) 0 = 0 by exact: Q0.
apply/(elliptic_test_total_integral (Phi := fun x v => Q (zeta x - eta x) v)
  _ hT (fun _ hx => hx) hW0i hQ0).
have -> : t^-1 * (jc - jb) =
    t^-1 * (oa - ob) - t^-1 * (ja - jc).
  by rewrite -hab; ring.
have -> : (fun x => Q (zeta x - eta x) (Dt x)) =
    (fun x => Q (zeta x) (Dt x) - Q (eta x) (Dt x)).
  by apply: funext=> x; rewrite Q_subl.
exact: hS.
Qed.
End Test.

Lemma regularity_linear_weak_equation_in :
  regularity_weak_equation W0 A (fun x => zeta x - eta x) gt.
Proof.
move=> th [hth [K [hK [hKW hOff]]]].
exact: (regularity_linear_equation_test hth hK hKW hOff).
Qed.
End RegularityLinearEquationProof.

Section RegularityLinearEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation efv := (@elliptic_form_value R H).
Local Notation Bo := (@metric_open_ball R T).

(** Source for [regularity_linear_difference_quotient_equation]:
    Federer 5.2.15, p. 558: if g satisfies on U(b, rho) the linear
    system with coefficients A and source Omega, then for 0 < t < d the
    difference quotient g_t = t^-1 [g(. + t e_i) - g] satisfies on
    U(b, rho - d) the system with the coefficients A and the source
    zeta_t - eta_t. Federer takes nu > 1/d, that is t = nu^-1 < d; the
    maps y |-> <tau (.) sigma, A(y)> and Omega are continuous there, as
    they are of class 1 in Federer's application. *)
Theorem regularity_linear_difference_quotient_equation
    (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y) (i : 'I_m) (b : T)
    (rho d t : R) :
  (forall tau sigma : H,
    norm_class_zero NX NS (Bo b rho) (fun y => (efv (A y) tau sigma : R^o))) ->
  norm_class_zero NX NH (Bo b rho) Om ->
  norm_class GX GY (Bo b rho) g 1%N ->
  regularity_weak_equation (Bo b rho) A Om g ->
  0 < t -> t < d ->
  regularity_weak_equation (Bo b (rho - d)) A
    (fun x => regularity_linear_zeta Om i t x -
      regularity_linear_eta A (Bo b rho) g i t x)
    (difference_quotient g i t).
Proof. exact: regularity_linear_weak_equation_in. Qed.
End RegularityLinearEquation.
