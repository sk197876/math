(** Federer (1969), 5.2.11, p. 547: if f : R^m -> R^(n-m) is of class 2
    and theta is a test function in D(R^m, R^(n-m)), then
      int Y[Df(x), Dtheta(x)] dL^m x = - int S[D^2 f(x)] . theta(x) dL^m x,
    where S[D^2 f(x)] = L f(x) is the value of the operator
    L f = S o D^2 f of EllipticSymbolProfile.v. Federer's coordinate
    computation integrates by parts in the coordinate directions; here
    the function
      phi_i(x) = Y(Df(x), X_i theta(x))
    (X_i theta(x) the rank-one map [w |-> w_i theta(x)]) is of class 1
    with compact support, so the integral of D_i phi_i vanishes by 4.1.1,
    p. 346, and the product rule gives
      D_i phi_i(x) = Y(D_i Df(x), X_i theta(x)) + Y(Df(x), X_i D_i theta(x)).
    Summing over i, the second terms give Y[Df(x), Dtheta(x)] because
    Dtheta(x) = sum_i X_i D_i theta(x), and the first terms give
    S[D^2 f(x)] . theta(x) by the coordinate formula of S and the
    symmetry of D^2 f(x) (3.1.11). We also record that the standard inner
    product of Hom(R^m, R^(n-m)) corresponds to the Laplace operator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct CoordinateProjection
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormMetric EuclideanCoordinateTopology EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanHomOperator EuclideanHomCompositionBound
  HomSpaceTopology EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNormTopologyAdapters
  NormClassOneUP NormClassOneDirectionalField NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityBilinear
  NormDifferentialUP NormDifferentialDirectional NormDifferentialLocal
  NormDifferentialFiniteCalculus NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormPartialDerivative
  NormIteratedDirectionalUP NormIteratedDirectionalLaws SymmetricForms
  SmoothCompactSet CurrentMapDifferential CompactScalarDirectionalIntegralZero
  NormCompactScalarSummability MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph HomInner HomInnerCoordinates LaplacianOperator
  EuclideanStiefelInnerSplitting
  EllipticSystemForms EllipticTestGradient
  EllipticCompactEnergy EllipticHessian EllipticDirectionalDerivative
  EllipticSymbolOperator EllipticSymbolProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_total_integral_big]: Federer 2.4.4, p. 83, the
    integral of a finite sum of summable functions, used in 5.2.11,
    p. 547. *)
Lemma real_total_integral_big (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (I : Type) (r : seq I)
    (F : I -> X -> R) (c : I -> R) :
  is_measure_integral mu (real_total_integrand (fun _ => 0)) 0%:E ->
  (forall i, is_measure_integral mu (real_total_integrand (F i)) (c i)%:E) ->
  is_measure_integral mu (real_total_integrand (fun x => \sum_(i <- r) F i x))
    (\sum_(i <- r) c i)%:E.
Proof.
move=> h0 hF; elim: r=> [|j r IH].
  rewrite big_nil; move: h0; congr (is_measure_integral _ _ _).
  by congr real_total_integrand; apply: funext=> x; rewrite big_nil.
rewrite big_cons.
have -> : (fun x => \sum_(i <- j :: r) F i x) =
    (fun x => F j x + \sum_(i <- r) F i x).
  by apply: funext=> x; rewrite big_cons.
have := real_total_integral_add hm (hF j) IH.
by [].
Qed.

Section IntegrationByParts.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NR := (fun x : R^o => `|x|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation D f := (@current_map_differential R m k setT f).
Variable A : S_m H R^o 2.
Local Notation a := (elliptic_form_value A).
Local Notation ha := (elliptic_form_symmetric_bilinear A).

(** Source for [rank_one_hom_value]: (X_i y)(w) = w_i y, Federer
    5.2.11, p. 547. *)
Lemma rank_one_hom_value (u w : X) (y : Y) : r1 u y w = dotX w u *: y.
Proof. by []. Qed.

(** Source for [rank_one_linear]: xi y is linear in y, Federer 5.2.11,
    p. 547. *)
Lemma rank_one_linear (u : X) : linear (r1 u).
Proof.
move=> c y z; apply: hom_ext=> w.
rewrite hom_addE hom_scaleE !rank_one_hom_value.
by rewrite scalerDr !scalerA mulrC.
Qed.

(** Source for [rank_one_left]: the linear map [y |-> xi y] of R^k into
    Hom(R^m, R^k), Federer 5.2.11, p. 547. *)
Definition rank_one_left (u : X) : Hom Y H :=
  @HomMap R Y H (r1 u) (introT (asboolP _) (rank_one_linear u)).

(** Source for [rank_one_leftE]: Federer 5.2.11, p. 547. *)
Lemma rank_one_leftE (u : X) (y : Y) : rank_one_left u y = r1 u y.
Proof. by []. Qed.

(** Source for [rank_one_left_bounded]: |xi y| = |xi| |y|, Federer
    1.7.9, p. 35. *)
Lemma rank_one_left_bounded (u : X) : norm_bounded_linear NY NH
  (rank_one_left u).
Proof.
exists (NX u); split; first exact: inner_norm_nonnegative.
by move=> y; rewrite rank_one_leftE rank_one_norm.
Qed.

(** Source for [hom_evaluation]: the evaluation [L |-> L w] of
    Hom(R^m, R^k), Federer 1.4.1, p. 17. *)
Definition hom_evaluation (w : X) : Hom H Y.
Proof.
apply: (@HomMap R H Y (fun L : H => L w)).
by apply/asboolP=> c L M; rewrite hom_addE hom_scaleE.
Defined.

(** Source for [hom_evaluationE]: Federer 1.4.1, p. 17. *)
Lemma hom_evaluationE (w : X) (L : H) : hom_evaluation w L = L w.
Proof. by []. Qed.

(** Source for [hom_evaluation_bounded]: |L w| <= ||L|| |w| <= |L| |w|,
    Federer 1.7.6, p. 33, and 1.7.9, p. 35. *)
Lemma hom_evaluation_bounded (w : X) : norm_bounded_linear NH NY
  (hom_evaluation w).
Proof.
exists (NX w); split; first exact: inner_norm_nonnegative.
move=> L; rewrite hom_evaluationE.
have h := @hom_operator_norm_bound R X Y _ _ hX hY m e (@coordinate_basisP R m)
  L w.
apply: le_trans h _; rewrite mulrC ler_wpM2l ?inner_norm_nonnegative //.
exact: euclidean_operator_le_hilbert_norm.
Qed.

(** Source for [hom_rank_one_sum]: L = sum_i X_i L(e_i) for L in
    Hom(R^m, R^k), Federer 5.2.11, p. 547, the decomposition
    Dtheta(x) = sum_i X_i D_i theta(x). *)
Lemma hom_rank_one_sum (L : H) : L = \sum_(i < m) r1 (e i) (L (e i)).
Proof.
apply: hom_ext=> w; rewrite hom_sumE.
under eq_bigr do rewrite rank_one_hom_value euclidean_inner_basis.
rewrite -[in LHS](euclidean_coordinate_expansion w).
by rewrite linear_sum; apply: eq_bigr=> i _; rewrite linearZ.
Qed.

(** Source for [rank_one_coefficient_expansion]: Federer 5.2.11,
    p. 547: Y(X_i y, X_k w) = sum_j sum_l Y_(i,j;k,l) y_j w_l. *)
Lemma rank_one_coefficient_expansion (i i' : 'I_m) (y w : Y) :
  a (r1 (e i) y) (r1 (e i') w) =
  \sum_(j < k) \sum_(l < k) elliptic_coefficient A i j i' l * (y j * w l).
Proof.
have hy : y = \sum_(j < k) y j *: v j by rewrite euclidean_coordinate_expansion.
have hw : w = \sum_(l < k) w l *: v l by rewrite euclidean_coordinate_expansion.
rewrite {1}hy {1}hw (linear_fun_sum (rank_one_linear (e i))).
rewrite (bilinear_suml ha.1); apply: eq_bigr=> j _.
rewrite (linZ (rank_one_linear (e i))) (bilZl ha.1).
rewrite (linear_fun_sum (rank_one_linear (e i'))) (bilinear_sumr ha.1).
rewrite scaler_sumr; apply: eq_bigr=> l _.
rewrite (linZ (rank_one_linear (e i'))) (bilZr ha.1) /elliptic_coefficient.
by rewrite !scalar_scaleE; ring.
Qed.

(** Source for [elliptic_symbol_core_rank_one]: Federer 5.2.11, p. 547:
    S(phi) . w = sum_i sum_k Y(X_i phi(e_i, e_k), X_k w). *)
Lemma elliptic_symbol_core_rank_one (p : 'I_m -> 'I_m -> Y) (w : Y) :
  dotY (elliptic_symbol_core A p) w =
  \sum_(i < m) \sum_(i' < m) a (r1 (e i) (p i i')) (r1 (e i') w).
Proof.
rewrite elliptic_symbol_core_pairing; apply: eq_bigr=> i _.
under [RHS]eq_bigr do rewrite rank_one_coefficient_expansion.
by rewrite exchange_big.
Qed.

Variable f : X -> Y.
Hypothesis hf : norm_class GX GY setT f 2.

(** Source for [class_two_differential]: Federer 3.1.11, p. 220. *)
Lemma class_two_differential x :
  has_norm_differential NX NY setT f x (D f x).
Proof.
have hf1 : norm_class GX GY setT f 1 := norm_class_lower (isT : (1 <= 2)%N) hf.
have [L hL] := (@norm_class_firstP R X Y NX NY GX GY setT f).1 hf1.
have hActual := norm_class_one_differential hL (Logic.I : setT x).
by rewrite (current_map_differential_unique hActual).
Qed.

(** Source for [class_two_hessian]: Federer 3.1.11, pp. 219-223: Df has
    a differential Hf at x and Hf(v)(w) = Hf(w)(v). *)
Lemma class_two_hessian x : exists Hf : Hom X H,
  has_norm_differential NX NH setT (fun y => D f y) x Hf /\
  forall s t, Hf s t = Hf t s.
Proof.
have [Hf [hHf hHv]] := elliptic_hessian_directional hf (Logic.I : setT x).
exists Hf; split=> // s t.
have hEv := norm_differential_postcompose GX hHf (hom_evaluation_bounded s).
have hDs : has_norm_differential NX NY setT
    (@elliptic_directional_derivative R m k setT s f) x
    (hom_comp (hom_evaluation s) Hf).
  apply: (norm_differential_domain_agreement GX _ hEv)=> y _.
  by rewrite elliptic_directional_derivativeE.
by rewrite hHv (current_map_differential_unique hDs) hom_compE.
Qed.

(** Source for [class_two_iterated_partial]: Federer 3.1.11, p. 223:
    if Hf is the differential of Df at x, then
    D_i D_k f(x) = Hf(e_i)(e_k). *)
Lemma class_two_iterated_partial x (Hf : Hom X H) (i i' : 'I_m) :
  has_norm_differential NX NH setT (fun y => D f y) x Hf ->
  has_norm_iterated_directional NY setT f [:: e i; e i'] x (Hf (e i) (e i')).
Proof.
move=> hHf.
have hInt z : norm_domain_interior NX setT z.
  exact: norm_differential_interior (class_two_differential z).
have h0 z : setT z -> has_norm_iterated_directional NY setT f [::] z (f z).
  by move=> _; split.
have h1 z : setT z -> has_norm_iterated_directional NY setT f [:: e i'] z
    (D f z (e i')).
  move=> _; apply: (iterated_partial_step GY h0 (hInt z)).
  have hP := norm_differential_partial GX GY (class_two_differential z) i'.
  exact: hP.
apply: (iterated_partial_step GY h1 (hInt x)).
have hEv := norm_differential_postcompose GX hHf
  (hom_evaluation_bounded (e i')).
have hP := norm_differential_partial GX GY hEv i.
by rewrite hom_compE hom_evaluationE in hP.
Qed.

(** Source for [elliptic_operator_hessian]: Federer 5.2.11, p. 547: if
    g = L f on R^m and Hf is the differential of Df at x, then
    g(x) . w = sum_i Y(Hf(e_i), X_i w). *)
Lemma elliptic_operator_hessian (g : X -> Y) x (Hf : Hom X H) (w : Y) :
  is_elliptic_operator_value A setT f g ->
  has_norm_differential NX NH setT (fun y => D f y) x Hf ->
  (forall s t, Hf s t = Hf t s) ->
  dotY (g x) w = \sum_(i < m) a (Hf (e i)) (r1 (e i) w).
Proof.
move=> [_ hg] hHf hSym.
have [p [hp ->]] := hg x Logic.I.
have hpE i i' : p i i' = Hf (e i) (e i').
  exact: (norm_iterated_directional_unique GY (hp i i')
    (class_two_iterated_partial i i' hHf)).
rewrite elliptic_symbol_core_rank_one exchange_big /=.
apply: eq_bigr=> i _.
rewrite (hom_rank_one_sum (Hf (e i))) (bilinear_suml ha.1).
by apply: eq_bigr=> i' _; rewrite hpE (hSym (e i')).
Qed.

Variable theta : X -> Y.
Hypothesis htheta : is_elliptic_system_test setT theta.

(** Source for [test_differential]: Federer 4.1.1, p. 343. *)
Lemma test_differential x :
  has_norm_differential NX NY setT theta x (D theta x).
Proof.
have [ht _] := htheta.
have [L hL] := (@norm_class_firstP R X Y NX NY GX GY setT theta).1 (ht 1%N).
have hActual := norm_class_one_differential hL (Logic.I : setT x).
by rewrite (current_map_differential_unique hActual).
Qed.

(** Source for [federer_5_2_11_integration_by_parts]: Federer 5.2.11,
    p. 547: if f is of class 2, g = L f = S o D^2 f, and theta is in
    D(R^m, R^(n-m)), then
      int Y[Df(x), Dtheta(x)] dL^m x = - int S[D^2 f(x)] . theta(x) dL^m x,
    both integrals existing. *)
Theorem federer_5_2_11_integration_by_parts (g : X -> Y) :
  is_elliptic_operator_value A setT f g ->
  exists b : R,
    is_elliptic_energy setT (fun _ => A) (D f) (D theta) b /\
    is_measure_integral mu
      (real_total_integrand (fun x => dotY (g x) (theta x))) (- b)%:E.
Proof.
move=> hg.
have [ht [K [hK [_ hOff]]]] := htheta.
have hThetaZero x : ~ K x -> D theta x = 0.
  exact: (@elliptic_test_gradient_support R m k theta K hK hOff x).
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hKN.
have hBound := @elliptic_constant_form_bilinear_bound R m k A.
have [M [hM hBM]] := hBound.2.
have hDf1 : norm_class GX GH setT (fun y => D f y) 1%N.
  exact: elliptic_hilbert_differential_class hf.
(* the energy integrand *)
pose u x := a (D f x) (D theta x).
have hU0 : norm_class_zero NX NR (fun _ => True) u.
  have hc := @norm_class_bilinear R X H H R^o NX NH NH NR GX GH GH GR setT
    (fun y => D f y) (fun y => D theta y) a 0%N hBound
    (norm_class_lower (isT : (0 <= 1)%N) hDf1)
    (elliptic_hilbert_differential_class (ht 1%N)).
  exact: norm_class_continuous hc.
have hUoff x : ~ smooth_compact_carrier C x -> u x = 0.
  by move=> hx; rewrite /u (hThetaZero x hx) (bil0r ha.1).
have [b hb] := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) C u hU0 hUoff.
have hZero : is_measure_integral mu (real_total_integrand (fun _ => 0)) 0%:E.
  have hz := real_total_integral_scale hm 0 hb.
  rewrite mul0r in hz; move: hz.
  by congr (is_measure_integral _ (real_total_integrand _) _);
    apply: funext=> w; rewrite mul0r.
(* the functions phi_i *)
pose phi (i : 'I_m) x := a (D f x) (rank_one_left (e i) (theta x)).
pose d1 (i : 'I_m) x := a (projT1 (cid (class_two_hessian x)) (e i))
  (r1 (e i) (theta x)).
pose d2 (i : 'I_m) x := a (D f x) (r1 (e i) (D theta x (e i))).
have hPhi i : is_measure_integral mu
    (real_total_integrand (fun x => d1 i x + d2 i x)) 0%:E.
  have hR : norm_class GX GH setT (fun x => rank_one_left (e i) (theta x)) 1.
    exact: norm_class_postcompose_linear (rank_one_left_bounded (e i)) (ht 1%N).
  have hC1 : norm_class GX GR setT (phi i) 1.
    exact: (@norm_class_bilinear R X H H R^o NX NH NH NR GX GH GH GR setT
      (fun y => D f y) (fun y => rank_one_left (e i) (theta y)) a 1%N hBound
      hDf1 hR).
  have [L hL] := (@norm_class_firstP R X R^o NX NR GX GR setT (phi i)).1 hC1.
  have hPOff x : ~ smooth_compact_carrier C x -> phi i x = 0.
    move=> hx; rewrite /phi (hOff x hx).
    by rewrite raddf0 (bil0r ha.1).
  have hI := @compact_scalar_directional_integral_zero R X NX GX m e
    (@coordinate_basisP R m) mu hm (@euclidean_distribution_measure_borel R m)
    (@euclidean_distribution_measure_compact_finite R m)
    (@euclidean_distribution_measure_translation R m) C (phi i) L (e i) hL
    hPOff.
  move: hI; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x.
  have [hHf _] := projT2 (cid (class_two_hessian x)).
  have hRd := norm_differential_postcompose GX (test_differential x)
    (rank_one_left_bounded (e i)).
  have hP := @norm_differential_bilinear_product R X H H R^o NX NH NH NR GX GH
    GH GR a ha.1 M setT (fun y => D f y)
    (fun y => rank_one_left (e i) (theta y)) x _ _ hM hBM hHf hRd.
  have hDL := norm_class_one_differential hL (Logic.I : setT x).
  rewrite (norm_differential_unique GX GR hDL hP).
  by rewrite /norm_bilinear_product_linear_term /=.
have hSum := real_total_integral_big hm (index_enum 'I_m) hZero hPhi.
rewrite big1 // in hSum.
have hEq x : \sum_(i <- index_enum 'I_m) (d1 i x + d2 i x) =
    dotY (g x) (theta x) + u x.
  rewrite big_split /=; congr (_ + _).
    have [hHf hSym] := projT2 (cid (class_two_hessian x)).
    by rewrite (elliptic_operator_hessian _ hg hHf hSym).
  rewrite /u [in RHS](hom_rank_one_sum (D theta x)) (bilinear_sumr ha.1).
  by [].
have hSum' : is_measure_integral mu
    (real_total_integrand (fun x => dotY (g x) (theta x) + u x)) 0%:E.
  by move: hSum; congr (is_measure_integral _ (real_total_integrand _) _);
    apply: funext=> x; rewrite hEq.
have hDiff := real_total_integral_subtract hm hSum' hb.
exists b; split.
  apply: ((@real_subset_integral_total R T mu setT u u b%:E
    (fun _ _ => erefl) (fun x hx => False_ind _ (hx Logic.I))).2 hb).
move: hDiff; rewrite sub0r.
congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> x; rewrite addrK.
Qed.
End IntegrationByParts.


Section LaplaceForm.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).

(** Source for [laplace_form]: the standard inner product of
    Hom(R^m, R^(n-m)) as a member of the second symmetric power,
    Federer 5.2.11, p. 547. *)
Definition laplace_form : S_m H R^o 2 :=
  two_form_of_bilinear (inner_bilinear hH) (inner_symmetric hH).

(** Source for [rank_one_hom_inner]: Federer 1.7.9, p. 35:
    (xi y) . (psi w) = (xi . psi)(y . w) in Hom(R^m, R^k). *)
Lemma rank_one_hom_inner (u u' : X) (y w : Y) :
  Q (r1 u y) (r1 u' w) = dotX u u' * dotY y w.
Proof.
rewrite /euclidean_hom_inner_product
  (@hom_inner_orthonormal_sum R X Y dotX dotY hX hY m e
    (@coordinate_basisP R m) m e (@coordinate_basisP R m)
    (@euclidean_coordinate_orthonormal_family R m)).
have hEntry i : dotY (r1 u y (e i)) (r1 u' w (e i)) =
    u i * u' i * dotY y w.
  change (dotY (dotX (e i) u *: y) (dotX (e i) u' *: w) =
    u i * u' i * dotY y w).
  rewrite (bilZl (inner_bilinear hY)) (bilZr (inner_bilinear hY)).
  rewrite !(inner_symmetric hX (e i)) !euclidean_inner_basis.
  by rewrite !scalar_scaleE mulrA.
under eq_bigr do rewrite hEntry.
by rewrite -mulr_suml.
Qed.

(** Source for [laplace_coefficient]: Federer 5.2.11, p. 547: for the
    standard inner product, Y_(i,j;k,l) = 1 if i = k and j = l, and 0
    otherwise. *)
Lemma laplace_coefficient (i : 'I_m) (j : 'I_k) (i' : 'I_m) (l : 'I_k) :
  elliptic_coefficient laplace_form i j i' l = (i == i')%:R * (j == l)%:R.
Proof.
rewrite /elliptic_coefficient /elliptic_form_value two_form_of_bilinearE.
rewrite rank_one_hom_inner !euclidean_inner_basis /coordinate_basis !ffunE.
by rewrite [i' == i]eq_sym [l == j]eq_sym; case: (i == i'); case: (j == l).
Qed.

(** Source for [sum_kronecker]: sum_k delta_(i,k) F(k) = F(i), Federer
    5.2.11, p. 547. *)
Lemma sum_kronecker n (i : 'I_n) (F : 'I_n -> R) :
  \sum_(i' < n) (i == i')%:R * F i' = F i.
Proof.
rewrite (bigD1 i) //= eqxx mul1r big1 ?addr0 // => i' hi'.
by rewrite eq_sym (negbTE hi') mul0r.
Qed.

(** Source for [federer_5_2_11_laplace_symbol]: Federer 5.2.11, p. 547:
    for the standard inner product of Hom(R^m, R^(n-m)),
    S(phi) = sum_i phi(e_i, e_i). *)
Theorem federer_5_2_11_laplace_symbol (p : 'I_m -> 'I_m -> Y) :
  elliptic_symbol_core laplace_form p = \sum_(i < m) p i i.
Proof.
apply: euclidean_pairing_ext=> w.
rewrite elliptic_symbol_core_pairing (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> i _.
under eq_bigr=> j _ do under eq_bigr=> i' _ do under eq_bigr=> l _ do
  rewrite laplace_coefficient -mulrA.
under eq_bigr=> j _ do under eq_bigr=> i' _ do rewrite -mulr_sumr.
under eq_bigr=> j _ do rewrite sum_kronecker.
under eq_bigr=> j _ do rewrite sum_kronecker.
by [].
Qed.

(** Source for [federer_5_2_11_laplace_operator]: Federer 5.2.11, p. 547:
    to the standard inner product of Hom(R^m, R^(n-m)) corresponds the
    Laplace operator of 5.2.10, p. 545: if g = L f on the open set U,
    then g = Lap f on U. *)
Theorem federer_5_2_11_laplace_operator (U : X -> Prop) (f g : X -> Y) :
  is_elliptic_operator_value laplace_form U f g ->
  is_laplacian GY U f g.
Proof.
move=> [hf hg]; split=> // x hx.
have [p [hp ->]] := hg x hx.
exists (fun i => p i i); split; first by move=> i; exact: hp.
exact: federer_5_2_11_laplace_symbol.
Qed.
End LaplaceForm.
