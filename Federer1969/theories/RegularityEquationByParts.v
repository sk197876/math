(** Federer (1969), 5.2.15(8), p. 554, for s = (i): the equation
      B(D D_i f, D theta) = (Omega_i, D theta)_U
    for every test theta in D(U, R^(n-m)), obtained by integration by
    parts when f is of class 2 on U. With
    psi(x) = [x, f(x), Df(x)], the function D_i theta is a test, and
    5.2.15(4) gives
      int <[0, D_i theta(x), D D_i theta(x)], DG(psi(x))> dL^m x = 0.
    The coordinates of D D_i theta(x) are the partial derivatives D_i
    of the coordinates of D theta(x), by the symmetry of D^2 theta; the
    integration by parts of 4.1.1, p. 346, moves D_i to the factors
    <(0, 0, E_q), DG(psi(x))>, whose partial derivatives are
    <(0, 0, E_q) o Dpsi(x)(e_i), D^2 G(psi(x))>, with
    Dpsi(x)(e_i) = [e_i, D_i f(x), D D_i f(x)]. Hypothesis (5) and the
    identity (9) for Omega_i give the equation. The ordered partials of
    5.2.15 and the integration by parts replace the limit argument of
    pp. 555–557 for the order one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  FiniteCoordinates FieldCoordinateFunctional EuclideanInnerProduct
  EuclideanCoordinateTopology EuclideanHomInnerCharts EuclideanRankOneInner
  InnerProductUP InnerNorm InnerMetric InnerNormTopologyAdapters
  HilbertFormCompactness ProductInner ScalarInnerProduct RealNormUP
  NormMetric NormBoundedLinearTopology NormDifferentialUP
  NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityBilinear
  NormRegularityFiniteSum SymmetricForms CurrentMapDifferential MeasureUP
  MeasureIntegralUP MeasureSubsetIntegral MeasureRestriction
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  BorelRegularMeasureUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  EuclideanLebesgueDimensions EllipticL2 EllipticPairingGraphs
  EllipticSystemForms EllipticSymbolOperator EllipticTestGradient
  EllipticTestExtension EllipticFiniteTestIntegrals FrozenCoefficientRemainder
  ClassOneWeakHarmonic RegularityStatement RegularityJetPartials
  RegularityJetRecursion RegularityQ2Data RegularityOmega RegularityByParts
  RegularityLiftCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityEquationByParts.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Pc j := (@field_coordinate_functional R k j).

Local Lemma lin_comp (U1 U2 U3 : lmodType R) (f1 : U1 -> U2) (f2 : U2 -> U3) :
  linear f1 -> linear f2 -> linear (fun x => f2 (f1 x)).
Proof. by move=> h1 h2 a x y; rewrite h1 h2. Qed.

Local Lemma pairH_linear : linear (fun s : H => ((0, 0), s) : P).
Proof.
move=> a x y.
change (((0 : X * Y), a *: x + y) = (a *: (0 : X * Y) + 0, a *: x + y) :> P).
by rewrite scaler0 addr0.
Qed.

Local Lemma pairY_linear : linear (fun y : Y => ((0, y), 0) : P).
Proof.
move=> a x y.
change (((0 : X), a *: x + y, (0 : H)) =
  ((a *: (0 : X) + 0, a *: x + y), a *: (0 : H) + 0) :> P).
by rewrite !scaler0 !addr0.
Qed.

Local Lemma pair_split (y : Y) (s : H) :
  ((0, y), s) = ((0, y), 0) + ((0, 0), s) :> P.
Proof.
change (((0 : X), y, s) = (((0 : X) + 0, y + 0), 0 + s) :> P).
by rewrite !addr0 add0r.
Qed.

Local Lemma pair_split_first (v : X) (y : Y) (s : H) :
  ((v, y), s) = ((v, y), 0) + ((0, 0), s) :> P.
Proof.
change ((v, y, s) = ((v + 0, y + 0), 0 + s) :> P).
by rewrite !addr0 add0r.
Qed.

Local Lemma pair_split_second (v : X) (y : Y) :
  ((v, y), 0) = ((v, 0), 0) + ((0, y), 0) :> P.
Proof.
change ((v, y, (0 : H)) = ((v + 0, 0 + y), (0 : H) + 0) :> P).
by rewrite addr0 add0r addr0.
Qed.

Local Lemma pair_zero : ((0, 0), 0) = 0 :> P.
Proof. by []. Qed.

Variables (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
  (delta : R) (A : X -> S_m H R^o 2).
Hypothesis hyp : federer_5_2_15_hypotheses q V G U f delta A.
Hypothesis hf2 : norm_class GX GY U f 2.
Local Notation psi := (regularity_lift U f).
Local Notation Ds := (regularity_partial hY U f).
Local Notation Dt := (regularity_partial hY setT).

Local Lemma first_expand (z : P) (s : H) :
  regularity_first V G ((0, 0), s) z =
    \sum_(r : I) s (e r.1) r.2 * regularity_first V G ((0, 0), E r) z.
Proof.
have hl := lin_comp pairH_linear (regularity_first_linear V G z).
rewrite [in LHS](regularity_hom_expansion s) (linear_fun_sum hl).
apply: eq_bigr=> r _; rewrite (linZ hl).
by rewrite elliptic_rank_one_pairing.
Qed.

Local Lemma second_expand (z w : P) (s : H) :
  regularity_second V G ((0, 0), s) w z =
    \sum_(r : I) s (e r.1) r.2 * regularity_second V G ((0, 0), E r) w z.
Proof.
have hl := lin_comp pairH_linear ((regularity_second_bilinear V G z).1 w).
rewrite [in LHS](regularity_hom_expansion s) (linear_fun_sum hl).
apply: eq_bigr=> r _; rewrite (linZ hl).
by rewrite elliptic_rank_one_pairing.
Qed.

Local Lemma second_expand_slot (z w : P) (v : X) (y : Y) :
  regularity_second V G w ((v, y), 0) z =
    regularity_second V G w ((v, 0), 0) z +
    \sum_(j < k) y j * regularity_second V G w ((0, ey j), 0) z.
Proof.
have hl2 := (regularity_second_bilinear V G z).2 w.
have hl := lin_comp pairY_linear hl2.
rewrite pair_split_second (linD hl2); congr (_ + _).
rewrite -[in LHS](euclidean_coordinate_expansion y) (linear_fun_sum hl).
by apply: eq_bigr=> j _; rewrite (linZ hl).
Qed.

(** Source for [regularity_omega_equation_first]: Federer 5.2.15(8),
    p. 554, for s = (i), with (4), (5) and (9), by the integration by
    parts of 4.1.1, p. 346. *)
Theorem regularity_omega_equation_first (i : 'I_m) (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  exists a : R,
    is_elliptic_energy U A (D U (Ds [:: i])) (D U theta) a /\
    elliptic_l2_pairing (measure_restrict mu [set x : T | U x]) Q
      (Ht (regularity_omega V G U f A [:: i])) (Ht (D U theta)) a%:E.
Proof.
move=> hT.
have [hq [_ [hG [hUo [_ [_ [_ [_ [hV [h4 [h5 _]]]]]]]]]]] := hyp.
have hG2 : norm_class GP GS V G 2.
  exact: norm_class_lower (leqW hq : (2 <= q.+1)%N) hG.
have hU y : U y -> norm_domain_interior NX U y.
  move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
  by move: hUo; rewrite openE=> hUo; exact: hUo y hy.
have hTall := (elliptic_test_whole_extension hT).1.
have [_ [K [hK [hKU hOff]]]] := hT.
pose Th x := D setT theta x.
have hThK x : ~ K x -> Th x = 0.
  by move=> hx; apply: (elliptic_test_gradient_support hK hOff); exact: hx.
have hThU x : U x -> Th x = D U theta x :=
  (elliptic_test_restricted_gradient hT).1 x.
have hThNU x : ~ U x -> Th x = 0 := (elliptic_test_restricted_gradient hT).2 x.
have hNK x : ~ U x -> ~ K x by move=> hx hk; exact: hx (hKU x hk).
have hDtc l j : norm_class GX GY setT (Dt theta [:: l]) j.
  exact: regularity_class_partial l (hTall j.+1).
have hDtE l x : Dt theta [:: l] x = Th x (e l).
  exact: regularity_partial_first_euclidean l (leqnn 1) (hTall 1%N) Logic.I.
pose vt := Dt theta [:: i].
have hvtK x : ~ K x -> vt x = 0.
  by move=> hx; rewrite /vt hDtE hThK // hom_zeroE.
have hvT : is_elliptic_system_test U vt.
  split; last by exists K.
  move=> j; exact: (norm_class_open_restriction (fun _ _ => Logic.I) hU
    (hDtc i j)).
have hvU x : U x -> D U vt x = D setT vt x.
  by move=> hx; rewrite (elliptic_test_restricted_gradient hvT).1.
have hvNU x : ~ U x -> D setT vt x = 0 :=
  (elliptic_test_restricted_gradient hvT).2 x.
pose F1 x := regularity_first V G ((0, vt x), 0) (psi x).
pose F2 x := regularity_first V G ((0, 0), D setT vt x) (psi x).
pose F3 x := regularity_second V G ((0, 0), Th x) ((e i, Ds [:: i] x), 0)
  (psi x).
pose F4 x := elliptic_form_value (A x) (D U (Ds [:: i]) x) (Th x).
have hfl z := regularity_first_linear V G z.
have hsl z := regularity_second_bilinear V G z.
(* Hypothesis (4) for the test D_i theta. *)
have hW : is_measure_integral mu
    (real_total_integrand (fun x => F1 x + F2 x)) 0%:E.
  have hon x : [set x : T | U x] x -> F1 x + F2 x =
      regularity_first V G ((0, vt x), D U vt x) (psi x).
    move=> hx; rewrite /F1 /F2 (hvU x hx) [in RHS]pair_split.
    by rewrite (linD (hfl (psi x))).
  have hoff x : ~ [set x : T | U x] x -> F1 x + F2 x = 0.
    move=> hx; rewrite /F1 /F2 hvNU // (hvtK x (hNK x hx)) //.
    by rewrite pair_zero (lin0 (hfl (psi x))) addr0.
  exact: (@real_subset_integral_total R T mu _ _ _ _ hon hoff).1 (h4 vt hvT).
(* The integrations by parts. *)
pose phi (r : I) x := Pc r.2 (Dt theta [:: r.1] x).
pose Dv (r : I) x := D setT vt x (e r.1) r.2.
pose beta (r : I) x := regularity_first V G ((0, 0), E r) (psi x).
pose psi1 x := ((e i, Ds [:: i] x), D U (Ds [:: i]) x) : P.
pose gam (r : I) x := regularity_second V G ((0, 0), E r) (psi1 x) (psi x).
have hphiE r x : phi r x = Th x (e r.1) r.2 by rewrite /phi hDtE.
have hphiK r x : ~ K x -> phi r x = 0.
  by move=> hx; rewrite hphiE hThK // hom_zeroE ffunE.
have hIBP r : exists a : R,
    is_measure_integral mu
      (real_total_integrand (fun x => beta r x * Dv r x)) a%:E /\
    is_measure_integral mu
      (real_total_integrand (fun x => gam r x * phi r x)) (- a)%:E.
  have [Lb [hLb hLbv]] := regularity_first_lift_field hU hV ((0, 0), E r)
    hG2 hf2.
  have hphi1 : norm_class GX GS setT (phi r) 1.
    exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS setT
      (Dt theta [:: r.1]) (Pc r.2) 1 (elliptic_coordinate_bounded R r.2)
      (hDtc r.1 1%N)).
  have [Lp hLp] := (norm_class_firstP _ _ _ _).1 hphi1.
  have hLpv x : Lp x (e i) = Dv r x.
    have hM := current_map_differential_actual (hDtc r.1) (x := x) Logic.I.
    have hPM := norm_differential_postcompose GX hM
      (elliptic_coordinate_bounded R r.2).
    rewrite (norm_differential_unique GX GS
      (@norm_class_one_differential _ _ _ _ _ _ _ _ hLp x Logic.I) hPM).
    rewrite hom_compE /Dv /=; congr (_ _ r.2).
    rewrite -(regularity_partial_first_euclidean i (leqnn 1) (hDtc r.1 1%N)
      (Logic.I : setT x)).
    rewrite -(@regularity_partial_cons R m Y _ hY setT theta [:: r.1] i x
      (hTall 2%N) Logic.I).
    rewrite (@regularity_partial_perm R m Y _ hY setT theta 2 [:: i; r.1]
      [:: r.1; i] x (leqnn 2) (hTall 2%N) Logic.I
      (permEl (perm_catC [:: i] [:: r.1]))).
    rewrite (@regularity_partial_cons R m Y _ hY setT theta [:: i] r.1 x
      (hTall 2%N) Logic.I).
    exact: (regularity_partial_first_euclidean r.1 (leqnn 1) (hDtc i 1%N)
      (Logic.I : setT x)).
  have [a [ha1 ha2]] := regularity_by_parts hU hK hKU i hLb hLp (hphiK r).
  exists a; split.
    suff <- : (fun x => beta r x * Lp x (e i)) =
      (fun x => beta r x * Dv r x) by [].
    by apply: funext=> x; rewrite hLpv.
  suff <- : (fun x => Lb x (e i) * phi r x) = (fun x => gam r x * phi r x)
    by [].
  apply: funext=> x; have [hx|hx] := pselect (U x).
    by rewrite hLbv.
  by rewrite (hphiK _ x (hNK x hx)) // !mulr0.
have [a ha] := choice hIBP.
have hS2 : is_measure_integral mu (real_total_integrand F2)
    (\sum_r a r)%:E.
  have h := elliptic_finite_test_integrals_sum hm
    (f := fun r x => beta r x * Dv r x) (fun r => (ha r).1).
  suff <- : (fun x => \sum_r beta r x * Dv r x) = F2 by [].
  apply: funext=> x; rewrite /F2 first_expand.
  by apply: eq_bigr=> r _; rewrite mulrC.
have hS34 : is_measure_integral mu
    (real_total_integrand (fun x => F3 x + F4 x)) (- \sum_r a r)%:E.
  have h := elliptic_finite_test_integrals_sum hm
    (f := fun r x => gam r x * phi r x) (fun r => (ha r).2).
  rewrite sumrN in h.
  suff <- : (fun x => \sum_r gam r x * phi r x) = (fun x => F3 x + F4 x)
    by [].
  apply: funext=> x; have [hx|hx] := pselect (U x); last first.
    rewrite big1; last first.
      by move=> r _; rewrite (hphiK _ x (hNK x hx)) // mulr0.
    rewrite /F3 /F4 hThNU // pair_zero.
    rewrite (lin0 ((hsl (psi x)).1 _)).
    by rewrite (bil0r (elliptic_form_symmetric_bilinear (A x)).1) addr0.
  have -> : \sum_r gam r x * phi r x =
      regularity_second V G ((0, 0), Th x) (psi1 x) (psi x).
    rewrite second_expand; apply: eq_bigr=> r _.
    by rewrite mulrC hphiE.
  rewrite /psi1 (pair_split_first (e i) (Ds [:: i] x)).
  rewrite (linD ((hsl (psi x)).2 _)) -h5 //; congr (_ + _).
  exact: (elliptic_form_symmetric_bilinear (A x)).2.
(* The integrability of F3. *)
pose b3 (r : I) x := regularity_second V G ((0, 0), E r)
  ((e i, Ds [:: i] x), 0) (psi x).
have hDs1 : norm_class GX GY U (Ds [:: i]) 1.
  exact: regularity_class_partial i hf2.
have hb3 r : norm_class_zero NX NS U (b3 r).
  have hc0 w1 w2 : norm_class GX GS U
      (fun x => (regularity_second V G w1 w2 (psi x) : R^o)) 0.
    exact/norm_class_zeroP/regularity_second_lift_zero.
  have hcoord j : norm_class GX GS U (fun x => (Ds [:: i] x j : R^o)) 0.
    apply: (norm_class_lower (isT : (0 <= 1)%N)).
    exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U
      (Ds [:: i]) (Pc j) 1 (elliptic_coordinate_bounded R j) hDs1).
  have hsum := norm_class_add (hc0 ((0, 0), E r) ((e i, 0), 0))
    (norm_class_finite_sum hU (fun j => norm_class_scalar_product (hcoord j)
      (hc0 ((0, 0), E r) ((0, ey j), 0)))).
  apply: (norm_class_zeroP GX GS _ _).1.
  apply: (norm_class_domain_agreement _ hsum)=> x _.
  by rewrite /b3 (second_expand_slot (psi x) _ (e i) (Ds [:: i] x)).
have hphi0 r : norm_class_zero NX NS setT (phi r).
  apply: (norm_class_zeroP GX GS _ _).1.
  apply: (norm_class_lower (isT : (0 <= 1)%N)).
  exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS setT
    (Dt theta [:: r.1]) (Pc r.2) 1 (elliptic_coordinate_bounded R r.2)
    (hDtc r.1 1%N)).
have [a3 ha3] := regularity_product_sum_integral hU hK hKU hb3 hphi0 hphiK.
have hS3 : is_measure_integral mu (real_total_integrand F3) a3%:E.
  suff <- : (fun x => \sum_r b3 r x * phi r x) = F3 by [].
  apply: funext=> x; rewrite /F3 second_expand.
  by apply: eq_bigr=> r _; rewrite mulrC hphiE.
(* The combination of the integrals. *)
have hS4 := real_total_integral_subtract hm hS34 hS3.
have hS1 := real_total_integral_subtract hm hW hS2.
have hE4 : (fun x => F3 x + F4 x - F3 x) = F4.
  by apply: funext=> x; rewrite addrC addKr.
have hE1 : (fun x => F1 x + F2 x - F2 x) = F1.
  by apply: funext=> x; rewrite addrK.
rewrite hE4 in hS4; rewrite hE1 in hS1.
have hS13 := real_total_integral_subtract hm hS1 hS3.
rewrite sub0r in hS13.
exists (- \sum_r a r - a3); split.
  have hon x : [set x : T | U x] x -> F4 x =
      elliptic_form_value (A x) (D U (Ds [:: i]) x) (D U theta x).
    by move=> hx; rewrite /F4 hThU.
  have hoff x : ~ [set x : T | U x] x -> F4 x = 0.
    move=> hx; rewrite /F4 hThNU //.
    exact: (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
  exact: (@real_subset_integral_total R T mu _ _ _ _ hon hoff).2 hS4.
have hUm : measure_measurable mu [set x : T | U x].
  apply: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)).
  exact: (inner_norm_openP hX U).2 hUo.
apply/elliptic_total_pairing_integral_iff.
apply/(restricted_integral_zero_extension_iff hm _ _ hUm).
have hon x : [set x : T | U x] x -> F1 x - F3 x =
    Q (regularity_omega V G U f A [:: i] x) (D U theta x).
  move=> hx; rewrite -hThU // regularity_omega_first_value.
  by rewrite /F1 /F3 /vt hDtE.
have hoff x : ~ [set x : T | U x] x -> F1 x - F3 x = 0.
  move=> hx; rewrite /F1 /F3 (hvtK x (hNK x hx)) // hThNU // pair_zero.
  by rewrite (lin0 (hfl (psi x))) (lin0 ((hsl (psi x)).1 _)) subr0.
exact: (@real_subset_integral_total R T mu _ _ _ _ hon hoff).2 hS13.
Qed.
End RegularityEquationByParts.
