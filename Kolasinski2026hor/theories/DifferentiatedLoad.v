(** MK2, Lemma 6.21(a), pp. 22–23. Differentiation of the loaded equation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates FieldCoordinateFunctional EuclideanInnerProduct
  EuclideanCoordinateTopology EuclideanHomInnerCharts EuclideanRankOneInner
  InnerProductUP InnerNorm InnerMetric InnerNormTopologyAdapters
  HilbertFormCompactness ProductInner ScalarInnerProduct RealNormUP
  NormMetric NormBoundedLinearTopology NormDifferentialUP
  NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityBilinear
  NormRegularityFiniteSum SymmetricForms CurrentMapDifferential MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  MeasureRestriction RealSubsetIntegralGraph SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  EuclideanLebesgueDimensions EllipticL2 EllipticPairingGraphs
  EllipticSystemForms EllipticSymbolOperator EllipticTestGradient
  EllipticTestExtension EllipticFiniteTestIntegrals FrozenCoefficientRemainder
  FrozenTestIntegrals ClassOneWeakHarmonic RegularityStatement
  RegularityJetPartials RegularityJetRecursion RegularityQ2Data
  RegularityOmega RegularityByParts RegularityEquationRestrict
  RegularityLinearCalculus RegularityLinearStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DifferentiatedLoad.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Pc j := (@field_coordinate_functional R k j).
Local Notation QY := (@euclidean_inner_product R k).

(** Source for [mk2_6_21_loaded_equation]: the equation in Lemma
    6.21(a), pp. 22–23, with both its volume and flux terms. *)
Definition mk2_6_21_loaded_equation (U : set X) (A : X -> S_m H R^o 2)
    (Om : X -> H) (g h : X -> Y) :=
  forall theta, is_elliptic_system_test U theta ->
  exists a : R,
    is_elliptic_energy U A (D U g) (D U theta) a /\
    is_measure_subset_integral mu U (real_total_integrand
      (fun x => QY (h x) (theta x) + Q (Om x) (D U theta x))) a%:E.

Local Lemma load_pairing_by_parts (U K : set X) (i : 'I_m) (th h : X -> Y) :
  (forall x, U x -> norm_domain_interior NX U x) ->
  compact [set x : T | K x] -> K `<=` U ->
  (forall j, norm_class GX GY setT th j) ->
  (forall x, ~ K x -> th x = 0) ->
  norm_class GX GY U h 1 ->
  exists a : R,
    is_measure_integral mu (real_total_integrand
      (fun x => QY (h x) (regularity_partial hY setT th [:: i] x))) a%:E /\
    is_measure_integral mu (real_total_integrand
      (fun x => QY (regularity_partial hY U h [:: i] x) (th x))) (- a)%:E.
Proof.
move=> hU hK hKU hth hOff hh.
have hPC j : norm_bounded_linear NY NS (Pc j) := elliptic_coordinate_bounded R j.
have hIBP j : exists a : R,
    is_measure_integral mu (real_total_integrand
      (fun x => h x j * regularity_partial hY setT th [:: i] x j)) a%:E /\
    is_measure_integral mu (real_total_integrand
      (fun x => regularity_partial hY U h [:: i] x j * th x j)) (- a)%:E.
  have [Lh hLh] := (norm_class_firstP _ _ _ _).1
    (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U h
      (Pc j) 1 (hPC j) hh).
  have [Lt hLt] := (norm_class_firstP _ _ _ _).1
    (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS setT th
      (Pc j) 1 (hPC j) (hth 1%N)).
  have hOffj x : ~ K x -> Pc j (th x) = 0.
    by move=> hx; rewrite hOff // /field_coordinate_functional /= ffunE.
  have [a [ha hb]] := regularity_by_parts hU hK hKU i hLh hLt hOffj.
  have hPC' : norm_bounded_linear NY (inner_norm hS) (Pc j).
    by apply/regularity_scalar_bounded; exact: hPC.
  have hPart b V L x : is_norm_class_one_field NX NS V (fun y => Pc j (b y)) L ->
      norm_class GX GY V b 1 -> V x ->
      L x (e i) = regularity_partial hY V b [:: i] x j.
    move=> hL hClass hx.
    have hLd := norm_class_one_differential hL hx.
    have hLd' : has_norm_differential NX (inner_norm hS) V
        (fun y => Pc j (b y)) x (L x).
      by apply/regularity_scalar_differential.
    rewrite -(regularity_partial_first i hLd')
      (regularity_partial_hom i hPC' hClass hx).
    by [].
  exists a; split.
    suff <- : (fun x => h x j * Lt x (e i)) =
        (fun x => h x j * regularity_partial hY setT th [:: i] x j) by exact ha.
    by apply: funext=> x; rewrite (@hPart th setT Lt x hLt (hth 1%N) Logic.I).
  suff <- : (fun x => Lh x (e i) * th x j) =
      (fun x => regularity_partial hY U h [:: i] x j * th x j) by exact hb.
  apply: funext=> x; have [hx|hx] := pselect (U x).
    by rewrite (@hPart h U Lh x hLh hh hx).
  have hKx : ~ K x by move=> hk; exact: hx (hKU x hk).
  by rewrite hOff // ffunE !mulr0.
have [a ha] := choice hIBP.
exists (\sum_j a j); split.
  exact: (elliptic_finite_test_integrals_sum hm (fun j => (ha j).1)).
rewrite -sumrN.
exact: (elliptic_finite_test_integrals_sum hm (fun j => (ha j).2)).
Qed.

Section RegularityLinearEquationStep.
Variables (U : set X) (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y)
  (i : 'I_m).
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Hypothesis hg : norm_class GX GY U g 2.
Hypothesis hA : forall tau sigma : H, norm_class GX GSi U
  (fun y => (A y [tuple tau; sigma] : R^o)) 1.
Hypothesis hOm : norm_class GX GH U Om 1.
Local Notation Dy := (regularity_partial hY U).
Local Notation Dsc := (regularity_partial hS U).
Local Notation gi := (Dy g [:: i]).
Local Notation Om' := (regularity_linear_omega_step U A Om g i).

Let hgi : norm_class GX GY U gi 1 := regularity_class_partial i hg.

Let toS (f : X -> R^o) j : norm_class GX GSi U f j -> norm_class GX GS U f j.
Proof. by move=> h; apply/regularity_scalar_class. Qed.

Let hPcS j : norm_bounded_linear NY (inner_norm hS) (Pc j).
Proof.
by apply/regularity_scalar_bounded; exact: elliptic_coordinate_bounded.
Qed.

Let c (r : I) (y : X) : R^o := Pc r.2 (Dy g [:: r.1] y).
Let c' (r : I) (y : X) : R^o := Pc r.2 (Dy gi [:: r.1] y).
Let a2 (r' r : I) (y : X) : R^o := A y [tuple E r'; E r].
Let o (r : I) (y : X) : R^o := regularity_inner_functional hH (E r) (Om y).
Let b (r : I) (y : X) : R^o := \sum_r' c r' y *: a2 r' r y - o r y.

Let DgE y : U y -> D U g y = \sum_r c r y *: E r.
Proof.
move=> hy; rewrite [LHS]regularity_hom_expansion; apply: eq_bigr=> r _.
rewrite elliptic_rank_one_pairing /c.
by rewrite (regularity_partial_first_euclidean r.1 (isT : (1 <= 2)%N) hg hy).
Qed.

Let DgiE y : U y -> D U gi y = \sum_r c' r y *: E r.
Proof.
move=> hy; rewrite [LHS]regularity_hom_expansion; apply: eq_bigr=> r _.
rewrite elliptic_rank_one_pairing /c'.
by rewrite (regularity_partial_first_euclidean r.1 (leqnn 1) hgi hy).
Qed.

Let b_on r y : U y -> b r y = A y [tuple D U g y; E r] - Q (Om y) (E r).
Proof. by move=> hy; rewrite /b DgE // regularity_form_expand_left. Qed.

Let c_class r : norm_class GX GSi U (c r) 1.
Proof.
exact: norm_class_postcompose_linear (hPcS r.2)
  (regularity_class_partial r.1 hg).
Qed.

Let o_class r : norm_class GX GSi U (o r) 1.
Proof.
exact: norm_class_postcompose_linear
  (regularity_inner_functional_bounded hH (E r)) hOm.
Qed.

Let prod_class r' r : norm_class GX GSi U (fun y => c r' y *: a2 r' r y) 1.
Proof. exact: norm_class_scalar_product (toS (c_class r')) (hA _ _). Qed.

Let b_class r : norm_class GX GSi U (b r) 1.
Proof.
exact: norm_class_subtract (norm_class_finite_sum hU (prod_class ^~ r))
  (o_class r).
Qed.

(** Source for [mk2_6_21_loaded_equation_step]: Lemma 6.21(a), pp. 22–23.
    Test with the last coordinate derivative and integrate the load
    and flux pairings by parts in that coordinate. *)
Lemma mk2_6_21_loaded_equation_step (h : X -> Y) :
  norm_class GX GY U h 1 ->
  mk2_6_21_loaded_equation U A Om g h ->
  mk2_6_21_loaded_equation U A Om' gi (Dy h [:: i]).
Proof.
move=> hh hEq th hT.
have hTall := (elliptic_test_whole_extension hT).1.
have [_ [K [hK [hKU hOff]]]] := hT.
pose Th x := D setT th x.
have hThK x : ~ K x -> Th x = 0.
  by move=> hx; apply: (elliptic_test_gradient_support hK hOff); exact: hx.
have hNK x : ~ U x -> ~ K x by move=> hx hk; exact: hx (hKU x hk).
pose Dt := regularity_partial hY (@setT X).
have hDtc l j : norm_class GX GY setT (Dt th [:: l]) j.
  exact: regularity_class_partial l (hTall j.+1).
have hDtE l x : Dt th [:: l] x = Th x (e l).
  exact: regularity_partial_first_euclidean l (leqnn 1) (hTall 1%N) Logic.I.
pose vt := Dt th [:: i].
have hvtK x : ~ K x -> vt x = 0.
  by move=> hx; rewrite /vt hDtE hThK // hom_zeroE.
have hvT : is_elliptic_system_test U vt.
  split; last by exists K.
  move=> j; exact: (norm_class_open_restriction (fun _ _ => Logic.I) hU
    (hDtc i j)).
pose Tv x := D setT vt x.
have hTvK x : ~ K x -> Tv x = 0.
  by move=> hx; apply: (elliptic_test_gradient_support hK hvtK); exact: hx.
have hform0 (B : S_m H R^o 2) L : elliptic_form_value B L 0 = 0.
  exact: (bil0r (elliptic_form_symmetric_bilinear B).1).
have hQ0 (s : H) : Q s 0 = 0 by exact: (bil0r (inner_bilinear hH)).
have [a0 [hE0 hS0]] := hEq vt hvT.
have hE1 : is_measure_integral mu (real_total_integrand
    (fun x => elliptic_form_value (A x) (D U g x) (Tv x))) a0%:E.
  exact: (elliptic_test_total_integral
    (Phi := fun x M => elliptic_form_value (A x) (D U g x) M) _ hvT
    (fun x hx => hx) hU (fun x => hform0 _ _)).1 hE0.
have hLoad1 : is_measure_integral mu
    (real_total_integrand (fun x => QY (h x) (vt x) +
      Q (Om x) (Tv x))) a0%:E.
  apply: (@real_subset_integral_total R T mu U _ _ _ _ _).1 hS0.
    by move=> x hx; rewrite (elliptic_test_open_gradient hvT hU hx).
  by move=> x hx; rewrite hvtK ?hTvK ?hQ0 ?(bil0r (inner_bilinear hY)) ?addr0 //;
    exact: hNK.
have [aL [haL hLoad2]] := load_pairing_by_parts i hU hK hKU hTall hOff hh.
have hS1 := real_total_integral_subtract hm hLoad1 haL.
have hCancel : (fun x => QY (h x) (vt x) +
    Q (Om x) (Tv x) - QY (h x) (vt x)) =
    (fun x => Q (Om x) (Tv x)).
  by apply: funext=> x; ring.
rewrite hCancel in hS1.
have hD1 := real_total_integral_subtract hm hE1 hS1.
have hValue : a0 - (a0 - aL) = aL by ring.
rewrite hValue in hD1.
pose Dv (r : I) x := Tv x (e r.1) r.2.
have hDvK r x : ~ K x -> Dv r x = 0.
  by move=> hx; rewrite /Dv hTvK // hom_zeroE ffunE.
have hD2 : is_measure_integral mu
    (real_total_integrand (fun x => \sum_r b r x * Dv r x)) aL%:E.
  suff <- : (fun x => elliptic_form_value (A x) (D U g x) (Tv x) -
      Q (Om x) (Tv x)) = (fun x => \sum_r b r x * Dv r x) by [].
  apply: funext=> x.
  have [hx|hx] := pselect (U x); last first.
    rewrite big1; last by move=> r _; rewrite hDvK ?mulr0 //; exact: hNK.
    by rewrite hTvK; [rewrite hform0 hQ0 subrr | exact: hNK].
  have hl1 : linear (fun M => (elliptic_form_value (A x) (D U g x) M : R^o)).
    exact: (elliptic_form_symmetric_bilinear (A x)).1.2.
  have hl2 : linear (fun M => (Q (Om x) M : R^o)).
    exact: (inner_bilinear hH).2.
  rewrite (regularity_hom_linear_expand _ hl1).
  rewrite (regularity_hom_linear_expand _ hl2) -sumrB.
  apply: eq_bigr=> r _; rewrite b_on // /Dv /elliptic_form_value.
  by rewrite mulrBl [_ * Tv x _ _]mulrC [Q _ _ * _]mulrC.
(* The integrations by parts. *)
pose phi (r : I) x : R^o := Pc r.2 (Dt th [:: r.1] x).
have hphiE r x : phi r x = Th x (e r.1) r.2 by rewrite /phi hDtE.
have hphiK r x : ~ K x -> phi r x = 0.
  by move=> hx; rewrite hphiE hThK // hom_zeroE ffunE.
pose db (r : I) x := A x [tuple D U gi x; E r] - Q (Om' x) (E r).
have hIBP r : exists a : R,
    is_measure_integral mu
      (real_total_integrand (fun x => b r x * Dv r x)) a%:E /\
    is_measure_integral mu
      (real_total_integrand (fun x => db r x * phi r x)) (- a)%:E.
  have [Lb hLb] := (norm_class_firstP _ _ _ _).1 (toS (b_class r)).
  have hLbv x : U x -> Lb x (e i) = db r x.
    move=> hx; rewrite /db -(regularity_linear_partial_coefficient i hU hg hA hOm r hx).
    apply/esym/regularity_partial_first; apply/regularity_scalar_differential.
    have hd := norm_class_one_differential hLb hx.
    exact hd.
  have hphi1 : norm_class GX GS setT (phi r) 1.
    exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS setT
      (Dt th [:: r.1]) (Pc r.2) 1 (elliptic_coordinate_bounded R r.2)
      (hDtc r.1 1%N)).
  have [Lp hLp] := (norm_class_firstP _ _ _ _).1 hphi1.
  have hLpv x : Lp x (e i) = Dv r x.
    have hM := current_map_differential_actual (hDtc r.1) (x := x) Logic.I.
    have hPM := norm_differential_postcompose GX hM
      (elliptic_coordinate_bounded R r.2).
    rewrite (norm_differential_unique GX GS
      (@norm_class_one_differential _ _ _ _ _ _ _ _ hLp x Logic.I) hPM).
    rewrite hom_compE /Dv /Tv /=; congr (_ _ r.2).
    rewrite -(regularity_partial_first_euclidean i (leqnn 1) (hDtc r.1 1%N)
      (Logic.I : setT x)).
    rewrite -(@regularity_partial_cons R m Y _ hY setT th [:: r.1] i x
      (hTall 2%N) Logic.I).
    rewrite (@regularity_partial_perm R m Y _ hY setT th 2 [:: i; r.1]
      [:: r.1; i] x (leqnn 2) (hTall 2%N) Logic.I
      (permEl (perm_catC [:: i] [:: r.1]))).
    rewrite (@regularity_partial_cons R m Y _ hY setT th [:: i] r.1 x
      (hTall 2%N) Logic.I).
    exact: (regularity_partial_first_euclidean r.1 (leqnn 1) (hDtc i 1%N)
      (Logic.I : setT x)).
  have [a [ha1 ha2]] := regularity_by_parts hU hK hKU i hLb hLp (hphiK r).
  exists a; split.
    suff <- : (fun x => b r x * Lp x (e i)) = (fun x => b r x * Dv r x)
      by [].
    by apply: funext=> x; rewrite hLpv.
  suff <- : (fun x => Lb x (e i) * phi r x) = (fun x => db r x * phi r x)
    by [].
  apply: funext=> x; have [hx|hx] := pselect (U x).
    by rewrite hLbv.
  by rewrite (hphiK _ x (hNK x hx)) // !mulr0.
have [a ha] := choice hIBP.
have hsum1 := elliptic_finite_test_integrals_sum hm
  (f := fun r x => b r x * Dv r x) (fun r => (ha r).1).
have hz : \sum_r a r = aL := EFin_inj (measure_integral_unique hsum1 hD2).
have hsum2 := elliptic_finite_test_integrals_sum hm
  (f := fun r x => db r x * phi r x) (fun r => (ha r).2).
rewrite sumrN hz in hsum2.
(* The integrability of the energy. *)
pose pe (r : I) x : R^o := A x [tuple D U gi x; E r].
have hpe r : norm_class_zero NX NS U (pe r).
  have hc' r' : norm_class GX GS U (c' r') 0.
    exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U
      (Dy gi [:: r'.1]) (Pc r'.2) 0 (elliptic_coordinate_bounded R r'.2)
      (regularity_class_partial r'.1 hgi)).
  have ha2 r' : norm_class GX GS U (a2 r' r) 0.
    exact: toS (norm_class_lower (isT : (0 <= 1)%N) (hA _ _)).
  have hsum := norm_class_finite_sum hU
    (fun r' => norm_class_scalar_product (hc' r') (ha2 r')).
  apply: (norm_class_zeroP GX GS _ _).1.
  apply: (norm_class_domain_agreement _ hsum)=> x hx.
  by rewrite /pe DgiE // regularity_form_expand_left.
have hphi0 r : norm_class_zero NX NS setT (phi r).
  apply: (norm_class_zeroP GX GS _ _).1.
  apply: (norm_class_lower (isT : (0 <= 1)%N)).
  exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS setT
    (Dt th [:: r.1]) (Pc r.2) 1 (elliptic_coordinate_bounded R r.2)
    (hDtc r.1 1%N)).
have [aE haE] := regularity_product_sum_integral hU hK hKU hpe hphi0 hphiK.
have hS2 := real_total_integral_subtract hm haE hsum2.
have hl1 x : linear (fun M => (elliptic_form_value (A x) (D U gi x) M : R^o)).
  exact: (elliptic_form_symmetric_bilinear (A x)).1.2.
have hl2 x : linear (fun M => (Q (Om' x) M : R^o)).
  exact: (inner_bilinear hH).2.
have hEn : (fun x => \sum_r pe r x * phi r x) =
    (fun x => elliptic_form_value (A x) (D U gi x) (Th x)).
  apply: funext=> x; rewrite (regularity_hom_linear_expand _ (hl1 x)).
  by apply: eq_bigr=> r _; rewrite hphiE mulrC.
have hSo : (fun x => \sum_r pe r x * phi r x - \sum_r db r x * phi r x) =
    (fun x => Q (Om' x) (Th x)).
  apply: funext=> x; rewrite (regularity_hom_linear_expand _ (hl2 x)) -sumrB.
  apply: eq_bigr=> r _; rewrite -mulrBl hphiE /db mulrC.
  by congr (_ * _); rewrite opprB addrC subrK.
rewrite hEn in haE; rewrite hSo in hS2.
exists aE; split.
  exact: (elliptic_test_total_integral
    (Phi := fun x M => elliptic_form_value (A x) (D U gi x) M) _ hT
    (fun x hx => hx) hU (fun x => hform0 _ _)).2 haE.
have hRight := real_total_integral_add hm hLoad2 hS2.
have hRightValue : - aL + (aE - - aL) = aE.
  by ring.
rewrite hRightValue in hRight.
apply: (@real_subset_integral_total R T mu U _ _ _ _ _).2 hRight.
  by move=> x hx; rewrite (elliptic_test_open_gradient hT hU hx).
by move=> x hx; rewrite hOff ?hThK ?hQ0 ?(bil0r (inner_bilinear hY)) ?addr0 //;
  exact: hNK.
Qed.
End RegularityLinearEquationStep.
End DifferentiatedLoad.
