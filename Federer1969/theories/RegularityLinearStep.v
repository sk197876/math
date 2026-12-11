(** Federer (1969), 5.2.15(8) and (10), p. 554, with the proof on
    p. 558, in a general linear form; also the draft MK2, lemma
    lem:ho:pde (i), with the recursion mr:ho:Omega. Let U be open in
    R^m, A a field of bilinear forms on Hom(R^m, R^(n-m)) whose values
    y |-> <tau o sigma, A(y)> are of class 1 on U, Omega a map of class
    1 from U into Hom(R^m, R^(n-m)) and g a map of class 2 from U into
    R^(n-m) such that
      int <D theta o Dg, A> = int D theta . Omega
    for every test theta in D(U, R^(n-m)). Then, for each i, D_i g
    satisfies the same equation with Omega replaced by Omega', where
      Omega'(x) . sigma = D_i Omega(x) . sigma
                          - D_i [y |-> <Dg(x) o sigma, A(y)>](x).
    The proof tests the equation with D_i theta and integrates by
    parts in the direction e_i (4.1.1, p. 346), coordinate by
    coordinate of Hom(R^m, R^(n-m)). The maps Omega_s of 5.2.15(10) are
    the instances g = D_s f of this recursion. *)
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
  RegularityLinearCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityPartialAgree.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation Dp := (regularity_partial hC).

(** Source for [regularity_partial_agree]: Federer 3.1.1, p. 209: the
    differential on U depends only on the values on U; hence so does
    D_i, 3.1.11, p. 223. *)
Lemma regularity_partial_agree (U : set X) (f1 f2 : X -> W) (i : 'I_m) a :
  (forall x, U x -> f1 x = f2 x) -> norm_class GX GW U f1 1 -> U a ->
  Dp U f1 [:: i] a = Dp U f2 [:: i] a.
Proof.
move=> h12 hf ha.
have [M [hM hMe]] := regularity_partial_first_class (leqnn 1) hf ha.
have hM2 : has_norm_differential NX (inner_norm hC) U f2 a M.
  exact: (norm_differential_domain_agreement GX _ hM).
by rewrite hMe (regularity_partial_first i hM2).
Qed.
End RegularityPartialAgree.

Section RegularityLinearStep.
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
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.

(** Source for [regularity_linear_functional]: the right side of
    Federer 5.2.15(10), p. 554, and of MK2 mr:ho:Omega, as a function
    of sigma, for a general map g in place of D_s f:
      D_i Omega(x) . sigma - D_i [y |-> <Dg(x) o sigma, A(y)>](x). *)
Definition regularity_linear_functional (U : set X) (A : X -> S_m H R^o 2)
    (Om : X -> H) (g : X -> Y) (i : 'I_m) (x : X) (sigma : H) : R :=
  Q (regularity_partial hH U Om [:: i] x) sigma -
  regularity_partial hS U
    (fun y => (A y [tuple D U g x; sigma] : R^o)) [:: i] x.

(** Source for [regularity_linear_omega_step]: the map Omega' of
    Federer 5.2.15(10), p. 554, and MK2 mr:ho:Omega, represented
    through the inner product of 1.7.9, p. 35. *)
Definition regularity_linear_omega_step (U : set X)
    (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y) (i : 'I_m) :
    X -> H :=
  fun x => regularity_riesz (regularity_linear_functional U A Om g i x).

(** Source for [regularity_linear_omega_stepE]: Federer 5.2.15(10),
    p. 554, the defining identity of Omega'. *)
Lemma regularity_linear_omega_stepE (U : set X) (A : X -> S_m H R^o 2)
    (Om : X -> H) (g : X -> Y) (i : 'I_m) x (sigma : H) :
  (forall tau sigma', norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma'] : R^o)) 1) -> U x ->
  Q (regularity_linear_omega_step U A Om g i x) sigma =
    regularity_linear_functional U A Om g i x sigma.
Proof.
move=> hA hx; rewrite /regularity_linear_omega_step regularity_rieszE //.
move=> a s t; rewrite /regularity_linear_functional.
rewrite regularity_form_slot_linear.
rewrite (regularity_partial_combination _ _ (hA _ _) (hA _ _) hx).
rewrite (bilDr (inner_bilinear hH)) (bilZr (inner_bilinear hH)).
by rewrite /GRing.scale /=; ring.
Qed.

(** Source for [regularity_omega_rcons_linear]: Federer 5.2.15(10),
    p. 554: Omega_(s, i) is the instance g = D_s f, Omega = Omega_s of
    [regularity_linear_omega_step]. *)
Lemma regularity_omega_rcons_linear (V : set P) (G : P -> R^o) (U : set X)
    (f : X -> Y) (A : X -> S_m H R^o 2) (s : seq 'I_m) (i : 'I_m) :
  (0 < size s)%N ->
  regularity_omega V G U f A (rcons s i) =
    regularity_linear_omega_step U A (regularity_omega V G U f A s)
      (regularity_partial hY U f s) i.
Proof. by move=> hs; apply: funext=> x; rewrite regularity_omega_rcons. Qed.

(** Source for [regularity_hom_linear_expand]: Federer 1.7.9, p. 35:
    a linear functional F on Hom(R^m, R^(n-m)) satisfies
    F(M) = sum_q <e_q1, M>_q2 F(E_q). *)
Lemma regularity_hom_linear_expand (F : H -> R^o) (M : H) :
  linear F -> F M = \sum_(r : I) M (e r.1) r.2 * F (E r).
Proof.
move=> hF; rewrite [in LHS](regularity_hom_expansion M) (linear_fun_sum hF).
by apply: eq_bigr=> r _; rewrite (linZ hF) elliptic_rank_one_pairing.
Qed.

(** Source for [regularity_form_expand_left]: Federer 1.10.1,
    pp. 43–44, the linearity of a bilinear form in its first slot. *)
Lemma regularity_form_expand_left (F : S_m H R^o 2) (cc : I -> R) (w : H) :
  (F [tuple \sum_r cc r *: E r; w] : R^o) =
    \sum_r cc r *: (F [tuple E r; w] : R^o).
Proof.
have hl : linear (fun v => (elliptic_form_value F v w : R^o)).
  exact: (elliptic_form_symmetric_bilinear F).1.1 w.
change ((elliptic_form_value F (\sum_r cc r *: E r) w : R^o) =
  \sum_r cc r *: (elliptic_form_value F (E r) w : R^o)).
rewrite (linear_fun_sum hl); apply: eq_bigr=> r _.
exact: (linZ hl).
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

Let c_partial r' x : U x -> Dsc (c r') [:: i] x = c' r' x.
Proof.
move=> hx; rewrite /c (regularity_partial_hom i (hPcS r'.2)
  (regularity_class_partial r'.1 hg) hx).
rewrite /c' -(@regularity_partial_cons R m Y _ hY U g [:: r'.1] i x hg hx).
rewrite (@regularity_partial_perm R m Y _ hY U g 2 [:: i; r'.1]
  [:: r'.1; i] x (leqnn 2) hg hx (permEl (perm_catC [:: i] [:: r'.1]))).
by rewrite (@regularity_partial_cons R m Y _ hY U g [:: i] r'.1 x hg hx).
Qed.

(** Source for [regularity_linear_partial_coefficient]: Federer
    3.1.11, pp. 220–223: for x in U,
      D_i [y |-> <Dg(y) o E_r, A(y)> - Omega(y) . E_r](x)
        = <D D_i g(x) o E_r, A(x)> - Omega'(x) . E_r. *)
Lemma regularity_linear_partial_coefficient r x : U x ->
  Dsc (b r) [:: i] x = A x [tuple D U gi x; E r] - Q (Om' x) (E r).
Proof.
move=> hx.
have hb : b r = (fun y => (-1) *: o r y +
    \sum_r' c r' y *: a2 r' r y).
  by apply: funext=> y; rewrite /b scaleN1r addrC.
rewrite hb (regularity_partial_combination _ _ (o_class r)
  (norm_class_finite_sum hU (prod_class ^~ r)) hx).
rewrite (regularity_partial_sum i hU (prod_class ^~ r) hx).
have hprod r' : Dsc (fun y => c r' y *: a2 r' r y) [:: i] x =
    c' r' x *: a2 r' r x + c r' x *: Dsc (a2 r' r) [:: i] x.
  by rewrite (regularity_partial_product i (c_class r') (hA _ _) hx)
    c_partial.
rewrite (eq_bigr _ (fun r' _ => hprod r')) big_split /=.
have -> : \sum_r' c' r' x *: a2 r' r x = A x [tuple D U gi x; E r].
  by rewrite DgiE // regularity_form_expand_left.
have hfz : (fun y => (A y [tuple D U g x; E r] : R^o)) =
    (fun y => \sum_r' c r' x *: a2 r' r y).
  by apply: funext=> y; rewrite DgE // regularity_form_expand_left.
have hsc r' : norm_class GX GSi U (fun y => c r' x *: a2 r' r y) 1.
  exact: norm_class_scale (hA _ _).
have -> : \sum_r' c r' x *: Dsc (a2 r' r) [:: i] x =
    Dsc (fun y => (A y [tuple D U g x; E r] : R^o)) [:: i] x.
  rewrite hfz (regularity_partial_sum i hU hsc hx); apply: eq_bigr=> r' _.
  by rewrite (regularity_partial_scale (c r' x) i (hA _ _) hx).
rewrite (regularity_linear_omega_stepE Om g i (E r) hA hx).
rewrite /regularity_linear_functional /o.
rewrite (regularity_partial_hom i
  (regularity_inner_functional_bounded hH (E r)) hOm hx) /=.
by rewrite /GRing.scale /=; ring.
Qed.
(** Source for [regularity_linear_equation_step]: Federer 5.2.15(8),
    p. 554, the induction step of the proof on p. 558, and MK2
    lem:ho:pde (i): the equation for g with Omega gives the equation
    for D_i g with Omega', by the integration by parts of 4.1.1,
    p. 346. *)
Theorem regularity_linear_equation_step :
  regularity_weak_equation U A Om g -> regularity_weak_equation U A Om' gi.
Proof.
move=> hEq th hT.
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
have hS1 : is_measure_integral mu (real_total_integrand
    (fun x => Q (Om x) (Tv x))) a0%:E.
  exact: (elliptic_test_total_integral (Phi := fun x M => Q (Om x) M) _ hvT
    (fun x hx => hx) hU (fun x => hQ0 _)).1 hS0.
have hD1 := real_total_integral_subtract hm hE1 hS1.
rewrite subrr in hD1.
pose Dv (r : I) x := Tv x (e r.1) r.2.
have hDvK r x : ~ K x -> Dv r x = 0.
  by move=> hx; rewrite /Dv hTvK // hom_zeroE ffunE.
have hD2 : is_measure_integral mu
    (real_total_integrand (fun x => \sum_r b r x * Dv r x)) 0%:E.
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
    move=> hx; rewrite /db -regularity_linear_partial_coefficient //.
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
have hz : \sum_r a r = 0 := EFin_inj (measure_integral_unique hsum1 hD2).
have hsum2 := elliptic_finite_test_integrals_sum hm
  (f := fun r x => db r x * phi r x) (fun r => (ha r).2).
rewrite sumrN hz oppr0 in hsum2.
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
rewrite subr0 in hS2.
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
exact: (elliptic_test_total_integral (Phi := fun x M => Q (Om' x) M) _ hT
  (fun x hx => hx) hU (fun x => hQ0 _)).2 hS2.
Qed.
End RegularityLinearEquationStep.
End RegularityLinearStep.
