(** Federer (1969), 5.2.15, pp. 555 and 558: the data of the linear
    difference-quotient step on a small ball, obtained from local Hölder
    classes. The results are supporting steps for the reduction to
    U(b, rho) on p. 555 and the inductive step on p. 558.

    - [regularity_holder_jet_zero_compact]: the class C^(0,delta) of
      5.2.15(7), p. 554, gives finite Hölder constants on compact sets.
    - [regularity_class_one_field_open_subset]: a class-one field
      restricts to open subsets, Federer 3.1.1, pp. 209–210.
    - [regularity_hom_coordinate_le],
      [regularity_bilinear_coordinate_bound],
      [regularity_form_norm_coordinate]: coordinate bounds for bilinear
      forms on Hom(R^m, R^(n-m)) with its inner product of 1.7.9, p. 35,
      and the norm of 1.10.5, p. 47.
    - [regularity_linear_partial_form]: the form D_i A(x) whose values
      are the partials D_i [y |-> <tau o sigma, A(y)>](x), Federer 3.1.11,
      p. 223, used in (10) of 5.2.15, p. 554. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness ScalarInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormRegularity
  SymmetricForms SymmetricOperatorNorm EllipticSymbolOperator
  EllipticSystemForms ClassOneWeakHarmonic HolderConstant
  HolderConstantCalculus ContinuousMultilinearSealed RegularityStatement
  RegularityJetPartials RegularityJetRecursion RegularityJetZero
  RegularityOmega RegularityLinearCalculus RegularityLinearStep
  RegularitySetup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityHolderJetData.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).
Local Notation Dp := (regularity_partial hC).

(** Source for [regularity_holder_jet_zero_compact]: Federer
    5.2.15(7), p. 554, with j = 0: the Hölder condition on D^0 h is
    that on h, so h_delta(h|K) < oo for compact K in U. *)
Lemma regularity_holder_jet_zero_compact (U : set X) (h : X -> W)
    (delta : R) :
  is_holder_jet_class hC U h 0 delta ->
  forall K : set T, compact K -> K `<=` U ->
    (holder_constant K (h : T -> TW) delta < +oo)%E.
Proof.
move=> [hh [B [hB [hLen hK]]]] K hKc hKU.
apply: le_lt_trans (hK K hKc hKU).
apply: holder_constant_compare=> c [hc hb]; split=> // x y hx hy.
rewrite inner_metric_distanceE.
rewrite -(@regularity_jet_zero_length R m W C hC U h x y hh (hKU x hx)
  (hKU y hy)).
by have := hb x y hx hy; rewrite inner_metric_distanceE hLen.
Qed.

(** Source for [regularity_holder_jet_one_partial]: Federer
    5.2.15(7), p. 554, with j = 1, and 3.1.11, p. 223: a map of the
    class C^(1,delta) is of class 1 and its partials D_i h satisfy
    Hölder conditions on the compact subsets of U. *)
Lemma regularity_holder_jet_one_partial (U : set X) (h : X -> W)
    (delta : R) :
  is_holder_jet_class hC U h 1 delta ->
  norm_class GX GW U h 1 /\
  forall (i : 'I_m) (K : set T), compact K -> K `<=` U ->
    (holder_constant K (Dp U h [:: i] : T -> TW) delta < +oo)%E.
Proof.
move=> /regularity_holder_jet_class_succ [h1 hi]; split=> // i.
exact: regularity_holder_jet_zero_compact (hi i).
Qed.
End RegularityHolderJetData.

Section RegularityClassOneFieldRestrict.
Variables (R : realType) (m : nat) (W : lmodType R) (NW : W -> R).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).

(** Source for [regularity_class_one_field_open_subset]: Federer
    3.1.1, pp. 209–210: a class-one field on A is a class-one field on
    every subset A' of A containing a neighbourhood of each of its
    points. *)
Lemma regularity_class_one_field_open_subset (A A' : set X) (f : X -> W)
    (L : X -> Hom X W) :
  is_norm_class_one_field NX NW A f L -> A' `<=` A ->
  (forall y, A' y -> norm_domain_interior NX A' y) ->
  is_norm_class_one_field NX NW A' f L.
Proof.
move=> hF hA hA'; split.
- move=> a ha; split; first exact: hA'.
  have [_ hc] := norm_class_one_zero hF (hA _ ha).
  move=> e0 he0; have [d [hd hb]] := hc e0 he0.
  by exists d; split=> // h hh; apply: hb; exact: hA.
- move=> a ha.
  apply: (norm_differential_restrict (fun y h => hA y h) (hA' a ha)).
  exact: norm_class_one_differential hF _ (hA _ ha).
- move=> a ha e0 he0.
  have [d [hd hb]] := norm_class_one_continuity hF (hA _ ha) he0.
  by exists d; split=> // h hh; apply: hb; exact: hA.
Qed.
End RegularityClassOneFieldRestrict.

Section RegularityLinearBallData.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Dsc := (regularity_partial hS).

(** Source for [regularity_hom_coordinate_le]: Federer 1.7.9, p. 35:
    each coordinate <e_i, M>_j of M in Hom(R^m, R^(n-m)) is bounded by
    the norm of M. *)
Lemma regularity_hom_coordinate_le (M : H) (r : I) :
  `|M (e r.1) r.2| <= NH M.
Proof.
have hsq : M (e r.1) r.2 ^+ 2 <= NH M ^+ 2.
  rewrite (@elliptic_hom_norm_square R m k M) (bigD1 r.1) //=.
  rewrite (bigD1 r.2) //= -addrA lerDl.
  apply: addr_ge0; first by apply: sumr_ge0=> j _; exact: sqr_ge0.
  by apply: sumr_ge0=> i _; apply: sumr_ge0=> j _; exact: sqr_ge0.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 ?inner_norm_nonnegative //.
by rewrite real_normK ?num_real.
Qed.

(** Source for [regularity_bilinear_coordinate_bound]: Federer 1.10.5,
    p. 47, with the expansion of 1.7.9, p. 35: a bilinear function F on
    Hom(R^m, R^(n-m)) satisfies
    |F(s, t)| <= (sum_(r, r') |F(E_r, E_r')|) |s| |t|. *)
Lemma regularity_bilinear_coordinate_bound (F : H -> H -> R^o) (s t : H) :
  bilinear F ->
  `|F s t| <= (\sum_(r : I) \sum_(r' : I) `|F (E r) (E r')|) * NH s * NH t.
Proof.
move=> hF.
have hrow (r : I) :
    `|F (E r) t| <= (\sum_(r' : I) `|F (E r) (E r')|) * NH t.
  rewrite (@regularity_hom_linear_expand R m k (F (E r)) t (hF.2 (E r))).
  apply: le_trans (ler_norm_sum _ _ _) _; rewrite mulr_suml.
  apply: ler_sum=> r' _; rewrite normrM mulrC.
  by apply: ler_wpM2l; [exact: normr_ge0|exact: regularity_hom_coordinate_le].
rewrite (@regularity_hom_linear_expand R m k (fun u => F u t) s (hF.1 t)).
apply: le_trans (ler_norm_sum _ _ _) _.
rewrite -mulrA mulr_suml; apply: ler_sum=> r _; rewrite normrM.
apply: le_trans (ler_pM (normr_ge0 _) (normr_ge0 _)
  (regularity_hom_coordinate_le s r) (hrow r)) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [regularity_form_norm_coordinate]: Federer 1.10.5,
    p. 47: the norm of a symmetric two-form on Hom(R^m, R^(n-m)) is at
    most the sum of the absolute values of its coordinates. *)
Lemma regularity_form_norm_coordinate (A0 : S_m H R^o 2) :
  (symmetric_operator_norm GH.1 NS A0 <=
    (\sum_(r : I) \sum_(r' : I) `|A0 [tuple E r; E r']|)%:E)%E.
Proof.
have h0 : 0 <= \sum_(r : I) \sum_(r' : I) `|A0 [tuple E r; E r']|.
  by apply: sumr_ge0=> r _; apply: sumr_ge0=> r' _; exact: normr_ge0.
have hd := @regularity_form_distance R m k A0 0 _ h0.
rewrite subr0 in hd; apply: hd=> s t.
rewrite (_ : (0 : S_m H R^o 2) [tuple s; t] = 0) // sub0r normrN.
exact: (@regularity_bilinear_coordinate_bound (fun u v => A0 [tuple u; v])
  s t (sform2_bilinear A0)).
Qed.

(** Source for [regularity_linear_partial_bilinear]: Federer 3.1.11,
    p. 223, with 1.10.1, p. 43: when the coefficient maps of A are of
    class 1, the partials D_i <tau o sigma, A(.)>(x) are bilinear in
    (tau, sigma). *)
Lemma regularity_linear_partial_bilinear (U : set X)
    (A : X -> S_m H R^o 2) (i : 'I_m) (x : X) :
  (forall tau sigma : H, norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1) -> U x ->
  bilinear (fun tau sigma : H =>
    (Dsc U (fun y => (A y [tuple tau; sigma] : R^o)) [:: i] x : R^o)).
Proof.
move=> hA hx; split=> [sigma|tau] c u w /=.
- have -> : (fun y => (A y [tuple c *: u + w; sigma] : R^o)) =
      (fun y => c *: (A y [tuple u; sigma] : R^o) + A y [tuple w; sigma]).
    apply: funext=> y.
    exact: ((sform2_bilinear (A y)).1 sigma c u w).
  exact: (@regularity_partial_combination R m R^o _ hS).
- have -> : (fun y => (A y [tuple tau; c *: u + w] : R^o)) =
      (fun y => c *: (A y [tuple tau; u] : R^o) + A y [tuple tau; w]).
    apply: funext=> y.
    exact: ((sform2_bilinear (A y)).2 tau c u w).
  exact: (@regularity_partial_combination R m R^o _ hS).
Qed.

(** Source for [regularity_linear_partial_symmetric]: Federer 1.10.1,
    p. 43: the partials D_i <tau o sigma, A(.)>(x) are symmetric in
    (tau, sigma). *)
Lemma regularity_linear_partial_symmetric (U : set X)
    (A : X -> S_m H R^o 2) (i : 'I_m) (x : X) (tau sigma : H) :
  (Dsc U (fun y => (A y [tuple tau; sigma] : R^o)) [:: i] x : R^o) =
    Dsc U (fun y => (A y [tuple sigma; tau] : R^o)) [:: i] x.
Proof.
have -> : (fun y => (A y [tuple tau; sigma] : R^o)) =
    (fun y => (A y [tuple sigma; tau] : R^o)).
  by apply: funext=> y; exact: sform2_symmetric.
by [].
Qed.

(** Source for [regularity_linear_partial_form]: the form D_i A(x) of
    Federer 5.2.15(10), p. 554: <tau o sigma, D_i A(x)> is the partial
    D_i [y |-> <tau o sigma, A(y)>](x), Federer 3.1.11, p. 223, when the
    coefficient maps are of class 1 on U and x is in U; zero otherwise. *)
Definition regularity_linear_partial_form (U : set X)
    (A : X -> S_m H R^o 2) (i : 'I_m) (x : X) : S_m H R^o 2 :=
  match pselect ((forall tau sigma : H, norm_class GX GSi U
      (fun y => (A y [tuple tau; sigma] : R^o)) 1) /\ U x) with
  | left h => @two_form_of_bilinear R H R^o _
      (regularity_linear_partial_bilinear i h.1 h.2)
      (regularity_linear_partial_symmetric U A i x)
  | right _ => 0
  end.

(** Source for [regularity_linear_partial_formE]: Federer 5.2.15(10),
    p. 554, the defining identity of D_i A(x). *)
Lemma regularity_linear_partial_formE (U : set X) (A : X -> S_m H R^o 2)
    (i : 'I_m) (x : X) (tau sigma : H) :
  (forall tau sigma : H, norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1) -> U x ->
  regularity_linear_partial_form U A i x [tuple tau; sigma] =
    Dsc U (fun y => (A y [tuple tau; sigma] : R^o)) [:: i] x.
Proof.
move=> hA hx; rewrite /regularity_linear_partial_form.
case: pselect=> [h|hn]; last by exfalso; apply: hn.
by rewrite two_form_of_bilinearE.
Qed.
End RegularityLinearBallData.
