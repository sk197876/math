(** MK2.tex, Theorem 6.29 [thm:ho] (homog), ll. 2844–2851, and its
    proof, ll. 3052–3060, with Federer (1969), 3.1.11, pp. 218–221:
    the differentials of an integrand G which does not depend on its
    first two variables.

    - [ho_cylinder_jet]: <a, D^(p+1) G(z)> = 0 whenever the first
      argument a_0 lies in X x Y x {0}.
    - [ho_cylinder_jet_last]: the same for the last argument, by the
      symmetry of D^(p+1) G(z) (Federer 3.1.11, p. 220).
    - [ho_homog_jet_direction]: only the H component of the last
      argument matters.
    - [ho_homog_second_lipschitz]: on a convex set W on which
      ||D^3 G|| <= alpha, |<w1 o w2, D^2 G(z) - D^2 G(z')>| <=
      alpha |w1| |w2| |z_2 - z'_2|, where z_2 is the H component; this
      is the Lipschitz bound used for the coefficients A in the proof
      of thm:ho (homog), l. 3055.
    - [ho_homog_jet_lipschitz]: the same for <a, D^p G> and the bound
      alpha of ||D^(p+1) G||. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring perm.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerNormInequalities InnerMetric InnerConvex HilbertFormCompactness
  ProductInner ProductInnerPairRegularity ScalarInnerProduct RealNormUP
  NormDifferentialUP
  NormClassOneUP NormClassHigherUP NormClassHigherFields
  NormHigherDifferentialUP NormHigherDifferential
  NormHigherDifferentialFields NormHigherDifferentialSymmetry
  NormDifferentialAffineLine NormDifferentialConvexBound
  NormHigherCurveDerivativeUP NormRegularity ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearSealed
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  FiniteArgumentPermutation PartialFunctionUP
  PartialFunctionExtensionSealed RegularityStatement RegularityJetBounds
  HoOrderJet HoQualitative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoSuccessorArguments.
Variable T : Type.

(** Source for [ho_successor_arguments_last]: Federer 3.1.11, p. 219:
    the appended vector is the last argument. *)
Lemma ho_successor_arguments_last (p : nat) (a : {ffun 'I_p -> T}) (v : T) :
  multilinear_successor_arguments a v ord_max = v.
Proof.
rewrite /multilinear_successor_arguments /multilinear_arguments_cast ffunE.
have -> : cast_ord (esym (addn1 p)) ord_max = rshift p (ord0 : 'I_1).
  by apply: val_inj; rewrite /= addn0.
by rewrite multilinear_arguments_join_right ffunE.
Qed.

(** Source for [ho_successor_arguments_widen]: Federer 3.1.11,
    p. 219: the earlier arguments keep their places. *)
Lemma ho_successor_arguments_widen (p : nat) (a : {ffun 'I_p -> T}) (v : T)
    (i : 'I_p) :
  multilinear_successor_arguments a v (widen_ord (leqnSn p) i) = a i.
Proof.
rewrite /multilinear_successor_arguments /multilinear_arguments_cast ffunE.
have -> : cast_ord (esym (addn1 p)) (widen_ord (leqnSn p) i) = lshift 1 i.
  exact: val_inj.
by rewrite multilinear_arguments_join_left.
Qed.

(** Source for [ho_successor_arguments_first]: Federer 3.1.11,
    p. 219: the first argument is kept. *)
Lemma ho_successor_arguments_first (p : nat) (a : {ffun 'I_p.+1 -> T})
    (v : T) :
  multilinear_successor_arguments a v ord0 = a ord0.
Proof.
rewrite -(ho_successor_arguments_widen a v ord0); congr (_ _).
exact: val_inj.
Qed.
End HoSuccessorArguments.

Section HoHomogCylinder.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation evG :=
  (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation jet V G j := (@regularity_integrand_jet R m k V G j).
Local Notation second := (@regularity_second R m k).
Local Notation succ := multilinear_successor_arguments.

Variables (V : set P) (G : P -> R^o) (n : nat).
Hypothesis hG : norm_class GP GS V G n.
Hypothesis hcyl : forall z1 z2 : P, V z1 -> V z2 -> z1.2 = z2.2 ->
  G z1 = G z2.

(** Source for [ho_cylinder_jet]: MK2 thm:ho (homog), proof, l. 3053,
    with Federer 3.1.11, p. 219: <a, D^(p+1) G(z)> = 0 if the first
    argument a_0 has vanishing H component. *)
Lemma ho_cylinder_jet (p : nat) (a : {ffun 'I_p.+1 -> P}) (z : P) :
  (p < n)%N -> V z -> (a ord0).2 = 0 -> evG p.+1 a (jet V G p.+1 z) = 0.
Proof.
elim: p a z=> [|p ih] a z hp hz ha.
  have hG1 : norm_class GP GS V G 1 := norm_class_lower hp hG.
  have -> : a = [ffun j => tnth [tuple a ord0] j].
    by apply/ffunP=> j; rewrite ffunE (ord1 j).
  exact: (ho_cylinder_first hG1 hcyl hz ha).
move: ha; have [a' [x ->]] := multilinear_successor_arguments_surjective a.
rewrite ho_successor_arguments_first=> ha.
have [L [hL hLx]] := ho_jet_evaluation_differential hG a' hp hz.
rewrite -hLx; apply: ho_differential_vanish hL _=> t ht.
by rewrite !ih // ltnW.
Qed.

(** Source for [ho_cylinder_jet_last]: MK2 thm:ho (homog), proof,
    l. 3053, with the symmetry of D^(p+1) G(z), Federer 3.1.11,
    p. 220: <(a, v), D^(p+1) G(z)> = 0 if v has vanishing H
    component. *)
Lemma ho_cylinder_jet_last (p : nat) (a : {ffun 'I_p -> P}) (v z : P) :
  (p < n)%N -> V z -> v.2 = 0 -> evG p.+1 (succ a v) (jet V G p.+1 z) = 0.
Proof.
move=> hp hz hv.
have [hF _] := @regularity_jet_bound_fields R P R^o NP NS GP GS V G n hG.
have hsym := @norm_higher_differential_symmetric R P R^o NP NS GP GS ZG evG
  ZNG hZG V G p.+1 z (jet V G p.+1 z) (hF p.+1 hp z hz)
  (tperm ord0 ord_max) (succ a v).
rewrite -hsym; apply: ho_cylinder_jet=> //.
by rewrite ffunE tpermL ho_successor_arguments_last.
Qed.

(** Source for [ho_homog_jet_direction]: MK2 thm:ho (homog), proof,
    l. 3055: <(a, v), D^(p+1) G(z)> depends only on the H component
    of v. *)
Lemma ho_homog_jet_direction (p : nat) (a : {ffun 'I_p -> P}) (v z : P) :
  (p < n)%N -> V z ->
  evG p.+1 (succ a v) (jet V G p.+1 z) =
    evG p.+1 (succ a ((0, 0), v.2)) (jet V G p.+1 z).
Proof.
move=> hp hz.
have [L [_ hLv]] := ho_jet_evaluation_differential hG a hp hz.
rewrite -!hLv -[v in L v](subrK ((0, 0), v.2)) linearD /=.
rewrite hLv ho_cylinder_jet_last ?add0r //.
by rewrite /= subrr.
Qed.

(** Source for [ho_homog_second_lipschitz]: MK2 thm:ho (homog),
    proof, l. 3055, with Federer 2.2.7, p. 64: if ||D^3 G|| <= alpha
    on a convex set W, then <w1 o w2, D^2 G> is Lipschitz on W with
    constant alpha |w1| |w2| with respect to the H component. *)
Lemma ho_homog_second_lipschitz (W : set P) (alpha : R) (w1 w2 z z' : P) :
  (3 <= n)%N -> W `<=` V -> is_inner_convex W -> 0 <= alpha ->
  (forall y, W y -> ZNG 3%N (jet V G 3%N y) <= alpha) -> W z -> W z' ->
  `|second V G w1 w2 z - second V G w1 w2 z'| <=
    alpha * NP w1 * NP w2 * NH (z.2 - z'.2).
Proof.
move=> hn hWV hW ha hb hz hz'.
pose u := z - z'.
pose a2 := [ffun j => tnth [tuple w1; w2] j].
pose F := fun y : P => evG 2%N a2 (jet V G 2%N y).
pose phi := fun s : R^o => (F (z' + s *: u) : R^o).
pose M := alpha * NP w1 * NP w2 * NH (z.2 - z'.2).
have hM : 0 <= M by rewrite !mulr_ge0 ?inner_norm_nonnegative.
have hI : is_inner_convex [set s : R^o | 0 <= s <= 1].
  move=> x y /andP [hx0 hx1] /andP [hy0 hy1] t ht0 ht1; apply/andP.
  by rewrite /GRing.scale /=; split; nra.
have hseg s : 0 <= s <= 1 -> W (z' + s *: u).
  move=> /andP [hs0 hs1].
  have -> : z' + s *: u = (1 - s) *: z' + s *: z.
    by rewrite /u scalerBr scalerBl scale1r [s *: z - _]addrC addrA.
  exact: hW.
have hbd := @norm_differential_convex_bound R R^o R^o NS NS GS GS
  (fun s => V (z' + s *: u)) [set s : R^o | 0 <= s <= 1] phi M hI hM.
have h01 : [set s : R^o | 0 <= s <= 1] 0 by rewrite /= lexx ler01.
have h11 : [set s : R^o | 0 <= s <= 1] 1 by rewrite /= lexx ler01.
have hdiff (s : R^o) : [set s : R^o | 0 <= s <= 1] s ->
    exists L : Hom R^o R^o,
      has_norm_differential NS NS (fun s => V (z' + s *: u)) phi s L /\
      forall v : R^o, `|L v| <= M * `|v|.
  move=> hs; have hy := hseg s hs; have hyV := hWV _ hy.
  have [L [hL hLv]] := ho_jet_evaluation_differential hG a2
    (leq_trans (isT : (2 < 3)%N) hn) hyV.
  exists (hom_comp L (scalar_coefficient_linear_map u)); split.
    exact: (norm_differential_along_affine_line GP GS hL).
  move=> v; rewrite hom_compE /= linearZ /= normrM mulrC.
  apply: ler_wpM2r; first exact: normr_ge0.
  rewrite hLv ho_homog_jet_direction //.
  have hd := multilinear_operator_bound
    (continuous_multilinear_norm_laws (hZG 3%N) (jet V G 3%N
      (z' + s *: u))) (succ a2 ((0, 0), u.2)).
  apply: le_trans hd _.
  rewrite big_ord_recr /= ho_successor_arguments_last.
  rewrite big_ord_recr big_ord1 /= !ho_successor_arguments_widen !ffunE /=.
  rewrite (product_second_injection_norm hXY hH) /u /=.
  rewrite /M !mulrA.
  do 3 (apply: ler_wpM2r; first exact: inner_norm_nonnegative).
  exact: hb.
have := hbd hdiff 1 0 h11 h01.
rewrite /phi /F subr0 normr1 mulr1 scale1r scale0r addr0 /u.
by rewrite [z' + _]addrC subrK.
Qed.
(** Source for [ho_homog_jet_lipschitz]: MK2 thm:ho (homog), proof,
    l. 3060, with Federer 2.2.7, p. 64, and 3.1.11, p. 219: if
    ||D^(p+1) G|| <= alpha on a convex set W, then <a, D^p G> is
    Lipschitz on W with constant alpha |a_1| ... |a_p| with respect to
    the H component. *)
Lemma ho_homog_jet_lipschitz (W : set P) (alpha : R) (p : nat)
    (a : {ffun 'I_p -> P}) (z z' : P) :
  (p < n)%N -> W `<=` V -> is_inner_convex W -> 0 <= alpha ->
  (forall y, W y -> ZNG p.+1 (jet V G p.+1 y) <= alpha) -> W z -> W z' ->
  `|evG p a (jet V G p z) - evG p a (jet V G p z')| <=
    alpha * (\prod_(l < p) NP (a l)) * NH (z.2 - z'.2).
Proof.
move=> hn hWV hW ha hb hz hz'.
pose u := z - z'.
pose F := fun y : P => evG p a (jet V G p y).
pose phi := fun s : R^o => (F (z' + s *: u) : R^o).
pose M := alpha * (\prod_(l < p) NP (a l)) * NH (z.2 - z'.2).
have hpr : 0 <= \prod_(l < p) NP (a l).
  by apply: prodr_ge0=> l _; exact: inner_norm_nonnegative.
have hM : 0 <= M by rewrite !mulr_ge0 ?inner_norm_nonnegative.
have hI : is_inner_convex [set s : R^o | 0 <= s <= 1].
  move=> x y /andP [hx0 hx1] /andP [hy0 hy1] t ht0 ht1; apply/andP.
  by rewrite /GRing.scale /=; split; nra.
have hseg s : 0 <= s <= 1 -> W (z' + s *: u).
  move=> /andP [hs0 hs1].
  have -> : z' + s *: u = (1 - s) *: z' + s *: z.
    by rewrite /u scalerBr scalerBl scale1r [s *: z - _]addrC addrA.
  exact: hW.
have hbd := @norm_differential_convex_bound R R^o R^o NS NS GS GS
  (fun s => V (z' + s *: u)) [set s : R^o | 0 <= s <= 1] phi M hI hM.
have h01 : [set s : R^o | 0 <= s <= 1] 0 by rewrite /= lexx ler01.
have h11 : [set s : R^o | 0 <= s <= 1] 1 by rewrite /= lexx ler01.
have hdiff (s : R^o) : [set s : R^o | 0 <= s <= 1] s ->
    exists L : Hom R^o R^o,
      has_norm_differential NS NS (fun s => V (z' + s *: u)) phi s L /\
      forall v : R^o, `|L v| <= M * `|v|.
  move=> hs; have hy := hseg s hs; have hyV := hWV _ hy.
  have [L [hL hLv]] := ho_jet_evaluation_differential hG a hn hyV.
  exists (hom_comp L (scalar_coefficient_linear_map u)); split.
    exact: (norm_differential_along_affine_line GP GS hL).
  move=> v; rewrite hom_compE /= linearZ /= normrM mulrC.
  apply: ler_wpM2r; first exact: normr_ge0.
  rewrite hLv ho_homog_jet_direction //.
  have hd := multilinear_operator_bound
    (continuous_multilinear_norm_laws (hZG p.+1) (jet V G p.+1
      (z' + s *: u))) (succ a ((0, 0), u.2)).
  apply: le_trans hd _.
  rewrite big_ord_recr /= ho_successor_arguments_last.
  under eq_bigr=> l _ do rewrite ho_successor_arguments_widen.
  rewrite (product_second_injection_norm hXY hH) /u /M mulrA.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  by apply: ler_wpM2r=> //; exact: hb.
have := hbd hdiff 1 0 h11 h01.
rewrite /phi /F subr0 normr1 mulr1 scale1r scale0r addr0 /u.
by rewrite [z' + _]addrC subrK.
Qed.
End HoHomogCylinder.
