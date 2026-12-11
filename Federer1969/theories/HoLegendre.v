(** MK2.tex, def:ho:W, l. 2174, and mr:H:cited, l. 2331 (Federer 1969,
    5.2.3, p. 534): the set W(c, M) of [ho_legendre_set].

    - [ho_legendre_set_bound]: a form in W(c, M) has the strong
      ellipticity bound c and norm at most M (Legendre–Hadamard
      sufficiency, Federer 5.2.3, p. 534).
    - [ho_legendre_set_convex]: W(c, M) is convex (MK2 thm:ho proof,
      l. 2867: the ellipticity infimum is concave and the norm convex). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm
  EllipticSystemForms EllipticLegendreSufficiency HoStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoLegendre.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation W := (@ho_legendre_set R m k).

(** Source for [ho_legendre_set_bound]: MK2 mr:H:cited, l. 2331, with
    Federer 5.2.3, p. 534: a form in W(c, M), c > 0, has the strong
    ellipticity bound c and norm at most M. *)
Lemma ho_legendre_set_bound (c M : R) (A : S_m H R^o 2) :
  0 < c -> W c M A ->
  is_strong_ellipticity_bound A c /\
  (symmetric_operator_norm GH.1 NS A <= M%:E)%E.
Proof.
move=> hc [[c' [hcc' hLH]] hM]; split; last exact: ltW.
apply/elliptic_legendre_hadamard_equivalence; split=> // v y.
apply: le_trans (hLH v y).
rewrite -!mulrA; apply: ler_wpM2r; last exact: ltW.
by rewrite !mulr_ge0 ?exprn_ge0 ?inner_norm_nonnegative.
Qed.

(** Source for [ho_legendre_set_finite]: Federer 1.10.5, p. 47: the
    norm of a form in W(c, M) is a real number less than M. *)
Lemma ho_legendre_set_finite (c M : R) (A : S_m H R^o 2) :
  W c M A -> exists n : R,
    symmetric_operator_norm GH.1 NS A = n%:E /\ 0 <= n /\ n < M.
Proof.
move=> [_ hM].
have h0 := symmetric_operator_norm_ge_zero GH.1
  (scalar_absolute_value_norm R).1 A.
move: hM h0; case: (symmetric_operator_norm GH.1 NS A)=> [n||] //=.
by rewrite !lte_fin lee_fin=> hn h0; exists n.
Qed.

(** Source for [ho_legendre_set_convex]: MK2 thm:ho proof, l. 2867:
    W(c, M) is convex. *)
Lemma ho_legendre_set_convex (c M s : R) (A1 A2 : S_m H R^o 2) :
  0 <= s <= 1 -> W c M A1 -> W c M A2 -> W c M ((1 - s) *: A1 + s *: A2).
Proof.
move=> /andP[hs0 hs1] hW1 hW2.
have [n1 [hn1 [hn10 hn1M]]] := ho_legendre_set_finite hW1.
have [n2 [hn2 [hn20 hn2M]]] := ho_legendre_set_finite hW2.
move: hW1 hW2=> [[c1 [hc1 hL1]] _] [[c2 [hc2 hL2]] _].
have hs1' : 0 <= 1 - s by rewrite subr_ge0.
split.
  exists (Num.min c1 c2); split; first by rewrite lt_min hc1 hc2.
  move=> v y.
  rewrite /elliptic_form_value sform_addE !sform_scaleE.
  have hp : 0 <= NX v ^+ 2 * NY y ^+ 2.
    by apply: mulr_ge0; exact: sqr_ge0.
  have h1 := hL1 v y; have h2 := hL2 v y.
  rewrite /elliptic_form_value in h1 h2.
  have e1 : Num.min c1 c2 * NX v ^+ 2 * NY y ^+ 2 <=
      c1 * NX v ^+ 2 * NY y ^+ 2.
    rewrite -!mulrA; apply: ler_wpM2r; last by rewrite ge_min lexx.
    by rewrite !mulr_ge0 ?exprn_ge0 ?inner_norm_nonnegative.
  have e2 : Num.min c1 c2 * NX v ^+ 2 * NY y ^+ 2 <=
      c2 * NX v ^+ 2 * NY y ^+ 2.
    rewrite -!mulrA; apply: ler_wpM2r; last by rewrite ge_min lexx orbT.
    by rewrite !mulr_ge0 ?exprn_ge0 ?inner_norm_nonnegative.
  have f1 := ler_wpM2l hs1' (le_trans e1 h1).
  have f2 := ler_wpM2l hs0 (le_trans e2 h2).
  rewrite /GRing.scale /=.
  have -> : Num.min c1 c2 * NX v ^+ 2 * NY y ^+ 2 =
      (1 - s) * (Num.min c1 c2 * NX v ^+ 2 * NY y ^+ 2) +
      s * (Num.min c1 c2 * NX v ^+ 2 * NY y ^+ 2) by ring.
  exact: lerD f1 f2.
apply: (@le_lt_trans _ _ ((1 - s) * n1 + s * n2)%:E); last first.
  rewrite lte_fin; apply: (@le_lt_trans _ _ (Num.max n1 n2)); last first.
    by rewrite gt_max hn1M hn2M.
  have -> : Num.max n1 n2 = (1 - s) * Num.max n1 n2 + s * Num.max n1 n2.
    by ring.
  by apply: lerD; apply: ler_wpM2l=> //; rewrite le_max lexx ?orbT.
apply/symmetric_operator_norm_bound=> t ht.
rewrite sform_addE !sform_scaleE.
apply: le_trans (ler_normD _ _) _.
rewrite /GRing.scale /= !normrM (ger0_norm hs0) (ger0_norm hs1').
apply: lerD; apply: ler_wpM2l=> //.
  by move: (symmetric_operator_norm_upper GH.1 NS A1 ht); rewrite hn1.
by move: (symmetric_operator_norm_upper GH.1 NS A2 ht); rewrite hn2.
Qed.
End HoLegendre.
