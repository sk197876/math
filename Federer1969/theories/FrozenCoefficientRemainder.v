(** Federer (1969), 5.2.14, p. 553: the remainder of the frozen
    coefficients. For a field A of symmetric two-forms, a point b and
    a field L in Hom(R^m, R^(n-m)), the field zeta with
    zeta(x) . sigma = <L(x) o sigma, A(b) - A(x)> for all sigma, its
    pointwise bound by ||A(b) - A(x)|| |L(x)|, and the bound of
    |zeta(x) - zeta(u)| by
    |L(x)| ||A(u) - A(x)|| + |L(x) - L(u)| ||A(b) - A(u)||. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerProductLaws
  InnerNorm InnerNormInequalities GrassmannAbbreviations FiniteCoordinates
  CoordinateProjection EuclideanInnerProduct EuclideanRankOneInner
  EuclideanHomInnerCharts HomInnerCoordinates EuclideanStiefelInnerSplitting
  HilbertFormCompactness RealNormUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticCoordinateEnergy EllipticEnergyComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FrozenCoefficientRemainder.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation e := (fun q : I => euclidean_rank_one_hom (ex q.1) (ey q.2)).

(** Source for [elliptic_rank_one_pairing]: Federer 1.7.9, p. 35,
    the inner product of sigma with the standard map
    [x |-> (x . e_i) e_j] is the entry of sigma at (i, j). *)
Lemma elliptic_rank_one_pairing (s : H) (q : I) : Q s (e q) = s (ex q.1) q.2.
Proof.
have hb (i j : 'I_m) : ex j i = if i == j then 1 else 0.
  by rewrite /coordinate_basis ffunE.
rewrite /euclidean_hom_inner_product.
rewrite (@hom_inner_orthonormal_sum R X Y _ _ hX
  (@euclidean_inner_productP R k) m ex (@coordinate_basisP R m) m ex
  (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)).
rewrite (bigD1 q.1) //= big1 ?addr0.
  change (euclidean_inner_product (s (ex q.1))
    (euclidean_inner_product (ex q.1) (ex q.1) *: ey q.2) = s (ex q.1) q.2).
  rewrite [euclidean_inner_product (ex q.1) _]euclidean_inner_basis.
  by rewrite hb eqxx scale1r euclidean_inner_basis.
move=> i hi.
change (euclidean_inner_product (s (ex i))
  (euclidean_inner_product (ex i) (ex q.1) *: ey q.2) = 0).
rewrite [euclidean_inner_product (ex i) _]euclidean_inner_basis.
rewrite hb eq_sym (negbTE hi) scale0r.
exact: (bil0r (inner_bilinear (@euclidean_inner_productP R k))).
Qed.

(** Source for [frozen_remainder]: the map zeta of Federer 5.2.14,
    p. 553, with zeta(x) . sigma = <L(x) o sigma, A(b) - A(x)>. *)
Definition frozen_remainder (A : X -> S_m H R^o 2) (b : X) (L : X -> H)
    (x : X) : H :=
  \sum_(q : I) elliptic_form_value (A b - A x) (L x) (e q) *: e q.

(** Source for [frozen_remainderE]: the defining identity of zeta in
    Federer 5.2.14, p. 553, by the representation of linear
    functionals through the inner product of 1.7.9, p. 35. *)
Lemma frozen_remainderE (A : X -> S_m H R^o 2) (b : X) (L : X -> H) x
    (s : H) :
  Q (frozen_remainder A b L x) s = elliptic_form_value (A b - A x) (L x) s.
Proof.
set Z := A b - A x.
have hbil := (elliptic_form_symmetric_bilinear Z).1.
rewrite (inner_symmetric hH) /frozen_remainder.
rewrite (big_morph (Q s) (bilDr (inner_bilinear hH) s)
  (bil0r (inner_bilinear hH) s)).
rewrite [in RHS](elliptic_coordinate_hom_expansion s).
rewrite (big_morph (elliptic_form_value Z (L x)) (bilDr hbil (L x))
  (bil0r hbil (L x))).
apply: eq_bigr=> q _.
rewrite (bilZr (inner_bilinear hH)) (bilZr hbil) elliptic_rank_one_pairing.
by rewrite /GRing.scale /= mulrC.
Qed.

(** Source for [elliptic_norm_from_square]: if n^2 <= K n with
    n >= 0 and K >= 0, then n <= K. *)
Lemma elliptic_norm_from_square (n K : R) :
  0 <= n -> 0 <= K -> n ^+ 2 <= K * n -> n <= K.
Proof.
move=> hn hK h.
have [->|hn0] := eqVneq n 0; first exact: hK.
have hp : 0 < n by rewrite lt_neqAle eq_sym hn0.
by rewrite -(ler_pM2r hp) -expr2.
Qed.

(** Source for [frozen_remainder_norm]: Federer 5.2.14, p. 553,
    |zeta(x)| <= ||A(b) - A(x)|| |L(x)|, by 1.10.5, p. 47. *)
Lemma frozen_remainder_norm (A : X -> S_m H R^o 2) (b : X) (L : X -> H) x
    (M : R) :
  (symmetric_operator_norm GH.1 NS (A b - A x)%R <= M%:E)%E ->
  NH (frozen_remainder A b L x) <= M * NH (L x).
Proof.
move=> hM.
set w := frozen_remainder A b L x.
have hM0 : 0 <= M.
  have h := symmetric_operator_norm_ge_zero GH.1
    (scalar_absolute_value_norm R).1 (A b - A x).
  by have := le_trans h hM; rewrite lee_fin.
apply: elliptic_norm_from_square.
- exact: inner_norm_nonnegative.
- by apply: mulr_ge0=> //; exact: inner_norm_nonnegative.
rewrite inner_norm_sqr frozen_remainderE.
apply: le_trans (ler_norm _) _.
exact: (elliptic_form_value_bound hM (L x) w).
Qed.

(** Source for [frozen_remainder_difference]: Federer 5.2.14,
    p. 553, the identity
    [zeta(x) - zeta(u)] . sigma = <L(x) o sigma, A(u) - A(x)> +
    <[L(x) - L(u)] o sigma, A(b) - A(u)> and the resulting bound. *)
Lemma frozen_remainder_difference (A : X -> S_m H R^o 2) (b : X)
    (L : X -> H) x u (M1 M2 : R) :
  (symmetric_operator_norm GH.1 NS (A u - A x)%R <= M1%:E)%E ->
  (symmetric_operator_norm GH.1 NS (A b - A u)%R <= M2%:E)%E ->
  NH (frozen_remainder A b L x - frozen_remainder A b L u) <=
    M1 * NH (L x) + M2 * NH (L x - L u).
Proof.
move=> hM1 hM2.
set w := frozen_remainder A b L x - frozen_remainder A b L u.
have hge (Z : S_m H R^o 2) (M : R) :
    (symmetric_operator_norm GH.1 NS Z <= M%:E)%E -> 0 <= M.
  move=> hM; have h := symmetric_operator_norm_ge_zero GH.1
    (scalar_absolute_value_norm R).1 Z.
  by have := le_trans h hM; rewrite lee_fin.
have hN0 := inner_norm_nonnegative hH.
apply: elliptic_norm_from_square; first exact: hN0.
  by apply: addr_ge0; apply: mulr_ge0; rewrite ?hN0 //; [exact: hge hM1|
    exact: hge hM2].
have hId : NH w ^+ 2 =
    elliptic_form_value (A u - A x) (L x) w +
    elliptic_form_value (A b - A u) (L x - L u) w.
  rewrite inner_norm_sqr {1}/w (bilBl (inner_bilinear hH)).
  rewrite !frozen_remainderE !elliptic_form_value_sub.
  have hb1 := (elliptic_form_symmetric_bilinear (A b)).1.
  have hb2 := (elliptic_form_symmetric_bilinear (A u)).1.
  rewrite (bilBl hb1) (bilBl hb2); ring.
rewrite hId mulrDl.
apply: lerD; apply: le_trans (ler_norm _) _.
- exact: (elliptic_form_value_bound hM1).
- exact: (elliptic_form_value_bound hM2).
Qed.
End FrozenCoefficientRemainder.
