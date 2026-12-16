(** Kolasiński, Lemma 9.22, equation (ip:v).
    For the scalar norm of the comparison difference, the
    gradient length is bounded by the Hilbert length of the
    differential of the vector-valued difference. This lets
    the scalar interpolation bound retain its dimension constant. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts FiniteCoordinates
  Hom HomInner HomInnerCoordinates EuclideanStiefelInnerSplitting InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormedCurveDerivativeUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayNormCompositionGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation IX := (@euclidean_inner_productP R m).
Local Notation IY := (@euclidean_inner_productP R k).
Local Notation IH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm IX).
Local Notation NY := (inner_norm IY).
Local Notation NH := (inner_norm IH).
Local Notation hNX := (inner_norm_real_norm IX).
Local Notation hNY := (inner_norm_real_norm IY).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Variables (U : set X) (u : X -> Y) (x : X) (D : Hom X Y) (d : Hom X R^o).
Local Notation f := (fun a : X => NY (u a)).

Theorem mk2_9_22_gradient_length_of_norm :
  has_norm_differential NX NY U u x D -> has_norm_differential NX abs U f x d ->
  NX [ffun j : 'I_m => d (e j)] <= NH D.
Proof.
move=> diff_u diff_f.
have contraction v w : `|NY v-NY w| <= NY (v-w).
  have left := inner_norm_triangle IY (w-v) v.
  have right := inner_norm_triangle IY (v-w) w.
  rewrite subrK -[w-v]opprB inner_normN in left.
  rewrite subrK in right.
  rewrite ler_norml; apply/andP; split.
  - rewrite lerBrDl lerBlDr.
    first [exact: left | by rewrite addrC; exact: left].
  rewrite lerBlDr.
  first [exact: right | by rewrite addrC; exact: right].
have direction h : `|d h| <= NY (D h).
  apply/ler_addgt0Pr=> delta delta0.
  have half0 : 0 < delta/2 by rewrite divr_gt0 ?ltr0n.
  have [s [s0 scalar]] := norm_differential_directional_limit hNX hAbs diff_f h half0.
  have [r [r0 vector]] := norm_differential_directional_limit hNX hNY diff_u h half0.
  pose a := Num.min s r / 2.
  have a0 : 0 < a by rewrite /a divr_gt0 ?ltr0n // lt_min s0 r0.
  have small : a < Num.min s r.
    rewrite /a ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l ?ltr1n //.
    by rewrite lt_min s0 r0.
  have a_s := lt_le_trans small (ltac:(by rewrite ge_min lexx) : Num.min s r <= s).
  have a_r := lt_le_trans small (ltac:(by rewrite ge_min lexx orbT) : Num.min s r <= r).
  have good_s : 0 < `|a| < s by rewrite (gtr0_norm a0) a0 a_s.
  have good_r : 0 < `|a| < r by rewrite (gtr0_norm a0) a0 a_r.
  pose qY := a^-1 *: (u (x+a*:h)-u x).
  pose qR := a^-1 * (f (x+a*:h)-f x).
  have close_Y : NY (qY-D h) < delta/2 := vector a good_r.
  have close_R : `|qR-d h| < delta/2 := scalar a good_s.
  have quotient : `|qR| <= NY qY.
    rewrite /qR /qY normrM inner_normZ.
    exact: (@ler_wpM2l R _ (normr_ge0 _) _ _ (contraction (u (x+a*:h)) (u x))).
  have f_bound := ler_normD (qR) (d h-qR).
  rewrite [qR+(d h-qR)]addrC subrK -[d h-qR]opprB normrN in f_bound.
  have u_bound := inner_norm_triangle IY (qY-D h) (D h).
  rewrite subrK in u_bound.
  have upper := le_trans f_bound (lerD (le_trans quotient u_bound) (ltW close_R)).
  have errors := lerD (lerD (ltW close_Y) (lexx (NY (D h)))) (lexx (delta/2)).
  have sum : delta/2+NY (D h)+delta/2 = NY (D h)+delta.
    by rewrite addrAC -splitr addrC.
  by rewrite -sum; exact: le_trans upper errors.
rewrite -(@ler_pXn2r R 2%N isT _ _ (inner_norm_nonnegative IX _) (inner_norm_nonnegative IH _)).
rewrite !inner_norm_sqr /euclidean_inner_product /euclidean_hom_inner_product.
rewrite (hom_inner_orthonormal_sum _ _ (@coordinate_basisP R m) (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
apply: ler_sum=> j _.
rewrite ffunE -(inner_norm_sqr IY).
change (is_true ((d (e j))*(d (e j)) <= (NY (D (e j)))^+2)).
have power (z : R) : z*z = `|z|^+2 by rewrite -normrX (ger0_norm (sqr_ge0 _)) expr2.
rewrite power.
exact: (@lerXn2r R 2 _ _ (normr_ge0 _) (inner_norm_nonnegative IY _) (direction (e j))).
Qed.

End DecayNormCompositionGradient.
