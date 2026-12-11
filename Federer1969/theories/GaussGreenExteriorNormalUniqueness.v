(** Federer (1969), 4.5.5, p. 477, and 4.5.9(17), p. 490.
    The positive side of one unit normal and the negative side of
    a different one form a nonempty open dilation cone. It cannot
    be contained in both zero-density errors. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities
  InnerMetric Bilinear BilinearNegation AffineDilation
  EuclideanLebesgueDimensions MeasureRestriction MetricDensities
  MetricDensityZeroUnions PartialFunctionUP GaussGreenDilationConeDensity
  GaussGreenExteriorNormal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenExteriorNormalUniqueness.
Variable R : realType.
Variable n : nat.
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hInner).
Local Notation N := (inner_norm hInner).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_bilinear R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation P a u := (@gauss_green_exterior_halfspace R n a u).
Local Notation Q a u := (@gauss_green_interior_halfspace R n a u).
Local Notation exNormal := (@is_gauss_green_exterior_normal R n).

(** Source for [gauss_green_exterior_halfspace_open]: strict
    oriented halfspaces in Federer 4.5.5, p. 477, are open. *)
Lemma gauss_green_exterior_halfspace_open (a u : R_n R n) :
  N u = 1 -> open (P a u : set X).
Proof.
move=> hu; rewrite openE=> x hx.
change (is_true (0 < ip (x - a) u)) in hx.
apply: (metricType_numDomainType.nbhs_mdistP x (P a u)).2.
exists (ip (x - a) u / 2).
  change (is_true (0 < ip (x - a) u / 2)).
  by rewrite divr_gt0 // ltr0n.
move=> y; change (mdist x y < ip (x - a) u / 2 -> P a u y).
rewrite inner_metric_distanceE => hy.
have hDifference : (x - a) - (y - a) = x - y.
  by rewrite opprB addrA subrK.
have hBound := @inner_cauchy R (R_n R n) ip hInner (x-y) u.
rewrite hu mulr1 -hDifference (bilBl hB) hDifference in hBound.
have hLt := le_lt_trans (ler_norm _) (le_lt_trans hBound hy).
change (is_true (0 < ip (y - a) u)); move: hLt; clear -hx; lra.
Qed.

(** Source for [gauss_green_nested_exterior_normal_unique]: nested
    sets with an exterior normal at a have the same normal, as in
    Federer 4.5.9(17), p. 490. Equality of the sets gives the
    uniqueness of the exterior normal in 4.5.5, p. 477. *)
Theorem gauss_green_nested_exterior_normal_unique (A B : set X) a u v :
  A `<=` B -> exNormal A a u -> exNormal B a v -> u = v.
Proof.
move=> hAB [hu [_ hA]] [hv [hBv _]]; apply: contrapT => hUV.
have hSqr : 0 < N (v-u)^+2.
  apply: exprn_gt0; rewrite inner_norm_gt0 subr_eq0.
  by apply/eqP=> e; exact: hUV (esym e).
have huu : ip u u = 1 by rewrite -(@inner_norm_sqr R (R_n R n) ip hInner u) hu
  expr1n.
have hvv : ip v v = 1 by rewrite -(@inner_norm_sqr R (R_n R n) ip hInner v) hv
  expr1n.
have huv : ip v u = ip u v := inner_symmetric hInner v u.
rewrite inner_norm_sqr (bilBl hB) !(bilBr hB) huu hvv huv in hSqr.
have hLt : ip u v < 1 by clear -hSqr; lra.
pose W := P a v `&` Q a u.
have eQ : Q a u = P a (-u).
  apply/seteqP; split=> x;
    by rewrite /gauss_green_exterior_halfspace /gauss_green_interior_halfspace
      /= (bilNr hB) oppr_gt0.
have hOpen : open (W : set X).
  have hNeg : N (-u) = 1 by rewrite inner_normN.
  rewrite /W eQ; exact: (openI (@gauss_green_exterior_halfspace_open a v hv)
    (@gauss_green_exterior_halfspace_open a (-u) hNeg)).
have hPoint : W (a + (v-u)).
  rewrite /W /gauss_green_exterior_halfspace /gauss_green_interior_halfspace
    /= [a + (v-u)]addrC addrK !(bilBl hB) huu hvv huv.
  by split; [rewrite subr_gt0|rewrite subr_lt0].
have hDilation r y : 0 < r -> W y -> W (@affine_dilation R (R_n R n) a r y).
  move=> hr [hPos hNeg].
  change (is_true (0 < ip (y-a) v)) in hPos.
  change (is_true (ip (y-a) u < 0)) in hNeg.
  split; rewrite /gauss_green_exterior_halfspace /gauss_green_interior_halfspace
    /= gauss_green_dilation_difference (bilZl hB).
    by rewrite mulr_gt0.
  by rewrite pmulr_rlt0.
have hNot := gauss_green_open_cone_not_zero_density hOpen hPoint hDilation.
apply: hNot.
apply: (metric_restricted_density_zero_subset hm _
  (metric_restricted_density_zero_union hm hBv hA)).
move=> y [hyV hyU].
case: (pselect (A y)) => hyA.
- by left; split; [exact hyV|exact: hAB y hyA].
by right; split.
Qed.
End GaussGreenExteriorNormalUniqueness.
