(** Allard (1972), proof of 5.2(2)(b), p. 447.
    A degree-zero angular function has zero derivative
    in the radial direction. On a radial test field
    this is the vanishing term in 4.10(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness Hom RealNormUP NormDifferentialUP NormDifferentialDirectional
  NormedCurveDerivativeUP InnerNormalization.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalAngularDerivative.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation direction := (inner_normalize IP).

Lemma allard_5_2_2_radial_direction (x : E) (t : R) : 0 < t -> direction (t *: x) = direction x.
Proof.
move=> t0; rewrite /inner_normalize inner_normZ (gtr0_norm t0) invfM scalerA.
have factor : t^-1 * (N x)^-1 * t = (N x)^-1.
  by rewrite mulrAC mulVf ?mul1r // gt_eqF.
by rewrite factor.
Qed.

Lemma allard_5_2_2_angular_differential (f : E -> R^o) (A : set E) (x : E) (Df : Hom E R^o) :
  has_norm_differential N abs A f x Df ->
  (forall c, 0 < c -> A (c *: x) -> f (c *: x) = f x) -> Df x = 0.
Proof.
move=> differential homogeneous.
have radial_limit := @norm_differential_directional_limit R E R^o N abs
  (inner_norm_real_norm IP) (@scalar_absolute_value_norm R) A f x Df differential x.
apply: (punctured_norm_limit_unique (@scalar_absolute_value_norm R) radial_limit)=> e e0.
have [r [r0 close]] := norm_differential_interior differential.
pose d := Num.min (1/2) (r/(N x+1)).
have n0 := inner_norm_nonnegative IP x.
have den0 : 0 < N x+1 by lra.
have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have quotient0 : 0 < r/(N x+1) := divr_gt0 r0 den0.
exists d; split; first by rewrite /d lt_min half0 quotient0.
move=> h /andP [_ small].
move: small; rewrite /d lt_min=> /andP [hs ht].
have hpos : 0 < 1+h.
  move: hs; rewrite ltr_norml=> /andP [hlo hhi]; lra.
have inc_small : N (h *: x) < r.
  rewrite inner_normZ; move: ht; rewrite ltr_pdivlMr // mulrDr mulr1.
  have h0 := normr_ge0 h; lra.
have at_x : f (x+h *: x) = f x.
  have sum : (1+h) *: x = x+h *: x by rewrite scalerDl scale1r.
  rewrite -sum; apply: homogeneous=> //.
  by rewrite sum; exact: close _ inc_small.
by rewrite at_x subrr scaler0 subr0 normr0.
Qed.

End ConicalAngularDerivative.
