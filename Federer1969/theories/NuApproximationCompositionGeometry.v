(** Federer (1969), 4.2.20, p. 417, and (4.2.20)^nu,
    p. 432. The supported composition of the two
    near-identity diffeomorphisms has the stated bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormDiffeomorphismComposition EuclideanClosedSupportTube
  IntegralApproximationTheorem NuApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationCompositionGeometry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Near := (@nu_approximation_near_identity R n).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [nu_approximation_composition_geometry]:
    the map f = g_2 o g_1 in 4.2.20, p. 417, for the
    original modular supports on p. 432. *)
Lemma nu_approximation_composition_geometry (A B D : set X)
    (f f' g g' : X -> X) (d eps : R) :
  0 < d -> (1+d)^+2 <= 1+eps -> d+d <= eps -> B `<=` A ->
  D `<=` tube A d -> Near B d f f' -> Near D d g g' ->
  Near A eps (fun x => g (f x)) (fun x => f' (g' x)).
Proof.
move=> hd hLip hRadius hBA hTube hF hG.
have hOne : 0 <= 1+d by lra.
have hNX0 x : 0 <= NX x := real_seminorm_nonnegative hNX.1 x.
constructor.
- exact: norm_diffeomorphism_composition
    (nu_approximation_diffeomorphism hF) (nu_approximation_diffeomorphism hG).
- move=> x y /=.
  apply: le_trans (nu_approximation_forward_bound hG (f x) (f y)) _.
  apply: le_trans (ler_wpM2l hOne (nu_approximation_forward_bound hF x y)) _.
  rewrite mulrA -expr2.
  exact: (ler_wpM2r (hNX0 (x - y)) hLip).
- move=> x y /=.
  apply: le_trans (nu_approximation_inverse_bound hF (g' x) (g' y)) _.
  apply: le_trans (ler_wpM2l hOne (nu_approximation_inverse_bound hG x y)) _.
  rewrite mulrA -expr2.
  exact: (ler_wpM2r (hNX0 (x - y)) hLip).
- move=> x /=.
  have -> : g (f x) - x = (g (f x) - f x) + (f x - x) by rewrite addrA subrK.
  apply: le_trans (real_seminorm_triangle hNX.1 _ _) _.
  exact: le_trans (lerD (nu_approximation_displacement hG (f x))
    (nu_approximation_displacement hF x)) hRadius.
move=> x hx /=.
have hFX : f x = x.
  apply: (@nu_approximation_fixed_outside R n B d f f' hF x) => b hb.
  have hdE : d <= eps by lra.
  exact: le_trans hdE (hx b (hBA b hb)).
rewrite hFX.
apply: (@nu_approximation_fixed_outside R n D d g g' hG x) => a ha.
exact: (@integral_approximation_tube_far R n A x d d eps hRadius hx a
  (hTube a ha)).
Qed.
End NuApproximationCompositionGeometry.
