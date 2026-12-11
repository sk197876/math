(** Federer (1969), 5.2.9, p. 545: the computation
      K(x) = int_{S^(m-1)} phi(x . u) T(u) dH^(m-1) u
           = int_{S^(m-1)} phi(|x| w_1) T(<w, R(x)>) dH^(m-1) w
    uses the invariance of H^(m-1) on the unit sphere under the
    orthogonal map R(x). Isometric bijections preserve Hausdorff measure
    (2.10.11, p. 176), and the Banach-valued integral of 2.4.12 is
    invariant under measure-preserving injective substitutions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric OrthogonalMaps
  EuclideanRectangularAdjoint EuclideanOrthogonalAdjointInverse RealNormUP
  NormMetric HausdorffMeasure HausdorffIsometricBijection MeasureUP
  MeasurePushforward PartialFunctionUP PartialFunctionBasic
  MeasureVectorIntegralUP NormedInvariantVectorIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereRotation.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation M := (inner_metric_space ip).
Variable k : nat.
Local Notation H := (@hausdorff_measure R M k).
Local Notation hH := (@hausdorff_measure_is_measure R M k).
Local Notation S := ([set u : X | N u = 1]).

(** Source for [orthogonal_norm_preserved]: |g(x)| = |x| for an
    orthogonal map g, Federer 1.7.2, p. 28. *)
Lemma orthogonal_norm_preserved (g : Hom X X) (x : X) :
  is_orthogonal_map dot dot (hom_as_linear g) -> N (g x) = N x.
Proof.
move=> hg; apply: (inner_norm_value ip); first exact: inner_norm_nonnegative.
by rewrite (inner_norm_sqr ip) -(hg x x).
Qed.

(** Source for [orthogonal_hausdorff_pushforward]: H^k is invariant
    under an orthogonal map of R^m, Federer 2.10.11, p. 176, applied to
    the isometric bijection g and its inverse; supporting 5.2.9,
    p. 545. *)
Lemma orthogonal_hausdorff_pushforward (g : Hom X X) :
  is_orthogonal_map dot dot (hom_as_linear g) ->
  measure_pushforward (g : M -> M) H = H.
Proof.
move=> hg.
pose gs := euclidean_rectangular_adjoint g.
have hgs : is_orthogonal_map dot dot (hom_as_linear gs).
  exact: euclidean_orthogonal_adjoint_orthogonal.
have hc1 : cancel g gs := euclidean_orthogonal_adjoint_cancel hg.
have hc2 : cancel gs g := euclidean_orthogonal_adjoint_cancel_reverse hg.
apply: funext=> A.
rewrite /measure_pushforward.
have hPre : (g : M -> M) @^-1` A = (gs : M -> M) @` A.
  apply/seteqP; split=> x.
  - by move=> hx; exists (g x)=> //; rewrite hc1.
  - by move=> [y hy <-]; rewrite /preimage /= hc2.
rewrite hPre.
apply: (@hausdorff_bijective_isometry_invariance R M M gs g hc2 hc1).
move=> x y; rewrite !inner_metric_distanceE -linearB.
exact: orthogonal_norm_preserved.
Qed.

Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).

(** Source for [sphere_vector_integral_rotation]: Federer 5.2.9,
    p. 545: for an orthogonal map g,
    int_{S^(m-1)} f(u) dH^(m-1) u = int_{S^(m-1)} f(g(w)) dH^(m-1) w,
    for Banach-valued integrals in the sense of 2.4.12; the integrand
    is the total function equal to f on the sphere and 0 off it. *)
Theorem sphere_vector_integral_rotation (g : Hom X X) (f : X -> V) (y : V) :
  is_orthogonal_map dot dot (hom_as_linear g) ->
  is_measure_vector_integral H (partial_function_total (fun u : X =>
    ((if pselect (S u) then f u else 0) : Vm))) y ->
  is_measure_vector_integral H (partial_function_total (fun w : X =>
    ((if pselect (S w) then f (g w) else 0) : Vm))) y.
Proof.
move=> hg hI.
have hInj : injective (g : M -> M).
  exact: (can_inj (euclidean_orthogonal_adjoint_cancel hg)).
have hT := @normed_invariant_total_vector_integral R M V NV hNV H hH
  (g : M -> M) (fun u => if pselect (S u) then f u else 0) y hInj
  (orthogonal_hausdorff_pushforward hg) hI.
have hEq : (fun w : X => if pselect (S (g w)) then f (g w) else 0) =
    (fun w : X => if pselect (S w) then f (g w) else 0).
  apply: funext=> w.
  have hS : S (g w) = S w.
    by apply: propext; rewrite /= (orthogonal_norm_preserved w hg).
  by rewrite hS.
by rewrite -hEq.
Qed.
End SphereRotation.
