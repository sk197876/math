(** MK2, §6, pp. 17–18. Strong ellipticity for the linear and
    nonlinear systems, the Hilbert coefficient of the Laplacian,
    and the stability assertions in Remark 6.9. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP SymmetricForms SymmetricOperatorNorm
  InnerProductUP InnerProductLaws ScalarInnerProduct NormDifferentialUP
  NormOpenDomainLaws RegularityLinearCalculus
  EuclideanRankOneInner EuclideanLebesgueDimensions MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic EllipticSystemForms EllipticInnerTwoForm
  EllipticRankOneBounds EllipticLegendreSufficiency
  WhitneyPolynomialDifferenceBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Ellipticity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation E := (S_m H R^o 2).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation N := (symmetric_operator_norm (inner_norm_real_norm hH).1 NR).

(** Source for [mk2_6_7_strongly_elliptic]: Definition 6.7, p. 17.
    The whole-space test inequality is Federer 5.2.3. *)
Definition mk2_6_7_strongly_elliptic (A : E) :=
  is_strongly_elliptic_form A.

(** Source for [mk2_6_8_linear_bounds]: Definition 6.8(a), p. 17.
    The ellipticity and form norm bounds hold almost everywhere
    for Lebesgue measure restricted to the domain. *)
Definition mk2_6_8_linear_bounds (U : set T) (A : X -> E) (c M : R) :=
  0 < c /\ c <= M /\
  measure_almost_everywhere (measure_restrict Leb U)
    [set x : T | is_strong_ellipticity_bound (A x) c /\ (N (A x) <= M%:E)%E].

(** Source for [mk2_6_8_nonlinear_bounds]: Definition 6.8(b),
    p. 17, expressed on the Hessian field of the integrand.
    The bounds hold at every matrix. *)
Definition mk2_6_8_nonlinear_bounds (hessian : H -> E) (c M : R) :=
  0 < c /\ c <= M /\
  forall s, is_strong_ellipticity_bound (hessian s) c /\
    (N (hessian s) <= M%:E)%E.

(** Source for [mk2_6_5_laplacian_form]: the coefficient Upsilon
    in Remark 6.5, p. 17, is the Hilbert inner product on Hom. *)
Definition mk2_6_5_laplacian_form : E :=
  proj1_sig (cid (@elliptic_inner_two_form_exists R H Q hH)).

(** Source for [mk2_6_5_laplacian_form_value]: the two-slot identity
    defining Upsilon in Remark 6.5, p. 17. *)
Lemma mk2_6_5_laplacian_form_value s t :
  elliptic_form_value mk2_6_5_laplacian_form s t = Q s t.
Proof.
exact: (proj2_sig (cid (@elliptic_inner_two_form_exists R H Q hH))).1.
Qed.

(** Source for [mk2_6_5_quadratic]: the integrand in Remark 6.5, p. 17. *)
Definition mk2_6_5_quadratic (s : H) : R^o := (1 / 2) * Q s s.

(** Source for [mk2_6_5_quadratic_gradient]: the differential
    of the integrand in Remark 6.5, p. 17. *)
Definition mk2_6_5_quadratic_gradient (s : H) : Hom H R^o :=
  regularity_inner_functional hH s.

Lemma mk2_6_5_quadratic_gradient_value s t :
  mk2_6_5_quadratic_gradient s t = Q s t.
Proof.
change (Q t s = Q s t).
exact: (inner_symmetric hH).
Qed.

(** Source for [mk2_6_5_quadratic_differential]: Remark 6.5, p. 17.
    The linear term of the quadratic integrand is the Hilbert pairing. *)
Lemma mk2_6_5_quadratic_differential (s : H) :
  has_norm_differential (inner_norm hH) NR setT mk2_6_5_quadratic s
    (mk2_6_5_quadratic_gradient s).
Proof.
constructor; first exact: norm_full_domain_interior.
  have h := regularity_inner_functional_bounded hH s.
  by move: h; rewrite /mk2_6_5_quadratic_gradient
    (funext (@scalar_inner_normE R)).
move=> eps heps; exists eps; split=> // t _ ht.
rewrite mk2_6_5_quadratic_gradient_value /mk2_6_5_quadratic.
have -> : (1 / 2) * Q (s + t) (s + t) - (1 / 2) * Q s s - Q s t =
    (1 / 2) * Q t t.
  by rewrite (inner_sum_square hH); field; rewrite ?pnatr_eq0 ?gt_eqF ?ltr0n.
rewrite -(@inner_norm_sqr _ _ _ hH) ger0_norm.
  have ht0 := inner_norm_nonnegative hH t.
  have ht' := ler_wpM2r ht0 (ltW ht).
  rewrite expr2; nra.
by rewrite mulr_ge0 ?sqr_ge0 ?divr_ge0 ?ler0n.
Qed.

(** Source for [mk2_6_9_form_perturbation]: the common estimate
    in Remark 6.9(b) and (d), pp. 17–18. A form differing from
    Upsilon by at most eps has ellipticity bound 1-eps and
    operator norm at most 1+eps. *)
Lemma mk2_6_9_form_perturbation (A : E) (eps : R) :
  0 <= eps -> eps < 1 ->
  (N (A - mk2_6_5_laplacian_form)%R <= eps%:E)%E ->
  is_strong_ellipticity_bound A (1 - eps) /\ (N A <= (1+eps)%:E)%E.
Proof.
move=> hEps hSmall hNear.
pose I := mk2_6_5_laplacian_form.
have hI : (N I <= 1%:E)%E :=
  (proj2_sig (cid (@elliptic_inner_two_form_exists R H Q hH))).2.
split.
- apply/elliptic_legendre_hadamard_equivalence; split.
    by rewrite subr_gt0.
  move=> v y.
  pose t := @euclidean_rank_one_hom R m k v y.
  have h := elliptic_form_value_bound hNear t t.
  have hDiff : elliptic_form_value (A - I) t t =
      elliptic_form_value A t t - Q t t.
    change (elliptic_form_value A t t - elliptic_form_value I t t =
      elliptic_form_value A t t - Q t t).
    by rewrite /I mk2_6_5_laplacian_form_value.
  have hLower : -(eps * inner_norm hH t * inner_norm hH t) <=
      elliptic_form_value (A - I) t t.
    by move: h; rewrite ler_norml=> /andP[].
  have eDiag : Q t t =
      (inner_norm hX v)^+2 * (inner_norm hY y)^+2.
    by rewrite -(@inner_norm_sqr _ _ _ hH) /t elliptic_rank_one_norm_squared.
  rewrite hDiff -mulrA -expr2 (@inner_norm_sqr _ _ _ hH) eDiag in hLower.
  rewrite -mulrA mulrBl mul1r; lra.
- have e : I + (A - I) = A by rewrite addrC subrK.
  have hSum := symmetric_operator_norm_add_bound
    (scalar_absolute_value_norm R).1 hI hNear.
  by move: hSum; rewrite e.
Qed.

(** Source for [mk2_6_9_linear_near_laplacian]: Remark 6.9(b),
    p. 17. The form estimate transfers to the almost-everywhere
    quantifier of Definition 6.8(a). *)
Theorem mk2_6_9_linear_near_laplacian (U : set T) (A : X -> E) (eps : R) :
  0 <= eps -> eps < 1 ->
  measure_almost_everywhere (measure_restrict Leb U)
    [set x : T | (N (A x - mk2_6_5_laplacian_form)%R <= eps%:E)%E] ->
  mk2_6_8_linear_bounds U A (1-eps) (1+eps).
Proof.
move=> he hSmall hNear; split; first by rewrite subr_gt0.
split; first by lra.
have hm := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U.
apply: (measure_almost_everywhere_mono hm _ hNear)=> x hx.
exact: mk2_6_9_form_perturbation he hSmall hx.
Qed.

(** Source for [mk2_6_9_nonlinear_near_laplacian]: Remark 6.9(d),
    p. 18. Apply the same estimate to each value of the Hessian. *)
Theorem mk2_6_9_nonlinear_near_laplacian (hessian : H -> E) (eps : R) :
  0 <= eps -> eps < 1 ->
  (forall s, (N (hessian s - mk2_6_5_laplacian_form)%R <= eps%:E)%E) ->
  mk2_6_8_nonlinear_bounds hessian (1-eps) (1+eps).
Proof.
move=> he hSmall hNear; split; first by rewrite subr_gt0.
split; first by lra.
move=> s; exact: mk2_6_9_form_perturbation he hSmall (hNear s).
Qed.

End Ellipticity.
