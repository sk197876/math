(** Allard (1972), proof of 6.1, pp. 456–457. The function
    f(x) = |T^⊥(x − ỹ)| for T ∈ G(n, k) and ỹ ∈ R^n. It satisfies
    |f(x) − f(z)| ≤ |T^⊥(x − z)| ≤ |x − z|, it is continuous, and on the open
    set {x : f(x) > 0} it is of class ∞ with grad f(x) = f(x)^{-1} T^⊥(x − ỹ);
    there |S(grad f(x))| = |(S − T)(T^⊥(grad f(x)))| ≤ ‖S − T‖ for
    S ∈ G(n, k), ‖·‖ being the operator norm of Allard 2.2. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerProductUP InnerProductLaws Bilinear Hom InnerMetric InnerNorm InnerNormInequalities
  RealMetricBackground RealNormUP HilbertFormCompactness NormDifferentialUP NormDifferentialLinear
  NormDifferentialArithmetic NormDifferentialChain NormRegularity NormRegularityOperations
  NormOpenDomainLaws InnerNormDifferential InnerNormalizationSmooth DifferentialGradientUP
  EuclideanDistributionMeasureContext HomSpaceTopology EuclideanHomOperator NormMetric
  NormMetricScaleContinuity NormBoundedLinearTopology.
From Allard Require Import AllardOrthogonalProjectors AllardGrassmann AllardOrthogonalComplement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSplittingFunction.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Local Notation F := (real_norm_metric_space hN).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation operator := (@euclidean_operator_norm R n n).
Variables (T : projection_grassmann R n k) (a : E).
Local Notation hT := (projection_grassmannP T).
Local Notation Tp := (orthogonal_projector_perp (set_val T : Hom E E)).

(** Source for [allard_splitting_function]: f(x) = |T^⊥(x − ỹ)| in the
    proof of Allard 6.1, p. 456, with ỹ = [a]. Definition. *)
Definition allard_splitting_function (x : E) : R^o := N (Tp (x - a)).

(** Source for [allard_splitting_gradient]: f(x)^{-1} T^⊥(x − ỹ), the
    gradient of f where f(x) > 0, proof of 6.1, p. 456. Definition. *)
Definition allard_splitting_gradient (x : E) : E :=
  (allard_splitting_function x)^-1 *: Tp (x - a).

Local Notation f := allard_splitting_function.
Local Notation g := allard_splitting_gradient.

(** Source for [allard_perp_norm_le]: |T^⊥(v)| ≤ |v|, Allard 2.3,
    p. 422. Supporting lemma. *)
Lemma allard_perp_norm_le (v : E) : N (Tp v) <= N v.
Proof.
have sq : N (Tp v) ^+ 2 = B (Tp v) v.
  rewrite (inner_norm_sqr P) (orthogonal_projector_perp_symmetric hT v (Tp v)).
  by rewrite (orthogonal_projector_perp_idempotent hT) -(orthogonal_projector_perp_symmetric hT).
have cauchy := inner_cauchy_upper P (Tp v) v.
have [zero|pos] := eqVneq (N (Tp v)) 0; first by rewrite zero inner_norm_nonnegative.
have pos' : 0 < N (Tp v) by rewrite lt_neqAle eq_sym pos inner_norm_nonnegative.
rewrite -(ler_pM2l pos') -expr2 sq; exact: cauchy.
Qed.

(** Source for [allard_splitting_lipschitz]: |f(x) − f(z)| ≤ |T^⊥(x − z)|
    ≤ |x − z|, proof of 6.1, p. 456. Supporting lemma. *)
Lemma allard_splitting_lipschitz (x z : E) :
  `|f x - f z| <= N (Tp (x - z)) /\ N (Tp (x - z)) <= N (x - z).
Proof.
split; last exact: allard_perp_norm_le.
have diff : Tp (x - a) = Tp (z - a) + Tp (x - z).
  by rewrite -linearD /= [z - a + _]addrC addrA subrK.
rewrite /f /allard_splitting_function diff.
set u := Tp (z - a); set w := Tp (x - z).
rewrite ler_norml; apply/andP; split.
- have tri := inner_norm_triangle P (u + w) (- w).
  rewrite addrK (inner_normN P) in tri.
  by lra.
- by have := inner_norm_triangle P u w; lra.
Qed.

(** Source for [allard_splitting_continuous]: f is continuous, proof of
    6.1, p. 456. Supporting lemma. *)
Lemma allard_splitting_continuous : continuous (f : X -> S).
Proof.
apply: (@metric_fixed_lipschitz_continuous R X S f 1 ler01)=> x z.
rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
have [lip1 lip2] := allard_splitting_lipschitz x z.
exact: le_trans lip1 lip2.
Qed.

(** Source for [allard_splitting_positive_open]: {x : f(x) > 0} is open,
    proof of 6.1, p. 456. Supporting lemma. *)
Lemma allard_splitting_positive_open : open [set x : X | 0 < f x].
Proof.
have -> : [set x : X | 0 < f x] = (f : X -> S) @^-1` [set t : S | 0 < (t : R)].
  by [].
apply: (continuousP (f : X -> S)).1 allard_splitting_continuous _ _.
exact: open_gt.
Qed.

Local Notation O := [set x : X | 0 < f x].

(** Source for [allard_splitting_open_interior]: an open subset of R^n is
    an interior domain at each of its points, Federer 3.1.1. Supporting
    lemma. *)
Lemma allard_splitting_open_interior (A : set X) x : open A -> A x -> norm_domain_interior N A x.
Proof.
move=> open_A hx.
have norm_to_inner := @euclidean_distribution_norm_to_inner R n.
have open_F : @open F A :=
  (continuousP (fun x : F => (x : X))).1 norm_to_inner A open_A.
apply: (proj2 (@norm_domain_interior_neighbourhood R E N hN A x)).
exact: open_nbhs_nbhs (conj open_F hx).
Qed.

(** Source for [allard_perp_bounded]: T^⊥ is a bounded linear map.
    Supporting lemma. *)
Lemma allard_perp_bounded : norm_bounded_linear N N Tp.
Proof. by exists 1; split=> // h; rewrite mul1r; exact: allard_perp_norm_le. Qed.

(** Source for [allard_splitting_affineE]: x ↦ T^⊥(x − ỹ) is affine.
    Supporting lemma. *)
Lemma allard_splitting_affineE : (fun x : E => Tp (x - a)) = (fun x => Tp x + - Tp a).
Proof. by apply: funext=> x; rewrite linearB. Qed.

(** Source for [allard_splitting_smooth]: f is of class ∞ on every open
    subset A of {x : f(x) > 0}, proof of 6.1, p. 456; Federer 3.1.11 and
    the smoothness of the norm off 0. Supporting lemma. *)
Lemma allard_splitting_smooth (A : set X) :
  open A -> A `<=` O -> norm_class_all_orders hN hS A f.
Proof.
move=> open_A A_O m.
have interior x : A x -> norm_domain_interior N A x.
  exact: allard_splitting_open_interior.
have affine : norm_class hN hN A (fun x : E => Tp (x - a)) m.
  rewrite allard_splitting_affineE.
  apply: norm_class_add.
  - exact: norm_class_linear interior allard_perp_bounded.
  - exact: norm_class_constant interior.
have nonzero x : A x -> Tp (x - a) != 0.
  by move=> hx; rewrite -(inner_norm_gt0 P); exact: A_O.
exact: (@inner_norm_nonzero_norm_class R E E N hN B P A (fun x => Tp (x - a)) m affine
  nonzero).
Qed.

(** Source for [allard_splitting_differential]: Df(x) = ⟨T^⊥(·), grad |·|⟩,
    the differential of f at x with f(x) > 0. Definition. *)
Definition allard_splitting_differential (x : E) : Hom E R^o :=
  hom_comp (inner_norm_gradient P (Tp (x - a))) Tp.

(** Source for [allard_splitting_has_differential]: f has the differential
    [allard_splitting_differential] on open subsets of {x : f(x) > 0}, Federer 3.1.1 and
    3.2.13. Supporting lemma. *)
Lemma allard_splitting_has_differential (A : set X) x :
  open A -> A `<=` O -> A x -> has_norm_differential N abs A f x (allard_splitting_differential x).
Proof.
move=> open_A A_O hx.
have interior := allard_splitting_open_interior open_A hx.
have lin := norm_differential_linear hN hN interior allard_perp_bounded.
have const := @norm_differential_constant R E E N N hN hN A x (- Tp a) interior.
have affine := norm_differential_add hN lin const.
rewrite addr0 -allard_splitting_affineE in affine.
have u0 : Tp (x - a) != 0 by rewrite -(inner_norm_gt0 P); exact: A_O.
have outer := inner_norm_differential P u0.
have chain := norm_differential_chain hN hN hS affine outer.
have -> : A = (fun y => A y /\ setT (Tp (y - a))).
  by apply: funext=> y; apply: propext; split=> [h|[]].
exact: chain.
Qed.

(** Source for [allard_splitting_gradient_spec]: grad f(x) =
    f(x)^{-1} T^⊥(x − ỹ) where f(x) > 0, Federer 3.1.1. Supporting
    lemma. *)
Lemma allard_splitting_gradient_spec x :
  O x -> is_differential_gradient B (allard_splitting_differential x) (g x).
Proof.
move=> hx v.
rewrite /allard_splitting_differential hom_compE /inner_norm_gradient /=.
rewrite -(orthogonal_projector_perp_symmetric hT) (orthogonal_projector_perp_idempotent hT).
rewrite /g /allard_splitting_gradient (inner_symmetric P) (bilZr (inner_bilinear P)).
by [].
Qed.

(** Source for [allard_hom_subE]: (L − M)(v) = L(v) − M(v). Supporting
    lemma. *)
Lemma allard_hom_subE (L M : Hom E E) v : (L - M) v = L v - M v.
Proof. by []. Qed.

(** Source for [allard_splitting_gradient_bound]: |S(grad f(x))| ≤ ‖S − T‖
    for S ∈ G(n, k) where f(x) > 0, proof of 6.1, p. 456: grad f(x) is a
    unit vector with T(grad f(x)) = 0. Supporting lemma. *)
Lemma allard_splitting_gradient_bound (S' : projection_grassmann R n k) x :
  O x -> N ((set_val S' : Hom E E) (g x)) <= operator ((set_val S' : Hom E E) - set_val T).
Proof.
move=> hx.
have Tg : (set_val T : Hom E E) (g x) = 0.
  by rewrite /g /allard_splitting_gradient linearZ /= (orthogonal_projector_perp_annihilates hT)
    scaler0.
have unit : N (g x) = 1.
  rewrite /g /allard_splitting_gradient (inner_normZ P).
  rewrite ger0_norm ?invr_ge0 ?inner_norm_nonnegative //.
  by rewrite mulVf // gt_eqF.
have -> : (set_val S' : Hom E E) (g x) = ((set_val S' : Hom E E) - set_val T) (g x).
  by rewrite allard_hom_subE Tg subr0.
have := @hom_operator_norm_bound R E E _ _ P P n (@coordinate_basis R n) (@coordinate_basisP R n)
  ((set_val S' : Hom E E) - set_val T) (g x).
by rewrite unit mulr1.
Qed.

(** Source for [allard_splitting_neg_smooth]: −f is of class ∞ on every
    open subset A of {x : f(x) > 0}, Federer 3.1.11. Supporting lemma. *)
Lemma allard_splitting_neg_smooth (A : set X) :
  open A -> A `<=` O -> norm_class_all_orders hN hS A (fun x => - f x : R^o).
Proof.
move=> open_A A_O m.
have -> : (fun x => - f x : R^o) = (fun x => (-1 : R) *: (f x : R^o)).
  by apply: funext=> x; rewrite scaleN1r.
exact: norm_class_scale (allard_splitting_smooth open_A A_O m).
Qed.

(** Source for [allard_splitting_neg_has_differential]: −f has the
    differential −Df(x) on open subsets of {x : f(x) > 0}, Federer 3.1.1.
    Supporting lemma. *)
Lemma allard_splitting_neg_has_differential (A : set X) x :
  open A -> A `<=` O -> A x ->
  has_norm_differential N abs A (fun x => - f x : R^o) x
    ((-1 : R) *: allard_splitting_differential x).
Proof.
move=> open_A A_O hx.
have -> : (fun x => - f x : R^o) = (fun x => (-1 : R) *: (f x : R^o)).
  by apply: funext=> y; rewrite scaleN1r.
apply: (norm_differential_scale hN hS).
exact: allard_splitting_has_differential.
Qed.

(** Source for [allard_splitting_neg_gradient_spec]: grad(−f)(x) =
    −grad f(x) where f(x) > 0. Supporting lemma. *)
Lemma allard_splitting_neg_gradient_spec x :
  O x -> is_differential_gradient B ((-1 : R) *: allard_splitting_differential x) (- g x).
Proof.
move=> hx v; rewrite hom_scaleE (allard_splitting_gradient_spec hx v).
by rewrite -(bilZr (inner_bilinear P)) scaleN1r.
Qed.

End AllardSplittingFunction.
