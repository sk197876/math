(** Allard (1972), proof of 5.1(1), p. 445.
    Compute the differential of the radial vector field and
    pair it with the tangent projector using 2.3(3)–(4). *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  TensorUP FiniteCoordinates Hom HomInner Bilinear InnerProductUP
  InnerNorm InnerNormDifferential HilbertFormCompactness NormDifferentialUP
  NormDifferentialChain NormDifferentialLinear NormOpenDomainLaws NormDifferentialLocalAgreement
  NormDifferentialScalarProduct NormHigherCurveDerivativeUP RealNormUP.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialTestDivergence.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation basis := (@coordinate_basisP R n).
Local Notation Id := (hom_of_linear (linear_id E)).

(** Source for [allard_radial_test_differential]: the displayed
    differential of the radial test field in Allard's proof of
    5.1(1), p. 445, at a nonzero point. *)
Theorem allard_radial_test_differential (theta : R^o -> R^o) (x : E)
    (L : Hom R^o R^o) :
  x != 0 ->
  has_norm_differential (fun r : R^o => `|r|) (fun r : R^o => `|r|)
    setT theta (N x) L ->
  has_norm_differential N N setT (fun y => (theta (N y) : R) *: y) x
    ((theta (N x) : R) *: Id +
      (L 1 : R) *: rank_one_map (inner_norm_gradient P x) x).
Proof.
move=> nonzero derivative.
pose Lx := inner_norm_gradient P x.
have scalar_diff := @norm_differential_chain R E R^o R^o
  N (fun r => `|r|) (fun r => `|r|) hN
  (scalar_absolute_value_norm R) (scalar_absolute_value_norm R)
  setT setT (fun y => N y) theta x Lx L (inner_norm_differential P nonzero) derivative.
have domain : (fun y : E => setT y /\ setT (N y : R^o)) = setT.
  by apply/seteqP; split=> y _.
rewrite domain in scalar_diff.
have Id_bound : norm_bounded_linear N N Id.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite hom_of_linearE mul1r.
have identity_diff : has_norm_differential N N setT (fun y : E => y) x Id.
  exact: (norm_differential_linear hN hN (norm_full_domain_interior N x) Id_bound).
have product_diff := norm_differential_scalar_product hN hN scalar_diff identity_diff.
have coefficient : scalar_vector_product_linear_term (theta (N x)) x (hom_comp L Lx) Id =
    (theta (N x) : R) *: Id + (L 1 : R) *: rank_one_map Lx x.
  rewrite /scalar_vector_product_linear_term addrC; congr (_ + _).
  apply: hom_ext=> v.
  rewrite !hom_compE hom_scaleE rank_one_mapE.
  change ((L (Lx v) : R) *: x = (L 1 : R) *: ((Lx v : R) *: x)).
  have linear_value : L (Lx v) = ((Lx v : R) *: L (1 : R^o))%R.
    have h := Bilinear.linZ (hom_linear L) (Lx v : R) (1 : R^o).
    change (L ((Lx v : R) * 1) = ((Lx v : R) *: L (1 : R^o))) in h.
    by rewrite mulr1 in h.
  rewrite linear_value scalerA.
  change (((Lx v : R) * L 1) *: x = ((L 1 : R) * Lx v) *: x).
  by rewrite mulrC.
by rewrite coefficient in product_diff.
Qed.

(** Source for [allard_radial_test_differential_origin]: the
    radial test differential at zero in the proof of 5.1(1).
    When the scalar derivative has support away from zero,
    the scalar profile is constant near zero. *)
Theorem allard_radial_test_differential_origin (theta : R^o -> R^o) (r : R) :
  0 < r -> (forall t : R, 0 <= t < r -> theta t = theta 0) ->
  has_norm_differential N N setT (fun y => (theta (N y) : R) *: y) 0
    ((theta 0 : R) *: Id).
Proof.
move=> rp constant_theta.
pose L := (theta 0 : R) *: Id.
have L_bound : norm_bounded_linear N N L.
  exists (`|theta 0| + 1); split; first by rewrite ler_wpDl ?normr_ge0 ?ler01.
  move=> y; rewrite /L hom_scaleE hom_of_linearE inner_normZ mulrDl.
  by rewrite mul1r lerDl inner_norm_nonnegative.
have linear_diff : has_norm_differential N N setT L 0 L.
  exact: (norm_differential_linear hN hN (norm_full_domain_interior N 0) L_bound).
apply: (@norm_differential_local_agreement R E E N N hN setT setT L
  (fun y => (theta (N y) : R) *: y) 0 L r rp _ _ linear_diff).
- by move=> y _.
- move=> y small _; rewrite add0r /L hom_scaleE hom_of_linearE constant_theta //.
  by rewrite inner_norm_nonnegative small.
Qed.

(** Source for [allard_radial_test_divergence]: the pairing with
    the tangent projection in the proof of Allard 5.1(1), p. 445. *)
Theorem allard_radial_test_divergence (S : Hom E E) (x : E) (theta theta' : R) :
  is_orthogonal_projector P basis k S ->
  hom_inner P P basis
    (theta *: Id + theta' *: rank_one_map (inner_norm_gradient P x) x) S
    = theta' * ((N x)^-1 * (N (S x))^+2) + k%:R * theta.
Proof.
move=> is_S.
pose h := hom_inner_productP P P basis.
rewrite (bilDl (inner_bilinear h)) !(bilZl (inner_bilinear h)).
rewrite (allard_2_3_3 is_S).1 (allard_2_3_4 is_S) (allard_2_3_2 is_S).
change (theta * k%:R + theta' * ((N x)^-1 * euclidean_inner_product x (S x)) =
  theta' * ((N x)^-1 * euclidean_inner_product (S x) x) + k%:R * theta).
rewrite (inner_symmetric P x (S x)).
ring.
Qed.

End RadialTestDivergence.
