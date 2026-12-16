(** Allard and Almgren (1976), 3(1), pp. 88–89. In Euclidean
    space the derivative of the radial test field is given by
    the two terms in the product rule for D sigma squared E_a. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialLinear NormOpenDomainLaws
  NormDifferentialArithmetic NormBoundedBilinearUP NormBilinearDifferentialAlgebra
  NormDifferentialBilinearProduct ProductInnerDifferential NormFiniteLinearBound
  FiniteCoordinates InnerNormInequalities WhitneyExtensionFunction.
From Allard1976 Require Import TwoBoundaryPointsCoercivity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsDifferential.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation ip := (inner_bilinear IP).
Local Notation scale := (fun (t : R^o) (y : E) => t *: y).
Local Notation mult := ((@scalar_vector_bounded_bilinear R E N hN).1).

Theorem allard_almgren_3_1_radial_field_differential (Q : Hom E E) (D : R) (a : E) :
  exists F : E -> Hom E E,
    (forall x, has_norm_differential N N setT (allard_almgren_3_1_radial_field Q D a) x (F x)) /\
    forall x e, F x e = Q e + (2*D*P (Q (x-a)) (Q e)) *: (x-a) +
      (D*N (Q (x-a))^+2) *: e.
Proof.
pose displacement x : E := x-a.
pose normal x := Q (displacement x).
pose power x := norm_bilinear_product_linear_term ip (normal x) (normal x) Q Q.
pose weight x : R^o := D*P (normal x) (normal x).
pose product x := norm_bilinear_product_linear_term mult (weight x) (displacement x) (D *: power x) Id.
have identity_bounded : norm_bounded_linear N N Id.
  by exists 1; split; [exact: ler01 | move=> x; rewrite hom_of_linearE mul1r].
have bounded_Q := @norm_finite_linear_bounded R E E N N hN hN n _ (@coordinate_basisP R n) Q.
have differential_displacement x : has_norm_differential N N setT displacement x Id.
  have lin := @norm_differential_linear R E E N N hN hN setT x Id
    (norm_full_domain_interior N x) identity_bounded.
  have fixed := @norm_differential_constant R E E N N hN hN setT x (-a) (norm_full_domain_interior N x).
  have sum := norm_differential_add hN lin fixed.
  rewrite addr0 in sum.
  apply: (@norm_differential_domain_agreement R E E N N hN setT
    (fun y => Id y+(-a)) displacement x Id _ sum).
  by move=> y _; rewrite /displacement hom_of_linearE.
have differential_normal x : has_norm_differential N N setT normal x Q.
  have mapped := @norm_differential_postcompose_linear R E E E N N N hN hN hN
    setT displacement x Id Q bounded_Q (differential_displacement x).
  have same : hom_comp Q Id = Q by apply: hom_ext=> e; rewrite hom_compE hom_of_linearE.
  by rewrite same in mapped.
have differential_weight x : has_norm_differential N abs setT weight x (D *: power x).
  have pair := @norm_differential_bilinear_product R E E E R^o N N N abs hN hN hN hAbs
    P ip 1 setT normal normal x Q Q ler01
    (fun u v => ltac:(by rewrite mul1r; exact: inner_cauchy IP u v))
    (differential_normal x) (differential_normal x).
  exact: (@norm_differential_scale R E R^o N abs hN hAbs setT
    (fun y => P (normal y) (normal y)) x (power x) D pair).
exists (fun x => Q+product x); split.
- move=> x.
  have prod := @norm_differential_bilinear_product R E R^o E E N abs N N hN hAbs hN hN
    scale mult 1 setT weight displacement x (D *: power x) Id ler01
    (fun t y => ltac:(by rewrite mul1r (real_seminorm_scale hN.1)))
    (differential_weight x) (differential_displacement x).
  apply: (@norm_differential_domain_agreement R E E N N hN setT _ _ x _ _
    (norm_differential_add hN (differential_normal x) prod)).
  by move=> y _; rewrite /normal /weight /displacement /allard_almgren_3_1_radial_field inner_norm_sqr.
- move=> x e.
  have powerE : (D *: power x) e = 2*D*P (normal x) (Q e).
    rewrite hom_scaleE.
    change (D*(P (Q e) (normal x)+P (normal x) (Q e)) = 2*D*P (normal x) (Q e)).
    rewrite (inner_symmetric IP (Q e) (normal x)); ring.
  rewrite hom_addE.
  change (Q e + ((D *: power x) e *: displacement x + weight x *: e) =
    Q e + (2*D*P (normal x) (Q e)) *: displacement x + (D*N (normal x)^+2) *: e).
  by rewrite powerE /weight inner_norm_sqr addrA.
Qed.

End TwoBoundaryPointsDifferential.
