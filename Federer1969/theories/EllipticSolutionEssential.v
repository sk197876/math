(** Federer (1969), 5.2.11, p. 548: the laws
      E(t x) = t^(2-m) E(x)                               if m <> 2,
      E(t x) = E(x) + c(2)^(-1) log(t) int_{O*(2,1)} S_xi^(-1) dH^1 xi
                                                          if m = 2,
    for x in R^m ~ {0} and 0 < t, of the elementary solution E show,
    by 5.2.7, p. 541, that for every y in R^k the map
      x |-> E(x)(y)
    is an essentially homogeneous kernel of degree 2 - m. For m <> 2 its
    logarithmic part vanishes; for m = 2 the logarithmic part is the
    constant c(2)^(-1) int_{O*(2,1)} S_xi^(-1)(y) dH^1 xi, a homogeneous
    polynomial function of degree 0 (1.10.4, p. 45). The case m = 1
    uses E(x) = 2^(-1) |x| S_(e_1)^(-1). Federer leaves this consequence
    implicit; it is the form in which 5.2.7 and 5.2.8 apply to E.
    Divergence (erratum, as in EllipticSolutionLogarithm.v): the printed
    law for m = 2 omits the factor c(2)^(-1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP RealPower
  RealExponentialSealed MeasureVectorIntegralUP SymmetricForms
  SymmetricFormZero HomogeneousPolynomialFunctions PolynomialDiagonalNorm
  EssentialHomogeneityUP SphereIntegralParametric EllipticSystemForms
  EllipticElementarySolution EllipticSolutionLaws EllipticSolutionLogarithm
  EllipticSolutionDimensionOne.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SolutionEssential.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation log := (@RealExponential.logarithm R).
Variable A : S_m (Hom X Y) R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Local Notation E := (elliptic_solution A).

(** Source for [elliptic_constant_polynomial]: Federer 1.10.4, p. 45,
    with the convention S^0(X,Y) = Y of 1.10.1, p. 44: a constant map
    is a homogeneous polynomial function of degree 0. *)
Lemma elliptic_constant_polynomial (v : Y) :
  is_homogeneous_polynomial 0 (fun _ : X => v).
Proof.
exists (zero_sform X v)=> x.
by rewrite sform_polynomial_diagonal_value fact0 invr1 scale1r zero_sformE.
Qed.

(** Source for [federer_5_2_11_solution_essential]: Federer 5.2.11,
    p. 548, with 5.2.7, p. 541: for 0 < m and y in R^k the map
    x |-> E(x)(y) is essentially homogeneous of degree 2 - m. *)
Theorem federer_5_2_11_solution_essential (y : Y) : (0 < m)%N ->
  is_essentially_homogeneous_kernel N (2 - m%:R) (fun x => E x y).
Proof.
move=> hm0; case: (ltngtP m 2)=> [hm1|hm2|hm2].
- have {}hm1 : m = 1%N by case: m hm0 hm1=> [|[|]].
  apply: (essentially_homogeneous_kernel_of_dilation hN (P := fun _ => 0)).
    by left.
  move=> t x ht hx; rewrite scaler0 addr0.
  have htx := kernel_positive_dilation_nonzero hN hx ht.
  rewrite (federer_5_2_11_solution_dimension_one hm1 hc y htx).
  rewrite (federer_5_2_11_solution_dimension_one hm1 hc y hx).
  have -> : 2 - m%:R = 1 :> R by rewrite hm1 mulr1n; lra.
  rewrite (real_seminorm_scale hN.1) gtr0_norm // real_power_one_exponent.
    by rewrite scalerA mulrCA.
  exact: ltW.
- apply: (essentially_homogeneous_kernel_of_dilation hN (P := fun _ => 0)).
    by left.
  move=> t x ht hx; rewrite scaler0 addr0.
  by rewrite (federer_5_2_11_solution_homogeneous hc hm2 hx ht) hom_scaleE.
pose i0 := Ordinal hm0.
have he1 : @coordinate_basis R m i0 != 0.
  by rewrite -(inner_norm_eq0 hX) coordinate_basis_inner_norm oner_eq0.
have [I0 [hI0 _]] :=
  federer_5_2_11_solution_logarithmic hm2 hc y he1 (@ltr01 R).
have hdeg : 2 - m%:R = 0 :> R by rewrite hm2 subrr.
apply: (essentially_homogeneous_kernel_of_dilation hN
  (P := fun _ => (john_constant R m)^-1 *: I0)).
  right; exists 0%N; split; first exact: hdeg.
  exact: elliptic_constant_polynomial.
move=> t x ht hx.
have [I [hI ->]] := federer_5_2_11_solution_logarithmic hm2 hc y hx ht.
rewrite hdeg real_power_zero_exponent scale1r.
by rewrite (measure_vector_integral_unique hI hI0) scalerA mulrC.
Qed.
End SolutionEssential.
