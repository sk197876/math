(** Federer (1969), 4.1.28, p. 386,
    formula for the original orienting
    field eta/|eta|. Positive mass
    makes the scalar division defined.
    Reuse 1.6.1 for simplicity and
    the associated tangent subspace; handle
    the literal empty-product convention
    separately in degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets.
From Federer Require Import ModuleQuotient RealNormUP GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorPowers AssociatedSubspace
  SimpleElementary SimpleZeroDegree CurrentCoefficientNorms CurrentZeroDegreeExteriorLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_simple_mass_normalisation]:
    the normalized orientation remains simple
    and has the original tangent in
    4.1.28(5), pp. 385--386.
    The positive-mass hypothesis comes from
    its positive integer length. No
    nonunit simple zero-vector is invented. *)
Theorem current_simple_mass_normalisation (R : realType)
    (h2 : (1+1 : R) != 0) n m (v : exterior_power (R_n R n) m) :
  simple v -> (0 < @current_vector_mass R h2 n m v)%R ->
  simple ((@current_vector_mass R h2 n m v)^-1 *: v) /\
  [set z | FedererSimple.T ((@current_vector_mass R h2 n m v)^-1 *: v) z] =
    [set z | FedererSimple.T v z].
Proof.
move=> hSimple hPositive; split.
- case: m v hSimple hPositive => [|p] v hSimple hPositive.
  + have hUnit : @current_vector_mass R h2 n 0%N v = 1.
      rewrite ((simple_zero_iff v).1 hSimple) current_vector_mass_zeroth_scalar.
      exact: normr1.
    by rewrite hUnit invr1 scale1r.
  + exact: simple_scale (ltn0Sn p) hSimple.
- have hInverse : (@current_vector_mass R h2 n m v)^-1 != 0.
    by rewrite invr_eq0; exact: lt0r_neq0 hPositive.
  apply/seteqP; split=> z hZ.
  + exact: (@associated_scale_nonzero R (R_n R n) m v _ hInverse z).1 hZ.
  + exact: (@associated_scale_nonzero R (R_n R n) m v _ hInverse z).2 hZ.
Qed.
