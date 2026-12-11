(** Federer (1969), 4.1.28, p. 386:
    the top-degree source density on a compact
    injective R^m chart is a signed scalar
    times its original unit top vector. Reuse
    the exact top-power coordinate of 1.3.4,
    p. 16. Its absolute value is the
    original mass, including degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers ExteriorDeterminant
  CurrentCoefficientNorms EuclideanTopCurrentMass VitaliNonmeasurableSet
  RectifiableChartIntegerCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section TopScalarCoordinate.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation V := (exterior_power X m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation VN := (@current_vector_mass R h2 m m).

(** Source for [euclidean_top_scalar_coordinate]: the original
    scalar coordinate on the one-dimensional top power,
    supporting the integer level decomposition in
    4.1.28, p. 386. This is a public
    linear-coordinate alias, not a chosen coefficient. *)
Definition euclidean_top_scalar_coordinate : Hom V R^o :=
  hom_of_linear (@top_coordinate R h2 m X (@coordinate_basis R m) (@coordinate_basisP R m)).

(** Source for [euclidean_top_scalar_reconstruction]: every
    actual source top vector is its signed coordinate
    times the original unit top word, as used
    in the proof of 4.1.28, p. 386. *)
Lemma euclidean_top_scalar_reconstruction (v : V) :
  v=(euclidean_top_scalar_coordinate v : R)*:top.
Proof.
exact: (@top_expansion R h2 m X (@coordinate_basis R m) (@coordinate_basisP R m) v).
Qed.

(** Source for [euclidean_top_scalar_mass]: the mass of
    the source coefficient is its absolute scalar
    value, supporting the L1 integer level decomposition
    in 4.1.28, p. 386. *)
Lemma euclidean_top_scalar_mass (v : V) :
  VN v=`|euclidean_top_scalar_coordinate v|.
Proof.
rewrite {1}(euclidean_top_scalar_reconstruction v)
  (real_seminorm_scale (@current_vector_mass_real_norm R h2 m m).1)
  (@euclidean_top_current_vector_mass_one R h2 m) mulr1.
reflexivity.
Qed.

(** Source for [euclidean_top_scalar_bounded]: the scalar
    top coordinate has the exact unit mass bound,
    supporting measurability and summability of the
    source coefficient in 4.1.28, p. 386. *)
Lemma euclidean_top_scalar_bounded :
  norm_bounded_linear VN (fun a : R^o => `|a|) euclidean_top_scalar_coordinate.
Proof.
exists 1; split; first exact: ler01.
move=> v; by rewrite mul1r euclidean_top_scalar_mass.
Qed.

(** Source for [euclidean_top_scalar_integer]: an original
    integer mass gives a signed integer source
    coefficient, supporting the finite integer levels
    in 4.1.28, p. 386. Zero is
    retained, without a positivity premise here. *)
Lemma euclidean_top_scalar_integer (v : V) (q : nat) :
  VN v=q%:R -> @real_integers R (euclidean_top_scalar_coordinate v).
Proof.
move=> hMass; apply: (@real_natural_absolute_integer R _ q).
by rewrite -euclidean_top_scalar_mass.
Qed.
End TopScalarCoordinate.
