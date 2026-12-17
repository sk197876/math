(** Federer (1969), 4.3.5, p. 442: in block coordinates the wedge of
    the two projected volume forms is the standard volume form, with
    the first factor preceding the second. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockLinearMaps FiniteCoordinates ExteriorGrading
  FiniteExteriorPowers ExteriorDeterminant AlternatingForms AlternatingDual
  AlternatingProduct AlternatingPairing PairingLinear ScalarCoefficients
  EuclideanCoordinateForms CurrentCartesianCoordinateOrientation
  CurrentCartesianVectorPairing MapSliceBallForm SlicePropertiesIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.

Section SliceIteratedProductForm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n v : nat.
Local Notation Y := (R_n R n).
Local Notation Z := (R_n R v).
Local Notation W := (R_n R (n + v)).
Local Notation p := (@euclidean_first_block_map R n v).
Local Notation q := (@euclidean_last_block_map R n v).
Local Notation top d := (e_lambda (@coordinate_basis R d) (ord_tuple d)).
Local Notation Omega d := (map_slice_volume_form h2 d).

(** Source for [slice_iterated_block_form]: the product
    p^* eta wedge q^* zeta on the product target in Federer 4.3.5,
    p. 442, expressed through the original linear coordinate projections. *)
Definition slice_iterated_block_form
    (eta : Y -> A_m Y R^o n) (zeta : Z -> A_m Z R^o v) (w : W) :
    A_m W R^o (n + v) :=
  form_wedge h2 (scalar_bilinear R)
    (A_m_dual (hom_as_linear p) (eta (p w)))
    (A_m_dual (hom_as_linear q) (zeta (q w))).

(** Source for [slice_iterated_volume_unit]: the original coordinate
    volume covector pairs to one with the original coordinate top vector.
    Supporting normalization for Federer 4.3.5, p. 442, from 4.1.6,
    pp. 351–352. *)
Local Lemma slice_iterated_volume_unit d : pairing (top d) (Omega d) = 1.
Proof.
by rewrite /map_slice_volume_form
  (@euclidean_coordinate_products_dual R h2 d d (Lambda_top d) (Lambda_top d))
  eqxx.
Qed.

(** Source for [slice_iterated_block_scalar_volume]: Federer 4.3.5,
    p. 442. The product of the two scalar multiples of coordinate
    volume is the scalar product times the concatenated coordinate
    volume. In particular, the product of the ball indicators gives
    the characteristic function of the rectangle in the printed
    formula for N_{rho,sigma}. Includes the empty coordinate blocks. *)
Lemma slice_iterated_block_scalar_volume (a : Y -> R) (b : Z -> R) :
  slice_iterated_block_form (slice_scalar_volume_form h2 a)
    (slice_scalar_volume_form h2 b) =
  slice_scalar_volume_form h2 (fun w : W => a (p w) * b (q w)).
Proof.
apply: funext=> w; apply: pairing_ext=> xi.
have hxi := @top_expansion R h2 (n + v) W
  (@coordinate_basis R (n + v)) (@coordinate_basisP R (n + v)) xi.
rewrite {1 2}hxi -!pairing_leftE !linearZ_LR.
congr (_ * _).
change (pairing (top (n + v))
      (slice_iterated_block_form (slice_scalar_volume_form h2 a)
        (slice_scalar_volume_form h2 b) w) =
    pairing (top (n + v))
      (slice_scalar_volume_form h2 (fun w0 : W => a (p w0) * b (q w0)) w)).
have hPair := @current_cartesian_vector_pairing R h2 n v n v
  (top n) (top v)
  (slice_scalar_volume_form h2 a (p w)) (slice_scalar_volume_form h2 b (q w)).
rewrite current_cartesian_coordinate_orientation in hPair.
rewrite /slice_iterated_block_form hPair.
rewrite /slice_scalar_volume_form -!pairing_rightE !linearZ_LR
  !pairing_rightE !slice_iterated_volume_unit.
by rewrite mulr_algr scalerA mulrC.
Qed.

End SliceIteratedProductForm.
