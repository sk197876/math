(** Boundary checks for the osculating-frame correction in Federer 5.4.11. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom AlgebraUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness EuclideanHomOperator NormDifferentialUP NormDifferentialLinear
  NormOpenDomainLaws.
From Federer Require Import EuclideanEndomorphismAlgebra OsculatingFrameBlockCorrection
  OsculatingOrthogonalFrame OsculatingFrameCoordinateProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [osculating_frame_full_block_correction]:
    5.4.11, p. 633. The diagonal correction with the first block equal to
    the full space. This example checks that the correction negates the
    original endomorphism. *)
Example osculating_frame_full_block_correction (R : realType) n
    (K : @euclidean_endomorphism_algebra R n) :
  osculating_frame_block_correction (alg_one (@euclidean_endomorphism_algebra R n)) K = -K.
Proof.
rewrite /osculating_frame_block_correction /endomorphism_sandwich subrr !alg_unitr alg_unitl.
by rewrite (bil0l (alg_bilinear (@euclidean_endomorphism_algebra R n))) addr0.
Qed.

Section ZeroDimension.
Variable R : realType.
Local Notation X := (R_n R 0).
Local Notation A := (@euclidean_endomorphism_algebra R 0).
Local Notation one := (alg_one A).
Local Notation N := (@euclidean_operator_norm R 0 0).
Local Notation hN := (@euclidean_operator_norm_is_norm R 0 0).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 0)).

(** Source for [osculating_frame_zero_dimension]:
    5.4.11, p. 633. The exponential correction of a constant orthogonal
    frame. This example checks the zero-dimensional boundary of the formal
    statement. *)
Example osculating_frame_zero_dimension :
  exists f : X -> A, f 0=one /\ has_norm_differential NX N setT f 0 0.
Proof.
have [E hE] := @federer_5_4_11 R 0.
have hAdj := @euclidean_endomorphism_adjoint_identity R 0.
have hId : alg_mul A one one=one := alg_unitl one.
have hO x (_ : (setT : set X) x) : @euclidean_orthogonal_endomorphism R 0 one.
  by rewrite /euclidean_orthogonal_endomorphism hAdj hId; split.
have hDiff := @norm_differential_constant R X A NX N hNX hN setT 0 one
  (@norm_full_domain_interior R X NX 0).
have [B [f [M [hB [_ [_ [h0 [_ [_ [hf hM]]]]]]]]]] := hE X NX hNX setT
  (fun _=>one) 0 0 one hAdj hId hO hDiff.
have eM : M=0.
  apply: hom_ext=> v.
  rewrite (hM v).1 !hom_zeroE hB alg_unitl (bil0r (alg_bilinear A)).
  by rewrite osculating_frame_full_block_correction oppr0 add0r.
exists f; split; first exact h0.
by rewrite -eM.
Qed.
End ZeroDimension.
