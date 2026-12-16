(** MK2, Lemma 3.2(1), display (structure:Dphi).
    The derivative of the normal parametrisation in an osculating frame. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Bilinear Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness InnerProductUP FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  EuclideanBlockLinearMaps NormDifferentialUP NormFiniteLinearBound NormSourceChart
  NormDifferentialLinear NormDifferentialBilinearProduct NormDifferentialFiniteCalculus
  NormDifferentialArithmetic NormLinearDomainLaws ProductInnerDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalFrameBundleDifferential.
Variables (R : realType) (n r : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R r).
Local Notation Y := (R_n R (n+r)).
Local Notation P := (R_n R (n+n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation H := (Hom Z X).
Local Notation ON := (@euclidean_operator_norm R r n).
Local Notation hON := (@euclidean_operator_norm_is_norm R r n).
Local Notation p := (@euclidean_first_block_map R n r).
Local Notation q := (@euclidean_last_block_map R n r).
Local Notation p' := (@euclidean_first_block_map R n n).
Local Notation q' := (@euclidean_last_block_map R n n).
Local Notation i := (@euclidean_first_injection_map R n n).
Local Notation j := (@euclidean_last_injection_map R n n).

(** Source for [mk2_normal_frame_bundle_differential]: MK2 3.2(1),
    the equation for D phi(a,b). Write the finite frame sum as R_x(y),
    the application of the frame map to a coefficient vector y.
    The bilinear product rule differentiates the two occurrences. *)
Theorem mk2_normal_frame_bundle_differential (U : set X) (F : X -> H)
    (a0 : Y) (D : Hom X H) :
  has_norm_differential (N n) ON U F (p a0) D ->
  exists L : Hom Y P,
    has_norm_differential (N (n+r)) (N (n+n)) [set y | U (p y)]
      (fun y=>i (p y)+j (F (p y) (q y))) a0 L /\
    forall z,
      p' (L z) = p z /\
      q' (L z) = F (p a0) (q z) + D (p z) (q a0).
Proof.
move=> hF.
pose V := [set y | U (p y)].
have hp := @norm_finite_linear_bounded R Y X (N (n+r)) (N n) (hN (n+r)) (hN n)
  (n+r) (@coordinate_basis R (n+r)) (@coordinate_basisP R (n+r)) p.
have hq := @norm_finite_linear_bounded R Y Z (N (n+r)) (N r) (hN (n+r)) (hN r)
  (n+r) (@coordinate_basis R (n+r)) (@coordinate_basisP R (n+r)) q.
have hi := @norm_finite_linear_bounded R X P (N n) (N (n+n)) (hN n) (hN (n+n))
  n (@coordinate_basis R n) (@coordinate_basisP R n) i.
have hj := @norm_finite_linear_bounded R X P (N n) (N (n+n)) (hN n) (hN (n+n))
  n (@coordinate_basis R n) (@coordinate_basisP R n) j.
have hV : norm_domain_interior (N (n+r)) V a0.
  exact (norm_bounded_linear_preimage_interior (hN (n+r)) hp (norm_differential_interior hF)).
have hDp := @norm_differential_linear R Y X (N (n+r)) (N n) (hN (n+r)) (hN n) V a0 p hV hp.
have hDq := @norm_differential_linear R Y Z (N (n+r)) (N r) (hN (n+r)) (hN r) V a0 q hV hq.
have hDfp := @norm_differential_compose_on R Y X H (N (n+r)) (N n) ON (hN (n+r)) (hN n) hON
  V U p F a0 p D (fun _ hz=>hz) hDp hF.
pose ev (T : H) (z : Z) := T z.
have hev : bilinear ev := conj (fun z=>hom_eval_linear z) (fun T=>hom_linear T).
have hb T z : N n (ev T z) <= 1 * (ON T * N r z).
  rewrite mul1r; exact (hom_operator_norm_bound (@euclidean_inner_productP R r)
    (@euclidean_inner_productP R n) (@coordinate_basisP R r) T z).
have hB := @norm_differential_bilinear_product R Y H Z X (N (n+r)) ON (N r) (N n)
  (hN (n+r)) hON (hN r) (hN n) ev hev 1 V (fun y=>F (p y)) q a0 (hom_comp D p) q ler01 hb hDfp hDq.
have hI := @norm_differential_postcompose R Y X P (N (n+r)) (N n) (N (n+n))
  (hN (n+r)) V p a0 p i hDp hi.
have hJ := @norm_differential_postcompose R Y X P (N (n+r)) (N n) (N (n+n))
  (hN (n+r)) V _ a0 _ j hB hj.
have hFinal := norm_differential_add (hN (n+n)) hI hJ.
eexists; split; first exact hFinal.
move=> z.
have hp1 y : p' (i y) = y := @euclidean_first_block_injectionK R n n y.
have hp2 y : p' (j y) = 0 := @euclidean_first_block_last_injection R n n y.
have hq1 y : q' (i y) = 0 := @euclidean_last_block_first_injection R n n y.
have hq2 y : q' (j y) = y := @euclidean_last_block_injectionK R n n y.
rewrite hom_addE !hom_compE (linD (hom_linear p')) (linD (hom_linear q')) hp1 hp2 hq1 hq2 addr0 add0r.
split; first by [].
change (D (p z) (q a0) + F (p a0) (q z) = F (p a0) (q z) + D (p z) (q a0)).
exact: addrC.
Qed.
End NormalFrameBundleDifferential.
