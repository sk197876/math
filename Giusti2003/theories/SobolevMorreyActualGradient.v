(** Giusti (2003), Theorem 3.8, p. 93. The scalar length in the
    segment estimate is the Hilbert length of the actual first
    differential. Its continuity follows from (C^1) regularity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateMetric
  FiniteCoordinates InnerMetric InnerNorm InnerNormDifferential RealNormUP Hom
  NormDifferentialUP NormClassOneUP NormOpenDomainLaws EllipticScalarGradient EllipticScalarWordModuli.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyActualGradient.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation e := (@coordinate_basis R m).
Variables (u : X -> R^o) (D : X -> H).
Hypothesis hU : is_norm_class_one_field NX NS setT u D.
Local Notation g := (fun x => NH (D x)).

Theorem giusti_3_8_actual_gradient_length : norm_class_zero NX NS setT g /\
  (forall x, 0 <= g x) /\ (forall x v, `|D x v| <= g x*NX v).
Proof.
split.
- move=> a ha; split; first exact: norm_full_domain_interior.
  move=> epsilon he.
  pose K := Num.sqrt (m%:R : R).
  have hK : 0 <= K by apply: sqrtr_ge0.
  have hDen : 0 < K+1.
    apply: lt_le_trans (@ltr01 R) _.
    by rewrite lerDr.
  pose t := epsilon/(K+1).
  have ht : 0 < t by rewrite /t divr_gt0.
  have [r [hr hR]] := @norm_class_one_continuity R X R^o NX NS setT u D hU a ha t ht.
  exists r; split=> // y hy hyr.
  have hL i : `|(D (a+y)-D a) (e i)| <= t.
    by move: (hR y hy hyr (e i)); rewrite euclidean_coordinate_unit_norm mulr1.
  have hC := @elliptic_scalar_gradient_coordinates_bound R m (D (a+y)-D a) t (ltW ht) hL.
  have hB := @inner_norm_reverse_triangle R H _ hH (D (a+y)) (D a).
  apply: le_lt_trans (le_trans hB hC) _.
  have hK1 : K < K+1 by rewrite -{1}(addr0 K) ltrD2l ltr01.
  have h : K*t < (K+1)*t by rewrite (ltr_pM2r ht).
  have e : (K+1)*t=epsilon by rewrite mulrC /t divfK ?gt_eqF.
  by rewrite e in h.
split.
- move=> x; exact: inner_norm_nonnegative.
move=> x v; exact: elliptic_scalar_gradient_apply_bound.
Qed.
End SobolevMorreyActualGradient.
