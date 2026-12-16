(** Kolasiński, Lemma 10.13(1). The order-one cylinder condition
    gives the lower mass required for the point chosen near s x. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations GrassmannSubspaces ModuleQuotient EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  EuclideanRectangularAdjoint OrthogonalMaps CoveringFamilyUP MetricClosedBalls HausdorffMeasure MeasureBasic.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalComplement.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicCylinderMass.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation S := (set_val T : Hom (E n) (E n)).
Variable A : set (X n).
Local Notation B s := (@metric_closed_ball R (X n) (0:X n) s).
Local Notation small e x s := ((A `&` B s) `&` [set z : X n |
  N m (p z - s *: x) < e*s /\ N l (q z) < e*s]).

Theorem mk2_10_13_comparison_order_one_cylinder_mass :
  mk2_8_2_projections T p q -> @santilli_3_8_cylinder_mass R n m T A ->
  forall e, 0 < e -> e < 1/8 -> exists eta r,
    0 < eta /\ 0 < r /\ forall x s, N m x <= 1/2 -> 0 < s < r ->
      ((eta*s^+m)%:E <= H (small e x s))%E.
Proof.
move=> frame cylinder e e0 e_small.
have [r [eta [r0 [eta0 mass]]]] := cylinder e e0.
have [orth_j [orth_i [_ [decomposition [pj [_ [_ [qj0 S_E]]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j z : N n (j z) = N m z := orthogonal_map_norm (IP m) (IP n) orth_j z.
have norm_i z : N n (i z) = N l z := orthogonal_map_norm (IP l) (IP n) orth_i z.
exists eta, r; split; first exact eta0.
split; first exact r0.
move=> x s near /andP[s0 sr].
pose a := (j (s *: x) : X n).
have Sa : S a = a by rewrite S_E hom_compE /a pj.
have in_U : grassmann_val (orthogonal_projector_image (projection_grassmannP T)) a.
  by apply/orthogonal_projector_imageE; exists a.
have size_a : N n a <= s/2.
  rewrite /a norm_j inner_normZ (ger0_norm (ltW s0)).
  have compare := @ler_wpM2l R s (ltW s0) _ _ near.
  by rewrite div1r in compare.
have near_a : B s a.
  rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  by apply: le_trans size_a _; rewrite ler_pdivrMr ?ltr0n //; lra.
have range : 0 <= s <= r by rewrite (ltW s0) (ltW sr).
have lower := mass s a range in_U near_a.
apply: le_trans lower (@measure_mono R (X n) H (@hausdorff_measure_is_measure R (X n) m) _ _ _).
move=> z [cylinder_z Az].
have [p_norm q_norm] := mk2_8_2_projections_norms frame (z-a).
have [horizontal normal] := cylinder_z.
rewrite p_norm (linB (hom_linear p)) /a pj in horizontal.
rewrite q_norm (linB (hom_linear q)) /a qj0 subr0 in normal.
split; last by split.
split; first exact Az.
rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
have total := inner_norm_triangle (IP n) (j (p z)) (i (q z)).
rewrite -(decomposition z) norm_j norm_i in total.
have p_size := inner_norm_triangle (IP m) (p z - s *: x) (s *: x).
have centre_size : N m (s *: x) <= s/2 by move: size_a; rewrite /a norm_j.
rewrite subrK in p_size.
by nra.
Qed.

End ComparisonDyadicCylinderMass.
