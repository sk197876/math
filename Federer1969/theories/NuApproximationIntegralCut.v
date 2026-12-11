(** Federer (1969), 4.2.19, pp. 415–416. An ordinary
    integral approximant of the compact cut is chosen with
    room for the diffeomorphism to fix the boundary support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology NormOpenTopology InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet VectorSetSum
  EuclideanClosedSupportTube EuclideanClosedSupportTubeNorm
  CurrentCompactClosedTubeInside CurrentSpaces CurrentMassSealed
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentWitnesses RectifiableImageIntegral
  AdmissibleDeformationRectifiableIndex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationIntegralCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable hFull : forall x : X, True -> norm_domain_interior NX setT x.
Local Notation C := (@current_space R h2 n setT hFull m).
Local Notation spt := (@current_support R h2 n setT hFull m).
Local Notation M := (@CurrentMass.value R h2 n m setT hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n setT hFull m).
Local Notation Intg := (@is_integral_current R h2 n setT hFull m).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [nu_approximation_integral_cut]: ordinary
    compact-index approximation of 4.1.24, p. 380 inside the
    safe region of 4.2.19, p. 416. This is used on the
    compact portion of a balanced lift for 4.2.26, p. 432. *)
Theorem nu_approximation_integral_cut (Y B : set XT) (U : C) d e :
  compact Y -> compact B -> (Y `&` B) = set0 -> spt U `<=` Y -> Rect U ->
  0 < d -> 0 < e -> exists (L : C) (t : R), Intg L /\
    spt L `<=` tube Y (d / 2) /\ 0 < t /\
    (forall b a, B b -> spt L a -> t <= NX (b - a)) /\ (M (U - L) < e%:E)%E.
Proof.
move=> hY hB hEmpty hUY hR hd he.
have hYB : Y `<=` ~` B.
  move=> x hx hb.
  have he' : (Y `&` B) x by split.
  by rewrite hEmpty in he'.
pose KB := @Build_smooth_compact_set R X NX hNX (~` B) Y hYB hY.
have hOpen : @open XT (~` B) := closed_openC
  (compact_closed (@metric_hausdorff R XT) hB).
have hW x : ~ B x -> norm_domain_interior NX (~` B) x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX _ x).2.
  by move: hOpen; rewrite openE; exact: (fun h => h x hx).
have [r [hr hTube]] := @current_compact_closed_tube_inside_exists R n (~` B)
  hW KB.
pose t := Num.min (r / 2) (d / 2).
have ht : 0 < t by rewrite lt_min !divr_gt0 ?ltr0n ?hr.
have htd : t <= d / 2 by rewrite ge_min lexx orbT.
have htr : t <= r / 2 by rewrite ge_min lexx.
have htr2 : t + t <= r.
  have hSum := lerD htr htr.
  by rewrite -splitr in hSum.
pose J := @Build_smooth_compact_set R X NX hNX setT (tube Y t)
  (fun _ _ => I) (@euclidean_closed_support_tube_norm_compact R n Y t hY).
have hInt x : spt U x -> norm_domain_interior NX (smooth_compact_carrier J) x.
  move=> hx; exists t; split=> // v hv.
  apply: vector_set_sum_contains; first exact: hUY x hx.
  exact: ltW hv.
have hRJ := @rectifiable_current_interior_index R h2 n setT hFull m J U hR hInt.
have [L [hL hM]] := hRJ e he.
have hLI := @rectifiable_image_approximant_integral R h2 n setT hFull J m L hL.
have hLS : spt L `<=` tube Y t.
  exact: (@rectifiable_current_support R h2 n m setT hFull J L
    (rectifiable_image_approximant_is_rectifiable hL)).
exists L, t; split; first by exists J.
split.
  move=> x hx.
  exact (@euclidean_closed_support_tube_mono R n Y Y t (d/2)
    (fun _ hy => hy) htd x (hLS x hx)).
split=> //; split; last exact hM.
move=> b a hb ha; rewrite leNgt; apply/negP=> hNear.
have hB' : tube (tube Y t) t b.
  have -> : b = a + (b - a) by rewrite addrC subrK.
  apply: vector_set_sum_contains; first exact: hLS a ha.
  exact: ltW hNear.
have hBa := @euclidean_closed_support_tube_nested R n Y t t b hB'.
have hBr := @euclidean_closed_support_tube_mono R n Y Y (t+t) r
  (fun _ hy => hy) htr2 b hBa.
exact: (hTube b hBr hb).
Qed.
End NuApproximationIntegralCut.
