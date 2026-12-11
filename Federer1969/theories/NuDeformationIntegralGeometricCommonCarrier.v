(** Federer (1969), 4.2.13--14, pp. 410--411, modulo nu in
    4.2.26, p. 431. Fix a single compact index for projections
    and straight homotopies at every scale at most one. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet MetricClosedBalls IsotropyGroupTopology
  BoundaryRectifiabilityLocalReplacement BoundaryRectifiabilityApproximation
  IntegralClosureBall AdmissibleDeformationUP
  CubicalRetractionSymmetry IntegralGeometricDeformationMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricCommonCarrier.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation B r := (@closed_ball_index R n (0 : X) r).
Local Notation ball r := (@metric_closed_ball R XT (0 : XT) r).
Local Notation Int J := (norm_domain_interior NX (smooth_compact_carrier J)).

(** Source for [nu_deformation_integral_geometric_common_carrier]:
    the compact C in Federer 4.2.14, p. 411 is independent of the
    small scales in 4.2.13, p. 410. Use the fixed displacement bound
    in the straight homotopy of 4.2.2, p. 397. *)
Lemma nu_deformation_integral_geometric_common_carrier (D : Index) :
  exists r c : R, 0 <= r /\ smooth_compact_carrier D `<=` Int (B r) /\
  smooth_compact_carrier (B r) `<=` Int (B (c + 1)) /\
  ball c `<=` Int (B (c + 1)) /\
  forall (g gi : Hom X X) (eps : R) (a : X) m,
    (forall x, NX (gi x) = NX x) -> cancel g gi ->
    0 < eps -> eps <= 1 -> (m < n)%N -> @cubical_unit_cube R n a ->
    forall x, admissible_domain (integral_geometric_weight g eps a m) x ->
    smooth_compact_carrier (B r) x ->
    NX (integral_geometric_retraction g gi eps a m x) <= c /\ NX x <= c.
Proof.
have [r0 [hr0 [hD _]]] := integral_closure_common_ball D D.
pose r := r0 + 1.
pose d : R := 2 * Num.sqrt n%:R.
pose c := r + d.
have hd : 0 <= d by rewrite /d mulr_ge0 ?sqrtr_ge0 // ler0n.
have hr : 0 <= r by rewrite /r addr_ge0 // ler01.
have hC x : smooth_compact_carrier (B r) x -> NX x <= r.
  by change (NX (x - 0) <= r -> NX x <= r); rewrite subr0.
exists r, c; split=> //; split.
  move=> x hx; apply: closed_ball_index_interior.
  have hx0 := hD x hx; change (is_true (NX (x - 0) <= r0)) in hx0.
  by rewrite subr0 in hx0; rewrite /r lerD2r.
split.
  move=> x hx; apply: closed_ball_index_interior.
  have := hC x hx; rewrite /c; lra.
split.
  move=> x hx; apply: closed_ball_index_interior.
  rewrite /metric_closed_ball /= real_norm_metric_distanceE
    sub0r (inner_normN ip) in hx.
  by rewrite lerD2r.
move=> g gi eps a m hgi hgK heps h1 hmn ha x hx hKx.
have hX := hC x hKx.
have hE := @integral_geometric_retraction_displacement R n g gi hgi hgK
  eps heps a m hmn x hx ha.
pose f := integral_geometric_retraction g gi eps a m.
change (is_true (NX (x - f x) <= d * eps)) in hE.
split; last by rewrite /c; lra.
change (NX (f x) <= c).
have e : f x = x + - (x - f x) by rewrite opprB addrC subrK.
rewrite {1}e.
apply: le_trans (inner_norm_triangle ip _ _) _.
rewrite (inner_normN ip).
rewrite /c; apply: lerD hX _.
apply: le_trans hE _.
by have := ler_wpM2l hd h1; rewrite mulr1.
Qed.
End NuGeometricCommonCarrier.
