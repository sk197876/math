(** Federer (1969), 3.1.23, pp. 236–237, and 4.2.26, p. 432.
    Interpolate between identity and the plane projection with
    an exact inner plateau and a controlled displacement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness FiniteCoordinates
  FiniteNormEquivalence NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormLocalLipschitzScalarProduct
  EuclideanLocalLipschitzCompactSupport AnnularCutoffUP AnnularCutoffSealed
  AnnularCutoffScaling ScaledCutoffUP LipschitzUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldProjectionCutoff.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).

(** Source for [nu_submanifold_projection_cutoff]: use the
    annular cutoff of 3.1.23, p. 237, to make the projection
    equal to the identity far away without losing the exact
    projection on the inner ball. *)
Theorem nu_submanifold_projection_cutoff (pi : X -> X) (a : X) (r : R) :
  0 < r -> norm_class_all_orders hNX hNX Full pi ->
  exists f : X -> X,
    @is_metric_lipschitz R XT XT Full f /\
    (forall x, r <= NX (x - a) -> f x = x) /\
    (forall x, NX (x - a) <= r / 2 -> f x = pi x) /\
    (forall x, pi x = x -> f x = x) /\
    (forall x, NX (f x - x) <= NX (pi x - x)).
Proof.
move=> hr hPi.
pose t := (2^-1 : R).
have ht : 0 < t < 1.
  by rewrite /t invr_gt0 ltr0n /= invf_lt1 ?ltr0n // ltr1n.
pose u := @AnnularCutoff.value R X _ ip n
  (@coordinate_basis R n) (@coordinate_basisP R n) t ht.
pose C := @AnnularCutoff.bound R X _ ip n
  (@coordinate_basis R n) (@coordinate_basisP R n) t ht.
have hu := @AnnularCutoff.laws R X _ ip n
  (@coordinate_basis R n) (@coordinate_basisP R n) t ht.
have [w hw] := @scaled_annular_cutoff_exists R X NX hNX t u C a r hu hr.
pose d (x : X) := w x *: (pi x - x).
pose f (x : X) := x + d x.
pose Id := hom_of_linear (linear_id X).
have hIdB : norm_bounded_linear NX NX Id.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite /Id hom_of_linearE /= mul1r.
have hId k : norm_class hNX hNX Full (fun x : X => x) k.
  exact: (@norm_class_linear R X X NX NX hNX hNX Full Id k
    (fun x _ => norm_full_domain_interior NX x) hIdB).
have hD1 : norm_class hNX hNX Full d 1%N.
  exact: (norm_class_scalar_product (scaled_cutoff_smooth hw 1%N)
    (norm_class_subtract (hPi 1%N) (hId 1%N))).
have hDLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX
  hNX hNX Full d ((norm_class_firstP hNX hNX Full d).1 hD1).
pose K : set XT := [set x | NX (x - a) <= r].
have hK : compact K := @finite_norm_closed_ball_compact R X n
  (@coordinate_basis R n) (@coordinate_basisP R n) NX hNX a r.
have hDOff x : r <= NX (x - a) -> d x = 0.
  by move=> hx; rewrite /d (scaled_cutoff_outer hw hx) scale0r.
have hOff x : ~ K x -> d x = 0.
  move=> hx; apply: hDOff; apply: ltW.
  by rewrite ltNge; exact/negP.
have [L [hL hDB]] := @euclidean_local_lipschitz_compact_support_global R n
  X NX hNX d K hK hOff hDLocal.
exists f; split.
  exists (1 + L); split; first by rewrite addr_gt0 ?ltr01.
  split; first by rewrite addr_ge0 ?ler01 ?ltW.
  move=> x y _ _.
  rewrite !real_norm_metric_distanceE /f opprD addrACA.
  apply: le_trans (real_seminorm_triangle hNX.1 (x - y) (d x - d y)) _.
  rewrite mulrDl mul1r.
  exact: lerD (lexx _) (hDB x y).
split.
  by move=> x hx; rewrite /f (hDOff x hx) addr0.
split.
  move=> x hx.
  have hPlateau : NX (x - a) <= t * r by rewrite /t mulrC.
  by rewrite /f /d (scaled_cutoff_inner hw hPlateau) scale1r addrC subrK.
split.
  by move=> x hx; rewrite /f /d hx subrr scaler0 addr0.
move=> x.
rewrite /f addrAC subrr add0r /d inner_normZ.
have [h0 h1] := andP (scaled_cutoff_range hw x).
rewrite (ger0_norm h0).
have hBound := ler_wpM2r (inner_norm_nonnegative ip (pi x - x)) h1.
by rewrite mul1r in hBound.
Qed.
End NuSubmanifoldProjectionCutoff.
