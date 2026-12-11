(** Federer (1969), 4.1.32, p. 393: the
    original A={x:a(x)<=c} is a closed convex
    halfspace, and K intersect A is exactly
    the compact index retained by the restriction.
    The zero covector, empty intersection and
    zero-dimensional ambient space are included.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From mathcomp.analysis.normedtype_theory Require Import num_normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormFiniteLinearBound NormBoundedLinearTopology RealMetricBackground
  ScalarNormExtendedEmbedding InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct SmoothCompactSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_closed_halfspace]: the
    literal original affine halfspace A of
    Federer 4.1.32, p. 393. A covector
    is presented by its existing linear-map carrier. *)
Definition polyhedral_closed_halfspace (R:realType) n
    (a:Hom (R_n R n) R^o) (c:R):set (R_n R n):=[set x|a x<=c].

(** Source for [polyhedral_halfspace_convex]: the
    original closed side is convex, as needed
    by the cut-point cone argument in 4.1.32,
    p. 393. No nonzero-normal assumption is made. *)
Theorem polyhedral_halfspace_convex (R:realType) n
    (a:Hom (R_n R n) R^o) (c:R):
  is_inner_convex (polyhedral_closed_halfspace a c).
Proof.
move=>x y hx hy t ht0 ht1.
change (is_true (a ((1-t) *: x + t *: y) <= c)).
rewrite linearD !linearZ.
change (is_true ((1-t)*a x+t*a y<=c)).
have hx':a x<=c:=hx;have hy':a y<=c:=hy.
have hWeight : 0 <= 1-t by rewrite subr_ge0.
have hSum := lerD (ler_wpM2l hWeight hx') (ler_wpM2l ht0 hy').
by rewrite -mulrDl subrK mul1r in hSum.
Qed.

(** Source for [polyhedral_halfspace_closed]: the
    original affine halfspace is closed in the
    actual current-source norm topology, supporting the
    exact compact index K intersect A of
    Federer 4.1.32, p. 393. *)
Theorem polyhedral_halfspace_closed (R:realType) n
    (a:Hom (R_n R n) R^o) (c:R):
  @closed (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (polyhedral_closed_halfspace a c).
Proof.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose hNR := @scalar_absolute_value_norm R.
have hBound := @norm_finite_linear_bounded R X R^o NX (fun t:R^o=>`|t|)
  hNX hNR n (@coordinate_basis R n) (@coordinate_basisP R n) a.
have hNormContinuous := @norm_bounded_linear_continuous R X R^o NX
  (fun t:R^o=>`|t|) hNX hNR a hBound.
have hContinuous : continuous (fun x : XT => (a x : R^o)).
  move=> x.
  exact: (@continuous_comp XT (real_norm_metric_space hNR) R^o
    (fun x=>a x) (fun t=>t) x (hNormContinuous x)
    (@scalar_norm_real_identity_continuous R (a x))).
change (@closed XT ((fun x : XT=>a x) @^-1` [set t : R^o | t<=c])).
apply: preimage_closed; last exact: closed_le.
by move=> x _; exact: (@hContinuous x).
Qed.

(** Source for [polyhedral_halfspace_compact_index]: the
    original compact intersection K intersect A in
    the fourth proposition of 4.1.32, p. 393.
    This packages an already proved compact set;
    it does not enlarge the required index. *)
Definition polyhedral_halfspace_compact_index (R:realType) n
    (U:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (a:Hom (R_n R n) R^o) (c:R):
    smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U.
Proof.
refine (@Build_smooth_compact_set R (R_n R n)
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R n)) U
  (smooth_compact_carrier K `&` polyhedral_closed_halfspace a c) _ _).
- move=>x hx;exact:smooth_compact_in_domain K x hx.1.
- pose XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)).
  exact (@compact_closedI XT [set x : XT | smooth_compact_carrier K x]
    (@polyhedral_closed_halfspace R n a c) (smooth_compact_is_compact K)
    (@polyhedral_halfspace_closed R n a c)).
Defined.
