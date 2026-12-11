(** Federer (1969), 4.1.32, p. 393: the
    plane pieces used by the final decomposition
    are the original measurable restrictions.
    An affine plane is a finite
    intersection of closed sides, so its
    measurability and the compact intersection index
    follow from the preceding halfspace laws.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom AffineSubspaceSpace RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction PolyhedralFiniteHalfspaces
  FiniteHalfspaceCurrentRestriction AffinePlaneFiniteHalfspaces MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [affine_plane_own_norm_closed]:
    the original finite-dimensional affine plane
    is closed, supporting the compact plane
    cuts of 4.1.32, p. 393. The
    preceding finite closed-side presentation supplies
    this fact without a new topological premise. *)
Theorem affine_plane_own_norm_closed (R:realType) n d
    (A:set (R_n R n)):
  @is_affine_subspace_dim R (R_n R n) d A->
  @closed (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) A.
Proof.
move=>hA;have[q [a [c ->]]]:=@affine_plane_finite_halfspaces R n d A hA.
exact:polyhedral_finite_halfspaces_closed.
Qed.

(** Source for [polyhedral_affine_plane_compact_index]:
    retain the exact original compact index
    intersected with the selected containing plane,
    supporting 4.1.32, p. 393. This
    abbreviation packages an already compact set
    and makes no convexity assumption on K. *)
Definition polyhedral_affine_plane_compact_index (R:realType) n d
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True))
    (A:set (R_n R n))
    (hA:@is_affine_subspace_dim R (R_n R n) d A):
  smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) (fun _=>True).
Proof.
refine (@Build_smooth_compact_set R (R_n R n)
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R n)) (fun _=>True)
  (smooth_compact_carrier K `&` A) (fun _ _=>I) _).
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
exact (@compact_closedI XT [set x : XT | smooth_compact_carrier K x] A
  (smooth_compact_is_compact K) (@affine_plane_own_norm_closed R n d A hA)).
Defined.

Section AffinePlaneCurrentRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m d:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Variable A:set (R_n R n).
Hypothesis hA:@is_affine_subspace_dim R (R_n R n) d A.

(** Source for [affine_plane_current_restriction_measurable]:
    every containing-plane cut is measurable for
    the original variation, supporting the finite
    plane grouping of 4.1.32, p. 393.
    The original open U and every
    representation witness are retained. *)
Theorem affine_plane_current_restriction_measurable:
  measure_measurable (@NormalisedCurrent.measure R h2 n m U hU T hT)
    [set x:current_domain R n U|A (set_val x)].
Proof.
have[q [a [c hSet]]]:=@affine_plane_finite_halfspaces R n d A hA.
rewrite hSet;exact:finite_halfspace_current_restriction_measurable.
Qed.

(** Source for [affine_plane_current_restriction]:
    this is an abbreviation of the original
    measurable restriction to the literal plane,
    supporting 4.1.32, p. 393. The
    finite-side presentation is used only to
    prove measurability; it is not part of
    the current value. *)
Definition affine_plane_current_restriction:@current_space R h2 n U hU m:=
  @current_measurable_restriction R h2 n m U hU T hT
    [set x:current_domain R n U|A (set_val x)]
    affine_plane_current_restriction_measurable.
End AffinePlaneCurrentRestriction.
