(** Federer (1969), 4.1.32, p. 393: the original
    finite family of linear inequalities and its exact compact
    intersection with an existing index. These predicates retain
    the empty family as the whole Euclidean space and choose no
    geometric cell or triangulation.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  PolyhedralHalfspaceGeometry TopologicalBorel EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext MeasureUP MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_finite_halfspaces]: the original finite
    linear-inequality definition of W, Federer 4.1.32, p. 393.
    This is the literal conjunction, including no inequalities. *)
Definition polyhedral_finite_halfspaces (R:realType) m q
    (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R):set (R_n R m):=
  [set x|forall i,a i x<=c i].

(** Source for [polyhedral_finite_halfspaces_closed]: the original
    finite intersection of closed sides is closed, supporting
    compactness of the exact final index in 4.1.32, p. 393. *)
Theorem polyhedral_finite_halfspaces_closed (R:realType) m q
    (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R):
  @closed (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (@polyhedral_finite_halfspaces R m q a c).
Proof.
have hSet:@polyhedral_finite_halfspaces R m q a c=
    \bigcap_i (@polyhedral_closed_halfspace R m (a i) (c i)).
  apply/seteqP; split.
  - move=> x hx i _; exact (hx i).
  - move=> x hx i; exact (hx i Logic.I).
rewrite hSet;apply:closed_bigI=>i _;exact:polyhedral_halfspace_closed.
Qed.

(** Source for [polyhedral_finite_halfspaces_measurable]: every
    original finite-inequality locus is Lebesgue measurable,
    supporting E^m restricted W in Federer 4.1.32, p. 393. *)
Theorem polyhedral_finite_halfspaces_measurable (R:realType) m q
    (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R):
  measure_measurable (@euclidean_lebesgue_measure R m)
    (@polyhedral_finite_halfspaces R m q a c).
Proof.
apply:euclidean_distribution_measure_borel;apply:closed_borel_set.
exact:polyhedral_finite_halfspaces_closed.
Qed.

(** Source for [polyhedral_finite_halfspace_index]: the exact
    original K intersected with all finite defining inequalities,
    used in the fifth proposition of Federer 4.1.32, p. 393. *)
Definition polyhedral_finite_halfspace_index (R:realType) m q
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m))
      (fun _=>True))
    (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R):
  smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m))
    (fun _=>True).
Proof.
refine (@Build_smooth_compact_set R (R_n R m)
  (inner_norm (@euclidean_inner_productP R m))
  (inner_norm_real_norm (@euclidean_inner_productP R m))
  (fun _=>True)
  (smooth_compact_carrier K `&` @polyhedral_finite_halfspaces R m q a c)
  (fun _ _=>Logic.I) _).
pose XT:=real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)).
exact (@compact_closedI XT [set x : XT | smooth_compact_carrier K x]
  (@polyhedral_finite_halfspaces R m q a c) (smooth_compact_is_compact K)
  (@polyhedral_finite_halfspaces_closed R m q a c)).
Defined.
