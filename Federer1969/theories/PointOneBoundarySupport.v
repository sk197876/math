(** Federer (1969), 4.1.15, p.373,
    supporting the planar example in 4.1.31,
    p.390: the actual boundary of the
    point one-current has exact point support.
    Its already proved infinite mass detects
    nonzero action; no new point example is built. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportExtensionality
  CurrentMassSealed CurrentMassFiniteAlgebra PointOneCurrent PointOneCurrentBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PointOneBoundarySupport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1%N).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R 1%N)) x).
Local Notation B := (@current_boundary R h2 1%N 0%N U hU (@point_one_current R h2)).
Local Notation support := (@current_support R h2 1%N U hU 0%N).

(** Source for [point_one_current_boundary_nonzero]: the
    original infinite boundary mass excludes zero.
    See Federer 4.1.15, p. 373. *)
Theorem point_one_current_boundary_nonzero : B<>0.
Proof.
move=> hZero.
have hFinite : (@CurrentMass.value R h2 1%N 0%N U hU B < +oo)%E.
  rewrite hZero current_mass_zero; exact: ltry.
by rewrite point_one_current_boundary_mass ltxx in hFinite.
Qed.

(** Source for [point_one_current_boundary_support]: the
    original boundary has support exactly {0}.
    See Federer 4.1.15, p. 373. *)
Theorem point_one_current_boundary_support : support B=[set (0 : X)].
Proof.
have hSubset : support B `<=` [set (0 : X)].
  move=> x hx; apply: (@point_one_current_support_subset R h2 x).
  exact: (@current_boundary_support_subset R h2 1%N 0%N U hU
    (@point_one_current R h2) x hx).
apply: funext=> x; apply: propext; split; first exact: hSubset.
move=> ->; apply: contrapT=> hNo.
apply: point_one_current_boundary_nonzero.
apply: (@current_empty_support_iff_zero R h2 1%N 0%N U hU B).1=> y hy.
have hAt : y=(0 : X) := @hSubset y hy.
apply: hNo; exact: (eq_ind y (support B) hy (0 : X) hAt).
Qed.
End PointOneBoundarySupport.
