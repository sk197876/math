(** Kolasiński, Lemmas 9.14, 9.22 and 9.24. On the cylinder,
    the tangent projection is fixed by the derivative of the
    comparison map, independently of its extension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm GrassmannSubspaces
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureSubsetIntegral MeasureBoundGraphEquivalence
  PartialZeroExtension SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors AllardVarifolds AllardLocalVarifolds.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightTiltAgreement.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Variables (W : set (X n)) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (s : R).
Variables (A : set (X m)) (G P : X m -> GA).
Local Notation B := (@metric_closed_ball R (X m) 0 s).
Local Notation psi P := (@mk2_9_8_psi R m l W T (0:X n) s V p A P).
Local Notation C := (@mk2_9_8_graph_cylinder R m l W T (0:X n) s p A).

Theorem mk2_9_24_psi_of_same_tangent :
  mk2_8_2_projections T p q ->
  (forall x y, B x -> (proj (P x) y=y <-> proj (G x) y=y)) ->
  psi P=psi G.
Proof.
move=> frame same.
have pointwise x : B x -> P x=G x.
  move=> Bx.
  have e : projector_subspace R n m (P x)=projector_subspace R n m (G x).
    apply: grassmann_ext=> y; rewrite !projector_subspaceE; split=> [[z value]|[z value]]; exists y.
    - apply/(same x y Bx).1; rewrite -value.
      exact: (orthogonal_projector_idempotent (projection_grassmannP (P x)) z).
    apply/(same x y Bx).2; rewrite -value.
    exact: (orthogonal_projector_idempotent (projection_grassmannP (G x)) z).
  by rewrite -(subspace_projectorK (P x)) -(subspace_projectorK (G x)) e.
rewrite /mk2_9_8_psi /measure_subset_upper_integral.
congr (@mk2_9_8_normalised_excess R s m _).
apply: measure_upper_integral_graph_equivalent=> z value.
case: (pselect ((pi @^-1` C) z))=> on_cyl.
- have p_near : B (p z.1).
    have [in_W_cyl _] := on_cyl.
    have near := in_W_cyl.2.1.
    have size := (mk2_8_2_projections_norms frame z.1).1.
    change (is_true (mdist (0:X m) (p z.1) <= s)).
    rewrite inner_metric_distanceE sub0r inner_normN.
    by move: near; rewrite subr0 size.
  by rewrite !(partial_function_zero_extension_on _ _ _ on_cyl) !real_total_integrand_graph (pointwise _ p_near).
by rewrite !(partial_function_zero_extension_off _ _ _ on_cyl).
Qed.

End DecayHeightTiltAgreement.
