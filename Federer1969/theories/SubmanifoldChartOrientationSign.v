(** Federer (1969), 4.1.31(1), p.389:
    choose the sign of the original
    constant coordinate orientation to match the
    prescribed continuous manifold orientation. The
    normalized actual chart differential and the
    prescribed field have the same tangent
    plane; connectedness fixes their relative sign. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import AssociatedSubspace NormBoundedLinearTopology
  ModuleQuotient SubspaceCarrier Hom RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormClassOneRestriction NormClassZeroTopology
  NormOpenTopology NormRegularity NormCoordinateSystemUP NormCoordinateTangent
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps ExteriorGrading ExteriorNorm CurrentCoefficientNorms
  CurrentSimpleVectorEuclideanNorm EuclideanDifferentialOrientation
  EuclideanDifferentialOrientationContinuity EuclideanClassOneOrientationContinuity
  SubmanifoldOrientationUP ConnectedSetType ConnectedUnitSimpleFieldSign
  MetricSubsetBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ChartOrientationSign.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ST := (real_norm_metric_space hNS).
Local Notation E := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variables (T0 : set X) (V0 V : set S) (phi : X->S) (psi : S->X).
Hypothesis hCoordinate : is_norm_coordinate_system hNX hNS B T0 V0 phi psi 1%N.
Hypothesis hVV0 : V `<=` V0.
Local Notation Domain := (metric_subset (V : set ST)).

(** Source for [submanifold_chart_manifold_point]: the
    original inverse chart, with its proved
    membership in B, on the actual
    parameter subspace. No point is selected.
    See Federer 4.1.31(1), p. 389. *)
Definition submanifold_chart_manifold_point (u : Domain) : BT :=
  exist _ (psi (set_val u)) (mem_set
    (norm_coordinate_backward_membership hCoordinate (@hVV0 (set_val u) (set_valP u))).1).

(** Source for [submanifold_chart_orientation_sign]: one
    sign compares the actual normalized differential
    with the prescribed orienting field on
    the whole connected original parameter patch.
    See Federer 4.1.31(1), p. 389. *)
Theorem submanifold_chart_orientation_sign
    (zeta : BT->VT) (hZeta : @is_submanifold_orienting_field R h2 n m B zeta)
    (hV : @open ST V) (hConnected : @connected ST V) :
  exists D : S->Hom S X,
    is_norm_class_one_field NS NX V0 psi D /\
    (forall u,V0 u -> injective (D u)) /\
    exists s : R,(s= 1 \/ s= -1) /\
      forall u : Domain,zeta (submanifold_chart_manifold_point u)=
        s*:euclidean_differential_orientation (D (set_val u)).
Proof.
have [D hD] := (@norm_class_firstP R S X NS NX hNS hNX V0 psi).1
  (norm_coordinate_class_backward hCoordinate).
have [Ephi hEphi] := (@norm_class_firstP R X S NX NS hNX hNS T0 phi).1
  (norm_coordinate_class_forward hCoordinate).
have hInjective : forall u,V0 u -> injective (D u).
  move=> u hu.
  have hMember := norm_coordinate_backward_membership hCoordinate hu.
  have hInverse := @norm_coordinate_tangent_inverse R X S NX NS hNX hNS
    B T0 V0 phi psi 1%N (psi u) (Ephi (psi u)) (D u) hCoordinate
    hMember.1 hMember.2 (norm_class_one_differential hEphi hMember.2).
  have hDifferential : has_norm_differential NS NX V0 psi (phi (psi u)) (D u).
    rewrite (norm_coordinate_cancel hCoordinate hu).
    exact: (norm_class_one_differential hD hu).
  exact: (can_inj (hInverse hDifferential).1).
have hInterior : forall u,V u -> norm_domain_interior NS V u.
  move=> u hu; apply: (@norm_domain_interior_neighbourhood R S NS hNS V u).2.
  exact: (open_nbhs_nbhs (conj hV hu)).
have hDRestricted := @norm_class_one_field_open_restriction R S X NS NX V0 V psi D
  hVV0 hInterior hD.
pose f (u : Domain) : VT := euclidean_differential_orientation (D (set_val u)).
pose g (u : Domain) : VT := zeta (submanifold_chart_manifold_point u).
have hF : continuous f := @euclidean_class_one_orientation_continuous R h2 m n V psi D
  hDRestricted (fun u hu=>@hInjective u (@hVV0 u hu)).
have hPsiAmbient : continuous (fun u : Domain => (psi (set_val u) : XT)).
  exact: (@norm_class_zero_restriction_continuous R S X NS NX hNS hNX V psi
    (norm_class_one_zero hDRestricted)).
have hLift : continuous submanifold_chart_manifold_point.
  apply: ((@continuousP Domain BT submanifold_chart_manifold_point).2)=> A [O hO <-].
  change (@open Domain ((fun u : Domain=>psi (set_val u)) @^-1` O)).
  exact: ((@continuousP Domain XT (fun u : Domain=>psi (set_val u))).1 hPsiAmbient O hO).
have hG : continuous g.
  move=> u.
  exact (@continuous_comp [the topologicalType of Domain] BT VT
    submanifold_chart_manifold_point zeta u (hLift u)
    (@submanifold_orienting_continuous R h2 n m B zeta hZeta
      (submanifold_chart_manifold_point u))).
have hSimple u : simple (f u).
  exact: (euclidean_differential_orientation_unit_simple
    (@hInjective (set_val u) (@hVV0 (set_val u) (set_valP u)))).1.
have hFUnit u : VN (f u)= 1.
  rewrite (@current_simple_vector_euclidean_norm R h2 n m (f u) (fun _=>hSimple u)).
  have hEvidence : h2=euclidean_two_nonzero R := Prop_irrelevance _ _.
  rewrite hEvidence.
  exact: (euclidean_differential_orientation_unit_simple
    (@hInjective (set_val u) (@hVV0 (set_val u) (set_valP u)))).2.
have hGUnit u : VN (g u)= 1.
  rewrite (@current_simple_vector_euclidean_norm R h2 n m (g u)
    (fun _=>submanifold_orienting_simple hZeta _)).
  exact: (submanifold_orienting_unit hZeta _).
have hPlane u v : FedererSimple.T (g u) v <-> FedererSimple.T (f u) v.
  pose a := psi (set_val u).
  have hu0 := @hVV0 (set_val u) (set_valP u).
  have hMember := norm_coordinate_backward_membership hCoordinate hu0.
  have hDifferential : has_norm_differential NS NX V0 psi (phi a) (D (set_val u)).
    rewrite /a (norm_coordinate_cancel hCoordinate hu0).
    exact: (norm_class_one_differential hD hu0).
  have hTangent := (@norm_coordinate_tangent_inverse R X S NX NS hNX hNS
    B T0 V0 phi psi 1%N a (Ephi a) (D (set_val u)) hCoordinate
    hMember.1 hMember.2 (norm_class_one_differential hEphi hMember.2) hDifferential).2.2.
  have hAssociated := euclidean_differential_orientation_associated (@hInjective _ hu0).
  have hSame : [set w | FedererSimple.T (g u) w]=[set w | FedererSimple.T (f u) w].
    exact: (eq_trans (esym (submanifold_orienting_tangent hZeta
      (submanifold_chart_manifold_point u))) (eq_trans hTangent (esym hAssociated))).
  change ([set w | FedererSimple.T (g u) w] v <->
          [set w | FedererSimple.T (f u) w] v).
  by rewrite hSame.
have [s [hSign hValues]] := @connected_unit_simple_field_sign R h2 X m VN hVN
  [the topologicalType of Domain] f g hF hG hFUnit hGUnit hSimple hPlane
  (connected_set_type hConnected).
exists D; split; first exact: hD.
split; first exact: hInjective.
exists s; split; first exact: hSign.
exact: hValues.
Qed.
End ChartOrientationSign.
