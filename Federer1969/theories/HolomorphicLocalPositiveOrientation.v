(** Federer (1969), 4.2.29, p. 434. Convert each continuous
    local orienting field to its positive complex sign
    using the constant Wirtinger form in paired coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP RealFunctionalNormUP NormMetric
  InnerNorm HilbertFormCompactness NormDifferentialUP NormBoundedLinearTopology
  RealMetricBackground NormMetricJointScale ScalarNormExtendedEmbedding
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitianCoordinates
  ComplexEuclideanCoordinates HolomorphicSubmanifoldUP
  ExteriorGrading ExteriorMaps ExteriorNorm AlternatingPairing PairingLinear
  Bilinear SimpleVectors ComplexOrientation TangentConeUP TangentConeLocal
  CurrentCoefficientNorms CurrentDualNorm SubmanifoldOrientationUP
  HolomorphicWirtingerCalibration HolomorphicTangentOrientation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicLocalPositiveOrientation.
Variable R : realType.
Variables n m : nat.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation B := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm B).
Local Notation hNX := (inner_norm_real_norm B).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation p := (m+m)%N.
Local Notation EV := (exterior_power X p).
Local Notation Vol := (@exterior_norm R h2 X _ B p).
Local Notation Mass := (@current_vector_mass R h2 (n+n) p).
Local Notation hMass := (@current_vector_mass_real_norm R h2 (n+n) p).
Local Notation VT := (real_norm_metric_space hMass).
Local Notation image := (exterior_power_map (hom_as_linear unpair) p).
Local Notation Positive x := (@positive_complex_vector R CX p (image x)).
Local Notation omega := (@holomorphic_chain_wirtinger_form R h2 n m).
Variable S : set CX.
Hypothesis hS : @is_holomorphic_submanifold R CX NC hNC m S.
Local Notation SR := (unpair @^-1` S).
Variable O : set X.
Hypothesis hO : @open XT O.
Local Notation D := (SR `&` O).
Local Notation DT := [the topologicalType of set_type (D : set XT)].
Variable eta : DT -> VT.
Hypothesis hEta : @is_submanifold_orienting_field R h2 (n+n) p D eta.

(** Source for [holomorphic_local_positive_orientation]:
    the positive sign in every local orientation of
    the regular locus in Federer 4.2.29, p. 434 preserves
    continuity and the exact tangent association. *)
Theorem holomorphic_local_positive_orientation :
  (0 < m)%N ->
  exists zeta : DT -> VT,
    @is_submanifold_orienting_field R h2 (n+n) p D zeta /\
      forall q : DT, Positive (zeta q).
Proof.
move=> hm.
pose L := hom_of_linear (@pairing_left R X p omega).
pose zeta (q : DT) := (L (eta q) *: eta q : VT).
have hp : (0 < p)%N := ltn_addl m hm.
have hPoint (q : DT) : exists c : R, (c = 1 \/ c = -1) /\
    zeta q = c *: eta q /\ Positive (zeta q).
  have [hSR hQO] := set_valP q.
  pose a := unpair (set_val q).
  have eA : pair a = set_val q := @complex_from_real_coordinatesK R n _.
  have hU1 := submanifold_orienting_unit hEta q.
  have hNZ : eta q != 0 by rewrite -(@exterior_norm_eq0 R h2 X _ B p)
    hU1 oner_eq0.
  have hSimple := submanifold_orienting_simple hEta q.
  have hInterior : norm_domain_interior NX O (set_val q).
    apply: (@norm_domain_interior_neighbourhood R X NX hNX O (set_val q)).2.
    exact: open_nbhs_nbhs (conj hO hQO).
  have hT := submanifold_orienting_tangent hEta q.
  have hAssoc v : @norm_tangent_cone R X NX SR (pair a) v <->
      FedererSimple.T (eta q) v.
    by rewrite eA -(norm_tangent_open_restriction SR hInterior) hT.
  have [hPos | hNegPos] := @holomorphic_tangent_positive_choice
    R n m S hS a hSR (eta q) hm hNZ hSimple hAssoc.
  - have hOne := (@holomorphic_chain_wirtinger_positive R h2 n m
      (eta q) hNZ hSimple).1 hPos.
    have e : L (eta q) = 1.
      by change (pairing (eta q) omega = 1); rewrite hOne hU1.
    exists 1; split; first by left.
    by rewrite /zeta e; split=> //; rewrite scale1r.
  have hNegNZ : -eta q != 0 by rewrite oppr_eq0.
  have hNegSimple : simple (-eta q).
    rewrite -scaleN1r; exact: simple_scale hp hSimple.
  have hNegOne := (@holomorphic_chain_wirtinger_positive R h2 n m
    (-eta q) hNegNZ hNegSimple).1 hNegPos.
  have eVol : Vol (-eta q) = 1 by rewrite -scaleN1r exterior_norm_scale
    normrN1 mul1r.
  have hMinus : - pairing (eta q) omega = 1.
    rewrite -pairing_leftE -linearN pairing_leftE hNegOne eVol.
    reflexivity.
  have e : L (eta q) = -1.
    change (pairing (eta q) omega = -1).
    by have h := congr1 (fun t : R => -t) hMinus; rewrite opprK in h.
  exists (-1); split; first by right.
  by rewrite /zeta e; split=> //; rewrite scaleN1r.
have hL : norm_bounded_linear Mass (fun s : R^o => `|s|) L.
  exists (@current_form_comass R h2 (n+n) p omega); split.
  - exact: real_seminorm_nonnegative (@current_form_comass_real_norm
      R h2 (n+n) p).1 omega.
  move=> x.
  change (`|pairing x omega| <= @current_form_comass R h2 (n+n) p omega *
  Mass x).
  rewrite mulrC.
  exact: (@real_functional_norm_bound _ _ _ _ _
    (@current_mass_pairing_norm R h2 (n+n) p x) omega).
pose RT := real_norm_metric_space (@scalar_absolute_value_norm R).
have hLCont := @norm_bounded_linear_continuous R EV R^o Mass
  (fun s : R^o=> `|s|) hMass (@scalar_absolute_value_norm R) L hL.
have hLReal : continuous (fun q : VT => (L q : real_line_metric R)).
  move=> q.
  exact: (@continuous_comp VT RT (real_line_metric R)
    (fun z : VT => (L z : RT)) (fun s : RT => (s : real_line_metric R)) q
    (hLCont q) (@scalar_norm_real_identity_continuous R (L q))).
have hEtaCont := submanifold_orienting_continuous hEta.
have hScale := @real_norm_metric_joint_scale_continuous R EV Mass hMass.
exists zeta; split.
- constructor.
  + move=> q.
    exact: continuous_comp (cvg_pair (continuous_comp (hEtaCont q)
      (hLReal (eta q))) (hEtaCont q)) (hScale (L (eta q), eta q)).
  + move=> q; have [c [_ [e _]]] := hPoint q.
    rewrite e; exact: simple_scale hp (submanifold_orienting_simple hEta q).
  + move=> q; have [c [hc [e _]]] := hPoint q.
    rewrite e exterior_norm_scale (submanifold_orienting_unit hEta q).
    by case: hc=> ->; rewrite ?normr1 ?normrN1 mul1r.
  move=> q; have [c [hc [e _]]] := hPoint q.
  have hc0 : c != 0 by case: hc=> ->; rewrite ?oppr_eq0 oner_eq0.
  rewrite e (submanifold_orienting_tangent hEta q).
  apply/seteqP; split=> x hX.
  + exact: ((@associated_scale_nonzero R X p (eta q) c hc0 x).2 hX).
  exact: ((@associated_scale_nonzero R X p (eta q) c hc0 x).1 hX).
by move=> q; have [c [_ [_ hq]]] := hPoint q.
Qed.
End HolomorphicLocalPositiveOrientation.
