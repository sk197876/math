(** Federer (1969), 4.3.14, p. 454. A positive-dimensional
    locally integral current is a cone exactly under the radial
    orientation and degree-specific boundary conditions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness ModuleQuotient AssociatedSubspace
  CurrentSpaces CurrentDomain CurrentBoundary CurrentBoundarySupport
  IntegralCurrentClassesUP IntegralCurrentLocalClasses
  CurrentIntegrationCriterion LocallyRectifiableCurrentRepresentation CurrentRadonSupport
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic
  CurrentOrientedCone CurrentConeDilationAlgebra CurrentConeZeroSupport
  CurrentConeRadialOrientation CurrentConeRadialHomotopy CurrentConeRadialHomotopyZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeIntegralCriterion.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C p := (@current_space R h2 n (U n) (hU n) p).
Local Notation spt p := (@current_support R h2 n (U n) (hU n) p).
Local Notation LRect p := (@is_locally_rectifiable_current R h2 n (U n) (hU n) p).
Local Notation LInt p := (@is_locally_integral_current R h2 n (U n) (hU n) p).
Local Notation Rep p := (@is_integration_representable_current R h2 n p (U n) (hU n)).
Local Notation Bd := (@current_boundary R h2 n j (U n) (hU n)).
Local Notation UT := (current_domain R n (U n)).

Local Lemma current_cone_integral_boundary_locally_rectifiable (T : C j.+1) :
  LInt j.+1 T -> LRect j (Bd T).
Proof.
move=> hI x hx.
have [P [[K hK] hOutside]] := hI x hx.
exists (Bd P); split; first by exists K; exact hK.2.
move=> hS; apply: hOutside.
apply: (@current_boundary_support_subset R h2 n j (U n) (hU n) (T-P) x).
by rewrite linearB.
Qed.

Local Lemma current_cone_origin_boundary_radial_auxiliary (S : C j) (hS : Rep j S) :
  spt j S `<=` [set 0] ->
  measure_almost_everywhere (@NormalisedCurrent.measure R h2 n j (U n) (hU n) S hS)
    [set x : UT | FedererSimple.T (@NormalisedCurrent.auxiliary_density R h2 n j (U n) (hU n) S hS x)
      (set_val x)].
Proof.
move=> hSupp.
pose mu := @NormalisedCurrent.measure R h2 n j (U n) (hU n) S hS.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n j (U n) (hU n) S hS)).
have h := @current_radon_outside_support_null R h2 n j (U n) (hU n) S hS.
apply: (@measure_almost_everywhere_mono R UT mu hm [set x : UT | spt j S (set_val x)] _ _ h).
move=> x hx.
have e : set_val x = (0 : X n) := @hSupp _ hx.
change (FedererSimple.T (@NormalisedCurrent.auxiliary_density R h2 n j (U n) (hU n) S hS x) (set_val x)).
rewrite e; apply/FedererSimple.TE.
exact: FedererSimple.associated_zero.
Qed.

Local Lemma current_cone_boundary_degree_zero p (S : C p) :
  p=0%N -> LRect p S -> is_oriented_current_cone S -> spt p S `<=` [set 0].
Proof.
by move=> h; subst p; exact: (@current_cone_rectifiable_zero_support R h2 n S).
Qed.

(** Federer (1969), 4.3.14, p. 454. In positive dimension the
    orientation must contain the position vector almost everywhere.
    In degree one the boundary is carried by the origin. In higher
    degree its own orientation contains the position vector. The
    homotopy identity of 4.1.9, p. 363, proves sufficiency since
    both deformation chains vanish. *)
Local Lemma current_cone_integral_criterion (T : C j.+1)
    (hI : LInt j.+1 T) (hT : Rep j.+1 T) (hB : Rep j (Bd T)) :
  is_oriented_current_cone T <->
  current_has_radial_orientation hT /\
  (((j=0%N) /\ spt j (Bd T) `<=` [set 0]) \/
   ((0<j)%N /\ current_has_radial_orientation hB)).
Proof.
split.
- move=> hC; split.
  - exact: (@current_cone_radial_orientation R h2 n j.+1 T hT (ltn0Sn j)
      (@locally_integral_current_is_rectifiable R h2 n j.+1 (U n) (hU n) T hI) hC).
  have hBR := current_cone_integral_boundary_locally_rectifiable hI.
  have hBC := @current_cone_boundary_oriented R h2 n j T hC.
  case: (altP (j =P 0%N))=> hj.
  - left; split; first exact hj.
    exact: (current_cone_boundary_degree_zero hj hBR hBC).
  have hPos : (0<j)%N by rewrite lt0n.
  right; split; first exact hPos.
  exact: (@current_cone_radial_orientation R h2 n j (Bd T) hB hPos hBR hBC).
move=> [hRad hRadBd] a ha.
have hZ : @current_cone_radial_homotopy_chain R h2 n a ha j.+1 T = 0.
  exact: (@current_cone_radial_homotopy_chain_zero R h2 n j.+1 a ha T hT
    (@current_cone_auxiliary_radial_orientation R h2 n j.+1 T hT hRad)).
have hZB : @current_cone_radial_homotopy_chain R h2 n a ha j (Bd T) = 0.
  apply: (@current_cone_radial_homotopy_chain_zero R h2 n j a ha (Bd T) hB).
  case: hRadBd=> [[_ h] | [_ h]].
  - exact: current_cone_origin_boundary_radial_auxiliary h.
  exact: (@current_cone_auxiliary_radial_orientation R h2 n j (Bd T) hB h).
have hEq := @current_cone_radial_homotopy_positive R h2 n a ha j T.
rewrite hZ hZB linear0 add0r in hEq.
by apply/eqP; rewrite -subr_eq0 hEq.
Qed.

(** Federer (1969), 4.3.14, p. 454, with the variation and the
    orientation of the current and its boundary from 4.1.7,
    pp. 357–358. Their rectifiable germs are those of 4.1.24,
    p. 381. *)
Theorem federer_4_3_14_locally_integral_criterion (T : C j.+1) (hI : LInt j.+1 T) :
  let hT := locally_rectifiable_current_representable
    (locally_integral_current_is_rectifiable hI) in
  let hB := locally_rectifiable_current_representable
    (current_cone_integral_boundary_locally_rectifiable hI) in
  is_oriented_current_cone T <->
  current_has_radial_orientation hT /\
  (((j=0%N) /\ spt j (Bd T) `<=` [set 0]) \/
   ((0<j)%N /\ current_has_radial_orientation hB)).
Proof. exact: current_cone_integral_criterion. Qed.
End CurrentConeIntegralCriterion.
