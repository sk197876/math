(** OpenAI (2026), proof of Proposition 4.3.
    Restriction of the coordinate system to the open base ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP NormRegularityOperations NormDifferentialLocal NormDifferentialEnlarge
  NormClassOneRestriction NormMetric NormLinearDomainLaws NormClassZeroTopology
  NormOpenPreimage NormBoundedLinearTopology InnerNormTopologyAdapters InnerConvex
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric EuclideanLinearJacobian
  NormCoordinateSystemUP NormCoordinateTangent FiniteCoordinates HilbertFormCompactness
  EuclideanHomOperator InnerNormInequalities CoveringFamilyUP MetricClosedBalls
  EuclideanClosedBallCompact NormRegularityLocal EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import DilationMetric ChartCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupCoordinates.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Variables (S W : set X).
Variables (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variable D : set Y.
Hypotheses (od : open D) (da : D `<=` A).
Local Notation B := (W `&` (phi @^-1` D)).
Local Notation base := (S `&` B).

(** Source for [aer_contact_group_coordinates]: blueprint
    ct:separated, after eq:ct:bottom-sup. Use the same functions
    on a smaller open domain. *)
Theorem aer_contact_group_coordinates :
    [ /\ open B, psi @` D = base &
      is_norm_coordinate_system GN GT base B D phi psi 2%N ].
Proof.
have cphi := norm_coordinate_class_forward chart.
have cpsi := norm_coordinate_class_backward chart.
have inside := (inner_norm_openP hA D).1 od.
have pre := @norm_class_zero_open_preimage R E T N NT GN GT W D phi
  (norm_class_continuous cphi) inside.
have same : psi @` D = base.
  apply/seteqP; split.
  - move=> _ [x dx <-].
    have [sy wy] := norm_coordinate_backward_membership chart (@da x dx).
    by split=> //; split=> //; rewrite /preimage /= (norm_coordinate_cancel chart (@da x dx)).
  move=> y [sy [wy by0]]; exists (phi y)=> //.
  exact (norm_coordinate_base_inverse chart sy wy).
split=> //; constructor.
- apply: (@norm_class_open_restriction R E T N NT GN GT W B phi 2
    (@subIsetl _ _ _) _ cphi).
  move=> y by0; exact ((norm_domain_interior_neighbourhood GN B y).2 (pre y by0)).
- apply: (@norm_class_open_restriction R T E NT N GT GN A D psi 2 da _ cpsi).
  move=> x dx; exact ((norm_domain_interior_neighbourhood GT D x).2 (inside x dx)).
- by move=> y [_ by0].
- rewrite same; apply/seteqP; split.
  + by move=> y hy; exact (conj hy hy.2).
  by move=> y [hy _].
move=> x dx; exact (norm_coordinate_cancel chart (@da _ dx)).
Qed.

(** Source for [aer_contact_group_derivatives]: blueprint
    eq:ct:group-budget. All derivatives are inherited from
    the ambient chart. *)
Theorem aer_contact_group_derivatives :
    [ /\ norm_class GT GO D M0 1%N,
      (forall y, B y -> has_norm_differential N NT B phi y (C0 y)) &
      forall z, D z -> has_norm_differential NT N D psi z (M0 z) ].
Proof.
have [op _ _] := aer_contact_group_coordinates.
have inside x (dx : D x) := (norm_domain_interior_neighbourhood GT D x).2
  (open_nbhs_nbhs (conj od dx)).
split.
- exact (@norm_class_open_restriction R T (Hom T E) NT (@euclidean_operator_norm R m n)
    GT GO A D M0 1 da inside cm).
- move=> y by0; apply: (norm_differential_restrict (@subIsetl _ _ _) _ (@dc y by0.1)).
  exact ((norm_domain_interior_neighbourhood GN B y).2 (open_nbhs_nbhs (conj op by0))).
move=> z dz; exact (norm_differential_restrict da (inside z dz) (@dm z (@da z dz))).
Qed.

(** Source for [aer_contact_group_regular]: blueprint
    eq:st:chart. Retain the full order for the signed estimate. *)
Lemma aer_contact_group_regular (j : nat) :
    norm_class GT GN A psi j -> norm_class GT GN D psi j.
Proof.
move=> reg.
apply: (@norm_class_open_restriction R T E NT N GT GN A D psi j da _ reg).
move=> x dx; exact ((norm_domain_interior_neighbourhood GT D x).2
  (open_nbhs_nbhs (conj od dx))).
Qed.

(** Source for [aer_contact_group_metric]: blueprint
    eq:ct:group-budget. Use the same constants on any smaller
    patch. A differential on an interior neighbourhood is
    also a differential on the original domain. *)
Lemma aer_contact_group_metric (K : set Y) (r A0 L0 : R) :
    aer_base_metric_bounds A M0 Q r A0 L0 -> K `<=` Q ->
    aer_base_metric_bounds D M0 K r A0 L0.
Proof.
move=> bounds sub; constructor.
- by move=> x kx; exact (aer_base_volume bounds (sub x kx)).
- by move=> x kx; exact (aer_base_lower bounds (sub x kx)).
- by move=> x kx; exact (aer_base_upper bounds (sub x kx)).
- move=> x kx d dd; exact (aer_base_second bounds (sub x kx)
    (norm_differential_enlarge da dd)).
move=> x kx d dd; exact (aer_base_first_volume bounds (sub x kx)
  (norm_differential_enlarge da dd)).
Qed.
End GroupCoordinates.
