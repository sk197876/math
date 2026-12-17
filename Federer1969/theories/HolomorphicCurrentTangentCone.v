(** Federer (1969), 4.3.19, p. 460. Every holomorphic
    current has a holomorphic oriented tangent cone at each
    point of its open holomorphic domain. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed ComplexNormUP FiniteCoordinates
  ComplexEuclideanCoordinates HolomorphicCoordinateNorm
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentSupportGeometry TopologicalGroupUP CurrentDilation DeformationTheoremDilation
  HolomorphicChainUP HolomorphicChainGroup AnalyticCurrentTangentCone
  HolomorphicChainAnalyticBallGerm HolomorphicTangentFromAnalytic CurrentOrientedCone
  CurrentTangentRescaling CurrentTangentLocalFlat CurrentTangentGermLimit CurrentTangentLimitGermTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicCurrentTangentCone.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation c := (ComplexScalars.C R).
Local Notation X := (coordinate_space c n).
Local Notation Y := (R_n R (n+n)).
Local Notation d := (m+m)%N.
Local Notation N := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation Full := (@setT Y).
Local Notation hFull := (fun x : Y => fun _ : True => @norm_full_domain_interior R Y N x).
Local Notation C := (@current_space R h2 (n+n) Full hFull d).
Local Notation v := (hom_as_linear (@complex_real_coordinate_hom R n)).
Local Notation Hol U := (@is_holomorphic_chain R n h2 (@setT X) hFull U m).
Local Notation Support := (@holomorphic_chain_complex_support R n h2 (@setT X) hFull d).
Local Notation Cone := (@is_oriented_current_cone R h2 (n+n) d).
Local Notation Lim b P Q := (@is_current_local_flat_limit_at_infinity R h2 (n+n) d
  (fun r hr => @current_tangent_rescale R h2 (n+n) d (v b) r hr P) Q).

(** Source for [is_holomorphic_oriented_cone]: Federer
    4.3.19, p. 460. *)
Definition is_holomorphic_oriented_cone (Q : C) : Prop :=
  Hol (@setT X) Q /\ Cone Q.

(** Source for [federer_4_3_19]: the holomorphic tangent
    limit on p. 460. The boundary vanishes at the limit,
    and the tangent support lies in the complex homogeneous
    majorant from 3.4.11, p. 338. *)
Theorem federer_4_3_19 (U : set X) (P : C) b :
  Hol U P -> U b -> exists Q : C, is_holomorphic_oriented_cone Q /\ Lim b P Q.
Proof.
move=> hP hb; case: (pselect (Support P b))=> hbP; last first.
- exists 0; split.
    split.
      exact (subgroup_unit (@federer_4_2_29_holomorphic_chain_subgroup R n m h2
        (@setT X) hFull (@setT X) openT (@subset_refl _ _))).
    by move=> r hr; exact: deformation_dilation_zero.
  apply: (@current_tangent_rescale_germ_limit R h2 (n+n) d P 0 0 (v b)).
    by rewrite subr0.
  move=> r hr; exact: current_tangent_rescale_zero.
have hW := @holomorphic_chain_real_domain_interior R n U hP.1.
have [S [hS hGerm]] := @holomorphic_chain_analytic_ball_germ R h2 n U hW m P b hP hb.
have [Q [[hQ _] hLS]] := @federer_4_3_18 R h2 (n+n) d S (v b) hS.
have hLP := @current_tangent_limit_germ_transfer R h2 (n+n) d (v b) P S Q hGerm hLS.
have [hHQ hCone] := @holomorphic_tangent_from_analytic R h2 n U m P Q b hb hbP hP hQ hLP.
by exists Q; split=> //; split.
Qed.
End HolomorphicCurrentTangentCone.
