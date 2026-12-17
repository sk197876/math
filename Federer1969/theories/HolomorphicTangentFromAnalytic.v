(** Federer (1969), 4.3.19, p. 460. The analytic tangent
    limit has zero boundary, and its support lies in the
    holomorphic homogeneous majorant of the set tangent cone. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed ComplexNormUP FiniteCoordinates
  StandardHermitianCoordinates ComplexEuclideanCoordinates HolomorphicCoordinateNorm
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentBoundary CurrentSupportExtensionality
  IntegralCurrentClassesUP IntegralCurrentLocalClasses FlatCurrentsUP
  AnalyticChainUP AnalyticChainLocalBlockGroup HolomorphicChainUP
  HolomorphicTangentRealCoordinates HolomorphicTangentSupportMajorant
  CurrentOrientedCone CurrentTangentRescaling CurrentTangentLocalFlat
  CurrentTangentFullLimit CurrentTangentConeSupport CurrentTangentBoundaryVanishing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicTangentFromAnalytic.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation c := (ComplexScalars.C R).
Local Notation X := (coordinate_space c n).
Local Notation Y := (R_n R (n+n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation YC := (@setT Y).
Local Notation XC := (@setT X).
Local Notation hFull := (fun x : Y => fun _ : True => @norm_full_domain_interior R Y N x).
Local Notation C d := (@current_space R h2 (n+n) YC hFull d).
Local Notation v := (hom_as_linear (@complex_real_coordinate_hom R n)).
Local Notation u := (hom_as_linear (@complex_from_real_coordinate_hom R n)).
Local Notation spt d := (@current_support R h2 (n+n) YC hFull d).
Local Notation Hol U m := (@is_holomorphic_chain R n h2 XC hFull U m).
Local Notation ComplexSupport d := (@holomorphic_chain_complex_support R n h2 XC hFull d).
Local Notation BFree U d := (@holomorphic_chain_boundary_free R n h2 XC hFull U d).
Local Notation Ana d := (@is_analytic_chain R h2 (n+n) YC hFull d).
Local Notation Loc d := (@is_locally_flat_current R h2 (n+n) d YC hFull).
Local Notation LocalIF d := (@is_locally_integral_flat_current R h2 (n+n) YC hFull d).
Local Notation Lim d b P Q := (@is_current_local_flat_limit_at_infinity R h2 (n+n) d
  (fun r hr => @current_tangent_rescale R h2 (n+n) d (v b) r hr P) Q).

(** Source for [holomorphic_tangent_boundary_free]: supporting step for the
    vanishing tangent boundary in Federer 4.3.19, p. 460, by boundary
    continuity from 4.3.16, p. 456. *)
Local Lemma holomorphic_tangent_boundary_free (U : set X) b d (P Q : C d) :
  U b -> BFree U d P -> Loc d P -> Loc d Q -> Lim d b P Q -> BFree XC d Q.
Proof.
case: d P Q=> [|j] P Q //= hb hBP hPL hQL hL x _.
have hbU : @holomorphic_chain_real_domain R n U (v b).
  have eb : u (v b) = b := @complex_real_coordinatesK R n b.
  by change (U (u (v b))); rewrite eb.
have eB := @current_tangent_limit_boundary_vanishes R h2 (n+n) j P Q (v b)
  hPL hQL (hBP (v b) hbU) hL.
rewrite eB.
exact: ((@current_empty_support_iff_zero R h2 (n+n) j YC hFull 0).2 erefl x).
Qed.

(** Source for [holomorphic_tangent_from_analytic]: the final
    support and boundary deductions of Federer 4.3.19, p. 460,
    using the tangent support inclusion of 4.3.16, p. 456,
    and the complex majorant of 3.4.11, p. 338. *)
Theorem holomorphic_tangent_from_analytic (U : set X) m (P Q : C (m+m)) b :
  U b -> ComplexSupport (m+m) P b -> Hol U m P ->
  Ana (m+m) Q -> Lim (m+m) b P Q ->
  Hol XC m Q /\ @is_oriented_current_cone R h2 (n+n) (m+m) Q.
Proof.
move=> hb hBP [hU [hSub [hRect [hBd hDep]]]] hQ hL.
have hPI : LocalIF (m+m) P := locally_rectifiable_current_is_integral_flat hRect.
have hPL : Loc (m+m) P := locally_integral_flat_current_is_locally_flat hPI.
have [hQI _ _] := hQ.
have hQL : Loc (m+m) Q := locally_integral_flat_current_is_locally_flat hQI.
have [hTan _] := @federer_4_3_16_full_limit_unique R h2 (n+n) (m+m) P Q (v b) hPI hQI hL.
have hCone := @federer_4_3_16_full_limit_cone R h2 (n+n) (m+m) P Q (v b) hL.
split; last exact hCone.
split; first exact: openT.
split; first exact: subset_refl.
split; first exact: (@federer_4_2_28_locally_rectifiable R h2 (n+n) YC hFull (m+m) Q hQ).
split; first exact: (@holomorphic_tangent_boundary_free U b (m+m) P Q hb hBd hPL hQL hL).
move=> z _ hZ.
apply: (@holomorphic_tangent_support_depth R n (ComplexSupport (m+m) P) (ComplexSupport (m+m) Q)
  b m hBP (hDep b hb hBP) _ z hZ).
move=> a ha.
have hS := @federer_4_3_16_tangent_support R h2 (n+n) (m+m) P Q (v b) hTan (v a) ha.
have e : u @^-1` ComplexSupport (m+m) P = spt (m+m) P.
  apply: funext=> y.
  have ey : v (u y) = y := @complex_from_real_coordinatesK R n y.
  by change (spt (m+m) P (v (u y)) = spt (m+m) P y); rewrite ey.
have hR := @holomorphic_tangent_from_real_coordinates R n (ComplexSupport (m+m) P) (v b) (v a).
have eb : u (v b) = b := @complex_real_coordinatesK R n b.
have ea : u (v a) = a := @complex_real_coordinatesK R n a.
rewrite e eb ea in hR.
exact (hR hS).
Qed.
End HolomorphicTangentFromAnalytic.
