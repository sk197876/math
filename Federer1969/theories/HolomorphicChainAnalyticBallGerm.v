(** Federer (1969), 4.3.19, p. 460. A holomorphic current
    restricted to a sufficiently small ball has an analytic
    extension to the real ambient space. The support dimension
    comes from 3.4.12, p. 339, and the cut from 4.2.28, p. 433. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed ComplexNormUP FiniteCoordinates
  StandardHermitianCoordinates ComplexEuclideanCoordinates HolomorphicCoordinateNorm
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws MetricOpenShrinking MetricClosedBalls
  CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentOpenRestrictionBoundary CurrentMeasurableRestriction CurrentSlicesUP IntegralCurrentClassesUP
  IntegralCurrentLocalClasses LocallyRectifiableCurrentRepresentation LocallyRectifiableCurrentOpenGerm
  AnalyticChainUP AnalyticChainGroup AnalyticSetLocalDepth AnalyticChainBlockCurrentGeometry AnalyticChainLocalBlockGroup
  AnalyticChainBallCutOnOpen AnalyticChainCompactExtension HolomorphicChainUP HolomorphicTangentRealCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainAnalyticBallGerm.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation c := (ComplexScalars.C R).
Local Notation X := (coordinate_space c n).
Local Notation Y := (R_n R (n+n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R (n+n))).
Local Notation YT := (real_norm_metric_space hN).
Local Notation Full := (@setT Y).
Local Notation hFull := (fun x : Y => fun _ : True => @norm_full_domain_interior R Y N x).
Local Notation v := (hom_as_linear (@complex_real_coordinate_hom R n)).
Local Notation u := (hom_as_linear (@complex_from_real_coordinate_hom R n)).
Local Notation C m := (@current_space R h2 (n+n) Full hFull m).
Local Notation spt m := (@current_support R h2 (n+n) Full hFull m).
Local Notation Ana m := (@is_analytic_chain R h2 (n+n) Full hFull m).
Local Notation Hol U m := (@is_holomorphic_chain R n h2 (@setT X) hFull U m).
Local Notation Spt m := (@holomorphic_chain_complex_support R n h2 (@setT X) hFull m).
Variable U : set X.
Local Notation W := (@holomorphic_chain_real_domain R n U).
Variable hW : forall x, W x -> norm_domain_interior N W x.
Local Notation Range := (fun (x : Y) (_ : W x) => (Logic.I : True)).
Local Notation res m := (@current_open_restriction R h2 (n+n) m W Full hW hFull Range).
Local Notation sptW m := (@current_support R h2 (n+n) W hW m).
Local Notation AnaW m := (@is_analytic_chain R h2 (n+n) W hW m).

(** Source for [holomorphic_restriction_boundary_condition]: supporting step
    for the boundary of the analytic ball cut in Federer 4.3.19, p. 460, using
    the holomorphic chain conditions of 4.2.29, p. 434. *)
Local Lemma holomorphic_restriction_boundary_condition d (P : C d) :
  @holomorphic_chain_boundary_free R n h2 (@setT X) hFull U d P ->
  @analytic_chain_boundary_condition R h2 (n+n) W hW d (res d P).
Proof.
case: d P=> [|j] P //= hP.
rewrite -current_open_restriction_boundary current_open_restriction_support.
by move=> x [hx hS]; exfalso; exact: (hP x hx) hS.
Qed.

(** Source for [holomorphic_chain_restriction_analytic]: the
    holomorphic current on U is a real analytic chain on U,
    as used in Federer 4.3.19, p. 460. *)
Lemma holomorphic_chain_restriction_analytic m (P : C (m+m)) :
  Hol U m P -> AnaW (m+m) (res (m+m) P).
Proof.
move=> [hU [_ [hRect [hBd hDep]]]].
have hWopen := @holomorphic_chain_real_domain_open R n U hU.
have hLoc := @locally_rectifiable_current_open_germ R h2 (n+n) (m+m) W hW hWopen P hRect.
split.
- exact: locally_rectifiable_current_is_integral_flat hLoc.
- move=> x hx.
  have e := @current_open_restriction_support R h2 (n+n) (m+m) W Full hW hFull Range P.
  have [hxU hxP] : W x /\ spt (m+m) P x by move: hx; rewrite e.
  have ex : v (u x) = x := @complex_from_real_coordinatesK R n x.
  have hCx : Spt (m+m) P (u x).
    by change (spt (m+m) P (v (u x))); rewrite ex.
  have hA := @holomorphic_support_real_depth_bound R n (Spt (m+m) P) (u x) m
    hCx (hDep (u x) hxU hCx).
  have e0 : u @^-1` Spt (m+m) P = spt (m+m) P.
    apply: funext=> y.
    have ey : v (u y) = y := @complex_from_real_coordinatesK R n y.
    by change (spt (m+m) P (v (u y)) = spt (m+m) P y); rewrite ey.
  rewrite e0 ex in hA.
  have hAg : sptW (m+m) (res (m+m) P) `<=` spt (m+m) P.
    by rewrite e; move=> y [_ hY].
  exact: (leq_trans (@analytic_block_local_depth_mono R (n+n) _ _ x hAg) hA).
- exact: (@holomorphic_restriction_boundary_condition (m+m) P hBd).
Qed.

(** Source for [holomorphic_chain_analytic_ball_germ]: the
    analytic ball restriction in the proof of Federer 4.3.19,
    p. 460, expressed as an exact current germ at its centre. *)
Theorem holomorphic_chain_analytic_ball_germ m (P : C (m+m)) b :
  Hol U m P -> U b ->
  exists Q : C (m+m), Ana (m+m) Q /\ ~ spt (m+m) (P-Q) (v b).
Proof.
move=> hP hb.
pose d := (m+m)%N.
pose a := (v b : YT).
have hU := hP.1.
have hWopen := @holomorphic_chain_real_domain_open R n U hU.
have eb : u (v b) = b := @complex_real_coordinatesK R n b.
have ha : W a by change (U (u (v b))); rewrite eb.
have [r [hr hK]] := @metric_open_contains_closed_ball R YT W a hWopen ha.
pose S := res d P.
have hAna := @holomorphic_chain_restriction_analytic m P hP.
pose hS := @locally_rectifiable_current_representable R h2 (n+n) d W hW S
  (@federer_4_2_28_locally_rectifiable R h2 (n+n) W hW d S hAna).
have [hCutAna [hCutInt [_ hCutOff]]] :=
  @analytic_chain_ball_cut_on_open R h2 (n+n) d W hW S hS a r hAna hr hK.
have [Q [hQA [_ hE]]] := @analytic_chain_compact_extension R h2 (n+n) W hW d _ hCutAna hCutInt.
exists Q; split=> // hSupp.
have hWsp : sptW d (res d (P-Q)) a.
  by rewrite current_open_restriction_support; split.
have eD : res d (P-Q) = S - res d Q.
  change (hom_as_linear (res d) (P-Q) = hom_as_linear (res d) P - hom_as_linear (res d) Q).
  by rewrite linearB.
have eCut := eq_trans eD (congr1 (fun Z => S-Z) hE).
rewrite eCut in hWsp.
have hOff := (hCutOff a hWsp).2.
apply: hOff.
by change (mdist a a < r); rewrite mdistxx.
Qed.
End HolomorphicChainAnalyticBallGerm.
