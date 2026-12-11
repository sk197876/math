(** Federer (1969), 4.2.26, pp. 425, 426 and 431. An integral
    approximant can be chosen in an arbitrarily small closed
    neighbourhood of the support modulo nu, retaining convergence
    in a common compact Lipschitz neighbourhood retract. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  SmoothCompactSet EuclideanClosedSupportTube EuclideanClosedSupportTubeNorm
  CurrentCompactClosedTubeInside
  CurrentSpaces CurrentSupportGeometry CurrentSupportExtensionality
  CurrentMassSealed RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  IntegralCurrentAlgebra LipschitzNeighbourhoodRetractUP
  FlatChainsModNuCongruence FlatChainsModNuInterior FlatChainsModNuSize
  FlatChainsModNuRepresentative FlatChainsModNuRetract FlatChainsModNuMass
  FlatChainsModNuMassApprox NuDeformationApproximationSupportTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationApproximationSupportStep.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation EIndex := (smooth_compact_set hNX U).
Local Notation Int A x := (norm_domain_interior NX A x).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation CT := (@current_space R h2 n U hU m).
Local Notation IF := (@is_integral_flat_current R h2 n U hU m).
Local Notation IFIn E := (@is_integral_flat_current_supported_in R h2 n U hU
  m E).
Local Notation Intg E := (@is_integral_current_supported_in R h2 n U hU m E).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation sptnu := (@nu_support R h2 n U hU nu m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).
Local Notation Fnu E := (@nu_flat_size R h2 n U hU E nu m).
Variable E : EIndex.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT U
  (smooth_compact_carrier E).
Variable T : CT.
Hypothesis hT : IF T.
Hypothesis hTE : forall x, spt T x -> Int (smooth_compact_carrier E) x.

(** Source for [nu_deformation_support_approx_step]:
    combine the neighbourhood representative and retract
    monomorphism of Federer 4.2.26, p. 425 with the
    mass approximation of p. 426. This supplies one member
    of the paired sequences for (4.2.9) modulo nu on p. 431. *)
Theorem nu_deformation_support_approx_step (delta eta : R) :
  0 < delta -> 0 < eta ->
  exists P : CT, Intg E P /\ spt P `<=` tube (sptnu T) delta /\
    (Fnu E (P - T) <= eta%:E)%E /\ (M P <= Mnu T + eta%:E)%E /\
    (sptnu T = set0 -> P = 0).
Proof.
move=> hd hEta.
pose I := [set x | Int (smooth_compact_carrier E) x].
have hI : forall x, I x -> Int I x by move=> x; exact: nu_flat_interior_open.
have hSub : sptnu T `<=` I.
  move=> x hx; exact: hTE x
    (@federer_4_2_26_support_subset R h2 n U hU nu m T hT x hx).
have hCompact := @nu_deformation_support_compact R h2 n U hU nu m T hT.
pose J := @Build_smooth_compact_set R X NX hNX I (sptnu T) hSub hCompact.
have [b [hb hTube]] := @current_compact_closed_tube_inside_exists R n I hI J.
pose d := Num.min b delta.
have hd0 : 0 < d by rewrite /d lt_min hb hd.
have hdb : d <= b by rewrite /d ge_min lexx.
have hdd : d <= delta by rewrite /d ge_min lexx orbT.
have hTubeI : tube (sptnu T) d `<=` I.
  apply: subset_trans _ hTube.
  exact: euclidean_closed_support_tube_mono (fun x hx => hx) hdb.
have hTubeU : tube (sptnu T) d `<=` U.
  move=> x hx; apply: (smooth_compact_in_domain E).
  exact: (@norm_domain_interior_member R X NX hNX _ _ (hTubeI x hx)).
pose L := @Build_smooth_compact_set R X NX hNX U (tube (sptnu T) d)
  hTubeU (@euclidean_closed_support_tube_norm_compact R n (sptnu T) d hCompact).
have hdHalf : d / 2 < d by lra.
pose V := tube (sptnu T) (d / 2).
have hV : forall x, sptnu T x -> Int V x.
  move=> x hx.
  apply: (@nu_flat_tube_interior R n (sptnu T) 0 (d/2) x).
  - by rewrite divr_gt0 ?ltr0n.
  exact: (@euclidean_closed_support_tube_includes R n (sptnu T) 0
    (lexx _) x hx).
have [S [hS [hTS hSV]]] :=
  @federer_4_2_26_neighbourhood_representative R h2 n U hU nu m T V hT hV.
have hSL : forall x, spt S x -> Int (smooth_compact_carrier L) x.
  move=> x hx; apply: (@nu_flat_tube_interior R n (sptnu T) (d/2) d x hdHalf).
  exact: hSV x hx.
have hSE : forall x, spt S x -> Int (smooth_compact_carrier E) x.
  move=> x hx; apply: hTubeI.
  exact: (@norm_domain_interior_member R X NX hNX _ _ (hSL x hx)).
have hTE' : IFIn E T :=
  @federer_4_2_26_interior_integral_flat R h2 n U hU E m T hT hTE.
have hSE' : IFIn E S :=
  @federer_4_2_26_interior_integral_flat R h2 n U hU E m S hS hSE.
have hNull : Fnu E (T - S) = 0%E.
  have [H hH] := hTS.
  exact: (@nu_flat_retract_null R h2 n U hU nu E H m (T - S)
    hRet (integral_flat_current_subtract_supported hTE' hSE') hH).
have [P [hPL [hF hM]]] := @nu_mass_approx_step R h2 n U hU nu L m
  S eta hS hSL hEta.
have hLE : smooth_compact_carrier L `<=` smooth_compact_carrier E.
  move=> x hx.
  exact: (@norm_domain_interior_member R X NX hNX _ _ (hTubeI x hx)).
have hPE := @integral_current_compact_monotone R h2 n U hU L E hLE m P hPL.
have hPS : spt P `<=` tube (sptnu T) delta.
  move=> x hx.
  have hLx := @rectifiable_current_support R h2 n m U hU L P
    (integral_current_is_rectifiable_supported hPL) x hx.
  exact: (@euclidean_closed_support_tube_mono R n (sptnu T) (sptnu T)
    d delta (fun y hy => hy) hdd x hLx).
exists P; split; first exact hPE.
split; first exact hPS.
split.
- have e : P - T = - ((T - S) + (S - P)) by rewrite addrA subrK opprB.
  rewrite e (@nu_flat_size_opp R h2 n U hU E nu m).
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu E m _ _) _.
  rewrite hNull add0e.
  apply: le_trans (@nu_flat_size_mono R h2 n U hU nu L E m (S - P) hLE) _.
  exact hF.
- split.
  + by rewrite (@federer_4_2_26_mass_congruence R h2 n U hU nu m T S hTS).
  + move=> hEmpty.
    apply: (@current_empty_support_iff_zero R h2 n m U hU P).1.
    move: hPS; by rewrite hEmpty euclidean_closed_support_tube_empty.
Qed.
End NuDeformationApproximationSupportStep.
