(** Federer (1969), 4.2.29, p. 435. Apply 3.4.12 to the
    original holomorphic hull of the support. All strata
    use one ball and their frontiers have zero Hausdorff
    measure in the boundary degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates RealNormUP NormMetric InnerNorm InnerMetric
  HermitianRealImaginary StandardHermitian HolomorphicCoordinateNorm
  ComplexNormUP
  ComplexEuclideanCoordinates NormClosureLaws HolomorphicSetLocalDepth
  HolomorphicVarietyGermUP FiniteHolomorphicVarietyUP
  FiniteHolomorphicVarietyBoundary
  HolomorphicGermVanishingSealed HolomorphicDepthSealed FiniteDualDimension
  HolomorphicIdealVarietyGermSealed HolomorphicLocalFiniteMass
  HolomorphicFiniteStratificationUP Federer3412UniformBalls
  SetGermUP SetGermOrder SetGermSealed SetGermLaws SetGermExistence
  SetGermBooleanOrder SetGermBoundary
  MeasureBasic MeasureAlmostBasic HausdorffMeasure HausdorffDimensionDrop
  FiniteNormCommonClosedBall HolomorphicChainSupportDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainLocalStrata.
Variable R : realType.
Variable n : nat.
Local Notation X := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) X).
Local Notation NX := (@holomorphic_coordinate_norm R n).
Local Notation hNX := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation Gm := (@set_germ_space XT 0).
Local Notation XI := (inner_metric_space (hermitian_real_inner_product
  (@standard_hermitian_productP R n))).
Local Notation e := (@coordinate_basis (ComplexScalars.C R) n).
Local Notation he := (@coordinate_basisP (ComplexScalars.C R) n).
Local Notation ideal := (@HolomorphicSetIdeal.value R X NX hNX 0).
Local Notation depth := (@HolomorphicDepth.value R X
  (@standard_hermitian_product R n)
  (@standard_hermitian_productP R n) n e he (dual_basis he)).
Local Notation dimG z := (depth (ideal z)).
Local Notation germ := (@set_germ XT 0).
Local Notation hull hI := (@HolomorphicIdealVarietyGerm.value R X NX hNX 0 _
  hI).
Local Notation shift a D := ([set x : X | D (a+x)]).
Local Notation ball r := ([set x : X | NX x < r]).
Local Notation cball r := ([set x : X | NX x <= r]).
Local Notation Strat alpha beta d U0 S0 mu V S G :=
  (@is_holomorphic_finite_stratification R n alpha beta d U0 S0 mu V S G).
Local Notation VarG := (@is_holomorphic_variety_germ R X NX hNX 0).
Local Notation H k := (@hausdorff_measure R XI k).

(** Source for [holomorphic_stratum_frontier_null]: the Hausdorff-null
  stratum boundary in the boundary degree, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma holomorphic_stratum_frontier_null Z m :
  VarG (germ Z) ->
  (germ Z = germ set0 \/ (dimG (germ Z) < m)%N) ->
  exists O : set X, @open XT O /\ O 0 /\ H (m+m).-1 (Z `&` O) = 0%E.
Proof.
move=> hVar [hz | hd].
- have [O [hO [hO0 eO]]] := (@set_germ_equality_original XT 0 Z set0).1 hz.
  exists O; split=> //; split=> //.
  by rewrite eO set0I (measure_empty (@hausdorff_measure_is_measure R XI
  (m+m).-1)).
pose d := dimG (germ Z).
have [O [hO [hO0 hMass]]] := @holomorphic_origin_local_finite_mass R n Z d
  hVar (leqnn d).
exists O; split=> //; split=> //.
apply: (@hausdorff_finite_mass_higher_degree_zero R XI (d+d) (m+m).-1
  (Z `&` O) _ hMass).
case: m hd=> [|k] // hdk.
have hle : (d <= k)%N := hdk.
rewrite addSn addnS /= ltnS.
exact (leq_add hle hle).
Qed.

(** Source for [holomorphic_chain_local_strata]: the common
    ball in Federer 4.2.29, p. 435, built from 3.4.12 for a
    support lying in a holomorphic hull of dimension at most m. *)
Theorem holomorphic_chain_local_strata m (D Z : set X) (a : X) :
  @open XT D -> D a -> Z a -> (@holomorphic_set_local_depth R n Z a <= m)%N ->
  exists (alpha : Gm) (d mu : nat) (V S G : 'I_mu -> set X) (rho : R),
    (d <= m)%N /\ 0 < rho /\
    Strat alpha (germ set0) d (shift a D) set0 mu V S G /\
    forall r, 0 < r -> r < rho ->
      cball r `<=` shift a D /\ (shift a Z `&` ball r) `<=` \bigcup_i S i /\
      (H (m+m)%N ((\bigcup_i S i) `&` ball r) < +oo)%E /\
      (forall i, H (m+m).-1 (G i `&` ball r) = 0%E) /\
      Strat alpha (germ set0) d (shift a D) set0 mu
        (fun _ => ball r) (fun i => ball r `&` S i) (fun i => ball r `&` G i).
Proof.
move=> hD haD haZ hDim.
have hDShift : @open XT (shift a D).
  exact: (@open_comp XT XT (fun x => a + x) D
    (fun x _ => @real_norm_metric_translate_continuous R XR NX hNX a x) hD).
have hD0 : shift a D 0 by change (D (a+0)); rewrite addr0.
have [hI [hVar [hSub hIdeal]]] := @holomorphic_chain_variety_hull R n (germ
  (shift a Z)).
pose alpha := hull hI.
pose d := dimG alpha.
have hd : (d <= m)%N by rewrite /d hIdeal; exact hDim.
have hNE : alpha <> germ set0.
  move=> eA; apply: (@holomorphic_set_translated_nonempty R n Z a haZ).
  apply: set_germ_subset_empty.
  by rewrite -eA.
have hEmpty := @finite_holomorphic_variety_domain_empty R X NX hNX
  (shift a D) hDShift.
have [mu [V [S [G [rho [hRho [hStrat hBalls]]]]]]] :=
  @federer_3_4_12_families_uniform_balls R n alpha (germ set0) d
    (shift a D) set0 hVar hNE (erefl d) hD0 hEmpty (erefl _).
have hCover := holomorphic_stratification_germ hStrat.
rewrite (@set_germ_complement_equation XT 0 _ _ _ (@SetGerms.laws XT 0))
  setC0 in hCover.
have [Y eY] := @set_germ_has_representative XT 0 alpha.
rewrite -eY (@set_germ_intersection_equation XT 0 _ _ _ (@SetGerms.laws XT 0))
  setIT eY in hCover.
have hSubS : set_germ_subset (germ (shift a Z)) (germ (\bigcup_i S i))
  by rewrite -hCover.
have [O [hO [hO0 hOS]]] := (@set_germ_subset_original XT 0 (shift a Z)
  (\bigcup_i S i)).1 hSubS.
have hVUnion : VarG (germ (\bigcup_i S i)) by rewrite -hCover.
have hdUnion : (dimG (germ (\bigcup_i S i)) <= m)%N by rewrite -hCover.
have [P [hP [hP0 hPM]]] := @holomorphic_origin_local_finite_mass R n
  (\bigcup_i S i) m hVUnion hdUnion.
have hGNull i : exists F : set X, @open XT F /\ F 0 /\ H (m+m).-1 (G i `&` F)
  = 0%E.
  apply: holomorphic_stratum_frontier_null.
  - exists (V i), (G i); split; first exact:
  (holomorphic_stratification_neighbourhoods hStrat i).2.1.
    by split; first exact: holomorphic_stratification_boundary_holomorphic
  hStrat i.
  case: (holomorphic_stratification_boundary_dimension hStrat i)=> hGi.
  - by left.
  right; exact: leq_trans hGi hd.
have [F hF] := choice hGNull.
pose N := shift a D `&` (O `&` P).
have hN : @open XT N := openI hDShift (openI hO hP).
have hN0 : N 0 := conj hD0 (conj hO0 hP0).
have [rho' [hRho' hCommon]] := @finite_norm_common_closed_ball R XR NX hNX
  [the finType of 'I_mu] N F hN hN0 (fun i => conj (hF i).1 (hF i).2.1).
pose r0 := Num.min rho rho'.
exists alpha, d, mu, V, S, G, r0.
split=> //; split; first by rewrite /r0 lt_min hRho hRho'.
split=> //.
move=> r hr; rewrite /r0 lt_min=> /andP [hr1 hr2].
have hSmall x : ball r x -> N x /\ forall i, F i x.
  move=> hx; exact: hCommon r hr hr2 x (ltW hx).
split; first by move=> x hx; exact: (hCommon r hr hr2 x hx).1.1.
split; first by move=> x [hx hxR]; exact: hOS x hx (hSmall x hxR).1.2.1.
split.
- apply: le_lt_trans _ hPM.
  apply: (@measure_mono R XI _ (@hausdorff_measure_is_measure R XI (m+m)%N)).
  by move=> x [hxS hxR]; split; [exact hxS | exact: (hSmall x hxR).1.2.2].
split; last exact: hBalls r hr hr1.
move=> i; apply: (@measure_null_subset R XI _
  (@hausdorff_measure_is_measure R XI (m+m).-1) _ _ _ (hF i).2.2).
by move=> x [hxG hxR]; split; [exact hxG | exact: (hSmall x hxR).2 i].
Qed.
End HolomorphicChainLocalStrata.
