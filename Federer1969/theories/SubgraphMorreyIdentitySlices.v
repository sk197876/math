(** Federer (1969), 4.5.15, p. 511. Apply the all-point
    slice theorem 4.3.10, pp. 447–448, to the identity
    map and the sum of the two exact variations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  SmoothCompactSet CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportIdentity
  CurrentFlatNorm NormalCurrentsUP FlatCurrentsUP LipschitzUP LipschitzBasic
  LipschitzConstantConstruction MetricClosedBalls TopologicalBorel
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  MeasureUP MeasureBasic MeasureRestriction MeasureAbsoluteContinuity MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral MeasureLpNorm
  MeasureDensity MeasureDensityNullSets RealTotalCharacteristicBounds DensityCharacteristicIntegral
  ScalarCountableEmbedding TotalScalarLpUP RealPower SummableRealFunctionUP
  MapSliceDefinition MapSliceSliceLaws MapSliceContinuity SliceTopComposition
  SliceHolderNormalVariation SliceHolderTheorem SliceTimeDegreeTransport
  SubgraphMorreyBallGrowth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyIdentitySlices.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space ip).
Local Notation Full := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation Id := (fun x : X => x).
Local Notation hId := (@slice_top_inclusion_lipschitz R n Full).
Local Notation C d := (@current_space R h2 n Full hU d).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hL := (@euclidean_lebesgue_is_measure R n).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Variable K : smooth_compact_set hN Full.
Variable T : C n.
Hypothesis hTN : @normal_currents_supported_in R h2 n Full hU n K T.
Local Notation mu := (@slice_holder_normal_variation R h2 n n j Full hU T hTN.1 Id).
Local Notation FK := (@current_flat_norm R h2 n 0 Full hU K).
Local Notation Flat := (@is_flat_current_supported_in R h2 n 0 Full hU K).
Local Notation hTF := (@map_slice_normal_flat R h2 n Full hU n K T hTN).
Local Notation SliceAt P hP y A := (@is_map_slice_at R h2 n n 0 Full hU Id hId P hP y A).

Variable p : R.
Hypothesis hp : (n%:R : R) < p.
Variable g : X -> R.
Hypothesis hg : forall x, 0 <= g x.
Hypothesis hmg : is_measure_measurable_function Leb (total_scalar_function g).
Hypothesis hMu : mu = measure_with_density Leb (real_total_integrand g).
Variable D : R.
Hypothesis hD : 0 <= D.
Hypothesis hNorm :
  @measure_lp_norm R XI R^o Leb (fun x : R^o => `|x|) p (total_scalar_function g) =
    (real_power D p^-1)%:E.
Local Notation delta := (1-n%:R/p).
Local Notation gamma := (real_power (D/alpha) p^-1).
Local Notation beta := (real_power 2 (2-delta) * gamma / delta).

(** Source for [subgraph_morrey_identity_slices]: the
    variation-density and global ball estimate of Federer
    4.5.15, p. 511, and the original conclusion of 4.3.10,
    p. 448. The absolute continuity follows from the
    density with respect to Lebesgue measure in 2.4.10,
    p. 85. The least constant of the restriction of the
    identity to K is at most one by 2.2.7, p. 64. *)
Theorem subgraph_morrey_identity_slices :
  0 < delta /\ 0 <= beta /\
  exists A : X -> C 0,
    (forall y, SliceAt T (ex_intro _ K hTF) y (A y) /\ Flat (A y)) /\
    forall a b, (FK (A a-A b) <= (beta * real_power (N (a-b)) delta)%:E)%E.
Proof.
have hn : (0<n)%N by [].
have hn0 : (0<n%:R :> R) by rewrite ltr0n.
have hp0 : 0 < p := lt_trans hn0 hp.
have hd : 0 < delta by rewrite subr_gt0 ltr_pdivrMr ?mul1r.
have hRatio0 : 0 <= (n%:R : R)/p := divr_ge0 (ltW hn0) (ltW hp0).
have hd1 : delta <= 1 by rewrite lerBlDr lerDl.
have hBeta : 0 <= beta.
  apply: divr_ge0 (ltW hd).
  exact: (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _)).
split=> //; split=> //.
have hMeas := scalar_real_integrand_measurable hL hmg.
have hDensity := measure_with_density_laws Leb (real_total_integrand g).
have hBall (y : XT) r : 0 < r ->
    (mu (metric_closed_ball y r) <= (alpha * gamma * real_power r (n%:R-1+delta))%:E)%E.
  move=> hr.
  have [c [hIc hc]] := @subgraph_morrey_ball_growth R n hn p hp g hmg D hD hNorm
    (y : XI) r hr.
  have hB := euclidean_borel_measurable (closed_borel_set (@metric_closed_ball_closed R XI y r)).
  have hI := @measurable_density_subset_integral R XI Leb _ hL _
    (metric_closed_ball (y : XI) r) hDensity
    (@real_total_nonnegative_almost R XI Leb hL g hg) hMeas hB.
  have e := measure_integral_unique hI hIc.
  change (measure_with_density Leb (real_total_integrand g) (metric_closed_ball y r) = c%:E)
    in e.
  by rewrite hMu e lee_fin [alpha*gamma]mulrC; exact: (le_trans (ler_norm c) hc).
have hAC : is_absolutely_continuous_measure (measure_restrict mu setT) Leb.
  move=> S hS; rewrite /measure_restrict setTI hMu.
  exact: (@measure_density_null_set R XI Leb _ hL _ S hDensity hS).
have hB1 : @is_metric_lipschitz_bound R XT XT (smooth_compact_carrier K) Id 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite mul1r.
have [L hLeast] := least_metric_lipschitz_constant_exists (ex_intro _
  1 (conj ltr01 hB1)).
have hL0 := (least_metric_lipschitz_bound hLeast).1.
have hL1 := least_metric_lipschitz_minimal hLeast hB1.
have hPow := exprn_ile1 j hL0 hL1.
have [hAll hMod] := @federer_4_3_10 R h2 n j 0 Full hU K T hTN Id hId L hLeast
  setT openT gamma delta hd hd1 (fun y r hr _ => hBall y r hr) hAC.
pose Tb := @current_degree_transport R h2 n Full hU (0+j).+1 (0+n)
  (esym (addnS 0 j)) T.
pose hTb := (ex_intro _ K (@slice_time_flat_transport_supported R h2 n Full hU
  (0+j).+1 (0+n) (esym (addnS 0 j)) K T hTF) :
  @is_flat_current R h2 n (0+n) Full hU Tb).
pose A := @map_slice R h2 n n 0 Full hU Id hId Tb hTb.
have eT : Tb = T := current_degree_transport_identity _ _.
have hAtIrrel (P : C n) hP y S :
    P = T -> SliceAt P hP y S -> SliceAt T (ex_intro _ K hTF) y S.
  move=> e; subst P.
  exact: map_slice_at_proof_independent.
exists A; split.
- move=> y; have h := hAll y Logic.I.
  split; last exact: h.2.
  exact: (hAtIrrel Tb hTb y (A y) eT h.1).
- move=> a b; apply: (le_trans (hMod a b (fun _ _ => Logic.I))).
  rewrite lee_fin.
  have e : L^+j * real_power 2 (2-delta) * gamma / delta = L^+j * beta.
    by rewrite !mulrA.
  have h := ler_wpM2r (mulr_ge0 hBeta (real_power_nonnegative (N (a-b)) delta)) hPow.
  by rewrite mul1r mulrA in h; rewrite e.
Qed.
End SubgraphMorreyIdentitySlices.
