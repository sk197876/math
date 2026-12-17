(** Federer (1969), 4.3.18, p. 459. The trace on the
    time-zero plane retains the analytic dimension bound
    under projection to the spatial coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates FiniteDualDimension SetGermCentreMember
  NormBoundedLinearTopology EuclideanHomOperator HomSpaceTopology LipschitzUP
  SetGermUP SetGermExistence SetGermOrder SetGermContinuousPreimage SetGermBoundary
  AnalyticSetLocalDepth AnalyticVarietyGermUP FiniteAnalyticVarietyLinearPreimage
  GermVanishingSealed AnalyticDepthSealed AnalyticIdealDepthMonotonicity
  AnalyticChainLocalSupportHull AnalyticChainBlockTranslation
  AnalyticGermHigherDegreeNull AnalyticNullRepresentativeDepth IdealVarietyGermSealed
  HausdorffMeasure HausdorffLipschitzImages MeasureUP MeasureBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticLinearSectionDepth.
Variable R : realType.
Variables n p : nat.
Local Notation X i := (R_n R i).
Local Notation ip i := (@euclidean_inner_productP R i).
Local Notation N i := (inner_norm (ip i)).
Local Notation hN i := (inner_norm_real_norm (ip i)).
Local Notation T i := (Topological.clone (real_norm_metric_space (hN i)) _).
Local Notation I i := (inner_metric_space (ip i)).
Local Notation germ i := (@set_germ (T i) 0).
Local Notation ideal i := (@AnalyticSetIdeal.value R (X i) (N i) (hN i) 0).
Local Notation gdepth i := (@AnalyticDepth.value R (X i) (@euclidean_inner_product R i) (ip i) i
  (@coordinate_basis R i) (@coordinate_basisP R i) (dual_basis (@coordinate_basisP R i))).
Variables (e : Hom (X n) (X p)) (q : Hom (X p) (X n)).
Hypothesis hInv : forall x, q (e x) = x.

(** Source for [analytic_linear_section_local_depth]: the
    spatial projection in Federer 4.3.18, p. 459. The
    pullback of a finite analytic variety gives a variety
    on the section. The finite-stratum nullity from
    3.4.8(11), p. 327, and 2.10.11, p. 176, pass to the
    section. Apply 3.4.8(16), p. 328, to its local dimension. *)
Theorem analytic_linear_section_local_depth (S : set (X p)) (a : X n) m :
  S (e a) -> (@analytic_set_local_depth R p S (e a) <= m)%N ->
  (@analytic_set_local_depth R n (e @^-1` S) a <= m)%N.
Proof.
move=> ha hDepth.
pose S0 := @analytic_block_translate_set R p (e a) S.
have [hI [hVar hInc eDim]] := @analytic_chain_local_support_hull R p S (e a).
pose nu := @IdealVarietyGerm.value R (X p) (N p) (hN p) 0 (ideal p (germ p S0)) hI.
have [U [V [hU [hV eV]]]] := hVar.
have hVg : @is_analytic_variety_germ R (X p) (N p) (hN p) 0 (germ p V).
  by exists U,V; split=> //; split.
have hVd : (gdepth p (ideal p nu)<m.+1)%N by rewrite ltnS eDim.
have [O [eO hNull]] := @analytic_germ_higher_degree_null_representative R p nu m.+1 hVar hVd.
have hE : norm_bounded_linear (N n) (N p) e.
  exists (@euclidean_operator_norm R n p e); split.
  - exact: hom_operator_norm_nonnegative.
  - exact: hom_operator_norm_bound.
have hCont := @norm_bounded_linear_continuous R (X n) (X p) (N n) (N p) (hN n) (hN p) e hE.
have eE0 : e 0 = 0.
  change (hom_as_linear e 0 = 0); exact: linear0.
pose A := e @^-1` V.
pose D := e @^-1` O.
have hAg := @analytic_variety_germ_linear_preimage R (X n) (X p) (N n) (N p)
  (hN n) (hN p) e 0 0 V hE eE0 hVg.
have hQL : @is_metric_lipschitz_bound R (I p) (I n) setT q (@euclidean_operator_norm R p n q).
  split; first exact: hom_operator_norm_nonnegative.
  move=> x y _ _; rewrite !inner_metric_distanceE.
  change (N n (hom_as_linear q x-hom_as_linear q y) <= @euclidean_operator_norm R p n q * N p (x-y)).
  by rewrite -linearB; exact: hom_operator_norm_bound.
have hQnull := @hausdorff_lipschitz_image_bound R (I p) (I n) q
  (@euclidean_operator_norm R p n q) m.+1 hQL O.
have hDnull : @hausdorff_measure R (I n) m.+1 D = 0%E.
  have hm := @hausdorff_measure_is_measure R (I n) m.+1.
  have hSub : D `<=` q @` O.
    by move=> x hx; exists (e x); [exact: hx|exact: hInv].
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  have h := le_trans (@measure_mono R (I n) _ hm _ _ hSub) hQnull.
  by rewrite hNull mule0 in h.
have hSg : set_germ_subset (germ p S0) (germ p V) by rewrite eV.
have [U0 [hU0 [h00 hPart]]] := (@set_germ_subset_original (T p) 0 S0 V).1 hSg.
have hA0 : A 0.
  change (V (e 0)); rewrite eE0.
  apply: hPart h00.
  change (S (e a + 0)); by rewrite addr0.
have hG := @set_germ_continuous_preimage_equality (T n) (T p) e 0 0 O V hCont eE0
  (etrans eO (esym eV)).
have hDepthA := @analytic_null_representative_depth_bound R n (germ n A) D m hAg
  (@set_germ_centre_member_nonempty (T n) 0 A hA0) hG hDnull.
pose L := [set x : X n | (e @^-1` S) (a+x)].
have hPreSub : set_germ_subset (germ n L) (germ n A).
  apply/set_germ_subset_original.
  exists (e @^-1` U0); split.
  - exact: ((@continuousP (T n) (T p) e).1 hCont U0 hU0).
  split; first by change (U0 (e 0)); rewrite eE0.
  move=> x hx hX.
  have hY : S0 (e x).
    change (S (e a+e x)).
    change (S (hom_as_linear e (a+x))) in hx.
    by rewrite linearD in hx.
  exact: (@hPart (e x) hY hX).
rewrite /analytic_set_local_depth -/L.
have hBound := @analytic_variety_ideal_depth_monotone R (X n) (@euclidean_inner_product R n) (ip n)
  n (@coordinate_basis R n) (@coordinate_basisP R n) (dual_basis (@coordinate_basisP R n))
  (germ n L) (germ n A) hPreSub.
exact: leq_trans hBound hDepthA.
Qed.
End AnalyticLinearSectionDepth.
