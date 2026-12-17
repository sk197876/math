(** Federer (1969), 4.3.19, p. 460. In restricting a
    holomorphic current to the open domain of its support
    conditions, preserve local rectifiability in the sense
    of 4.1.24, pp. 380–381. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  MetricClosedBalls MetricOpenShrinking EuclideanNormClosedBalls NormBoundedLinearTopology
  TopologicalBorel SmoothCompactSet IsotropyGroupTopology
  CurrentDomain CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion CurrentLipschitzCompactImage
  CurrentOpenRestriction CurrentOpenRestrictionSupport CurrentMeasurableRestriction
  CurrentSlicesUP CurrentFiniteMassRepresentation
  AdmissibleDeformationRectifiableIndex RectifiableCurrentOpenNeighbourhood
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  AnalyticChainCutLocalSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocallyRectifiableCurrentOpenGerm.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation UT := (current_domain R n Full).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Hypothesis hUopen : @open XT U.
Local Notation Range := (fun (x : X) (_ : U x) => (Logic.I : True)).
Local Notation res := (@current_open_restriction R h2 n m U Full hU hFull Range).
Local Notation sptU := (@current_support R h2 n U hU m).
Local Notation Ball x r := (@metric_closed_ball R [the metricType R of XT] x r).

(** Source for [locally_rectifiable_current_open_germ]: the
    open-domain localization for the analytic ball cut of
    Federer 4.3.19, p. 460. A smaller cut of each rectifiable
    germ fixes the compact index within the restricted domain. *)
Theorem locally_rectifiable_current_open_germ (T : C) :
  @is_locally_rectifiable_current R h2 n Full hFull m T ->
  @is_locally_rectifiable_current R h2 n U hU m (res T).
Proof.
move=> hT x hx.
have [P [hP hOff]] := @hT x Logic.I.
have [rho [hR hIn]] := @metric_open_contains_closed_ball R XT U x hUopen hx.
pose r := rho/2.
have hr : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have hrR : r < rho by rewrite /r ltr_pdivrMr ?ltr0n //; lra.
pose O := [set y : XT | mdist (x : XT) y < r].
pose O' := [set y : XT | mdist (x : XT) y < rho].
have hO := @metric_open_ball_open R XT x r.
have hO' := @metric_open_ball_open R XT x rho.
have hK0 := @metric_closed_ball_closed R XT x r.
have hxO : O x by change (mdist (x:XT) x < r); rewrite mdistxx.
have hRep := @current_finite_mass_representation R h2 n m Full hFull P
  (rectifiable_current_is_flat_finite_mass hP).2.
pose A := [set z : UT | O (set_val z)].
have hA := @current_slice_borel_set_measurable R h2 n Full hFull m P hRep A
  (open_borel_set ((@continuousP UT XT set_val).1 (@set_type_val_continuous XT Full) O hO)).
pose Q := @current_measurable_restriction R h2 n m Full hFull P hRep A hA.
have hQ : Rect Q := @rectifiable_current_open_restriction R h2 n Full hFull m P hRep O hO hA hP.
have hCut := @analytic_chain_cut_interior_agreement R h2 n m Full hFull P hRep A hA O hO
  (fun _ hz => hz).
have hQC : spt Q `<=` Ball x r.
  have hAway z : A z -> (~` Ball x r) (set_val z) -> ~ spt P (set_val z).
    move=> hz hNot _; apply: hNot.
    by change (mdist (x : XT) (set_val z : XT) <= r); exact: ltW hz.
  have h := @analytic_chain_cut_local_support R h2 n m Full hFull P hRep A hA
    (~` Ball x r) (closed_openC hK0) hAway.
  by move=> y hy; apply: contrapT=> hNot; exact: (h y hy).2 hNot.
pose K := @Build_smooth_compact_set R X N hN Full (Ball x rho) (fun _ _ => Logic.I)
  (@euclidean_norm_closed_ball_compact R n x rho).
have hQK y : spt Q y -> norm_domain_interior N (smooth_compact_carrier K) y.
  move=> hy; apply: (@norm_domain_interior_neighbourhood R X N hN _ y).2.
  have hyO : O' y.
    change (mdist (x : XT) (y : XT) < rho).
    exact: (le_lt_trans (@hQC y hy) hrR).
  apply: (filterS _ (open_nbhs_nbhs (conj hO' hyO))).
  by move=> z hz; apply: ltW hz.
have hRK := @rectifiable_current_interior_index R h2 n Full hFull m K Q hQ hQK.
have hRU := @rectifiable_current_open_neighbourhood R h2 n m Full U hFull hU Range K hIn Q hRK.
exists (res Q); split; first by exists (@current_compact_index_in_open R n Full U K hIn).
rewrite -(linearB (hom_as_linear res)) current_open_restriction_support.
move=> [_ hX].
have hE : T-Q = (T-P)+(P-Q) by rewrite addrA subrK.
have hS := @current_support_linear_union R h2 n m Full hFull 1 (T-P) (P-Q).
rewrite scale1r -hE in hS.
case: (hS x hX)=> h; first exact: hOff h.
exact: (hCut x h).2 hxO.
Qed.
End LocallyRectifiableCurrentOpenGerm.
