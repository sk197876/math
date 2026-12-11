(** Federer (1969), 4.2.27, p. 432: the proposition of 4.2.27 for
    currents in an open subset U of R^n.  Federer states the proposition
    for R^n ([federer_4_2_27] in FlatChainLocalisation.v) and applies it,
    "combining this proposition with 4.1.28", to currents in an open
    subset U of R^n in the supplement to 4.1.31(2).  The proof
    [flat_chain_localisation_open] repeats the printed proof (see the
    header of FlatChainLocalisation.v) in U:
    (a) the slices of 4.2.1, p. 395, are used in U, through
        [flat_chain_localisation_open_superlevel_normal_ae];
    (b) 4.2.16(2), p. 413, is used through its transfer to U,
        [flat_chain_localisation_open_boundary_rectifiable]
        (FlatChainLocalisationTransfer.v).
    As in FlatChainLocalisation.v the weight is u(x) = max{0, rho -
    |x - a|} and Y need only be representable by integration. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingZero LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  TopologicalGroupUP
  SmoothCompactSet SmoothFunctionSupport FunctionalSupportUP
  MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry CurrentDegreeTransport
  SmoothCurrentExteriorDerivative CurrentContraction
  CurrentContractionSupport CurrentRepresentableSmoothProducts
  CurrentRepresentableDegreeTransport CurrentRepresentableLinear
  CurrentScalarBoundaryContraction CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassBasic CurrentFiniteMassRepresentation
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentSlicesUP
  CurrentSliceNormal CurrentSliceCutoff CurrentSliceCutoffIntegral
  NormalCurrentsUP NormalCurrentBoundary RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentMonotone
  IntegralCurrentUnionInclusions IntegralCurrentUnionGroups
  AdmissibleDeformationUP AdmissibleDeformationRectifiableIndex
  FlatChainApproximationDecomposition FlatChainLocalisation
  FlatChainLocalisationTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatChainLocalisationOpen.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation bd p T := (@current_boundary R h2 n p U hU T).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation repr p T :=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation normal p T := (@is_normal_current R h2 n U hU p T).
Local Notation rectifiable p T :=
  (@is_rectifiable_current R h2 n U hU p T).
Local Notation iflat p T := (@is_integral_flat_current R h2 n U hU p T).
Local Notation E0 := (@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0 := (@current_smooth_value R h2 n U hU 0%N).
Local Notation d0 := (@smooth_current_exterior_derivative R h2 n 0%N U hU).
Local Notation P k p := (@current_contraction R h2 n k p U hU).
Local Notation restrict p T hT A hA :=
  (@current_measurable_restriction R h2 n p U hU T hT A hA).

Variable w : X -> R.
Hypothesis hw : is_admissible_weight w.
Local Notation hc := (@admissible_weight_continuous R n w hw).
Local Notation Wr r := (@current_slice_strict_superlevel R n U w r).
Local Notation Vr r := (@current_slice_closed_sublevel R n U w r).

(** Source for [flat_chain_localisation_open_sublevel_support]:
    supporting lemma for "spt(X - Z) c R^n ~ U(a,r)", Federer 4.2.27,
    p. 432: the restriction of a current in U to {x: w(x) <= r} is
    supported in that set (4.1.7, p. 356). *)
Lemma flat_chain_localisation_open_sublevel_support p (S : C p)
    (hS : repr p S) (r : R) :
  spt p (restrict p S hS (Vr r)
    (@current_slice_closed_sublevel_measurable R h2 n U hU w hc p S
      hS r)) `<=` [set x | w x <= r].
Proof.
move=> x hx; rewrite /=; case: (leP (w x) r)=> // hlt.
exfalso; apply: hx.2.
exists [set y | r < w y]; split; last exact: hlt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R r)).
- move=> phi hPhi.
  apply: current_measurable_restriction_test_outside=> z hz.
  have hUpper : r < w (set_val z) := hPhi _ hz.
  move=> hle; have := lt_le_trans hUpper hle; by rewrite ltxx.
Qed.

(** Source for [flat_chain_localisation_open_superlevel_normal_ae]:
    supporting lemma for "We apply 4.2.1 with u(x) = |x - a| ... to
    obtain a number r such that ... M<S restricted alpha, u, r+> < oo",
    Federer 4.2.27, p. 432, in U: for a normal current N in U of
    positive degree, N restricted {x: w(x) > r} is normal for L^1
    almost all r, because d(N restricted {w > r}) = (dN) restricted
    {w > r} - <N, w, r+> (4.2.1, p. 395). *)
Lemma flat_chain_localisation_open_superlevel_normal_ae m (N : C m.+1)
    (hN : normal m.+1 N) :
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set r | forall hA, normal m.+1 (restrict m.+1 N hN.1.1 (Wr r) hA)].
Proof.
have hL := lebesgue_scalar_is_measure R.
have hFinite := @current_slice_plus_mass_finite_ae R h2 n m U hU w hw.2 N hN.
apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL _ _ _
  hFinite)=> r hr hA.
pose hu' := metric_local_lipschitz_continuous_whole
  (metric_lipschitz_is_local hw.2).
rewrite (Prop_irrelevance hA (@current_slice_strict_superlevel_measurable R
  h2 n U hU w hu' m.+1 N hN.1.1 r)).
pose K := @Build_smooth_compact_set R X NX hNX U (spt m.+1 N)
  (fun x hx => hx.1) hN.2.
split; last first.
  apply: (@current_support_compact_bound R h2 n m.+1 U hU K).
  exact: current_measurable_restriction_support_subset.
split; first exact: current_measurable_restriction_representable.
change (repr m (bd m (restrict m.+1 N hN.1.1 (Wr r)
  (@current_slice_strict_superlevel_measurable R h2 n U hU w hu' m.+1 N
    hN.1.1 r)))).
have e : bd m (restrict m.+1 N hN.1.1 (Wr r)
    (@current_slice_strict_superlevel_measurable R h2 n U hU w hu' m.+1 N
      hN.1.1 r)) =
  restrict m (bd m N) hN.1.2 (Wr r)
    (@current_slice_strict_superlevel_measurable R h2 n U hU w hu' m
      (bd m N) hN.1.2 r) -
  @current_slice_plus R h2 n m U hU w hu' N hN.1.1 hN.1.2 r.
  by rewrite /current_slice_plus opprB addrC subrK.
rewrite e; apply: represented_current_difference.
- exact: current_measurable_restriction_representable.
- exact: current_finite_mass_representation hr.
Qed.

(** Source for [flat_chain_localisation_open_ball_complement]:
    supporting lemma for "a notin spt(X - Y)", Federer 4.2.27, p. 432,
    in U: the complement of the support of a current in U contains an
    open ball about each of its points in U (4.1.1, p. 344). *)
Lemma flat_chain_localisation_open_ball_complement p (T : C p) (a : X) :
  U a -> ~ spt p T a -> exists rho : R, 0 < rho /\
    forall x, NX (x - a) < rho -> ~ spt p T x.
Proof.
move=> hUa ha.
have [W [[hWopen hW] hWa]] : exists W,
    @smooth_functional_annihilation_open R X _ NX hNX U _
      (@current_test_value R h2 n U hU p)
      (@current_value R h2 n U hU p T) W /\ W a.
  by apply: contrapT=> hNo; apply: ha; split.
have [rho [hrho hBall]] : norm_domain_interior NX W a.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W a).2.
  exact: open_nbhs_nbhs.
exists rho; split=> // x hx [_ hNot]; apply: hNot.
exists W; split; first by split.
by have := hBall (x - a) hx; rewrite addrC subrK.
Qed.
End FlatChainLocalisationOpen.

Section FlatChainLocalisationOpenTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation bd p T := (@current_boundary R h2 n p U hU T).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation repr p T :=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation normal p T := (@is_normal_current R h2 n U hU p T).
Local Notation rectifiable p T :=
  (@is_rectifiable_current R h2 n U hU p T).
Local Notation iflat p T := (@is_integral_flat_current R h2 n U hU p T).
Local Notation E0 := (@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0 := (@current_smooth_value R h2 n U hU 0%N).
Local Notation d0 := (@smooth_current_exterior_derivative R h2 n 0%N U hU).
Local Notation P k p := (@current_contraction R h2 n k p U hU).
Local Notation restrict p T hT A hA :=
  (@current_measurable_restriction R h2 n p U hU T hT A hA).
Local Notation u a rho := (flat_chain_localisation_weight a rho).

(** Source for [flat_chain_localisation_open]: Federer 4.2.27, p. 432,
    the proposition for currents in an open subset U of R^n, as used in
    the supplement to 4.1.31(2) ("Combining this proposition with
    4.1.28"): if X in F_m(U), a in U, Y is a current in U representable
    by integration and a notin spt(X - Y), then there exists Z in
    R_m(U) with spt(X - Z) disjoint from an open ball about a; in
    particular a notin spt(X - Z).  The proof is the printed one, with
    the adjustments listed in the header. *)
Theorem flat_chain_localisation_open (m : nat) (Xc Y : C m) (a : X) :
  iflat m Xc -> repr m Y -> U a -> ~ spt m (Xc - Y) a ->
  exists r : R, 0 < r /\ exists Z : C m, rectifiable m Z /\
    forall x, spt m (Xc - Z) x -> r <= NX (x - a).
Proof.
move=> [K' [R0 [S0 [hR0 [hS0 eX]]]]] hY hUa ha.
have [rho [hrho hBall]] :=
  @flat_chain_localisation_open_ball_complement R h2 n U hU m _ a hUa ha.
have [hu hu1] := @flat_chain_localisation_weight_admissible R n a rho.
pose w := u a rho.
pose hc := @admissible_weight_continuous R n w hu.
(* the cutoff alpha *)
have hp4 : rho / 4 < rho / 2 by lra.
have hB : forall x, spt m (Xc - Y) x -> w x < rho / 4.
  move=> x hx; have hFar : rho <= NX (x - a).
    by rewrite leNgt; apply/negP=> hlt; exact: hBall x hlt hx.
  have -> : w x = 0.
    by rewrite /w /flat_chain_localisation_weight max_l //; lra.
  lra.
have [alpha [c [d [hpc [hcd [hda [hSupp [hOne hDer]]]]]]]] :=
  @current_slice_cutoff_alpha_exists R h2 n U hU w hc
    (spt m (Xc - Y)) (rho / 4) (rho / 2) hp4 hB.
have hDisj : forall x, spt m (Xc - Y) x ->
    ~ smooth_function_support hNX U ev0 alpha x.
  move=> x hx hS; have := hSupp x hS; rewrite /=.
  have := hB x hx; lra.
have hXY : P 0%N m alpha (Xc - Y) = 0 :=
  @current_slice_contraction_disjoint_coefficient_support R h2 n U hU
    0%N m alpha (Xc - Y) hDisj.
(* S restricted alpha is normal *)
have hR0X : repr m R0 :=
  current_finite_mass_representation (rectifiable_current_finite_mass hR0).
have hS0X : repr m.+1 S0 :=
  current_finite_mass_representation (rectifiable_current_finite_mass hS0).
pose Y0 := @current_degree_transport R h2 n U hU (0 + m).+1 (1 + m)
  (esym (addSn 0 m)) S0.
pose N := P 0%N m.+1 alpha S0.
have hBdS0 : bd m S0 = Xc - R0 by rewrite eX [R0 + _]addrC addrK.
have hXa : P 0%N m alpha Xc = P 0%N m alpha Y.
  by apply/eqP; rewrite -subr_eq0 -linearB /= hXY.
have hBdN : bd m N =
    P 0%N m alpha Y - P 0%N m alpha R0 - P 1%N m (d0 alpha) Y0.
  rewrite /N (@current_scalar_boundary_contraction R h2 n m U hU S0 alpha).
  by rewrite hBdS0 linearB /= hXa.
have hYa := @current_contraction_represented R h2 n 0%N m U hU alpha Y hY.
have hR0a := @current_contraction_represented R h2 n 0%N m U hU alpha R0
  hR0X.
have hDerR := @current_contraction_represented R h2 n 1%N m U hU
  (d0 alpha) Y0 (@represented_current_degree_transport R h2 n U hU
    (0 + m).+1 (1 + m) (esym (addSn 0 m)) S0 hS0X).
have hN : normal m.+1 N.
  split.
  - split; first exact: (@current_contraction_represented R h2 n 0%N m.+1
      U hU alpha S0 hS0X).
    change (repr m (bd m N)).
    rewrite hBdN.
    exact: represented_current_difference (represented_current_difference
      hYa hR0a) hDerR.
  - apply: (@current_support_compact_bound R h2 n m.+1 U hU K').
    apply: subset_trans (@current_contraction_support_subset R h2 n 0%N m.+1
      U hU alpha S0) _.
    exact: rectifiable_current_support hS0.
(* the level s, by 4.2.1 *)
have hAE := @flat_chain_localisation_open_superlevel_normal_ae R h2 n U hU w
  hu m N hN.
have hp2 : rho / 2 < rho by lra.
have [s [hs1 hs2 hNs]] := flat_chain_approximation_ae_point hAE hp2.
have hs0 : 0 <= s by lra.
(* S restricted {w > s} *)
have hAX := @current_slice_strict_superlevel_measurable R h2 n U hU w
  hc m.+1 S0 hS0X s.
pose S1 := restrict m.+1 S0 hS0X
  (@current_slice_strict_superlevel R n U w s) hAX.
have hAgree := @current_slice_cutoff_restriction_agreement R h2 n m U hU
  w hc S0 hS0X alpha hN.1.1 (rho / 2) s (ltW hs1) hOne
  (@current_slice_strict_superlevel_measurable R h2 n U hU w hc m.+1 N
    hN.1.1 s) hAX.
have hS1N : normal m.+1 S1 by rewrite /S1 -hAgree; exact: hNs.
have hS0R : rectifiable m.+1 S0 by exists K'.
have hO : @open XT [set y | s < w y] :=
  (@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R s).
have hS1R : rectifiable m.+1 S1 := @rectifiable_current_open_restriction R h2
  n U hU m.+1 S0 hS0X [set y | s < w y] hO hAX hS0R.
(* d S1 is rectifiable by 4.2.16(2) *)
have hBdR : rectifiable m (bd m S1) :=
  @flat_chain_localisation_open_boundary_rectifiable R h2 n U hU m S1 hS1N
    hS1R.
(* Z = R + d S1 *)
have hR0R : rectifiable m R0 by exists K'.
have hRSub := @rectifiable_current_union_subgroup R h2 n m U hU.
have hZR : rectifiable m (R0 + bd m S1) := subgroup_mul hRSub hR0R hBdR.
(* the support of X - Z *)
pose hVX := @current_slice_closed_sublevel_measurable R h2 n U hU w hc
  m.+1 S0 hS0X s.
pose S' := restrict m.+1 S0 hS0X
  (@current_slice_closed_sublevel R n U w s) hVX.
have hPart : forall z, @current_slice_strict_superlevel R n U w s z <->
    ~ @current_slice_closed_sublevel R n U w s z.
  move=> z; rewrite /current_slice_strict_superlevel
    /current_slice_closed_sublevel /=.
  split; first by move=> hz hle; move: hz; rewrite ltNge hle.
  by move=> hz; rewrite ltNge; apply/negP.
have eS0 : S0 = S1 + S' :=
  @current_measurable_restriction_complement_pair R h2 n m.+1 U hU S0
    hS0X _ _ hAX hVX hPart.
have eXZ : Xc - (R0 + bd m S1) = bd m S'.
  rewrite eX {1}eS0 linearD /=.
  by rewrite opprD addrACA subrr add0r addrC addKr.
have hS'spt : spt m.+1 S' `<=` [set x | w x <= s] :=
  @flat_chain_localisation_open_sublevel_support R h2 n U hU w hu m.+1 S0
    hS0X s.
exists (rho - s); split; first lra.
exists (R0 + bd m S1); split=> //.
move=> x; rewrite eXZ=> hx.
have hxs : w x <= s.
  exact: hS'spt x (@current_boundary_support_subset R h2 n m U hU S' x hx).
rewrite leNgt; apply/negP=> hlt.
have := (@flat_chain_localisation_weight_gt R n a rho s x hs0).2 hlt.
rewrite -/w; lra.
Qed.
End FlatChainLocalisationOpenTheorem.
