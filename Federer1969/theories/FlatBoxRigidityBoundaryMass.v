(** Federer (1969), 4.2.3, p. 399, second proposition, first
    step: if X in F_m(R^m), M(X)<oo and spt(boundary X) lies in
    Bdry W for the open box W, then M(boundary X)<oo. Federer
    chooses w in W, a level s with 0<s<u(w) and
    M[boundary(X restricted H)]<oo by 4.2.1, where H={u>s}, and
    the retraction psi of R^m minus {w} onto Bdry W; then
    psi#(X restricted to the complement of H)=0 because its
    support lies in Bdry W, and boundary X=psi#(boundary X)=
    psi#boundary(X restricted H) by 4.1.15. Here w is the centre
    of W, u(x)=-nu(x-w) for the gauge nu of W-w (any Lipschitzian
    u serves in Federer's argument), and psi is replaced by its
    globally Lipschitzian truncation, which has the same values
    on the complement of H. The vanishing of the top-dimensional
    flat current supported in the null set Bdry W is 4.1.18. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology num_normedtype lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormOpenTopology NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness InnerMetric GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity CurrentDomain CurrentSpaces CurrentBoundary
  SmoothCompactSet SmoothTestSpaces FlatCurrentsUP CurrentLocallyFlatBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction CurrentSlicesUP
  CurrentSliceFlatLength CurrentSupportLocalTest CurrentLipschitzCompactImage
  CurrentCompactLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentFlatPushforwardZero CurrentNormalLipschitzMassBound
  CurrentTopFlatNullSupport CurrentSliceMonotoneIntegral
  CurrentSliceCutoffIntegral
  EuclideanOpenCoordinateBoxUP ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry EuclideanLebesgueBoxes EuclideanLebesgueDimensions
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral
  MeasureFiniteUpperApproximant PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci LebesgueScalarMeasure
  ExtendedRealOrderTopology FlatCurrentUnion FlatBoxRigidityRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [flat_box_upper_integral_finite_point]: a function
    with finite upper integral over ]a,b[, a<b, is finite at some
    r in ]a,b[; used to choose the level s in Federer 4.2.3,
    p. 399, from the integral estimate of 4.2.1. *)
Lemma flat_box_upper_integral_finite_point (R : realType) (F : R -> \bar R)
    (a b : R) : a < b ->
  (measure_subset_upper_integral (@lebesgue_scalar_measure R) `]a, b[
    (partial_function_total F) < +oo)%E ->
  exists r, a < r < b /\ (F r < +oo)%E.
Proof.
move=> hab hFinite.
have hAE := finite_upper_integral_below_infinity_almost
  (lebesgue_scalar_is_measure R) hFinite.
apply: contrapT=> hNone.
have hSub : `]a, b[ `<=` ~` partial_extended_below_infinity_locus
    (partial_function_zero_extension (0 : extended_real_line R) `]a, b[
      (partial_function_total F)).
  move=> r hr [y [hy hlt]].
  apply: hNone; exists r; split; first by move: hr; rewrite /= in_itv.
  move/partial_function_zero_extension_graph: hy=> [[_ hy]|[hNot _]] //.
  by rewrite -hy in hlt.
have hNull := measure_null_subset (lebesgue_scalar_is_measure R) hSub hAE.
rewrite lebesgue_scalar_open_interval ?ltW // in hNull.
by move: hNull=> /eqP; rewrite eqe subr_eq0 gt_eqF.
Qed.

Section FlatBoxRestrictionSupport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Variable A : set UT.
Hypothesis hA : measure_measurable
  (@NormalisedCurrent.measure R h2 n m U hU T hT) A.

(** Source for [flat_box_restriction_support_closed]: the support
    of T restricted to A lies in every closed set containing A,
    supporting Federer 4.2.3, pp. 399–400. *)
Lemma flat_box_restriction_support_closed (D : set X) :
  @closed XT D -> (forall z : UT, A z -> D (set_val z)) ->
  @current_support R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT A hA) `<=` D.
Proof.
move=> hD hAD x hx; apply: contrapT=> hxD.
have [phi [hphi hNonzero]] := @current_support_local_nonzero_test R h2 n m U hU
  (@current_measurable_restriction R h2 n m U hU T hT A hA) x (~` D) hx
  (closed_openC hD) hxD.
apply: hNonzero.
apply: current_measurable_restriction_test_outside=> z hz hAz.
exact: (hphi _ hz) (hAD z hAz).
Qed.
End FlatBoxRestrictionSupport.

Section FlatBoxBoundaryMass.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R m FullX).
Local Notation C j := (@current_space R h2 m FullX hFullX j).
Local Notation spt j := (@current_support R h2 m FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 m j FullX hFullX).
Local Notation M j := (@CurrentMass.value R h2 m j FullX hFullX).
Local Notation Flat j := (@is_flat_current R h2 m j FullX hFullX).
Variables a b : X.
Variable W : set X.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.

Let w : X := 2^-1 *: (a + b).
Let hab i : a i < b i := hW.1 i.
Let hw i : w i = (a i + b i) / 2.
Proof. by rewrite /w !ffunE mulrC. Qed.
Let haw i : a i < w i.
Proof. by rewrite hw; have := hab i; lra. Qed.
Let hwb i : w i < b i.
Proof. by rewrite hw; have := hab i; lra. Qed.
Local Notation nu := (box_boundary_gauge a b w).
Let delta : R := \big[Num.min/1]_(i < m) ((b i - a i) / 2).
Let D : R := \big[Num.max/0]_(i < m) ((b i - a i) / 2).
Let hdelta : 0 < delta.
Proof.
apply/bigmin_gtP; split=> [|i _]; first exact: ltr01.
by have := hab i; lra.
Qed.
Let hdb i : delta <= b i - w i.
Proof.
rewrite /delta; apply: le_trans.
  exact: (bigmin_le 1 i (fun j => (b j - a j) / 2)).
by rewrite /= hw; have := hab i; lra.
Qed.
Let hda i : delta <= w i - a i.
Proof.
rewrite /delta; apply: le_trans.
  exact: (bigmin_le 1 i (fun j => (b j - a j) / 2)).
by rewrite /= hw; have := hab i; lra.
Qed.
Let hDb i : b i - w i <= D.
Proof.
rewrite /D; apply: le_trans; last first.
  exact: (le_bigmax 0 (fun j => (b j - a j) / 2) i).
by rewrite /= hw; have := hab i; lra.
Qed.
Let hDa i : w i - a i <= D.
Proof.
rewrite /D; apply: le_trans; last first.
  exact: (le_bigmax 0 (fun j => (b j - a j) / 2) i).
by rewrite /= hw; have := hab i; lra.
Qed.
Let hD0 : 0 <= D.
Proof.
rewrite /D; apply: le_trans; last first.
  exact: (le_bigmax 0 (fun j => (b j - a j) / 2) ord0).
by rewrite /=; have := hab ord0; lra.
Qed.

(** Source for [flat_box_boundary_gauge]: nu(x-w)=1 exactly on
    Bdry W=Clos W minus W, Federer 4.2.3, p. 399. *)
Lemma flat_box_boundary_gauge (x : X) :
  (@closure XT W `\` W) x <-> nu (x - w) = 1.
Proof.
rewrite (proper_coordinate_box_closure hW).
split.
- move=> [hC hNotW].
  have hle : nu (x - w) <= 1.
    by apply/(box_boundary_gauge_le1 haw hwb); exact: hC.
  apply/eqP; rewrite eq_le hle /=; rewrite leNgt; apply/negP=> hlt.
  by apply: hNotW; apply/(hW.2 x); apply/(box_boundary_gauge_lt1 haw hwb).
- move=> h1; split.
    by apply/(box_boundary_gauge_le1 haw hwb); rewrite h1.
  move/(hW.2 x)/(box_boundary_gauge_lt1 haw hwb); by rewrite h1 ltxx.
Qed.

Let u (x : X) : R := - nu (x - w).

Let hLipBound : @is_metric_lipschitz_bound R XT (real_line_metric R) setT u
  delta^-1.
Proof.
split; first by rewrite invr_ge0 ltW.
move=> x y _ _; rewrite real_line_metric_distanceE real_norm_metric_distanceE.
have h1 := box_boundary_gauge_lipschitz haw hwb hdelta hdb hda (x - w) (y - w).
have h2' := box_boundary_gauge_lipschitz haw hwb hdelta hdb hda (y - w) (x - w).
have hxy : x - w - (y - w) = x - y by rewrite opprB addrA subrK.
have hyx : y - w - (x - w) = - (x - y) by rewrite opprB addrA subrK opprB.
rewrite hxy in h1; rewrite hyx (real_seminorm_negate hNX.1) in h2'.
rewrite /u opprK addrC mulrC; rewrite ler_norml; apply/andP; split; lra.
Qed.

Let hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u :=
  metric_lipschitz_of_bound hLipBound.

Let hu : continuous (u : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).

Let hIdBound : @is_metric_lipschitz_bound R XT XT setT (fun x => x) 1.
Proof. by split=> [|x y _ _]; rewrite ?ler01 ?mul1r. Qed.

Let hIdLocal : @is_locally_metric_lipschitz R XT XT FullX (fun x => x) :=
  metric_lipschitz_is_local (metric_lipschitz_of_bound hIdBound).

Let hFullImage (x : X) (_ : FullX x) : FullX x := Logic.I.

(** Source for [flat_box_boundary_finite_mass]: the first
    assertion in the proof of the second proposition of
    Federer 4.2.3, p. 399: M(boundary X)<oo whenever X in
    F_m(R^m), M(X)<oo and spt(boundary X) lies in Bdry W. *)
Theorem flat_box_boundary_finite_mass (X0 : C m) (hFlat : Flat m X0)
    (hMass : (M m X0 < +oo)%E)
    (hBd : spt k (bd k X0) `<=` @closure XT W `\` W) :
  (M k (bd k X0) < +oo)%E.
Proof.
have [K hK] := hFlat.
pose hX := current_finite_mass_representation hMass.
have hCompact : compact [set x : XT | spt m X0 x].
  exact: (@flat_supported_current_compact R h2 m m FullX hFullX K X0 hK).
have hSup : (ereal_sup [set (u x)%:E | x in [set x | spt k (bd k X0) x]] <
    (- (3 / 4))%:E)%E.
  apply: (@le_lt_trans _ _ (-1)%:E); last by rewrite lte_fin; lra.
  apply: ge_ereal_sup=> _ [x hx <-]; rewrite lee_fin /u.
  by rewrite ((flat_box_boundary_gauge x).1 (hBd x hx)).
have hInt := @current_slice_cutoff_mass_integral R h2 m k FullX hFullX u hLip
  X0 hMass hCompact (- (3 / 4)) (- (1 / 2)) hSup.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 m m FullX hFullX X0 hX)).
have hTotal := @current_represented_mass_total R h2 m m FullX hFullX X0 hX.
have hFin := le_lt_trans hInt _.
have hRight : forall S, ((metric_lipschitz_constant hLip)%:E *
    @NormalisedCurrent.measure R h2 m m FullX hFullX X0 hX S < +oo)%E.
  move=> S.
  have hS := @measure_mono R UT _ hm S setT (subsetT _).
  have hSfin : @NormalisedCurrent.measure R h2 m m FullX hFullX X0 hX S
      \is a fin_num.
    rewrite ge0_fin_numE ?(measure_nonnegative hm) //.
    by apply: le_lt_trans hS _; rewrite -hTotal.
  have : ((metric_lipschitz_constant hLip)%:E *
      @NormalisedCurrent.measure R h2 m m FullX hFullX X0 hX S)%E
      \is a fin_num.
    by rewrite fin_numM.
  by rewrite fin_numE ltey=> /andP [].
have hab0 : - (3 / 4) < - (1 / 2) :> R by lra.
have [r [/andP [hr1 hr2] hFr]] := flat_box_upper_integral_finite_point hab0
  (hFin _ (hRight _)).
pose A := @current_slice_strict_superlevel R m FullX u r.
pose B := @current_slice_closed_sublevel R m FullX u r.
pose hA := current_slice_strict_superlevel_measurable hu hX r.
pose hB := current_slice_closed_sublevel_measurable hu hX r.
pose SA := @current_measurable_restriction R h2 m m FullX hFullX X0 hX A hA.
pose SB := @current_measurable_restriction R h2 m m FullX hFullX X0 hX B hB.
have hPair : X0 = SA + SB.
  apply: (@current_measurable_restriction_complement_pair R h2 m m FullX hFullX
    X0 hX A B hA hB)=> x; rewrite /A /B /current_slice_strict_superlevel.
  by rewrite /current_slice_closed_sublevel /= ltNge; split=> /negP.
have hSAF : Flat m SA.
  exists K; exact: (@flat_summable_measurable_restriction_supported R h2 m m
    FullX hFullX K X0 hX hMass hK A hA).
have hSBF : Flat m SB.
  exists K; exact: (@flat_summable_measurable_restriction_supported R h2 m m
    FullX hFullX K X0 hX hMass hK B hB).
pose c := - r.
have hc : 0 < c by rewrite /c; lra.
have hc1 : c <= 1 by rewrite /c; lra.
pose psi := box_boundary_truncated_retraction a b w c.
have hPsiLocal : @is_locally_metric_lipschitz R XT XT FullX psi.
  exact: metric_lipschitz_is_local (metric_lipschitz_of_bound
    (box_boundary_truncated_retraction_lipschitz haw hwb hdelta hdb hda hDb hDa
      hc hD0)).
pose push j := @CurrentFlatLipschitzPushforward.value R h2 m m j FullX FullX
  hFullX hFullX psi hFullImage hPsiLocal.
have hLaws j := @CurrentFlatLipschitzPushforward.laws R h2 m m j FullX FullX
  hFullX hFullX psi hFullImage hPsiLocal.
have hNullBoundary : @euclidean_lebesgue_measure R m
    (@closure XT W `\` W) = 0%E.
  rewrite (proper_coordinate_box_closure hW).
  exact: proper_coordinate_box_null_boundary hW.
have hPushB : push m SB hSBF = 0.
  apply: current_top_flat_null_support; first exact: (hLaws m SB hSBF).1.
  apply: (@measure_null_subset R _ (@euclidean_lebesgue_measure R m)
    (euclidean_lebesgue_is_measure R m) _ _ _ hNullBoundary)=> y hy.
  have [x hx <-] := @current_flat_lipschitz_pushforward_support R h2 m m m
    FullX FullX hFullX hFullX psi hFullImage hPsiLocal SB hSBF y hy.
  have hClosed : @closed XT [set z : X | u z <= r].
    exact: (@continuous_closedP XT (real_line_metric R) u).1 hu _
      (@closed_le R r).
  have hxr : u x <= r.
    apply: (@flat_box_restriction_support_closed R h2 m m FullX hFullX X0 hX B
      hB _ hClosed _ x hx)=> z hz; exact: hz.
  apply/flat_box_boundary_gauge.
  apply: box_boundary_truncated_retraction_boundary=> //.
  by move: hxr; rewrite /u /c; lra.
have hBdF := flat_current_boundary hFlat.
have hBdSAF := flat_current_boundary hSAF.
have hFixed : push k (bd k X0) hBdF = bd k X0.
  rewrite /push (@current_flat_lipschitz_support_agreement R h2 m m k FullX
    FullX
    hFullX hFullX psi (fun x => x) hFullImage hFullImage hPsiLocal hIdLocal
    (bd k X0) hBdF).
    exact: current_flat_lipschitz_identity_pushforward.
  move=> x hx; apply: box_boundary_truncated_retraction_fixed=> //.
  exact: (flat_box_boundary_gauge x).1 (hBd x hx).
pose hComb := @flat_current_linear_combination R h2 m m FullX hFullX 1 SA SB
  hSAF hSBF.
have hEq : bd k X0 = push k (bd k SA) hBdSAF.
  rewrite /push in hPushB hFixed |- *.
  rewrite -hFixed -(@current_flat_lipschitz_pushforward_boundary R h2 m m k
    FullX FullX hFullX hFullX psi hFullImage hPsiLocal X0 hFlat hBdF).
  rewrite (@current_flat_lipschitz_pushforward_congruence R h2 m m m FullX FullX
    hFullX hFullX psi hFullImage hPsiLocal X0 (1 *: SA + SB) hFlat hComb);
    last by rewrite scale1r.
  rewrite (@current_flat_lipschitz_pushforward_linear R h2 m m m FullX FullX
    hFullX hFullX psi hFullImage hPsiLocal 1 SA SB hSAF hSBF).
  rewrite hPushB addr0 scale1r.
  exact: (@current_flat_lipschitz_pushforward_boundary R h2 m m k
    FullX FullX hFullX hFullX psi hFullImage hPsiLocal SA hSAF hBdSAF).
have [K' hK'] := hBdSAF.
rewrite hEq.
exact: (@current_flat_lipschitz_image_finite_mass R h2 m m k FullX FullX
  hFullX hFullX psi hFullImage hPsiLocal K' (bd k SA) _ hK' hFr
  ((hLaws k (bd k SA) hBdSAF).2 K' hK')).
Qed.

End FlatBoxBoundaryMass.
