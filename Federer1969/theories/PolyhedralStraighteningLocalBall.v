(** Federer (1969), 4.2.19, p. 416, lines 19-23: the construction at one
    ball.  "we obtain arbitrarily small positive numbers r such that
    ||R|| [B(b, r) ~ C_r] < 2 (1 - t^m) ||R|| B(b, r) and there exists a
    diffeomorphism f satisfying the conclusion of 3.1.23.  Since f(C_r)
    is contained in an m dimensional affine subspace of R^n, we see from
    4.2.10 that the rectifiable current f#(R restr C_r) can be
    M approximated by an m dimensional integral polyhedral chain Psi so
    that
      M(Psi - f#[R restr B(b, r)])
        <= M[Psi - f#(R restr C_r)] + t^-m ||R|| [B(b, r) ~ C_r]
        < 2 (t^-m - 1) ||R|| B(b, r)
    and spt Psi c B(b, r)."
    Here C_r is the closed set {x : |x - b| <= t r, f(x) in A}, A the
    affine tangent plane of B at b; it equals B(b, t r) /\ B by
    3.1.23.  R restr C_r is rectifiable as the difference of R and its
    restriction to the open set R^n ~ C_r (4.1.28, p. 385), and the
    support-controlled corollary of 4.2.10 gives spt Psi c B(b, 2 r). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP
  NormDiffeomorphismUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic MetricClosedBalls NormMetricScaleContinuity
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentFiniteMassLinearBound
  CurrentSliceFlatLength FlatCurrentsUP FlatCurrentUnion NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  CurrentWholeSupportClosed CurrentSlicesUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionWhole
  CurrentMeasurableRestrictionIntersection MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure MeasurePushforward TopologicalBorel
  IsotropyGroupTopology AffineSubspaceSpace AffinePlaneCurrentRestriction
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentNegate
  RectifiableCurrentPushforward AdmissibleDeformationRectifiableRestriction
  AdmissibleDeformationRectifiableIndex AdmissibleDeformationPushforward
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentNormalLipschitzMassBound CurrentLipschitzCompactImage
  FlatBoxRigiditySpace BoundaryRectifiabilityLocalReplacement
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityBallMass
  BoundaryRectifiabilityDensityNull PolyhedralStraighteningLocalStatement
  PolyhedralStraighteningGluing PolyhedralStraighteningPlane
  PolyhedralStraighteningFamily PolyhedralStraighteningCovering.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningLocalBall.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation UT := (current_domain R n Full).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation flat k := (@is_flat_current R h2 n k Full hFull).
Local Notation Push k g hL T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n k Full Full hFull hFull
    g hImage hL T hT).
Variable T : C m.
Hypothesis hI : @is_integral_current R h2 n Full hFull m T.
Local Notation hN := (integral_current_is_normal hI).
Local Notation hT := hN.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation gamma := (@inner_variation R h2 n j T hN).
Local Notation restrict A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hT A hA).

(** Source for [straightening_closed_restriction_rectifiable]:
    supporting lemma; for a closed set D of R^n, R restr D belongs to
    R_(m,K)(R^n) for a compact K, being the difference of R and of the
    restriction of R to the open set R^n ~ D (4.1.28, p. 385, and 4.1.24,
    p. 380); used for "the rectifiable current f#(R restr C_r)" in
    Federer 4.2.19, p. 416. *)
Lemma straightening_closed_restriction_rectifiable (D : set X)
    (hD : @closed XT D)
    (hD' : measure_measurable mu [set z : UT | D (set_val z)]) :
  exists K : smooth_compact_set hNX Full,
    @is_rectifiable_current_supported_in R h2 n m Full hFull K
      (restrict [set z : UT | D (set_val z)] hD').
Proof.
have hRect := integral_current_is_rectifiable hI.
have [c0 hc0] := admissible_compact_norm_bound
  (rectifiable_current_compact_support hRect).
pose K := closed_ball_index (0 : X) (c0 + 1).
have hInt x : spt m T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x.
  move=> hx; apply: straightening_closed_ball_interior.
  by rewrite subr0; have := hc0 x hx; lra.
have hO : @open XT (~` D) := closed_openC hD.
have hO' : measure_measurable mu [set z : UT | (~` D) (set_val z)].
  exact: measure_measurable_complement hD'.
have hOR := @rectifiable_current_open_restriction R h2 n Full hFull m T hT
  (~` D) hO hO' hRect.
have hTK := @rectifiable_current_interior_index R h2 n Full hFull m K T
  hRect hInt.
have hOK := @rectifiable_current_interior_index R h2 n Full hFull m K _ hOR
  (fun x hx => hInt x (current_measurable_restriction_support_subset hx)).
have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull T hT _ _ hD' hO'
  (fun z => conj (fun h1 h2 => h2 h1) (@contrapT _)).
exists K.
have -> : restrict [set z : UT | D (set_val z)] hD' =
    T - restrict [set z : UT | (~` D) (set_val z)] hO'.
  by apply/eqP; rewrite eq_sym subr_eq; apply/eqP.
exact: rectifiable_current_add hTK (rectifiable_current_negate hOK).
Qed.

(** Source for [straightening_local_ball]: Federer 4.2.19, p. 416,
    lines 19-23: let A be an m dimensional affine subspace through b, f
    a diffeomorphism of class 1 of R^n onto R^n with inverse g,
    Lip(f) <= t^-1, Lip(g) <= t^-1, f(x) = x for |x - b| >= r, and
    B /\ B(b, t r) = f^-1(A) /\ B(b, t r) (3.1.23, p. 236).  If
      ||R|| B(b, r) - ||R|| B(b, t r) + ||R|| [B(b, t r) ~ B]
        < 2 (1 - t^m) ||R|| B(b, r),
    then there is Psi in P_m(R^n) with spt Psi c B(b, 2 r) and
    M(Psi - f#[R restr B(b, r)]) < 2 (t^-m - 1) ||R|| B(b, r). *)
Lemma straightening_local_ball (b : X) (B A : set X) (t r c : R)
    (f g : X -> X) :
  0 < t < 1 -> 0 < r ->
  @is_affine_subspace_dim R X m A -> A b ->
  is_norm_diffeomorphism hNX hNX Full Full f g 1 ->
  (forall x y, NX (f x - f y) <= t^-1 * NX (x - y)) ->
  (forall x y, NX (g x - g y) <= t^-1 * NX (x - y)) ->
  (forall x, r <= NX (x - b) -> f x = x) ->
  (forall x, NX (x - b) <= t * r -> B x <-> A (f x)) ->
  gamma (~` B `&` metric_closed_ball (b : IT) (t * r)) = c%:E ->
  ball_mass hT b r - ball_mass hT b (t * r) + c <
    2 * (1 - t ^+ m) * ball_mass hT b r ->
  @straightening_local_data R h2 n j T hT t b r.
Proof.
move=> /andP [ht0 ht1] hr hA hAb hD hLf hLg hFix hPlane hc hineq.
have hti : 0 < t^-1 by rewrite invr_gt0.
have hNX0 (x : X) : 0 <= NX x := real_seminorm_nonnegative hNX.1 x.
have hSym (x y : X) : NX (x - y) = NX (y - x).
  by rewrite -opprB inner_normN.
have htr : t * r <= r by rewrite -[X in _ <= X]mul1r ler_pM2r // ltW.
have hgm := inner_variation_measure hN.
have hgF := inner_variation_finite hN.
have hm : is_measure mu := measurable_restriction_variation_measure hT.
have hFlatT : flat m T := (normal_current_flat_finite_mass hN).1.
have hFin : (M m T < +oo)%E := (normal_current_flat_finite_mass hN).2.
have hRflat (E : set UT) (hE : measure_measurable mu E) :
    flat m (restrict E hE).
  have [KT hKT] := hFlatT; exists KT.
  exact: (@flat_summable_measurable_restriction_supported R h2 n m Full
    hFull KT T hT hFin hKT E hE).
have hfc : continuous (f : XT -> XT).
  apply: (@metric_fixed_lipschitz_continuous R XT XT f t^-1 (ltW hti)).
  by move=> x y; rewrite !real_norm_metric_distanceE; exact: hLf.
pose Cs := [set x : X | NX (x - b) <= t * r /\ A (f x)].
have hCcl : @closed XT Cs.
  have -> : Cs = metric_closed_ball (b : XT) (t * r) `&` (f @^-1` A).
    apply/seteqP; split=> x [hx1 hx2]; split=> //.
      by change (NX (b - x) <= t * r); rewrite hSym.
    by rewrite hSym; exact: hx1.
  apply: closedI; first exact: metric_closed_ball_closed.
  exact: ((@continuous_closedP XT XT f).1 hfc A
    (affine_plane_own_norm_closed hA)).
pose Cu : set UT := [set z | Cs (set_val z)].
have hCucl : closed Cu.
  exact: ((@continuous_closedP UT XT set_val).1
    (@set_type_val_continuous XT Full) Cs hCcl).
have hCu : measure_measurable mu Cu.
  exact: (@current_slice_borel_set_measurable R h2 n Full hFull m T hT Cu
    (closed_borel_set hCucl)).
have hSptT := @current_whole_support_closed R h2 n m hFull T.
have hsptC : spt m (restrict Cu hCu) `<=` Cs.
  apply: (@flat_box_restriction_support_trace R h2 n m Full hFull T hT Cu hCu
    Cs hCcl hSptT).
  by move=> z hz _.
have [K hK] := straightening_closed_restriction_rectifiable hCcl hCu.
have hfL : @is_locally_metric_lipschitz R XT XT Full f :=
  straightening_lipschitz_local hti hLf.
pose PC := Push m f hfL (restrict Cu hCu) (hRflat Cu hCu).
have hPCR : @is_rectifiable_current R h2 n Full hFull m PC.
  exists (@current_lipschitz_compact_image R n n Full Full hFull f hImage
    hfL K).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n n m Full Full
    hFull hFull f hImage hfL K _ (hRflat Cu hCu) hK).
have hPCA : spt m PC `<=` A.
  move=> x /current_flat_lipschitz_pushforward_support [y hy <-].
  by have [_ hAy] := hsptC y hy.
have hPCb x : spt m PC x -> NX (x - b) <= r.
  move=> /current_flat_lipschitz_pushforward_support [y hy <-].
  have [hyb _] := hsptC y hy.
  exact: (straightening_closed_ball_invariant hD hFix (le_trans hyb htr)).1.
pose X0 := ball_mass hT b r - ball_mass hT b (t * r) + c.
pose dl := 2 * (t ^- m - 1) * ball_mass hT b r - t ^- m * X0.
have htm : 0 < t ^+ m := exprn_gt0 _ ht0.
have hinv : t ^- m * t ^+ m = 1 by rewrite mulVf // gt_eqF.
have hdl : 0 < dl.
  have h1 : t ^- m * X0 < t ^- m * (2 * (1 - t ^+ m) * ball_mass hT b r).
    by rewrite ltr_pM2l // invr_gt0.
  have h3 : t ^- m * (2 * (1 - t ^+ m) * ball_mass hT b r) =
      2 * (t ^- m - t ^- m * t ^+ m) * ball_mass hT b r by ring.
  rewrite h3 hinv in h1.
  by rewrite /dl subr_gt0.
have [Psi [hPsiP hPsiM hPsiS]] := @straightening_affine_plane_ball_approximation
  R h2 m n A PC b r r dl hA hAb hPCR hPCA hPCb hr hdl.
exists f, g, Psi; split=> //.
  by split=> // x /hPsiS hx; clear -hx; lra.
move=> hLocal hR.
have -> : hLocal = hfL := Prop_irrelevance _ _.
pose Ball : set UT := @current_slice_closed_sublevel R n Full
  (ball_distance b) r.
have hBall : measure_measurable mu Ball :=
  @current_slice_closed_sublevel_measurable R h2 n Full hFull
    (ball_distance b) (ball_distance_continuous (a:=b)) m T hT r.
pose Du : set UT := Ball `&` ~` Cu.
have hDu : measure_measurable mu Du.
  have hNCu := measure_measurable_complement hCu.
  have h := measure_measurable_intersection hm hBall hNCu.
  exact: h.
have hBR : ball_restriction hT b r = restrict Ball hBall.
  exact: (@current_measurable_restriction_set_congruence R h2 n m Full hFull
    T hT _ Ball _ hBall erefl).
have hSplit : restrict Ball hBall = restrict Cu hCu + restrict Du hDu.
  have hS := @current_measurable_restriction_representable R h2 n m Full
    hFull T hT Ball hBall.
  have hCuS := @current_measurable_restriction_set_measurable R h2 n m Full
    hFull T hT Ball hBall hS Cu hCu.
  have hNCuS := @current_measurable_restriction_set_measurable R h2 n m Full
    hFull T hT Ball hBall hS (~` Cu) (measure_measurable_complement hCu).
  have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
    hFull _ hS Cu (~` Cu) hCuS hNCuS
    (fun z => conj (fun h1 h2 => h2 h1) (@contrapT _)).
  have hBC : measure_measurable mu (Ball `&` Cu).
    have h := measure_measurable_intersection hm hBall hCu.
    exact: h.
  have hI1 := @current_measurable_restriction_intersection R h2 n m Full
    hFull T hT Ball hBall hS Cu hCu hCuS hBC.
  have hI2 := @current_measurable_restriction_intersection R h2 n m Full
    hFull T hT Ball hBall hS (~` Cu) (measure_measurable_complement hCu)
    hNCuS hDu.
  have hBCe : Ball `&` Cu = Cu.
    apply/seteqP; split=> [z [] //|z hz]; split=> //.
    have [hzb _] := hz.
    change (NX (set_val z - b) <= r); exact: le_trans hzb htr.
  rewrite {1}hPair hI1 hI2.
  congr (_ + _).
  exact: (@current_measurable_restriction_set_congruence R h2 n m Full hFull
    T hT _ _ hBC hCu hBCe).
pose PD := Push m f hfL (restrict Du hDu) (hRflat Du hDu).
have hPushSplit : Push m f hfL (ball_restriction hT b r) hR = PC + PD.
  rewrite (@current_flat_lipschitz_pushforward_congruence R h2 n n m Full
    Full hFull hFull f hImage hfL _ _ hR
    (@flat_current_linear_combination R h2 n m Full hFull 1
      (restrict Cu hCu) (restrict Du hDu) (hRflat Cu hCu) (hRflat Du hDu)));
    last by rewrite scale1r hBR hSplit.
  rewrite (@current_flat_lipschitz_pushforward_linear R h2 n n m Full Full
    hFull hFull f hImage hfL 1 _ _ (hRflat Cu hCu) (hRflat Du hDu)).
  by rewrite scale1r.
have hBtr : measure_measurable gamma (metric_closed_ball (b : IT) (t * r)).
  exact: (@straightening_closed_ball_measurable R h2 n j T hN b (t * r)).
have hv (s : R) : gamma (metric_closed_ball (b : IT) s) =
    (ball_mass hT b s)%:E := @inner_variation_ball R h2 n j T hN b s.
have hdiff : gamma (metric_closed_ball (b : IT) r `\`
    metric_closed_ball (b : IT) (t * r)) =
    (ball_mass hT b r - ball_mass hT b (t * r))%:E.
  have hs := hBtr (metric_closed_ball (b : IT) r).
  have hsub : metric_closed_ball (b : IT) (t * r) `<=`
      metric_closed_ball (b : IT) r.
    by move=> x hx; apply: le_trans hx htr.
  rewrite (setIidr hsub) !hv in hs.
  have hfin : gamma (metric_closed_ball (b : IT) r `\`
      metric_closed_ball (b : IT) (t * r)) = (fine (gamma
      (metric_closed_ball (b : IT) r `\`
        metric_closed_ball (b : IT) (t * r))))%:E.
    rewrite fineK // ge0_fin_numE ?(measure_nonnegative hgm) //.
    exact: le_lt_trans (measure_mono hgm (subsetT _)) hgF.
  rewrite hfin -EFinD in hs.
  have hs' := EFin_inj hs.
  by rewrite hfin hs'; congr (_%:E); ring.
have hMD : (M m (restrict Du hDu) <= X0%:E)%E.
  rewrite current_measurable_restriction_mass.
  have -> : mu Du = gamma (metric_closed_ball (b : IT) r `&` ~` Cs).
    rewrite /inner_variation (current_open_ambient_variation_actual hT).
    rewrite /measure_pushforward; congr (mu _).
    apply/seteqP; split=> z [hz1 hz2]; split=> //.
      by change (NX (b - set_val z) <= r); rewrite hSym; exact: hz1.
    by change (NX (set_val z - b) <= r); rewrite hSym; exact: hz1.
  apply: le_trans (measure_binary_cover hgm (A := metric_closed_ball (b : IT)
    r `\` metric_closed_ball (b : IT) (t * r)) (B := ~` B `&`
    metric_closed_ball (b : IT) (t * r)) _) _.
    move=> x [hxr hxC].
    case: (lerP (NX (x - b)) (t * r))=> hxt.
      right; split; last by change (NX (b - x) <= t * r); rewrite hSym.
      by move=> hBx; apply: hxC; split=> //; exact: (hPlane x hxt).1 hBx.
    left; split=> // hx'.
    have : NX (b - x) <= t * r := hx'.
    by rewrite hSym leNgt hxt.
  rewrite hdiff hc -EFinD; exact: lexx.
have hfinD : (M m (restrict Du hDu) < +oo)%E := le_lt_trans hMD (ltry _).
have hMPD : (M m PD <= (t ^- m * X0)%:E)%E.
  have [KD hKD] := hRflat Du hDu.
  have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 n n m Full Full
    hFull hFull f hImage hfL (restrict Du hDu) (hRflat Du hDu)).2 KD hKD.
  have hLip : @is_metric_lipschitz_bound R XT XT
      (smooth_compact_carrier KD) f t^-1.
    split=> [|x y _ _]; first exact: ltW hti.
    by rewrite !real_norm_metric_distanceE; exact: hLf.
  apply: le_trans (@current_flat_lipschitz_image_mass_bound R h2 n n m Full
    Full hFull hFull f hImage hfL KD (restrict Du hDu) _ t^-1 hKD hfinD hImg
    hLip) _.
  rewrite exprVn EFinM; apply: lee_wpmul2l; last exact: hMD.
  by rewrite lee_fin invr_ge0 ltW.
have hMPC : (M m (Psi - PC) < dl%:E)%E.
  by rewrite -opprB current_mass_negate.
have hfa : M m (Psi - PC) = (fine (M m (Psi - PC)))%:E.
  rewrite fineK // ge0_fin_numE ?current_mass_nonnegative //.
  exact: lt_trans hMPC (ltry _).
rewrite hPushSplit.
have -> : Psi - (PC + PD) = (-1) *: PD + (Psi - PC).
  by rewrite scaleN1r opprD addrA addrC.
have hfa' : (M m (Psi - PC) <= (fine (M m (Psi - PC)))%:E)%E.
  by rewrite -hfa.
apply: le_lt_trans (current_finite_mass_linear_bound (-1) hMPD hfa') _.
have hlt : fine (M m (Psi - PC)) < dl by rewrite -lte_fin -hfa.
rewrite lte_fin normrN normr1 mul1r.
move: hlt; rewrite /dl.
set z := t ^- m; set w := ball_mass hT b r; set y := fine _.
clearbody z w y X0.
by move=> hlt; clear -hlt; lra.
Qed.
End PolyhedralStraighteningLocalBall.
