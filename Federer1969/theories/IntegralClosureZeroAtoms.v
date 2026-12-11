(** Federer (1969), 4.2.16, p. 414, the case m = 0 of the proof of (1):
    "In case m = 0, then Q_i in P_0(R^n) and we see that
      (T restricted E_r)(1) = lim_(i -> oo) (Q_i restricted E_r)(1) in Z
    for L^1 almost all r, hence T in P_0(R^n)."

    IntegralClosureZeroSlice gives the first part of this sentence for the
    sublevel sets of any Lipschitzian function.  This file derives
    "hence T in P_0(R^n)", using only the closed balls
      B(a,r) = {x : |x - a| <= r}
    (the sets E_r for u(x) = |x - a|, as in 4.2.15, p. 412):
    the values (T restricted B(a,r))(1) are integers for all r >= 0, by
    continuity of ||T|| from above (2.1.3(5), p. 55); for ||T|| almost all
    x the quotients (T restricted B(x,r))(1) / ||T|| B(x,r) converge to the
    density of T at x, which has absolute value one (4.1.7, p. 357); hence
    ||T|| has an atom x with ||T|| {x} >= 1, the current T restricted {x}
    is an integer multiple of delta_x (4.1.15, p. 373), and the induction
    on M(T) shows that T is a finite sum of integer multiples of point
    masses at points of K, that is, T in P_(0,K)(R^n) = I_(0,K)(R^n)
    (4.1.22, p. 379, and 4.1.24, p. 381).  This yields
    [integral_closure_flat_statement] in degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws ExteriorGrading ExteriorPowers
  AlternatingForms AlternatingPairing
  AlternatingZero SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentBoundary CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentZeroCovectorMaps CurrentPointEvaluation CurrentDirac
  CurrentDiracDensity CurrentZeroDegreeExteriorLaws CurrentMultivectorDual
  MultivectorDualUP MultivectorDualSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionWhole
  CurrentMeasurableRestrictionIntersection CurrentChartRestrictionResidual
  CurrentRadonSupport CurrentOriginalBallFormula CurrentLoneExtension
  CurrentSlicesUP CurrentSliceFlatLength CurrentFlatNorm CurrentFlatPointSupport
  CurrentCompactSmoothValue CurrentCompactSmoothAgreement
  CurrentBoundedNeighbourhoodTest NormalCurrentsUP NormalCurrentLinear
  CompactRepresentedCurrentMass NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentAlgebra RectifiableZeroPolyhedral
  ZeroRectifiableCompactIndex LipschitzUP MetricSubsetBackground
  MetricClosedBalls CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral SummableRealFunctionUP MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  MeasureLpMembershipUP PartialFunctionUP PartialFunctionBasic
  LebesgueScalarMeasure LebesgueIntervalCharacteristics MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure MeasureRestriction
  MeasureContinuityAbove ExtendedRealOrderLimit AdmissibleDeformationPushforward
  CurrentMassZeroDetection
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityLocalReplacement
  IntegralClosureStatements IntegralClosureZeroTotal IntegralClosureZeroSlice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralClosureZeroAtoms.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation UT := (current_domain R n Full).
Local Notation MT := (metric_subset (Full : set XT)).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation DT := (@current_test_space R h2 n Full hFull 0%N).
Local Notation value := (@current_test_value R h2 n Full hFull 0%N).
Local Notation action := (@current_value R h2 n Full hFull 0%N).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation F k K := (@current_flat_norm R h2 n k Full hFull K).
Local Notation point := (@dirac_current R h2 n Full hFull).
Local Notation ZPoint K := (int * {x : X | smooth_compact_carrier K x})%type.
Local Notation psum K s := (@compact_integer_point_sum R h2 n Full hFull K s).
Local Notation Normal k K :=
  (@normal_currents_supported_in R h2 n Full hFull k K).
Local Notation Integral k K :=
  (@is_integral_current_supported_in R h2 n Full hFull k K).
Local Notation Representable k :=
  (@is_integration_representable_current R h2 n k Full hFull).
Local Notation mu T hT :=
  (@NormalisedCurrent.measure R h2 n 0%N Full hFull T hT).
Local Notation restrict T hT A hA :=
  (@current_measurable_restriction R h2 n 0%N Full hFull T hT A hA).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).
Local Notation Ball a r :=
  (@current_slice_closed_sublevel R n Full (@ball_distance R n a) r).
Local Notation hBall T hT a r :=
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull
    (@ball_distance R n a) (@ball_distance_continuous R n a) 0%N T hT r).
Local Notation sigma gamma T hT a r :=
  (action (restrict T hT (Ball a r) (hBall T hT a r)) gamma).
Local Notation y1 := (@zero_form R X R^o 1).

(** Source for [integral_closure_sublevel_reciprocal_intersection]:
    Federer 2.1.3(5), p. 55, continuity from above, as used for the sets
    E_r of 4.2.16, p. 414.  Supporting lemma: the sets
    {x : u(x) <= r + 1/(k+1)} decrease to {x : u(x) <= r}. *)
Lemma integral_closure_sublevel_reciprocal_intersection (u : X -> R)
    (r : R) :
  \bigcap_k @current_slice_closed_sublevel R n Full u (r + (k.+1%:R)^-1) =
  @current_slice_closed_sublevel R n Full u r.
Proof.
apply/seteqP; split=> z; rewrite /current_slice_closed_sublevel /=.
- move=> hz; rewrite leNgt; apply/negP=> hlt.
  have hPositive : 0 < u (set_val z) - r by rewrite subr_gt0.
  have [k hk] := integral_closure_inverse_small hPositive.
  have hle : u (set_val z) <= r + (k.+1%:R)^-1 := hz k Logic.I.
  move: hk hle; set i := (k.+1%:R)^-1; set v := u (set_val z) => hk hle.
  lra.
- move=> hz k _; apply: le_trans hz _.
  by rewrite lerDl invr_ge0 ler0n.
Qed.

(** Source for [integral_closure_ball_sublevel]: Federer 4.2.15,
    p. 412, u(x) = |x - a|, so that the closed ball B(a,r) of 2.8.1,
    p. 141, is the set E_r = {x : u(x) <= r} of 4.2.1, p. 395.
    Supporting lemma: the closed balls of the metric space U (here
    U = R^n) are these sublevel sets. *)
Lemma integral_closure_ball_sublevel (x : MT) (r : R) :
  (metric_closed_ball x r : set UT) = Ball (set_val x) r.
Proof.
have hSym (z : X) : NX (set_val x - z) = NX (z - set_val x).
  by rewrite -opprB inner_normN.
apply/seteqP; split=> y;
  rewrite /current_slice_closed_sublevel /ball_distance /metric_closed_ball /=.
- by move=> hy; rewrite -hSym; exact: hy.
- by move=> hy; change (NX (set_val x - set_val y) <= r); rewrite hSym.
Qed.

(** Source for [integral_closure_unit_pairing]: Federer 4.1.7, p. 357,
    the pairing <xi, phi> of an m-vector with an m-covector, and 1.4.1,
    p. 17, Lambda_0 V = R; for m = 0 the density of a current at a
    point is a real number.  Supporting lemma: <xi, 1> is the real
    number xi in Lambda_0 R^n. *)
Lemma integral_closure_unit_pairing (v : exterior_power X 0) :
  @MultivectorDual.evaluation R X 0 v y1 = exterior_zeroth_inverse X v.
Proof.
rewrite MultivectorDual.laws -{1}(exterior_zeroth_inverseK v).
set c := exterior_zeroth_inverse X v.
have hc : exterior_zeroth_inclusion X c =
    c *: @current_scalar_multivector_unit R n.
  rewrite /current_scalar_multivector_unit -linearZ /=.
  by congr (exterior_zeroth_inclusion X _); rewrite /GRing.scale /= mulr1.
have hScale : pairing (c *: @current_scalar_multivector_unit R n) y1 =
    c * pairing (@current_scalar_multivector_unit R n) y1.
  by rewrite /pairing linearZ.
by rewrite hc hScale current_scalar_multivector_unit_pairing zero_formK mulr1.
Qed.

(** Source for [integral_closure_conull_interval]: Federer 4.2.16,
    p. 414, "for L^1 almost all r"; 2.6.5, p. 117, L^1 of an interval is
    its length.  Supporting lemma: a set of full L^1 measure meets every
    nondegenerate open interval. *)
Lemma integral_closure_conull_interval (P : set R) (a b : R) :
  measure_almost_everywhere L1 P -> a < b ->
  exists r, (a < r /\ r < b) /\ P r.
Proof.
move=> hP hab; apply: contrapT=> hNone.
have hSub : `]a, b[ `<=` ~` P.
  move=> r hr hPr; apply: hNone; exists r; split=> //.
  by move: hr; rewrite /= in_itv /= => /andP.
have hLe := measure_mono hL1 hSub.
rewrite hP (lebesgue_open_interval_length (ltW hab)) lee_fin in hLe.
by move: hLe; rewrite subr_le0 leNgt hab.
Qed.

(** Source for [integral_closure_conull_point]: Federer 2.1.2, p. 53,
    "almost all"; used in 4.2.16, p. 414, through 4.1.7, p. 357, to pick
    a point at which the ball formula holds.  Supporting lemma: a set of
    full measure for a measure with positive total measure is nonempty. *)
Lemma integral_closure_conull_point (Y : choiceType) (nu : set Y -> \bar R)
    (P : set Y) :
  is_measure nu -> measure_almost_everywhere nu P -> (0 < nu setT)%E ->
  exists x, P x.
Proof.
move=> hm hP hPositive; apply: contrapT=> hNone.
have hSub : (setT : set Y) `<=` ~` P by move=> z _ hz; apply: hNone; exists z.
have hLe := measure_mono hm hSub.
rewrite hP in hLe.
by move: (lt_le_trans hPositive hLe); rewrite ltxx.
Qed.

Variable K : Index.
Variable gamma : DT.
Variable W : set X.
Hypothesis hW : @open XT W.
Hypothesis hKW : smooth_compact_carrier K `<=` W.
Hypothesis hRange : forall x,
  0 <= @current_zero_form_coefficient R n (value gamma x) <= 1.
Hypothesis hOne : forall x, W x -> value gamma x = y1.

(** Source for [integral_closure_value_difference]: Federer 4.1.7,
    p. 356, currents are linear functionals; used for the differences of
    the numbers (T restricted E_r)(1) in 4.2.16, p. 414.  Supporting
    lemma: (S - S')(gamma) = S(gamma) - S'(gamma). *)
Lemma integral_closure_value_difference (S S' : C 0%N) :
  action (S - S') gamma = action S gamma - action S' gamma.
Proof.
by rewrite raddfB hom_addE -[- action _]scaleN1r hom_scaleE scaleN1r.
Qed.

(** Source for [integral_closure_restriction_difference]: Federer
    4.1.7, p. 356, T restricted A, with ||T restricted A|| = ||T||
    restricted A, p. 358; used for "(T restricted E_r)(1) = lim_i ...",
    4.2.16, p. 414, at radii approached from above.  Supporting lemma:
    for measurable A contained in B,
      |(T restricted B)(gamma) - (T restricted A)(gamma)|
        <= ||T|| (B ~ A). *)
Lemma integral_closure_restriction_difference (T : C 0%N)
    (hT : Representable 0%N T) (A B : set UT)
    (hA : measure_measurable (mu T hT) A)
    (hB : measure_measurable (mu T hT) B) :
  A `<=` B ->
  (`|action (restrict T hT B hB) gamma - action (restrict T hT A hA) gamma|%:E
    <= mu T hT (B `&` ~` A))%E.
Proof.
move=> hAB.
have hm := measurable_restriction_variation_measure hT.
pose S := restrict T hT B hB.
have hS : Representable 0%N S :=
  @current_measurable_restriction_representable R h2 n 0%N Full hFull T hT
    B hB.
have hAS := @current_measurable_restriction_set_measurable R h2 n 0%N Full
  hFull T hT B hB hS A hA.
have hBA := measure_measurable_intersection hm hB hA.
have hInt := @current_measurable_restriction_intersection R h2 n 0%N Full
  hFull T hT B hB hS A hA hAS hBA.
have hSet : B `&` A = A.
  by apply/seteqP; split=> [z [] //|z hz]; split=> //; exact: hAB.
have hCong := @current_measurable_restriction_set_congruence R h2 n 0%N Full
  hFull T hT (B `&` A) A hBA hA hSet.
have hRes := @current_restriction_residual_complement R h2 n 0%N Full hFull
  S hS A hAS.
rewrite hInt hCong in hRes.
rewrite -integral_closure_value_difference -/S hRes.
apply: (le_trans (integral_closure_zero_value_mass hRange _)).
rewrite current_measurable_restriction_mass.
by rewrite (@current_measurable_restriction_variation R h2 n 0%N Full hFull
  T hT B hB hS).
Qed.

(** Source for [integral_closure_small_radius_integer]: Federer 4.2.16,
    p. 414, "(T restricted E_r)(1) ... in Z for L^1 almost all r", with
    u(x) = |x - a| as in 4.2.15, p. 412.  Supporting lemma: if T in
    N_(0,K)(R^n) lies in the F_K closure of I_(0,K)(R^n), then every
    interval (r,d) with 0 <= r < d contains a radius s for which
    (T restricted B(a,s))(gamma) is an integer. *)
Lemma integral_closure_small_radius_integer (T : C 0%N)
    (hT : Normal 0%N K T) :
  (forall epsilon : R, 0 < epsilon -> exists Q : C 0%N,
    Integral 0%N K Q /\ (F 0%N K (T - Q) < epsilon%:E)%E) ->
  forall (a : X) (r d : R), 0 <= r -> r < d ->
  exists s, (r < s /\ s < d) /\
    exists z : int, sigma gamma T hT.1.1.1 a s = z%:~R.
Proof.
move=> hApprox a r d hr hrd.
have hAE := integral_closure_zero_sublevel_integer hW hKW hRange hOne
  (@ball_distance_lipschitz R n a) hT hApprox.
have [s [[hrs hsd] hs]] := integral_closure_conull_interval hAE hrd.
exists s; split; first by split.
have [z hz] := hs (le_lt_trans hr hrs).
exists z; rewrite -hz.
congr (action _ gamma).
by apply: current_measurable_restriction_set_congruence.
Qed.

(** Source for [integral_closure_all_radii_integer]: Federer 4.2.16,
    p. 414, "(T restricted E_r)(1) = lim_(i -> oo) (Q_i restricted
    E_r)(1) in Z", extended from almost all radii to every radius by
    continuity of ||T|| from above, 2.1.3(5), p. 55.  Supporting lemma:
    for T in N_(0,K)(R^n) in the F_K closure of I_(0,K)(R^n), the number
    (T restricted B(a,r))(gamma) is an integer for every a and r >= 0. *)
Lemma integral_closure_all_radii_integer (T : C 0%N) (hT : Normal 0%N K T) :
  (forall epsilon : R, 0 < epsilon -> exists Q : C 0%N,
    Integral 0%N K Q /\ (F 0%N K (T - Q) < epsilon%:E)%E) ->
  forall (a : X) (r : R), 0 <= r ->
  exists z : int, sigma gamma T hT.1.1.1 a r = z%:~R.
Proof.
move=> hApprox a r hr.
pose hTR := hT.1.1.1.
have hm := measurable_restriction_variation_measure hTR.
pose G (k : nat) := Ball a (r + (k.+1%:R)^-1) `&` ~` Ball a r.
have hGm (k : nat) : measure_measurable (mu T hTR) (G k).
  apply: measure_measurable_intersection; first exact: hm.
    exact: (hBall T hTR a (r + (k.+1%:R)^-1)).
  exact: measure_measurable_complement (hBall T hTR a r).
have hGmono (k l : nat) : (k <= l)%N -> G l `<=` G k.
  move=> hkl z [hz hz']; split=> //; apply: le_trans hz _.
  by rewrite lerD2l lef_pV2 ?posrE ?ltr0n // ler_nat.
have hGfin : (mu T hTR (G 0%N) < +oo)%E.
  apply: le_lt_trans (measure_mono hm (subsetT _)) _.
  rewrite -(current_represented_mass_total hTR).
  exact: compact_represented_current_finite_mass hTR hT.1.2.
have hGcap : \bigcap_k G k = set0.
  apply/seteqP; split=> [z hz|z //].
  have hzE : Ball a r z.
    rewrite -(integral_closure_sublevel_reciprocal_intersection
      (@ball_distance R n a) r).
    by move=> k _; exact: (hz k Logic.I).1.
  exact: (hz 0%N Logic.I).2 hzE.
have hLimit := measure_continuity_above hm hGm hGmono hGfin.
rewrite hGcap (measure_empty hm) in hLimit.
apply: integral_closure_integer_closed=> epsilon hEpsilon.
have hEpsilonE : (0 < epsilon%:E)%E by rewrite lte_fin.
have [N hN] := hLimit.2.2 _ hEpsilonE.
have hNN := hN N (leqnn N).
have hlt : r < r + (N.+1%:R)^-1 by rewrite ltrDl invr_gt0 ltr0n.
have [s [[hrs hsd] [z hz]]] :=
  integral_closure_small_radius_integer hT hApprox a hr hlt.
exists z.
have hSub : Ball a r `<=` Ball a s.
  by move=> y hy; apply: le_trans hy (ltW hrs).
have hDiff := integral_closure_restriction_difference (hBall T hTR a r)
  (hBall T hTR a s) hSub.
have hGs : Ball a s `&` ~` Ball a r `<=` G N.
  by move=> y [hy hy']; split=> //; apply: le_trans hy (ltW hsd).
have hMono := measure_mono hm hGs.
rewrite -hz distrC -lte_fin.
exact: le_lt_trans hDiff (le_lt_trans hMono hNN).
Qed.


(** Source for [integral_closure_atom]: Federer 4.2.16, p. 414, "hence
    T in P_0(R^n)", through the ball formula of 4.1.7, p. 357: for
    ||T|| almost all x the quotients (T restricted B(x,r))(1) /
    ||T|| B(x,r) tend to the density of T at x, of absolute value one.
    Supporting lemma (paraphrase): if T in N_(0,K)(R^n) lies in the
    F_K closure of I_(0,K)(R^n) and ||T|| is not zero, then some point x
    of spt T satisfies ||T|| {x} >= 1; the quotient is close to +1 or -1
    while its numerator is an integer, so ||T|| B(x,r) >= 1 for small
    r > 0, and continuity from above (2.1.3(5), p. 55) gives the atom. *)
Lemma integral_closure_atom (T : C 0%N) (hT : Normal 0%N K T) :
  (forall epsilon : R, 0 < epsilon -> exists Q : C 0%N,
    Integral 0%N K Q /\ (F 0%N K (T - Q) < epsilon%:E)%E) ->
  (0 < mu T hT.1.1.1 setT)%E ->
  exists x : UT, spt 0%N T (set_val x) /\
    (1 <= mu T hT.1.1.1 (Ball (set_val x) 0))%E.
Proof.
move=> hApprox hPositive.
pose hTR := hT.1.1.1.
pose k := @NormalisedCurrent.auxiliary_density R h2 n 0%N Full hFull T hTR.
pose hRep := @NormalisedCurrent.laws R h2 n 0%N Full hFull T hTR.
have hm := measurable_restriction_variation_measure hTR.
have hFormula := current_original_ball_formula hRep.
have hUnit := normalised_distribution_density_unit_norm hRep.
have hSupport : measure_almost_everywhere (mu T hTR)
    [set z : UT | spt 0%N T (set_val z)].
  exact: current_radon_outside_support_null hTR.
have hAll := measure_almost_everywhere_and hm
  (measure_almost_everywhere_and hm hFormula hUnit) hSupport.
have [x [[hxFormula hxUnit] hxSpt]] :=
  integral_closure_conull_point hm hAll hPositive.
exists x; split; first exact: hxSpt.
pose e := exterior_zeroth_inverse X (k x).
have he : `|e| = 1.
  by rewrite /e -current_vector_mass_zeroth_value; exact: hxUnit.
have hEd := integral_closure_unit_pairing (k x).
have hHalf : 0 < (2 : R)^-1 by rewrite invr_gt0.
have [d [hd hSmall]] := hxFormula y1 _ hHalf.
have hLower (t : R) : 0 < t -> (1 <= mu T hTR (Ball (set_val x) t))%E.
  move=> ht.
  have hMin : 0 < Num.min d t by rewrite lt_min hd ht.
  have [rho [[hrho hrhoMin] [z hz]]] :=
    integral_closure_small_radius_integer hT hApprox (set_val x) (lexx 0)
      hMin.
  have hrhod : rho < d by rewrite (lt_le_trans hrhoMin) // ge_min lexx.
  have hrhot : rho < t by rewrite (lt_le_trans hrhoMin) // ge_min lexx orbT.
  have [mass [hMass [hMassPositive [hMember hError]]]] :=
    hSmall rho hrho hrhod.
  have hTotal := current_representation_lone_total_action hRep hMember.
  have hAction := current_measurable_restriction_action
    (hBall T hTR (set_val x) rho) gamma.
  pose chi := @CharacteristicFunction.value R UT (Ball (set_val x) rho).
  have hChar := (@real_subset_characteristic_integral R UT (mu T hTR)
    (Ball (set_val x) rho) chi _ _
    (@CharacteristicFunction.laws R UT (Ball (set_val x) rho))).1 hAction.
  have hAgree : measure_almost_equal (mu T hTR)
      (real_total_integrand (fun z : UT => MultivectorDual.evaluation X 0
        (k z) (@CharacteristicFunction.value R UT
          (@metric_closed_ball R MT x rho) z *: y1)))
      (real_total_integrand (fun z : UT =>
        chi z * pairing (k z) (value gamma (set_val z)))).
    rewrite /measure_almost_equal /measure_almost_everywhere.
    apply: (measure_null_subset hm _ (current_radon_outside_support_null hTR))
      => w hw.
    apply: contrapT=> hZw.
    have hwSpt : spt 0%N T (set_val w) := contrapT hZw.
    have hwK : smooth_compact_carrier K (set_val w) by apply: hT.2.
    have hwW : W (set_val w) by apply: hKW.
    have hval : value gamma (set_val w) = y1 := hOne hwW.
    apply: hw; exists (chi w * pairing (k w) (value gamma (set_val w)))%:E.
    split; apply/real_total_integrand_graph=> //.
    rewrite hval -MultivectorDual.laws linearZ /=.
    by rewrite (integral_closure_ball_sublevel x rho).
  have hTransfer := measure_integral_almost_equal hm hTotal hAgree.
  have hEqual := EFin_inj (measure_integral_unique hTransfer hChar).
  rewrite hEqual hz hEd -/e in hError.
  have hz0 : z <> 0.
    move=> hz0; move: hError; rewrite hz0 mul0r sub0r normrN he.
    have hTwo : (2 : R)^-1 < 1 by rewrite invf_lt1 // ltr1n.
    by move=> h; move: (lt_trans h hTwo); rewrite ltxx.
  have h1z : 1 <= `|(z%:~R : R)|.
    rewrite leNgt; apply/negP=> hlt.
    exact: hz0 (integral_closure_integer_small hlt).
  have hzMass : (`|(z%:~R : R)|%:E <= mu T hTR (Ball (set_val x) rho))%E.
    rewrite -hz.
    apply: (le_trans (integral_closure_zero_value_mass hRange _)).
    by rewrite current_measurable_restriction_mass.
  have hSub : Ball (set_val x) rho `<=` Ball (set_val x) t.
    by move=> y hy; apply: le_trans hy (ltW hrhot).
  have hMono := measure_mono hm hSub.
  apply: le_trans hMono; apply: le_trans hzMass.
  by rewrite lee_fin.
pose Fs (j : nat) := Ball (set_val x) (0 + (j.+1%:R)^-1).
have hFm (j : nat) : measure_measurable (mu T hTR) (Fs j).
  exact: (hBall T hTR (set_val x) (0 + (j.+1%:R)^-1)).
have hFmono (j l : nat) : (j <= l)%N -> Fs l `<=` Fs j.
  move=> hjl y hy; apply: le_trans hy _.
  by rewrite lerD2l lef_pV2 ?posrE ?ltr0n // ler_nat.
have hFfin : (mu T hTR (Fs 0%N) < +oo)%E.
  apply: le_lt_trans (measure_mono hm (subsetT _)) _.
  rewrite -(current_represented_mass_total hTR).
  exact: compact_represented_current_finite_mass hTR hT.1.2.
have hLimit := measure_continuity_above hm hFm hFmono hFfin.
rewrite /Fs (integral_closure_sublevel_reciprocal_intersection
  (@ball_distance R n (set_val x)) 0) in hLimit.
rewrite leNgt; apply/negP=> hlt.
have [N hN] := hLimit.2.2 _ hlt.
have hNN := hN N (leqnn N).
have hPos : 0 < 0 + (N.+1%:R : R)^-1 by rewrite add0r invr_gt0 ltr0n.
have := hLower _ hPos.
by rewrite leNgt hNN.
Qed.

(** Source for [integral_closure_point_restriction]: Federer 4.1.15,
    p. 373, "T = T(1) delta_u" for a flat zero dimensional current T with
    spt T contained in {u}, and 4.1.8, p. 361, T(1); used for "hence
    T in P_0(R^n)", 4.2.16, p. 414.  Supporting lemma: for T in
    N_(0,K)(R^n), the restriction of T to B(a,0) = {a} equals
    (T restricted {a})(gamma) delta_a. *)
Lemma integral_closure_point_restriction (T : C 0%N) (hT : Normal 0%N K T)
    (a : X) :
  restrict T hT.1.1.1 (Ball a 0) (hBall T hT.1.1.1 a 0) =
    sigma gamma T hT.1.1.1 a 0 *: point a.
Proof.
set P := restrict T hT.1.1.1 (Ball a 0) (hBall T hT.1.1.1 a 0).
have hSub := @current_sublevel_restriction_compact_support R h2 n 0%N Full
  hFull K (@ball_distance R n a) (@ball_distance_continuous R n a) T
  hT.1.1.1 hT.2 0.
have hPoint : forall y, spt 0%N P y -> y = a.
  move=> y hy; have [_ hy0] := hSub y hy.
  have hy0' : NX (y - a) <= 0 := hy0.
  have hN : NX (y - a) = 0.
    apply/eqP; rewrite eq_le hy0' /=; exact: inner_norm_nonnegative.
  have hEq := inner_norm_eq0 (euclidean_inner_productP R n) (y - a).
  by apply/eqP; rewrite -subr_eq0 -hEq hN.
have hSubK : spt 0%N P `<=` smooth_compact_carrier K.
  by move=> y hy; exact: (hSub y hy).1.
have hCompact := current_support_compact_bound hSubK.
have hNormal : @is_normal_current R h2 n Full hFull 0%N P.
  split; last exact: hCompact.
  split; first exact: current_measurable_restriction_representable.
  by [].
have hFlat := (normal_current_flat_finite_mass hNormal).1.
have hDirac := current_flat_zero_point_support R h2 n Full hFull a Logic.I P
  hFlat hPoint hCompact.
have hPW : spt 0%N P `<=` W by move=> y hy; apply: hKW; exact: hSubK.
have hTotal := current_compact_total_cutoff hCompact hW hPW
  (fun _ _ => Logic.I) hOne.
by rewrite -hTotal in hDirac.
Qed.

(** Source for [integral_closure_zero_point_sums]: Federer 4.2.16,
    p. 414: "In case m = 0, ... hence T in P_0(R^n)".  Direct
    formalisation of this inference, with P_(0,K)(R^n) described by
    4.1.24, p. 381, as the finite sums of integer multiples of point
    masses at points of K: if T in N_(0,K)(R^n) lies in the F_K closure of
    I_(0,K)(R^n), then T is such a sum.  The proof (paraphrase) removes
    an atom of ||T|| (IntegralClosureZeroAtoms) and proceeds by induction
    on an integer bound for M(T); each removal lowers M(T) by at least
    one. *)
Theorem integral_closure_zero_point_sums (T : C 0%N) (hT : Normal 0%N K T) :
  (forall epsilon : R, 0 < epsilon -> exists Q : C 0%N,
    Integral 0%N K Q /\ (F 0%N K (T - Q) < epsilon%:E)%E) ->
  exists s : seq (ZPoint K), T = psum K s.
Proof.
move=> hApprox.
have hNull (S : C 0%N) (hS : Normal 0%N K S) :
    (mu S hS.1.1.1 setT <= 0)%E -> exists s : seq (ZPoint K), S = psum K s.
  move=> hle; exists [::].
  rewrite /compact_integer_point_sum big_nil.
  apply: current_mass_zero_implies_zero.
  rewrite (current_represented_mass_total hS.1.1.1).
  apply/eqP; rewrite eq_le hle /=.
  exact: measure_nonnegative (measurable_restriction_variation_measure
    hS.1.1.1) setT.
have [N hN] : exists N : nat, (M 0%N T <= N%:R%:E)%E.
  have hFinite : (M 0%N T < +oo)%E :=
    compact_represented_current_finite_mass hT.1.1.1 hT.1.2.
  have hNonnegative := current_mass_nonnegative T.
  have hNum : M 0%N T \is a fin_num by rewrite ge0_fin_numE.
  exists (Num.Def.archi_bound (fine (M 0%N T))).
  rewrite -{1}(fineK hNum) lee_fin.
  exact: ltW (archi_boundP (fine_ge0 hNonnegative)).
elim: N T hT hApprox hN => [|N IH] T hT hApprox hN.
  apply: hNull.
  by rewrite -(current_represented_mass_total hT.1.1.1).
have [hPositive|hNonpositive] := ltP 0%E (mu T hT.1.1.1 setT); last first.
  exact: hNull.
have [x [hxSpt hxMass]] := integral_closure_atom hApprox hPositive.
have hxK : smooth_compact_carrier K (set_val x) by apply: hT.2.
have [z hz] :=
  integral_closure_all_radii_integer hT hApprox (set_val x) (lexx 0).
pose q : ZPoint K := (z, exist _ (set_val x) hxK).
pose hB0 := hBall T hT.1.1.1 (set_val x) 0.
pose P := restrict T hT.1.1.1 (Ball (set_val x) 0) hB0.
have hP : P = psum K [:: q].
  rewrite /P /hB0 integral_closure_point_restriction hz.
  by rewrite /compact_integer_point_sum big_cons big_nil addr0.
have hRes := current_restriction_residual_complement hB0.
pose T' := T - P.
have hT'Normal : Normal 0%N K T'.
  have hSupp : spt 0%N T' `<=` smooth_compact_carrier K.
    move=> y hy; apply: hT.2.
    rewrite /T' hRes in hy.
    exact: current_measurable_restriction_support_subset hy.
  split; last exact: hSupp.
  split; last exact: current_support_compact_bound hSupp.
  split; last by [].
  rewrite /T' hRes; exact: current_measurable_restriction_representable.
have hApprox' : forall epsilon : R, 0 < epsilon -> exists Q : C 0%N,
    Integral 0%N K Q /\ (F 0%N K (T' - Q) < epsilon%:E)%E.
  move=> epsilon hEpsilon.
  have [Q [hQ hTQ]] := hApprox epsilon hEpsilon.
  exists (Q - P); split.
    pose q' : ZPoint K := (- z, exist _ (set_val x) hxK).
    have hNeg : - P = psum K [:: q'].
      rewrite hP /compact_integer_point_sum !big_cons !big_nil !addr0.
      by rewrite /= mulrNz scaleNr.
    have hPsum : Integral 0%N K (psum K [:: q']).
      exact: (@rectifiable_zero_polyhedral_iff R h2 n Full hFull K _).2
        (@compact_integer_point_sum_polyhedral R h2 n Full hFull K _).
    rewrite hNeg; exact: rectifiable_current_add hQ hPsum.
  have hDiff : T' - (Q - P) = T - Q by rewrite /T' opprB addrA subrK.
  by rewrite hDiff.
have hm := measurable_restriction_variation_measure hT.1.1.1.
have hSplit := hB0 setT.
rewrite setTI setTD in hSplit.
have hMassT : M 0%N T = mu T hT.1.1.1 setT :=
  current_represented_mass_total hT.1.1.1.
have hMassT' : M 0%N T' = mu T hT.1.1.1 (~` Ball (set_val x) 0).
  by rewrite /T' hRes current_measurable_restriction_mass.
have hT'N : (M 0%N T' <= N%:R%:E)%E.
  rewrite hMassT'.
  have hTop : (mu T hT.1.1.1 (Ball (set_val x) 0) +
      mu T hT.1.1.1 (~` Ball (set_val x) 0) <= 1 + N%:R%:E)%E.
    by rewrite -hSplit -hMassT -EFinD nat1r.
  have hle := le_trans (leeD hxMass (lexx _)) hTop.
  by rewrite leeD2lE in hle.
have [s hs] := IH T' hT'Normal hApprox' hT'N.
exists (q :: s).
have hTsplit : T = P + T' by rewrite /T' addrC subrK.
rewrite {1}hTsplit hP hs.
by rewrite /compact_integer_point_sum !big_cons big_nil addr0.
Qed.

End IntegralClosureZeroAtoms.

Section IntegralClosureZeroTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation DT := (@current_test_space R h2 n Full hFull 0%N).
Local Notation value := (@current_test_value R h2 n Full hFull 0%N).
Local Notation y1 := (@zero_form R X R^o 1).

(** Source for [integral_closure_cutoff_exists]: Federer 4.1.1,
    pp. 344–345, and 4.1.8, p. 361: S(1) is the value of S on a test form
    which equals one near spt S; used for the numbers (T restricted
    E_r)(1) in 4.2.16, p. 414.  Supporting lemma: for compact K there
    are an open set W containing K and a test form gamma with values in
    [0,1] which equals one on W (W is an open ball containing K). *)
Lemma integral_closure_cutoff_exists (K : Index) :
  exists (gamma : DT) (W : set X), @open XT W /\
    smooth_compact_carrier K `<=` W /\
    (forall x, 0 <= @current_zero_form_coefficient R n (value gamma x) <= 1)
    /\ (forall x, W x -> value gamma x = y1).
Proof.
have [c hc] := admissible_compact_norm_bound (smooth_compact_is_compact K).
pose B := @closed_ball_index R n (0 : X) (c + 1).
have [gamma [_ [hRange hOne]]] := current_bounded_neighbourhood_test_exists
  h2 (K := B) (W := setT) (@openT XT) (@subsetT X _).
exists gamma, [set x : XT | mdist (0 : XT) x < c + 1]; split.
  exact: metric_open_ball_open.
split.
  move=> x hx.
  have hxc : NX x <= c := hc x hx.
  change (NX (0 - x) < c + 1).
  rewrite sub0r inner_normN.
  by apply: le_lt_trans hxc _; rewrite ltrDl.
split; first exact: hRange.
move=> x hx; apply: hOne.
change (NX (x - 0) <= c + 1).
have hx' : NX (0 - x) < c + 1 := hx.
rewrite sub0r inner_normN in hx'.
by rewrite subr0; exact: ltW hx'.
Qed.

(** Source for [integral_closure_flat_zero]: Federer 4.2.16(1), p. 413,
    "I_{m,K}(R^n) is F_K closed in N_{m,K}(R^n)", in the case m = 0,
    p. 414: "In case m = 0, then Q_i in P_0(R^n) and we see that ...
    hence T in P_0(R^n)".  Direct formalisation of (1) for m = 0; the
    Lipschitz neighbourhood retract hypothesis on K is not needed in this
    degree. *)
Theorem integral_closure_flat_zero :
  @integral_closure_flat_statement R h2 n 0%N.
Proof.
move=> K _ T hT hApprox.
have [gamma [W [hW [hKW [hRange hOne]]]]] := integral_closure_cutoff_exists K.
have [s ->] := integral_closure_zero_point_sums hW hKW hRange hOne hT hApprox.
exact: (@rectifiable_zero_polyhedral_iff R h2 n Full hFull K _).2
  (@compact_integer_point_sum_polyhedral R h2 n Full hFull K s).
Qed.

(** Source for [integral_closure_boundary_zero]: Federer 4.2.16(2),
    p. 413, for m = 0, from (1) for m = 0 by the first paragraph of the
    proof ("(1) implies (2)").  Direct formalisation. *)
Theorem integral_closure_boundary_zero :
  @integral_closure_boundary_statement R h2 n 0%N.
Proof.
exact: (@integral_closure_boundary_of_flat R h2 n 0%N
  integral_closure_flat_zero).
Qed.

(** Source for [integral_closure_mass_zero]: Federer 4.2.16(3), p. 413,
    for m = 0, from (2) for m = 0 ("(2) implies (3)").  Direct
    formalisation. *)
Theorem integral_closure_mass_zero :
  @integral_closure_mass_statement R h2 n 0%N.
Proof.
exact: (@integral_closure_mass_of_boundary R h2 n 0%N
  integral_closure_boundary_zero).
Qed.
End IntegralClosureZeroTheorem.
