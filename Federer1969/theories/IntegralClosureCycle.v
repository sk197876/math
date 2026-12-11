(** Federer (1969), 4.2.16, p. 414, proof of (1) for m > 0, after the
    reduction to a cycle ("we assume from now on that boundary T = 0"):

      "Whenever a in R^n we take E = {a} to obtain
         F_K(boundary [T restricted B(a,r)] - boundary [Q_i restricted
           B(a,r)]) <= F_K[T restricted B(a,r) - Q_i restricted B(a,r)]
           -> 0 as i -> oo
       for L^1 almost all r.  Moreover 4.2.1 implies T restricted B(a,r)
       and Q_i restricted B(a,r) are normal currents for L^1 almost all r.
       Whenever r satisfies these conditions we inductively use (2) and (1)
       with m replaced by m - 1 to infer
         boundary [Q_i restricted B(a,r)] in I_(m-1)(R^n) for
           i = 1, 2, 3, ...,
         boundary [T restricted B(a,r)] in I_(m-1)(R^n).
       Applying 4.2.15 we conclude T in R_m(R^n)."

    Here m = k + 1, the index K of the book is a compact Lipschitz
    neighbourhood retract L, and (1) in degree k is a hypothesis.  The
    summable sequence of the book is replaced by members Q_i of
    I_(m,L)(R^n) with F_L(T - Q_i) < 1/(i+1); the convergence "-> 0" is
    replaced by "takes arbitrarily small values", which is what (1) in
    degree k uses (IntegralClosureAlmost).  The flat estimate is the
    second integral inequality of 4.2.1, p. 396, with the index
    L cap B(a,r), followed by F_L <= F_(L cap B(a,r)).  The conclusion of
    4.2.15 is the statement of 4.2.15 in the library, under 4.2.10 in
    degree k in R^n and in R^(k+1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology
  num_normedtype.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP
  NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassBasic
  CurrentMeasurableRestriction NormalisedCurrentSealed CurrentSlicesUP
  CurrentSliceNormal
  CurrentSliceFlatLength CurrentFlatNorm CurrentFlatDualSeminormBasic
  CurrentFlatBoundary
  CurrentFlatCompactMonotone NormalCurrentsUP NormalCurrentLinear
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity LipschitzNeighbourhoodRetractUP
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityTheorem IntegralClosureStatements
  IntegralClosureAlmost IntegralClosureZeroTotal IntegralClosureZeroSlice
  IntegralClosureBall.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralClosureCycle.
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
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation F k K := (@current_flat_norm R h2 n k Full hFull K).
Local Notation Normal k K :=
  (@normal_currents_supported_in R h2 n Full hFull k K).
Local Notation Integral k K :=
  (@is_integral_current_supported_in R h2 n Full hFull k K).
Local Notation Rect k K :=
  (@is_rectifiable_current_supported_in R h2 n k Full hFull K).
Local Notation Representable k :=
  (@is_integration_representable_current R h2 n k Full hFull).
Local Notation restrict k T hT A hA :=
  (@current_measurable_restriction R h2 n k Full hFull T hT A hA).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).
Local Notation Ball a r :=
  (@current_slice_closed_sublevel R n Full (@ball_distance R n a) r).
Local Notation hBall k T hT a r :=
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull
    (@ball_distance R n a) (@ball_distance_continuous R n a) k T hT r).
Local Notation huBall a :=
  (metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local (@ball_distance_lipschitz R n a))).

Variable k : nat.

(** Source for [integral_closure_ball_restriction_difference]: Federer
    4.2.16, p. 414, "F_K[T restricted B(a,r) - Q_i restricted B(a,r)]",
    the restriction of T - Q_i to B(a,r) in the estimate of 4.2.1,
    p. 396.  Supporting lemma: restriction to B(a,r) is linear on normal
    currents (4.1.7, p. 356), for every measurability witness. *)
Lemma integral_closure_ball_restriction_difference (S Q : C k.+1)
    (hS : @is_normal_current R h2 n Full hFull k.+1 S)
    (hQ : @is_normal_current R h2 n Full hFull k.+1 Q)
    (hSQ : Representable k.+1 (S - Q)) (a : X) (r : R)
    (wSQ : measure_measurable
      (@NormalisedCurrent.measure R h2 n k.+1 Full hFull (S - Q) hSQ)
      (Ball a r)) :
  restrict k.+1 (S - Q) hSQ (Ball a r) wSQ =
  restrict k.+1 S hS.1.1 (Ball a r) (hBall k.+1 S hS.1.1 a r) -
  restrict k.+1 Q hQ.1.1 (Ball a r) (hBall k.+1 Q hQ.1.1 a r).
Proof.
have hSum := @normal_current_linear R h2 n Full hFull k.+1 (-1) Q S hQ hS.
have hLin := @current_sublevel_restriction_normal_linear R h2 n k.+1 Full
  hFull (@ball_distance R n a) (@ball_distance_continuous R n a) Q S hQ hS
  (-1) r hQ.1.1 hS.1.1 hSum.1.1.
have hEq : S - Q = (-1) *: Q + S by rewrite scaleN1r addrC.
have hRename := @current_measurable_restriction_congruence R h2 n k.+1 Full
  hFull (Ball a r) (S - Q) ((-1) *: Q + S) hSQ hSum.1.1 wSQ
  (hBall k.+1 ((-1) *: Q + S) hSum.1.1 a r) hEq.
by rewrite hRename hLin scaleN1r addrC.
Qed.

Hypothesis hFlat : @integral_closure_flat_statement R h2 n k.
Variable L : Index.
Hypothesis hL : Retract L.

(** Source for [integral_closure_ball_boundary_integral]: Federer
    4.2.16, p. 414, "Whenever r satisfies these conditions we inductively
    use (2) and (1) with m replaced by m - 1 to infer
    boundary [Q_i restricted B(a,r)] in I_(m-1)(R^n) ...,
    boundary [T restricted B(a,r)] in I_(m-1)(R^n)".  Direct
    formalisation of this inference for one radius r, with m = k + 1 and
    the index L: (2) in degree k (from (1) in degree k,
    IntegralClosureStatements) for Q restricted B(a,r), then the flat
    estimate F_L(boundary X) <= F_L(X) (4.1.12, p. 367) and (1) in degree
    k for boundary [S restricted B(a,r)]. *)
Lemma integral_closure_ball_boundary_integral (S : C k.+1)
    (hS : Representable k.+1 S) (a : X) (r : R) :
  spt k.+1 S `<=` smooth_compact_carrier L ->
  @is_normal_current R h2 n Full hFull k
    (bd k (restrict k.+1 S hS (Ball a r) (hBall k.+1 S hS a r))) ->
  (forall epsilon : R, 0 < epsilon -> exists (Q : C k.+1)
      (hQ : Representable k.+1 Q), Integral k.+1 L Q /\
    (M k (bd k (restrict k.+1 Q hQ (Ball a r) (hBall k.+1 Q hQ a r)))
      < +oo)%E /\
    (F k.+1 L (restrict k.+1 S hS (Ball a r) (hBall k.+1 S hS a r) -
      restrict k.+1 Q hQ (Ball a r) (hBall k.+1 Q hQ a r))
      < epsilon%:E)%E) ->
  Integral k L (bd k (restrict k.+1 S hS (Ball a r) (hBall k.+1 S hS a r))).
Proof.
move=> hSL hNormal hApprox.
set SB := restrict k.+1 S hS (Ball a r) (hBall k.+1 S hS a r) in hNormal
  hApprox *.
have hSBL : spt k.+1 SB `<=` smooth_compact_carrier L.
  move=> x hx; apply: hSL.
  exact: current_measurable_restriction_support_subset hx.
apply: (hFlat hL).
  split; first exact: hNormal.
  by move=> x hx; apply: hSBL; exact: current_boundary_support_subset hx.
move=> epsilon hEpsilon.
have [Q [hQ [hQI [hMass hSmall]]]] := hApprox epsilon hEpsilon.
set QB := restrict k.+1 Q hQ (Ball a r) (hBall k.+1 Q hQ a r) in hMass
  hSmall *.
have hQBRect : Rect k.+1 L QB.
  apply: (integral_closure_ball_restriction_rectifiable hL hQ a r).
  exact: integral_current_is_rectifiable_supported hQI.
have hQBI := (@integral_closure_boundary_of_flat R h2 n k hFlat L hL QB).1
  (conj hQBRect hMass).
exists (bd k QB); split; first exact: integral_current_boundary_supported hQBI.
rewrite -(linB (hom_linear (@current_boundary R h2 n k Full hFull))).
exact: le_lt_trans (current_flat_boundary_bound L (SB - QB)) hSmall.
Qed.

Variable T : C k.+1.
Hypothesis hT : Normal k.+1 L T.
Hypothesis hCycle : bd k T = 0.
Hypothesis hApprox : forall epsilon : R, 0 < epsilon -> exists Q : C k.+1,
  Integral k.+1 L Q /\ (F k.+1 L (T - Q) < epsilon%:E)%E.

(** Source for [integral_closure_cycle_ball_boundaries]: Federer 4.2.16,
    p. 414, from "Whenever a in R^n we take E = {a}" to
    "boundary [T restricted B(a,r)] in I_(m-1)(R^n)": the hypothesis of
    4.2.15, p. 411, that boundary [T restricted B(a,r)] in R_(m-1)(R^n)
    for every a and L^1 almost all r > 0.  Direct formalisation; the
    summable sequence is replaced by F_L(T - Q_i) < 1/(i+1), and
    "-> 0" by "takes arbitrarily small values" (IntegralClosureAlmost). *)
Lemma integral_closure_cycle_ball_boundaries :
  @has_rectifiable_ball_boundaries R h2 n k T hT.1.1.1.
Proof.
move=> a.
have hChoice (i : nat) : exists Q : C k.+1,
    Integral k.+1 L Q /\ (F k.+1 L (T - Q) < ((i.+1%:R)^-1)%:E)%E.
  by apply: hApprox; rewrite invr_gt0 ltr0n.
have [Q hQ] := choice hChoice.
have hQN (i : nat) : Normal k.+1 L (Q i) :=
  integral_current_normal_supported (hQ i).1.
have hDN (i : nat) : Normal k.+1 L (T - Q i).
  split; last exact: integral_closure_difference_support hT.2 (hQN i).2.
  have h := @normal_current_linear R h2 n Full hFull k.+1 (-1) (Q i) T
    (hQN i).1 hT.1.
  by rewrite scaleN1r addrC in h.
pose hLip := @ball_distance_lipschitz R n a.
pose G (i : nat) (r : R) := F k.+1
  (current_slice_compact_sublevel L (huBall a) r)
  (restrict k.+1 (T - Q i) (hDN i).1.1.1 (Ball a r)
    (@current_slice_closed_sublevel_measurable R h2 n Full hFull
      (@ball_distance R n a) (huBall a) k.+1 (T - Q i) (hDN i).1.1.1 r)).
have hG (i : nat) (r : R) : (0 <= G i r)%E.
  exact: current_flat_dual_nonnegative.
have hL0 : 0 <= metric_lipschitz_constant hLip :=
  metric_lipschitz_constant_nonnegative hLip.
have hBound (b : R) : 0 < b -> forall i : nat,
    (measure_subset_upper_integral L1 `]0%R, b[
      (partial_function_total (G i)) <=
      ((b + metric_lipschitz_constant hLip) * (i.+1%:R)^-1)%:E)%E.
  move=> hb i.
  have h := current_sublevel_restricted_flat_upper_integral hLip (hDN i) hb.
  rewrite subr0 in h.
  apply: (le_trans h).
  have hbL : (0 <= (b + metric_lipschitz_constant hLip)%:E)%E.
    by rewrite lee_fin addr_ge0 // ltW.
  have hScaled := lee_wpmul2l hbL (ltW (hQ i).2).
  by rewrite EFinM.
have hAE1 := integral_closure_almost_infimum hL0 hG hBound
  (@integral_closure_inverse_small R).
have hAE2 := @ball_restriction_normal_ae R h2 n k T hT.1 hCycle a.
have hAE3 : measure_almost_everywhere L1 (\bigcap_(i in [set: nat])
    [set r | (M k (bd k (restrict k.+1 (Q i) (hQN i).1.1.1 (Ball a r)
      (hBall k.+1 (Q i) (hQN i).1.1.1 a r))) < +oo)%E]).
  apply: (measure_almost_everywhere_countable hL1 (countableP setT)).
  move=> i _; exact: integral_closure_ball_boundary_mass (hQN i).1 a.
have hAll := measure_almost_everywhere_and hL1
  (measure_almost_everywhere_and hL1 hAE1 hAE2) hAE3.
apply: (measure_almost_everywhere_mono hL1 _ hAll).
move=> r [[hSmall [_ hNormal]] hMass] hr0.
exists L; apply: integral_current_is_rectifiable_supported.
apply: integral_closure_ball_boundary_integral hT.2 hNormal _.
move=> epsilon hEpsilon.
have [i hi] := hSmall hr0 epsilon hEpsilon.
exists (Q i), (hQN i).1.1.1; split; first exact: (hQ i).1.
split; first exact: hMass i Logic.I.
rewrite -(integral_closure_ball_restriction_difference hT.1 (hQN i).1
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull
    (@ball_distance R n a) (huBall a) k.+1 (T - Q i) (hDN i).1.1.1 r)).
apply: le_lt_trans hi.
apply: current_flat_compact_monotone.
by move=> x [hx _].
Qed.

(** Source for [integral_closure_cycle_rectifiable]: Federer 4.2.16,
    p. 414, "Applying 4.2.15 we conclude T in R_m(R^n)" (the printed
    "I_m(R^n)" there is for the cycle T, whose boundary is 0).  Direct
    formalisation for m = k + 1 under the statement of 4.2.10, p. 408,
    in degree k in R^n and in R^(k+1), as required by the library form of
    4.2.15, pp. 411–413. *)
Theorem integral_closure_cycle_rectifiable :
  @isoperimetric_4_2_10_statement R h2 n k ->
  @isoperimetric_4_2_10_statement R h2 k.+1 k ->
  @is_rectifiable_current R h2 n Full hFull k.+1 T.
Proof.
move=> hIsoN hIsoTop.
exact: (@federer_4_2_15_of_isoperimetric R h2 n k T hT.1 hCycle
  integral_closure_cycle_ball_boundaries hIsoN hIsoTop).
Qed.
End IntegralClosureCycle.
