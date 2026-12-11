(** Federer (1969), 4.2.15, pp. 411–412: the local replacement
    step.  Let T be a normal cycle of degree m in R^n, a a point
    with ||T|| B(a,delta) < (c delta)^m for some delta > 0, where
    c = (4 (gamma + 1) m)^-1, and assume that boundary [T restricted
    to B(a,r)] is rectifiable for L^1 almost all r > 0.  By 2.9.19
    there is 0 < r < delta with M(boundary [T restricted to B(a,r)])
    <= f'(r) and f'(r) small (p. 411, last lines); 4.2.10 in degree
    m - 1 (or, if m = 1, the mass gap of integral 0-currents) yields
    S with boundary S = boundary [T restricted to B(a,r)],
    M(S) <= f(r)/4 and spt S in B(a,r) (p. 412, lines 5–9), and the
    cone of 4.1.11 yields Z with boundary Z = S - T restricted to
    B(a,r) and M(Z) <= 2 r f(r) (p. 412, lines 10–13).  Here
    f(r) = ||T|| B(a,r).  The choice of c is a special case of the
    choice of xi and eta on p. 411 (xi = 1/4). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet CurrentDomain
  CurrentSpaces CurrentBoundary CurrentBoundarySquared CurrentBoundarySupport
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassTriangle CurrentSliceFlatLength
  CurrentFiniteMassRepresentation CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalCurrentsUP IntegralCurrentInclusions
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP CurrentSliceMass CurrentSupportGeometry
  EuclideanNormClosedBalls FlatCurrentsUP IntegralCurrentClassesUP
  RectifiableCurrentBasic RectifiableCurrentWitnesses
  RectifiableZeroPolyhedral PolyhedralCurrentUnion FiniteIntegerPointMassGap
  MeasureUP MeasureBasic MeasureAlmostUP LebesgueScalarMeasure
  RealCurveDerivativeUP PositiveRadiusLimits RealPower ExtendedPositivePower
  RealPowerNaturalHausdorff
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityMonotone BoundaryRectifiabilityCone
  BoundaryRectifiabilityRetraction BoundaryRectifiabilityBallMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ClosedBallIndex.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).

(** Source for [closed_ball_set_compact]: B(a,r) is compact,
    Federer 2.10.43, p. 201, and 4.1.2, p. 347. *)
Lemma closed_ball_set_compact (a : X) (r : R) :
  @compact XT [set x : XT | NX (x - a) <= r].
Proof.
rewrite -euclidean_norm_closed_ballE.
exact: euclidean_norm_closed_ball_compact.
Qed.

(** Source for [closed_ball_index]: B(a,r) as a compact index K of
    Federer 4.1.1, p. 343, used for the cone over a current with
    support in B(a,r) on p. 412. *)
Definition closed_ball_index (a : X) (r : R) : smooth_compact_set hNX Full :=
  @Build_smooth_compact_set R X NX hNX Full [set x | NX (x - a) <= r]
    (fun _ _ => Logic.I) (closed_ball_set_compact (a:=a) (r:=r)).
End ClosedBallIndex.

(** Source for [replacement_constant]: the number
    c = (4 (gamma + 1) m)^-1 playing the part of [alpha(m) eta]^(1/m)
    in Federer 4.2.15, p. 411. *)
Definition replacement_constant (R : realType) (gamma : R) (m : nat) : R :=
  (4 * (gamma + 1) * m%:R)^-1.

Section BoundaryFilling.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).

(** Source for [ball_boundary_filling]: if boundary Q is
    rectifiable, spt Q lies in B(a,r) and
    M(boundary Q) <= y^k / (4 (gamma + 1)), then some S has
    boundary S = boundary Q, M(S) <= y^(k+1) / 4 and spt S in
    B(a,r).  For k > 0 this is 4.2.10 in degree k with constant
    gamma followed by the retraction onto B(a,r); for k = 0 the
    boundary is an integral 0-current of mass less than 1, hence 0.
    Federer 4.2.15, p. 412, lines 5–9. *)
Lemma ball_boundary_filling (a : X) (r gamma : R) k (Q : C k.+1) (y : R) :
  0 < r -> 0 <= gamma -> 0 <= y ->
  (forall j, k = j.+1 ->
    @isoperimetric_inequality_with_constant R h2 n gamma j) ->
  @is_rectifiable_current R h2 n Full hFull k (bd k Q) ->
  (M k (bd k Q) <= ((4 * (gamma + 1))^-1 * y ^+ k)%:E)%E ->
  (forall x, spt k.+1 Q x -> NX (x - a) <= r) ->
  exists S : C k.+1, bd k S = bd k Q /\
    (M k.+1 S <= (y ^+ k.+1 / 4)%:E)%E /\
    (forall x, spt k.+1 S x -> NX (x - a) <= r).
Proof.
move=> hr hgamma hy.
have h4 : 0 < 4 * (gamma + 1) by lra.
case: k Q => [|j] Q hIso hRect hMass hSpt.
  have [K hK] : @is_integral_polyhedral_current R h2 n 0%N Full hFull
      (bd 0%N Q) by apply/rectifiable_zero_polyhedral_union_iff.
  have hZero : bd 0%N Q = 0.
    apply: (integral_polyhedral_zero_mass_gap hK).
    apply: (le_lt_trans hMass).
    by rewrite expr0 mulr1 lte_fin invf_lt1 //; lra.
  exists 0; split; first by rewrite hom_value_zero hZero.
  split; first by rewrite current_mass_zero lee_fin divr_ge0 ?exprn_ge0.
  move=> x hx.
  exact: (current_support_zero_subset (closed_ball_index a r) hx).
have hW : @is_integral_current R h2 n Full hFull j.+1 (bd j.+1 Q).
  have [K hK] := hRect; exists K; split; first exact: hK.
  by rewrite current_boundary_squared; exact: rectifiable_current_zero.
have [S [hS [hSW hPow]]] := hIso j erefl hFull (bd j.+1 Q) hW
  (current_boundary_squared Q).
have hfac : gamma * (4 * (gamma + 1))^-1 <= 4^-1.
  rewrite invfM mulrCA -[X in _ <= X]mulr1.
  apply: ler_wpM2l; first by rewrite invr_ge0.
  by rewrite ler_pdivrMr; lra.
have hRHS : (gamma%:E * M j.+1 (bd j.+1 Q) <= (y ^+ j.+1 / 4)%:E)%E.
  apply: (le_trans (lee_wpmul2l _ hMass)); first by rewrite lee_fin.
  rewrite -EFinM lee_fin mulrA [X in _ <= X]mulrC.
  by apply: ler_wpM2r; [exact: exprn_ge0 | exact: hfac].
have hPow' := le_trans hPow hRHS.
have hS0 := current_mass_nonnegative S.
case hMS : (M j.+2 S) hPow' hS0 => [s| |]; last 2 first.
- by rewrite /= leye_eq.
- by move=> _; rewrite leeNy_eq.
rewrite /= lee_fin => hPow' hs0; rewrite lee_fin in hs0.
have hsy := isoperimetric_power_bound hs0 hy hPow'.
have [KS hKS] := hS.
have hSFlat : @is_flat_current R h2 n j.+2 Full hFull S.
  by exists KS; exact: rectifiable_current_flat_supported hKS.1.
have hBSFlat : @is_flat_current R h2 n j.+1 Full hFull (bd j.+1 S).
  by exists KS; exact: rectifiable_current_flat_supported hKS.2.
have hSfin : (M j.+2 S < +oo)%E by rewrite hMS ltry.
have hSptB x : spt j.+1 (bd j.+1 S) x -> NX (x - a) <= r.
  rewrite hSW => hx; apply: hSpt; exact: current_boundary_support_subset hx.
have [S' [hS'B [hS'M hS'spt]]] :=
  ball_retraction_filling hr hSFlat hBSFlat hSfin hSptB.
exists S'; split; first by rewrite hS'B.
split; last exact: hS'spt.
by apply: (le_trans hS'M); rewrite hMS lee_fin.
Qed.
End BoundaryFilling.

Section LocalReplacement.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Variable k : nat.
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : bd k T = 0.
Variable a : X.
Local Notation hT := hNormal.1.1.
Local Notation f := (ball_mass hT a).
Let hFinite := (normal_current_flat_finite_mass hNormal).2.

(** Source for [ball_local_replacement]: Federer 4.2.15,
    p. 411, line 17, to p. 412, line 13.  If
    ||T|| B(a,delta) < (c delta)^m, then for some 0 < r < delta
    there are S and Z with M(S) <= ||T|| B(a,r) / 4,
    boundary Z = S - T restricted to B(a,r), and
    M(Z) <= 2 r ||T|| B(a,r).  The bound on Z replaces
    F_(B(a,r))[S - T restricted to B(a,r)] < r ||T|| B(a,r) of the
    printed proof (with the factor 2 from M(S) + ||T|| B(a,r)). *)
Theorem ball_local_replacement (gamma delta : R) :
  0 <= gamma ->
  (forall j, k = j.+1 ->
    @isoperimetric_inequality_with_constant R h2 n gamma j) ->
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set r | 0 < r -> @is_rectifiable_current R h2 n Full hFull k
      (bd k (ball_restriction hT a r))] ->
  0 < delta ->
  f delta < (replacement_constant gamma k.+1 * delta) ^+ k.+1 ->
  exists r, 0 < r < delta /\ exists (S : C k.+1) (Z : C k.+2),
    (M k.+1 S <= (f r / 4)%:E)%E /\
    bd k.+1 Z = S - ball_restriction hT a r /\
    (M k.+2 Z <= (2 * r * f r)%:E)%E.
Proof.
move=> hgamma hIso hRect hdelta hSmall.
have hm : 0 < k.+1%:R :> R by rewrite ltr0n.
pose c := replacement_constant gamma k.+1.
have hc : 0 < c.
  rewrite /c /replacement_constant invr_gt0; apply: mulr_gt0 => //; lra.
pose g x := real_power (f x) (k.+1%:R)^-1.
have hf0 x : 0 <= f x := ball_mass_ge0 hT a hFinite x.
have hfg x : g x ^+ k.+1 = f x.
  rewrite /g -real_power_natural_exponent ?real_power_nonnegative //.
  rewrite (real_power_positive_iterate (hf0 x)) ?invr_gt0 //.
  by rewrite mulVf ?pnatr_eq0 // (real_power_one_exponent (hf0 x)).
have hMono x y : x <= y -> g x <= g y.
  move=> hxy; apply: real_power_monotone (hf0 x) _ _.
    exact: ball_mass_nondecreasing hT a hFinite x y hxy.
  by rewrite invr_gt0.
have hGap : g delta - g 0 < c * delta.
  have hcd : 0 <= c * delta by rewrite mulr_ge0 // ltW.
  have hroot : real_power ((c * delta) ^+ k.+1) (k.+1%:R)^-1 = c * delta.
    by rewrite -(real_power_natural_exponent k.+1 hcd) real_power_root_cancel.
  apply: (@le_lt_trans _ _ (g delta)).
    by rewrite lerBlDr lerDl /g real_power_nonnegative.
  rewrite -hroot /g; apply: real_power_strict_monotone (hf0 delta) hSmall _.
  by rewrite invr_gt0.
have [r [v [/andP [hr0 hrd] [hGr [hDer hvc]]]]] :=
  monotone_derivative_below_slope hMono hRect hdelta hGap.
pose Q := ball_restriction hT a r.
pose v' := v * (k.+1%:R * g r ^+ k).
have hfDer : has_real_curve_derivative f r v'.
  have h := real_curve_power_derivative k.+1 hDer.
  have hfun : (fun x => g x ^+ k.+1) = f by apply: funext => x; exact: hfg.
  by rewrite hfun in h.
have hMW : (M k (bd k Q) <= v'%:E)%E.
  apply: (le_trans (ball_restriction_boundary_mass hNormal hCycle a r)).
  apply: (positive_radius_lower_limit_le_derivative hfDer) => h hh.
  rewrite inver gt_eqF // EFinM.
  apply: lee_wpmul2r; first by rewrite lee_fin invr_ge0 ltW.
  exact: (ball_band_mass_le hT a hFinite r hh).
have hv' : v' <= (4 * (gamma + 1))^-1 * g r ^+ k.
  have -> : (4 * (gamma + 1))^-1 * g r ^+ k = c * (k.+1%:R * g r ^+ k).
    by rewrite /c /replacement_constant [(_ * k.+1%:R)^-1]invfM -mulrA mulKf
      // pnatr_eq0.
  apply: ler_wpM2r; last exact: ltW.
  by rewrite mulr_ge0 ?ler0n ?exprn_ge0 ?real_power_nonnegative.
have hMQ : (M k (bd k Q) <= ((4 * (gamma + 1))^-1 * g r ^+ k)%:E)%E.
  by apply: (le_trans hMW); rewrite lee_fin.
have [S [hSB [hSM hSspt]]] := @ball_boundary_filling R h2 n a r gamma k Q
  (g r) hr0 hgamma (real_power_nonnegative _ _) hIso (hGr hr0) hMQ
  (fun x hx => @ball_restriction_support_ball R h2 n a r k.+1 T hT x hx).
rewrite hfg in hSM.
pose P := S - Q.
have hPsub : spt k.+1 P `<=`
    smooth_compact_carrier (closed_ball_index a r).
  have -> : P = (-1) *: Q + S by rewrite scaleN1r addrC.
  apply: current_support_linear_subset => x hx.
    exact: (@ball_restriction_support_ball R h2 n a r k.+1 T hT x hx).
  exact: hSspt.
have hCompact := current_support_compact_bound hPsub.
have hPB : bd k P = 0 by rewrite linearB /= hSB subrr.
pose Z := point_cone a hCompact.
have hQM : M k.+1 Q = (f r)%:E.
  by rewrite current_measurable_restriction_mass (ball_mass_value hT a hFinite).
have hSfin : (M k.+1 S < +oo)%E.
  by apply: (le_lt_trans hSM); rewrite ltry.
have hQfin : (M k.+1 (- Q) < +oo)%E by rewrite current_mass_negate hQM ltry.
have hPle : (M k.+1 P <= (f r / 4 + f r)%:E)%E.
  apply: (le_trans (current_finite_mass_triangle hSfin hQfin)).
  by rewrite current_mass_negate hQM EFinD; apply: leeD.
have hP0 := current_mass_nonnegative P.
have hPfin : (M k.+1 P < +oo)%E by apply: (le_lt_trans hPle); rewrite ltry.
have hPm : M k.+1 P = (fine (M k.+1 P))%:E by rewrite fineK // ge0_fin_numE.
have hZ := @point_cone_mass_bound R h2 n a k P hCompact
  (current_finite_mass_representation hPfin) (fine (M k.+1 P)) r hPm
  (ltW hr0) (fun x hx => hPsub x hx).
exists r; split; first by rewrite hr0 hrd.
exists S, Z; split; first exact: hSM.
split; first exact: point_cone_boundary_cycle hPB.
apply: (le_trans hZ); rewrite lee_fin.
have hmass : fine (M k.+1 P) <= f r / 4 + f r.
  by rewrite -lee_fin -hPm.
rewrite [2 * r]mulrC -mulrA; apply: ler_wpM2l; first exact: ltW.
have := hf0 r; lra.
Qed.
End LocalReplacement.
