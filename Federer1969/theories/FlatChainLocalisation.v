(** Federer (1969), 4.2.27, p. 432: the localisation of 4.2.16(3).
    Printed statement.  "If X in F_m(R^n), a in R^n and there exists
       Y in D_m(R^n) with M(Y) < oo and a notin spt(X - Y),
     then there exist Z in R_m(R^n) with a notin spt(X - Z)."
    Here F_m(R^n) is the script F (integral flat chains) and R_m(R^n)
    the script R (rectifiable currents) of 4.1.24, p. 381.
    The printed proof reads:
    "Choosing delta > 0 and alpha in D^0(R^n) so that
       B(a, delta) c {x: alpha(x) = 1} and X restricted alpha =
       Y restricted alpha,
     and representing X = R + dS with R in R_m(R^n), S in R_(m+1)(R^n)
     we find that d(S restricted alpha) = (dS) restricted alpha
     - S restricted d alpha = Y restricted alpha - R restricted alpha
     - S restricted d alpha has finite mass, hence S restricted alpha in
     N_(m+1)(R^n).  We apply 4.2.1 with u(x) = |x - a| for x in R^n to
     obtain a number r such that
       0 < r < delta and M<S restricted alpha, u, r+> < oo,
     note that (S restricted alpha) restricted B(a,r) = S restricted
     B(a,r) in R_(m+1)(R^n) and
       d[S restricted B(a,r)] = <S restricted alpha, u, r+>
         + [d(S restricted alpha)] restricted B(a,r)
     has finite mass, infer from 4.2.16(3) that S restricted B(a,r) in
     I_(m+1)(R^n), and conclude
       Z = R + d[S restricted B(a,r)] in R_m(R^n) with
       spt(X - Z) c R^n ~ U(a,r)."
    The formal proof [flat_chain_localisation_representable] follows these
    steps with the following adjustments.
    (a) The weight u(x) = max{0, rho - |x - a|} replaces |x - a|, and the
        open ball {x: u(x) > s} = U(a, rho - s), rho/2 < s < rho, replaces
        the closed ball B(a, r).  This lets the proof use the superlevel
        form of 4.2.1 for nonnegative Lipschitzian weights
        ([admissible_superlevel_normal_ae]), and the agreement of S
        restricted alpha and S on superlevel sets of u on which alpha = 1
        ([current_slice_cutoff_restriction_agreement]).  Then spt(X - Z)
        c R^n ~ U(a, rho - s).
    (b) alpha belongs to E^0(R^n), equals 1 on B(a, rho/2) and its support
        is disjoint from spt(X - Y); then (X - Y) restricted alpha = 0.
    (c) Only the representability of Y by integration (locally finite
        mass) is used, since normality in the library means
        representability of the current and its boundary together with
        compact support.  The printed hypothesis M(Y) < oo implies it
        ([federer_4_2_27]).
    (d) 4.2.16(3) gives d[S restricted U(a, rho - s)] in R_m(R^n), hence
        S restricted U(a, rho - s) in I_(m+1)(R^n); 4.2.16(3) is applied
        with a closed ball containing the supports, a compact Lipschitz
        neighbourhood retract as 4.2.16 requires. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingZero LipschitzUP TopologicalGroupUP SmoothCompactSet
  SmoothFunctionSupport FunctionalSupportUP MeasureAlmostUP
  MeasureAlmostBasic LebesgueScalarMeasure
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry CurrentDegreeTransport
  SmoothCurrentExteriorDerivative CurrentContraction
  CurrentContractionSupport CurrentRepresentableSmoothProducts
  CurrentRepresentableDegreeTransport CurrentRepresentableLinear
  CurrentScalarBoundaryContraction CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassBasic CurrentFiniteMassRepresentation
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentSlicesUP
  CurrentSliceCutoff CurrentSliceCutoffIntegral NormalCurrentsUP
  NormalCurrentBoundary RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentMonotone
  IntegralCurrentUnionInclusions IntegralCurrentUnionGroups
  RectifiableNeighbourhoodRetract BoundaryRectifiabilityLocalReplacement
  IntegralClosureStatements IntegralClosureBall IntegralClosureUnconditional
  AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationSuperlevel AdmissibleDeformationRectifiableIndex
  IntegralApproximationCorollary FlatChainApproximationDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatChainLocalisation.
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
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation repr p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rectifiable p T :=
  (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation iflat p T := (@is_integral_flat_current R h2 n Full hFull p T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation E0 := (@current_smooth_space R h2 n Full hFull 0%N).
Local Notation ev0 := (@current_smooth_value R h2 n Full hFull 0%N).
Local Notation d0 := (@smooth_current_exterior_derivative R h2 n 0%N Full
  hFull).
Local Notation P k p := (@current_contraction R h2 n k p Full hFull).
Local Notation restrict p T hT A hA :=
  (@current_measurable_restriction R h2 n p Full hFull T hT A hA).

(** Source for [flat_chain_localisation_weight]: the function u of
    Federer 4.2.27, p. 432 ("We apply 4.2.1 with u(x) = |x - a|"),
    modified as explained in the header: u(x) = max{0, rho - |x - a|}.
    Definition (supporting the proof). *)
Definition flat_chain_localisation_weight (a : X) (rho : R) (x : X) : R :=
  Order.max 0 (rho - NX (x - a)).

Local Notation u a rho := (flat_chain_localisation_weight a rho).

(** Source for [flat_chain_localisation_weight_admissible]: supporting
    lemma for "We apply 4.2.1 with u(x) = |x - a|", Federer 4.2.27,
    p. 432: the modified weight is nonnegative and Lipschitzian, with
    u(x) <= u(y) + |x - y|. *)
Lemma flat_chain_localisation_weight_admissible (a : X) (rho : R) :
  is_admissible_weight (u a rho) /\
  forall x y, u a rho x <= u a rho y + NX (x - y).
Proof.
have hTri := real_seminorm_triangle hNX.1.
have hLip : forall x y, `|u a rho x - u a rho y| <= NX (x - y).
  move=> x y; rewrite /flat_chain_localisation_weight.
  have e1 : x - a = (x - y) + (y - a) by rewrite addrA subrK.
  have e2 : y - a = (y - x) + (x - a) by rewrite addrA subrK.
  have h1 := hTri (x - y) (y - a); rewrite -e1 in h1.
  have h2' := hTri (y - x) (x - a); rewrite -e2 in h2'.
  have eS : NX (y - x) = NX (x - y) := real_seminorm_subtract hNX.1 y x.
  rewrite eS in h2'.
  have hx0 := real_seminorm_nonnegative hNX.1 (x - a).
  have hy0 := real_seminorm_nonnegative hNX.1 (y - a).
  case: (leP 0 (rho - NX (x - a)))=> hx; case: (leP 0 (rho - NX (y - a)))=> hy.
  - by rewrite ler_norml; apply/andP; split; lra.
  - by rewrite subr0 ger0_norm //; lra.
  - by rewrite sub0r normrN ger0_norm //; lra.
  - by rewrite subrr normr0; exact: real_seminorm_nonnegative hNX.1 _.
split; first split.
- by move=> x; rewrite /flat_chain_localisation_weight le_max lexx.
- exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _.
  by rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
- move=> x y; rewrite -lerBlDl.
  exact: le_trans (ler_norm _) (hLip x y).
Qed.

(** Source for [flat_chain_localisation_weight_gt]: supporting lemma for
    the balls U(a, r) of Federer 4.2.27, p. 432: for 0 <= s,
    u(x) > s if and only if |x - a| < rho - s. *)
Lemma flat_chain_localisation_weight_gt (a : X) (rho s : R) (x : X) :
  0 <= s -> (s < u a rho x <-> NX (x - a) < rho - s).
Proof.
move=> hs; rewrite /flat_chain_localisation_weight.
by case: (leP 0 (rho - NX (x - a)))=> h; split=> h'; lra.
Qed.

(** Source for [flat_chain_localisation_ball_complement]: supporting
    lemma for "a notin spt(X - Y)", Federer 4.2.27, p. 432: the
    complement of the support of a current contains an open ball about
    each of its points (4.1.1, p. 344, 4.1.7, p. 355). *)
Lemma flat_chain_localisation_ball_complement p (T : C p) (a : X) :
  ~ spt p T a -> exists rho : R, 0 < rho /\
    forall x, NX (x - a) < rho -> ~ spt p T x.
Proof.
move=> ha.
have [W [[hWopen hW] hWa]] : exists W,
    @smooth_functional_annihilation_open R X _ NX hNX Full _
      (@current_test_value R h2 n Full hFull p)
      (@current_value R h2 n Full hFull p T) W /\ W a.
  by apply: contrapT=> hNo; apply: ha; split.
have [rho [hrho hBall]] : norm_domain_interior NX W a.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W a).2.
  exact: open_nbhs_nbhs.
exists rho; split=> // x hx [_ hNot]; apply: hNot.
exists W; split; first by split.
by have := hBall (x - a) hx; rewrite addrC subrK.
Qed.

(** Source for [flat_chain_localisation_representable]: Federer 4.2.27,
    p. 432, the proof quoted in the header, under the hypothesis that Y
    is representable by integration (locally finite mass), which is the
    only property of Y the proof uses.  The conclusion records, beyond
    the printed one, the radius r = rho - s with spt(X - Z) c R^n ~
    U(a, r) and Z = R + d[S restricted U(a, r)] with S restricted
    U(a, r) in I_(m+1)(R^n). *)
Theorem flat_chain_localisation_representable (m : nat) (Xc Y : C m)
    (a : X) :
  iflat m Xc -> repr m Y -> ~ spt m (Xc - Y) a ->
  exists r : R, 0 < r /\ exists (Z R0 : C m) (S1 : C m.+1),
    [/\ rectifiable m Z, Z = R0 + bd m S1, rectifiable m R0,
      integral m.+1 S1 &
      forall x, spt m (Xc - Z) x -> r <= NX (x - a)].
Proof.
move=> [K' [R0 [S0 [hR0 [hS0 eX]]]]] hY ha.
have [rho [hrho hBall]] := flat_chain_localisation_ball_complement ha.
have [hu hu1] := flat_chain_localisation_weight_admissible a rho.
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
  @current_slice_cutoff_alpha_exists R h2 n Full hFull w hc
    (spt m (Xc - Y)) (rho / 4) (rho / 2) hp4 hB.
have hDisj : forall x, spt m (Xc - Y) x ->
    ~ smooth_function_support hNX Full ev0 alpha x.
  move=> x hx hS; have := hSupp x hS; rewrite /=.
  have := hB x hx; lra.
have hXY : P 0%N m alpha (Xc - Y) = 0 :=
  @current_slice_contraction_disjoint_coefficient_support R h2 n Full hFull
    0%N m alpha (Xc - Y) hDisj.
(* S restricted alpha is normal *)
have hR0X : repr m R0 :=
  current_finite_mass_representation (rectifiable_current_finite_mass hR0).
have hS0X : repr m.+1 S0 :=
  current_finite_mass_representation (rectifiable_current_finite_mass hS0).
pose Y0 := @current_degree_transport R h2 n Full hFull (0 + m).+1 (1 + m)
  (esym (addSn 0 m)) S0.
pose N := P 0%N m.+1 alpha S0.
have hBdS0 : bd m S0 = Xc - R0 by rewrite eX [R0 + _]addrC addrK.
have hXa : P 0%N m alpha Xc = P 0%N m alpha Y.
  by apply/eqP; rewrite -subr_eq0 -linearB /= hXY.
have hBdN : bd m N =
    P 0%N m alpha Y - P 0%N m alpha R0 - P 1%N m (d0 alpha) Y0.
  rewrite /N (@current_scalar_boundary_contraction R h2 n m Full hFull S0
    alpha).
  by rewrite hBdS0 linearB /= hXa.
have hYa := @current_contraction_represented R h2 n 0%N m Full hFull alpha
  Y hY.
have hR0a := @current_contraction_represented R h2 n 0%N m Full hFull alpha
  R0 hR0X.
have hDerR := @current_contraction_represented R h2 n 1%N m Full hFull
  (d0 alpha) Y0 (@represented_current_degree_transport R h2 n Full hFull
    (0 + m).+1 (1 + m) (esym (addSn 0 m)) S0 hS0X).
have hN : normal m.+1 N.
  split.
  - split; first exact: (@current_contraction_represented R h2 n 0%N m.+1
      Full hFull alpha S0 hS0X).
    change (repr m (bd m N)).
    rewrite hBdN.
    exact: represented_current_difference (represented_current_difference
      hYa hR0a) hDerR.
  - apply: (@current_support_compact_bound R h2 n m.+1 Full hFull K').
    apply: subset_trans (@current_contraction_support_subset R h2 n 0%N m.+1
      Full hFull alpha S0) _.
    exact: rectifiable_current_support hS0.
(* the level s, by 4.2.1 *)
have hAE := @admissible_superlevel_normal_ae R h2 n w hu m.+1 N hN.
have hp2 : rho / 2 < rho by lra.
have [s [hs1 hs2 hNs]] := flat_chain_approximation_ae_point hAE hp2.
have hs0 : 0 <= s by lra.
(* S restricted {w > s} *)
have hAX := @current_slice_strict_superlevel_measurable R h2 n Full hFull w
  hc m.+1 S0 hS0X s.
pose S1 := restrict m.+1 S0 hS0X
  (@current_slice_strict_superlevel R n Full w s) hAX.
have hAgree := @current_slice_cutoff_restriction_agreement R h2 n m Full hFull
  w hc S0 hS0X alpha hN.1.1 (rho / 2) s (ltW hs1) hOne
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull w hc m.+1 N
    hN.1.1 s) hAX.
have hS1N : normal m.+1 S1 by rewrite /S1 -hAgree; exact: hNs.
have hS0R : rectifiable m.+1 S0 by exists K'.
have hO : @open XT [set y | s < w y] :=
  (@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R s).
have hS1R : rectifiable m.+1 S1 := @rectifiable_current_open_restriction R h2
  n Full hFull m.+1 S0 hS0X [set y | s < w y] hO hAX hS0R.
(* d S1 is rectifiable by 4.2.16(3), hence S1 is integral *)
have [c0 [hc0 [hK'B _]]] := integral_closure_common_ball K' K'.
pose B := closed_ball_index (0 : X) c0.
have hRet := integral_closure_ball_retract (0 : X) hc0.
have hS1B : Rect m.+1 B S1.
  apply: (@rectifiable_neighbourhood_retract_index R h2 n Full hFull B hRet
    m.+1 S1).2.
  split; first exact: hS1R.
  move=> x hx; apply: hK'B; apply: (rectifiable_current_support hS0).
  exact: current_measurable_restriction_support_subset hx.
have hBdF : IFlat m B (bd m S1).
  exists 0, S1; split; first exact: rectifiable_current_zero.
  by split; [exact: hS1B | rewrite add0r].
have [_ hBdM] := normal_current_is_flat_finite_mass
  (normal_current_boundary hS1N).
have hBdB : Rect m B (bd m S1) :=
  (@federer_4_2_16_3_unconditional R h2 n m B hRet (bd m S1)).1
    (conj hBdF hBdM).
have hS1I : integral m.+1 S1 by exists B; split.
have hBdR : rectifiable m (bd m S1) by exists B.
(* Z = R + d S1 *)
have hR0R : rectifiable m R0 by exists K'.
have hRSub := @rectifiable_current_union_subgroup R h2 n m Full hFull.
have hZR : rectifiable m (R0 + bd m S1) := subgroup_mul hRSub hR0R hBdR.
(* the support of X - Z *)
pose hVX := @current_slice_closed_sublevel_measurable R h2 n Full hFull w hc
  m.+1 S0 hS0X s.
pose S' := restrict m.+1 S0 hS0X
  (@current_slice_closed_sublevel R n Full w s) hVX.
have hPart : forall z, @current_slice_strict_superlevel R n Full w s z <->
    ~ @current_slice_closed_sublevel R n Full w s z.
  move=> z; rewrite /current_slice_strict_superlevel
    /current_slice_closed_sublevel /=.
  split; first by move=> hz hle; move: hz; rewrite ltNge hle.
  by move=> hz; rewrite ltNge; apply/negP.
have eS0 : S0 = S1 + S' :=
  @current_measurable_restriction_complement_pair R h2 n m.+1 Full hFull S0
    hS0X _ _ hAX hVX hPart.
have eXZ : Xc - (R0 + bd m S1) = bd m S'.
  rewrite eX {1}eS0 linearD /=.
  by rewrite opprD addrACA subrr add0r addrC addKr.
have hS'spt : spt m.+1 S' `<=` [set x | w x <= s] :=
  @flat_chain_approximation_sublevel_support R h2 n w hu m.+1 S0 hS0X s.
exists (rho - s); split; first lra.
exists (R0 + bd m S1), R0, S1; split=> //.
move=> x; rewrite eXZ=> hx.
have hxs : w x <= s.
  exact: hS'spt x (@current_boundary_support_subset R h2 n m Full hFull S' x
    hx).
rewrite leNgt; apply/negP=> hlt.
have := (flat_chain_localisation_weight_gt a rho x hs0).2 hlt.
rewrite -/w; lra.
Qed.

(** Source for [federer_4_2_27]: Federer 4.2.27, p. 432, direct
    formalisation of the proposition: "If X in F_m(R^n), a in R^n and
    there exists Y in D_m(R^n) with M(Y) < oo and a notin spt(X - Y),
    then there exist Z in R_m(R^n) with a notin spt(X - Z)." *)
Theorem federer_4_2_27 (m : nat) (Xc : C m) (a : X) :
  iflat m Xc ->
  (exists Y : C m, (M m Y < +oo)%E /\ ~ spt m (Xc - Y) a) ->
  exists Z : C m, rectifiable m Z /\ ~ spt m (Xc - Z) a.
Proof.
move=> hX [Y [hY ha]].
have [r [hr [Z [R0 [S1 [hZ _ _ _ hSpt]]]]]] :=
  flat_chain_localisation_representable hX
    (current_finite_mass_representation hY) ha.
exists Z; split=> // hx.
by have := hSpt a hx; rewrite subrr (real_seminorm_zero hNX.1); lra.
Qed.

End FlatChainLocalisation.
