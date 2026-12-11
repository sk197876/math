(** Federer (1969), 4.2.22, p. 418: the proof of the first conclusion
    T in F_(m,K)(R^n).  The printed proof reads:
    "Letting u(x) = dist(x, spt T) for x in R^n,
       delta > 0 with {x: u(x) <= 2 delta} c K,
       alpha in E^0(R^n) with spt alpha cap spt T = empty,
       alpha(x) = 1 if u(x) >= delta,
       R in R_m(R^n), S in R_(m+1)(R^n) with T = R + dS,
     we find that
       d(S restricted alpha) = (dS) restricted alpha - S restricted d alpha
         = - R restricted alpha - S restricted d alpha,
     hence S restricted alpha is normal.  Applying 4.2.1 we choose r so
     that
       delta < r < 2 delta and M<S restricted alpha, u, r+> < oo,
     abbreviate W = {x: u(x) > r} and infer
       (S restricted alpha) restricted W = S restricted W in R_(m+1)(R^n),
       [d(S restricted alpha)] restricted W = - R restricted W in
         R_m(R^n),
       <S restricted alpha, u, r+> in R_m(R^n) by 4.2.16(3),
       d(S restricted W) + <S restricted alpha, u, r+> + R restricted W
         = 0,
       d[S restricted (R^n ~ W)] - <S restricted alpha, u, r+>
         + R restricted (R^n ~ W) = T
     with (R^n ~ W) u u^-1{r} = {x: u(x) <= r} c Int K."
    Here R_m and R_(m+1) are the script R of 4.1.24, p. 380, and
    "restricted" stands for the symbol of 4.1.7, p. 356.
    The formal proof is [flat_chain_approximation_decomposition], for a
    nonnegative u with Lip(u) <= 1 that vanishes on spt T (the distance
    is supplied in FlatChainApproximationTheorem.v).  It follows the
    printed proof with one regrouping: the current
      R restricted (R^n ~ W) - <S restricted alpha, u, r+>
        = R + d(S restricted W)
    is shown to be rectifiable directly by 4.2.16(3) ([R'] below), since
    it lies in F_m(R^n) and has finite mass, M(d(S restricted W)) < oo
    being the choice of r through 4.2.1 ([admissible_superlevel_normal_ae],
    which rests on M<S restricted alpha, u, r+> < oo).  4.2.16(3) is
    applied with a closed ball containing the supports, which is a
    compact Lipschitz neighbourhood retract as 4.2.16 requires.  The two
    terms R' and S' = S restricted {x : u(x) <= r} then lie in R_(m,K)
    and R_(m+1,K) because their supports lie in {x : u(x) <= r} c Int K
    ([rectifiable_current_interior_index], 4.1.28 and 4.1.29). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingZero LipschitzUP TopologicalGroupUP SmoothCompactSet
  SmoothFunctionSupport MeasureAlmostUP MeasureAlmostBasic
  LebesgueScalarMeasure EuclideanLebesgueBoxes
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
  RectifiableCurrentBasic IntegralCurrentClassesUP IntegralCurrentMonotone
  IntegralCurrentUnionInclusions IntegralCurrentUnionGroups
  RectifiableNeighbourhoodRetract BoundaryRectifiabilityLocalReplacement
  IntegralClosureStatements IntegralClosureBall IntegralClosureUnconditional
  AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationSuperlevel AdmissibleDeformationRectifiableIndex
  IntegralApproximationCorollary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [flat_chain_approximation_ae_point]: supporting lemma for
    "Applying 4.2.1 we choose r so that delta < r < 2 delta",
    Federer 4.2.22, p. 418: a property of L^1 almost all r holds for
    some r in every nonempty open interval (a, b). *)
Lemma flat_chain_approximation_ae_point (R : realType) (P : set R)
    (a b : R) :
  measure_almost_everywhere (@lebesgue_scalar_measure R) P -> a < b ->
  exists r : R, [/\ a < r, r < b & P r].
Proof.
move=> hP hab; apply: contrapT=> hNo.
have hL := lebesgue_scalar_is_measure R.
have hSub : `]a, b[ `<=` ~` P.
  move=> r; rewrite /= in_itv /= => /andP [h0 h1] hr.
  by apply: hNo; exists r.
have hNull := @measure_null_subset R (real_line_metric R) _ hL _ _ hSub hP.
have hLen := @lebesgue_scalar_open_interval R a b (ltW hab).
rewrite hNull in hLen.
case: hLen=> hba.
by move: hab; rewrite -subr_gt0 -hba ltxx.
Qed.

Section FlatChainApproximationDecomposition.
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
Local Notation IntK K :=
  (norm_domain_interior NX (smooth_compact_carrier K)).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation repr p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rectifiable p T :=
  (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation E0 := (@current_smooth_space R h2 n Full hFull 0%N).
Local Notation ev0 := (@current_smooth_value R h2 n Full hFull 0%N).
Local Notation d0 := (@smooth_current_exterior_derivative R h2 n 0%N Full
  hFull).
Local Notation P k p := (@current_contraction R h2 n k p Full hFull).
Local Notation restrict p T hT A hA :=
  (@current_measurable_restriction R h2 n p Full hFull T hT A hA).

(** Source for [flat_chain_approximation_sublevel_interior]: supporting
    lemma for "{x: u(x) <= r} c Int K", Federer 4.2.22, p. 418, from
    "{x: u(x) <= 2 delta} c K" and r < 2 delta, for u with Lip(u) <= 1
    (as for u(x) = dist(x, spt T)). *)
Lemma flat_chain_approximation_sublevel_interior (K : Index) (u : X -> R)
    (s r : R) :
  (forall x y, u x <= u y + NX (x - y)) ->
  (forall y, u y <= s -> smooth_compact_carrier K y) -> r < s ->
  forall x, u x <= r -> IntK K x.
Proof.
move=> hLip hK hrs x hx.
exists (s - r); split; first by rewrite subr_gt0.
move=> h hh; apply: hK.
have := hLip (x + h) x.
rewrite addrAC subrr add0r=> hxh.
by clear -hx hh hxh; lra.
Qed.

(** Source for [flat_chain_approximation_cutoff_normal]: Federer 4.2.22,
    p. 418, "we find that d(S restricted alpha) = (dS) restricted alpha
    - S restricted d alpha = - R restricted alpha - S restricted d alpha,
    hence S restricted alpha is normal", for T = R + dS with R in
    R_(m,K'), S in R_(m+1,K') and spt alpha cap spt T = empty; the
    boundary formula is that of 4.1.7, p. 356
    ([current_scalar_boundary_contraction]). *)
Lemma flat_chain_approximation_cutoff_normal (m : nat) (K' : Index)
    (T R0 : C m) (S0 : C m.+1) (alpha : E0) :
  Rect m K' R0 -> Rect m.+1 K' S0 -> T = R0 + bd m S0 ->
  (forall x, spt m T x -> ~ smooth_function_support hNX Full ev0 alpha x) ->
  normal m.+1 (P 0%N m.+1 alpha S0).
Proof.
move=> hR0 hS0 eT hDisj.
have hR0X : repr m R0 :=
  current_finite_mass_representation (rectifiable_current_finite_mass hR0).
have hS0X : repr m.+1 S0 :=
  current_finite_mass_representation (rectifiable_current_finite_mass hS0).
pose Y0 := @current_degree_transport R h2 n Full hFull (0 + m).+1 (1 + m)
  (esym (addSn 0 m)) S0.
have hTa : P 0%N m alpha T = 0 :=
  @current_slice_contraction_disjoint_coefficient_support R h2 n Full hFull
    0%N m alpha T hDisj.
have hBdS0 : bd m S0 = T - R0 by rewrite eT [R0 + _]addrC addrK.
have hBdN : bd m (P 0%N m.+1 alpha S0) =
    - P 0%N m alpha R0 - P 1%N m (d0 alpha) Y0.
  rewrite (@current_scalar_boundary_contraction R h2 n m Full hFull S0 alpha).
  by rewrite hBdS0 linearB /= hTa sub0r.
have hR0a := @current_contraction_represented R h2 n 0%N m Full hFull alpha
  R0 hR0X.
have hDer := @current_contraction_represented R h2 n 1%N m Full hFull
  (d0 alpha) Y0 (@represented_current_degree_transport R h2 n Full hFull
    (0 + m).+1 (1 + m) (esym (addSn 0 m)) S0 hS0X).
split.
- split; first exact: (@current_contraction_represented R h2 n 0%N m.+1
    Full hFull alpha S0 hS0X).
  change (repr m (bd m (P 0%N m.+1 alpha S0))).
  rewrite hBdN.
  have h := represented_current_difference (represented_current_difference
    (@represented_current_zero R h2 n m Full hFull) hR0a) hDer.
  by rewrite sub0r in h.
- apply: (@current_support_compact_bound R h2 n m.+1 Full hFull K').
  apply: subset_trans (@current_contraction_support_subset R h2 n 0%N m.+1
    Full hFull alpha S0) _.
  exact: rectifiable_current_support hS0.
Qed.

Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Local Notation W r := (@current_slice_strict_superlevel R n Full u r).
Local Notation V r := (@current_slice_closed_sublevel R n Full u r).

(** Source for [flat_chain_approximation_sublevel_support]: supporting
    lemma for "spt[S restricted (R^n ~ W)] c {x: u(x) <= r}", Federer
    4.2.22, p. 418: the restriction of S to the closed set
    {x : u(x) <= r} is supported in it (4.1.7, p. 356). *)
Lemma flat_chain_approximation_sublevel_support (p : nat) (S : C p)
    (hS : repr p S) (r : R) :
  spt p (restrict p S hS (V r)
    (@current_slice_closed_sublevel_measurable R h2 n Full hFull u hc p S
      hS r)) `<=` [set x | u x <= r].
Proof.
move=> x hx; rewrite /=; case: (leP (u x) r)=> // hlt.
exfalso; apply: hx.2.
exists [set y | r < u y]; split; last exact: hlt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R r)).
- move=> phi hPhi.
  apply: current_measurable_restriction_test_outside=> z hz.
  have hUpper : r < u (set_val z) := hPhi _ hz.
  move=> hle; have := lt_le_trans hUpper hle; by rewrite ltxx.
Qed.

(** Source for [flat_chain_approximation_decomposition]: Federer 4.2.22,
    p. 418, the proof of "T in F_(m,K)(R^n)" quoted in the header, for a
    u admissible in the sense of 4.2.2 with Lip(u) <= 1, u = 0 on spt T
    and {x: u(x) <= 2 delta} c K.  The conclusion records r with
    delta < r < 2 delta and the decomposition
      T = [R + d(S restricted W)] + d[S restricted (R^n ~ W)]
    with both terms supported in {x: u(x) <= r} c Int K. *)
Lemma flat_chain_approximation_decomposition (m : nat) (K : Index)
    (T : C m) (delta : R) :
  @is_integral_flat_current R h2 n Full hFull m T ->
  (forall x y, u x <= u y + NX (x - y)) ->
  (forall x, spt m T x -> u x = 0) -> 0 < delta ->
  (forall x, u x <= 2 * delta -> smooth_compact_carrier K x) ->
  exists r : R, [/\ delta < r, r < 2 * delta &
    exists (A : C m) (S : C m.+1), [/\ Rect m K A, Rect m.+1 K S,
      T = A + bd m S, spt m A `<=` [set x | u x <= r] &
      spt m.+1 S `<=` [set x | u x <= r]]].
Proof.
move=> [K' [R0 [S0 [hR0 [hS0 eT]]]]] hu1 hu0 hd hK.
have er := splitr delta.
(* the cutoff alpha *)
have hpa : delta / 2 < delta by clear -hd er; lra.
have hp : forall x, spt m T x -> u x < delta / 2.
  by move=> x hx; rewrite (hu0 x hx); clear -hd er; lra.
have [alpha [c [d [hpc [hcd [hda [hSupp [hOne hDer]]]]]]]] :=
  @current_slice_cutoff_alpha_exists R h2 n Full hFull u hc (spt m T)
    (delta / 2) delta hpa hp.
have hDisj : forall x, spt m T x ->
    ~ smooth_function_support hNX Full ev0 alpha x.
  move=> x hx hS; have := hSupp x hS; rewrite /= (hu0 x hx)=> hc0.
  by clear -hd er hpc hc0; lra.
(* S restricted alpha is normal *)
pose N := P 0%N m.+1 alpha S0.
have hN : normal m.+1 N := flat_chain_approximation_cutoff_normal hR0 hS0 eT
  hDisj.
(* the radius r, by 4.2.1 *)
have hAE := @admissible_superlevel_normal_ae R h2 n u hu m.+1 N hN.
have h2d : delta < 2 * delta by lra.
have [r [hdr hr2 hNr]] := flat_chain_approximation_ae_point hAE h2d.
(* S restricted W *)
have hS0X : repr m.+1 S0 :=
  current_finite_mass_representation (rectifiable_current_finite_mass hS0).
have hAX := @current_slice_strict_superlevel_measurable R h2 n Full hFull u
  hc m.+1 S0 hS0X r.
pose S1 := restrict m.+1 S0 hS0X (W r) hAX.
have hAgree := @current_slice_cutoff_restriction_agreement R h2 n m Full hFull
  u hc S0 hS0X alpha hN.1.1 delta r (ltW hdr) hOne
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m.+1 N
    hN.1.1 r) hAX.
have hS1N : normal m.+1 S1 by rewrite /S1 -hAgree; exact: hNr.
have hS0R : rectifiable m.+1 S0 by exists K'.
have hO : @open XT [set y | r < u y] :=
  (@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R r).
have hS1R : rectifiable m.+1 S1 := @rectifiable_current_open_restriction R h2
  n Full hFull m.+1 S0 hS0X [set y | r < u y] hO hAX hS0R.
(* R' = R + d(S restricted W) is rectifiable by 4.2.16(3) *)
have [c0 [hc0 [hK'B _]]] := integral_closure_common_ball K' K'.
pose B := closed_ball_index (0 : X) c0.
have hRet := integral_closure_ball_retract (0 : X) hc0.
have hS1B : Rect m.+1 B S1.
  apply: (@rectifiable_neighbourhood_retract_index R h2 n Full hFull B hRet
    m.+1 S1).2.
  split; first exact: hS1R.
  move=> x hx; apply: hK'B; apply: (rectifiable_current_support hS0).
  exact: current_measurable_restriction_support_subset hx.
have hR0B : Rect m B R0 := rectifiable_current_compact_monotone hK'B hR0.
pose R' := R0 + bd m S1.
have hR'F : IFlat m B R' by exists R0, S1.
have [_ hBS1M] := normal_current_is_flat_finite_mass
  (normal_current_boundary hS1N).
have hR0M := rectifiable_current_finite_mass hR0.
have hR'M : (M m R' < +oo)%E.
  apply: le_lt_trans (admissible_mass_triangle _ _) _.
  by rewrite lte_add_pinfty.
have hR'B : Rect m B R' :=
  (@federer_4_2_16_3_unconditional R h2 n m B hRet R').1 (conj hR'F hR'M).
have hR'R : rectifiable m R' by exists B.
(* S' = S restricted (R^n ~ W) *)
pose hBX := @current_slice_closed_sublevel_measurable R h2 n Full hFull u hc
  m.+1 S0 hS0X r.
pose S' := restrict m.+1 S0 hS0X (V r) hBX.
have hPart : forall z, W r z <-> ~ V r z.
  move=> z; rewrite /current_slice_strict_superlevel
    /current_slice_closed_sublevel /=.
  split; first by move=> hz hle; move: hz; rewrite ltNge hle.
  by move=> hz; rewrite ltNge; apply/negP.
have eS0 : S0 = S1 + S' :=
  @current_measurable_restriction_complement_pair R h2 n m.+1 Full hFull S0
    hS0X (W r) (V r) hAX hBX hPart.
have eS' : S' = S0 - S1 by rewrite eS0 [S1 + S']addrC addrK.
have hRSub := @rectifiable_current_union_subgroup R h2 n m.+1 Full hFull.
have hS'R : rectifiable m.+1 S'.
  rewrite eS'; apply: (subgroup_mul hRSub) hS0R _.
  exact: (subgroup_inv hRSub) hS1R.
have eT' : T = R' + bd m S' by rewrite eT eS0 linearD addrA.
(* supports *)
have hS'spt : spt m.+1 S' `<=` [set x | u x <= r] :=
  @flat_chain_approximation_sublevel_support m.+1 S0 hS0X r.
have hTspt : spt m T `<=` [set x | u x <= r].
  by move=> x hx; rewrite /= (hu0 x hx); lra.
have hR'spt : spt m R' `<=` [set x | u x <= r].
  have eR' : R' = T - bd m S' by rewrite eT' addrK.
  rewrite eR'; apply: integral_approximation_support_sub hTspt _.
  exact: subset_trans (@current_boundary_support_subset R h2 n m Full hFull
    S') hS'spt.
have hIntr : forall x, u x <= r -> IntK K x :=
  flat_chain_approximation_sublevel_interior hu1 hK hr2.
exists r; split=> //.
exists R', S'; split.
- apply: (rectifiable_current_interior_index hR'R)=> x hx.
  exact: hIntr x (hR'spt x hx).
- apply: (rectifiable_current_interior_index hS'R)=> x hx.
  exact: hIntr x (hS'spt x hx).
- exact: eT'.
- exact: hR'spt.
- exact: hS'spt.
Qed.
End FlatChainApproximationDecomposition.
