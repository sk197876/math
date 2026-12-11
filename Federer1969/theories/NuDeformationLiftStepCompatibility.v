(** Federer (1969), 4.2.26, p. 431. The modular limit of each
    cubical homotopy step agrees with the actual step of a
    rectifiable lift. The comparison uses common regular cuts
    and ordinary mass continuity at each fixed positive level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentMassSealed
  CurrentIntegrationCriterion CurrentSupportGeometry CurrentSliceFlatLength
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentFiniteSums
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionIntegralWeight
  EuclideanClosedSupportTube PartialFunctionUP PartialFunctionBasic
  MeasureSubsetIntegral
  AdmissibleDeformationUP AdmissibleDeformationChainImage
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremCompact DeformationTheoremTranslation
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuMassApprox
  NuDeformationLimitFlat NuDeformationLimitAlgebra
  NuDeformationCutoffIntegral NuDeformationCubicalTail NuDeformationUnitImages
  NuDeformationTranslationIntegral NuDeformationRectifiableImageChain
  NuDeformationLiftCutOperators NuDeformationLiftRawCutComparison
  NuDeformationLiftRectifiableStep.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftStepCompatibility.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation M m := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Rep m :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation RectK m K :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull K).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables nu p i : nat.
Hypotheses (hp : (p <= n)%N) (hpi : (p <= i)%N) (hi : (i <= n)%N).
Variable a : E.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation v := (@deformation_weight R n p a).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation u x := (@cubical_retraction_weight R n p (x + a)).
Local Notation g d := (@deformation_map R n d a).
(** Source for [hfLiftStepCompatibility]: Federer 4.2.26, p. 431,
    the admissibility witness for the earlier deformation map. *)
Let hfLiftStepCompatibility := @deformation_map_admissible R n p i a hn hp
  hpi (leqW hi).
(** Source for [hgLiftStepCompatibility]: Federer 4.2.26, p. 431,
    the admissibility witness for the next deformation map. *)
Let hgLiftStepCompatibility := @deformation_map_admissible R n p i.+1 a hn hp
  (leqW hpi) hi.
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation cut T hT r :=
  (@nu_deformation_superlevel_cut R h2 n v hv p T hT r).
Local Notation step := (@deformation_step R h2 n p i a p).
Local Notation raw :=
  (@admissible_chain_image R h2 n n v hv (g i) (g i.+1)
  hfLiftStepCompatibility hgLiftStepCompatibility p).
Local Notation lift T hT := (@nu_admissible_rectifiable_deformation_chain
  R h2 n n p v hv (g i) (g i.+1) hfLiftStepCompatibility
  hgLiftStepCompatibility T hT).
Local Notation wf := (partial_function_total
  (fun x : E => @cubical_weight_power R n p (a + x))).
Local Notation B r := ([set x : E | 0 < v x /\ ~ (r < v x)]).
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Hypothesis hL : forall x, tube (car CC) x -> Int (car L) x.
Local Notation Intg J :=
  (@is_integral_current_supported_in R h2 n Full hFull p J).
Local Notation Fnu J m := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation rRep T hT :=
  (@integral_current_normal_supported R h2 n Full hFull K p T hT).1.1.1.
Variable T : C p.
Variable hT : Rep p T.
Variables Y Z : nat -> C p.
Hypotheses (hY : forall k, Intg K (Y k)) (hZ : forall k, Intg K (Z k)).
Hypothesis hYsum : exists b : R, forall N,
  (\sum_(k < N) Fnu K p (Y k.+1 - Y k) <= b%:E)%E.
Hypothesis hCross : exists b : R, forall N,
  (\sum_(k < N) Fnu K p (Y k - Z k) <= b%:E)%E.
Hypothesis hOrd : forall k, @is_admissible_current R h2 n v p (Y k).
Local Notation rho k :=
  (@deformation_variation R h2 n p (Y k) (rRep (Y k) (hY k))).
Variable phi : nat -> nat.
Hypothesis hPhi : forall k, (k <= phi k)%N.
Hypothesis hTail : forall e : R, 0 < e -> exists delta : R, 0 < delta /\
  exists N, forall k, (N <= k)%N -> forall A : set E,
    (forall x, A x -> @cubical_retraction_weight R n p (a + x) <= delta) ->
    (measure_subset_upper_integral (rho (phi k)) A wf <= e%:E)%E.
Hypothesis hMassError : forall e : R, 0 < e -> exists N, forall k,
  (N <= k)%N -> (M p (Z k - T) < e%:E)%E.
Local Notation Ycut r k := (cut (Y k) (rRep (Y k) (hY k)) r).
Local Notation Zcut r k := (cut (Z k) (rRep (Z k) (hZ k)) r).

(** Source for [nu_deformation_rectifiable_lift_step_flat_limit]:
    the two representatives yield the same homotopy class
    in the deformation on p. 431. Use the paired cuts of
    Federer 4.2.26, p. 427 and the weighted estimates of
    4.2.2, p. 397. This includes the constant polyhedral lift. *)
Theorem nu_deformation_rectifiable_lift_step_flat_limit :
  RectK p K T -> (W (deformation_variation hT) p a < +oo)%E ->
  RectK p.+1 L (lift T hT) /\
  @nu_deformation_flat_limit R h2 n Full hFull nu L p.+1 (lift T hT)
    (fun k => step (Y (phi k))).
Proof.
move=> hTK hFin.
have [hLift hLiftR] := @nu_deformation_lift_rectifiable_step_laws
  R h2 n hn p i hp hpi hi a ha K CC L hKC hL T hT hTK hFin.
split; first exact hLiftR.
move=> e he.
pose eta := e / 5.
have hEta : 0 < eta by rewrite /eta divr_gt0 ?ltr0n.
have hnR : 0 < (n%:R : R) by rewrite ltr0n.
have hInv : 0 < (n%:R : R)^-1 by rewrite invr_gt0.
pose c := (n%:R : R)^+p.+1.
have hc : 0 < c by rewrite /c exprn_gt0.
have hcE : (0 <= c%:E)%E by rewrite lee_fin ltW.
have hec : 0 < eta / c by rewrite divr_gt0.
have [delta [hDelta [N0 hN0]]] := @hTail _ hec.
have [d [hd hLiftNear]] := @hLift eta hEta.
pose b := Num.min d (delta / n%:R).
have hb : 0 < b by rewrite /b lt_min hd divr_gt0.
have [r [hr [hrb [hLocal hCompare]]]] :=
  @nu_deformation_lift_cut_operators_compare R h2 n hn nu p i hp hpi hi
    a ha K CC L hKC hL Y Z hY hZ hYsum hCross b hb.
have hbd : b <= d by rewrite /b ge_min lexx.
have hbdelta : b <= delta / n%:R by rewrite /b ge_min lexx orbT.
have hrd := lt_le_trans hrb hbd.
have hrdelta := lt_le_trans hrb hbdelta.
have hBSmall x : B r x -> @cubical_retraction_weight R n p (a + x) <= delta.
  move=> [_ hx].
  have hx' : v x <= r by rewrite leNgt; apply/negP.
  have h := le_lt_trans hx' hrdelta.
  rewrite /deformation_weight (ltr_pM2r hInv) in h.
  by rewrite addrC; exact: ltW.
have [N1 hN1] := @hCompare eta hEta.
pose c' := (n%:R * (r^-1 ^+ p) : R).
have hc' : 0 < c' by rewrite /c' mulr_gt0 // exprn_gt0 ?invr_gt0.
have hc'E : (0 <= c'%:E)%E by rewrite lee_fin ltW.
have hec' : 0 < eta / c' by rewrite divr_gt0.
have [N2 hN2] := @hMassError _ hec'.
have [hRawR _] := @nu_deformation_lift_raw_step_supported
  R h2 n hn p i hp hpi hi a ha K CC L hKC hL T hT r hTK hr.
have hEnd : (Fnu L p.+1 (raw (cut T hT r) - lift T hT) <= eta%:E)%E.
  apply: le_trans (nu_flat_size_le_rect_mass nu
    (rectifiable_current_subtract hRawR hLiftR)) _.
  rewrite -[raw (cut T hT r) - lift T hT]opprB current_mass_negate.
  exact: (@hLiftNear r hr hrd).
have hKL x : tube (car K) x -> Int (car L) x.
  move=> hx; apply: hL.
  have hKsub y (hy : car K y) : car CC y :=
    @norm_domain_interior_member R X NX hNX (car CC) y (@hKC y hy).
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _
    hKsub (lexx _) x hx).
exists (maxn N0 (maxn N1 N2))=> k hk.
have hk' := leq_trans hk (hPhi k).
have h0 := leq_trans (leq_maxl N0 (maxn N1 N2)) hk.
have h1 := leq_trans (leq_maxl N1 N2)
  (leq_trans (leq_maxr N0 (maxn N1 N2)) hk').
have h2' := leq_trans (leq_maxr N1 N2)
  (leq_trans (leq_maxr N0 (maxn N1 N2)) hk').
pose l := phi k.
have [hNY [hNZ [_ _ hYC hZC]]] := hLocal l.
have eRep :
    (admissible_current_degree (hOrd l)).1.1.1 = rRep (Y l) (hY l).
  exact: Prop_irrelevance.
have hNY' : @is_normal_current R h2 n Full hFull p
    (cut (Y l) (admissible_current_degree (hOrd l)).1.1.1 r).
  by rewrite eRep.
have [_ hYtail] := @nu_deformation_cubical_positive_tail
  R h2 n hn p i hp hpi hi a ha (Y l) (hOrd l) r hr hNY'.
rewrite eRep in hYtail.
have hYmass := hN0 k h0 (B r) hBSmall.
have hYscaled := lee_wpmul2l hcE hYmass.
have hCancel c0 : 0 < c0 -> (c0%:E * (eta / c0)%:E = eta%:E)%E.
  by move=> hc0; rewrite -EFinM mulrC divfK ?gt_eqF.
rewrite (hCancel _ hc) in hYscaled.
have [_ hYR _] := @nu_deformation_unit_images_rectifiable R h2 n hn
  p i hp hpi hi a ha (Y l) (hOrd l) K L hKL
  (integral_current_is_rectifiable_supported (hY l)).
have hFirst : (Fnu L p.+1 (step (Y l) - step (Ycut r l)) <= eta%:E)%E.
  apply: le_trans (nu_flat_size_le_rect_mass nu
    (rectifiable_current_subtract hYR hYC)) _.
  exact: le_trans hYtail hYscaled.
have hSecond := ltW (@hN1 l h1).2.
have hZpos x : spt p (Zcut r l) x -> 0 < u x.
  move=> hx; have hvpos := lt_le_trans hr
    (@nu_deformation_cubical_cut_support_level R h2 n p a
      (Z l) (rRep (Z l) (hZ l)) r x hx).
  by move: hvpos; rewrite /deformation_weight (pmulr_lgt0 _ hInv).
have eZ := @deformation_step_compact R h2 n p i a p (Zcut r l)
  hfLiftStepCompatibility hgLiftStepCompatibility hn hNZ hZpos.
have [_ hZmass] := @nu_deformation_raw_cut_mass_difference
  R h2 n hn p i hp hpi hi a ha K (Z l) T (rRep (Z l) (hZ l)) hT r
  (integral_current_is_rectifiable_supported (hZ l)) hTK hr.
have hZscaled := lee_wpmul2l hc'E (ltW (@hN2 l h2')).
rewrite (hCancel _ hc') in hZscaled.
have hThird :
    (Fnu L p.+1 (step (Zcut r l) - raw (cut T hT r)) <= eta%:E)%E.
  apply: le_trans (nu_flat_size_le_rect_mass nu
    (rectifiable_current_subtract hZC hRawR)) _.
  rewrite eZ; exact: le_trans hZmass hZscaled.
rewrite -[lift T hT - step (Y l)]opprB nu_flat_size_opp.
have -> : step (Y l) - lift T hT =
    ((step (Y l) - step (Ycut r l)) +
      (step (Ycut r l) - step (Zcut r l))) +
    ((step (Zcut r l) - raw (cut T hT r)) +
      (raw (cut T hT r) - lift T hT)).
  by rewrite !addrA !subrK.
have hSum A A' : (Fnu L p.+1 (A + A') <= Fnu L p.+1 A + Fnu L p.+1 A')%E.
  exact: nu_flat_size_add_any.
apply: le_lt_trans (hSum _ _) _.
apply: le_lt_trans (leeD (le_trans (hSum _ _) (leeD hFirst hSecond))
  (le_trans (hSum _ _) (leeD hThird hEnd))) _.
by rewrite -!EFinD lte_fin /eta; lra.
Qed.
(** Source for [nu_deformation_lift_step_normal_agreement]:
    the two actual step constructions agree on an admissible
    normal lift, including the integral polyhedral lifts in
    Federer 4.2.26(8) and (9), p. 431. *)
Lemma nu_deformation_lift_step_normal_agreement
    (hAdm : @is_admissible_current R h2 n v p T) :
  lift T hT = step T.
Proof.
rewrite (@nu_admissible_rectifiable_deformation_chain_normal
  R h2 n n p v hv (g i) (g i.+1) hfLiftStepCompatibility
  hgLiftStepCompatibility T hT
  (admissible_current_degree hAdm)).
by rewrite (@deformation_step_eq R h2 n p i a p T hfLiftStepCompatibility
  hgLiftStepCompatibility hAdm).
Qed.
End NuDeformationLiftStepCompatibility.
