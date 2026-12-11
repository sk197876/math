(** Federer (1969), 4.2.9, pp. 406-407: admissibility of T and dT for
    the weights v_k = (u_k o tau_a)/n of the proof of the deformation
    theorem, the identity sigma_n#v T = T for the last map sigma_n
    (the identity of R^n), and total forms of the pushforwards
    (g_i)#v_k T and of the deformation chains H_v_k(g_i, g_(i+1))T
    of 4.2.2, p. 397, used on p. 407.  Here g_i = sigma_i o tau_a for
    i <= n and g_(n+1) is the identity (DeformationTheoremWeight.v).

    Federer's hypotheses on the translation a (p. 406) are
      ||T||{u_m o tau_a = 0} = 0,  ||T||((u_m o tau_a)^-m) < oo,
    and the same for dT with m - 1; in the notation of 4.2.2 they say
    that T is (u_m o tau_a) admissible in degree m, which is the form
    [is_admissible_degree_current (fun x => u m (x + a)) T] used
    below.  Since v_k^-p = n^p (u_k o tau_a)^-p, and u_l <= u_k for
    l <= k, such currents are v_k admissible ("T are v admissible",
    "dT are w admissible", p. 406). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  NormOpenDomainLaws CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation NormalCurrentsUP FlatCurrentsUP
  IntegralCurrentInclusions CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP
  CurrentSliceFlatLength CurrentOpenRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSourceNeighbourhood MeasureUP MeasureBasic
  MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureContinuityAbove ExtendedRealOrderLimit ArchimedeanReciprocal
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureIntegralBounds
  SummableRealFunctionUP PartialExtendedOrderLoci
  PartialFunctionPostcomposition MeasureUpperIntegralMonotone
  MeasureUpperIntegralScale MeasureUpperAlmostEquality CurrentMassZeroDetection
  MeasureDensityNullSets PartialFunctionUP PartialFunctionBasic
  ExtendedRealOrderTopology MeasureIntegralUP CurrentBoundarySquared
  CubicalSkeleton CubicalRetraction AdmissibleDeformationUP
  AdmissibleDeformationImageMass AdmissibleDeformationImage
  AdmissibleDeformationLimit AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforwardValue AdmissibleDeformationChainValue
  AdmissibleDeformationCurrentFacts AdmissibleDeformationEndpoints
  DeformationTheoremWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationIdentity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation spt p P := (@current_support R h2 n Full hFull p P).
Variable w : X -> R.
Hypothesis hw : is_admissible_weight w.
Local Notation W := (admissible_domain w).
Local Notation hW := (@admissible_domain_interior R n w hw).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).

(** Source for [deformation_identity_local]: supporting lemma for
    Federer 4.2.9, p. 406 (the identity sigma_n, end map of S_n and Q_n
    on p. 407, is admissible in the sense of 4.2.2, p. 397): the
    identity map of R^n is locally Lipschitzian. *)
Lemma deformation_identity_local :
  @is_locally_metric_lipschitz R XT XT Full (fun x : X => x).
Proof.
apply: metric_lipschitz_is_local.
by exists 1; split=> //; split=> // x y _ _; rewrite mul1r.
Qed.

Variable hid : @is_admissible_function R n n w (fun x : X => x).

(** Source for [deformation_identity_image]: the identity maps a flat
    chain P with spt P in {w > 0} onto P, by 4.1.14, p. 371 (the image
    does not depend on the open neighbourhood of spt P used), as needed
    for the identity sigma_n in Federer 4.2.9, p. 407. *)
Lemma deformation_identity_image p (P : C p) :
  @is_flat_current R h2 n p Full hFull P -> spt p P `<=` W ->
  @admissible_image R h2 n n w hw (fun x : X => x) hid p P = P.
Proof.
move=> hP hS.
rewrite (admissible_image_flat_value hw hid hP hS).
have hEq := @current_flat_lipschitz_pushforward_open_restriction R h2 n n p
  Full W Full hFull hW hFull (fun _ _ => I) (fun x : X => x) (fun _ _ => I)
  deformation_identity_local P hP hS (admissible_restriction_flat hw hP hS).
rewrite current_flat_lipschitz_identity_pushforward in hEq.
pose SP := @current_open_restriction R h2 n p W Full hW hFull hWFull P.
have hGen (hL hL' : @is_locally_metric_lipschitz R XT XT W (fun x : X => x))
    (hI hI' : forall x : X, W x -> Full x)
    (hF hF' : @is_flat_current R h2 n p W hW SP) :
  @CurrentFlatLipschitzPushforward.value R h2 n n p W Full hW hFull
    (fun x : X => x) hI hL SP hF =
  @CurrentFlatLipschitzPushforward.value R h2 n n p W Full hW hFull
    (fun x : X => x) hI' hL' SP hF'.
  by rewrite (Prop_irrelevance hL hL') (Prop_irrelevance hI hI')
    (Prop_irrelevance hF hF').
by rewrite [RHS]hEq; apply: hGen.
Qed.

(** Source for [deformation_identity_pushforward]: id#w T = T for every
    w admissible current T of degree p: the restrictions of T to
    {w > r} tend to T in mass as r -> 0+, because
    ||T||{w <= r} -> ||T||{w = 0} = 0 by 2.1.3(5), p. 54; Federer
    4.2.2, p. 397, as used in 4.2.9, p. 407 (sigma_n is the identity,
    hence sigma_n#v T = T). *)
Lemma deformation_identity_pushforward p (T : C p)
    (hT : is_admissible_degree_current w T) :
  admissible_degree_pushforward hw hid hT = T.
Proof.
rewrite /admissible_degree_pushforward; apply: admissible_limit_eq=> e he.
pose hR := hT.1.1.1.
pose mu := @NormalisedCurrent.measure R h2 n p Full hFull T hR.
have hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull T hR)).
pose hc := @admissible_weight_continuous R n w hw.
pose U r := @current_slice_strict_superlevel R n Full w r.
pose hUr r : measure_measurable mu (U r) :=
  @current_slice_strict_superlevel_measurable R h2 n Full hFull w hc p T hR r.
pose t (j : nat) : R := j.+1%:R^-1.
pose F (j : nat) := ~` U (t j).
have hFm j : measure_measurable mu (F j).
  exact: measure_measurable_complement (hUr (t j)).
have hFdec i j : (i <= j)%N -> F j `<=` F i.
  move=> hij z hz hzi; apply: hz; apply: le_lt_trans hzi.
  by rewrite /t lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
have hF0 : (mu (F 0%N) < +oo)%E.
  apply: le_lt_trans (measure_mono hm (@subsetT _ (F 0%N))) _.
  have := (normal_current_flat_finite_mass hT.1).2.
  by rewrite (current_represented_mass_total hR).
have [_ [_ hLim]] := measure_continuity_above hm hFm hFdec hF0.
have hcap : mu (\bigcap_j F j) = 0%E.
  apply: (measure_null_subset hm _ (hT.2 hR).1)=> z hz /=.
  apply/eqP; rewrite eq_le hw.1 andbT leNgt; apply/negP=> hpos.
  have [j hj] := real_reciprocal_below hpos.
  exact: (hz j I) hj.
rewrite hcap in hLim.
have heE : (0 < e%:E)%E by rewrite lte_fin.
have [N hN] := hLim e%:E heE.
exists (t N); split; first by rewrite /t invr_gt0 ltr0n.
move=> r hr hrN.
have hTrFlat := (admissible_restriction_flat_mass (hN := hT.1) (hUr r)).1.
rewrite (deformation_identity_image hTrFlat
  (admissible_superlevel_domain (hu := hw) (hN := hT.1) hr)).
have hC : measure_measurable mu (~` U r) := measure_measurable_complement
  (hUr r).
have hPair := @current_measurable_restriction_complement_pair R h2 n p Full
  hFull T hR (U r) (~` U r) (hUr r) hC.
rewrite {1}(hPair _); last first.
  move=> z; split=> [hz hn|hz]; first exact: hn hz.
  by apply: contrapT=> hn; exact: hz hn.
rewrite addrAC subrr add0r current_measurable_restriction_mass.
apply: le_trans (measure_mono hm _) (ltW (hN N (leqnn N))).
by move=> z hz hzN; apply: hz; exact: lt_trans hrN hzN.
Qed.

(** Source for [deformation_chain_of_zero]: H_w(f, g)0 = 0, since
    M[H_w(f, g)0] <= ||0||(|g - f| w^-p) = 0, Federer 4.2.2, p. 397;
    used for H_w(f, g)(ddT) = 0 in 4.2.9, p. 407. *)
Lemma deformation_chain_of_zero (f g : X -> X)
    (hf : @is_admissible_function R n n w f)
    (hg : @is_admissible_function R n n w g) p
    (h0 : is_admissible_current w (0 : C p)) :
  admissible_deformation_chain hw hf hg h0 = 0.
Proof.
have [_ _ hM] := federer_4_2_2_deformation_chain hw hf hg h0.
apply: current_mass_zero_implies_zero.
apply/eqP; rewrite eq_le current_mass_nonnegative andbT.
apply: le_trans hM _.
set h00 := (admissible_current_degree h0).1.1.1.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull (0 : C p) h00)).
rewrite (@measure_upper_integral_almost_equal R UT _ hm _
  (partial_function_total (fun _ : UT => (0 : extended_real_line R)))).
  by rewrite (measure_upper_extended_zero hm).
rewrite /measure_almost_equal /measure_almost_everywhere.
exact: admissible_zero_variation.
Qed.
End DeformationIdentity.

Section DeformationTheoremAdmissible.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation g := (@deformation_map R n).
Local Notation hv k a := (@deformation_weight_admissible R n k a).
Local Notation mu p T hR := (@NormalisedCurrent.measure R h2 n p Full hFull T
  hR).
Implicit Types (a x : X) (i k l p : nat).

(** Source for [deformation_weight_power]: v_k^-p = n^p (u_k o tau_a)^-p,
    with 0^-1 = 0 on both sides, Federer 4.2.9, p. 407 ("||T||(n v^-m)
    <= n^(1+m) ..."). *)
Lemma deformation_weight_power k a p x :
  admissible_weight_power (v k a) p x =
    n%:R ^+ p * admissible_weight_power (fun y => u k (y + a)) p x.
Proof.
by rewrite /admissible_weight_power /deformation_weight invfM invrK exprMn
  mulrC.
Qed.

(** Source for [deformation_weight_power_le]: v_k^-p <= n^p
    (u_l o tau_a)^-p wherever u_l o tau_a > 0, for l <= k, since
    u_l <= u_k, Federer 4.2.6, p. 404, as used in 4.2.9, p. 406. *)
Lemma deformation_weight_power_le l k a p x : (l <= k)%N ->
  0 < u l (x + a) ->
  admissible_weight_power (v k a) p x <=
    n%:R ^+ p * admissible_weight_power (fun y => u l (y + a)) p x.
Proof.
move=> hlk hl; rewrite deformation_weight_power.
have hk : 0 < u k (x + a).
  exact: lt_le_trans hl (cubical_retraction_weight_le _ hlk).
apply: ler_wpM2l; first by rewrite exprn_ge0 ?ler0n.
rewrite /admissible_weight_power; apply: lerXn2r.
- by rewrite nnegrE invr_ge0 ltW.
- by rewrite nnegrE invr_ge0 ltW.
by rewrite lef_pV2 ?posrE //; exact: cubical_retraction_weight_le.
Qed.

(** Source for [deformation_weight_integral_le]: ||P||(v_k^-p) <=
    n^p ||P||((u_l o tau_a)^-p) whenever l <= k and
    ||P||{u_l o tau_a = 0} = 0 (n > 0), Federer 4.2.9, p. 407. *)
Lemma deformation_weight_integral_le l k a p (P : C p) hR :
  (0 < n)%N -> (l <= k)%N ->
  mu p P hR [set z : UT | u l (set_val z + a) = 0] = 0%E ->
  (admissible_weight_integral (v k a) hR p <=
    (n%:R ^+ p)%:E *
      admissible_weight_integral (fun y => u l (y + a)) hR p)%E.
Proof.
move=> hn hlk h0.
have hm : is_measure (mu p P hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hR)).
rewrite /admissible_weight_integral -(measure_upper_integral_positive_scale
  hm); last by rewrite exprn_gt0 // ltr0n.
apply: (measure_upper_integral_monotone hm).
rewrite /measure_almost_everywhere; apply: (measure_null_subset hm _ h0).
move=> z hz /=; apply: contrapT=> hne; apply: hz.
have hpos : 0 < u l (set_val z + a).
  rewrite lt0r; apply/andP; split; first by apply/eqP.
  by have /andP [] := federer_4_2_6_weight_bounds l (set_val z + a).
exists (admissible_weight_power (v k a) p (set_val z))%:E.
exists ((n%:R ^+ p)%:E *
  (admissible_weight_power (fun y => u l (y + a)) p (set_val z))%:E)%E.
split; first exact/real_total_integrand_graph.
split.
  exists (admissible_weight_power (fun y => u l (y + a)) p (set_val z))%:E.
  by split=> //; exact/real_total_integrand_graph.
by rewrite -EFinM lee_fin; exact: deformation_weight_power_le.
Qed.
(** Source for [deformation_degree_admissible]: if P in N_p(R^n)
    satisfies ||P||{u_l o tau_a = 0} = 0 and ||P||((u_l o tau_a)^-p)
    < oo, then P is v_k admissible in degree p whenever l <= k (n > 0),
    Federer 4.2.9, p. 406 ("T are v admissible", "dT are w
    admissible"). *)
Lemma deformation_degree_admissible l k a p (P : C p) :
  (0 < n)%N -> (l <= k)%N ->
  is_admissible_degree_current (fun y => u l (y + a)) P ->
  is_admissible_degree_current (v k a) P.
Proof.
move=> hn hlk [hN hP]; split=> // hR.
have [h0 hI] := hP hR.
have hm : is_measure (mu p P hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hR)).
split.
  apply: (measure_null_subset hm _ h0)=> z /= /eqP.
  rewrite /deformation_weight mulf_eq0 invr_eq0 pnatr_eq0.
  rewrite (negbTE (lt0n_neq0 hn)) orbF=> /eqP hk.
  apply: le_anti; apply/andP; split.
    by rewrite -hk; exact: cubical_retraction_weight_le.
  by have /andP [] := federer_4_2_6_weight_bounds l (set_val z + a).
apply: le_lt_trans (deformation_weight_integral_le hn hlk h0) _.
by apply: lte_mul_pinfty=> //; rewrite lee_fin exprn_ge0 ?ler0n.
Qed.

(** Source for [deformation_push]: the pushforward (g_i)#v_k T of
    Federer 4.2.2, p. 397, with the weight v_k and the map g_i of 4.2.9,
    p. 406, as a total function of T; it is 0 when g_i or T is not v_k
    admissible, a case never used. *)
Definition deformation_push k i a p (T : C p) : C p :=
  match pselect (@is_admissible_function R n n (v k a) (g i a)) with
  | left hf =>
    match pselect (is_admissible_current (v k a) T) with
    | left hT => admissible_pushforward (hv k a) hf hT
    | right _ => 0
    end
  | right _ => 0
  end.

(** Source for [deformation_step]: the deformation chain
    H_v_k(g_i, g_(i+1))T of Federer 4.2.2, p. 397, used in 4.2.9,
    p. 407, as a total function of T; it is 0 when g_i, g_(i+1) or T
    is not v_k admissible, a case never used. *)
Definition deformation_step k i a p (T : C p) : C (1 + p) :=
  match pselect (@is_admissible_function R n n (v k a) (g i a)) with
  | left hf =>
    match pselect (@is_admissible_function R n n (v k a) (g i.+1 a)) with
    | left hg =>
      match pselect (is_admissible_current (v k a) T) with
      | left hT => admissible_deformation_chain (hv k a) hf hg hT
      | right _ => 0
      end
    | right _ => 0
    end
  | right _ => 0
  end.

(** Source for [deformation_push_eq]: the value of [deformation_push]
    for admissible data, Federer 4.2.2, p. 397. *)
Lemma deformation_push_eq k i a p (T : C p)
    (hf : @is_admissible_function R n n (v k a) (g i a))
    (hT : is_admissible_current (v k a) T) :
  deformation_push k i a T = admissible_pushforward (hv k a) hf hT.
Proof.
rewrite /deformation_push; case: pselect=> [hf'|/(_ hf) []].
case: pselect=> [hT'|/(_ hT) []].
by rewrite (Prop_irrelevance hf' hf) (Prop_irrelevance hT' hT).
Qed.

(** Source for [deformation_step_eq]: the value of [deformation_step]
    for admissible data, Federer 4.2.2, p. 397. *)
Lemma deformation_step_eq k i a p (T : C p)
    (hf : @is_admissible_function R n n (v k a) (g i a))
    (hg : @is_admissible_function R n n (v k a) (g i.+1 a))
    (hT : is_admissible_current (v k a) T) :
  deformation_step k i a T = admissible_deformation_chain (hv k a) hf hg hT.
Proof.
rewrite /deformation_step; case: pselect=> [hf'|/(_ hf) []].
case: pselect=> [hg'|/(_ hg) []]; case: pselect=> [hT'|/(_ hT) []].
by rewrite (Prop_irrelevance hf' hf) (Prop_irrelevance hg' hg)
  (Prop_irrelevance hT' hT).
Qed.

(** Source for [deformation_step_zero]: H_v_k(g_i, g_(i+1))0 = 0,
    Federer 4.2.2, p. 397. *)
Lemma deformation_step_zero k i a p : deformation_step k i a (0 : C p) = 0.
Proof.
rewrite /deformation_step; case: pselect=> [hf|//]; case: pselect=> [hg|//].
by case: pselect=> [h0|//]; exact: deformation_chain_of_zero.
Qed.

Hypothesis hn : (0 < n)%N.
Local Notation hg k i a hkn hki hin :=
  (@deformation_map_admissible R n k i a hn hkn hki hin).

(** Source for [deformation_push_identity]: (g_(n+1))#v_k T = T, since
    g_(n+1) = sigma_n is the identity, Federer 4.2.9, p. 407. *)
Lemma deformation_push_identity k a p (T : C p) : (k <= n)%N ->
  is_admissible_current (v k a) T -> deformation_push k n.+1 a T = T.
Proof.
move=> hkn hT.
rewrite (deformation_push_eq (hg k n.+1 a hkn (leqW hkn) (leqnn _)) hT).
rewrite /admissible_pushforward.
move: (hg k n.+1 a hkn (leqW hkn) (leqnn _)); rewrite deformation_map_last.
by move=> hf; exact: deformation_identity_pushforward.
Qed.

(** Source for [deformation_push_boundary]: d[(g_i)#v_k T] =
    (g_i)#v_k(dT) for T in N_(j+1)(R^n), Federer 4.2.2, pp. 397-398,
    used in 4.2.9, p. 407. *)
Lemma deformation_push_boundary k i a j (T : C j.+1) : (k <= n)%N ->
  (k <= i)%N -> (i <= n.+1)%N -> is_admissible_current (v k a) T ->
  bd j (deformation_push k i a T) = deformation_push k i a (bd j T).
Proof.
move=> hkn hki hin hT.
rewrite (deformation_push_eq (hg k i a hkn hki hin) hT).
rewrite (deformation_push_eq (hg k i a hkn hki hin)
  (admissible_boundary_current hT)).
exact: federer_4_2_2_pushforward_boundary.
Qed.

(** Source for [deformation_homotopy]: for T in N_(j+1)(R^n) v_k
    admissible and k <= i <= n,
      (g_(i+1))#v_k T - (g_i)#v_k T
        = d H_v_k(g_i, g_(i+1))T + H_v_k(g_i, g_(i+1))(dT),
    the homotopy formula of Federer 4.2.2, pp. 397-398, as used in
    4.2.9, p. 407. *)
Lemma deformation_homotopy k i a j (T : C j.+1) : (k <= n)%N ->
  (k <= i)%N -> (i <= n)%N -> is_admissible_current (v k a) T ->
  deformation_push k i.+1 a T - deformation_push k i a T =
    bd j.+1 (deformation_step k i a T) + deformation_step k i a (bd j T).
Proof.
move=> hkn hki hin hT.
have hf := hg k i a hkn hki (leqW hin).
have hg' := hg k i.+1 a hkn (leqW hki) hin.
rewrite (deformation_push_eq hg' hT) (deformation_push_eq hf hT).
rewrite (deformation_step_eq hf hg' hT).
rewrite (deformation_step_eq hf hg' (admissible_boundary_current hT)).
exact: federer_4_2_2_homotopy_formula.
Qed.

(** Source for [deformation_homotopy_zero]: for T in N_0(R^n) v_k
    admissible and k <= i <= n,
      (g_(i+1))#v_k T - (g_i)#v_k T = d H_v_k(g_i, g_(i+1))T,
    the homotopy formula of Federer 4.2.2, p. 398, case m = 0, as used
    in 4.2.9, p. 408. *)
Lemma deformation_homotopy_zero k i a (T : C 0%N) : (k <= n)%N ->
  (k <= i)%N -> (i <= n)%N -> is_admissible_current (v k a) T ->
  deformation_push k i.+1 a T - deformation_push k i a T =
    bd 0%N (deformation_step k i a T).
Proof.
move=> hkn hki hin hT.
have hf := hg k i a hkn hki (leqW hin).
have hg' := hg k i.+1 a hkn (leqW hki) hin.
rewrite (deformation_push_eq hg' hT) (deformation_push_eq hf hT).
rewrite (deformation_step_eq hf hg' hT).
exact: federer_4_2_2_homotopy_formula_zero.
Qed.

(** Source for [deformation_push_independent]: (g_i)#v_l T =
    (g_i)#v_k T when g_i and T are both v_l and v_k admissible,
    Federer 4.2.2, p. 398, as used in 4.2.9, p. 407. *)
Lemma deformation_push_independent l k i a p (T : C p) : (l <= n)%N ->
  (k <= n)%N -> (l <= i)%N -> (k <= i)%N -> (i <= n.+1)%N ->
  is_admissible_current (v l a) T -> is_admissible_current (v k a) T ->
  deformation_push l i a T = deformation_push k i a T.
Proof.
move=> hln hkn hli hki hin hTl hTk.
rewrite (deformation_push_eq (hg l i a hln hli hin) hTl).
rewrite (deformation_push_eq (hg k i a hkn hki hin) hTk).
exact: federer_4_2_2_pushforward_independent.
Qed.

(** Source for [deformation_step_independent]: H_v_l(g_i, g_(i+1))T =
    H_v_k(g_i, g_(i+1))T when g_i, g_(i+1) and T are both v_l and v_k
    admissible, Federer 4.2.2, p. 398 ("H_v ... dT = H_w ... dT" in
    4.2.9, p. 407). *)
Lemma deformation_step_independent l k i a p (T : C p) : (l <= n)%N ->
  (k <= n)%N -> (l <= i)%N -> (k <= i)%N -> (i <= n)%N ->
  is_admissible_current (v l a) T -> is_admissible_current (v k a) T ->
  deformation_step l i a T = deformation_step k i a T.
Proof.
move=> hln hkn hli hki hin hTl hTk.
rewrite (deformation_step_eq (hg l i a hln hli (leqW hin))
  (hg l i.+1 a hln (leqW hli) hin) hTl).
rewrite (deformation_step_eq (hg k i a hkn hki (leqW hin))
  (hg k i.+1 a hkn (leqW hki) hin) hTk).
exact: federer_4_2_2_deformation_chain_independent.
Qed.
End DeformationTheoremAdmissible.
