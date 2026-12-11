(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.10 (lem:structure), last paragraph: the H^n ⌞ M
    measurability of θ and X, and the identities

      μ_ρ(E) = ∫_{E ∩ M} θ_0 dH^n,   Σ_ρ(F) = ∫_M F • Υ dH^n,

    from (eq:structure:area) applied to the function equal to
    |Du|^n |J u|^{-1} on A ∩ u^{-1}[E] and to 0 on A ∖ u^{-1}[E], to the
    map x ↦ F(u(x)) • Q(x), and to the coordinates of Q, together with
    (eq:structure:A) and H^n(u[A] ∖ M) = 0. The integrals over E ∩ M and
    M are integrals with respect to H^n ⌞ (E ∩ M) and H^n ⌞ M (Federer
    2.4.10, p. 85). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis FiniteDualDimension InnerNorm InnerProductUP
  InnerMetric HomInner EuclideanHomInnerCharts HomCompositionDeterminant
  HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasurableFunctionUP RestrictedFunctionMeasurability MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  RestrictedIntegralIdentity SummableRealFunctionUP
  RealTotalMeasurabilityProjection BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic BVCurveMeasurable RealReciprocalBorel
  FiniteCoordinateMeasurability NonnegativeSum NonnegativeSumSupport
  FibreNonnegativeSum FibreNumericalIntegrand HausdorffMeasure
  HausdorffClosedCoverAgreement LipschitzUP.
From DPGPR Require Import DgprMainMeasure.
From GT2001 Require Import SobolevVectorMaps.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysCompactMaps HsysMapContinuity HsysPushSetting HsysPushMeasure
  HsysPushBounds.
From Kolasinski2026 Require Import HsysStructureCutoff HsysStructureSets
  HsysStructureArea HsysStructureReduce HsysStructureDensity
  HsysStructureUpsilon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AgreementTransfer.
Variables (R : realType) (S : choiceType).

(** Source for [hsys_integral_agreement_transfer]: Federer 2.4.4(6),
    p. 82: integrands which agree off a μ null set have the same
    integral. *)
Lemma hsys_integral_agreement_transfer (mu : set S -> \bar R)
    (f g : partial_function S (\bar R)) (N : set S) a :
  is_measure mu -> is_measure_integral mu f a -> mu N = 0%E ->
  (forall x, ~ N x -> partial_function_agreement f g x) ->
  is_measure_integral mu g a.
Proof.
move=> hm hf hN hag; apply: (measure_integral_almost_equal hm hf).
apply: (measure_null_subset hm _ hN) => x hx; apply: contrapT => hNx.
exact: hx (hag x hNx).
Qed.

End AgreementTransfer.

Section StructureIdentities.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HZZ := (real_norm_metric_space hNZZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation HN := (@hausdorff_measure R TZ n).
Local Notation RL := (real_line_metric R).
Local Notation KH := (@hsys_compact_maps R n.+1 _ _ hNZZ).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 n.+1).

Variables (u : X -> Z) (Du : X -> Hom X Z) (R0 kappa rho : R).
Variables (f : X -> Z) (Df : X -> Hom X Z) (F : nat -> set T).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Hypothesis hn : (2 <= n)%N.
Hypothesis hrho : 0 < rho < 1.
Hypothesis hdist : measure_almost_everywhere_on Leb
  (hsys_ball 0 1 `&` [set x | R0 < NZ (u x)])
  [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)].
Hypothesis hu : is_borel_function (u : T -> TZ).
Hypothesis hDu : is_borel_function (Du : T -> HXZ).
Hypothesis hf : is_vector_sobolev_map (@hsys_whole_interior R n) n%:R f Df.
Hypothesis hfu : forall x, hsys_ball 0 rho x -> f x = u x /\ Df x = Du x.
Hypothesis hFc : forall i, closed (F i).
Hypothesis hFm : forall i, F i `<=` F i.+1.
Hypothesis hFN : Leb (~` \bigcup_i F i) = 0%E.
Hypothesis hFL : forall i, is_metric_lipschitz (F i) (f : T -> TZ).

Local Notation P := (hsys_structure_P u Du R0 kappa rho).
Local Notation A := (hsys_structure_A u Du R0 kappa rho F).
Local Notation w := (hsys_structure_weight Du).
Local Notation Q := (hsys_structure_Q Du).
Local Notation Ju x := (NZ (hsys_map_J Du x)).
Local Notation mu := (hsys_mu_measure hP).
Local Notation theta0 := (hsys_structure_theta0 u Du R0 kappa rho F).
Local Notation theta := (hsys_structure_theta u Du R0 kappa rho F).
Local Notation Ups := (hsys_structure_Upsilon u Du R0 kappa rho F).
Local Notation Xf := (hsys_structure_X u Du R0 kappa rho F).
Local Notation E0 := ([set y : NTZ | R0 < NZ y]).
Local Notation fibre y := (A `&` [set x | u x = y]).
Local Notation cut := (hsys_structure_cut A).
Local Notation cutE psi := (fun x => if x \in A then (psi x)%:E else 0%E).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hLr : is_borel_regular_measure Leb := euclidean_lebesgue_borel_regular R n.
Let hHm : is_measure HN := @hausdorff_measure_is_measure R TZ n.
Let hHr : is_borel_regular_measure HN :=
  @hausdorff_measure_borel_regular R TZ n.
Let hbH := inner_bilinear (@euclidean_hom_inner_productP R n.+1 n.+1).
Let hAb : borel_set (A : set T) :=
  hsys_structure_A_borel R0 kappa rho hu hDu hFc.

(** Source for [hsys_dotH_sum]: Federer 1.7.9: the inner product of
    Hom(R^{n+1}, R^{n+1}) is linear in its second argument. *)
Lemma hsys_dotH_sum (a : Hom Z Z) (I : Type) (s : seq I) (B : I -> Hom Z Z) :
  dotH a (\sum_(i <- s) B i) = \sum_(i <- s) dotH a (B i).
Proof.
elim: s => [|i s ih]; first by rewrite !big_nil (bil0r hbH).
by rewrite !big_cons (bilDr hbH) ih.
Qed.

(** Source for [hsys_structure_theta_measurable]: Kolasiński (2026), 3.10:
    θ = θ_0|M is H^n ⌞ M measurable, since θ_0 is H^n measurable. *)
Lemma hsys_structure_theta_measurable (M : set TZ) :
  is_measure_measurable_function (measure_restrict HN M)
    (real_total_integrand theta).
Proof.
have h0 := (hsys_structure_theta0_integral hP hn hrho hdist hu hDu hf hfu hFc
  hFm hFN hFL).1.
have h1 := @measurable_function_for_restricted_measure R _ _ HN hHm M _ h0.
have h2 := hsys_extended_fine_measurable (measure_restrict_is_measure hHm M) h1.
exact: h2.

Qed.

Section Coordinates.
Variables (d : nat) (b : 'I_d -> Hom Z Z) (hb : is_basis b).

(** Source for [hsys_structure_Q_coordinate_area]: Kolasiński (2026),
    proof of 3.10: (eq:structure:area) applies to the coordinates of Q,
    which are L^n ⌞ A measurable with |Q_i| |J u| <= C |Du|^n
    summable, by (eq:structure:A). *)
Lemma hsys_structure_Q_coordinate_area i :
  exists c : R, is_measure_integral HN
    (fibre_numerical_integrand u (cutE (fun x => dual_basis hb i (Q x)))) c%:E.
Proof.
pose psi := fun x => dual_basis hb i (Q x).
have hm : is_measure_measurable_function Leb (real_total_integrand (cut psi)).
  apply: hsys_real_borel_measurable hLm hLr _.
  exact: hsys_structure_cut_borel hAb
    (hsys_structure_Q_coordinate_borel hDu hb i).
have [C [hC hCb]] := hsys_structure_Q_coordinate_bound Du hb i hn.
have [a ha] := hsys_structure_mu_E0_finite R0 hP.
have hE := hsys_structure_A_mu hP hn hrho hdist hFN
  (hsys_structure_E0_borel n R0)
  (fun y (h : E0 y) => h).
rewrite ha in hE.
have hH0 : summable_real_functions Leb
    (hsys_structure_cut (A `&` ((u : T -> NTZ) @^-1` E0))
      (fun x => hsys_hom_norm (Du x) ^+ n)) by exists a.
have hC1 : 0 < C + 1 by lra.
have hH := hsys_summable_scale hLm hC1 hH0.
have hJ : is_measure_measurable_function Leb (real_total_integrand
    (fun x => Ju x)).
  exact: hsys_real_borel_measurable hLm hLr (hsys_jacobian_borel hDu).
have hs : is_measure_summable Leb
    (real_total_integrand (fun x => cut psi x * Ju x)).
  apply: (hsys_dominated_summable hLm _ hH).
    have h := dgpr_real_total_multiply_measurable hLm hm hJ; exact: h.
  move=> x; rewrite /hsys_structure_cut.
  case: (pselect (A x)) => hA; last first.
    rewrite !memNset ?mul0r ?normr0 ?mulr0 //; by case.
  have [_ hux _ _] := hsys_structure_A_P hA.
  have hAE : (A `&` ((u : T -> NTZ) @^-1` E0)) x by split.
  rewrite (mem_set hA) (mem_set hAE).
  have hJ0 : 0 <= Ju x := inner_norm_nonnegative _ _.
  rewrite normrM (ger0_norm hJ0); apply: le_trans (hCb x) _.
  by rewrite ler_wpM2r ?exprn_ge0 ?inner_norm_nonnegative // lerDl.
have [c [_ hc]] := hsys_structure_area_summable hf hfu hFc hFm hFN hFL hm hs.
by exists c.
Qed.

(** Source for [hsys_structure_X_measurable]: Kolasiński (2026), proof of
    3.10: "By (eq:structure:area) applied to the coordinates of Q with
    respect to a basis of Hom(R^{n+1}, R^{n+1}), the map Υ is H^n ⌞ M
    measurable"; hence so is X = θ^{-1} Υ (Federer 2.3.2 and 4.1.7,
    coordinatewise). *)
Lemma hsys_structure_X_measurable (M : set TZ) :
  (forall y, M y -> finite_set (fibre y)) ->
  is_measure_measurable_function (measure_restrict HN M)
    (partial_function_total (fun y => (Xf y : HZZ))).
Proof.
move=> hfin; have hmM := measure_restrict_is_measure hHm M.
apply: (@finite_coordinate_field_measurable R _ _ _ hNZZ d b hb _ hmM) => i.
apply: (real_total_measurability_projection hmM).
have [c hc] := hsys_structure_Q_coordinate_area i.
have h1 := hsys_structure_fibre_sum_measurable hfin hc.
have h2 := hsys_real_borel_postcompose hmM (@real_reciprocal_borel R)
  (hsys_structure_theta_measurable M).
have h3 := dgpr_real_total_multiply_measurable hmM h2 h1.
have -> : (fun y => dual_basis hb i (Xf y)) = (fun y => (theta y)^-1 *
    \sum_(x <- fset_set (fibre y)) dual_basis hb i (Q x)).
  by apply: funext => y; rewrite /hsys_structure_X linearZ raddf_sum.
exact: h3.
Qed.

End Coordinates.

(** Source for [hsys_borel_TZ]: the inner product metric and the norm
    metric of R^{n+1} induce the same topology
    ([euclidean_distribution_inner_to_norm]), hence the same Borel sets
    (Federer 2.2.1, p. 59). *)
Lemma hsys_borel_TZ (E : set NTZ) : borel_set E -> borel_set (E : set TZ).
Proof.
move=> hE; have hc : is_borel_function (fun y : TZ => (y : NTZ)).
  exact: continuous_borel_function
    (@euclidean_distribution_inner_to_norm R n.+1).
have h := borel_function_preimage hc hE; exact: h.
Qed.

(** Source for [hsys_borel_setI_TZ]: Federer 2.1.2 and 2.2.1: the Borel
    sets of R^{n+1} are closed under intersection. *)
Lemma hsys_borel_setI_TZ (B C : set TZ) :
  borel_set B -> borel_set C -> borel_set (B `&` C).
Proof.
move=> hB hC; rewrite -[C]setCK -setDE.
exact: borel_set_difference hB (borel_set_complement hC).
Qed.

Section Identities.
Variable M : set TZ.
Hypothesis hMb : borel_set M.
Hypothesis hMA : M `<=` u @` A.
Hypothesis hMf : forall y, M y -> (theta0 y < +oo)%E.
Hypothesis hMN : HN ((u @` A) `\` M) = 0%E.

(** Source for [hsys_structure_theta0_M]: θ_0(y) = θ(y) for y ∈ M, where
    θ_0(y) is finite. *)
Lemma hsys_structure_theta0_M y : M y -> theta0 y = (theta y)%:E.
Proof.
move=> hy; have h0 : (0 <= theta0 y)%E := nonnegative_sum_nonnegative _ _.
by rewrite /hsys_structure_theta fineK // fin_num_abs gee0_abs ?hMf.
Qed.

(** Source for [hsys_structure_identity_mu]: Kolasiński (2026), proof of
    3.10: "By (eq:structure:area) applied to the function equal to
    |Du|^n |J u|^{-1} on A ∩ u^{-1}[E] and to 0 on A ∖ u^{-1}[E], by
    (eq:structure:A) and by H^n(u[A] ∖ M) = 0, we obtain
    μ_ρ(E) = ∫_{E ∩ M} θ_0 dH^n" for every Borel set
    E ⊆ R^{n+1} ∖ B(0, R_0). *)
Theorem hsys_structure_identity_mu (E : set NTZ) :
  borel_set E -> E `<=` E0 ->
  is_measure_integral (measure_restrict HN ((E : set TZ) `&` M))
    (real_total_integrand theta) (mu E).
Proof.
move=> hE hEE.
pose psi := hsys_structure_cut ((u : T -> NTZ) @^-1` E) w.
have huE : borel_set ((u : T -> NTZ) @^-1` E : set T).
  have hid : continuous (@id NTZ) by move=> y; exact: cvg_id.
  have hc := hsys_compose_u_borel hP hid.
  have h := borel_function_preimage hc hE; exact: h.
have hpsi0 x : A x -> 0 <= psi x.
  move=> hA; rewrite /psi /hsys_structure_cut; case: ifP => // _.
  exact: ltW (lt_le_trans (hsys_c0_gt0 R hn) (hsys_structure_weight_A hA)).
have hm : is_measure_measurable_function Leb (real_total_integrand (cut psi)).
  apply: hsys_real_borel_measurable hLm hLr _.
  apply: hsys_structure_cut_borel hAb _.
  exact: hsys_structure_cut_borel huE (hsys_structure_weight_borel hDu).
have [a [hL hH]] := hsys_structure_area_nonnegative hf hfu hFc hFm hFN hFL
  hpsi0 hm.
have hmu := hsys_structure_A_mu hP hn hrho hdist hFN hE hEE.
have he : (fun x => cut psi x * Ju x) = hsys_structure_cut
    (A `&` ((u : T -> NTZ) @^-1` E)) (fun x => hsys_hom_norm (Du x) ^+ n).
  apply: funext => x; rewrite /psi /hsys_structure_cut.
  case: (pselect (A x)) => hA; last first.
    by rewrite !memNset ?mul0r //; case.
  case: (pselect (E (u x))) => hux; last first.
    by rewrite (mem_set hA) !memNset ?mul0r //; case.
  have hAE : (A `&` ((u : T -> NTZ) @^-1` E)) x by split.
  rewrite (mem_set hA) (mem_set hAE).
  rewrite (mem_set (hux : ((u : T -> NTZ) @^-1` E) x)).
  have hJ := hsys_structure_P_jacobian (hsys_structure_A_P hA).
  by rewrite /hsys_structure_weight divfK // gt_eqF.
rewrite he in hL; have ha := measure_integral_unique hL hmu; subst a.
have hg y : fibre_nonnegative_sum u (cutE psi) y =
    if y \in E then theta0 y else 0%E.
  rewrite hsys_fibre_cut_nonnegative; case: (pselect (E y)) => hEy.
    rewrite (mem_set hEy) /hsys_structure_theta0.
    apply: nonnegative_sum_ext => x [_ hxy].
    rewrite /psi /hsys_structure_cut mem_set //=.
    by rewrite /preimage /= hxy.
  rewrite (memNset hEy); apply: nonnegative_sum_zero => x [_ hxy].
  rewrite /psi /hsys_structure_cut memNset //=.
  by rewrite /preimage /= hxy.
have hEM : measure_measurable HN ((E : set TZ) `&` M).
  have h := borel_regular_borel_measurable hHm hHr
    (hsys_borel_setI_TZ (hsys_borel_TZ hE) hMb).
  exact: h.
apply/(@restricted_integral_zero_extension_iff R _ HN hHm _ _ _ hEM).
apply: (hsys_integral_agreement_transfer hHm hH hMN) => y hNy.
case: (pselect (((E : set TZ) `&` M) y)) => hy.
  exists (theta y)%:E; split.
    by rewrite /= hg (mem_set hy.1) hsys_structure_theta0_M //; case: hy.
  apply/partial_function_zero_extension_on => //.
  exact/real_total_integrand_graph.
exists 0%E; split; last exact/partial_function_zero_extension_off.
rewrite /= hg; case: (pselect (E y)) => hEy; last by rewrite (memNset hEy).
rewrite (mem_set hEy); apply: hsys_structure_theta0_out => hyA.
by apply: hNy; split=> // hM; apply: hy.
Qed.

(** Source for [hsys_structure_identity_Sigma]: Kolasiński (2026), proof
    of 3.10: "By (eq:structure:area) applied to the map
    x ↦ F(u(x)) • Q(x), and by (eq:structure:A), we obtain
    Σ_ρ(F) = ∫_M F • Υ dH^n = ∫_M θ F • X dH^n" for F ∈ K with
    spt F ∩ B(0, R_0) = ∅ (in the form F(y) = 0 for |y| <= R_0). *)
Theorem hsys_structure_identity_Sigma (G : Z -> Hom Z Z) : KH G ->
  (forall y, NZ y <= R0 -> G y = 0) ->
  is_measure_integral (measure_restrict HN M)
    (real_total_integrand (fun y => theta y * dotH (G y) (Xf y)))
    (hsys_Sigma_value u Du rho G)%:E.
Proof.
move=> hG hG0.
pose psi := fun x => dotH (G (u x)) (Q x).
have hb := hom_rank_one_baseP heZ heZ.
have hGu : is_measure_measurable_function Leb
    (partial_function_total (fun x => (G (u x) : HZZ))).
  exact: borel_map_measure_measurable hLm hLr (hsys_compose_u_borel hP hG.1).
have hQm : is_measure_measurable_function Leb
    (partial_function_total (fun x => (Q x : HZZ))).
  apply: (@finite_coordinate_field_measurable R _ _ _ hNZZ _ _ hb _ hLm) => i.
  exact: borel_map_measure_measurable hLm hLr
    (hsys_structure_Q_coordinate_borel hDu hb i).
have hpm := hsys_inner_pairing_measurable hb hLm hGu hQm.
have hind : is_borel_function (cut (fun _ => 1) : T -> RL).
  apply: hsys_structure_cut_borel hAb _.
  exact: continuous_borel_function (@cst_continuous _ RL 1).
have hm : is_measure_measurable_function Leb (real_total_integrand (cut psi)).
  have h := dgpr_real_total_multiply_measurable hLm
    (hsys_real_borel_measurable hLm hLr hind) hpm.
  have -> : cut psi = fun x => cut (fun _ => 1) x * psi x.
    apply: funext => x; rewrite /hsys_structure_cut.
    by case: ifP; rewrite ?mul1r ?mul0r.
  exact: h.
have hS := hsys_structure_A_Sigma hP hn hrho hdist hFN hG hG0.
have hs : is_measure_summable Leb
    (real_total_integrand (fun x => cut psi x * Ju x)).
  by exists (hsys_Sigma_value u Du rho G); exact: hS.
have [c [hL hH]] := hsys_structure_area_summable hf hfu hFc hFm hFN hFL hm hs.
have hc := measure_integral_unique hL hS; rewrite hc in hH.
have hMm : measure_measurable HN M :=
  borel_regular_borel_measurable hHm hHr hMb.
apply/(@restricted_integral_zero_extension_iff R _ HN hHm _ _ _ hMm).
apply: (hsys_integral_agreement_transfer hHm hH hMN) => y hNy.
case: (pselect (M y)) => hy.
  have hfin := hsys_structure_fibre_finite hn (hMf hy).
  exists (theta y * dotH (G y) (Xf y))%:E; split.
    have -> : theta y * dotH (G y) (Xf y) =
        \sum_(x <- fset_set (fibre y)) psi x.
      have hth : theta y != 0.
        rewrite gt_eqF //; apply: lt_le_trans (hsys_c0_gt0 R hn) _.
        exact: hsys_structure_theta_ge (hMA hy) (hMf hy).
      rewrite /hsys_structure_X (bilZr hbH) mulrA mulfV // mul1r.
      rewrite /hsys_structure_Upsilon hsys_dotH_sum; apply: eq_big_seq => x.
      by rewrite in_fset_set // /psi => /set_mem [_ ->].
    exact: hsys_structure_fibre_sum_graph.
  apply/partial_function_zero_extension_on => //.
  exact/real_total_integrand_graph.
exists 0%E; split; last exact/partial_function_zero_extension_off.
have hyA : ~ (u @` A) y by move=> hyA; apply: hNy.
have h0 : fibre y = set0.
  by apply/seteqP; split=> // x [hA hxy]; apply: hyA; exists x.
have hfin : finite_set (fibre y) by rewrite h0; exact: finite_set0.
have := hsys_structure_fibre_sum_graph psi hfin.
by rewrite h0 fset_set0 big_seq_fset0.
Qed.

End Identities.

End StructureIdentities.
