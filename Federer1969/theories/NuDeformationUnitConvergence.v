(** Federer (1969), 4.2.26, p. 431. Finite positive-weight
    cuts and small weighted tails give Cauchy sequences for
    the ordinary cubical operators on the chosen subsequence. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentIntegrationCriterion CurrentMassSealed
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  RectifiableCurrentFiniteSums
  CubicalRetraction CubicalRetractionIntegralWeight CubicalRetractionSymmetry
  EuclideanClosedSupportTube PartialFunctionUP PartialFunctionBasic
  MeasureSubsetIntegral
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremTranslation
  AdmissibleDeformationUP FlatChainsModNuSize FlatChainsModNuMassApprox
  NuDeformationCutoffIntegral NuDeformationCutoffCauchy NuDeformationLimitFlat
  NuDeformationLimitApproximation NuDeformationCompactImages
  NuDeformationCompactContinuity
  NuDeformationCubicalTail NuDeformationUnitImages.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitConvergence.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables nu p i : nat.
Hypothesis hp : (p <= n)%N.
Hypothesis hpi : (p <= i)%N.
Hypothesis hi : (i <= n)%N.
Variable a : E.
Hypothesis ha : @cubical_unit_cube R n a.
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Hypothesis hL : forall x, tube (car CC) x -> Int (car L) x.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation intIn J m := (@is_integral_current_supported_in R h2 n Full
  hFull m J).
Local Notation rectIn J m :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull J).
Local Notation Fnu J m := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation Cauchy J m := (@nu_deformation_cauchy R h2 n Full hFull nu J m).
Local Notation v := (@deformation_weight R n p a).
Local Notation u x := (@cubical_retraction_weight R n p (x + a)).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation push := (@deformation_push R h2 n p i a p).
Local Notation step := (@deformation_step R h2 n p i a p).
Local Notation wf := (partial_function_total
  (fun x : E => @cubical_weight_power R n p (a + x))).
Local Notation B r := ([set x : E | 0 < v x /\ ~ (r < v x)]).

Variable Y : nat -> C p.
Hypothesis hY : forall k, intIn K p (Y k).
Hypothesis hYsum : exists b : R, forall N,
  (\sum_(k<N) Fnu K p (Y k.+1 - Y k) <= b%:E)%E.
Hypothesis hAdm : forall k, @is_admissible_current R h2 n v p (Y k).
Local Notation hRep k := (integral_current_normal_supported (hY k)).1.1.1.
Local Notation rho k := (@deformation_variation R h2 n p (Y k) (hRep k)).
Local Notation reduced k r :=
  (@nu_deformation_superlevel_cut R h2 n v hv p (Y k) (hRep k) r).
Variable phi : nat -> nat.
Hypothesis hPhi : forall k, (k <= phi k)%N.
Hypothesis hTail : forall e : R, 0 < e -> exists delta : R, 0 < delta /\
  exists N, forall k, (N <= k)%N -> forall A : set E,
    (forall x, A x -> @cubical_retraction_weight R n p (a + x) <= delta) ->
    (measure_subset_upper_integral (rho (phi k)) A wf <= e%:E)%E.

(** Source for [nu_deformation_unit_cut_cauchy]:
    the ordinary pushforward and affine step of 4.2.2, p. 397
    converge modulo nu along the selected sequence, by the
    finite-cut argument in Federer 4.2.26, p. 431. *)
Lemma nu_deformation_unit_cut_cauchy :
  Cauchy L p (fun k => push (Y (phi k))) /\
  Cauchy L p.+1 (fun k => step (Y (phi k))).
Proof.
have hnR : 0 < (n%:R : R) by rewrite ltr0n.
have hN1 : 1 <= (n%:R : R) by rewrite ler1n.
have hcPow : 0 < ((n%:R : R) ^+ p.+1) by rewrite exprn_gt0.
have hNp : (n%:R : R) ^+ p <= (n%:R : R) ^+ p.+1.
  have hP0 : 0 <= (n%:R : R) ^+ p by rewrite exprn_ge0 ?ltW.
  have hs := ler_wpM2r hP0 hN1.
  by rewrite mul1r -exprS in hs.
have hJoint e : 0 < e -> exists r N,
    Cauchy L p (fun k => push (reduced (phi k) r)) /\
    Cauchy L p.+1 (fun k => step (reduced (phi k) r)) /\
    forall k, (N <= k)%N ->
      (Fnu L p (push (Y (phi k)) - push (reduced (phi k) r)) <= e%:E)%E /\
      (Fnu L p.+1 (step (Y (phi k)) - step (reduced (phi k) r)) <= e%:E)%E.
  move=> he.
  pose c := ((n%:R : R) ^+ p.+1).
  have heta : 0 < e / c by rewrite divr_gt0.
  have [d [hd [N hN]]] := @hTail _ heta.
  have hdn : 0 < d / n%:R by rewrite divr_gt0.
  have [r [J [hr [hrd [hJ [hIJ hJC]]]]]] :=
    @nu_deformation_superlevel_cuts_cauchy R h2 n nu p K CC hKC
      v hv Y hY hYsum (d / n%:R) hdn.
  have hRhalf : 0 < r / 2 by rewrite divr_gt0 ?ltr0n.
  have hInvLe : (n%:R : R)^-1 <= 1.
    by rewrite invr_le1 ?unitfE ?(gt_eqF hnR).
  have hJK : forall x, car J x -> r / 2 <= u x.
    move=> x hx; have hLower := (hJ x hx).2.
    have /andP [h0 _] := federer_4_2_6_weight_bounds p (x + a).
    have hV := ler_wpM2l h0 hInvLe.
    rewrite mulr1 in hV.
    exact: le_trans hLower hV.
  have hJL x : tube (car J) x -> Int (car L) x.
    move=> hx; apply: hL.
    exact: (@euclidean_closed_support_tube_mono R n _ _ _ _
      (fun y hy => (hJ y hy).1) (lexx _) x hx).
  have hKL x : tube (car K) x -> Int (car L) x.
    move=> hx; apply: hL.
    have hKsub y (hy : car K y) : car CC y :=
      @norm_domain_interior_member R X NX hNX (car CC) y (@hKC y hy).
    exact: (@euclidean_closed_support_tube_mono R n _ _ _ _
      hKsub (lexx _) x hx).
  have hJC' : Cauchy J p (fun k => reduced (phi k) r).
    move=> eta he' ; have [M hM] := hJC _ he'; exists M=> k l hk hl.
    exact: (hM (phi k) (phi l) (leq_trans hk (hPhi k)) (leq_trans hl (hPhi l))).
  have [hPC hHC] := @nu_deformation_compact_cut_operators_cauchy
    R h2 n J L nu p (fun k => reduced (phi k) r) (fun k => hIJ (phi k))
    hJC' hn a ha p i hp hpi hi (r/2) hRhalf hJK hJL.
  exists r, N; split=> //; split=> // k hk.
  have hReduced := (integral_current_normal_supported (hIJ (phi k))).1.
  have eRep : (admissible_current_degree (@hAdm (phi k))).1.1.1 = hRep (phi k).
    exact: Prop_irrelevance.
  have hNorm : @is_normal_current R h2 n Full hFull p
      (@nu_deformation_superlevel_cut R h2 n v hv p (Y (phi k))
        (admissible_current_degree (@hAdm (phi k))).1.1.1 r).
    by rewrite eRep.
  have [hTP hTH] := @nu_deformation_cubical_positive_tail R h2 n hn p i
    hp hpi hi a ha (Y (phi k)) (hAdm (phi k)) r hr hNorm.
  rewrite eRep in hTP hTH.
  have hBSmall x : B r x ->
      @cubical_retraction_weight R n p (a + x) <= d.
    move=> [_ hx].
    have hx' : v x <= r by rewrite leNgt; apply/negP.
    have hvd : v x < d / n%:R := le_lt_trans hx' hrd.
    have hInv : 0 < (n%:R : R)^-1 by rewrite invr_gt0.
    rewrite /deformation_weight (ltr_pM2r hInv) in hvd.
    by rewrite addrC; exact: ltW hvd.
  have hW := hN k hk (B r) hBSmall.
  have hE : (c%:E * (e / c)%:E = e%:E)%E.
    by rewrite -EFinM mulrC divfK ?gt_eqF.
  have hC0 : (0 <= c%:E)%E by rewrite lee_fin ltW.
  have hProd := lee_wpmul2l hC0 hW.
  rewrite hE in hProd.
  have hPN : (0 <= ((n%:R : R)^+p)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
  have hNP : (((n%:R : R)^+p)%:E <= c%:E)%E by rewrite lee_fin.
  have hEta0 : (0 <= (e / c)%:E)%E by rewrite lee_fin ltW.
  have hDP := lee_wpmul2r hEta0 hNP.
  rewrite hE in hDP.
  have [hPR hHR _] := @nu_deformation_unit_images_rectifiable R h2 n hn
    p i hp hpi hi a ha (Y (phi k)) (hAdm (phi k)) K L hKL
    (integral_current_is_rectifiable_supported (hY (phi k))).
  have [hCutP _] := @nu_deformation_compact_push_bound R h2 n hn J L
    a ha p hp (r/2) hRhalf hJK hJL i p _ hpi (leqW hi) (hIJ (phi k)).
  have [hCutH _] := @nu_deformation_compact_step_bound R h2 n hn J L
    a ha p hp (r/2) hRhalf hJK hJL i p _ hpi hi (hIJ (phi k)).
  split.
    apply: le_trans (nu_flat_size_le_rect_mass nu
  (rectifiable_current_subtract hPR hCutP)) _.
    exact: le_trans hTP (le_trans (lee_wpmul2l hPN hW) hDP).
  apply: le_trans (nu_flat_size_le_rect_mass nu (rectifiable_current_subtract
  hHR hCutH)) _.
  exact: le_trans hTH hProd.
split.
- apply: nu_deformation_cauchy_of_approximations=> e he.
  have [r [N [hPush [_ hClose]]]] := hJoint e he.
  by exists (fun k => push (reduced (phi k) r)), N; split=> // k hk; exact:
  (hClose k hk).1.
apply: nu_deformation_cauchy_of_approximations=> e he.
have [r [N [_ [hStep hClose]]]] := hJoint e he.
by exists (fun k => step (reduced (phi k) r)), N; split=> // k hk; exact:
  (hClose k hk).2.
Qed.
End NuDeformationUnitConvergence.
