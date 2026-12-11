(** Federer (1969), 4.2.26, p. 431. Construction of the
    four primary flat limits in positive degree and the
    exact decomposition represented by them. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentMassSealed
  CurrentMassBasic NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions
  IntegralCurrentUnionInclusions RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentFiniteSums
  AdmissibleDeformationUP AdmissibleDeformationRectifiableIndex
  EuclideanClosedSupportTube CurrentCompactTubeIndex CubicalSkeleton
  CubicalRetractionSymmetry
  PolyhedralCurrentUnion FlatChainsModNuCongruence
  FlatChainsModNuBoundaryApprox FlatChainsModNuMass
  ExtendedRealOrderLimit NonnegativeSum DeformationTheoremDecomposition
  DeformationTheoremAdmissible DeformationTheoremWeight
  DeformationTheoremTranslation
  NuDeformationApproximationSupportSequence
  NuDeformationPairedTranslationOrdinary
  NuDeformationTranslationIntegral NuDeformationTranslationVariation
  NuDeformationLimitFlat NuDeformationUnitAssembly NuDeformationUnitImages
  NuDeformationUnitPrimary NuDeformationUnitTailAdapter
  NuDeformationUnitErrorSequence
  NuDeformationUnitCorrectedTerms NuDeformationUnitApproxLimit
  NuDeformationUnitMassLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitPositiveLimits.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Hypothesis hj : (j < n)%N.
Hypothesis hNu : (0 < nu)%N.
(** Source for [hnUnitPositiveLimits]: Federer 4.2.26, p. 431,
    positive input degree forces positive ambient dimension. *)
Let hnUnitPositiveLimits : (0 < n)%N := leq_trans (ltn0Sn j) hj.
(** Source for [hjUnitPositiveLimits]: Federer 4.2.26, p. 431,
    the boundary degree is at most the ambient dimension. *)
Let hjUnitPositiveLimits : (j <= n)%N := ltnW hj.
Local Notation m := j.+1.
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
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Hypothesis hL : forall x, tube (car CC) x -> Int (car L) x.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation IF p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation intIn p :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).
Local Notation rectIn p :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull L).
Local Notation IFIn p :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p L).
Local Notation poly p := (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation Cauchy p := (@nu_deformation_cauchy R h2 n Full hFull nu L p).
Local Notation Lim p := (@nu_deformation_flat_limit R h2 n Full hFull nu L p).
Local Notation RLim p :=
  (@nu_deformation_supported_rectifiable_limit R h2 n Full hFull nu p L).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Approx p :=
  (@nu_deformation_shrinking_approximation R h2 n Full hFull nu p K).
Local Notation q := (@nu_deformation_approximation_error R).
Local Notation W := (@nu_deformation_weighted_integral R n).
Variable T : C m.
Hypothesis hT : IF m T.
Hypothesis hTK : forall x, spt m T x -> Int (car K) x.
Hypotheses (hMT : (Mnu m T < +oo)%E) (hMB : (Mnu j (bd j T) < +oo)%E).
Variables (Rs Bs : nat -> C m) (Qs As Cs : nat -> C j).
Hypotheses (hRApprox : Approx m T Rs) (hQApprox : Approx j (bd j T) Qs).
Hypotheses (hAs : forall i, intIn j (As i)) (hBs : forall i, intIn m (Bs i))
  (hCs : forall i, intIn j (Cs i)) (hAdj : forall i, intIn m (Rs i - Bs i)).
Hypothesis hCorrection : forall i, bd j (Rs i - Bs i) = Qs i + As i + Cs i *+
  nu /\
  (M j (As i) + M m (Bs i) <= (q i + q i + q i)%:E)%E.
Local Notation hR i := (integral_current_normal_supported (hRApprox.1.1
  i)).1.1.1.
Local Notation hQ i := (integral_current_normal_supported (hQApprox.1.1
  i)).1.1.1.
Local Notation hA i := (integral_current_normal_supported (hAs i)).1.1.1.
Local Notation hB i := (integral_current_normal_supported (hBs i)).1.1.1.
Local Notation Var p P hP := (@deformation_variation R h2 n p P hP).
Local Notation mu := (@nu_deformation_variation R h2 n nu m T).
Local Notation sigma := (@nu_deformation_variation R h2 n nu j (bd j T)).
Variable a : E.
Hypothesis ha : @cubical_unit_cube R n a.
Variable phi : nat -> nat.
Hypothesis hPhi : forall i, (i <= phi i)%N.
Hypothesis hOrd :
  @nu_deformation_paired_ordinary_admissibility R h2 n j nu Rs Bs Qs As Cs a.
Hypotheses (hWmu : (W mu m a < +oo)%E) (hWsig : (W sigma j a < +oo)%E).
Hypotheses
  (hLimR : extended_order_limit (fun i => W (Var m (Rs (phi i)) (hR (phi i)))
  m a)
    (W mu m a))
  (hLimB : extended_order_limit (fun i => W (Var j (Qs (phi i)) (hQ (phi i)))
  j a)
    (W sigma j a)).
Local Notation cA i := (W (Var j (As i) (hA i)) j a).
Local Notation cB i := (W (Var m (Bs i) (hB i)) m a).
Hypotheses
  (hSumA : (nonnegative_sum setT (fun i => cA i) < +oo)%E)
  (hSumB : (nonnegative_sum setT (fun i => cB i) < +oo)%E)
  (hLimA : extended_order_limit (fun i => cA (phi i)) 0%E)
  (hLimC : extended_order_limit (fun i => cB (phi i)) 0%E).
Local Notation adm p := (@is_admissible_current R h2 n (@deformation_weight R
  n p a) p).
Local Notation push p := (@deformation_push R h2 n p p a p).
Local Notation step p := (@deformation_step R h2 n p p a p).
Local Notation chain p := (@deformation_chain R h2 n p a p).
Local Notation pOrd := (@deformation_skeleton_part R h2 n j a).
Local Notation qOrd := (@deformation_boundary_part R h2 n j a).
Local Notation sOrd := (@deformation_homotopy_part R h2 n m a).
Local Notation Adj i := (Rs (phi i) - Bs (phi i)).
Local Notation Praw i := (push m (Rs (phi i)) - step j (Qs (phi i))).
Local Notation Braw i := (push j (Qs (phi i))).
Local Notation Qraw i := (chain j (Qs (phi i))).
Local Notation Sraw i := (chain m (Rs (phi i))).

(** Source for [nu_deformation_unit_positive_limits]:
    apply the ordinary deformation 4.2.9 to the integral
    corrections, then take all primary limits modulo nu
    in the construction of Federer 4.2.26, p. 431. *)
Lemma nu_deformation_unit_positive_limits :
  exists (P Q : C m) (S : C m.+1),
    poly m P /\
    spt m P `<=` @cubical_skeleton R n m /\
    spt j (bd j P) `<=` @cubical_skeleton R n j /\
    spt m P `<=` tube (car K) /\
    Cong m T (P + Q + bd m S) /\
    RLim m P (fun i => Praw i) /\ RLim j (bd j P) (fun i => Braw i) /\
    RLim m Q (fun i => Qraw i) /\ RLim m.+1 S (fun i => Sraw i).
Proof.
have hKsub : car K `<=` car CC.
  by move=> x hx; exact (@norm_domain_interior_member R X NX hNX
    (car CC) x (@hKC x hx)).
have hKL x : tube (car K) x -> Int (car L) x.
  move=> hx; apply: hL.
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ hKsub
    (lexx _) x hx).
have hKLsub : car K `<=` car L.
  move=> x hx.
  apply: (@norm_domain_interior_member R X NX hNX (car L) x).
  apply: hKL; apply: euclidean_closed_support_tube_includes hx.
  by rewrite mulr_ge0 ?ler0n.
have hIFB := @nu_global_boundary_integral_flat R h2 n Full hFull j T hT.
have hBTK x : spt j (bd j T) x -> Int (car K) x.
  move=> hx; apply: hTK; exact: current_boundary_support_subset hx.
have hOrdR i : adm m (Rs i).
  have hMem : Rs i \in [:: Rs i; Bs i; Rs i - Bs i] by rewrite inE eqxx.
  exact: ((hOrd i).1 _ hMem).2.2.
have hOrdQ i : adm j (Qs i).
  have hMem : Qs i \in [:: Qs i; As i; Cs i; Cs i *+ nu;
      Qs i + As i; bd j (Rs i); bd j (Bs i); bd j (Rs i - Bs i)].
    by rewrite inE eqxx.
  exact: ((hOrd i).2 _ hMem).2.2.
have hTailR := @nu_deformation_approximants_small_tails R h2 n nu m K
  T Rs hRApprox.1 hT hTK hMT a phi hPhi hWmu hLimR.
have hTailQ := @nu_deformation_approximants_small_tails R h2 n nu j K
  (bd j T) Qs hQApprox.1 hIFB hBTK hMB a phi hPhi hWsig hLimB.
have [hPushR _ hChainR] := @nu_deformation_unit_primary_cauchy R h2 n
  hnUnitPositiveLimits
  nu m hj a ha K CC L hKC hL Rs hRApprox.1.1 hRApprox.1.2.1
  hOrdR phi hPhi hTailR.
have [_ hStepQ hChainQ] := @nu_deformation_unit_primary_cauchy R h2 n
  hnUnitPositiveLimits
  nu j hjUnitPositiveLimits a ha K CC L hKC hL Qs hQApprox.1.1 hQApprox.1.2.1
  hOrdQ phi hPhi hTailQ.
have hPC := @nu_deformation_cauchy_subtract R h2 n Full hFull nu L m
  _ _ hPushR hStepQ.
have hTop i := @nu_deformation_unit_images_rectifiable R h2 n
  hnUnitPositiveLimits
  m m hj (leqnn m) hj a ha (Rs (phi i)) (hOrdR (phi i)) K L hKL
  (integral_current_is_rectifiable_supported (hRApprox.1.1 (phi i))).
have hLower i := @nu_deformation_unit_images_rectifiable R h2 n
  hnUnitPositiveLimits
  j j hjUnitPositiveLimits (leqnn j) hjUnitPositiveLimits a ha (Qs (phi i))
  (hOrdQ (phi i)) K L hKL
  (integral_current_is_rectifiable_supported (hQApprox.1.1 (phi i))).
have hRawP i : rectIn m (Praw i).
  have [hPush _ _] := hTop i; have [_ hStep _] := hLower i.
  exact: rectifiable_current_subtract hPush hStep.
have hRawB i : rectIn j (Braw i) by have [h _ _] := hLower i.
have hRawQ i : rectIn m (Qraw i) by have [_ _ h] := hLower i.
have hRawS i : rectIn m.+1 (Sraw i) by have [_ _ h] := hTop i.
have hPowA i : (cA (phi i) < +oo)%E.
  exact: le_lt_trans (@nonnegative_sum_term R nat setT _ (phi i) Logic.I) hSumA.
have hPowB i : (cB (phi i) < +oo)%E.
  exact: le_lt_trans (@nonnegative_sum_term R nat setT _ (phi i) Logic.I) hSumB.
have [hEP hEB hEQ hES] := @nu_deformation_unit_corrected_coherence
  R h2 n j nu hj K L hKL a ha Rs Bs Qs As Cs hAs hBs hCs hOrd
  (fun i => (hCorrection i).1) phi hPowA hPowB hLimA hLimC.
have hCmass i : (M m (Bs i) <= (3 * q i)%:E)%E.
  have h := (hCorrection i).2.
  have hA0 := @current_mass_nonnegative R h2 n j Full hFull (As i).
  apply: le_trans (leeDr _ hA0) _.
  apply: le_trans h _; rewrite lee_fin.
  lra.
have hc3 : 0 <= (3 : R) by exact: ler0n.
have hAdjLim := @nu_deformation_unit_corrected_limit R h2 n Full hFull
  K L hKLsub nu m T Rs Bs hRApprox.2.2.1 phi hPhi 3
  hc3 (fun i => integral_current_is_rectifiable_supported (hBs i)) hCmass.
pose Out := @current_compact_closed_tube_index R n Full K (2*n%:R) (fun _ _
  => I).
have hTerms i := @nu_deformation_unit_corrected_terms R h2 n j nu hj K a ha
  Rs Bs Qs As Cs hAdj hOrd (phi i).
have hPoly i : poly m (pOrd (Adj i)) by have [h _ _ _ _] := hTerms i.
have hI i : @is_integral_current R h2 n Full hFull m (pOrd (Adj i)).
  exact: integral_polyhedral_current_is_integral (hPoly i).
have hOs i : spt m (pOrd (Adj i)) `<=` car Out by have [_ h _ _ _] := hTerms i.
have hGrid i : spt m (pOrd (Adj i)) `<=` @cubical_skeleton R n m.
  by have [_ _ h _ _] := hTerms i.
have hGridB i : spt j (bd j (pOrd (Adj i))) `<=` @cubical_skeleton R n j.
  by have [_ _ _ h _] := hTerms i.
have hEquation i : Adj i = pOrd (Adj i) + qOrd (Adj i) + bd m (sOrd (Adj i)).
  by have [_ _ _ _ h] := hTerms i.
have [i [Q0 [S0 [hQ0 [hS0 [hDec [hL0 [hLB0 [hLQ0 hLS0]]]]]]]]] :=
  @nu_deformation_positive_unit_construction R h2 n nu j Out L hKL hNu
    T (fun i => Adj i) (fun i => pOrd (Adj i)) (fun i => qOrd (Adj i))
    (fun i => sOrd (Adj i)) (fun i => Praw i) (fun i => Qraw i)
    (fun i => Sraw i) (fun i => Braw i)
    hAdjLim hEquation hI hOs hGrid hGridB
    (fun i => rectifiable_current_is_integral_flat_supported (hRawP i))
    (fun i => rectifiable_current_is_integral_flat_supported (hRawQ i))
    (fun i => rectifiable_current_is_integral_flat_supported (hRawS i))
    hPC hChainQ hChainR hEP hEB hEQ hES.
pose P0 := pOrd (Adj i).
have [L0 hInt] := hI i.
have hR0 : rectIn m P0.
  apply: (@rectifiable_current_interior_index R h2 n Full hFull m L).
    by exists L0; exact hInt.1.
  by move=> x hx; exact: hKL x (hOs i x hx).
have hRB0 : rectIn j (bd j P0).
  apply: (@rectifiable_current_interior_index R h2 n Full hFull j L).
    by exists L0; exact hInt.2.
  move=> x hx; apply: hKL; apply: (hOs i).
  exact: current_boundary_support_subset hx.
have hPL : RLim m P0 (fun i => Praw i).
  exact: (conj (rectifiable_current_is_integral_flat_supported hR0)
    (conj hRawP hL0)).
have hBL : RLim j (bd j P0) (fun i => Braw i).
  exact: (conj (rectifiable_current_is_integral_flat_supported hRB0)
    (conj hRawB hLB0)).
exists P0, Q0, S0.
split; first exact (hPoly i).
split; first exact (hGrid i).
split; first exact (hGridB i).
split; first exact (hOs i).
split; first exact hDec.
split; first exact hPL.
split; first exact hBL.
split; [exact: (conj hQ0 (conj hRawQ hLQ0)) |
  exact: (conj hS0 (conj hRawS hLS0))].
Qed.
End NuDeformationUnitPositiveLimits.
